module

public import PaperLib.Geometry.SubRiemannian.AxialPerimeter

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Level-Set Horizontal Curvature and Calibration Class `ℬ` in `ℍ¹`

Level-set horizontal unit normals `levelSetHorizNormal` and horizontal mean curvature
`levelSetHorizMeanCurv` (including parabolic dilation equivariance, defining-function invariance,
and the bridge to `axialHorizMeanCurv`), together with the horizontal calibration class `ℬ`
(`IsClassB`) of parabolically starshaped axially symmetric domains with bounded horizontal mean
curvature.

## Main declarations

- `Heisenberg.levelSetHorizNormal`, `Heisenberg.levelSetHorizNormal_def`,
  `Heisenberg.horizNorm_levelSetHorizNormal`, `Heisenberg.horizNorm_levelSetHorizNormal_le_one`,
  `Heisenberg.levelSetHorizMeanCurv`, `Heisenberg.levelSetHorizMeanCurv_def`,
  `Heisenberg.contDiffAt_levelSetHorizNormal`,
  `Heisenberg.levelSetHorizNormal_comp_symmDilation`,
  `Heisenberg.levelSetHorizMeanCurv_comp_symmDilation`,
  `Heisenberg.levelSetHorizMeanCurv_eq_of_lt_zero_iff`,
  `Heisenberg.levelSetHorizMeanCurv_eq_axialHorizMeanCurv`,
  `Heisenberg.levelSetHorizNormal_eq_axialGrad`,
  `Heisenberg.levelSetHorizMeanCurv_mem_Icc_of_axialDomain`.
- `Heisenberg.IsClassB`, `Heisenberg.isClassB_def`, `Heisenberg.isClassB_iff`,
  `Heisenberg.IsClassB.mono`, `Heisenberg.IsClassB.isCaccioppoliSet`,
  `Heisenberg.IsClassB.symmDilation`, `Heisenberg.not_isClassB_empty`,
  `Heisenberg.not_isClassB_eucBall`.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ContDiff ENNReal Real

noncomputable section

namespace Heisenberg

/-! ### 1. Level-Set Horizontal Unit Normal and Horizontal Mean Curvature -/

section LevelSetCurvature

private def dilCLM (r : ℝ) : (ℝ × ℝ × ℝ) →L[ℝ] (ℝ × ℝ × ℝ) :=
  { toFun := symmDilation r
    map_add' := fun _ _ ↦ by ext <;> simp <;> ring
    map_smul' := fun _ _ ↦ by ext <;> simp <;> ring
    cont := by
      change Continuous (fun p : ℝ × ℝ × ℝ ↦ (r * p.1, r * p.2.1, r ^ 2 * p.2.2))
      fun_prop }

private lemma isOpen_offZAxis : IsOpen {p : ℝ × ℝ × ℝ | p.1 ^ 2 + p.2.1 ^ 2 ≠ 0} :=
  isOpen_ne_fun (by fun_prop) continuous_const

private lemma horizNorm_pos_of_ne_zero {v : ℝ × ℝ} (hv : v ≠ 0) : 0 < horizNorm v := by
  rw [horizNorm_def]; refine Real.sqrt_pos.mpr ?_
  by_contra hle; push Not at hle
  have hsq : v.1 ^ 2 + v.2 ^ 2 = 0 := le_antisymm hle (by positivity)
  exact hv (Prod.ext (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg v.1, sq_nonneg v.2]))
    (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg v.1, sq_nonneg v.2])))

private lemma isInvertible_clm_real {L : ℝ →L[ℝ] ℝ} (hL : L 1 ≠ 0) : L.IsInvertible := by
  refine ⟨(LinearEquiv.smulOfNeZero ℝ ℝ (L 1) hL).toContinuousLinearEquiv, ?_⟩
  ext; simp

private lemma horizDiv_congr_nhds {φ ψ : ℝ × ℝ × ℝ → ℝ × ℝ} {p : ℝ × ℝ × ℝ}
    (h : φ =ᶠ[𝓝 p] ψ) : horizDiv φ p = horizDiv ψ p := by
  have h1 : (fun q ↦ (φ q).1) =ᶠ[𝓝 p] fun q ↦ (ψ q).1 := h.mono fun _ hq ↦ congrArg Prod.fst hq
  have h2 : (fun q ↦ (φ q).2) =ᶠ[𝓝 p] fun q ↦ (ψ q).2 := h.mono fun _ hq ↦ congrArg Prod.snd hq
  rw [horizDiv_def, horizDiv_def, derivX_def, derivX_def, derivY_def, derivY_def,
    h1.fderiv_eq, h2.fderiv_eq]

private lemma contDiffAt_horizGrad {F : ℝ × ℝ × ℝ → ℝ} {p : ℝ × ℝ × ℝ}
    (hF : ContDiffAt ℝ 2 F p) : ContDiffAt ℝ 1 (horizGrad F) p := by
  have hf := hF.fderiv_right (m := 1) (by norm_num)
  have hX : ContDiffAt ℝ 1 vecX p := by rw [funext vecX_def]; fun_prop
  have hY : ContDiffAt ℝ 1 vecY p := by rw [funext vecY_def]; fun_prop
  rw [funext (horizGrad_def F)]
  exact (hf.clm_apply hX).prodMk (hf.clm_apply hY)

private lemma continuousAt_horizDiv {φ : ℝ × ℝ × ℝ → ℝ × ℝ} {p : ℝ × ℝ × ℝ}
    (hφ : ContDiffAt ℝ 1 φ p) : ContinuousAt (horizDiv φ) p := by
  have h1 := ((contDiffAt_fst.comp p hφ).fderiv_right (m := 0) le_rfl).continuousAt
  have h2 := ((contDiffAt_snd.comp p hφ).fderiv_right (m := 0) le_rfl).continuousAt
  have hX : ContinuousAt vecX p := by rw [funext vecX_def]; fun_prop
  have hY : ContinuousAt vecY p := by rw [funext vecY_def]; fun_prop
  rw [funext (horizDiv_def φ)]
  exact (h1.clm_apply hX).add (h2.clm_apply hY)

/-- Exterior horizontal unit normal `ν_ℍ^F(p) = ∇_ℍ F(p) / |∇_ℍ F(p)|` of the level set
`{F = c}` at `p ∈ ℝ × ℝ × ℝ` (equal to `0` at characteristic points where `∇_ℍ F(p) = 0`). -/
def levelSetHorizNormal (F : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ :=
  (horizNorm (horizGrad F p))⁻¹ • horizGrad F p

lemma levelSetHorizNormal_def (F : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) :
    levelSetHorizNormal F p = (horizNorm (horizGrad F p))⁻¹ • horizGrad F p := rfl

@[simp, grind =] lemma levelSetHorizNormal_fst (F : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) :
    (levelSetHorizNormal F p).1 = (horizNorm (horizGrad F p))⁻¹ * (horizGrad F p).1 := rfl

@[simp, grind =] lemma levelSetHorizNormal_snd (F : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) :
    (levelSetHorizNormal F p).2 = (horizNorm (horizGrad F p))⁻¹ * (horizGrad F p).2 := rfl

/-- At every non-characteristic point `∇_ℍ F(p) ≠ 0`, `levelSetHorizNormal F p` has unit
horizontal norm. -/
theorem horizNorm_levelSetHorizNormal {F : ℝ × ℝ × ℝ → ℝ} {p : ℝ × ℝ × ℝ}
    (h : horizGrad F p ≠ 0) : horizNorm (levelSetHorizNormal F p) = 1 := by
  have hpos := horizNorm_pos_of_ne_zero h
  rw [levelSetHorizNormal_def, horizNorm_smul, abs_of_pos (inv_pos.mpr hpos),
    inv_mul_cancel₀ hpos.ne']

/-- Everywhere on `ℝ × ℝ × ℝ`, `|levelSetHorizNormal F p| ≤ 1`. -/
theorem horizNorm_levelSetHorizNormal_le_one (F : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) :
    horizNorm (levelSetHorizNormal F p) ≤ 1 := by
  by_cases h : horizGrad F p = 0
  · simp [levelSetHorizNormal_def, h, horizNorm_def]
  · exact (horizNorm_levelSetHorizNormal h).le

/-- Positive scalar rescaling of `horizGrad` preserves `levelSetHorizNormal`. -/
lemma levelSetHorizNormal_eq_of_horizGrad_smul {F₁ F₂ : ℝ × ℝ × ℝ → ℝ} {p : ℝ × ℝ × ℝ}
    {c : ℝ} (hc : 0 < c) (h : horizGrad F₁ p = c • horizGrad F₂ p) :
    levelSetHorizNormal F₁ p = levelSetHorizNormal F₂ p := by
  rw [levelSetHorizNormal_def, levelSetHorizNormal_def, h, horizNorm_smul, abs_of_pos hc,
    mul_inv, smul_smul]
  congr 1; field_simp [hc.ne']

/-- Level-set horizontal mean curvature `H_ℍ^F(p) = div_ℍ(ν_ℍ^F)(p)` of the level set
`{F = c}` at `p ∈ ℝ × ℝ × ℝ`. -/
def levelSetHorizMeanCurv (F : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  horizDiv (levelSetHorizNormal F) p

lemma levelSetHorizMeanCurv_def (F : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) :
    levelSetHorizMeanCurv F p = horizDiv (levelSetHorizNormal F) p := rfl

/-- If `F` is `C²` at a non-characteristic point `p`, then `levelSetHorizNormal F` is `C¹` at
`p`. -/
theorem contDiffAt_levelSetHorizNormal {F : ℝ × ℝ × ℝ → ℝ} {p : ℝ × ℝ × ℝ}
    (hF : ContDiffAt ℝ 2 F p) (hg : horizGrad F p ≠ 0) :
    ContDiffAt ℝ 1 (levelSetHorizNormal F) p := by
  have hG := contDiffAt_horizGrad hF
  have hsq_ne : (horizGrad F p).1 ^ 2 + (horizGrad F p).2 ^ 2 ≠ 0 := by
    rw [← horizNorm_sq]; exact (sq_pos_of_pos (horizNorm_pos_of_ne_zero hg)).ne'
  have hnorm : ContDiffAt ℝ 1 (fun q ↦ horizNorm (horizGrad F q)) p := by
    have hsq : ContDiffAt ℝ 1 (fun q ↦ (horizGrad F q).1 ^ 2 + (horizGrad F q).2 ^ 2) p :=
      ((contDiffAt_fst.comp p hG).pow 2).add ((contDiffAt_snd.comp p hG).pow 2)
    simpa [horizNorm_def] using hsq.sqrt hsq_ne
  rw [funext (levelSetHorizNormal_def F)]
  exact (hnorm.inv (horizNorm_pos_of_ne_zero hg).ne').smul hG

/-- Parabolic dilation invariance of `levelSetHorizNormal` for `r > 0`. -/
theorem levelSetHorizNormal_comp_symmDilation {F : ℝ × ℝ × ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    {p : ℝ × ℝ × ℝ} (hF : DifferentiableAt ℝ F (symmDilation r p)) :
    levelSetHorizNormal (F ∘ symmDilation r) p = levelSetHorizNormal F (symmDilation r p) := by
  have hgrad : horizGrad (F ∘ symmDilation r) p = r • horizGrad F (symmDilation r p) :=
    Prod.ext (derivX_comp_symmDilation r p hF) (derivY_comp_symmDilation r p hF)
  rw [levelSetHorizNormal_def, levelSetHorizNormal_def, hgrad, horizNorm_smul, abs_of_pos hr,
    mul_inv, smul_smul]
  congr 1; field_simp [hr.ne']

/-- Parabolic dilation homogeneity of `levelSetHorizMeanCurv`:
`H_ℍ^{F ∘ δ_r}(p) = r * H_ℍ^F(δ_r(p))` for `r > 0`. -/
theorem levelSetHorizMeanCurv_comp_symmDilation {F : ℝ × ℝ × ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    {p : ℝ × ℝ × ℝ} (hF : ContDiffAt ℝ 2 F (symmDilation r p))
    (hg : horizGrad F (symmDilation r p) ≠ 0) :
    levelSetHorizMeanCurv (F ∘ symmDilation r) p =
      r * levelSetHorizMeanCurv F (symmDilation r p) := by
  have hev_eq : levelSetHorizNormal (F ∘ symmDilation r) =ᶠ[𝓝 p]
      (levelSetHorizNormal F) ∘ symmDilation r :=
    ((dilCLM r).continuous.continuousAt.eventually
      ((hF.eventually (by decide)).mono fun _ hy ↦ hy.differentiableAt (by decide))).mono
      fun _ hq ↦ levelSetHorizNormal_comp_symmDilation hr hq
  rw [levelSetHorizMeanCurv_def, levelSetHorizMeanCurv_def, horizDiv_congr_nhds hev_eq]
  exact horizDiv_comp_symmDilation r p
    ((contDiffAt_levelSetHorizNormal hF hg).differentiableAt one_ne_zero)

private lemma fderiv_eq_pos_smul_of_lt_zero_iff {F₁ F₂ : ℝ × ℝ × ℝ → ℝ} {p : ℝ × ℝ × ℝ}
    (hF₁ : DifferentiableAt ℝ F₁ p) (hF₂ : DifferentiableAt ℝ F₂ p)
    (h0₂ : F₂ p = 0) (hne₁ : fderiv ℝ F₁ p ≠ 0) (hne₂ : fderiv ℝ F₂ p ≠ 0)
    (hiff : ∀ᶠ q in 𝓝 p, F₁ q < 0 ↔ F₂ q < 0) :
    ∃ c : ℝ, 0 < c ∧ fderiv ℝ F₁ p = c • fderiv ℝ F₂ p := by
  obtain ⟨w, hw0⟩ : ∃ w, fderiv ℝ F₂ p w ≠ 0 := by
    by_contra h; push Not at h; exact hne₂ (ContinuousLinearMap.ext h)
  let u : ℝ × ℝ × ℝ := if 0 < fderiv ℝ F₂ p w then w else -w
  have hu_pos : 0 < fderiv ℝ F₂ p u := by
    dsimp [u]; split_ifs with h
    · exact h
    · rw [map_neg]; exact neg_pos.mpr (lt_of_le_of_ne (not_lt.mp h) hw0)
  have hline : ∀ (G : ℝ × ℝ × ℝ → ℝ), DifferentiableAt ℝ G p → ∀ v : ℝ × ℝ × ℝ,
      HasDerivAt (fun t : ℝ ↦ G (p + t • v)) (fderiv ℝ G p v) 0 := fun G hG v ↦
    (show HasFDerivAt G (fderiv ℝ G p) (p + (0 : ℝ) • v) by
      simpa using hG.hasFDerivAt).comp_hasDerivAt 0
      (by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p)
  have hcont_line : ∀ v : ℝ × ℝ × ℝ, Tendsto (fun t : ℝ ↦ p + t • v) (𝓝[>] 0) (𝓝 p) := fun v ↦
    ((by fun_prop : Continuous fun t : ℝ ↦ p + t • v).continuousAt (x := 0)).tendsto.mono_left
      nhdsWithin_le_nhds |>.congr (fun _ ↦ rfl) |>.trans (by simp)
  have hsub_ne : (Ioi (0 : ℝ)) ⊆ ({0}ᶜ : Set ℝ) := fun _ hx ↦ hx.ne'
  have hsign : ∀ v : ℝ × ℝ × ℝ, 0 < fderiv ℝ F₂ p v →
      ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < F₂ (p + t • v) := fun v hv ↦ by
    have hs := (hasDerivAt_iff_tendsto_slope.mp (hline F₂ hF₂ v)).mono_left
      (nhdsWithin_mono 0 hsub_ne)
    filter_upwards [hs.eventually (Ioi_mem_nhds hv), self_mem_nhdsWithin] with t ht ht0
    simp only [slope_def_field, sub_zero, zero_smul, add_zero, h0₂] at ht
    have hm := mul_pos ht ht0; rwa [div_mul_cancel₀ _ ht0.ne'] at hm
  have hneg_ev : ∀ v : ℝ × ℝ × ℝ, fderiv ℝ F₂ p v < 0 →
      ∀ᶠ t in 𝓝[>] (0 : ℝ), F₂ (p + t • v) < 0 := fun v hv ↦ by
    have hs := (hasDerivAt_iff_tendsto_slope.mp (hline F₂ hF₂ v)).mono_left
      (nhdsWithin_mono 0 hsub_ne)
    filter_upwards [hs.eventually (Iio_mem_nhds hv), self_mem_nhdsWithin] with t ht ht0
    simp only [slope_def_field, sub_zero, zero_smul, add_zero, h0₂] at ht
    have hm := mul_neg_of_neg_of_pos ht ht0; rwa [div_mul_cancel₀ _ ht0.ne'] at hm
  have h0₁ : F₁ p = 0 := by
    have hle0 : F₁ p ≤ 0 := by
      have htend : Tendsto (fun t : ℝ ↦ F₁ (p + t • (-u))) (𝓝[>] 0) (𝓝 (F₁ p)) := by
        simpa using (hline F₁ hF₁ (-u)).continuousAt.tendsto.mono_left
          (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      refine le_of_tendsto htend ?_
      filter_upwards [hneg_ev (-u) (by rw [map_neg]; exact neg_lt_zero.mpr hu_pos),
        (hcont_line (-u)).eventually hiff] with t h2 hq
      exact (hq.mpr h2).le
    refine le_antisymm hle0 (not_lt.mp fun hlt ↦ ?_)
    have htend : Tendsto (fun t : ℝ ↦ F₁ (p + t • u)) (𝓝[>] 0) (𝓝 (F₁ p)) := by
      simpa using (hline F₁ hF₁ u).continuousAt.tendsto.mono_left
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    obtain ⟨t, ht1, ht2, htu⟩ := ((htend.eventually (Iio_mem_nhds hlt)).and
      ((hsign u hu_pos).and ((hcont_line u).eventually hiff))).exists
    exact ht2.not_gt (htu.mp ht1)
  have hneg_dir : ∀ v : ℝ × ℝ × ℝ, fderiv ℝ F₂ p v < 0 → fderiv ℝ F₁ p v ≤ 0 := fun v hv ↦ by
    refine le_of_tendsto ((hasDerivAt_iff_tendsto_slope.mp (hline F₁ hF₁ v)).mono_left
      (nhdsWithin_mono 0 hsub_ne)) ?_
    filter_upwards [hneg_ev v hv, self_mem_nhdsWithin, (hcont_line v).eventually hiff]
      with t hF₂_neg ht0 hq
    simp only [slope_def_field, sub_zero, zero_smul, add_zero, h0₁]
    exact div_nonpos_of_nonpos_of_nonneg (hq.mpr hF₂_neg).le ht0.le
  have hker : ∀ v, fderiv ℝ F₂ p v = 0 → fderiv ℝ F₁ p v = 0 := fun v hv ↦ by
    have hle : ∀ v', fderiv ℝ F₂ p v' = 0 → fderiv ℝ F₁ p v' ≤ 0 := fun v' hv' ↦ by
      have htend : Tendsto (fun ε : ℝ ↦ fderiv ℝ F₁ p (v' - ε • u)) (𝓝[>] 0)
          (𝓝 (fderiv ℝ F₁ p v')) := by
        have hc : Continuous (fun ε : ℝ ↦ fderiv ℝ F₁ p (v' - ε • u)) :=
          (fderiv ℝ F₁ p).continuous.comp (by fun_prop)
        simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left
          (nhdsWithin_le_nhds (s := Ioi 0))
      refine le_of_tendsto htend ?_
      filter_upwards [self_mem_nhdsWithin] with ε hε
      exact hneg_dir (v' - ε • u) (by
        rw [map_sub, map_smul, smul_eq_mul, hv', zero_sub]
        exact neg_lt_zero.mpr (mul_pos hε hu_pos))
    exact le_antisymm (hle v hv) (by
      have := hle (-v) (by rw [map_neg, hv, neg_zero]); rwa [map_neg, neg_nonpos] at this)
  let c : ℝ := fderiv ℝ F₁ p u / fderiv ℝ F₂ p u
  have hlin : fderiv ℝ F₁ p = c • fderiv ℝ F₂ p := ContinuousLinearMap.ext fun v ↦ by
    simp only [smul_apply, smul_eq_mul, c]
    have hk := hker (v - (fderiv ℝ F₂ p v / fderiv ℝ F₂ p u) • u) (by
      rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hu_pos.ne', sub_self])
    rw [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at hk; rw [hk]; ring
  have hc_nn : 0 ≤ c := by
    have h1 := hneg_dir (-u) (by rw [map_neg]; exact neg_lt_zero.mpr hu_pos)
    rw [map_neg, neg_nonpos] at h1; exact div_nonneg h1 hu_pos.le
  have hc_ne : c ≠ 0 := by intro hc0; rw [hc0, zero_smul] at hlin; exact hne₁ hlin
  exact ⟨c, lt_of_le_of_ne hc_nn hc_ne.symm, hlin⟩

private lemma horizDiv_eq_orthonormal_decomp (φ : ℝ × ℝ × ℝ → ℝ × ℝ) {p : ℝ × ℝ × ℝ}
    (hφ : DifferentiableAt ℝ φ p) (e : ℝ × ℝ) (he : e.1 ^ 2 + e.2 ^ 2 = 1) :
    let V₁ : ℝ × ℝ × ℝ := e.1 • vecX p + e.2 • vecY p
    let V₂ : ℝ × ℝ × ℝ := (-e.2) • vecX p + e.1 • vecY p
    horizDiv φ p =
      fderiv ℝ (fun q ↦ e.1 * (φ q).1 + e.2 * (φ q).2) p V₁ +
        fderiv ℝ (fun q ↦ (-e.2) * (φ q).1 + e.1 * (φ q).2) p V₂ := by
  intro V₁ V₂
  have h1 := differentiableAt_fst.comp p hφ; have h2 := differentiableAt_snd.comp p hφ
  have hf1 := ((h1.hasFDerivAt.const_mul e.1).fun_add (h2.hasFDerivAt.const_mul e.2)).fderiv
  have hf2 := ((h1.hasFDerivAt.const_mul (-e.2)).fun_add (h2.hasFDerivAt.const_mul e.1)).fderiv
  change fderiv ℝ (fun q ↦ e.1 * (φ q).1 + e.2 * (φ q).2) p = _ at hf1
  change fderiv ℝ (fun q ↦ (-e.2) * (φ q).1 + e.1 * (φ q).2) p = _ at hf2
  rw [hf1, hf2, horizDiv_def, derivX_def, derivY_def]
  simp only [add_apply, smul_apply, smul_eq_mul, map_add, map_smul, V₁, V₂]
  change _ = _
  have h1' : fderiv ℝ (Prod.fst ∘ φ) p = fderiv ℝ (fun q ↦ (φ q).1) p := rfl
  have h2' : fderiv ℝ (Prod.snd ∘ φ) p = fderiv ℝ (fun q ↦ (φ q).2) p := rfl
  rw [h1', h2']
  linear_combination -(fderiv ℝ (fun q ↦ (φ q).1) p (vecX p) +
    fderiv ℝ (fun q ↦ (φ q).2) p (vecY p)) * he

/-- **Defining-function invariance of level-set horizontal mean curvature**: if `F₁` and `F₂` are
`C²` defining functions of the same hypersurface near a non-characteristic point `p₀`
(`F₂ p₀ = 0`, `∇_ℍ Fᵢ(p₀) ≠ 0`, `F₁ < 0 ↔ F₂ < 0` near `p₀`), then
`levelSetHorizMeanCurv F₁ p₀ = levelSetHorizMeanCurv F₂ p₀`. -/
theorem levelSetHorizMeanCurv_eq_of_lt_zero_iff {F₁ F₂ : ℝ × ℝ × ℝ → ℝ} {p₀ : ℝ × ℝ × ℝ}
    (hF₁ : ContDiffAt ℝ 2 F₁ p₀) (hF₂ : ContDiffAt ℝ 2 F₂ p₀)
    (h0₂ : F₂ p₀ = 0) (hg₁ : horizGrad F₁ p₀ ≠ 0) (hg₂ : horizGrad F₂ p₀ ≠ 0)
    (hiff : ∀ᶠ q in 𝓝 p₀, F₁ q < 0 ↔ F₂ q < 0) :
    levelSetHorizMeanCurv F₁ p₀ = levelSetHorizMeanCurv F₂ p₀ := by
  let ν₁ := levelSetHorizNormal F₁; let ν₂ := levelSetHorizNormal F₂
  have hν₁ := contDiffAt_levelSetHorizNormal hF₁ hg₁
  have hν₂ := contDiffAt_levelSetHorizNormal hF₂ hg₂
  let e : ℝ × ℝ := ν₂ p₀
  have he : e.1 ^ 2 + e.2 ^ 2 = 1 := by
    rw [← horizNorm_sq, horizNorm_levelSetHorizNormal hg₂]; norm_num
  have hν_eq : ∀ᶠ q in 𝓝 p₀, F₂ q = 0 → ν₁ q = ν₂ q := by
    have hD₁ := (hF₁.eventually (by decide)).mono fun q hq ↦ hq.differentiableAt (by decide)
    have hD₂ := (hF₂.eventually (by decide)).mono fun q hq ↦ hq.differentiableAt (by decide)
    filter_upwards [hD₁, hD₂, (contDiffAt_horizGrad hF₁).continuousAt.eventually_ne hg₁,
      (contDiffAt_horizGrad hF₂).continuousAt.eventually_ne hg₂,
      eventually_eventually_nhds.mpr hiff] with q hq₁ hq₂ hqG₁ hqG₂ hqiff hq0
    have hne : ∀ {G : ℝ × ℝ × ℝ → ℝ}, horizGrad G q ≠ 0 → fderiv ℝ G q ≠ 0 := fun hg h0 ↦
      hg (by rw [horizGrad_def, derivX_def, derivY_def, h0]; simp)
    obtain ⟨c, hc, hlin⟩ :=
      fderiv_eq_pos_smul_of_lt_zero_iff hq₁ hq₂ hq0 (hne hqG₁) (hne hqG₂) hqiff
    exact levelSetHorizNormal_eq_of_horizGrad_smul hc (by
      ext <;> simp [horizGrad_def, derivX_def, derivY_def, hlin])
  have hmax_zero : ∀ ν : ℝ × ℝ × ℝ → ℝ × ℝ, ν p₀ = e → (∀ q, horizNorm (ν q) ≤ 1) →
      fderiv ℝ (fun q ↦ e.1 * (ν q).1 + e.2 * (ν q).2) p₀ = 0 := fun ν hνp hνb ↦ by
    refine IsLocalMax.fderiv_eq_zero (Eventually.of_forall fun q ↦ ?_)
    have hcs := (le_abs_self _).trans (abs_inner_le_horizNorm e (ν q))
    have hne : horizNorm e = 1 := by rw [horizNorm_def, he]; simp
    have hval : e.1 * (ν p₀).1 + e.2 * (ν p₀).2 = 1 := by rw [hνp]; linarith [sq e.1, sq e.2]
    change e.1 * (ν q).1 + e.2 * (ν q).2 ≤ e.1 * (ν p₀).1 + e.2 * (ν p₀).2
    rw [hval]
    exact hcs.trans (by simpa [hne] using mul_le_mul_of_nonneg_left (hνb q) (horizNorm_nonneg e))
  let V₁ : ℝ × ℝ × ℝ := e.1 • vecX p₀ + e.2 • vecY p₀
  let V₂ : ℝ × ℝ × ℝ := (-e.2) • vecX p₀ + e.1 • vecY p₀
  rw [levelSetHorizMeanCurv_def, levelSetHorizMeanCurv_def,
    horizDiv_eq_orthonormal_decomp ν₁ (hν₁.differentiableAt one_ne_zero) e he,
    horizDiv_eq_orthonormal_decomp ν₂ (hν₂.differentiableAt one_ne_zero) e he,
    hmax_zero ν₁ (hν_eq.self_of_nhds h0₂) (horizNorm_levelSetHorizNormal_le_one F₁),
    hmax_zero ν₂ rfl (horizNorm_levelSetHorizNormal_le_one F₂)]
  simp only [zero_apply, zero_add]
  let φ : ℝ × ℝ → ℝ := fun ts ↦ F₂ (p₀ + ts.1 • V₂ + ts.2 • V₁)
  let L : (ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight V₂ + (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight V₁
  have hL : HasFDerivAt (fun ts : ℝ × ℝ ↦ p₀ + ts.1 • V₂ + ts.2 • V₁) L (0, 0) :=
    (((hasFDerivAt_const p₀ ((0 : ℝ), (0 : ℝ))).add
      ((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)).smul_const V₂)).add
      ((hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)).smul_const V₁)).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ by simp [L])
  have hφ_cd : ContDiffAt ℝ 1 φ (0, 0) :=
    (by simpa using hF₂.of_le (by decide : (1 : WithTop ℕ∞) ≤ 2) :
      ContDiffAt ℝ 1 F₂ (p₀ + (0 : ℝ) • V₂ + (0 : ℝ) • V₁)).comp (0, 0)
      (((contDiffAt_const (c := p₀)).add (contDiffAt_fst.smul contDiffAt_const)).add
        (contDiffAt_snd.smul contDiffAt_const))
  have hφ_fd : HasFDerivAt φ ((fderiv ℝ F₂ p₀).comp L) (0, 0) :=
    (show HasFDerivAt F₂ (fderiv ℝ F₂ p₀) (p₀ + (0 : ℝ) • V₂ + (0 : ℝ) • V₁) by
      simpa using (hF₂.differentiableAt (by decide)).hasFDerivAt).comp (0, 0) hL
  have hφ_V₁ : fderiv ℝ F₂ p₀ V₁ = horizNorm (horizGrad F₂ p₀) := by
    have hpos := horizNorm_pos_of_ne_zero hg₂
    have hsq : derivX F₂ p₀ ^ 2 + derivY F₂ p₀ ^ 2 = horizNorm (horizGrad F₂ p₀) ^ 2 := by
      rw [horizNorm_sq, horizGrad_def]
    rw [show fderiv ℝ F₂ p₀ V₁ = e.1 * derivX F₂ p₀ + e.2 * derivY F₂ p₀ by
      simp [V₁, derivX_def, derivY_def, smul_eq_mul]]
    change (horizNorm (horizGrad F₂ p₀))⁻¹ * derivX F₂ p₀ * derivX F₂ p₀ +
      (horizNorm (horizGrad F₂ p₀))⁻¹ * derivY F₂ p₀ * derivY F₂ p₀ = _
    field_simp [hpos.ne']; linarith
  have hφ_V₂ : fderiv ℝ F₂ p₀ V₂ = 0 := by
    rw [show fderiv ℝ F₂ p₀ V₂ = (-e.2) * derivX F₂ p₀ + e.1 * derivY F₂ p₀ by
      simp [V₂, derivX_def, derivY_def, smul_eq_mul]]
    change -((horizNorm (horizGrad F₂ p₀))⁻¹ * derivY F₂ p₀) * derivX F₂ p₀ +
      (horizNorm (horizGrad F₂ p₀))⁻¹ * derivX F₂ p₀ * derivY F₂ p₀ = 0; ring
  have hif₂ : (fderiv ℝ φ (0, 0) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ).IsInvertible :=
    isInvertible_clm_real (by
      rw [hφ_fd.fderiv]; simp [L, hφ_V₁, (horizNorm_pos_of_ne_zero hg₂).ne'])
  let s : ℝ → ℝ := hφ_cd.implicitFunction one_ne_zero hif₂
  have hs0 : s 0 = 0 := hφ_cd.implicitFunction_apply_self one_ne_zero hif₂
  have hs_hd : HasDerivAt s 0 0 := by
    refine ((hφ_cd.hasStrictFDerivAt_implicitFunction one_ne_zero
      hif₂).hasFDerivAt.hasDerivAt).congr_deriv ?_
    have hzero : (fderiv ℝ φ (0, 0) ∘L ContinuousLinearMap.inl ℝ ℝ ℝ) 1 = 0 := by
      rw [hφ_fd.fderiv]; simp [L, hφ_V₂]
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
    have hs_ev : ∀ᶠ t in 𝓝 (0 : ℝ), φ (t, s t) = 0 := by
      simpa [φ, h0₂] using hφ_cd.eventually_apply_implicitFunction one_ne_zero hif₂
    filter_upwards [hs_ev, hγ_cont.eventually hν_eq] with t ht hνt
    simp only [Function.comp_apply, g₁, g₂, hνt ht]
  have hres := (((hgd (hν₁.differentiableAt one_ne_zero)).hasFDerivAt.comp_hasDerivAt 0
    hγ_hd).congr_of_eventuallyEq hev_g.symm).unique
    ((hgd (hν₂.differentiableAt one_ne_zero)).hasFDerivAt.comp_hasDerivAt 0 hγ_hd)
  rwa [hγ0] at hres

private lemma hasFDerivAt_radial {g : ℝ → ℝ} {p : ℝ × ℝ × ℝ}
    (hp : p.1 ^ 2 + p.2.1 ^ 2 ≠ 0) (hg : DifferentiableAt ℝ g √(p.1 ^ 2 + p.2.1 ^ 2)) :
    let r := √(p.1 ^ 2 + p.2.1 ^ 2)
    HasFDerivAt (fun q : ℝ × ℝ × ℝ ↦ g √(q.1 ^ 2 + q.2.1 ^ 2))
      ((deriv g r * (p.1 / r)) • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) +
        (deriv g r * (p.2.1 / r)) •
          ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))) p := by
  intro r
  have hsq_pos : 0 < p.1 ^ 2 + p.2.1 ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hp)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hsq_pos
  have h1 : HasFDerivAt (fun q : ℝ × ℝ × ℝ ↦ q.1 ^ 2)
      ((2 * p.1) • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) p :=
    ((hasDerivAt_pow 2 p.1).comp_hasFDerivAt p
      (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ by simp)
  have h2 : HasFDerivAt (fun q : ℝ × ℝ × ℝ ↦ q.2.1 ^ 2)
      ((2 * p.2.1) • ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))) p := by
    let projY : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
    refine ((hasDerivAt_pow 2 p.2.1).comp_hasFDerivAt p projY.hasFDerivAt).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ ?_)
    change (2 * p.2.1 ^ (2 - 1)) * v.2.1 = (2 * p.2.1) * v.2.1; ring
  refine (hg.hasDerivAt.comp_hasFDerivAt p
    ((show HasDerivAt Real.sqrt (1 / (2 * r)) (p.1 ^ 2 + p.2.1 ^ 2) by
      simpa [r] using Real.hasDerivAt_sqrt hsq_pos.ne').comp_hasFDerivAt p
        (h1.add h2))).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  change deriv g r * (1 / (2 * r) * (2 * p.1 * v.1 + 2 * p.2.1 * v.2.1)) =
    deriv g r * (p.1 / r) * v.1 + deriv g r * (p.2.1 / r) * v.2.1
  field_simp [hr_pos.ne']

private lemma horizGrad_axialSheet (s : ℝ) {f : ℝ → ℝ} {p : ℝ × ℝ × ℝ}
    (hp : p.1 ^ 2 + p.2.1 ^ 2 ≠ 0) (hf : DifferentiableAt ℝ f √(p.1 ^ 2 + p.2.1 ^ 2)) :
    let r := √(p.1 ^ 2 + p.2.1 ^ 2)
    horizGrad (fun q : ℝ × ℝ × ℝ ↦ s * q.2.2 - f √(q.1 ^ 2 + q.2.1 ^ 2)) p =
      (-deriv f r * p.1 / r - s * (p.2.1 / 2), -deriv f r * p.2.1 / r + s * (p.1 / 2)) := by
  have hz_fd : HasFDerivAt (fun q : ℝ × ℝ × ℝ ↦ s * q.2.2)
      (s • ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))) p := by
    simpa using (hasFDerivAt_snd.comp p hasFDerivAt_snd).const_mul s
  have hsub := (hz_fd.sub (hasFDerivAt_radial hp hf)).fderiv
  change fderiv ℝ (fun q : ℝ × ℝ × ℝ ↦ s * q.2.2 - f √(q.1 ^ 2 + q.2.1 ^ 2)) p = _ at hsub
  rw [horizGrad_def, derivX_def, derivY_def, hsub]; ext <;> simp [vecX_def, vecY_def] <;> ring

private lemma axialSheet_lt_zero_iff {R₀ s : ℝ} (hs2 : s ^ 2 = 1) {f : ℝ → ℝ}
    {p : ℝ × ℝ × ℝ} (hr0 : 0 < √(p.1 ^ 2 + p.2.1 ^ 2)) (hrR : √(p.1 ^ 2 + p.2.1 ^ 2) < R₀)
    (hz_pos : 0 < s * p.2.2) :
    ∀ᶠ q in 𝓝 p, s * q.2.2 - f √(q.1 ^ 2 + q.2.1 ^ 2) < 0 ↔ q ∈ axialDomain R₀ f := by
  have hmem1 : p.1 ^ 2 + p.2.1 ^ 2 < R₀ ^ 2 := by
    rw [← Real.sq_sqrt (by positivity : 0 ≤ p.1 ^ 2 + p.2.1 ^ 2)]
    exact pow_lt_pow_left₀ hrR hr0.le two_ne_zero
  have hopen1 : IsOpen {q : ℝ × ℝ × ℝ | q.1 ^ 2 + q.2.1 ^ 2 < R₀ ^ 2} :=
    isOpen_lt ((continuous_fst.pow 2).add ((continuous_fst.comp continuous_snd).pow 2))
      continuous_const
  have hopen2 : IsOpen {q : ℝ × ℝ × ℝ | 0 < s * q.2.2} :=
    isOpen_lt continuous_const (continuous_const.mul (continuous_snd.comp continuous_snd))
  filter_upwards [hopen1.mem_nhds hmem1, hopen2.mem_nhds hz_pos] with q hq1 hq2
  rw [mem_axialDomain_iff]
  have habs : |q.2.2| = s * q.2.2 := by
    rcases sq_eq_one_iff.mp hs2 with rfl | rfl
    · simp only [one_mul] at hq2 ⊢; exact abs_of_pos hq2
    · simp only [neg_mul, one_mul, neg_pos] at hq2; rw [abs_of_neg hq2]; ring
  simp only [hq1, true_and, habs, sub_neg]

private lemma levelSetHorizMeanCurv_axialSheet {s : ℝ} (hs : s ^ 2 = 1) {R₀ : ℝ} {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (Ioo 0 R₀)) {p : ℝ × ℝ × ℝ}
    (hr0 : 0 < √(p.1 ^ 2 + p.2.1 ^ 2)) (hrR : √(p.1 ^ 2 + p.2.1 ^ 2) < R₀) :
    levelSetHorizMeanCurv (fun q : ℝ × ℝ × ℝ ↦ s * q.2.2 - f √(q.1 ^ 2 + q.2.1 ^ 2)) p =
      axialHorizMeanCurv f √(p.1 ^ 2 + p.2.1 ^ 2) := by
  set r := √(p.1 ^ 2 + p.2.1 ^ 2)
  have hr_sq : p.1 ^ 2 + p.2.1 ^ 2 = r ^ 2 := (Real.sq_sqrt (by positivity)).symm
  have hp_ne : p.1 ^ 2 + p.2.1 ^ 2 ≠ 0 := by rw [hr_sq]; positivity
  let D : ℝ → ℝ := fun t ↦ √(deriv f t ^ 2 + t ^ 2 / 4)
  let A : ℝ → ℝ := fun t ↦ -deriv f t / (t * D t)
  let B : ℝ → ℝ := fun t ↦ 1 / (2 * D t)
  have hU_ev : levelSetHorizNormal
      (fun q : ℝ × ℝ × ℝ ↦ s * q.2.2 - f √(q.1 ^ 2 + q.2.1 ^ 2)) =ᶠ[𝓝 p]
      fun q ↦ (A √(q.1 ^ 2 + q.2.1 ^ 2) * q.1 - s * B √(q.1 ^ 2 + q.2.1 ^ 2) * q.2.1,
        A √(q.1 ^ 2 + q.2.1 ^ 2) * q.2.1 + s * B √(q.1 ^ 2 + q.2.1 ^ 2) * q.1) := by
    have hsq_cont : Continuous (fun q : ℝ × ℝ × ℝ ↦ √(q.1 ^ 2 + q.2.1 ^ 2)) := by fun_prop
    filter_upwards [((isOpen_lt continuous_const hsq_cont).inter
      (isOpen_lt hsq_cont continuous_const)).mem_nhds ⟨hr0, hrR⟩] with q ⟨hq0, hqR⟩
    change 0 < √(q.1 ^ 2 + q.2.1 ^ 2) at hq0; change √(q.1 ^ 2 + q.2.1 ^ 2) < R₀ at hqR
    set rq := √(q.1 ^ 2 + q.2.1 ^ 2)
    have hq_sq : q.1 ^ 2 + q.2.1 ^ 2 = rq ^ 2 := (Real.sq_sqrt (by positivity)).symm
    have hq_ne : q.1 ^ 2 + q.2.1 ^ 2 ≠ 0 := by rw [hq_sq]; positivity
    have hfq := (hf.contDiffAt (isOpen_Ioo.mem_nhds ⟨hq0, hqR⟩)).differentiableAt (by decide)
    rw [levelSetHorizNormal_def, horizGrad_axialSheet s hq_ne hfq]
    have hnorm : horizNorm (-deriv f rq * q.1 / rq - s * (q.2.1 / 2),
        -deriv f rq * q.2.1 / rq + s * (q.1 / 2)) = D rq := by
      rw [horizNorm_def]; dsimp only [D]; congr 1
      have h1 : (-deriv f rq * q.1 / rq - s * (q.2.1 / 2)) ^ 2 +
          (-deriv f rq * q.2.1 / rq + s * (q.1 / 2)) ^ 2 =
          (deriv f rq ^ 2 / rq ^ 2 + s ^ 2 / 4) * (q.1 ^ 2 + q.2.1 ^ 2) := by ring
      rw [h1, hq_sq, hs]; field_simp [hq0.ne']
    rw [hnorm]; ext <;> dsimp only [A, B, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring
  rw [levelSetHorizMeanCurv_def, horizDiv_congr_nhds hU_ev]
  have hf_at : ContDiffAt ℝ 2 f r := hf.contDiffAt (isOpen_Ioo.mem_nhds ⟨hr0, hrR⟩)
  have hf'_at : ContDiffAt ℝ 1 (deriv f) r :=
    ((hf_at.fderiv_right (m := 1) (by norm_num)).clm_apply
      (contDiffAt_const (c := 1))).congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by simp)
  have hQ_pos : 0 < deriv f r ^ 2 + r ^ 2 / 4 := by positivity
  have hD_pos : 0 < D r := Real.sqrt_pos.mpr hQ_pos
  have hD_cd : ContDiffAt ℝ 1 D r :=
    ((hf'_at.pow 2).add ((contDiffAt_id.pow 2).div_const 4)).sqrt hQ_pos.ne'
  have hA_d : DifferentiableAt ℝ A r := (hf'_at.differentiableAt one_ne_zero).neg.div
    (differentiableAt_id.mul (hD_cd.differentiableAt one_ne_zero))
    (mul_ne_zero hr0.ne' hD_pos.ne')
  have hB_d : DifferentiableAt ℝ B r := (differentiableAt_const (1 : ℝ)).div
    ((hD_cd.differentiableAt one_ne_zero).const_mul 2) (by positivity)
  have h1_fd := ((hasFDerivAt_radial hp_ne hA_d).fun_mul hasFDerivAt_fst).sub
    (((hasFDerivAt_radial hp_ne hB_d).const_mul s).fun_mul (hasFDerivAt_fst.comp p hasFDerivAt_snd))
  have h2_fd := ((hasFDerivAt_radial hp_ne hA_d).fun_mul
    (hasFDerivAt_fst.comp p hasFDerivAt_snd)).add
    (((hasFDerivAt_radial hp_ne hB_d).const_mul s).fun_mul hasFDerivAt_fst)
  rw [horizDiv_def, derivX_def, derivY_def]
  change fderiv ℝ ((fun i ↦ A √(i.1 ^ 2 + i.2.1 ^ 2) * i.1) -
      fun i ↦ s * B √(i.1 ^ 2 + i.2.1 ^ 2) * (Prod.fst ∘ Prod.snd) i) p (vecX p) +
    fderiv ℝ ((fun i ↦ A √(i.1 ^ 2 + i.2.1 ^ 2) * (Prod.fst ∘ Prod.snd) i) +
      fun i ↦ s * B √(i.1 ^ 2 + i.2.1 ^ 2) * i.1) p (vecY p) = _
  rw [h1_fd.fderiv, h2_fd.fderiv]
  have hdiv_rad : deriv A r * (p.1 / r) * p.1 + deriv A r * (p.2.1 / r) * p.2.1 =
      r * deriv A r := by
    have hsq : deriv A r * (p.1 / r) * p.1 + deriv A r * (p.2.1 / r) * p.2.1 =
        deriv A r * (p.1 ^ 2 + p.2.1 ^ 2) / r := by ring
    rw [hsq, hr_sq]; field_simp [hr0.ne']
  have hcalc : (A √(p.1 ^ 2 + p.2.1 ^ 2) • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) +
        p.1 • ((deriv A √(p.1 ^ 2 + p.2.1 ^ 2) * (p.1 / √(p.1 ^ 2 + p.2.1 ^ 2))) •
            ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) +
          (deriv A √(p.1 ^ 2 + p.2.1 ^ 2) * (p.2.1 / √(p.1 ^ 2 + p.2.1 ^ 2))) •
            (ContinuousLinearMap.fst ℝ ℝ ℝ ∘L ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) -
      ((s * B √(p.1 ^ 2 + p.2.1 ^ 2)) •
          (ContinuousLinearMap.fst ℝ ℝ ℝ ∘L ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) +
        (Prod.fst ∘ Prod.snd) p • s •
          ((deriv B √(p.1 ^ 2 + p.2.1 ^ 2) * (p.1 / √(p.1 ^ 2 + p.2.1 ^ 2))) •
              ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) +
            (deriv B √(p.1 ^ 2 + p.2.1 ^ 2) * (p.2.1 / √(p.1 ^ 2 + p.2.1 ^ 2))) •
              (ContinuousLinearMap.fst ℝ ℝ ℝ ∘L ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))))
        (vecX p) +
      (A √(p.1 ^ 2 + p.2.1 ^ 2) •
          (ContinuousLinearMap.fst ℝ ℝ ℝ ∘L ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) +
        (Prod.fst ∘ Prod.snd) p •
          ((deriv A √(p.1 ^ 2 + p.2.1 ^ 2) * (p.1 / √(p.1 ^ 2 + p.2.1 ^ 2))) •
              ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) +
            (deriv A √(p.1 ^ 2 + p.2.1 ^ 2) * (p.2.1 / √(p.1 ^ 2 + p.2.1 ^ 2))) •
              (ContinuousLinearMap.fst ℝ ℝ ℝ ∘L ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) +
        ((s * B √(p.1 ^ 2 + p.2.1 ^ 2)) • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) +
          p.1 • s •
            ((deriv B √(p.1 ^ 2 + p.2.1 ^ 2) * (p.1 / √(p.1 ^ 2 + p.2.1 ^ 2))) •
                ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) +
              (deriv B √(p.1 ^ 2 + p.2.1 ^ 2) * (p.2.1 / √(p.1 ^ 2 + p.2.1 ^ 2))) •
                (ContinuousLinearMap.fst ℝ ℝ ℝ ∘L ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))))
        (vecY p) = 2 * A r + r * deriv A r := by
    simp only [sub_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      vecX_def, vecY_def, smul_eq_mul, Function.comp_apply]
    change (A r * 1 + p.1 * (deriv A r * (p.1 / r) * 1 + deriv A r * (p.2.1 / r) * 0) -
        (s * B r * 0 + p.2.1 * (s * (deriv B r * (p.1 / r) * 1 + deriv B r * (p.2.1 / r) * 0)))) +
      (A r * 1 + p.2.1 * (deriv A r * (p.1 / r) * 0 + deriv A r * (p.2.1 / r) * 1) +
        (s * B r * 0 + p.1 * (s * (deriv B r * (p.1 / r) * 0 + deriv B r * (p.2.1 / r) * 1)))) = _
    linear_combination hdiv_rad
  rw [hcalc]
  have hD_hd : HasDerivAt D ((2 * deriv f r * deriv (deriv f) r + r / 2) / (2 * D r)) r := by
    have hQ_hd := ((hf'_at.differentiableAt one_ne_zero).hasDerivAt.pow 2).add
      ((hasDerivAt_pow 2 r).div_const 4)
    exact ((Real.hasDerivAt_sqrt hQ_pos.ne').comp r hQ_hd).congr_deriv (by
      dsimp only [D]; simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring)
  have hA_hd : HasDerivAt A
      ((-deriv (deriv f) r * (r * D r) -
          (-deriv f r) * (D r + r * ((2 * deriv f r * deriv (deriv f) r + r / 2) / (2 * D r)))) /
        (r * D r) ^ 2) r :=
    (((hf'_at.differentiableAt one_ne_zero).hasDerivAt.neg).div
      ((hasDerivAt_id r).mul hD_hd) (mul_ne_zero hr0.ne' hD_pos.ne')).congr_deriv (by simp)
  rw [hA_hd.deriv, axialHorizMeanCurv_def,
    show (deriv f r ^ 2 + r ^ 2 / 4) ^ ((3 : ℝ) / 2) = (deriv f r ^ 2 + r ^ 2 / 4) * D r by
      rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hQ_pos, Real.rpow_one,
        ← Real.sqrt_eq_rpow]]
  have hD2 : D r ^ 2 = deriv f r ^ 2 + r ^ 2 / 4 := Real.sq_sqrt hQ_pos.le
  dsimp only [A]; field_simp [hr0.ne', hD_pos.ne', hQ_pos.ne']; rw [hD2]; ring

/-- Bridge theorem: on any non-characteristic upper or lower cap point `p = (x, y, ±f(r))`
(`0 < r < R₀`) of `B = axialDomain R₀ f`, any `C²` defining function `F` for `B` has
`levelSetHorizMeanCurv F p = axialHorizMeanCurv f r`. -/
theorem levelSetHorizMeanCurv_eq_axialHorizMeanCurv {R₀ : ℝ} {f : ℝ → ℝ}
    (hf_pos : ∀ r ∈ Ico 0 R₀, 0 < f r) (hf_cd : ContDiffOn ℝ 2 f (Ioo 0 R₀))
    {F : ℝ × ℝ × ℝ → ℝ} {p : ℝ × ℝ × ℝ} {s : ℝ} (hs : s = 1 ∨ s = -1)
    (hr0 : 0 < √(p.1 ^ 2 + p.2.1 ^ 2)) (hrR : √(p.1 ^ 2 + p.2.1 ^ 2) < R₀)
    (hz : p.2.2 = s * f √(p.1 ^ 2 + p.2.1 ^ 2))
    (hF2 : ContDiffAt ℝ 2 F p) (hg : horizGrad F p ≠ 0)
    (hiff : ∀ᶠ q in 𝓝 p, F q < 0 ↔ q ∈ axialDomain R₀ f) :
    levelSetHorizMeanCurv F p = axialHorizMeanCurv f √(p.1 ^ 2 + p.2.1 ^ 2) := by
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  let G : ℝ × ℝ × ℝ → ℝ := fun q ↦ s * q.2.2 - f √(q.1 ^ 2 + q.2.1 ^ 2)
  set r := √(p.1 ^ 2 + p.2.1 ^ 2)
  have hp_ne : p.1 ^ 2 + p.2.1 ^ 2 ≠ 0 := by
    rw [← Real.sq_sqrt (by positivity : 0 ≤ p.1 ^ 2 + p.2.1 ^ 2)]; positivity
  have hG2 : ContDiffAt ℝ 2 G p :=
    (contDiffAt_const.mul (contDiffAt_snd.comp p contDiffAt_snd)).sub
      ((hf_cd.contDiffAt (isOpen_Ioo.mem_nhds ⟨hr0, hrR⟩)).comp p
        (((contDiffAt_fst.pow 2).add ((contDiffAt_fst.comp p contDiffAt_snd).pow 2)).sqrt hp_ne))
  have hG0 : G p = 0 := by dsimp only [G]; rw [hz, ← mul_assoc, ← sq, hs2, one_mul, sub_self]
  have hG_grad : horizGrad G p ≠ 0 := by
    rw [horizGrad_axialSheet s hp_ne
      ((hf_cd.contDiffAt (isOpen_Ioo.mem_nhds ⟨hr0, hrR⟩)).differentiableAt (by decide))]
    intro h0; have hnorm := congrArg horizNorm h0; rw [horizNorm_def, horizNorm_def] at hnorm
    have h1 : (-deriv f r * p.1 / r - s * (p.2.1 / 2)) ^ 2 +
        (-deriv f r * p.2.1 / r + s * (p.1 / 2)) ^ 2 = deriv f r ^ 2 + r ^ 2 / 4 := by
      have hsq : p.1 ^ 2 + p.2.1 ^ 2 = r ^ 2 := (Real.sq_sqrt (by positivity)).symm
      have : (-deriv f r * p.1 / r - s * (p.2.1 / 2)) ^ 2 +
          (-deriv f r * p.2.1 / r + s * (p.1 / 2)) ^ 2 =
          (deriv f r ^ 2 / r ^ 2 + s ^ 2 / 4) * (p.1 ^ 2 + p.2.1 ^ 2) := by ring
      rw [this, hsq, hs2]; field_simp [hr0.ne']
    rw [h1] at hnorm; simp only [Prod.fst_zero, Prod.snd_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, add_zero, Real.sqrt_zero] at hnorm
    exact (Real.sqrt_pos.mpr (by positivity : 0 < deriv f r ^ 2 + r ^ 2 / 4)).ne' hnorm
  have hG_iff : ∀ᶠ q in 𝓝 p, F q < 0 ↔ G q < 0 := by
    filter_upwards [hiff, axialSheet_lt_zero_iff hs2 hr0 hrR
      (by rw [hz, ← mul_assoc, ← sq, hs2, one_mul]; exact hf_pos r ⟨hr0.le, hrR⟩)] with q h1 h2
    exact h1.trans h2.symm
  rw [levelSetHorizMeanCurv_eq_of_lt_zero_iff hF2 hG2 hG0 hg hG_grad hG_iff]
  exact levelSetHorizMeanCurv_axialSheet hs2 hf_cd hr0 hrR

/-- On any non-characteristic upper or lower cap point `p = (x, y, ±f(r))` (`0 < r < R₀`) of
`B = axialDomain R₀ f`, any `C¹` defining function `F` for `B` has `levelSetHorizNormal F p`
equal to the normalized `axialUpperGrad f` / `axialLowerGrad f`. -/
theorem levelSetHorizNormal_eq_axialGrad {R₀ : ℝ} {f : ℝ → ℝ}
    (hf_pos : ∀ r ∈ Ico 0 R₀, 0 < f r) (hf_cd : ContDiffOn ℝ 2 f (Ioo 0 R₀))
    {F : ℝ × ℝ × ℝ → ℝ} {p : ℝ × ℝ × ℝ} {s : ℝ} (hs : s = 1 ∨ s = -1)
    (hr0 : 0 < √(p.1 ^ 2 + p.2.1 ^ 2)) (hrR : √(p.1 ^ 2 + p.2.1 ^ 2) < R₀)
    (hz : p.2.2 = s * f √(p.1 ^ 2 + p.2.1 ^ 2))
    (hF1 : DifferentiableAt ℝ F p) (hg : horizGrad F p ≠ 0)
    (hiff : ∀ᶠ q in 𝓝 p, F q < 0 ↔ q ∈ axialDomain R₀ f) :
    let v : ℝ × ℝ := if s = 1 then axialUpperGrad f (p.1, p.2.1)
      else axialLowerGrad f (p.1, p.2.1)
    levelSetHorizNormal F p = (horizNorm v)⁻¹ • v := by
  intro v; have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  let G : ℝ × ℝ × ℝ → ℝ := fun q ↦ s * q.2.2 - f √(q.1 ^ 2 + q.2.1 ^ 2)
  set r := √(p.1 ^ 2 + p.2.1 ^ 2)
  have hp_ne : p.1 ^ 2 + p.2.1 ^ 2 ≠ 0 := by
    rw [← Real.sq_sqrt (by positivity : 0 ≤ p.1 ^ 2 + p.2.1 ^ 2)]; positivity
  have hfd_f := (hf_cd.contDiffAt (isOpen_Ioo.mem_nhds ⟨hr0, hrR⟩)).differentiableAt (by decide)
  have hG1 : DifferentiableAt ℝ G p := ((differentiableAt_snd.comp p differentiableAt_snd).const_mul
    s).sub (hasFDerivAt_radial hp_ne hfd_f).differentiableAt
  have hG0 : G p = 0 := by dsimp only [G]; rw [hz, ← mul_assoc, ← sq, hs2, one_mul, sub_self]
  have hGv : horizGrad G p = v := by
    rw [horizGrad_axialSheet s hp_ne hfd_f]
    rcases hs with rfl | rfl
    · ext <;> simp [v, axialUpperGrad_def]
    · simp only [v, show (-1 : ℝ) ≠ 1 by norm_num, ↓reduceIte, axialLowerGrad_def]
      ext <;> simp; ring
  have hG_grad : horizGrad G p ≠ 0 := by
    rw [hGv]; intro h0
    have hn : horizNorm v = √(deriv f r ^ 2 + (p.1 ^ 2 + p.2.1 ^ 2) / 4) := by
      rcases hs with rfl | rfl
      · simpa [v] using horizNorm_axialUpperGrad (f := f) (q := (p.1, p.2.1)) hp_ne
      · simpa [v, show (-1 : ℝ) ≠ 1 by norm_num] using
          horizNorm_axialLowerGrad (f := f) (q := (p.1, p.2.1)) hp_ne
    rw [h0, horizNorm_def] at hn; simp only [Prod.fst_zero, Prod.snd_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, Real.sqrt_zero] at hn
    exact (Real.sqrt_pos.mpr (by positivity : 0 < deriv f r ^ 2 + (p.1 ^ 2 + p.2.1 ^ 2) / 4)).ne
      hn
  have hG_iff : ∀ᶠ q in 𝓝 p, F q < 0 ↔ G q < 0 := by
    filter_upwards [hiff, axialSheet_lt_zero_iff hs2 hr0 hrR
      (by rw [hz, ← mul_assoc, ← sq, hs2, one_mul]; exact hf_pos r ⟨hr0.le, hrR⟩)] with q h1 h2
    exact h1.trans h2.symm
  have hne : ∀ {H : ℝ × ℝ × ℝ → ℝ}, horizGrad H p ≠ 0 → fderiv ℝ H p ≠ 0 := fun hg' h0 ↦
    hg' (by rw [horizGrad_def, derivX_def, derivY_def, h0]; simp)
  obtain ⟨c, hc, hlin⟩ :=
    fderiv_eq_pos_smul_of_lt_zero_iff hF1 hG1 hG0 (hne hg) (hne hG_grad) hG_iff
  have hgrad : horizGrad F p = c • horizGrad G p := by
    ext <;> simp [horizGrad_def, derivX_def, derivY_def, hlin]
  rw [levelSetHorizNormal_eq_of_horizGrad_smul hc hgrad, levelSetHorizNormal_def, hGv]

private lemma mem_frontier_axialDomain_of_eq {R₀ : ℝ} (hR₀ : 0 < R₀) {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Icc 0 R₀)) (hf_pos : ∀ r ∈ Ico 0 R₀, 0 < f r)
    {x y : ℝ} (hxy : x ^ 2 + y ^ 2 < R₀ ^ 2) {s : ℝ} (hs : s = 1 ∨ s = -1) :
    (x, y, s * f √(x ^ 2 + y ^ 2)) ∈ frontier (axialDomain R₀ f) := by
  rw [(isOpen_axialDomain hR₀ hf_cont).frontier_eq, Set.mem_sdiff, mem_axialDomain_iff]
  have hf_p : 0 < f √(x ^ 2 + y ^ 2) := hf_pos _ ⟨Real.sqrt_nonneg _, (Real.sqrt_lt' hR₀).mpr hxy⟩
  have habs : |s * f √(x ^ 2 + y ^ 2)| = f √(x ^ 2 + y ^ 2) := by
    rcases hs with rfl | rfl <;> simpa using abs_of_pos hf_p
  refine ⟨mem_closure_iff_seq_limit.mpr ⟨fun n : ℕ ↦
    (x, y, (1 - 1 / ((n : ℝ) + 2)) * (s * f √(x ^ 2 + y ^ 2))), fun n ↦ ?_, ?_⟩,
    fun h ↦ lt_irrefl _ (habs ▸ h.2)⟩
  · rw [mem_axialDomain_iff]; refine ⟨hxy, ?_⟩
    have ht0 : 0 < 1 - 1 / ((n : ℝ) + 2) :=
      sub_pos.mpr ((div_lt_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n]))
    have ht1 : 1 - 1 / ((n : ℝ) + 2) < 1 := by
      linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 2) by positivity]
    rw [abs_mul, abs_of_pos ht0, habs]; nlinarith
  · have htlim : Tendsto (fun n : ℕ ↦ 1 - 1 / ((n : ℝ) + 2)) atTop (𝓝 1) := by
      have hinv : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr
          fun n ↦ by simp [Nat.cast_add]; ring
      simpa using tendsto_const_nhds.sub hinv
    exact tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds
      (by simpa using htlim.mul_const (s * f √(x ^ 2 + y ^ 2))))

private lemma frontier_axialDomain_subset {R₀ : ℝ} (hR₀ : 0 < R₀) {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Icc 0 R₀)) (hf_R₀ : f R₀ = 0) {p : ℝ × ℝ × ℝ}
    (hp : p ∈ frontier (axialDomain R₀ f)) :
    √(p.1 ^ 2 + p.2.1 ^ 2) ≤ R₀ ∧ |p.2.2| = f √(p.1 ^ 2 + p.2.1 ^ 2) := by
  rw [(isOpen_axialDomain hR₀ hf_cont).frontier_eq, Set.mem_sdiff] at hp
  let fext : ℝ → ℝ := fun r ↦ f (min (max r 0) R₀)
  have hfext_cont : Continuous fext := hf_cont.comp_continuous
    ((continuous_id.max continuous_const).min continuous_const)
    fun r ↦ ⟨le_min (le_max_right _ _) hR₀.le, min_le_right _ _⟩
  have hsq_c : Continuous (fun q : ℝ × ℝ × ℝ ↦ q.1 ^ 2 + q.2.1 ^ 2) := by fun_prop
  have hrad_c : Continuous (fun q : ℝ × ℝ × ℝ ↦ √(q.1 ^ 2 + q.2.1 ^ 2)) := by fun_prop
  have hC_closed : IsClosed {q : ℝ × ℝ × ℝ |
      q.1 ^ 2 + q.2.1 ^ 2 ≤ R₀ ^ 2 ∧ |q.2.2| ≤ fext √(q.1 ^ 2 + q.2.1 ^ 2)} :=
    (isClosed_le hsq_c continuous_const).inter
      (isClosed_le (continuous_abs.comp (continuous_snd.comp continuous_snd))
        (hfext_cont.comp hrad_c))
  have hcl : p.1 ^ 2 + p.2.1 ^ 2 ≤ R₀ ^ 2 ∧ |p.2.2| ≤ f √(p.1 ^ 2 + p.2.1 ^ 2) := by
    have hsub : axialDomain R₀ f ⊆ {q : ℝ × ℝ × ℝ |
        q.1 ^ 2 + q.2.1 ^ 2 ≤ R₀ ^ 2 ∧ |q.2.2| ≤ fext √(q.1 ^ 2 + q.2.1 ^ 2)} := fun q hq ↦ by
      refine ⟨(mem_axialDomain_iff.mp hq).1.le, ?_⟩
      have hr : √(q.1 ^ 2 + q.2.1 ^ 2) ∈ Icc 0 R₀ :=
        ⟨Real.sqrt_nonneg _, ((Real.sqrt_lt' hR₀).mpr (mem_axialDomain_iff.mp hq).1).le⟩
      change |q.2.2| ≤ f (min (max √(q.1 ^ 2 + q.2.1 ^ 2) 0) R₀)
      rw [max_eq_left hr.1, min_eq_left hr.2]; exact (mem_axialDomain_iff.mp hq).2.le
    have hmem := closure_minimal hsub hC_closed hp.1
    have hr : √(p.1 ^ 2 + p.2.1 ^ 2) ∈ Icc 0 R₀ :=
      ⟨Real.sqrt_nonneg _, (Real.sqrt_le_sqrt hmem.1).trans_eq (Real.sqrt_sq hR₀.le)⟩
    refine ⟨hmem.1, ?_⟩
    have h2 : |p.2.2| ≤ fext √(p.1 ^ 2 + p.2.1 ^ 2) := hmem.2
    dsimp only [fext] at h2; rwa [max_eq_left hr.1, min_eq_left hr.2] at h2
  have hr_le : √(p.1 ^ 2 + p.2.1 ^ 2) ≤ R₀ :=
    (Real.sqrt_le_sqrt hcl.1).trans_eq (Real.sqrt_sq hR₀.le)
  refine ⟨hr_le, ?_⟩
  rcases eq_or_lt_of_le hr_le with hreq | hrlt
  · rw [hreq, hf_R₀] at hcl ⊢; exact le_antisymm hcl.2 (abs_nonneg _)
  · refine le_antisymm hcl.2 (not_lt.mp fun hlt ↦ hp.2 ⟨?_, hlt⟩)
    rw [← Real.sq_sqrt (by positivity : 0 ≤ p.1 ^ 2 + p.2.1 ^ 2)]
    exact pow_lt_pow_left₀ hrlt (Real.sqrt_nonneg _) two_ne_zero

/-- If `f` has `axialHorizMeanCurv f r ∈ [δ, H₀]` on `(0, R₀)` and `F` is a `C²` defining function
away from the vertical axis for `axialDomain R₀ f` with `∇_ℍ F ≠ 0` on `∂(axialDomain R₀ f) \ 𝒵`,
then `levelSetHorizMeanCurv F p ∈ [δ, H₀]` at every `p ∈ ∂(axialDomain R₀ f) \ 𝒵`. -/
theorem levelSetHorizMeanCurv_mem_Icc_of_axialDomain {R₀ δ H₀ : ℝ} (hR₀ : 0 < R₀) {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Icc 0 R₀)) (hf_pos : ∀ r ∈ Ico 0 R₀, 0 < f r) (hf_R₀ : f R₀ = 0)
    (hf_cd : ContDiffOn ℝ 2 f (Ioo 0 R₀))
    (hcurv : ∀ r ∈ Ioo 0 R₀, δ ≤ axialHorizMeanCurv f r ∧ axialHorizMeanCurv f r ≤ H₀)
    {F : ℝ × ℝ × ℝ → ℝ} (hF2 : ContDiffOn ℝ 2 F {p | p.1 ^ 2 + p.2.1 ^ 2 ≠ 0})
    (hBeq : axialDomain R₀ f = {p | F p < 0})
    (hgrad : ∀ p ∈ frontier (axialDomain R₀ f), p.1 ^ 2 + p.2.1 ^ 2 ≠ 0 → horizGrad F p ≠ 0)
    {p : ℝ × ℝ × ℝ} (hp : p ∈ frontier (axialDomain R₀ f)) (hp_ne : p.1 ^ 2 + p.2.1 ^ 2 ≠ 0) :
    δ ≤ levelSetHorizMeanCurv F p ∧ levelSetHorizMeanCurv F p ≤ H₀ := by
  have hfr := frontier_axialDomain_subset hR₀ hf_cont hf_R₀ hp
  have hr0 : 0 < √(p.1 ^ 2 + p.2.1 ^ 2) :=
    Real.sqrt_pos.mpr (lt_of_le_of_ne (by positivity) (Ne.symm hp_ne))
  have hiff_all : ∀ q, F q < 0 ↔ q ∈ axialDomain R₀ f := fun q ↦ by rw [hBeq]; rfl
  rcases eq_or_lt_of_le hfr.1 with hreq | hrlt
  · have hcontH := continuousAt_horizDiv
      (contDiffAt_levelSetHorizNormal (hF2.contDiffAt (isOpen_offZAxis.mem_nhds hp_ne))
        (hgrad p hp hp_ne))
    have hpz : p.2.2 = 0 := abs_eq_zero.mp (by rw [hfr.2, hreq, hf_R₀])
    let t : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 2)
    have ht0 : ∀ n, 0 < t n := fun n ↦
      sub_pos.mpr ((div_lt_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n]))
    have ht1 : ∀ n, t n < 1 := fun n ↦ by
      dsimp [t]; linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 2) by positivity]
    let seq : ℕ → ℝ × ℝ × ℝ := fun n ↦ (t n * p.1, t n * p.2.1, f (t n * R₀))
    have hseq_r : ∀ n, √((seq n).1 ^ 2 + (seq n).2.1 ^ 2) = t n * R₀ := fun n ↦ by
      dsimp only [seq]
      rw [show (t n * p.1) ^ 2 + (t n * p.2.1) ^ 2 = t n ^ 2 * (p.1 ^ 2 + p.2.1 ^ 2) by ring,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (ht0 n).le, hreq]
    have htlim : Tendsto t atTop (𝓝 1) := by
      have hinv : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr
          fun n ↦ by simp [Nat.cast_add]; ring
      simpa [t] using tendsto_const_nhds.sub hinv
    have hseq_tend : Tendsto seq atTop (𝓝 p) := by
      have h3 : Tendsto (fun n ↦ f (t n * R₀)) atTop (𝓝 p.2.2) := by
        rw [hpz, ← hf_R₀]
        exact (hf_cont R₀ ⟨hR₀.le, le_rfl⟩).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            (by simpa using htlim.mul_const R₀)
            (Eventually.of_forall fun n ↦ ⟨(mul_pos (ht0 n) hR₀).le, by nlinarith [ht1 n]⟩))
      exact Tendsto.prodMk_nhds (by simpa using htlim.mul_const p.1)
        (Tendsto.prodMk_nhds (by simpa using htlim.mul_const p.2.1) h3)
    have hmem : ∀ n, levelSetHorizMeanCurv F (seq n) ∈ Icc δ H₀ := fun n ↦ by
      have hne_n : (seq n).1 ^ 2 + (seq n).2.1 ^ 2 ≠ 0 := by
        rw [← Real.sq_sqrt (by positivity : 0 ≤ (seq n).1 ^ 2 + (seq n).2.1 ^ 2), hseq_r n]
        exact pow_ne_zero 2 (mul_pos (ht0 n) hR₀).ne'
      have hxy_n : (seq n).1 ^ 2 + (seq n).2.1 ^ 2 < R₀ ^ 2 := by
        rw [← Real.sq_sqrt (by positivity : 0 ≤ (seq n).1 ^ 2 + (seq n).2.1 ^ 2), hseq_r n]
        exact pow_lt_pow_left₀ (by nlinarith [ht1 n]) (mul_pos (ht0 n) hR₀).le two_ne_zero
      have hfr_n : seq n ∈ frontier (axialDomain R₀ f) := by
        simpa [seq, hseq_r n] using
          mem_frontier_axialDomain_of_eq hR₀ hf_cont hf_pos hxy_n (Or.inl rfl)
      rw [levelSetHorizMeanCurv_eq_axialHorizMeanCurv hf_pos hf_cd (Or.inl rfl)
        (by rw [hseq_r n]; exact mul_pos (ht0 n) hR₀) (by rw [hseq_r n]; nlinarith [ht1 n])
        (by simp [seq, hseq_r n]) (hF2.contDiffAt (isOpen_offZAxis.mem_nhds hne_n))
        (hgrad _ hfr_n hne_n) (Eventually.of_forall hiff_all), hseq_r n]
      exact hcurv _ ⟨mul_pos (ht0 n) hR₀, by nlinarith [ht1 n]⟩
    exact isClosed_Icc.mem_of_tendsto (hcontH.tendsto.comp hseq_tend) (Eventually.of_forall hmem)
  · rcases eq_or_eq_neg_of_abs_eq hfr.2 with hz | hz
    · rw [levelSetHorizMeanCurv_eq_axialHorizMeanCurv hf_pos hf_cd (Or.inl rfl)
        hr0 hrlt (by simpa using hz) (hF2.contDiffAt (isOpen_offZAxis.mem_nhds hp_ne))
        (hgrad p hp hp_ne) (Eventually.of_forall hiff_all)]
      exact hcurv _ ⟨hr0, hrlt⟩
    · rw [levelSetHorizMeanCurv_eq_axialHorizMeanCurv hf_pos hf_cd (Or.inr rfl)
        hr0 hrlt (by simpa using hz) (hF2.contDiffAt (isOpen_offZAxis.mem_nhds hp_ne))
        (hgrad p hp hp_ne) (Eventually.of_forall hiff_all)]
      exact hcurv _ ⟨hr0, hrlt⟩

end LevelSetCurvature

/-! ### 2. Horizontal Calibration Class `ℬ` -/

section ClassB

/-- A domain `B ⊆ ℝ × ℝ × ℝ` belongs to the horizontal calibration class `ℬ` with curvature
bounds `0 ≤ δ ≤ H₀` if `B = axialDomain R₀ f` for a continuous profile `f` on `[0, R₀]` that is
positive on `[0, R₀)`, vanishes at `R₀`, is `C²` on `(0, R₀)` with integrable horizontal surface
density, and `B` is strictly parabolic starshaped with a defining function `F` that is `C²` away
from the vertical axis and satisfies `∇_ℍ F(p) ≠ 0` and `δ ≤ H_ℍ^F(p) ≤ H₀` on `∂B \ 𝒵`. -/
def IsClassB (B : Set (ℝ × ℝ × ℝ)) (δ H₀ : ℝ) : Prop :=
  0 ≤ δ ∧ δ ≤ H₀ ∧
    ∃ (R₀ : ℝ) (f : ℝ → ℝ) (F : ℝ × ℝ × ℝ → ℝ),
      0 < R₀ ∧ B = axialDomain R₀ f ∧
        ContinuousOn f (Icc 0 R₀) ∧ (∀ r ∈ Ico 0 R₀, 0 < f r) ∧ f R₀ = 0 ∧
        ContDiffOn ℝ 2 f (Ioo 0 R₀) ∧
        IntegrableOn (fun r ↦ r * √(deriv f r ^ 2 + r ^ 2 / 4)) (Ioo 0 R₀) volume ∧
        IsStrictlyParabolicStarshaped B F ∧
        ContDiffOn ℝ 2 F {p | p.1 ^ 2 + p.2.1 ^ 2 ≠ 0} ∧
        (∀ p ∈ frontier B, p.1 ^ 2 + p.2.1 ^ 2 ≠ 0 →
          horizGrad F p ≠ 0 ∧ δ ≤ levelSetHorizMeanCurv F p ∧ levelSetHorizMeanCurv F p ≤ H₀)

lemma isClassB_def (B : Set (ℝ × ℝ × ℝ)) (δ H₀ : ℝ) :
    IsClassB B δ H₀ =
      (0 ≤ δ ∧ δ ≤ H₀ ∧
        ∃ (R₀ : ℝ) (f : ℝ → ℝ) (F : ℝ × ℝ × ℝ → ℝ),
          0 < R₀ ∧ B = axialDomain R₀ f ∧
            ContinuousOn f (Icc 0 R₀) ∧ (∀ r ∈ Ico 0 R₀, 0 < f r) ∧ f R₀ = 0 ∧
            ContDiffOn ℝ 2 f (Ioo 0 R₀) ∧
            IntegrableOn (fun r ↦ r * √(deriv f r ^ 2 + r ^ 2 / 4)) (Ioo 0 R₀) volume ∧
            IsStrictlyParabolicStarshaped B F ∧
            ContDiffOn ℝ 2 F {p | p.1 ^ 2 + p.2.1 ^ 2 ≠ 0} ∧
            (∀ p ∈ frontier B, p.1 ^ 2 + p.2.1 ^ 2 ≠ 0 →
              horizGrad F p ≠ 0 ∧ δ ≤ levelSetHorizMeanCurv F p ∧
              levelSetHorizMeanCurv F p ≤ H₀)) := rfl

lemma isClassB_iff (B : Set (ℝ × ℝ × ℝ)) (δ H₀ : ℝ) :
    IsClassB B δ H₀ ↔
      0 ≤ δ ∧ δ ≤ H₀ ∧
        ∃ (R₀ : ℝ) (f : ℝ → ℝ) (F : ℝ × ℝ × ℝ → ℝ),
          0 < R₀ ∧ B = axialDomain R₀ f ∧
            ContinuousOn f (Icc 0 R₀) ∧ (∀ r ∈ Ico 0 R₀, 0 < f r) ∧ f R₀ = 0 ∧
            ContDiffOn ℝ 2 f (Ioo 0 R₀) ∧
            IntegrableOn (fun r ↦ r * √(deriv f r ^ 2 + r ^ 2 / 4)) (Ioo 0 R₀) volume ∧
            IsStrictlyParabolicStarshaped B F ∧
            ContDiffOn ℝ 2 F {p | p.1 ^ 2 + p.2.1 ^ 2 ≠ 0} ∧
            (∀ p ∈ frontier B, p.1 ^ 2 + p.2.1 ^ 2 ≠ 0 →
              horizGrad F p ≠ 0 ∧ δ ≤ levelSetHorizMeanCurv F p ∧
              levelSetHorizMeanCurv F p ≤ H₀) := Iff.rfl

/-- Widening the curvature bounds preserves membership in class `ℬ`. -/
theorem IsClassB.mono {B : Set (ℝ × ℝ × ℝ)} {δ H₀ δ' H₀' : ℝ} (hB : IsClassB B δ H₀)
    (hδ0 : 0 ≤ δ') (hδ : δ' ≤ δ) (hH : H₀ ≤ H₀') : IsClassB B δ' H₀' := by
  rcases hB with ⟨_, hδH₀, R₀, f, F, hR₀, hBeq, hfc, hfp, hfR, hf2, hint, hSt, hF2, hcurv⟩
  exact ⟨hδ0, hδ.trans (hδH₀.trans hH), R₀, f, F, hR₀, hBeq, hfc, hfp, hfR, hf2, hint, hSt, hF2,
    fun p hp hne ↦ let ⟨hg, h1, h2⟩ := hcurv p hp hne; ⟨hg, hδ.trans h1, h2.trans hH⟩⟩

/-- Every domain in class `ℬ` is an `ℍ`-Caccioppoli set. -/
theorem IsClassB.isCaccioppoliSet {B : Set (ℝ × ℝ × ℝ)} {δ H₀ : ℝ} (hB : IsClassB B δ H₀) :
    IsCaccioppoliSet B := by
  rcases hB with ⟨_, _, R₀, f, _, hR₀, hBeq, hfc, hfp, hfR, hf2, hint, _⟩
  rw [hBeq]
  refine ⟨(isOpen_axialDomain hR₀ hfc).measurableSet.nullMeasurableSet,
    (isBounded_axialDomain hR₀ hfc).measure_lt_top, ?_⟩
  rw [horizPerim_axialDomain hR₀ hfc hfp hfR (hf2.of_le (by decide)) hint]
  exact ENNReal.ofReal_lt_top

/-- Parabolic dilation invariance of class `ℬ`: for `μ > 0`, `IsClassB B δ H₀` implies
`IsClassB (symmDilation μ '' B) (δ / μ) (H₀ / μ)`. -/
theorem IsClassB.symmDilation {B : Set (ℝ × ℝ × ℝ)} {δ H₀ μ : ℝ} (hB : IsClassB B δ H₀)
    (hμ : 0 < μ) : IsClassB (Heisenberg.symmDilation μ '' B) (δ / μ) (H₀ / μ) := by
  rcases hB with ⟨hδ0, hδH₀, R₀, f, F, hR₀, hBeq, hfc, hfp, hfR, hf2, hint, hSt, hF2, hcurv⟩
  let R₀' : ℝ := μ * R₀
  let f' : ℝ → ℝ := fun r ↦ μ ^ 2 * f (r / μ)
  let F' : ℝ × ℝ × ℝ → ℝ := F ∘ Heisenberg.symmDilation μ⁻¹
  have hR₀' : 0 < R₀' := mul_pos hμ hR₀
  have hBeq' : Heisenberg.symmDilation μ '' B = axialDomain R₀' f' := by
    rw [hBeq]; exact axialDomain_symmDilation hμ R₀ f
  have hdil_inv : ∀ p, Heisenberg.symmDilation μ (Heisenberg.symmDilation μ⁻¹ p) = p := fun p ↦ by
    rw [symmDilation_symmDilation, mul_inv_cancel₀ hμ.ne', symmDilation_one]
  have hinv_dil : ∀ p, Heisenberg.symmDilation μ⁻¹ (Heisenberg.symmDilation μ p) = p := fun p ↦ by
    rw [symmDilation_symmDilation, inv_mul_cancel₀ hμ.ne', symmDilation_one]
  let hhomeo : (ℝ × ℝ × ℝ) ≃ₜ (ℝ × ℝ × ℝ) :=
    { toFun := Heisenberg.symmDilation μ, invFun := Heisenberg.symmDilation μ⁻¹
      left_inv := hinv_dil, right_inv := hdil_inv
      continuous_toFun := (dilCLM μ).continuous, continuous_invFun := (dilCLM μ⁻¹).continuous }
  have hFr' : frontier (Heisenberg.symmDilation μ '' B) = {p | F' p = 0} := by
    have himg : Heisenberg.symmDilation μ '' B = ⇑hhomeo '' B := rfl
    rw [himg, ← hhomeo.image_frontier, hSt.2.2.2.2.1]
    ext p; refine ⟨?_, fun hp ↦ ⟨Heisenberg.symmDilation μ⁻¹ p, hp, hdil_inv p⟩⟩
    rintro ⟨q, hq, rfl⟩
    change F (Heisenberg.symmDilation μ⁻¹ (Heisenberg.symmDilation μ q)) = 0
    rwa [hinv_dil]
  have hSt' : IsStrictlyParabolicStarshaped (Heisenberg.symmDilation μ '' B) F' := by
    refine ⟨hSt.1.comp ((dilCLM μ⁻¹).contDiff.of_le le_rfl), ?_,
      ⟨0, hSt.2.2.1, by simp [symmDilation_def]⟩, ?_, hFr', ?_⟩
    · change Bornology.IsBounded ((dilCLM μ) '' B)
      exact (dilCLM μ).lipschitzWith.isBounded_image hSt.2.1
    · ext p; simp only [mem_image, mem_ofPred_eq, Function.comp_apply, F']
      refine ⟨?_, fun hp ↦ ⟨Heisenberg.symmDilation μ⁻¹ p, by rw [hSt.2.2.2.1]; exact hp,
        hdil_inv p⟩⟩
      rintro ⟨q, hq, rfl⟩; rw [hinv_dil]; rwa [hSt.2.2.2.1] at hq
    · intro p hp
      have hqFr : Heisenberg.symmDilation μ⁻¹ p ∈ frontier B := by
        rw [hSt.2.2.2.2.1]; rw [hFr'] at hp; exact hp
      have hfd : fderiv ℝ F' p = (fderiv ℝ F (Heisenberg.symmDilation μ⁻¹ p)).comp (dilCLM μ⁻¹) :=
        ((hSt.1.differentiable one_ne_zero _).hasFDerivAt.comp p (dilCLM μ⁻¹).hasFDerivAt).fderiv
      rw [hfd, ContinuousLinearMap.comp_apply]
      have hpar : dilCLM μ⁻¹ (parabolicRadialField p) =
          parabolicRadialField (Heisenberg.symmDilation μ⁻¹ p) := by
        ext <;> simp [dilCLM, parabolicRadialField_def, symmDilation_def]; ring
      rw [hpar]; exact hSt.2.2.2.2.2 _ hqFr
  refine ⟨div_nonneg hδ0 hμ.le, div_le_div_of_nonneg_right hδH₀ hμ.le,
    R₀', f', F', hR₀', hBeq', ?_, ?_, ?_, ?_, ?_, hSt', ?_, ?_⟩
  · exact continuousOn_const.mul (hfc.comp (continuous_id.div_const μ).continuousOn fun r hr ↦
      ⟨div_nonneg hr.1 hμ.le, (div_le_iff₀ hμ).mpr (by simpa [R₀', mul_comm] using hr.2)⟩)
  · intro r hr; exact mul_pos (sq_pos_of_pos hμ) (hfp (r / μ)
      ⟨div_nonneg hr.1 hμ.le, (div_lt_iff₀ hμ).mpr (by simpa [R₀', mul_comm] using hr.2)⟩)
  · simp [f', R₀', mul_div_cancel_left₀ _ hμ.ne', hfR]
  · exact contDiffOn_const.mul (hf2.comp (contDiff_id.div_const μ).contDiffOn fun r hr ↦
      ⟨div_pos hr.1 hμ, (div_lt_iff₀ hμ).mpr (by simpa [R₀', mul_comm] using hr.2)⟩)
  · have hderiv_eq : ∀ r ∈ Ioo 0 R₀', deriv f' r = μ * deriv f (r / μ) := fun r hr ↦ by
      have hfd := ((hf2.contDiffAt (isOpen_Ioo.mem_nhds ⟨div_pos hr.1 hμ,
        (div_lt_iff₀ hμ).mpr (by simpa [R₀', mul_comm] using hr.2)⟩)).differentiableAt
          (by decide)).hasDerivAt
      have hc : HasDerivAt f' (μ ^ 2 * (deriv f (r / μ) * (1 / μ))) r :=
        (hfd.comp r ((hasDerivAt_id r).div_const μ)).const_mul (μ ^ 2)
      rw [hc.deriv]; field_simp [hμ.ne']
    let g : ℝ → ℝ := (Ioo 0 R₀).indicator (fun r ↦ r * √(deriv f r ^ 2 + r ^ 2 / 4))
    have hg_int : Integrable g volume := (integrable_indicator_iff measurableSet_Ioo).mpr hint
    have hg_div : Integrable (fun r ↦ g (r / μ)) volume :=
      (integrable_comp_div_iff g hμ.ne').mpr hg_int
    have hg_on : IntegrableOn (fun r ↦ μ ^ 2 * g (r / μ)) (Ioo 0 R₀') volume :=
      (hg_div.const_mul (μ ^ 2)).integrableOn
    refine hg_on.congr_fun (fun r hr ↦ ?_) measurableSet_Ioo
    have hr0 : r / μ ∈ Ioo 0 R₀ :=
      ⟨div_pos hr.1 hμ, (div_lt_iff₀ hμ).mpr (by simpa [R₀', mul_comm] using hr.2)⟩
    dsimp only [g]; rw [indicator_of_mem hr0, hderiv_eq r hr]
    have hsq_eq : (μ * deriv f (r / μ)) ^ 2 + r ^ 2 / 4 =
        μ ^ 2 * (deriv f (r / μ) ^ 2 + (r / μ) ^ 2 / 4) := by field_simp [hμ.ne']
    rw [hsq_eq, Real.sqrt_mul (sq_nonneg μ), Real.sqrt_sq hμ.le]; field_simp [hμ.ne']
  · refine hF2.comp ((dilCLM μ⁻¹).contDiff.contDiffOn) fun p hp ↦ ?_
    rw [mem_ofPred_eq] at hp ⊢
    rw [symmDilation_def]; dsimp only
    rw [show (μ⁻¹ * p.1) ^ 2 + (μ⁻¹ * p.2.1) ^ 2 = (μ⁻¹) ^ 2 * (p.1 ^ 2 + p.2.1 ^ 2) by ring]
    exact mul_ne_zero (pow_ne_zero 2 (inv_ne_zero hμ.ne')) hp
  · intro p hp hne
    have hqFr : Heisenberg.symmDilation μ⁻¹ p ∈ frontier B := by
      rw [hSt.2.2.2.2.1]; rw [hFr'] at hp; exact hp
    have hq_ne : (Heisenberg.symmDilation μ⁻¹ p).1 ^ 2 +
        (Heisenberg.symmDilation μ⁻¹ p).2.1 ^ 2 ≠ 0 := by
      rw [symmDilation_def]; dsimp only
      rw [show (μ⁻¹ * p.1) ^ 2 + (μ⁻¹ * p.2.1) ^ 2 = (μ⁻¹) ^ 2 * (p.1 ^ 2 + p.2.1 ^ 2) by ring]
      exact mul_ne_zero (pow_ne_zero 2 (inv_ne_zero hμ.ne')) hne
    obtain ⟨hq_grad, hq_lo, hq_hi⟩ := hcurv _ hqFr hq_ne
    have hF2q := hF2.contDiffAt (isOpen_offZAxis.mem_nhds hq_ne)
    refine ⟨?_, ?_, ?_⟩
    · rw [show horizGrad F' p = μ⁻¹ • horizGrad F (Heisenberg.symmDilation μ⁻¹ p) from
        Prod.ext (derivX_comp_symmDilation μ⁻¹ p (hF2q.differentiableAt (by decide)))
          (derivY_comp_symmDilation μ⁻¹ p (hF2q.differentiableAt (by decide)))]
      exact smul_ne_zero (inv_ne_zero hμ.ne') hq_grad
    · rw [levelSetHorizMeanCurv_comp_symmDilation (inv_pos.mpr hμ) hF2q hq_grad, inv_mul_eq_div]
      exact div_le_div_of_nonneg_right hq_lo hμ.le
    · rw [levelSetHorizMeanCurv_comp_symmDilation (inv_pos.mpr hμ) hF2q hq_grad, inv_mul_eq_div]
      exact div_le_div_of_nonneg_right hq_hi hμ.le

/-- Negative witness: the empty set never belongs to class `ℬ`. -/
theorem not_isClassB_empty (δ H₀ : ℝ) : ¬ IsClassB ∅ δ H₀ := by
  rintro ⟨_, _, _, _, F, _, _, _, _, _, _, _, hSt, _⟩
  exact not_isStrictlyParabolicStarshaped_empty F hSt

/-- Negative witness: a Euclidean ball `{p | x² + y² + z² < R²}` (`R > 0`) never belongs to
class `ℬ` (its horizontal mean curvature blows up like `2 / r` near the vertical axis). -/
theorem not_isClassB_eucBall {R : ℝ} (hR : 0 < R) (δ H₀ : ℝ) :
    ¬ IsClassB {p : ℝ × ℝ × ℝ | p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 < R ^ 2} δ H₀ := by
  rintro ⟨_, _, R₀, f, F, hR₀, hBeq, hfc, hfp, _, hf2, _, hSt, hF2, hcurv⟩
  have hR_eq : R₀ = R := by
    refine le_antisymm (not_lt.mp fun hlt ↦ ?_) (not_lt.mp fun hlt ↦ ?_)
    · have hmem : (R, 0, 0) ∈ axialDomain R₀ f := by
        rw [mem_axialDomain_iff, show √(R ^ 2 + 0 ^ 2) = R by simpa using Real.sqrt_sq hR.le]
        exact ⟨by nlinarith, by simpa using hfp R ⟨hR.le, hlt⟩⟩
      rw [← hBeq, mem_ofPred_eq] at hmem; linarith
    · have hmem : (R₀, 0, 0) ∈ {p : ℝ × ℝ × ℝ | p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 < R ^ 2} := by
        rw [mem_ofPred_eq]; nlinarith
      rw [hBeq, mem_axialDomain_iff] at hmem; linarith [hmem.1]
  subst hR_eq
  have hf_eq : ∀ r ∈ Ioo 0 R₀, f r = eucBallProfile R₀ r := fun r hr ↦ by
    have hr_sq : √(r ^ 2 + 0 ^ 2) = r := by simpa using Real.sqrt_sq hr.1.le
    refine le_antisymm (not_lt.mp fun hlt ↦ ?_) (not_lt.mp fun hlt ↦ ?_)
    · let z := (eucBallProfile R₀ r + f r) / 2
      have hz_nn : 0 ≤ z := by
        dsimp [z]; linarith [Real.sqrt_nonneg (R₀ ^ 2 - r ^ 2), hfp r ⟨hr.1.le, hr.2⟩,
          eucBallProfile_def R₀ r]
      have hmem : (r, 0, z) ∈ axialDomain R₀ f := by
        rw [mem_axialDomain_iff, hr_sq, abs_of_nonneg hz_nn]
        exact ⟨by nlinarith [hr.1, hr.2], by dsimp [z]; linarith⟩
      rw [← hBeq, mem_ofPred_eq] at hmem
      have hsq : eucBallProfile R₀ r ^ 2 < z ^ 2 :=
        pow_lt_pow_left₀ (by dsimp [z]; linarith)
          (by rw [eucBallProfile_def]; exact Real.sqrt_nonneg _) two_ne_zero
      rw [eucBallProfile_def, Real.sq_sqrt (by nlinarith [hr.1, hr.2])] at hsq
      have hmem' : r ^ 2 + 0 ^ 2 + z ^ 2 < R₀ ^ 2 := hmem
      nlinarith
    · have hpos_euc : 0 < eucBallProfile R₀ r := by
        rw [eucBallProfile_def]; exact Real.sqrt_pos.mpr (by nlinarith [hr.1, hr.2])
      let z := (max (f r) 0 + eucBallProfile R₀ r) / 2
      have hz_nn : 0 ≤ z := by dsimp [z]; linarith [le_max_right (f r) 0, hpos_euc]
      have hz_lt : z < eucBallProfile R₀ r := by
        dsimp [z]; linarith [max_lt hlt hpos_euc]
      have hmem : (r, 0, z) ∈ {p : ℝ × ℝ × ℝ | p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 < R₀ ^ 2} := by
        rw [mem_ofPred_eq]
        have hsq : z ^ 2 < R₀ ^ 2 - r ^ 2 := by
          rw [← Real.sq_sqrt (by nlinarith [hr.1, hr.2] : 0 ≤ R₀ ^ 2 - r ^ 2)]
          exact pow_lt_pow_left₀ (by simpa [eucBallProfile_def] using hz_lt) hz_nn two_ne_zero
        linarith
      rw [hBeq, mem_axialDomain_iff, hr_sq, abs_of_nonneg hz_nn] at hmem
      dsimp [z] at hmem; linarith [le_max_left (f r) 0]
  have hcurv_eq :
      ∀ r ∈ Ioo 0 R₀, axialHorizMeanCurv f r = axialHorizMeanCurv (eucBallProfile R₀) r :=
    fun r hr ↦ by
      have hev : f =ᶠ[𝓝 r] eucBallProfile R₀ :=
        Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hr) fun t ht ↦ hf_eq t ht
      have hev' : deriv f =ᶠ[𝓝 r] deriv (eucBallProfile R₀) :=
        Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hr) fun t ht ↦
          Filter.EventuallyEq.deriv_eq
            (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht) fun u hu ↦ hf_eq u hu)
      rw [axialHorizMeanCurv_def, axialHorizMeanCurv_def, hev.deriv_eq, hev'.deriv_eq]
  have hbound : ∀ r ∈ Ioo 0 R₀, axialHorizMeanCurv (eucBallProfile R₀) r ≤ H₀ := fun r hr ↦ by
    let p : ℝ × ℝ × ℝ := (r, 0, 1 * f √(r ^ 2 + 0 ^ 2))
    have hp_ne : p.1 ^ 2 + p.2.1 ^ 2 ≠ 0 := by simp [p, hr.1.ne']
    have hp_fr : p ∈ frontier {p : ℝ × ℝ × ℝ | p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 < R₀ ^ 2} := by
      rw [hBeq]
      exact mem_frontier_axialDomain_of_eq hR₀ hfc hfp (by nlinarith [hr.1, hr.2]) (Or.inl rfl)
    obtain ⟨hgp, _, hle⟩ := hcurv p hp_fr hp_ne
    have hr_sq : √(p.1 ^ 2 + p.2.1 ^ 2) = r := by simp [p, Real.sqrt_sq hr.1.le]
    have hmeq := levelSetHorizMeanCurv_eq_axialHorizMeanCurv hfp hf2 (Or.inl rfl)
      (by rw [hr_sq]; exact hr.1) (by rw [hr_sq]; exact hr.2) (by simp [p])
      (hF2.contDiffAt (isOpen_offZAxis.mem_nhds hp_ne)) hgp
      (Eventually.of_forall fun q ↦ by rw [← hBeq, hSt.2.2.2.1]; rfl)
    rw [hr_sq] at hmeq; linarith [hcurv_eq r hr]
  have h4pos : 0 < 4 + R₀ ^ 2 := by positivity
  have hH₀_nn : 0 ≤ H₀ := by
    have he := axialHorizMeanCurv_eucBallProfile_ge (R := R₀) (r := R₀ / 2)
      (by positivity) (by linarith)
    have hb := hbound (R₀ / 2) ⟨by positivity, by linarith⟩
    have : 0 < 2 / (R₀ * √(4 + R₀ ^ 2)) := by positivity
    linarith
  let r : ℝ := min (R₀ / 2) (1 / (H₀ * (4 + R₀ ^ 2) ^ ((3 : ℝ) / 2) + 1))
  have hden_pos : 0 < H₀ * (4 + R₀ ^ 2) ^ ((3 : ℝ) / 2) + 1 := by positivity
  have hr_pos : 0 < r := lt_min (by positivity) (by positivity)
  have hr_lt : r < R₀ := (min_le_left _ _).trans_lt (by linarith)
  have hle := hbound r ⟨hr_pos, hr_lt⟩
  rw [axialHorizMeanCurv_eucBallProfile hr_pos hr_lt] at hle
  have h4r_pos : 0 < 4 + R₀ ^ 2 - r ^ 2 := by nlinarith
  have hpow_le : (4 + R₀ ^ 2 - r ^ 2) ^ ((3 : ℝ) / 2) ≤ (4 + R₀ ^ 2) ^ ((3 : ℝ) / 2) :=
    Real.rpow_le_rpow h4r_pos.le (by linarith [sq_nonneg r]) (by norm_num)
  have hbig : (2 * (4 + R₀ ^ 2)) / (r * (4 + R₀ ^ 2) ^ ((3 : ℝ) / 2)) ≤ H₀ :=
    le_trans (div_le_div_of_nonneg_left (by positivity)
      (mul_pos hr_pos (Real.rpow_pos_of_pos h4r_pos _))
      (mul_le_mul_of_nonneg_left hpow_le hr_pos.le)) hle
  have hmul_le : r * (H₀ * (4 + R₀ ^ 2) ^ ((3 : ℝ) / 2)) < 1 := by
    have h1 := mul_le_mul_of_nonneg_right (min_le_right _ _ :
      r ≤ 1 / (H₀ * (4 + R₀ ^ 2) ^ ((3 : ℝ) / 2) + 1)) hden_pos.le
    rw [one_div_mul_cancel hden_pos.ne'] at h1; nlinarith [hr_pos]
  rw [div_le_iff₀ (mul_pos hr_pos (Real.rpow_pos_of_pos h4pos _))] at hbig
  linarith [sq_nonneg R₀]

end ClassB

end Heisenberg
