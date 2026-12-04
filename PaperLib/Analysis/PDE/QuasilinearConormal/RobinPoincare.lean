module

public import PaperLib.Analysis.PDE.QuasilinearConormal.HolderSpaces
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Robin Eigenvalue Root, Cotangent Range Bounds, and Sharp Robin–Poincaré Inequality

Transcendental eigenvalue theory and sharp one-dimensional spectral Poincaré inequality on `[0, 1]`
associated with mixed Dirichlet–Robin boundary conditions `φ(0) = 0`, `φ'(1) + k φ(1) = 0`
(`k > 0`).

## Main definitions

* `PaperLib.QuasilinearConormal.robinEigenRoot`: principal Robin eigenvalue root `ξ ∈ (0, π / 2)`
  solving `ξ * tan ξ = k`.

## Main results

* `PaperLib.QuasilinearConormal.existsUnique_robinEigenRoot`,
  `PaperLib.QuasilinearConormal.strictMonoOn_robinEigenRoot`: existence, uniqueness, and strict
  monotonicity of the principal Robin eigenvalue root.
* `PaperLib.QuasilinearConormal.one_lt_sq_add_mul_cot`,
  `PaperLib.QuasilinearConormal.sq_add_mul_cot_lt_pi_sq_div_four`: strict two-sided bounds
  `1 < η ^ 2 + η * cot η < π ^ 2 / 4` on `(0, π / 2)`.
* `PaperLib.QuasilinearConormal.robin_poincare_ineq`,
  `PaperLib.QuasilinearConormal.robin_poincare_eq_sin`: sharp Robin–Poincaré inequality
  `∫_0^1 φ(x)^2 dx + φ(1)^2 / k ≤ (1 / ξ^2) * ∫_0^1 φ'(x)^2 dx` for `φ ∈ C^1([0, 1])` vanishing
  at `0`, with equality along `x ↦ c * sin(ξ * x)`.

## References

* M. Levitin and L. Parnovski, *On the principal eigenvalue of a Robin problem with a large
  parameter*, Math. Nachr. **281** (2008), no. 2, 272–281, `doi:10.1002/mana.200510600`.
* A. Zettl, *Sturm–Liouville Theory*, Mathematical Surveys and Monographs, vol. 121, American
  Mathematical Society, 2010, `doi:10.1090/surv/121`.
* H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*, Springer,
  New York, 2010, `doi:10.1007/978-0-387-70914-7`.
-/

public section

namespace PaperLib.QuasilinearConormal

open Set Filter
open scoped Topology

/-! ### Transcendental Robin eigenvalue root -/

section EigenRoot

private lemma cos_pos_of_mem_Ico_zero_pi_div_two {η : ℝ} (hη : η ∈ Set.Ico 0 (Real.pi / 2)) :
    0 < Real.cos η :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [hη.1, Real.pi_pos], hη.2⟩

private lemma hasDerivAt_mul_tan {η : ℝ} (hη : η ∈ Set.Ico 0 (Real.pi / 2)) :
    HasDerivAt (fun x ↦ x * Real.tan x) (Real.tan η + η / Real.cos η ^ 2) η := by
  have hcos : Real.cos η ≠ 0 := (cos_pos_of_mem_Ico_zero_pi_div_two hη).ne'
  simpa [div_eq_mul_inv] using (hasDerivAt_id' η).fun_mul (Real.hasDerivAt_tan hcos)

private lemma continuousOn_mul_tan :
    ContinuousOn (fun x ↦ x * Real.tan x) (Set.Ico 0 (Real.pi / 2)) :=
  fun _ hx ↦ (hasDerivAt_mul_tan hx).continuousAt.continuousWithinAt

private lemma strictMonoOn_mul_tan :
    StrictMonoOn (fun x ↦ x * Real.tan x) (Set.Ico 0 (Real.pi / 2)) := by
  refine strictMonoOn_of_deriv_pos (convex_Ico 0 (Real.pi / 2)) continuousOn_mul_tan fun η hη ↦ ?_
  rw [interior_Ico] at hη
  have hmem : η ∈ Set.Ico 0 (Real.pi / 2) := ⟨hη.1.le, hη.2⟩
  rw [(hasDerivAt_mul_tan hmem).deriv]
  have hsin : 0 < Real.sin η := Real.sin_pos_of_pos_of_lt_pi hη.1 (by linarith [hη.2, Real.pi_pos])
  have hcos : 0 < Real.cos η := cos_pos_of_mem_Ico_zero_pi_div_two hmem
  have htan : 0 < Real.tan η := by
    rw [Real.tan_eq_sin_div_cos]
    exact div_pos hsin hcos
  exact add_pos htan (div_pos hη.1 (sq_pos_of_pos hcos))

private lemma exists_robinEigenRoot_upper {k : ℝ} (hk : 0 < k) :
    ∃ η₁ ∈ Set.Ioo 0 (Real.pi / 2), k < η₁ * Real.tan η₁ := by
  let δ : ℝ := min (Real.pi / 4) (Real.pi / (8 * k + 8))
  have hδ_pos : 0 < δ := lt_min (by linarith [Real.pi_pos]) (div_pos Real.pi_pos (by linarith))
  have hδ_le_quarter : δ ≤ Real.pi / 4 := min_le_left _ _
  have hδ_le_bound : δ ≤ Real.pi / (8 * k + 8) := min_le_right _ _
  let η₁ : ℝ := Real.pi / 2 - δ
  have hη₁_ge : Real.pi / 4 ≤ η₁ := by dsimp [η₁]; linarith
  have hη₁_pos : 0 < η₁ := lt_of_lt_of_le (by linarith [Real.pi_pos]) hη₁_ge
  have hη₁_lt : η₁ < Real.pi / 2 := by dsimp [η₁]; linarith
  have hcos_eq : Real.cos η₁ = Real.sin δ := Real.cos_pi_div_two_sub δ
  have hsin_eq : Real.sin η₁ = Real.cos δ := Real.sin_pi_div_two_sub δ
  have hsinδ_pos : 0 < Real.sin δ :=
    Real.sin_pos_of_pos_of_lt_pi hδ_pos (by linarith [hδ_le_quarter, Real.pi_pos])
  have hsinδ_le : Real.sin δ ≤ δ := Real.sin_le hδ_pos.le
  have hcos_quarter_lt : (1 / 2 : ℝ) < Real.cos (Real.pi / 4) := by
    rw [Real.cos_pi_div_four]
    have hsqrt : (1 : ℝ) < Real.sqrt 2 := by
      simpa using Real.sqrt_lt_sqrt zero_le_one (by norm_num : (1 : ℝ) < 2)
    linarith
  have hsinη₁_gt : (1 / 2 : ℝ) < Real.sin η₁ := by
    rw [hsin_eq]
    exact hcos_quarter_lt.trans_le
      (Real.cos_le_cos_of_nonneg_of_le_pi hδ_pos.le (by linarith [Real.pi_pos]) hδ_le_quarter)
  have hnum_gt : Real.pi / 8 < η₁ * Real.sin η₁ := by
    have h1 : (Real.pi / 4) * (1 / 2 : ℝ) < η₁ * Real.sin η₁ :=
      mul_lt_mul' hη₁_ge hsinη₁_gt (by norm_num) hη₁_pos
    linarith
  have hbound : k < Real.pi / (8 * δ) := by
    have hmul : δ * (8 * k + 8) ≤ Real.pi := (le_div_iff₀ (by linarith)).mp hδ_le_bound
    have hlt : k * (8 * δ) < Real.pi := by nlinarith
    exact (lt_div_iff₀ (by positivity)).mpr hlt
  have hdiv_gt : Real.pi / (8 * δ) < η₁ * Real.tan η₁ := by
    rw [Real.tan_eq_sin_div_cos, ← mul_div_assoc, hcos_eq]
    have hstep1 : Real.pi / (8 * δ) ≤ Real.pi / (8 * Real.sin δ) :=
      div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) (by linarith)
    have hstep2 : Real.pi / (8 * Real.sin δ) < (η₁ * Real.sin η₁) / Real.sin δ := by
      rw [show Real.pi / (8 * Real.sin δ) = (Real.pi / 8) / Real.sin δ by ring]
      exact div_lt_div_of_pos_right hnum_gt hsinδ_pos
    exact hstep1.trans_lt hstep2
  exact ⟨η₁, ⟨hη₁_pos, hη₁_lt⟩, hbound.trans hdiv_gt⟩

/-- For every `k > 0`, there exists a unique `ξ ∈ (0, π / 2)` solving `ξ * Real.tan ξ = k`. -/
theorem existsUnique_robinEigenRoot {k : ℝ} (hk : 0 < k) :
    ∃! ξ : ℝ, ξ ∈ Set.Ioo 0 (Real.pi / 2) ∧ ξ * Real.tan ξ = k := by
  obtain ⟨η₁, hη₁, hk_lt⟩ := exists_robinEigenRoot_upper hk
  have hsub : Set.Icc 0 η₁ ⊆ Set.Ico 0 (Real.pi / 2) := Set.Icc_subset_Ico_right hη₁.2
  have h0 : (0 : ℝ) * Real.tan 0 = 0 := by simp
  obtain ⟨ξ, hξ_icc, hξ_eq⟩ := intermediate_value_Icc hη₁.1.le (continuousOn_mul_tan.mono hsub)
    ⟨by linarith [h0], hk_lt.le⟩
  have hξ_ne_zero : ξ ≠ 0 := by
    rintro rfl
    linarith [h0]
  have hξ_ioo : ξ ∈ Set.Ioo 0 (Real.pi / 2) :=
    ⟨lt_of_le_of_ne hξ_icc.1 hξ_ne_zero.symm, lt_of_le_of_lt hξ_icc.2 hη₁.2⟩
  refine ⟨ξ, ⟨hξ_ioo, hξ_eq⟩, fun ζ hζ ↦ ?_⟩
  exact strictMonoOn_mul_tan.injOn ⟨hζ.1.1.le, hζ.1.2⟩ ⟨hξ_ioo.1.le, hξ_ioo.2⟩
    (hζ.2.trans hξ_eq.symm)

/-- The unique Robin eigenvalue root `ξ ∈ (0, π / 2)` satisfying `ξ * Real.tan ξ = k` for `k > 0`
(defaulting to `0` when `k ≤ 0`). -/
noncomputable def robinEigenRoot (k : ℝ) : ℝ :=
  if hk : 0 < k then Classical.choose (existsUnique_robinEigenRoot hk).exists else 0

/-- Definitional unfolding of `robinEigenRoot`. -/
theorem robinEigenRoot_def (k : ℝ) :
    robinEigenRoot k =
      if hk : 0 < k then Classical.choose (existsUnique_robinEigenRoot hk).exists else 0 := by
  rfl

/-- For `k > 0`, `robinEigenRoot k` lies in the open interval `(0, π / 2)`. -/
theorem robinEigenRoot_mem_Ioo {k : ℝ} (hk : 0 < k) :
    robinEigenRoot k ∈ Set.Ioo 0 (Real.pi / 2) := by
  rw [robinEigenRoot_def, dite_eq_left hk]
  exact (Classical.choose_spec (existsUnique_robinEigenRoot hk).exists).1

/-- For `k > 0`, `robinEigenRoot k` is strictly positive. -/
theorem robinEigenRoot_pos {k : ℝ} (hk : 0 < k) : 0 < robinEigenRoot k :=
  (robinEigenRoot_mem_Ioo hk).1

/-- For `k > 0`, `robinEigenRoot k` is strictly less than `π / 2`. -/
theorem robinEigenRoot_lt_pi_div_two {k : ℝ} (hk : 0 < k) : robinEigenRoot k < Real.pi / 2 :=
  (robinEigenRoot_mem_Ioo hk).2

/-- For `k > 0`, `robinEigenRoot k` satisfies `ξ * Real.tan ξ = k`. -/
theorem robinEigenRoot_mul_tan_eq {k : ℝ} (hk : 0 < k) :
    robinEigenRoot k * Real.tan (robinEigenRoot k) = k := by
  rw [robinEigenRoot_def, dite_eq_left hk]
  exact (Classical.choose_spec (existsUnique_robinEigenRoot hk).exists).2

/-- Uniqueness characterization: any `ξ ∈ (0, π / 2)` solving `ξ * Real.tan ξ = k` equals
`robinEigenRoot k`. -/
theorem robinEigenRoot_eq_of_mem_Ioo {k ξ : ℝ} (hk : 0 < k) (hξ : ξ ∈ Set.Ioo 0 (Real.pi / 2))
    (heq : ξ * Real.tan ξ = k) : robinEigenRoot k = ξ :=
  ((existsUnique_robinEigenRoot hk).unique ⟨robinEigenRoot_mem_Ioo hk, robinEigenRoot_mul_tan_eq hk⟩
    ⟨hξ, heq⟩)

/-- `robinEigenRoot` is strictly increasing on `(0, ∞)`. -/
theorem strictMonoOn_robinEigenRoot : StrictMonoOn robinEigenRoot (Set.Ioi 0) := by
  intro k₁ hk₁ k₂ hk₂ hlt
  by_contra! hle
  have h1 : robinEigenRoot k₁ ∈ Set.Ico 0 (Real.pi / 2) :=
    ⟨(robinEigenRoot_pos hk₁).le, robinEigenRoot_lt_pi_div_two hk₁⟩
  have h2 : robinEigenRoot k₂ ∈ Set.Ico 0 (Real.pi / 2) :=
    ⟨(robinEigenRoot_pos hk₂).le, robinEigenRoot_lt_pi_div_two hk₂⟩
  have hmon := strictMonoOn_mul_tan.monotoneOn h2 h1 hle
  rw [robinEigenRoot_mul_tan_eq hk₂, robinEigenRoot_mul_tan_eq hk₁] at hmon
  linarith

end EigenRoot

/-! ### Cotangent range bounds -/

section CotangentBounds

private noncomputable def cotAux (η : ℝ) : ℝ :=
  if η = 0 then 1 else η ^ 2 + η * Real.cot η

private lemma cotAux_zero : cotAux 0 = 1 := ite_eq_left rfl

private lemma cotAux_eq_of_ne_zero {η : ℝ} (hη : η ≠ 0) :
    cotAux η = η ^ 2 + η * Real.cot η :=
  ite_eq_right hη

private lemma cotAux_pi_div_two : cotAux (Real.pi / 2) = Real.pi ^ 2 / 4 := by
  rw [cotAux_eq_of_ne_zero (by positivity)]
  have hcot : Real.cot (Real.pi / 2) = 0 := by
    rw [Real.cot_eq_cos_div_sin, Real.cos_pi_div_two, zero_div]
  rw [hcot]
  ring

private lemma tendsto_cotAux_nhdsNE_zero :
    Tendsto cotAux (𝓝[≠] 0) (𝓝 1) := by
  have hsin_div : Tendsto (fun x : ℝ ↦ Real.sin x / x) (𝓝[≠] 0) (𝓝 1) := by
    have hd := (Real.hasDerivAt_sin 0).tendsto_slope_zero
    simpa [smul_eq_mul, div_eq_inv_mul] using hd
  have hdiv_sin : Tendsto (fun x : ℝ ↦ x / Real.sin x) (𝓝[≠] 0) (𝓝 1) := by
    have hinv := hsin_div.inv₀ one_ne_zero
    rw [inv_one] at hinv
    refine hinv.congr' (eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun x hx ↦ ?_))
    simp only [Set.mem_compl_singleton_iff] at hx
    rw [inv_div]
  have hlim : Tendsto (fun x : ℝ ↦ x ^ 2 + (x / Real.sin x) * Real.cos x) (𝓝[≠] 0) (𝓝 1) := by
    have hsq : Tendsto (fun x : ℝ ↦ x ^ 2) (𝓝[≠] 0) (𝓝 (0 ^ 2)) :=
      ((continuous_pow 2).tendsto 0).mono_left nhdsWithin_le_nhds
    have hcos : Tendsto Real.cos (𝓝[≠] 0) (𝓝 (Real.cos 0)) :=
      (Real.continuous_cos.tendsto 0).mono_left nhdsWithin_le_nhds
    simpa using hsq.add (hdiv_sin.mul hcos)
  refine hlim.congr' (eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun x hx ↦ ?_))
  simp only [Set.mem_compl_singleton_iff] at hx
  rw [cotAux_eq_of_ne_zero hx, Real.cot_eq_cos_div_sin]
  ring

private lemma continuousOn_cotAux :
    ContinuousOn cotAux (Set.Icc 0 (Real.pi / 2)) := by
  intro η hη
  rcases eq_or_lt_of_le hη.1 with rfl | hη₀
  · have hcat : ContinuousAt cotAux 0 :=
      continuousAt_iff_punctured_nhds.mpr (by rw [cotAux_zero]; exact tendsto_cotAux_nhdsNE_zero)
    exact hcat.continuousWithinAt
  · have hsin : Real.sin η ≠ 0 :=
      (Real.sin_pos_of_pos_of_lt_pi hη₀ (by linarith [hη.2, Real.pi_pos])).ne'
    have hcat : ContinuousAt (fun x ↦ x ^ 2 + x * (Real.cos x / Real.sin x)) η := by
      fun_prop (disch := assumption)
    have heq : (fun x ↦ x ^ 2 + x * (Real.cos x / Real.sin x)) =ᶠ[𝓝 η] cotAux :=
      Filter.eventually_of_mem (Ioi_mem_nhds hη₀) fun x (hx : 0 < x) ↦ by
        rw [cotAux_eq_of_ne_zero hx.ne', Real.cot_eq_cos_div_sin]
    exact (hcat.congr_of_eventuallyEq heq.symm).continuousWithinAt

private lemma hasDerivAt_cotAux {η : ℝ} (hη₀ : 0 < η) (hη₁ : η < Real.pi / 2) :
    HasDerivAt cotAux (((1 / 2) * Real.sin (2 * η) - η * Real.cos (2 * η)) / Real.sin η ^ 2) η := by
  have hsin : Real.sin η ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi hη₀ (by linarith [hη₁, Real.pi_pos])).ne'
  have hsq : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * η) η := by
    have h1 : HasDerivAt (fun x : ℝ ↦ x * x) (2 * η) η :=
      ((hasDerivAt_id' η).fun_mul (hasDerivAt_id' η)).congr_deriv (by ring)
    simpa only [sq] using h1
  have hquot : HasDerivAt (fun x ↦ Real.cos x / Real.sin x)
      ((-Real.sin η * Real.sin η - Real.cos η * Real.cos η) / Real.sin η ^ 2) η :=
    (Real.hasDerivAt_cos η).div (Real.hasDerivAt_sin η) hsin
  have hraw : HasDerivAt (fun x ↦ x ^ 2 + x * (Real.cos x / Real.sin x))
      (2 * η + (1 * (Real.cos η / Real.sin η) +
        η * ((-Real.sin η * Real.sin η - Real.cos η * Real.cos η) / Real.sin η ^ 2))) η :=
    hsq.add ((hasDerivAt_id' η).fun_mul hquot)
  have heq : (fun x ↦ x ^ 2 + x * (Real.cos x / Real.sin x)) =ᶠ[𝓝 η] cotAux :=
    Filter.eventually_of_mem (Ioi_mem_nhds hη₀) fun x (hx : 0 < x) ↦ by
      rw [cotAux_eq_of_ne_zero hx.ne', Real.cot_eq_cos_div_sin]
  refine (hraw.congr_of_eventuallyEq heq.symm).congr_deriv ?_
  rw [Real.sin_two_mul, Real.cos_two_mul]
  field_simp [hsin]
  nlinarith [Real.sin_sq_add_cos_sq η]

private lemma deriv_cotAux_pos {η : ℝ} (hη₀ : 0 < η) (hη₁ : η < Real.pi / 2) :
    0 < deriv cotAux η := by
  let g : ℝ → ℝ := fun x ↦ (1 / 2) * Real.sin (2 * x) - x * Real.cos (2 * x)
  have hg_deriv : ∀ x : ℝ, HasDerivAt g (2 * x * Real.sin (2 * x)) x := fun x ↦ by
    have h2 : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 x := by simpa using (hasDerivAt_id' x).const_mul 2
    have hsin2 : HasDerivAt (fun t : ℝ ↦ Real.sin (2 * t)) (Real.cos (2 * x) * 2) x :=
      (Real.hasDerivAt_sin (2 * x)).comp x h2
    have hcos2 : HasDerivAt (fun t : ℝ ↦ Real.cos (2 * t)) (-Real.sin (2 * x) * 2) x :=
      (Real.hasDerivAt_cos (2 * x)).comp x h2
    exact ((hsin2.const_mul (1 / 2)).sub ((hasDerivAt_id' x).fun_mul hcos2)).congr_deriv (by ring)
  have hg_mono : StrictMonoOn g (Set.Icc 0 (Real.pi / 2)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 (Real.pi / 2))
      (fun x _ ↦ (hg_deriv x).continuousAt.continuousWithinAt) fun x hx ↦ ?_
    rw [interior_Icc] at hx
    rw [(hg_deriv x).deriv]
    have hsin2 : 0 < Real.sin (2 * x) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [hx.1]) (by linarith [hx.2])
    exact mul_pos (mul_pos two_pos hx.1) hsin2
  have hg_pos : 0 < g η := by
    have hg0 : g 0 = 0 := by simp [g]
    rw [← hg0]
    exact hg_mono ⟨le_rfl, by linarith [Real.pi_pos]⟩ ⟨hη₀.le, hη₁.le⟩ hη₀
  have hsin_sq : 0 < Real.sin η ^ 2 :=
    sq_pos_of_pos (Real.sin_pos_of_pos_of_lt_pi hη₀ (by linarith [hη₁, Real.pi_pos]))
  rw [(hasDerivAt_cotAux hη₀ hη₁).deriv]
  exact div_pos hg_pos hsin_sq

private lemma strictMonoOn_cotAux :
    StrictMonoOn cotAux (Set.Icc 0 (Real.pi / 2)) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 (Real.pi / 2)) continuousOn_cotAux fun η hη ↦ ?_
  rw [interior_Icc] at hη
  exact deriv_cotAux_pos hη.1 hη.2

/-- Strict lower bound `1 < η ^ 2 + η * Real.cot η` for all `η ∈ (0, π / 2)`. -/
theorem one_lt_sq_add_mul_cot {η : ℝ} (hη₀ : 0 < η) (hη₁ : η < Real.pi / 2) :
    1 < η ^ 2 + η * Real.cot η := by
  have h := strictMonoOn_cotAux ⟨le_rfl, by linarith [Real.pi_pos]⟩ ⟨hη₀.le, hη₁.le⟩ hη₀
  rwa [cotAux_zero, cotAux_eq_of_ne_zero hη₀.ne'] at h

/-- Strict upper bound `η ^ 2 + η * Real.cot η < π ^ 2 / 4` for all `η ∈ (0, π / 2)`. -/
theorem sq_add_mul_cot_lt_pi_sq_div_four {η : ℝ} (hη₀ : 0 < η) (hη₁ : η < Real.pi / 2) :
    η ^ 2 + η * Real.cot η < Real.pi ^ 2 / 4 := by
  have h := strictMonoOn_cotAux ⟨hη₀.le, hη₁.le⟩ ⟨by linarith [Real.pi_pos], le_rfl⟩ hη₁
  rwa [cotAux_eq_of_ne_zero hη₀.ne', cotAux_pi_div_two] at h

end CotangentBounds

/-! ### Sharp Robin–Poincaré inequality on `[0, 1]` -/

section RobinPoincare

private noncomputable def riccatiWeight (ξ x : ℝ) : ℝ :=
  ξ * Real.cot (ξ * x)

private lemma sin_mul_pos_of_mem_Ioc {ξ x : ℝ} (hξ₀ : 0 < ξ) (hξ₁ : ξ < Real.pi / 2)
    (hx₀ : 0 < x) (hx₁ : x ≤ 1) : 0 < Real.sin (ξ * x) :=
  Real.sin_pos_of_pos_of_lt_pi (mul_pos hξ₀ hx₀) (by nlinarith [Real.pi_pos])

private lemma hasDerivAt_riccatiWeight {ξ x : ℝ} (hξ₀ : 0 < ξ) (hξ₁ : ξ < Real.pi / 2)
    (hx₀ : 0 < x) (hx₁ : x ≤ 1) :
    HasDerivAt (riccatiWeight ξ) (-(ξ ^ 2 + riccatiWeight ξ x ^ 2)) x := by
  have hsin : Real.sin (ξ * x) ≠ 0 := (sin_mul_pos_of_mem_Ioc hξ₀ hξ₁ hx₀ hx₁).ne'
  have hlin : HasDerivAt (fun t : ℝ ↦ ξ * t) ξ x := by simpa using (hasDerivAt_id' x).const_mul ξ
  have hsin_d : HasDerivAt (fun t : ℝ ↦ Real.sin (ξ * t)) (Real.cos (ξ * x) * ξ) x :=
    (Real.hasDerivAt_sin (ξ * x)).comp x hlin
  have hcos_d : HasDerivAt (fun t : ℝ ↦ Real.cos (ξ * t)) (-Real.sin (ξ * x) * ξ) x :=
    (Real.hasDerivAt_cos (ξ * x)).comp x hlin
  have hcot_d : HasDerivAt (fun t : ℝ ↦ Real.cos (ξ * t) / Real.sin (ξ * t))
      (((-Real.sin (ξ * x) * ξ) * Real.sin (ξ * x) -
        Real.cos (ξ * x) * (Real.cos (ξ * x) * ξ)) / Real.sin (ξ * x) ^ 2) x :=
    hcos_d.div hsin_d hsin
  have heq : (fun t : ℝ ↦ ξ * (Real.cos (ξ * t) / Real.sin (ξ * t))) = riccatiWeight ξ := by
    ext t
    simp [riccatiWeight, Real.cot_eq_cos_div_sin]
  rw [← heq]
  refine (hcot_d.const_mul ξ).congr_deriv ?_
  have hid : Real.sin (ξ * x) ^ 2 + Real.cos (ξ * x) ^ 2 = 1 := Real.sin_sq_add_cos_sq (ξ * x)
  field_simp [hsin]
  nlinarith [hid]

private lemma riccatiWeight_one_eq {k : ℝ} (hk : 0 < k) :
    riccatiWeight (robinEigenRoot k) 1 = (robinEigenRoot k) ^ 2 / k := by
  let ξ : ℝ := robinEigenRoot k
  have hξ₀ : 0 < ξ := robinEigenRoot_pos hk
  have hξ₁ : ξ < Real.pi / 2 := robinEigenRoot_lt_pi_div_two hk
  have htan : ξ * Real.tan ξ = k := robinEigenRoot_mul_tan_eq hk
  have hsin : Real.sin ξ ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi hξ₀ (by linarith [Real.pi_pos])).ne'
  have hcos : Real.cos ξ ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hξ₁⟩).ne'
  rw [Real.tan_eq_sin_div_cos, ← mul_div_assoc, div_eq_iff hcos] at htan
  change ξ * Real.cot (ξ * 1) = ξ ^ 2 / k
  rw [mul_one, Real.cot_eq_cos_div_sin, ← mul_div_assoc, div_eq_div_iff hsin hk.ne']
  have hmul : ξ * (ξ * Real.sin ξ) = ξ * (k * Real.cos ξ) := congrArg (ξ * ·) htan
  linarith

private lemma riccatiWeight_pos_and_le_inv {ξ δ : ℝ} (hξ₀ : 0 < ξ) (hξ₁ : ξ < Real.pi / 2)
    (hδ₀ : 0 < δ) (hδ₁ : δ < 1) :
    0 < riccatiWeight ξ δ ∧ riccatiWeight ξ δ ≤ 1 / δ := by
  have hs₀ : 0 < ξ * δ := mul_pos hξ₀ hδ₀
  have hs₁ : ξ * δ < Real.pi / 2 := by nlinarith
  have hsin_pos : 0 < Real.sin (ξ * δ) :=
    Real.sin_pos_of_pos_of_lt_pi hs₀ (by linarith [Real.pi_pos])
  have hcos_pos : 0 < Real.cos (ξ * δ) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hs₁⟩
  have hpos : 0 < riccatiWeight ξ δ := by
    dsimp [riccatiWeight]
    rw [Real.cot_eq_cos_div_sin]
    exact mul_pos hξ₀ (div_pos hcos_pos hsin_pos)
  have hlt_tan : ξ * δ < Real.tan (ξ * δ) := Real.lt_tan hs₀ hs₁
  rw [Real.tan_eq_sin_div_cos, lt_div_iff₀ hcos_pos] at hlt_tan
  have hle : riccatiWeight ξ δ ≤ 1 / δ := by
    dsimp [riccatiWeight]
    rw [Real.cot_eq_cos_div_sin, ← mul_div_assoc, div_le_div_iff₀ hsin_pos hδ₀]
    nlinarith
  exact ⟨hpos, hle⟩

private lemma robin_poincare_truncated {k δ : ℝ} (hk : 0 < k) (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    {φ : ℝ → ℝ} (hφ : ContDiffOn ℝ 1 φ (Set.Icc 0 1)) :
    (robinEigenRoot k) ^ 2 * (∫ x in δ..1, φ x ^ 2) +
        ((robinEigenRoot k) ^ 2 / k) * φ 1 ^ 2 ≤
      (∫ x in (0 : ℝ)..1, spatialDerivOn 0 1 φ x ^ 2) +
        riccatiWeight (robinEigenRoot k) δ * φ δ ^ 2 := by
  let ξ : ℝ := robinEigenRoot k
  let lam : ℝ := ξ ^ 2
  let ρ : ℝ → ℝ := riccatiWeight ξ
  let φ' : ℝ → ℝ := spatialDerivOn 0 1 φ
  have hξ₀ : 0 < ξ := robinEigenRoot_pos hk
  have hξ₁ : ξ < Real.pi / 2 := robinEigenRoot_lt_pi_div_two hk
  have hs : UniqueDiffOn ℝ (Set.Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have hφ_cont : ContinuousOn φ (Set.Icc 0 1) := hφ.continuousOn
  have hφ'_cont : ContinuousOn φ' (Set.Icc 0 1) := by
    rw [show φ' = derivWithin φ (Set.Icc 0 1) from spatialDerivOn_def 0 1 φ]
    exact hφ.continuousOn_derivWithin hs le_rfl
  have hφ_diff : DifferentiableOn ℝ φ (Set.Icc 0 1) := hφ.differentiableOn one_ne_zero
  have hIcc_sub : Set.Icc δ 1 ⊆ Set.Icc 0 1 := Set.Icc_subset_Icc_left hδ₀.le
  have hρ_deriv : ∀ x ∈ Set.Icc δ 1, HasDerivAt ρ (-(lam + ρ x ^ 2)) x := fun x hx ↦
    hasDerivAt_riccatiWeight hξ₀ hξ₁ (lt_of_lt_of_le hδ₀ hx.1) hx.2
  have hρ_cont : ContinuousOn ρ (Set.Icc δ 1) :=
    fun x hx ↦ (hρ_deriv x hx).continuousAt.continuousWithinAt
  have hφsq_deriv : ∀ x ∈ Set.Ioo δ 1, HasDerivAt (fun t ↦ φ t ^ 2) (2 * φ x * φ' x) x := by
    intro x hx
    have hx01 : x ∈ Set.Icc (0 : ℝ) 1 := ⟨le_trans hδ₀.le hx.1.le, hx.2.le⟩
    have hd : HasDerivAt φ (φ' x) x := by
      rw [show φ' x = derivWithin φ (Set.Icc 0 1) x from spatialDerivOn_apply 0 1 φ x]
      exact ((hφ_diff x hx01).hasDerivWithinAt).hasDerivAt
        (Icc_mem_nhds (lt_of_lt_of_le hδ₀ hx.1.le) hx.2)
    have hd2 : HasDerivAt (fun t : ℝ ↦ φ t * φ t) (2 * φ x * φ' x) x :=
      (hd.fun_mul hd).congr_deriv (by ring)
    simpa only [sq] using hd2
  have hρ'_int : IntervalIntegrable (fun x ↦ -(lam + ρ x ^ 2)) MeasureTheory.volume δ 1 :=
    ((continuousOn_const.add (hρ_cont.pow 2)).neg).intervalIntegrable_of_Icc hδ₁.le
  have hφsq'_int : IntervalIntegrable (fun x ↦ 2 * φ x * φ' x) MeasureTheory.volume δ 1 :=
    (((continuousOn_const.mul hφ_cont).mul hφ'_cont).mono hIcc_sub).intervalIntegrable_of_Icc hδ₁.le
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (by rwa [Set.uIcc_of_le hδ₁.le])
    (by rw [Set.uIcc_of_le hδ₁.le]; exact (hφ_cont.pow 2).mono hIcc_sub)
    (fun x hx ↦ by
      rw [min_eq_left hδ₁.le, max_eq_right hδ₁.le] at hx
      exact hρ_deriv x ⟨hx.1.le, hx.2.le⟩)
    (fun x hx ↦ by
      rw [min_eq_left hδ₁.le, max_eq_right hδ₁.le] at hx
      exact hφsq_deriv x hx)
    hρ'_int hφsq'_int
  have hnonneg : 0 ≤ ∫ x in δ..1, (φ' x - ρ x * φ x) ^ 2 :=
    intervalIntegral.integral_nonneg hδ₁.le fun x _ ↦ sq_nonneg _
  have hi1 : IntervalIntegrable (fun x ↦ φ' x ^ 2) MeasureTheory.volume δ 1 :=
    ((hφ'_cont.pow 2).mono hIcc_sub).intervalIntegrable_of_Icc hδ₁.le
  have hi2 : IntervalIntegrable (fun x ↦ ρ x * (2 * φ x * φ' x)) MeasureTheory.volume δ 1 :=
    (hρ_cont.mul (((continuousOn_const.mul hφ_cont).mul hφ'_cont).mono
      hIcc_sub)).intervalIntegrable_of_Icc hδ₁.le
  have hi3 : IntervalIntegrable (fun x ↦ ρ x ^ 2 * φ x ^ 2) MeasureTheory.volume δ 1 :=
    ((hρ_cont.pow 2).mul ((hφ_cont.pow 2).mono hIcc_sub)).intervalIntegrable_of_Icc hδ₁.le
  have hi4 : IntervalIntegrable (fun x ↦ -(lam + ρ x ^ 2) * φ x ^ 2) MeasureTheory.volume δ 1 :=
    (((continuousOn_const.add (hρ_cont.pow 2)).neg).mul
      ((hφ_cont.pow 2).mono hIcc_sub)).intervalIntegrable_of_Icc hδ₁.le
  have hexp : ∫ x in δ..1, (φ' x - ρ x * φ x) ^ 2 =
      (∫ x in δ..1, φ' x ^ 2) - (∫ x in δ..1, ρ x * (2 * φ x * φ' x)) +
        ∫ x in δ..1, ρ x ^ 2 * φ x ^ 2 := by
    have hpt : (fun x ↦ (φ' x - ρ x * φ x) ^ 2) =
        fun x ↦ φ' x ^ 2 - ρ x * (2 * φ x * φ' x) + ρ x ^ 2 * φ x ^ 2 := by
      ext x; ring
    rw [hpt, intervalIntegral.integral_add (hi1.sub hi2) hi3, intervalIntegral.integral_sub hi1 hi2]
  have hcombine : (∫ x in δ..1, -(lam + ρ x ^ 2) * φ x ^ 2) + ∫ x in δ..1, ρ x ^ 2 * φ x ^ 2 =
      -(lam * ∫ x in δ..1, φ x ^ 2) := by
    rw [← intervalIntegral.integral_add hi4 hi3]
    have hpt : (fun x ↦ -(lam + ρ x ^ 2) * φ x ^ 2 + ρ x ^ 2 * φ x ^ 2) =
        fun x ↦ -(lam * φ x ^ 2) := by
      ext x; ring
    rw [hpt, intervalIntegral.integral_neg, intervalIntegral.integral_const_mul]
  have hmono_int : ∫ x in δ..1, φ' x ^ 2 ≤ ∫ x in (0 : ℝ)..1, φ' x ^ 2 :=
    intervalIntegral.integral_mono_interval hδ₀.le hδ₁.le le_rfl
      (Eventually.of_forall fun _ ↦ sq_nonneg _)
      ((hφ'_cont.pow 2).intervalIntegrable_of_Icc zero_le_one)
  have hρ1 : ρ 1 = lam / k := riccatiWeight_one_eq hk
  rw [hexp, hibp, hρ1] at hnonneg
  dsimp only [Pi.pow_apply, lam, ξ, φ'] at hnonneg hcombine hmono_int ⊢
  linarith

/-- Sharp Robin–Poincaré inequality on `[0, 1]`: for `k > 0` and any `φ ∈ C^1([0, 1])` with
`φ 0 = 0`, `∫_0^1 φ(x)^2 dx + φ(1)^2 / k ≤ (1 / (robinEigenRoot k)^2) * ∫_0^1 φ'(x)^2 dx`. -/
theorem robin_poincare_ineq {k : ℝ} (hk : 0 < k) {φ : ℝ → ℝ}
    (hφ : ContDiffOn ℝ 1 φ (Set.Icc 0 1)) (hφ0 : φ 0 = 0) :
    (∫ x in (0 : ℝ)..1, φ x ^ 2) + φ 1 ^ 2 / k ≤
      (1 / (robinEigenRoot k) ^ 2) * ∫ x in (0 : ℝ)..1, spatialDerivOn 0 1 φ x ^ 2 := by
  let ξ : ℝ := robinEigenRoot k
  let lam : ℝ := ξ ^ 2
  let ρ : ℝ → ℝ := riccatiWeight ξ
  let φ' : ℝ → ℝ := spatialDerivOn 0 1 φ
  have hξ₀ : 0 < ξ := robinEigenRoot_pos hk
  have hξ₁ : ξ < Real.pi / 2 := robinEigenRoot_lt_pi_div_two hk
  have hlam_pos : 0 < lam := sq_pos_of_pos hξ₀
  have hs : UniqueDiffOn ℝ (Set.Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have hφ_cont : ContinuousOn φ (Set.Icc 0 1) := hφ.continuousOn
  have hφ'_cont : ContinuousOn φ' (Set.Icc 0 1) := by
    rw [show φ' = derivWithin φ (Set.Icc 0 1) from spatialDerivOn_def 0 1 φ]
    exact hφ.continuousOn_derivWithin hs le_rfl
  have hφ_diff : DifferentiableOn ℝ φ (Set.Icc 0 1) := hφ.differentiableOn one_ne_zero
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hφ'_cont
  let B : ℝ := max M 0
  have : 0 ≤ B := le_max_right M 0
  have hlip : ∀ δ ∈ Set.Ioo (0 : ℝ) 1, |φ δ| ≤ B * δ := by
    intro δ hδ
    have hstep := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun x hx ↦ (hφ_diff x hx).hasDerivWithinAt)
      (fun x hx ↦ by
        rw [← spatialDerivOn_apply 0 1 φ x]
        exact (hM x hx).trans (le_max_left M 0))
      ⟨le_rfl, zero_le_one⟩ ⟨hδ.1.le, hδ.2.le⟩
    rw [hφ0, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hδ.1] at hstep
    exact hstep
  let F : Filter ℝ := 𝓝[Set.Ioo 0 1] 0
  have hF_ne : F.NeBot := mem_closure_iff_nhdsWithin_neBot.mp
    (by rw [closure_Ioo zero_ne_one]; exact ⟨le_rfl, zero_le_one⟩)
  have hφsq_int : IntervalIntegrable (fun x ↦ φ x ^ 2) MeasureTheory.volume 0 1 :=
    (hφ_cont.pow 2).intervalIntegrable_of_Icc zero_le_one
  have hprim_cont : ContinuousOn (fun x ↦ ∫ t in (0 : ℝ)..x, φ t ^ 2) (Set.Icc 0 1) := by
    have hint : MeasureTheory.IntegrableOn (fun t ↦ φ t ^ 2) (Set.Icc 0 1) MeasureTheory.volume :=
      (hφ_cont.pow 2).integrableOn_Icc
    exact (intervalIntegral.continuousOn_primitive hint).congr fun x hx ↦
      intervalIntegral.integral_of_le hx.1
  have ht_int : Tendsto (fun δ ↦ ∫ x in δ..1, φ x ^ 2) F (𝓝 (∫ x in (0 : ℝ)..1, φ x ^ 2)) := by
    have h0_mem : (0 : ℝ) ∈ Set.Icc 0 1 := ⟨le_rfl, zero_le_one⟩
    have hlim0 : Tendsto (fun δ ↦ ∫ t in (0 : ℝ)..δ, φ t ^ 2) F (𝓝 0) := by
      have hc : Tendsto (fun δ ↦ ∫ t in (0 : ℝ)..δ, φ t ^ 2) F
          (𝓝 (∫ t in (0 : ℝ)..0, φ t ^ 2)) :=
        (hprim_cont 0 h0_mem).mono_left (nhdsWithin_mono 0 Set.Ioo_subset_Icc_self)
      rwa [intervalIntegral.integral_same] at hc
    have hsub : Tendsto (fun δ ↦ (∫ t in (0 : ℝ)..1, φ t ^ 2) - ∫ t in (0 : ℝ)..δ, φ t ^ 2) F
        (𝓝 ((∫ t in (0 : ℝ)..1, φ t ^ 2) - 0)) := tendsto_const_nhds.sub hlim0
    rw [sub_zero] at hsub
    refine hsub.congr' (eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun δ hδ ↦ ?_))
    have h1 : IntervalIntegrable (fun x ↦ φ x ^ 2) MeasureTheory.volume 0 δ :=
      hφsq_int.mono_set (by
        rw [Set.uIcc_of_le zero_le_one, Set.uIcc_of_le hδ.1.le]
        exact Set.Icc_subset_Icc_right hδ.2.le)
    have h2 : IntervalIntegrable (fun x ↦ φ x ^ 2) MeasureTheory.volume δ 1 :=
      hφsq_int.mono_set (by
        rw [Set.uIcc_of_le zero_le_one, Set.uIcc_of_le hδ.2.le]
        exact Set.Icc_subset_Icc_left hδ.1.le)
    have ha := intervalIntegral.integral_add_adjacent_intervals h1 h2
    linarith
  have ht_err : Tendsto (fun δ ↦ ρ δ * φ δ ^ 2) F (𝓝 0) := by
    have hupper : Tendsto (fun δ ↦ B ^ 2 * δ) F (𝓝 0) := by
      have hc : Tendsto (fun δ : ℝ ↦ B ^ 2 * δ) (𝓝 0) (𝓝 (B ^ 2 * 0)) :=
        (continuous_const.mul continuous_id').tendsto 0
      simpa using hc.mono_left nhdsWithin_le_nhds
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
      (eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun δ hδ ↦ ?_))
      (eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun δ hδ ↦ ?_))
    · exact mul_nonneg (riccatiWeight_pos_and_le_inv hξ₀ hξ₁ hδ.1 hδ.2).1.le (sq_nonneg _)
    · have hρ_le := (riccatiWeight_pos_and_le_inv hξ₀ hξ₁ hδ.1 hδ.2).2
      have hφ_le : φ δ ^ 2 ≤ (B * δ) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hlip δ hδ) 2
      calc
        ρ δ * φ δ ^ 2 ≤ (1 / δ) * (B * δ) ^ 2 :=
          mul_le_mul hρ_le hφ_le (sq_nonneg _) (one_div_nonneg.mpr hδ.1.le)
        _ = B ^ 2 * δ := by
          field_simp [hδ.1.ne']
  have hlim_lhs : Tendsto (fun δ ↦ lam * (∫ x in δ..1, φ x ^ 2) + (lam / k) * φ 1 ^ 2) F
      (𝓝 (lam * (∫ x in (0 : ℝ)..1, φ x ^ 2) + (lam / k) * φ 1 ^ 2)) :=
    (tendsto_const_nhds.mul ht_int).add tendsto_const_nhds
  have hlim_rhs : Tendsto (fun δ ↦ (∫ x in (0 : ℝ)..1, φ' x ^ 2) + ρ δ * φ δ ^ 2) F
      (𝓝 ((∫ x in (0 : ℝ)..1, φ' x ^ 2) + 0)) :=
    tendsto_const_nhds.add ht_err
  rw [add_zero] at hlim_rhs
  have hlim_ineq : lam * (∫ x in (0 : ℝ)..1, φ x ^ 2) + (lam / k) * φ 1 ^ 2 ≤
      ∫ x in (0 : ℝ)..1, φ' x ^ 2 :=
    le_of_tendsto_of_tendsto hlim_lhs hlim_rhs
      (eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun δ hδ ↦
        robin_poincare_truncated hk hδ.1 hδ.2 hφ))
  change (∫ x in (0 : ℝ)..1, φ x ^ 2) + φ 1 ^ 2 / k ≤ (1 / lam) * ∫ x in (0 : ℝ)..1, φ' x ^ 2
  rw [one_div, inv_mul_eq_div, le_div_iff₀' hlam_pos]
  have hmul : lam * ((∫ x in (0 : ℝ)..1, φ x ^ 2) + φ 1 ^ 2 / k) =
      lam * (∫ x in (0 : ℝ)..1, φ x ^ 2) + (lam / k) * φ 1 ^ 2 := by ring
  rw [hmul]
  exact hlim_ineq

/-- Sharpness of the Robin–Poincaré inequality: equality holds for every scalar multiple
`x ↦ c * Real.sin (robinEigenRoot k * x)` of the first Dirichlet–Robin eigenfunction. -/
theorem robin_poincare_eq_sin {k : ℝ} (hk : 0 < k) (c : ℝ) :
    (∫ x in (0 : ℝ)..1, (c * Real.sin (robinEigenRoot k * x)) ^ 2) +
        (c * Real.sin (robinEigenRoot k * 1)) ^ 2 / k =
      (1 / (robinEigenRoot k) ^ 2) * ∫ x in (0 : ℝ)..1,
        spatialDerivOn 0 1 (fun x ↦ c * Real.sin (robinEigenRoot k * x)) x ^ 2 := by
  let ξ : ℝ := robinEigenRoot k
  have hξ₀ : 0 < ξ := robinEigenRoot_pos hk
  have hξ₁ : ξ < Real.pi / 2 := robinEigenRoot_lt_pi_div_two hk
  have htan : ξ * Real.tan ξ = k := robinEigenRoot_mul_tan_eq hk
  have hcos : Real.cos ξ ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hξ₁⟩).ne'
  have hs : UniqueDiffOn ℝ (Set.Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have hderiv_eq : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      spatialDerivOn 0 1 (fun t ↦ c * Real.sin (ξ * t)) x = c * ξ * Real.cos (ξ * x) := by
    intro x hx
    have hlin : HasDerivAt (fun t : ℝ ↦ ξ * t) ξ x := by simpa using (hasDerivAt_id' x).const_mul ξ
    have hd : HasDerivAt (fun t : ℝ ↦ c * Real.sin (ξ * t)) (c * ξ * Real.cos (ξ * x)) x :=
      (((Real.hasDerivAt_sin (ξ * x)).comp x hlin).const_mul c).congr_deriv (by ring)
    rw [spatialDerivOn_apply]
    exact hd.hasDerivWithinAt.derivWithin (hs x hx)
  have hrhs_congr :
      (∫ x in (0 : ℝ)..1, spatialDerivOn 0 1 (fun t ↦ c * Real.sin (ξ * t)) x ^ 2) =
        ∫ x in (0 : ℝ)..1, (c * ξ * Real.cos (ξ * x)) ^ 2 := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at hx
    rw [hderiv_eq x hx]
  let F : ℝ → ℝ := fun x ↦ Real.sin (ξ * x) * Real.cos (ξ * x)
  have hF_deriv : ∀ x : ℝ, HasDerivAt F (ξ * (Real.cos (ξ * x) ^ 2 - Real.sin (ξ * x) ^ 2)) x := by
    intro x
    have hlin : HasDerivAt (fun t : ℝ ↦ ξ * t) ξ x := by simpa using (hasDerivAt_id' x).const_mul ξ
    have hsin_d := (Real.hasDerivAt_sin (ξ * x)).comp x hlin
    have hcos_d := (Real.hasDerivAt_cos (ξ * x)).comp x hlin
    exact (hsin_d.mul hcos_d).congr_deriv (by dsimp only [Function.comp_apply]; ring)
  have hF_int : IntervalIntegrable
      (fun x ↦ ξ * (Real.cos (ξ * x) ^ 2 - Real.sin (ξ * x) ^ 2)) MeasureTheory.volume 0 1 := by
    have hcont : Continuous (fun x ↦ ξ * (Real.cos (ξ * x) ^ 2 - Real.sin (ξ * x) ^ 2)) := by
      fun_prop
    exact hcont.intervalIntegrable 0 1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hF_deriv x) hF_int
  have hsin_int : IntervalIntegrable (fun x ↦ Real.sin (ξ * x) ^ 2) MeasureTheory.volume 0 1 := by
    have hcont : Continuous (fun x ↦ Real.sin (ξ * x) ^ 2) := by fun_prop
    exact hcont.intervalIntegrable 0 1
  have hcos_int : IntervalIntegrable (fun x ↦ Real.cos (ξ * x) ^ 2) MeasureTheory.volume 0 1 := by
    have hcont : Continuous (fun x ↦ Real.cos (ξ * x) ^ 2) := by fun_prop
    exact hcont.intervalIntegrable 0 1
  have hsplit : (∫ x in (0 : ℝ)..1, ξ * (Real.cos (ξ * x) ^ 2 - Real.sin (ξ * x) ^ 2)) =
      ξ * ((∫ x in (0 : ℝ)..1, Real.cos (ξ * x) ^ 2) -
        ∫ x in (0 : ℝ)..1, Real.sin (ξ * x) ^ 2) := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub hcos_int hsin_int]
  have hF_vals : F 1 - F 0 = Real.sin ξ * Real.cos ξ := by
    simp [F]
  have hdiff_cos_sin :
      (∫ x in (0 : ℝ)..1, Real.cos (ξ * x) ^ 2) - (∫ x in (0 : ℝ)..1, Real.sin (ξ * x) ^ 2) =
        Real.sin ξ * Real.cos ξ / ξ := by
    rw [hsplit, hF_vals] at hftc
    exact eq_div_of_mul_eq hξ₀.ne' (by linarith)
  have hsin_cos_div : Real.sin ξ * Real.cos ξ / ξ = Real.sin ξ ^ 2 / k := by
    rw [← htan, Real.tan_eq_sin_div_cos]
    field_simp [hξ₀.ne', hcos]
  have h_unit : (∫ x in (0 : ℝ)..1, Real.sin (ξ * x) ^ 2) + Real.sin (ξ * 1) ^ 2 / k =
      (1 / ξ ^ 2) * ∫ x in (0 : ℝ)..1, (ξ * Real.cos (ξ * x)) ^ 2 := by
    have hpull : (∫ x in (0 : ℝ)..1, (ξ * Real.cos (ξ * x)) ^ 2) =
        ξ ^ 2 * ∫ x in (0 : ℝ)..1, Real.cos (ξ * x) ^ 2 := by
      have hpt : (fun x ↦ (ξ * Real.cos (ξ * x)) ^ 2) = fun x ↦ ξ ^ 2 * Real.cos (ξ * x) ^ 2 := by
        ext x; ring
      rw [hpt, intervalIntegral.integral_const_mul]
    rw [hpull, mul_one]
    have h1 : (1 / ξ ^ 2) * (ξ ^ 2 * ∫ x in (0 : ℝ)..1, Real.cos (ξ * x) ^ 2) =
        ∫ x in (0 : ℝ)..1, Real.cos (ξ * x) ^ 2 := by
      field_simp [hξ₀.ne']
    rw [h1]
    linarith [hdiff_cos_sin, hsin_cos_div]
  change (∫ x in (0 : ℝ)..1, (c * Real.sin (ξ * x)) ^ 2) + (c * Real.sin (ξ * 1)) ^ 2 / k =
    (1 / ξ ^ 2) * ∫ x in (0 : ℝ)..1, spatialDerivOn 0 1 (fun t ↦ c * Real.sin (ξ * t)) x ^ 2
  rw [hrhs_congr]
  have hlhs_c : (∫ x in (0 : ℝ)..1, (c * Real.sin (ξ * x)) ^ 2) =
      c ^ 2 * ∫ x in (0 : ℝ)..1, Real.sin (ξ * x) ^ 2 := by
    have hpt : (fun x ↦ (c * Real.sin (ξ * x)) ^ 2) = fun x ↦ c ^ 2 * Real.sin (ξ * x) ^ 2 := by
      ext x; ring
    rw [hpt, intervalIntegral.integral_const_mul]
  have hrhs_c : (∫ x in (0 : ℝ)..1, (c * ξ * Real.cos (ξ * x)) ^ 2) =
      c ^ 2 * ∫ x in (0 : ℝ)..1, (ξ * Real.cos (ξ * x)) ^ 2 := by
    have hpt : (fun x ↦ (c * ξ * Real.cos (ξ * x)) ^ 2) =
        fun x ↦ c ^ 2 * (ξ * Real.cos (ξ * x)) ^ 2 := by
      ext x; ring
    rw [hpt, intervalIntegral.integral_const_mul]
  rw [hlhs_c, hrhs_c]
  calc
    c ^ 2 * (∫ x in (0 : ℝ)..1, Real.sin (ξ * x) ^ 2) + (c * Real.sin (ξ * 1)) ^ 2 / k =
        c ^ 2 * ((∫ x in (0 : ℝ)..1, Real.sin (ξ * x) ^ 2) + Real.sin (ξ * 1) ^ 2 / k) := by ring
    _ = c ^ 2 * ((1 / ξ ^ 2) * ∫ x in (0 : ℝ)..1, (ξ * Real.cos (ξ * x)) ^ 2) := by rw [h_unit]
    _ = (1 / ξ ^ 2) * (c ^ 2 * ∫ x in (0 : ℝ)..1, (ξ * Real.cos (ξ * x)) ^ 2) := by ring

end RobinPoincare

end PaperLib.QuasilinearConormal
