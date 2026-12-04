module

public import PaperLib.Analysis.LipschitzMaxwellRegularity.SteinReflection
public import TauCeti.Analysis.Sobolev.Wkp.Restriction

import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Analysis.Sobolev.Wkp.Classical
import TauCeti.Analysis.Sobolev.Wkp.ShiftedMollification

/-!
# Stein $H^2$ Extension Operator on Lipschitz Hypographs

This module constructs the bounded linear $W^{2,2}$ extension operator from a three-dimensional
Lipschitz hypograph $H = \{y \in \mathbb{R}^3 : y_3 < \psi(y')\}$ to $\mathbb{R}^3$ for functions
vanishing almost everywhere outside a compact set, by smooth gluing and Cauchy approximation of the
Stein reflection operator followed by shifted-mollification density.

## Main declarations

* `MeasureTheory.exists_hypograph_wkp_two_extension`: bounded $W^{2,2}(H) \to W^{2,2}(\mathbb{R}^3)$
  extension on compactly supported elements, with norm bound depending only on the Lipschitz
  constant $M$.
-/

public section

noncomputable section

open Metric Set Filter MeasureTheory TopologicalSpace
open scoped ContDiff Distributions ENNReal NNReal Topology

namespace MeasureTheory

section LocalHelpers

private abbrev steinE2 : Euclid3 := EuclideanSpace.single (2 : Fin 3) (1 : ℝ)

private lemma tangentialCoord_sub_smul_steinE2 (y : Euclid3) (c : ℝ) :
    tangentialCoord (y - c • steinE2) = tangentialCoord y := by
  ext i
  have hne : (⟨i.1, by omega⟩ : Fin 3) ≠ 2 := by
    intro h; have hi := i.isLt; have hv := congrArg Fin.val h; dsimp at hv; omega
  simp [tangentialCoord_apply, steinE2, EuclideanSpace.single, hne]

private lemma verticalCoord_sub_smul_steinE2 (y : Euclid3) (c : ℝ) :
    verticalCoord (y - c • steinE2) = verticalCoord y - c := by
  simp [verticalCoord_apply_of_pos, steinE2, EuclideanSpace.single]

private lemma continuous_tangentialCoord3 :
    Continuous (fun y : Euclid3 ↦ tangentialCoord y) := by
  have hdef : (@tangentialCoord 3) =
      fun x ↦ WithLp.toLp 2 fun i : Fin 2 ↦
        x ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le 3 1)⟩ :=
    funext tangentialCoord_def
  rw [hdef]
  exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦
    (EuclideanSpace.proj ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le 3 1)⟩ :
      Euclid3 →L[ℝ] ℝ).continuous)

private lemma norm_iteratedFDeriv_two_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) (x : E) :
    ‖iteratedFDeriv ℝ 2 f x‖ = ‖fderiv ℝ (fderiv ℝ f) x‖ := by
  rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one]

private lemma lipschitzWith_of_bound {ψ : EuclideanSpace ℝ (Fin 2) → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hψ : ∀ x' z', |ψ x' - ψ z'| ≤ M * ‖x' - z'‖) :
    LipschitzWith ⟨M, hM⟩ ψ :=
  LipschitzWith.of_dist_le_mul fun x' z' ↦ by
    rw [Real.dist_eq, dist_eq_norm]; exact hψ x' z'

end LocalHelpers

section SmoothApproximation

/-- Smooth transition function $\chi(t) = \mathrm{smoothTransition}(t - 1)$ vanishing on
$(-\infty, 1]$ and equal to $1$ on $[2, \infty)$. -/
private def transChi (t : ℝ) : ℝ := Real.smoothTransition (t - 1)

private lemma contDiff_transChi : ContDiff ℝ ∞ transChi :=
  Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)

private lemma transChi_eq_zero {t : ℝ} (ht : t ≤ 1) : transChi t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

private lemma transChi_eq_one {t : ℝ} (ht : 2 ≤ t) : transChi t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

private lemma abs_transChi_le_one (t : ℝ) : |transChi t| ≤ 1 := by
  dsimp [transChi]
  rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]
  exact Real.smoothTransition.le_one _

private lemma exists_transChi_deriv_bounds :
    ∃ K₁ K₂ : ℝ, 0 ≤ K₁ ∧ 0 ≤ K₂ ∧
      (∀ t : ℝ, |deriv transChi t| ≤ K₁) ∧
      (∀ t : ℝ, |deriv (deriv transChi) t| ≤ K₂) := by
  have hcd1 : ContDiff ℝ ∞ (deriv transChi) :=
    (contDiff_transChi.of_le
      (by simp : (∞ : WithTop ℕ∞) + 1 ≤ (∞ : WithTop ℕ∞))).deriv'
  have hcd2 : ContDiff ℝ ∞ (deriv (deriv transChi)) :=
    (hcd1.of_le (by simp : (∞ : WithTop ℕ∞) + 1 ≤ (∞ : WithTop ℕ∞))).deriv'
  have h1_cont : Continuous (deriv transChi) := hcd1.continuous
  have h2_cont : Continuous (deriv (deriv transChi)) := hcd2.continuous
  obtain ⟨B₁, hB₁⟩ :=
    (isCompact_Icc (a := (1 : ℝ)) (b := 2)).exists_bound_of_continuousOn h1_cont.continuousOn
  obtain ⟨B₂, hB₂⟩ :=
    (isCompact_Icc (a := (1 : ℝ)) (b := 2)).exists_bound_of_continuousOn h2_cont.continuousOn
  have hzero_outside : ∀ t : ℝ, t ∉ Icc (1 : ℝ) 2 →
      deriv transChi t = 0 ∧ deriv (deriv transChi) t = 0 := by
    intro t ht
    rw [mem_Icc, not_and_or, not_le, not_le] at ht
    rcases ht with hlt | hgt
    · have hev : transChi =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
        filter_upwards [isOpen_Iio.mem_nhds hlt] with s hs using transChi_eq_zero hs.le
      have hev1 : deriv transChi =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
        filter_upwards [eventually_eventuallyEq_nhds.mpr hev] with s hs
        rw [hs.deriv_eq, deriv_const]
      exact ⟨hev1.eq_of_nhds, by rw [hev1.deriv_eq, deriv_const]⟩
    · have hev : transChi =ᶠ[𝓝 t] fun _ ↦ (1 : ℝ) := by
        filter_upwards [isOpen_Ioi.mem_nhds hgt] with s hs using transChi_eq_one hs.le
      have hev1 : deriv transChi =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
        filter_upwards [eventually_eventuallyEq_nhds.mpr hev] with s hs
        rw [hs.deriv_eq, deriv_const]
      exact ⟨hev1.eq_of_nhds, by rw [hev1.deriv_eq, deriv_const]⟩
  refine ⟨max B₁ 0, max B₂ 0, le_max_right _ _, le_max_right _ _,
    fun t ↦ ?_, fun t ↦ ?_⟩
  · by_cases ht : t ∈ Icc (1 : ℝ) 2
    · exact (hB₁ t ht).trans (le_max_left _ _)
    · rw [(hzero_outside t ht).1, abs_zero]; exact le_max_right _ _
  · by_cases ht : t ∈ Icc (1 : ℝ) 2
    · exact (hB₂ t ht).trans (le_max_left _ _)
    · rw [(hzero_outside t ht).2, abs_zero]; exact le_max_right _ _

/-- Globally $C^2$ smooth approximation gluing $\varphi$ near $\Gamma$ to `steinExt δ φ`
away from $\Gamma$. -/
private def glueExt (δ : Euclid3 → ℝ) (φ : Euclid3 → ℝ) (ε : ℝ) (y : Euclid3) : ℝ :=
  φ y + transChi (δ y / ε) * (PaperLib.MeasureTheory.steinExt δ φ y - φ y)

private lemma glueExt_contDiff_and_band_bounds
    {ψ : EuclideanSpace ℝ (Fin 2) → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hψ : ∀ x' z', |ψ x' - ψ z'| ≤ M * ‖x' - z'‖)
    {δ : Euclid3 → ℝ} {C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hδ_cont : Continuous δ)
    (hδ_zero : ∀ y ∉ {y : Euclid3 | ψ (tangentialCoord y) < verticalCoord y}, δ y = 0)
    (hδ_cd2 : ContDiffOn ℝ 2 δ {y : Euclid3 | ψ (tangentialCoord y) < verticalCoord y})
    (hδ_d1 : ∀ y ∈ {y : Euclid3 | ψ (tangentialCoord y) < verticalCoord y},
      ‖fderiv ℝ δ y‖ ≤ C₁)
    (hδ_d2 : ∀ y ∈ {y : Euclid3 | ψ (tangentialCoord y) < verticalCoord y},
      δ y * ‖fderiv ℝ (fderiv ℝ δ) y‖ ≤ C₂)
    (φ : 𝓓((⊤ : Opens Euclid3), ℝ))
    (hE_cd2 : ContDiffOn ℝ 2 (PaperLib.MeasureTheory.steinExt δ φ)
      {y : Euclid3 | ψ (tangentialCoord y) < verticalCoord y})
    {M_E : ℝ} (hM_E : 0 ≤ M_E)
    (hE_bd : ∀ i ≤ 2, ∀ y ∈ {y : Euclid3 | ψ (tangentialCoord y) < verticalCoord y},
      ‖iteratedFDeriv ℝ i (PaperLib.MeasureTheory.steinExt δ φ) y‖ ≤ M_E)
    {D₀ D₁ D₂ : ℝ} (hD₀ : 0 ≤ D₀) (hD₁ : 0 ≤ D₁) (hD₂ : 0 ≤ D₂)
    (hdiff0 : ∀ y ∈ {y : Euclid3 | ψ (tangentialCoord y) < verticalCoord y},
      |PaperLib.MeasureTheory.steinExt δ φ y - φ y| ≤ D₀ * (δ y) ^ 2)
    (hdiff1 : ∀ y ∈ {y : Euclid3 | ψ (tangentialCoord y) < verticalCoord y},
      ‖fderiv ℝ (PaperLib.MeasureTheory.steinExt δ φ) y -
        fderiv ℝ (φ : Euclid3 → ℝ) y‖ ≤ D₁ * δ y)
    (hdiff2 : ∀ y ∈ {y : Euclid3 | ψ (tangentialCoord y) < verticalCoord y},
      ‖fderiv ℝ (fderiv ℝ (PaperLib.MeasureTheory.steinExt δ φ)) y -
        fderiv ℝ (fderiv ℝ (φ : Euclid3 → ℝ)) y‖ ≤ D₂) :
    (∀ ε : ℝ, 0 < ε → ContDiff ℝ 2 (glueExt δ φ ε)) ∧
    ∃ C_band : ℝ, 0 ≤ C_band ∧
      ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ i ≤ 2,
        ∀ y ∈ {y : Euclid3 | ψ (tangentialCoord y) < verticalCoord y},
          ‖iteratedFDeriv ℝ i (glueExt δ φ ε) y‖ ≤ C_band := by
  let U : Set Euclid3 := {y | ψ (tangentialCoord y) < verticalCoord y}
  have hU_open : IsOpen U :=
    isOpen_lt ((lipschitzWith_of_bound hM hψ).continuous.comp continuous_tangentialCoord3)
      (continuous_verticalCoord 3)
  have hδ_cd1 : ContDiffOn ℝ 1 (fderiv ℝ δ) U := hδ_cd2.fderiv_of_isOpen hU_open le_rfl
  obtain ⟨K₁, K₂, hK₁, hK₂, hχ₁, hχ₂⟩ := exists_transChi_deriv_bounds
  obtain ⟨M_raw, hM_raw_nn, hM_raw⟩ :=
    φ.hasCompactSupport.exists_bound_iteratedFDeriv φ.contDiff 2
  have hφ_cd2 : ContDiff ℝ 2 (φ : Euclid3 → ℝ) := φ.contDiff.of_le (by simp)
  have hcont_gl : ∀ ε : ℝ, 0 < ε → ContDiff ℝ 2 (glueExt δ φ ε) := by
    intro ε hε
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hyU : y ∈ U
    · have h1 : ContDiffAt ℝ 2 (fun z ↦ transChi (δ z / ε)) y :=
        (contDiff_transChi.of_le (by simp)).contDiffAt.comp y
          ((hδ_cd2.contDiffAt (hU_open.mem_nhds hyU)).div_const ε)
      have h2 : ContDiffAt ℝ 2 (fun z ↦ PaperLib.MeasureTheory.steinExt δ φ z - φ z) y :=
        (hE_cd2.contDiffAt (hU_open.mem_nhds hyU)).sub hφ_cd2.contDiffAt
      exact hφ_cd2.contDiffAt.add (h1.mul h2)
    · have hδ0 : δ y = 0 := hδ_zero y hyU
      have hopen : IsOpen {z : Euclid3 | δ z < ε} := isOpen_lt hδ_cont continuous_const
      have hev : glueExt δ φ ε =ᶠ[𝓝 y] (φ : Euclid3 → ℝ) := by
        filter_upwards [hopen.mem_nhds (show δ y < ε by linarith)] with z hz
        have hdiv : δ z / ε ≤ 1 := (div_le_one hε).mpr hz.le
        simp [glueExt, transChi_eq_zero hdiv]
      exact hφ_cd2.contDiffAt.congr_of_eventuallyEq hev
  let C_band : ℝ := M_E + M_raw + 4 * D₀ + (4 * K₁ * C₁ * D₀ + 2 * D₁) +
    (4 * (K₂ * C₁ ^ 2 + K₁ * C₂) * D₀ + 4 * K₁ * C₁ * D₁ + D₂)
  refine ⟨hcont_gl, C_band, by positivity, fun ε hε i hi y hyU ↦ ?_⟩
  by_cases hgt : 2 * ε < δ y
  · have hopen : IsOpen {z : Euclid3 | 2 * ε < δ z} := isOpen_lt continuous_const hδ_cont
    have hev : glueExt δ φ ε =ᶠ[𝓝 y] PaperLib.MeasureTheory.steinExt δ φ := by
      filter_upwards [hopen.mem_nhds hgt] with z hz
      have hdiv : 2 ≤ δ z / ε := (le_div_iff₀ hε.1).mpr hz.le
      simp [glueExt, transChi_eq_one hdiv]
    rw [(hev.iteratedFDeriv ℝ i).eq_of_nhds]
    exact (hE_bd i hi y hyU).trans (by dsimp [C_band]; linarith [show 0 ≤ M_raw + 4 * D₀ +
      (4 * K₁ * C₁ * D₀ + 2 * D₁) +
      (4 * (K₂ * C₁ ^ 2 + K₁ * C₂) * D₀ + 4 * K₁ * C₁ * D₁ + D₂) by positivity])
  · push Not at hgt
    have hδ_le : δ y ≤ 2 * ε := hgt
    by_cases hlt : δ y < ε
    · have hopen : IsOpen {z : Euclid3 | δ z < ε} := isOpen_lt hδ_cont continuous_const
      have hev : glueExt δ φ ε =ᶠ[𝓝 y] (φ : Euclid3 → ℝ) := by
        filter_upwards [hopen.mem_nhds hlt] with z hz
        simp [glueExt, transChi_eq_zero ((div_le_one hε.1).mpr hz.le)]
      rw [(hev.iteratedFDeriv ℝ i).eq_of_nhds]
      exact (hM_raw i hi y).trans (by dsimp [C_band]; linarith [show 0 ≤ M_E + 4 * D₀ +
        (4 * K₁ * C₁ * D₀ + 2 * D₁) +
        (4 * (K₂ * C₁ ^ 2 + K₁ * C₂) * D₀ + 4 * K₁ * C₁ * D₁ + D₂) by positivity])
    · push Not at hlt
      have hε_pos : 0 < ε := hε.1
      have hε_le1 : ε ≤ 1 := hε.2
      have hδ_pos : 0 < δ y := lt_of_lt_of_le hε_pos hlt
      let g : Euclid3 → ℝ := fun z ↦ transChi (δ z / ε)
      let d : Euclid3 → ℝ := fun z ↦ PaperLib.MeasureTheory.steinExt δ φ z - φ z
      have hU_nhds : U ∈ 𝓝 y := hU_open.mem_nhds hyU
      have hd_cd2 : ContDiffOn ℝ 2 d U := hE_cd2.sub hφ_cd2.contDiffOn
      have hd_cd1 : ContDiffOn ℝ 1 (fderiv ℝ d) U := hd_cd2.fderiv_of_isOpen hU_open le_rfl
      have hg_cd2 : ContDiffOn ℝ 2 g U :=
        (contDiff_transChi.of_le (by simp)).comp_contDiffOn (hδ_cd2.div_const ε)
      have hδ_at : ∀ z ∈ U, HasFDerivAt δ (fderiv ℝ δ z) z := fun z hz ↦
        ((hδ_cd2.contDiffAt (hU_open.mem_nhds hz)).differentiableAt (by norm_num)).hasFDerivAt
      have hg_at : ∀ z ∈ U,
          HasFDerivAt g ((deriv transChi (δ z / ε) * ε⁻¹) • fderiv ℝ δ z) z :=
        fun z hz ↦ by
        have hdiv : HasFDerivAt (fun w ↦ δ w / ε) (ε⁻¹ • fderiv ℝ δ z) z := by
          simpa [div_eq_inv_mul] using (hδ_at z hz).const_mul ε⁻¹
        have hχ := (contDiff_transChi.differentiable (by simp) (δ z / ε)).hasDerivAt
        have hc := hχ.comp_hasFDerivAt z hdiv
        rw [smul_smul] at hc
        exact hc
      have hg_d1_norm : ‖fderiv ℝ g y‖ ≤ K₁ * C₁ * ε⁻¹ := by
        rw [(hg_at y hyU).fderiv, norm_smul, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (inv_nonneg.mpr hε_pos.le)]
        calc |deriv transChi (δ y / ε)| * ε⁻¹ * ‖fderiv ℝ δ y‖
            ≤ (K₁ * ε⁻¹) * C₁ :=
              mul_le_mul (mul_le_mul_of_nonneg_right (hχ₁ _) (inv_nonneg.mpr hε_pos.le))
                (hδ_d1 y hyU) (norm_nonneg _) (by positivity)
          _ = K₁ * C₁ * ε⁻¹ := by ring
      have hg_d2_at : HasFDerivAt (fderiv ℝ g)
          ((deriv transChi (δ y / ε) * ε⁻¹) • fderiv ℝ (fderiv ℝ δ) y +
            (((deriv (deriv transChi) (δ y / ε) * ε⁻¹ ^ 2) • fderiv ℝ δ y).smulRight
              (fderiv ℝ δ y))) y := by
        have hev : fderiv ℝ g =ᶠ[𝓝 y]
            fun z ↦ (deriv transChi (δ z / ε) * ε⁻¹) • fderiv ℝ δ z := by
          filter_upwards [hU_nhds] with z hz using (hg_at z hz).fderiv
        have hdiv : HasFDerivAt (fun w ↦ δ w / ε) (ε⁻¹ • fderiv ℝ δ y) y := by
          simpa [div_eq_inv_mul] using (hδ_at y hyU).const_mul ε⁻¹
        have hχ1_cd : ContDiff ℝ ∞ (deriv transChi) :=
          (contDiff_transChi.of_le
            (by simp : (∞ : WithTop ℕ∞) + 1 ≤ (∞ : WithTop ℕ∞))).deriv'
        have hχ1_at :
            HasDerivAt (deriv transChi) (deriv (deriv transChi) (δ y / ε)) (δ y / ε) :=
          (hχ1_cd.differentiable (by simp) _).hasDerivAt
        have hsc_at : HasFDerivAt (fun z ↦ deriv transChi (δ z / ε) * ε⁻¹)
            ((deriv (deriv transChi) (δ y / ε) * ε⁻¹ ^ 2) • fderiv ℝ δ y) y := by
          have h1 := (hχ1_at.comp_hasFDerivAt y hdiv).mul_const ε⁻¹
          have heq :
              ε⁻¹ • (deriv (deriv transChi) (δ y / ε) • (ε⁻¹ • fderiv ℝ δ y)) =
              (deriv (deriv transChi) (δ y / ε) * ε⁻¹ ^ 2) • fderiv ℝ δ y := by
            rw [smul_smul, smul_smul]; congr 1; ring
          rwa [heq] at h1
        have hδ1_at : HasFDerivAt (fderiv ℝ δ) (fderiv ℝ (fderiv ℝ δ) y) y :=
          ((hδ_cd1.contDiffAt hU_nhds).differentiableAt one_ne_zero).hasFDerivAt
        exact (hsc_at.fun_smul hδ1_at).congr_of_eventuallyEq hev
      have hg_d2_norm :
          ‖fderiv ℝ (fderiv ℝ g) y‖ ≤ (K₂ * C₁ ^ 2 + K₁ * C₂) * ε⁻¹ ^ 2 := by
        rw [hg_d2_at.fderiv]
        have hδ2_le : ‖fderiv ℝ (fderiv ℝ δ) y‖ ≤ C₂ * ε⁻¹ := by
          have h1 : ‖fderiv ℝ (fderiv ℝ δ) y‖ ≤ C₂ / δ y := by
            rw [le_div_iff₀ hδ_pos, mul_comm]; exact hδ_d2 y hyU
          calc ‖fderiv ℝ (fderiv ℝ δ) y‖
              ≤ C₂ * (δ y)⁻¹ := by simpa [div_eq_mul_inv] using h1
            _ ≤ C₂ * ε⁻¹ := mul_le_mul_of_nonneg_left (inv_anti₀ hε_pos hlt) hC₂
        have ht1 : ‖(deriv transChi (δ y / ε) * ε⁻¹) • fderiv ℝ (fderiv ℝ δ) y‖ ≤
            K₁ * C₂ * ε⁻¹ ^ 2 := by
          rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (inv_nonneg.mpr hε_pos.le)]
          calc |deriv transChi (δ y / ε)| * ε⁻¹ * ‖fderiv ℝ (fderiv ℝ δ) y‖
              ≤ (K₁ * ε⁻¹) * (C₂ * ε⁻¹) :=
                mul_le_mul (mul_le_mul_of_nonneg_right (hχ₁ _) (inv_nonneg.mpr hε_pos.le))
                  hδ2_le (norm_nonneg _) (by positivity)
            _ = K₁ * C₂ * ε⁻¹ ^ 2 := by ring
        have ht2 :
            ‖((deriv (deriv transChi) (δ y / ε) * ε⁻¹ ^ 2) • fderiv ℝ δ y).smulRight
              (fderiv ℝ δ y)‖ ≤ K₂ * C₁ ^ 2 * ε⁻¹ ^ 2 := by
          calc _ = ‖(deriv (deriv transChi) (δ y / ε) * ε⁻¹ ^ 2) • fderiv ℝ δ y‖ *
                ‖fderiv ℝ δ y‖ := ContinuousLinearMap.norm_smulRight_apply _ _
            _ ≤ (K₂ * ε⁻¹ ^ 2 * C₁) * C₁ := by
                rw [norm_smul, Real.norm_eq_abs, abs_mul,
                  abs_of_nonneg (sq_nonneg ε⁻¹)]
                exact mul_le_mul
                  (mul_le_mul (mul_le_mul_of_nonneg_right (hχ₂ _) (sq_nonneg _))
                    (hδ_d1 y hyU) (norm_nonneg _) (by positivity))
                  (hδ_d1 y hyU) (norm_nonneg _) (by positivity)
            _ = K₂ * C₁ ^ 2 * ε⁻¹ ^ 2 := by ring
        calc _ ≤ _ := norm_add_le _ _
          _ ≤ K₁ * C₂ * ε⁻¹ ^ 2 + K₂ * C₁ ^ 2 * ε⁻¹ ^ 2 := add_le_add ht1 ht2
          _ = (K₂ * C₁ ^ 2 + K₁ * C₂) * ε⁻¹ ^ 2 := by ring
      have hd_0 : |d y| ≤ 4 * D₀ * ε ^ 2 := by
        calc |d y| ≤ D₀ * (δ y) ^ 2 := hdiff0 y hyU
          _ ≤ D₀ * (2 * ε) ^ 2 :=
              mul_le_mul_of_nonneg_left ((sq_le_sq₀ hδ_pos.le (by positivity)).2 hδ_le) hD₀
          _ = 4 * D₀ * ε ^ 2 := by ring
      have hd_1_eq : ∀ z ∈ U, fderiv ℝ d z =
          fderiv ℝ (PaperLib.MeasureTheory.steinExt δ φ) z -
            fderiv ℝ (φ : Euclid3 → ℝ) z := fun z hz ↦ by
        have h1 := ((hE_cd2.contDiffAt (hU_open.mem_nhds hz)).differentiableAt
          (by norm_num)).hasFDerivAt
        have h2 := (φ.contDiff.differentiable (by simp) z).hasFDerivAt
        exact (h1.fun_sub h2).fderiv
      have hd_1 : ‖fderiv ℝ d y‖ ≤ 2 * D₁ * ε := by
        rw [hd_1_eq y hyU]
        calc _ ≤ D₁ * δ y := hdiff1 y hyU
          _ ≤ D₁ * (2 * ε) := mul_le_mul_of_nonneg_left hδ_le hD₁
          _ = 2 * D₁ * ε := by ring
      have hd_2 : ‖fderiv ℝ (fderiv ℝ d) y‖ ≤ D₂ := by
        have hev : fderiv ℝ d =ᶠ[𝓝 y]
            fun z ↦ fderiv ℝ (PaperLib.MeasureTheory.steinExt δ φ) z -
              fderiv ℝ (φ : Euclid3 → ℝ) z := by
          filter_upwards [hU_nhds] with z hz using hd_1_eq z hz
        have h1 : HasFDerivAt (fderiv ℝ (PaperLib.MeasureTheory.steinExt δ φ))
            (fderiv ℝ (fderiv ℝ (PaperLib.MeasureTheory.steinExt δ φ)) y) y :=
          (((hE_cd2.fderiv_of_isOpen hU_open le_rfl).contDiffAt hU_nhds).differentiableAt
            one_ne_zero).hasFDerivAt
        have h2 : HasFDerivAt (fderiv ℝ (φ : Euclid3 → ℝ))
            (fderiv ℝ (fderiv ℝ (φ : Euclid3 → ℝ)) y) y :=
          ((φ.contDiff.fderiv_right (m := ∞) (by simp)).differentiable (by simp) y).hasFDerivAt
        rw [((h1.fun_sub h2).congr_of_eventuallyEq hev).fderiv]
        exact hdiff2 y hyU
      have hprod_d1 : ∀ z ∈ U,
          HasFDerivAt (fun w ↦ g w * d w) (g z • fderiv ℝ d z + d z • fderiv ℝ g z) z :=
        fun z hz ↦ by
          have hg_z := ((hg_cd2.contDiffAt (hU_open.mem_nhds hz)).differentiableAt
            (by norm_num)).hasFDerivAt
          have hd_z := ((hd_cd2.contDiffAt (hU_open.mem_nhds hz)).differentiableAt
            (by norm_num)).hasFDerivAt
          exact hg_z.fun_mul hd_z
      have hgl_d1 : ∀ z ∈ U, HasFDerivAt (glueExt δ φ ε)
          (fderiv ℝ (φ : Euclid3 → ℝ) z +
            (g z • fderiv ℝ d z + d z • fderiv ℝ g z)) z :=
        fun z hz ↦ (φ.contDiff.differentiable (by simp) z).hasFDerivAt.fun_add (hprod_d1 z hz)
      interval_cases i
      · rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
        have hφ0 : |φ y| ≤ M_raw := by
          simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hM_raw 0 (by omega) y
        have hε2 : ε ^ 2 ≤ 1 := by nlinarith
        calc |φ y + g y * d y| ≤ |φ y| + |g y * d y| := abs_add_le _ _
          _ = |φ y| + |g y| * |d y| := by rw [abs_mul]
          _ ≤ M_raw + 1 * (4 * D₀ * ε ^ 2) :=
              add_le_add hφ0 (mul_le_mul (abs_transChi_le_one _) hd_0 (abs_nonneg _) zero_le_one)
          _ ≤ M_raw + 4 * D₀ := by nlinarith
          _ ≤ C_band := by
              dsimp [C_band]
              linarith [show 0 ≤ M_E + (4 * K₁ * C₁ * D₀ + 2 * D₁) +
                (4 * (K₂ * C₁ ^ 2 + K₁ * C₂) * D₀ +
                  4 * K₁ * C₁ * D₁ + D₂) by positivity]
      · rw [norm_iteratedFDeriv_one, (hgl_d1 y hyU).fderiv]
        have hφ1 : ‖fderiv ℝ (φ : Euclid3 → ℝ) y‖ ≤ M_raw := by
          simpa [norm_iteratedFDeriv_one] using hM_raw 1 (by omega) y
        have hgd : ‖g y • fderiv ℝ d y‖ ≤ 2 * D₁ := by
          rw [norm_smul, Real.norm_eq_abs]
          calc |g y| * ‖fderiv ℝ d y‖ ≤ 1 * (2 * D₁ * ε) :=
                mul_le_mul (abs_transChi_le_one _) hd_1 (norm_nonneg _) zero_le_one
            _ ≤ 2 * D₁ := by nlinarith
        have hdg : ‖d y • fderiv ℝ g y‖ ≤ 4 * K₁ * C₁ * D₀ := by
          rw [norm_smul, Real.norm_eq_abs]
          calc |d y| * ‖fderiv ℝ g y‖ ≤ (4 * D₀ * ε ^ 2) * (K₁ * C₁ * ε⁻¹) :=
                mul_le_mul hd_0 hg_d1_norm (norm_nonneg _) (by positivity)
            _ = 4 * K₁ * C₁ * D₀ * ε := by field_simp [hε_pos.ne']
            _ ≤ 4 * K₁ * C₁ * D₀ := by
                nlinarith [show 0 ≤ 4 * K₁ * C₁ * D₀ by positivity]
        calc ‖fderiv ℝ (φ : Euclid3 → ℝ) y +
              (g y • fderiv ℝ d y + d y • fderiv ℝ g y)‖
            ≤ ‖fderiv ℝ (φ : Euclid3 → ℝ) y‖ +
              (‖g y • fderiv ℝ d y‖ + ‖d y • fderiv ℝ g y‖) :=
              (norm_add_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))
          _ ≤ M_raw + (2 * D₁ + 4 * K₁ * C₁ * D₀) := add_le_add hφ1 (add_le_add hgd hdg)
          _ ≤ C_band := by
              dsimp [C_band]
              linarith [show 0 ≤ M_E + 4 * D₀ +
                (4 * (K₂ * C₁ ^ 2 + K₁ * C₂) * D₀ +
                  4 * K₁ * C₁ * D₁ + D₂) by positivity]
      · rw [norm_iteratedFDeriv_two_eq]
        have hev1 : fderiv ℝ (glueExt δ φ ε) =ᶠ[𝓝 y]
            fun z ↦ fderiv ℝ (φ : Euclid3 → ℝ) z +
              (g z • fderiv ℝ d z + d z • fderiv ℝ g z) := by
          filter_upwards [hU_nhds] with z hz using (hgl_d1 z hz).fderiv
        have hφ2_at : HasFDerivAt (fderiv ℝ (φ : Euclid3 → ℝ))
            (fderiv ℝ (fderiv ℝ (φ : Euclid3 → ℝ)) y) y :=
          ((φ.contDiff.fderiv_right (m := ∞) (by simp)).differentiable (by simp) y).hasFDerivAt
        have hg_at0 := ((hg_cd2.contDiffAt hU_nhds).differentiableAt (by norm_num)).hasFDerivAt
        have hd_at0 := ((hd_cd2.contDiffAt hU_nhds).differentiableAt (by norm_num)).hasFDerivAt
        have hg1_at : HasFDerivAt (fderiv ℝ g) (fderiv ℝ (fderiv ℝ g) y) y :=
          (((hg_cd2.fderiv_of_isOpen hU_open le_rfl).contDiffAt hU_nhds).differentiableAt
            one_ne_zero).hasFDerivAt
        have hd1_at : HasFDerivAt (fderiv ℝ d) (fderiv ℝ (fderiv ℝ d) y) y :=
          ((hd_cd1.contDiffAt hU_nhds).differentiableAt one_ne_zero).hasFDerivAt
        have hgl2 := (hφ2_at.fun_add ((hg_at0.fun_smul hd1_at).fun_add
          (hd_at0.fun_smul hg1_at))).congr_of_eventuallyEq hev1
        rw [hgl2.fderiv]
        have hφ2 : ‖fderiv ℝ (fderiv ℝ (φ : Euclid3 → ℝ)) y‖ ≤ M_raw := by
          rw [← norm_iteratedFDeriv_two_eq]; exact hM_raw 2 le_rfl y
        have ht1 : ‖g y • fderiv ℝ (fderiv ℝ d) y‖ ≤ D₂ := by
          rw [norm_smul, Real.norm_eq_abs]
          calc |g y| * ‖fderiv ℝ (fderiv ℝ d) y‖ ≤ 1 * D₂ :=
                mul_le_mul (abs_transChi_le_one _) hd_2 (norm_nonneg _) zero_le_one
            _ = D₂ := one_mul _
        have ht2 :
            ‖(fderiv ℝ g y).smulRight (fderiv ℝ d y)‖ ≤ 2 * K₁ * C₁ * D₁ := by
          calc _ = ‖fderiv ℝ g y‖ * ‖fderiv ℝ d y‖ :=
                ContinuousLinearMap.norm_smulRight_apply _ _
            _ ≤ (K₁ * C₁ * ε⁻¹) * (2 * D₁ * ε) :=
                mul_le_mul hg_d1_norm hd_1 (norm_nonneg _) (by positivity)
            _ = 2 * K₁ * C₁ * D₁ := by field_simp [hε_pos.ne']
        have ht3 :
            ‖d y • fderiv ℝ (fderiv ℝ g) y‖ ≤
              4 * (K₂ * C₁ ^ 2 + K₁ * C₂) * D₀ := by
          rw [norm_smul, Real.norm_eq_abs]
          calc |d y| * ‖fderiv ℝ (fderiv ℝ g) y‖
              ≤ (4 * D₀ * ε ^ 2) * ((K₂ * C₁ ^ 2 + K₁ * C₂) * ε⁻¹ ^ 2) :=
                mul_le_mul hd_0 hg_d2_norm (norm_nonneg _) (by positivity)
            _ = 4 * (K₂ * C₁ ^ 2 + K₁ * C₂) * D₀ := by field_simp [hε_pos.ne']
        have ht4 :
            ‖(fderiv ℝ d y).smulRight (fderiv ℝ g y)‖ ≤ 2 * K₁ * C₁ * D₁ := by
          calc _ = ‖fderiv ℝ d y‖ * ‖fderiv ℝ g y‖ :=
                ContinuousLinearMap.norm_smulRight_apply _ _
            _ ≤ (2 * D₁ * ε) * (K₁ * C₁ * ε⁻¹) :=
                mul_le_mul hd_1 hg_d1_norm (norm_nonneg _) (by positivity)
            _ = 2 * K₁ * C₁ * D₁ := by field_simp [hε_pos.ne']
        let a₁ := g y • fderiv ℝ (fderiv ℝ d) y
        let a₂ := (fderiv ℝ g y).smulRight (fderiv ℝ d y)
        let a₃ := d y • fderiv ℝ (fderiv ℝ g) y
        let a₄ := (fderiv ℝ d y).smulRight (fderiv ℝ g y)
        have htri :
            ‖fderiv ℝ (fderiv ℝ (φ : Euclid3 → ℝ)) y +
                ((a₁ + a₂) + (a₃ + a₄))‖ ≤
            ‖fderiv ℝ (fderiv ℝ (φ : Euclid3 → ℝ)) y‖ +
              (‖a₁‖ + ‖a₂‖) + (‖a₃‖ + ‖a₄‖) := by
          have h0 := norm_add_le (fderiv ℝ (fderiv ℝ (φ : Euclid3 → ℝ)) y)
            ((a₁ + a₂) + (a₃ + a₄))
          have h1 := norm_add_le (a₁ + a₂) (a₃ + a₄)
          have h2 := norm_add_le a₁ a₂
          have h3 := norm_add_le a₃ a₄
          linarith
        calc _ ≤ _ := htri
          _ ≤ M_raw + (D₂ + 2 * K₁ * C₁ * D₁) +
                (4 * (K₂ * C₁ ^ 2 + K₁ * C₂) * D₀ + 2 * K₁ * C₁ * D₁) := by linarith
          _ ≤ C_band := by dsimp [C_band]; linarith [show 0 ≤ M_E + 4 * D₀ +
              (4 * K₁ * C₁ * D₀ + 2 * D₁) by positivity]

private lemma lpNorm_le_of_eq_zero_outside {E : Type*} [NormedAddCommGroup E]
    {f : Euclid3 → E} {B : Set Euclid3} (hB_meas : MeasurableSet B)
    (hB_fin : volume B ≠ ⊤) {C : ℝ} (hC : 0 ≤ C)
    (hf_meas : AEStronglyMeasurable f (volume : Measure Euclid3))
    (hsupp : ∀ y ∉ B, f y = 0) (hbd : ∀ y ∈ B, ‖f y‖ ≤ C) :
    lpNorm f 2 (volume : Measure Euclid3) ≤ C * (volume B).toReal ^ (1 / 2 : ℝ) := by
  have he : eLpNorm f 2 (volume : Measure Euclid3) ≤
      ENNReal.ofReal C * (volume B) ^ (1 / 2 : ℝ) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hf_meas]
    simp only [ENNReal.toReal_ofNat]
    have hint : (∫⁻ y, ‖f y‖ₑ ^ (2 : ℝ)) ≤ ENNReal.ofReal (C ^ 2) * volume B := by
      calc ∫⁻ y, ‖f y‖ₑ ^ (2 : ℝ)
          ≤ ∫⁻ y, B.indicator (fun _ ↦ ENNReal.ofReal (C ^ 2)) y := by
            refine lintegral_mono fun y ↦ ?_
            by_cases hy : y ∈ B
            · rw [indicator_of_mem hy, ← ofReal_norm,
                ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num)]
              exact ENNReal.ofReal_le_ofReal (by
                norm_cast; exact (sq_le_sq₀ (norm_nonneg _) hC).2 (hbd y hy))
            · rw [indicator_of_notMem hy, hsupp y hy, eNorm_zero,
                ENNReal.zero_rpow_of_pos (by norm_num)]
        _ = ENNReal.ofReal (C ^ 2) * volume B := by
            rw [lintegral_indicator hB_meas, setLIntegral_const]
    calc (∫⁻ y, ‖f y‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)
        ≤ (ENNReal.ofReal (C ^ 2) * volume B) ^ (1 / 2 : ℝ) :=
          ENNReal.rpow_le_rpow hint (by norm_num)
      _ = ENNReal.ofReal (C ^ 2) ^ (1 / 2 : ℝ) * (volume B) ^ (1 / 2 : ℝ) :=
          ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)
      _ = ENNReal.ofReal C * (volume B) ^ (1 / 2 : ℝ) := by
          congr 1
          rw [ENNReal.ofReal_rpow_of_nonneg (sq_nonneg C) (by norm_num : (0 : ℝ) ≤ 1 / 2),
            ← Real.rpow_natCast C 2, ← Real.rpow_mul hC]
          norm_num
  have hne : ENNReal.ofReal C * (volume B) ^ (1 / 2 : ℝ) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hB_fin)
  rw [lpNorm]
  calc (eLpNorm f 2 (volume : Measure Euclid3)).toReal
      ≤ (ENNReal.ofReal C * (volume B) ^ (1 / 2 : ℝ)).toReal := ENNReal.toReal_mono hne he
    _ = C * (volume B).toReal ^ (1 / 2 : ℝ) := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC, ENNReal.toReal_rpow]

private lemma lpNorm_split_three_le {E : Type*} [NormedAddCommGroup E]
    {f g₁ g₂ : Euclid3 → E} {U H B : Set Euclid3}
    (hU : MeasurableSet U) (hH : MeasurableSet H) (hB : MeasurableSet B)
    (hB_fin : volume B ≠ ⊤) (hΓ : volume (U ∪ H)ᶜ = 0)
    {C : ℝ} (hC : 0 ≤ C)
    (hfg₁ : ∀ y ∈ U, y ∉ B → f y = g₁ y)
    (hfg₂ : ∀ y ∈ H, f y = g₂ y)
    (hbdB : ∀ y ∈ B, ‖f y‖ ≤ C)
    (hf_meas : AEStronglyMeasurable f (volume : Measure Euclid3))
    (hg₁_lp : MemLp g₁ 2 (volume.restrict U))
    (hg₂_lp : MemLp g₂ 2 (volume.restrict H)) :
    lpNorm f 2 (volume : Measure Euclid3) ≤
      lpNorm g₁ 2 (volume.restrict U) + lpNorm g₂ 2 (volume.restrict H) +
        C * (volume B).toReal ^ (1 / 2 : ℝ) := by
  have hnorm_pt : ∀ᵐ y ∂(volume : Measure Euclid3),
      ‖f y‖ₑ ^ (2 : ℝ) ≤
        U.indicator (fun y ↦ ‖g₁ y‖ₑ ^ (2 : ℝ)) y +
        H.indicator (fun y ↦ ‖g₂ y‖ₑ ^ (2 : ℝ)) y +
        B.indicator (fun _ ↦ ENNReal.ofReal (C ^ 2)) y := by
    have hae : ∀ᵐ y ∂(volume : Measure Euclid3), y ∈ U ∪ H := by
      rw [ae_iff]; exact hΓ
    filter_upwards [hae] with y hy
    rcases hy with hyU | hyH
    · by_cases hyB : y ∈ B
      · calc ‖f y‖ₑ ^ (2 : ℝ)
            ≤ ENNReal.ofReal (C ^ 2) := by
              rw [← ofReal_norm,
                ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num)]
              exact ENNReal.ofReal_le_ofReal (by
                norm_cast; exact (sq_le_sq₀ (norm_nonneg _) hC).2 (hbdB y hyB))
          _ = B.indicator (fun _ ↦ ENNReal.ofReal (C ^ 2)) y := by rw [indicator_of_mem hyB]
          _ ≤ _ := le_add_self
      · rw [hfg₁ y hyU hyB]
        calc ‖g₁ y‖ₑ ^ (2 : ℝ)
            = U.indicator (fun y ↦ ‖g₁ y‖ₑ ^ (2 : ℝ)) y := by rw [indicator_of_mem hyU]
          _ ≤ U.indicator (fun y ↦ ‖g₁ y‖ₑ ^ (2 : ℝ)) y +
                H.indicator (fun y ↦ ‖g₂ y‖ₑ ^ (2 : ℝ)) y := le_self_add
          _ ≤ _ := le_self_add
    · rw [hfg₂ y hyH]
      calc ‖g₂ y‖ₑ ^ (2 : ℝ)
          = H.indicator (fun y ↦ ‖g₂ y‖ₑ ^ (2 : ℝ)) y := by rw [indicator_of_mem hyH]
        _ ≤ U.indicator (fun y ↦ ‖g₁ y‖ₑ ^ (2 : ℝ)) y +
              H.indicator (fun y ↦ ‖g₂ y‖ₑ ^ (2 : ℝ)) y := le_add_self
        _ ≤ _ := le_self_add
  have hint_le : (∫⁻ y, ‖f y‖ₑ ^ (2 : ℝ)) ≤
      (∫⁻ y in U, ‖g₁ y‖ₑ ^ (2 : ℝ)) + (∫⁻ y in H, ‖g₂ y‖ₑ ^ (2 : ℝ)) +
        ENNReal.ofReal (C ^ 2) * volume B := by
    calc ∫⁻ y, ‖f y‖ₑ ^ (2 : ℝ)
        ≤ ∫⁻ y, (U.indicator (fun y ↦ ‖g₁ y‖ₑ ^ (2 : ℝ)) y +
            H.indicator (fun y ↦ ‖g₂ y‖ₑ ^ (2 : ℝ)) y +
            B.indicator (fun _ ↦ ENNReal.ofReal (C ^ 2)) y) := lintegral_mono_ae hnorm_pt
      _ = (∫⁻ y, U.indicator (fun y ↦ ‖g₁ y‖ₑ ^ (2 : ℝ)) y) +
          (∫⁻ y, H.indicator (fun y ↦ ‖g₂ y‖ₑ ^ (2 : ℝ)) y) +
          (∫⁻ y, B.indicator (fun _ ↦ ENNReal.ofReal (C ^ 2)) y) := by
            have hm2 : AEMeasurable (H.indicator (fun y ↦ ‖g₂ y‖ₑ ^ (2 : ℝ))) volume :=
              (aemeasurable_indicator_iff hH).mpr
                (hg₂_lp.aestronglyMeasurable.eNorm.pow_const (2 : ℝ))
            have hm3 : AEMeasurable (B.indicator (fun _ ↦ ENNReal.ofReal (C ^ 2))) volume :=
              (measurable_const.indicator hB).aemeasurable
            rw [lintegral_add_right' _ hm3, lintegral_add_right' _ hm2]
      _ = (∫⁻ y in U, ‖g₁ y‖ₑ ^ (2 : ℝ)) +
            (∫⁻ y in H, ‖g₂ y‖ₑ ^ (2 : ℝ)) +
            ENNReal.ofReal (C ^ 2) * volume B := by
          rw [lintegral_indicator hU, lintegral_indicator hH, lintegral_indicator hB,
            setLIntegral_const]
  have hsub_add :
      ∀ a b : ℝ≥0∞, (a + b) ^ (1 / 2 : ℝ) ≤ a ^ (1 / 2 : ℝ) + b ^ (1 / 2 : ℝ) :=
    fun a b ↦ ENNReal.rpow_add_le_add_rpow a b (by norm_num) (by norm_num)
  have heLp_le : eLpNorm f 2 (volume : Measure Euclid3) ≤
      eLpNorm g₁ 2 (volume.restrict U) + eLpNorm g₂ 2 (volume.restrict H) +
        ENNReal.ofReal C * (volume B) ^ (1 / 2 : ℝ) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hf_meas,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
        hg₁_lp.aestronglyMeasurable,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
        hg₂_lp.aestronglyMeasurable]
    simp only [ENNReal.toReal_ofNat]
    calc (∫⁻ y, ‖f y‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)
        ≤ ((∫⁻ y in U, ‖g₁ y‖ₑ ^ (2 : ℝ)) +
            (∫⁻ y in H, ‖g₂ y‖ₑ ^ (2 : ℝ)) +
            ENNReal.ofReal (C ^ 2) * volume B) ^ (1 / 2 : ℝ) :=
          ENNReal.rpow_le_rpow hint_le (by norm_num)
      _ ≤ ((∫⁻ y in U, ‖g₁ y‖ₑ ^ (2 : ℝ)) +
            (∫⁻ y in H, ‖g₂ y‖ₑ ^ (2 : ℝ))) ^ (1 / 2 : ℝ) +
            (ENNReal.ofReal (C ^ 2) * volume B) ^ (1 / 2 : ℝ) := hsub_add _ _
      _ ≤ (∫⁻ y in U, ‖g₁ y‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) +
            (∫⁻ y in H, ‖g₂ y‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) +
            (ENNReal.ofReal (C ^ 2) * volume B) ^ (1 / 2 : ℝ) :=
          add_le_add (hsub_add _ _) le_rfl
      _ = _ := by
          congr 1
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
            ENNReal.ofReal_rpow_of_nonneg (sq_nonneg C) (by norm_num : (0 : ℝ) ≤ 1 / 2),
            ← Real.rpow_natCast C 2, ← Real.rpow_mul hC]
          norm_num
  have h1_nt : eLpNorm g₁ 2 (volume.restrict U) ≠ ⊤ := hg₁_lp.eLpNorm_lt_top.ne
  have h2_nt : eLpNorm g₂ 2 (volume.restrict H) ≠ ⊤ := hg₂_lp.eLpNorm_lt_top.ne
  have h3_nt : ENNReal.ofReal C * (volume B) ^ (1 / 2 : ℝ) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hB_fin)
  rw [lpNorm, lpNorm, lpNorm]
  calc (eLpNorm f 2 (volume : Measure Euclid3)).toReal
      ≤ (eLpNorm g₁ 2 (volume.restrict U) + eLpNorm g₂ 2 (volume.restrict H) +
          ENNReal.ofReal C * (volume B) ^ (1 / 2 : ℝ)).toReal :=
        ENNReal.toReal_mono
          (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨h1_nt, h2_nt⟩, h3_nt⟩)
          heLp_le
    _ = (eLpNorm g₁ 2 (volume.restrict U)).toReal + (eLpNorm g₂ 2 (volume.restrict H)).toReal +
          C * (volume B).toReal ^ (1 / 2 : ℝ) := by
        rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨h1_nt, h2_nt⟩) h3_nt,
          ENNReal.toReal_add h1_nt h2_nt, ENNReal.toReal_mul, ENNReal.toReal_ofReal hC,
          ENNReal.toReal_rpow]

/-- Construction of the $W^{2,2}(\mathbb{R}^3)$ Stein extension of any test function
$\varphi \in C_c^\infty(\mathbb{R}^3)$, with $W^{2,2}$ norm controlled uniformly in $M$ by the
$W^{2,2}(H)$ norm of $\varphi|_H$. -/
private lemma exists_testFunction_steinExt_wkp
    {ψ : EuclideanSpace ℝ (Fin 2) → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hψ : ∀ x' z' : EuclideanSpace ℝ (Fin 2), |ψ x' - ψ z'| ≤ M * ‖x' - z'‖) :
    let H : Opens Euclid3 := ⟨{y | verticalCoord y < ψ (tangentialCoord y)},
      PaperLib.MeasureTheory.isOpen_hypograph_of_lipschitz (lipschitzWith_of_bound hM hψ)⟩
    ∃ (δ : Euclid3 → ℝ) (C : ℝ), 0 ≤ C ∧
      ∀ φ : 𝓓((⊤ : Opens Euclid3), ℝ),
        ∃ u : TauCeti.Wkp volume (⊤ : Opens Euclid3) 2 2,
          (TauCeti.Wkp.value 2 u : Euclid3 → ℝ) =ᵐ[volume]
            PaperLib.MeasureTheory.steinExt δ φ ∧
          TauCeti.Wkp.restrictL (le_top : H ≤ ⊤) 2 u =
            TauCeti.Wkp.restrictL (le_top : H ≤ ⊤) 2
              (TauCeti.Wkp.ofTestFunctionₗ (mu := volume) (Omega := (⊤ : Opens Euclid3))
                (p := 2) 2 φ) ∧
          ‖u‖ ≤ C * ‖TauCeti.Wkp.restrictL (le_top : H ≤ ⊤) 2
            (TauCeti.Wkp.ofTestFunctionₗ (mu := volume) (Omega := (⊤ : Opens Euclid3))
              (p := 2) 2 φ)‖ := by
  intro H
  obtain ⟨δ, C₀, C₁, C₂, _, hC₀, hC₁, hC₂, _, hδ_cont, hδ_zero, hδ_cd2, hδ_equiv,
    hδ_d1, hδ_d2, hδ_refl, hδ_deriv⟩ := exists_regularizedDistance_of_lipschitz hM hψ
  let U : Set Euclid3 := {y | ψ (tangentialCoord y) < verticalCoord y}
  have hU_open : IsOpen U :=
    isOpen_lt ((lipschitzWith_of_bound hM hψ).continuous.comp continuous_tangentialCoord3)
      (continuous_verticalCoord 3)
  have hδ_pos : ∀ y ∈ U, 0 < δ y := fun y hy ↦ by
    have h1 := (hδ_equiv y hy).1
    have hgap : 0 < verticalCoord y - ψ (tangentialCoord y) := sub_pos.mpr hy
    linarith
  obtain ⟨A₀, A₁, A₂, hA₀, hA₁, hA₂, hstein⟩ :=
    PaperLib.MeasureTheory.steinExt_contDiffOn_and_bounds hU_open hC₁ hC₂ hδ_cd2 hδ_pos
      hδ_d1 hδ_d2
  let C : ℝ := A₀ + A₁ + A₂ + 3
  refine ⟨δ, C, by positivity, fun φ ↦ ?_⟩
  obtain ⟨M_raw, hM_raw_nn, hM_raw⟩ :=
    φ.hasCompactSupport.exists_bound_iteratedFDeriv φ.contDiff 2
  obtain ⟨hE_cd2, hbd0, hbd1, hbd2, D₀, D₁, D₂, hD₀, hD₁, hD₂,
    hdiff0, hdiff1, hdiff2⟩ :=
    hstein φ (φ.contDiff.of_le (by simp))
      ⟨M_raw, fun z ↦ by rw [← norm_iteratedFDeriv_two_eq]; exact hM_raw 2 le_rfl z⟩
  have hvol_Icc : volume.real (Icc (1 : ℝ) 2) = 1 := by
    rw [Measure.real, Real.volume_Icc]; norm_num
  let M_E : ℝ := (A₀ + A₁ + A₂) * M_raw
  have hE_bd : ∀ i ≤ 2, ∀ y ∈ U,
      ‖iteratedFDeriv ℝ i (PaperLib.MeasureTheory.steinExt δ φ) y‖ ≤ M_E := by
    intro i hi y hy
    have hconst_int (g : Euclid3 → ℝ) (hg_cont : Continuous g) (hg_bd : ∀ z, g z ≤ M_raw) :
        ∫ lam in Icc (1 : ℝ) 2, g (y - (lam * δ y) • steinE2) ≤ M_raw := by
      have hc : Continuous (fun lam : ℝ ↦ g (y - (lam * δ y) • steinE2)) := hg_cont.comp
        (continuous_const.sub ((continuous_id.mul continuous_const).smul continuous_const))
      calc ∫ lam in Icc (1 : ℝ) 2, g (y - (lam * δ y) • steinE2)
          ≤ ∫ _lam in Icc (1 : ℝ) 2, M_raw :=
            setIntegral_mono_on hc.continuousOn.integrableOn_Icc
              (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
              measurableSet_Icc fun lam _ ↦ hg_bd _
        _ = M_raw := by rw [setIntegral_const, smul_eq_mul, hvol_Icc, one_mul]
    interval_cases i
    · rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
      have h1 := hconst_int (fun z ↦ |φ z|) φ.contDiff.continuous.abs fun z ↦ by
        simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hM_raw 0 (by omega) z
      calc |PaperLib.MeasureTheory.steinExt δ φ y|
          ≤ A₀ * ∫ lam in Icc (1 : ℝ) 2, |φ (y - (lam * δ y) • steinE2)| := hbd0 y hy
        _ ≤ A₀ * M_raw := mul_le_mul_of_nonneg_left h1 hA₀
        _ ≤ M_E := by dsimp [M_E]; nlinarith
    · rw [norm_iteratedFDeriv_one]
      have h1 := hconst_int (fun z ↦ ‖fderiv ℝ (φ : Euclid3 → ℝ) z‖)
        (φ.contDiff.fderiv_right (m := ∞) (by simp)).continuous.norm fun z ↦ by
          simpa [norm_iteratedFDeriv_one] using hM_raw 1 (by omega) z
      calc ‖fderiv ℝ (PaperLib.MeasureTheory.steinExt δ φ) y‖
          ≤ A₁ * ∫ lam in Icc (1 : ℝ) 2,
              ‖fderiv ℝ (φ : Euclid3 → ℝ) (y - (lam * δ y) • steinE2)‖ := hbd1 y hy
        _ ≤ A₁ * M_raw := mul_le_mul_of_nonneg_left h1 hA₁
        _ ≤ M_E := by dsimp [M_E]; nlinarith
    · rw [norm_iteratedFDeriv_two_eq]
      have h1 := hconst_int (fun z ↦ ‖fderiv ℝ (fderiv ℝ (φ : Euclid3 → ℝ)) z‖)
        ((φ.contDiff.fderiv_right (m := ∞) (by simp)).fderiv_right
          (m := ∞) (by simp)).continuous.norm fun z ↦ by
          rw [← norm_iteratedFDeriv_two_eq]; exact hM_raw 2 le_rfl z
      calc ‖fderiv ℝ (fderiv ℝ (PaperLib.MeasureTheory.steinExt δ φ)) y‖
          ≤ A₂ * ∫ lam in Icc (1 : ℝ) 2,
              ‖fderiv ℝ (fderiv ℝ (φ : Euclid3 → ℝ))
                (y - (lam * δ y) • steinE2)‖ := hbd2 y hy
        _ ≤ A₂ * M_raw := mul_le_mul_of_nonneg_left h1 hA₂
        _ ≤ M_E := by dsimp [M_E]; nlinarith
  obtain ⟨hgl_cd2, C_band, hC_band, hband⟩ :=
    glueExt_contDiff_and_band_bounds hM hψ hC₁ hC₂ hδ_cont hδ_zero hδ_cd2 hδ_d1 hδ_d2 φ
      hE_cd2 (by positivity) hE_bd hD₀ hD₁ hD₂ hdiff0 hdiff1 hdiff2
  obtain ⟨R, hR_pos, hR_zero⟩ :=
    PaperLib.MeasureTheory.steinExt_eq_zero_outside_ball (lipschitzWith_of_bound hM hψ)
      hδ_zero hδ_refl φ.hasCompactSupport
  let ε : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hε_mem : ∀ n : ℕ, ε n ∈ Ioc (0 : ℝ) 1 := fun n ↦
    ⟨by positivity,
      div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)⟩
  have hgl_zero :
      ∀ n : ℕ, ∀ y : Euclid3, R < ‖y‖ → glueExt δ φ (ε n) y = 0 := fun n y hy ↦ by
    obtain ⟨h1, h2⟩ := hR_zero y hy
    simp [glueExt, h1, h2]
  have hgl_cs : ∀ n : ℕ, HasCompactSupport (glueExt δ φ (ε n)) := fun n ↦
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Euclid3) R)
      fun y hy ↦ by
        rw [mem_closedBall_zero_iff]
        by_contra hgt
        exact hy (hgl_zero n y (not_le.mp hgt))
  have hex_u : ∀ n : ℕ, ∃ u : TauCeti.Wkp volume (⊤ : Opens Euclid3) 2 2,
      (TauCeti.Wkp.value 2 u : Euclid3 → ℝ) =ᵐ[volume] glueExt δ φ (ε n) := fun n ↦ by
    have hcd : ContDiffOn ℝ 2 (glueExt δ φ (ε n)) ((⊤ : Opens Euclid3) : Set Euclid3) :=
      (hgl_cd2 (ε n) (hε_mem n).1).contDiffOn
    have hmem : ∀ i ≤ 2, MemLp (iteratedFDeriv ℝ i (glueExt δ φ (ε n))) 2
        (volume.restrict ((⊤ : Opens Euclid3) : Set Euclid3)) := fun i hi ↦ by
      rw [Opens.coe_top, Measure.restrict_univ]
      exact ((hgl_cd2 (ε n) (hε_mem n).1).continuous_iteratedFDeriv
        (by exact_mod_cast hi)).memLp_of_hasCompactSupport ((hgl_cs n).iteratedFDeriv i)
    obtain ⟨u, hu⟩ := TauCeti.Wkp.exists_value_ae_eq_of_contDiffOn (mu := volume)
      (Omega := (⊤ : Opens Euclid3)) (p := 2) 2 hcd hmem
    exact ⟨u, by simpa only [Opens.coe_top, Measure.restrict_univ] using hu⟩
  choose u hu_val using hex_u
  let B : ℕ → Set Euclid3 :=
    fun n ↦ {y ∈ U | δ y ≤ 2 * ε n} ∩ closedBall (0 : Euclid3) R
  have hB_meas : ∀ n : ℕ, MeasurableSet (B n) := fun n ↦
    (hU_open.measurableSet.inter (isClosed_le hδ_cont continuous_const).measurableSet).inter
      measurableSet_closedBall
  have hB_fin : ∀ n : ℕ, volume (B n) ≠ ⊤ := fun n ↦
    (lt_of_le_of_lt (measure_mono inter_subset_right) measure_closedBall_lt_top).ne
  have hB_anti : Antitone B := fun m n hmn y hy ↦ by
    refine ⟨⟨hy.1.1, hy.1.2.trans ?_⟩, hy.2⟩
    have hle : ε n ≤ ε m := one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast Nat.add_le_add_right hmn 1)
    linarith
  have hB_inter : ⋂ n : ℕ, B n = ∅ := by
    ext y
    simp only [mem_iInter, mem_empty_iff_false, iff_false]
    intro hall
    have hpos : 0 < δ y := hδ_pos y (hall 0).1.1
    obtain ⟨n, hn⟩ := exists_nat_gt (2 / δ y)
    have hle := (hall n).1.2
    have hlt : 2 * ε n < δ y := by
      dsimp [ε]
      rw [mul_one_div, div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
      have h1 : 2 < (n : ℝ) * δ y := (div_lt_iff₀ hpos).mp hn
      nlinarith
    linarith
  have hB_tendsto : Tendsto (fun n ↦ (volume (B n)).toReal ^ (1 / 2 : ℝ)) atTop (𝓝 0) := by
    have ht1 : Tendsto (fun n ↦ volume (B n)) atTop (𝓝 0) := by
      have h := tendsto_measure_iInter_atTop (μ := (volume : Measure Euclid3))
        (fun n ↦ (hB_meas n).nullMeasurableSet) hB_anti ⟨0, hB_fin 0⟩
      simpa [Function.comp_def, hB_inter] using h
    have ht2 : Tendsto (fun n ↦ (volume (B n)).toReal) atTop (𝓝 0) := by
      simpa [Function.comp_def] using
        (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp ht1
    simpa [Function.comp_def, Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0)] using
      (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 2)).continuousAt.tendsto.comp ht2
  have hdiff_zero_outside : ∀ m n : ℕ, ∀ i ≤ 2, ∀ y ∉ B (min m n),
      iteratedFDeriv ℝ i (fun z ↦ glueExt δ φ (ε m) z - glueExt δ φ (ε n) z) y = 0 := by
    intro m n i _ y hyB
    have hmax : max (ε m) (ε n) = ε (min m n) := by
      rcases le_total m n with hle | hle
      · rw [min_eq_left hle, max_eq_left]
        exact one_div_le_one_div_of_le (by positivity)
          (by exact_mod_cast Nat.add_le_add_right hle 1)
      · rw [min_eq_right hle, max_eq_right]
        exact one_div_le_one_div_of_le (by positivity)
          (by exact_mod_cast Nat.add_le_add_right hle 1)
    have hmin_pos : 0 < min (ε m) (ε n) := lt_min (hε_mem m).1 (hε_mem n).1
    suffices hev : (fun z ↦ glueExt δ φ (ε m) z - glueExt δ φ (ε n) z) =ᶠ[𝓝 y]
        fun _ : Euclid3 ↦ (0 : ℝ) by
      rw [(hev.iteratedFDeriv ℝ i).eq_of_nhds]
      cases i with
      | zero => ext; simp
      | succ k => simp
    by_cases hball : y ∉ closedBall (0 : Euclid3) R
    · have hopen : IsOpen (closedBall (0 : Euclid3) R)ᶜ := isClosed_closedBall.isOpen_compl
      filter_upwards [hopen.mem_nhds hball] with z hz
      rw [mem_compl_iff, mem_closedBall_zero_iff, not_le] at hz
      simp [hgl_zero m z hz, hgl_zero n z hz]
    · push Not at hball
      have hnotA : ¬ (y ∈ U ∧ δ y ≤ 2 * ε (min m n)) := fun h ↦ hyB ⟨h, hball⟩
      by_cases hyU : y ∈ U
      · have hgt : 2 * ε (min m n) < δ y := lt_of_not_ge fun hle ↦ hnotA ⟨hyU, hle⟩
        have hopen : IsOpen {z : Euclid3 | 2 * ε (min m n) < δ z} :=
          isOpen_lt continuous_const hδ_cont
        filter_upwards [hopen.mem_nhds hgt] with z hz
        have hm1 : 2 ≤ δ z / ε m := (le_div_iff₀ (hε_mem m).1).mpr
          (by linarith [hmax ▸ le_max_left (ε m) (ε n)])
        have hn1 : 2 ≤ δ z / ε n := (le_div_iff₀ (hε_mem n).1).mpr
          (by linarith [hmax ▸ le_max_right (ε m) (ε n)])
        simp [glueExt, transChi_eq_one hm1, transChi_eq_one hn1]
      · have hδ0 : δ y = 0 := hδ_zero y hyU
        have hopen : IsOpen {z : Euclid3 | δ z < min (ε m) (ε n)} :=
          isOpen_lt hδ_cont continuous_const
        filter_upwards [hopen.mem_nhds (by linarith : δ y < min (ε m) (ε n))] with z hz
        have hm1 : δ z / ε m ≤ 1 := (div_le_one (hε_mem m).1).mpr
          (hz.le.trans (min_le_left _ _))
        have hn1 : δ z / ε n ≤ 1 := (div_le_one (hε_mem n).1).mpr
          (hz.le.trans (min_le_right _ _))
        simp [glueExt, transChi_eq_zero hm1, transChi_eq_zero hn1]
  have hdiff_bd : ∀ m n : ℕ, ∀ i ≤ 2, ∀ y ∈ B (min m n),
      ‖iteratedFDeriv ℝ i (fun z ↦ glueExt δ φ (ε m) z - glueExt δ φ (ε n) z) y‖ ≤
        2 * C_band := by
    intro m n i hi y hyB
    have hcdm : ContDiff ℝ i (glueExt δ φ (ε m)) :=
      (hgl_cd2 (ε m) (hε_mem m).1).of_le (by exact_mod_cast hi)
    have hcdn : ContDiff ℝ i (glueExt δ φ (ε n)) :=
      (hgl_cd2 (ε n) (hε_mem n).1).of_le (by exact_mod_cast hi)
    change ‖iteratedFDeriv ℝ i (glueExt δ φ (ε m) - glueExt δ φ (ε n)) y‖ ≤ _
    rw [iteratedFDeriv_sub hcdm hcdn]
    calc ‖iteratedFDeriv ℝ i (glueExt δ φ (ε m)) y -
            iteratedFDeriv ℝ i (glueExt δ φ (ε n)) y‖
        ≤ ‖iteratedFDeriv ℝ i (glueExt δ φ (ε m)) y‖ +
            ‖iteratedFDeriv ℝ i (glueExt δ φ (ε n)) y‖ := norm_sub_le _ _
      _ ≤ C_band + C_band :=
          add_le_add (hband (ε m) (hε_mem m) i hi y hyB.1.1)
            (hband (ε n) (hε_mem n) i hi y hyB.1.1)
      _ = 2 * C_band := by ring
  have hu_val' : ∀ k : ℕ, (TauCeti.Wkp.value 2 (u k) : Euclid3 → ℝ) =ᵐ[
      volume.restrict ((⊤ : Opens Euclid3) : Set Euclid3)] glueExt δ φ (ε k) := fun k ↦ by
    simpa only [Opens.coe_top, Measure.restrict_univ] using hu_val k
  have hnorm_diff : ∀ m n : ℕ,
      ‖u m - u n‖ ≤ 6 * C_band * (volume (B (min m n))).toReal ^ (1 / 2 : ℝ) := by
    intro m n
    have hcd : ContDiffOn ℝ 2 (fun z ↦ glueExt δ φ (ε m) z - glueExt δ φ (ε n) z)
        ((⊤ : Opens Euclid3) : Set Euclid3) :=
      ((hgl_cd2 (ε m) (hε_mem m).1).sub (hgl_cd2 (ε n) (hε_mem n).1)).contDiffOn
    have hae : (TauCeti.Wkp.value 2 (u m - u n) : Euclid3 → ℝ) =ᵐ[
        volume.restrict ((⊤ : Opens Euclid3) : Set Euclid3)]
        fun z ↦ glueExt δ φ (ε m) z - glueExt δ φ (ε n) z := by
      have hvsub : TauCeti.Wkp.value 2 (u m - u n) =
          TauCeti.Wkp.value 2 (u m) - TauCeti.Wkp.value 2 (u n) := by
        simp only [← TauCeti.Wkp.valueL_apply, map_sub]
      rw [hvsub]
      filter_upwards [Lp.coeFn_sub (TauCeti.Wkp.value 2 (u m)) (TauCeti.Wkp.value 2 (u n)),
        hu_val' m, hu_val' n] with z hsub hm hn
      rw [hsub, Pi.sub_apply, hm, hn]
    have hle := TauCeti.Wkp.norm_le_sum_lpNorm_iteratedFDeriv_of_contDiffOn 2 (u m - u n) hcd hae
    simp only [Opens.coe_top, Measure.restrict_univ] at hle
    have hterm : ∀ i ∈ Finset.range 3,
        lpNorm (iteratedFDeriv ℝ i
            (fun z ↦ glueExt δ φ (ε m) z - glueExt δ φ (ε n) z)) 2 volume ≤
          (2 * C_band) * (volume (B (min m n))).toReal ^ (1 / 2 : ℝ) := fun i hi ↦
      lpNorm_le_of_eq_zero_outside (hB_meas (min m n)) (hB_fin (min m n)) (by positivity)
        ((((hgl_cd2 (ε m) (hε_mem m).1).sub
          (hgl_cd2 (ε n) (hε_mem n).1)).continuous_iteratedFDeriv
          (by simp only [Finset.mem_range] at hi; exact_mod_cast (show i ≤ 2 by omega)))
          ).aestronglyMeasurable
        (hdiff_zero_outside m n i (by simp only [Finset.mem_range] at hi; omega))
        (hdiff_bd m n i (by simp only [Finset.mem_range] at hi; omega))
    calc ‖u m - u n‖
        ≤ ∑ i ∈ Finset.range 3,
            lpNorm (iteratedFDeriv ℝ i
              (fun z ↦ glueExt δ φ (ε m) z - glueExt δ φ (ε n) z)) 2 volume := hle
      _ ≤ ∑ _i ∈ Finset.range 3,
            (2 * C_band) * (volume (B (min m n))).toReal ^ (1 / 2 : ℝ) :=
          Finset.sum_le_sum hterm
      _ = 6 * C_band * (volume (B (min m n))).toReal ^ (1 / 2 : ℝ) := by
          simp [Finset.sum_const, Finset.card_range]; ring
  have hcauchy : CauchySeq u := by
    rw [Metric.cauchySeq_iff]
    intro δ' hδ'
    have ht :
        Tendsto (fun n ↦ 6 * C_band * (volume (B n)).toReal ^ (1 / 2 : ℝ)) atTop (𝓝 0) := by
      simpa using hB_tendsto.const_mul (6 * C_band)
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp ht) δ' hδ'
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    rw [dist_eq_norm]
    have hsub : B (min m n) ⊆ B N := hB_anti (le_min hm hn)
    have hvol_le : (volume (B (min m n))).toReal ^ (1 / 2 : ℝ) ≤
        (volume (B N)).toReal ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow ENNReal.toReal_nonneg
        (ENNReal.toReal_mono (hB_fin N) (measure_mono hsub)) (by norm_num)
    have hN' := hN N le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hN'
    exact (hnorm_diff m n).trans_lt
      ((mul_le_mul_of_nonneg_left hvol_le (by positivity)).trans_lt hN')
  obtain ⟨u_lim, hu_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hE_cont : Continuous (PaperLib.MeasureTheory.steinExt δ φ) :=
    PaperLib.MeasureTheory.continuous_steinExt hδ_cont φ.contDiff.continuous
  have hE_cs : HasCompactSupport (PaperLib.MeasureTheory.steinExt δ φ) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Euclid3) R)
      fun y hy ↦ by
        rw [mem_closedBall_zero_iff]
        by_contra hgt
        exact hy (hR_zero y (not_le.mp hgt)).2
  have hE_lp : MemLp (PaperLib.MeasureTheory.steinExt δ φ) 2
      (volume.restrict ((⊤ : Opens Euclid3) : Set Euclid3)) := by
    rw [Opens.coe_top, Measure.restrict_univ]
    exact hE_cont.memLp_of_hasCompactSupport hE_cs
  have hu_lim_val :
      (TauCeti.Wkp.value 2 u_lim : Euclid3 → ℝ) =ᵐ[volume]
        PaperLib.MeasureTheory.steinExt δ φ := by
    have ht1 : Tendsto (fun n ↦ TauCeti.Wkp.value 2 (u n)) atTop
        (𝓝 (TauCeti.Wkp.value 2 u_lim)) := by
      simp only [← TauCeti.Wkp.valueL_apply]
      exact ((TauCeti.Wkp.valueL (mu := volume) (Omega := (⊤ : Opens Euclid3)) (p := 2)
        2).continuous.tendsto u_lim).comp hu_lim
    have ht2 : Tendsto (fun n ↦ TauCeti.Wkp.value 2 (u n)) atTop
        (𝓝 (hE_lp.toLp (PaperLib.MeasureTheory.steinExt δ φ))) := by
      rw [Metric.tendsto_atTop]
      intro δ' hδ'
      have ht : Tendsto (fun n ↦ (C_band + M_E) * (volume (B n)).toReal ^ (1 / 2 : ℝ))
          atTop (𝓝 0) := by
        simpa using hB_tendsto.const_mul (C_band + M_E)
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp ht) δ' hδ'
      refine ⟨N, fun n hn ↦ ?_⟩
      rw [dist_eq_norm]
      have hsub_ae :
          ⇑(TauCeti.Wkp.value 2 (u n) - hE_lp.toLp (PaperLib.MeasureTheory.steinExt δ φ))
            =ᵐ[volume.restrict ((⊤ : Opens Euclid3) : Set Euclid3)]
          fun y ↦ glueExt δ φ (ε n) y - PaperLib.MeasureTheory.steinExt δ φ y := by
        filter_upwards
          [Lp.coeFn_sub (TauCeti.Wkp.value 2 (u n))
            (hE_lp.toLp (PaperLib.MeasureTheory.steinExt δ φ)),
          hu_val' n, hE_lp.coeFn_toLp] with y hsub hu1 he1
        rw [hsub, Pi.sub_apply, hu1, he1]
      have hnorm_eq :
          ‖TauCeti.Wkp.value 2 (u n) - hE_lp.toLp (PaperLib.MeasureTheory.steinExt δ φ)‖ =
          lpNorm (fun y ↦ glueExt δ φ (ε n) y - PaperLib.MeasureTheory.steinExt δ φ y)
            2 volume := by
        rw [Lp.norm_def, lpNorm, eLpNorm_congr_ae hsub_ae, Opens.coe_top, Measure.restrict_univ]
      rw [hnorm_eq]
      have hzero_out :
          ∀ y ∉ B n, glueExt δ φ (ε n) y - PaperLib.MeasureTheory.steinExt δ φ y = 0 :=
        fun y hyB ↦ by
        by_cases hball : y ∉ closedBall (0 : Euclid3) R
        · rw [mem_closedBall_zero_iff, not_le] at hball
          rw [hgl_zero n y hball, (hR_zero y hball).2, sub_self]
        · push Not at hball
          by_cases hyU : y ∈ U
          · have hgt : 2 * ε n < δ y := lt_of_not_ge fun hle ↦ hyB ⟨⟨hyU, hle⟩, hball⟩
            simp [glueExt, transChi_eq_one ((le_div_iff₀ (hε_mem n).1).mpr hgt.le)]
          · have hδ0 : δ y = 0 := hδ_zero y hyU
            rw [PaperLib.MeasureTheory.steinExt_eq_self_of_zero hδ0]
            simp [glueExt, hδ0, transChi_eq_zero zero_le_one]
      have hbd_in : ∀ y ∈ B n,
          ‖glueExt δ φ (ε n) y - PaperLib.MeasureTheory.steinExt δ φ y‖ ≤ C_band + M_E :=
        fun y hyB ↦ by
        calc ‖glueExt δ φ (ε n) y - PaperLib.MeasureTheory.steinExt δ φ y‖
            ≤ ‖glueExt δ φ (ε n) y‖ + ‖PaperLib.MeasureTheory.steinExt δ φ y‖ :=
              norm_sub_le _ _
          _ ≤ C_band + M_E := add_le_add
              (by simpa [norm_iteratedFDeriv_zero] using
                hband (ε n) (hε_mem n) 0 (by omega) y hyB.1.1)
              (by simpa [norm_iteratedFDeriv_zero] using hE_bd 0 (by omega) y hyB.1.1)
      have hle := lpNorm_le_of_eq_zero_outside (hB_meas n) (hB_fin n) (by positivity)
        ((hgl_cd2 (ε n) (hε_mem n).1).continuous.sub hE_cont).aestronglyMeasurable
        hzero_out hbd_in
      have hNn := hN n hn
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hNn
      exact hle.trans_lt hNn
    have heq :
        TauCeti.Wkp.value 2 u_lim = hE_lp.toLp (PaperLib.MeasureTheory.steinExt δ φ) :=
      tendsto_nhds_unique ht1 ht2
    rw [heq]
    simpa only [Opens.coe_top, Measure.restrict_univ] using hE_lp.coeFn_toLp
  have hrestr : TauCeti.Wkp.restrictL (le_top : H ≤ ⊤) 2 u_lim =
      TauCeti.Wkp.restrictL (le_top : H ≤ ⊤) 2 (TauCeti.Wkp.ofTestFunctionₗ 2 φ) := by
    have hconst : ∀ n : ℕ, TauCeti.Wkp.restrictL (le_top : H ≤ ⊤) 2 (u n) =
        TauCeti.Wkp.restrictL (le_top : H ≤ ⊤) 2
          (TauCeti.Wkp.ofTestFunctionₗ 2 φ) := fun n ↦ by
      refine TauCeti.Wkp.restrictL_eq_of_value_ae_eq (le_top : H ≤ ⊤) 2 ?_
      have h1 : (TauCeti.Wkp.value 2 (u n) : Euclid3 → ℝ) =ᵐ[volume.restrict H]
          (φ : Euclid3 → ℝ) := by
        filter_upwards [ae_restrict_of_ae (hu_val n), ae_restrict_mem H.isOpen.measurableSet]
          with y hy hyH
        rw [hy]
        have hnotU : y ∉ U := fun h ↦
          lt_asymm (show verticalCoord y < ψ (tangentialCoord y) from hyH)
            (show ψ (tangentialCoord y) < verticalCoord y from h)
        simp [glueExt, hδ_zero y hnotU, transChi_eq_zero zero_le_one]
      have h2 : (TauCeti.Wkp.value 2
          (TauCeti.Wkp.restrictL (le_top : H ≤ ⊤) 2
            (TauCeti.Wkp.ofTestFunctionₗ (mu := volume)
              (Omega := (⊤ : Opens Euclid3)) (p := 2) 2 φ)) :
          Euclid3 → ℝ) =ᵐ[volume.restrict H] (φ : Euclid3 → ℝ) := by
        refine (TauCeti.Wkp.value_restrictL_ae (le_top : H ≤ ⊤) 2 _).trans ?_
        have htop : (TauCeti.Wkp.value 2 (TauCeti.Wkp.ofTestFunctionₗ (mu := volume)
            (Omega := (⊤ : Opens Euclid3)) (p := 2) 2 φ) : Euclid3 → ℝ) =ᵐ[
            volume.restrict ((⊤ : Opens Euclid3) : Set Euclid3)] (φ : Euclid3 → ℝ) := by
          rw [TauCeti.Wkp.value_ofTestFunctionₗ]
          exact TauCeti.testFunctionLp_apply_ae 2 φ
        exact ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.mpr le_top) htop
      exact h1.trans h2.symm
    have ht := (TauCeti.Wkp.restrictL (mu := volume) (p := 2) (le_top : H ≤ ⊤)
      2).continuous.tendsto u_lim |>.comp hu_lim
    have ht_c : Tendsto (fun n ↦ TauCeti.Wkp.restrictL (le_top : H ≤ ⊤) 2 (u n)) atTop
        (𝓝 (TauCeti.Wkp.restrictL (le_top : H ≤ ⊤) 2
          (TauCeti.Wkp.ofTestFunctionₗ 2 φ))) := by
      simp only [hconst]; exact tendsto_const_nhds
    exact tendsto_nhds_unique ht ht_c
  let v := TauCeti.Wkp.restrictL (le_top : H ≤ ⊤) 2
    (TauCeti.Wkp.ofTestFunctionₗ (mu := volume) (Omega := (⊤ : Opens Euclid3)) (p := 2) 2 φ)
  have hv_ae :
      (TauCeti.Wkp.value 2 v : Euclid3 → ℝ) =ᵐ[volume.restrict H] (φ : Euclid3 → ℝ) := by
    refine (TauCeti.Wkp.value_restrictL_ae (le_top : H ≤ ⊤) 2 _).trans ?_
    have htop : (TauCeti.Wkp.value 2 (TauCeti.Wkp.ofTestFunctionₗ (mu := volume)
        (Omega := (⊤ : Opens Euclid3)) (p := 2) 2 φ) : Euclid3 → ℝ) =ᵐ[
        volume.restrict ((⊤ : Opens Euclid3) : Set Euclid3)] (φ : Euclid3 → ℝ) := by
      rw [TauCeti.Wkp.value_ofTestFunctionₗ]
      exact TauCeti.testFunctionLp_apply_ae 2 φ
    exact ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.mpr le_top) htop
  have hφ_H_lp :
      ∀ i ≤ 2, MemLp (iteratedFDeriv ℝ i (φ : Euclid3 → ℝ)) 2 (volume.restrict H) :=
    fun i hi ↦ TauCeti.Wkp.memLp_iteratedFDeriv_of_contDiffOn 2 v
      (φ.contDiff.of_le (by simp)).contDiffOn hv_ae i hi
  have hφ_H_bd : ∀ i ≤ 2,
      lpNorm (iteratedFDeriv ℝ i (φ : Euclid3 → ℝ)) 2 (volume.restrict H) ≤ ‖v‖ :=
    fun i hi ↦ TauCeti.Wkp.lpNorm_iteratedFDeriv_le_of_contDiffOn 2 v
      (φ.contDiff.of_le (by simp)).contDiffOn hv_ae i hi
  have hE_U_lp : ∀ i ≤ 2,
      MemLp (iteratedFDeriv ℝ i (PaperLib.MeasureTheory.steinExt δ φ)) 2
        (volume.restrict U) := by
    intro i hi
    have hmeas : AEStronglyMeasurable
        (iteratedFDeriv ℝ i (PaperLib.MeasureTheory.steinExt δ φ)) (volume.restrict U) :=
      (ContinuousOn.continuousOn_iteratedFDeriv hE_cd2 hU_open
        (by exact_mod_cast hi)).aestronglyMeasurable hU_open.measurableSet
    have hball_lp : MemLp ((closedBall (0 : Euclid3) R).indicator (fun _ : Euclid3 ↦ M_E)) 2
        (volume.restrict U) :=
      (memLp_indicator_const 2 measurableSet_closedBall.nullMeasurableSet M_E
        (Or.inr measure_closedBall_lt_top.ne)).restrict U
    refine hball_lp.mono' hmeas ?_
    filter_upwards [ae_restrict_mem hU_open.measurableSet] with y hyU
    by_cases hyR : y ∈ closedBall (0 : Euclid3) R
    · rw [indicator_of_mem hyR]
      exact hE_bd i hi y hyU
    · rw [indicator_of_notMem hyR]
      have hopen : IsOpen (closedBall (0 : Euclid3) R)ᶜ := isClosed_closedBall.isOpen_compl
      have hev : PaperLib.MeasureTheory.steinExt δ φ =ᶠ[𝓝 y] fun _ : Euclid3 ↦ (0 : ℝ) := by
        filter_upwards [hopen.mem_nhds hyR] with z hz
        rw [mem_compl_iff, mem_closedBall_zero_iff, not_le] at hz
        exact (hR_zero z hz).2
      rw [(hev.iteratedFDeriv ℝ i).eq_of_nhds]
      cases i with
      | zero => simp
      | succ k => simp
  have hE_U_bd0 :
      lpNorm (iteratedFDeriv ℝ 0 (PaperLib.MeasureTheory.steinExt δ φ)) 2 (volume.restrict U) ≤
        A₀ * ‖v‖ := by
    have h := PaperLib.MeasureTheory.lpNorm_le_of_pointwise_integral_bound
      (by norm_num : (1 : ℝ≥0∞) ≤ 2) (lipschitzWith_of_bound hM hψ) hδ_cont hδ_refl
      (fun y hy lam hlam ↦ ⟨(hδ_deriv y hy lam hlam).1, (hδ_deriv y hy lam hlam).2.2⟩)
      hA₀ (hE_U_lp 0 (by omega)).aestronglyMeasurable
      (φ.contDiff.continuous_iteratedFDeriv (by simp)) (hφ_H_lp 0 (by omega))
      (fun y hy ↦ by
        simp only [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
        exact hbd0 y hy)
    exact h.trans (mul_le_mul_of_nonneg_left (hφ_H_bd 0 (by omega)) hA₀)
  have hE_U_bd1 :
      lpNorm (iteratedFDeriv ℝ 1 (PaperLib.MeasureTheory.steinExt δ φ)) 2 (volume.restrict U) ≤
        A₁ * ‖v‖ := by
    have h := PaperLib.MeasureTheory.lpNorm_le_of_pointwise_integral_bound
      (by norm_num : (1 : ℝ≥0∞) ≤ 2) (lipschitzWith_of_bound hM hψ) hδ_cont hδ_refl
      (fun y hy lam hlam ↦ ⟨(hδ_deriv y hy lam hlam).1, (hδ_deriv y hy lam hlam).2.2⟩)
      hA₁ (hE_U_lp 1 (by omega)).aestronglyMeasurable
      (φ.contDiff.continuous_iteratedFDeriv (by simp)) (hφ_H_lp 1 (by omega))
      (fun y hy ↦ by
        simp only [norm_iteratedFDeriv_one]
        exact hbd1 y hy)
    exact h.trans (mul_le_mul_of_nonneg_left (hφ_H_bd 1 (by omega)) hA₁)
  have hE_U_bd2 :
      lpNorm (iteratedFDeriv ℝ 2 (PaperLib.MeasureTheory.steinExt δ φ)) 2 (volume.restrict U) ≤
        A₂ * ‖v‖ := by
    have h := PaperLib.MeasureTheory.lpNorm_le_of_pointwise_integral_bound
      (by norm_num : (1 : ℝ≥0∞) ≤ 2) (lipschitzWith_of_bound hM hψ) hδ_cont hδ_refl
      (fun y hy lam hlam ↦ ⟨(hδ_deriv y hy lam hlam).1, (hδ_deriv y hy lam hlam).2.2⟩)
      hA₂ (hE_U_lp 2 (by omega)).aestronglyMeasurable
      (φ.contDiff.continuous_iteratedFDeriv (by simp)) (hφ_H_lp 2 (by omega))
      (fun y hy ↦ by
        simp only [norm_iteratedFDeriv_two_eq]
        exact hbd2 y hy)
    exact h.trans (mul_le_mul_of_nonneg_left (hφ_H_bd 2 (by omega)) hA₂)
  have hΓ_zero : volume (U ∪ (H : Set Euclid3))ᶜ = 0 := by
    have hcompl : (U ∪ (H : Set Euclid3))ᶜ =
        {y : Euclid3 | verticalCoord y = ψ (tangentialCoord y)} := by
      ext y
      simp only [mem_compl_iff, mem_union, U, H, Opens.coe_mk, mem_ofPred_eq, not_or, not_lt]
      exact ⟨fun ⟨h1, h2⟩ ↦ le_antisymm h1 h2, fun h ↦ ⟨h.le, h.ge⟩⟩
    rw [hcompl]
    exact PaperLib.MeasureTheory.volume_graph_eq_zero_of_lipschitz
      (lipschitzWith_of_bound hM hψ)
  have hun_le : ∀ n : ℕ,
      ‖u n‖ ≤ C * ‖v‖ + 3 * C_band * (volume (B n)).toReal ^ (1 / 2 : ℝ) := by
    intro n
    have hcd : ContDiffOn ℝ 2 (glueExt δ φ (ε n)) ((⊤ : Opens Euclid3) : Set Euclid3) :=
      (hgl_cd2 (ε n) (hε_mem n).1).contDiffOn
    have hae : (TauCeti.Wkp.value 2 (u n) : Euclid3 → ℝ) =ᵐ[
        volume.restrict ((⊤ : Opens Euclid3) : Set Euclid3)] glueExt δ φ (ε n) := by
      simpa only [Opens.coe_top, Measure.restrict_univ] using hu_val n
    have hsum := TauCeti.Wkp.norm_le_sum_lpNorm_iteratedFDeriv_of_contDiffOn 2 (u n) hcd hae
    simp only [Opens.coe_top, Measure.restrict_univ] at hsum
    have hsplit_i : ∀ i ≤ 2,
        lpNorm (iteratedFDeriv ℝ i (glueExt δ φ (ε n))) 2 volume ≤
          lpNorm (iteratedFDeriv ℝ i (PaperLib.MeasureTheory.steinExt δ φ)) 2
            (volume.restrict U) +
          lpNorm (iteratedFDeriv ℝ i (φ : Euclid3 → ℝ)) 2 (volume.restrict H) +
          C_band * (volume (B n)).toReal ^ (1 / 2 : ℝ) := fun i hi ↦ by
      refine lpNorm_split_three_le hU_open.measurableSet H.isOpen.measurableSet (hB_meas n)
        (hB_fin n) hΓ_zero hC_band ?_ ?_ (fun y hyB ↦ hband (ε n) (hε_mem n) i hi y hyB.1.1)
        ((hgl_cd2 (ε n) (hε_mem n).1).continuous_iteratedFDeriv
          (by exact_mod_cast hi)).aestronglyMeasurable
        (hE_U_lp i hi) (hφ_H_lp i hi)
      · intro y hyU hyB
        by_cases hball : y ∉ closedBall (0 : Euclid3) R
        · have hopen : IsOpen (closedBall (0 : Euclid3) R)ᶜ := isClosed_closedBall.isOpen_compl
          have hev : glueExt δ φ (ε n) =ᶠ[𝓝 y] PaperLib.MeasureTheory.steinExt δ φ := by
            filter_upwards [hopen.mem_nhds hball] with z hz
            rw [mem_compl_iff, mem_closedBall_zero_iff, not_le] at hz
            rw [hgl_zero n z hz, (hR_zero z hz).2]
          exact (hev.iteratedFDeriv ℝ i).eq_of_nhds
        · push Not at hball
          have hgt : 2 * ε n < δ y := lt_of_not_ge fun hle ↦ hyB ⟨⟨hyU, hle⟩, hball⟩
          have hopen : IsOpen {z : Euclid3 | 2 * ε n < δ z} := isOpen_lt continuous_const hδ_cont
          have hev : glueExt δ φ (ε n) =ᶠ[𝓝 y] PaperLib.MeasureTheory.steinExt δ φ := by
            filter_upwards [hopen.mem_nhds hgt] with z hz
            simp [glueExt, transChi_eq_one ((le_div_iff₀ (hε_mem n).1).mpr hz.le)]
          exact (hev.iteratedFDeriv ℝ i).eq_of_nhds
      · intro y hyH
        have hopen : IsOpen {z : Euclid3 | δ z < ε n} := isOpen_lt hδ_cont continuous_const
        have hnotU : y ∉ U := fun h ↦
          lt_asymm (show verticalCoord y < ψ (tangentialCoord y) from hyH)
            (show ψ (tangentialCoord y) < verticalCoord y from h)
        have hδ0 : δ y = 0 := hδ_zero y hnotU
        have hev : glueExt δ φ (ε n) =ᶠ[𝓝 y] (φ : Euclid3 → ℝ) := by
          filter_upwards [hopen.mem_nhds (by linarith [hε_mem n |>.1] : δ y < ε n)] with z hz
          simp [glueExt, transChi_eq_zero ((div_le_one (hε_mem n).1).mpr hz.le)]
        exact (hev.iteratedFDeriv ℝ i).eq_of_nhds
    have hs0 := hsplit_i 0 (by omega)
    have hs1 := hsplit_i 1 (by omega)
    have hs2 := hsplit_i 2 (by omega)
    have h0 := hφ_H_bd 0 (by omega)
    have h1 := hφ_H_bd 1 (by omega)
    have h2 := hφ_H_bd 2 (by omega)
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hsum
    dsimp [C]
    linarith [hsum, hs0, hs1, hs2, hE_U_bd0, hE_U_bd1, hE_U_bd2, h0, h1, h2]
  have hnorm_lim : ‖u_lim‖ ≤ C * ‖v‖ := by
    have ht_lhs : Tendsto (fun n ↦ ‖u n‖) atTop (𝓝 ‖u_lim‖) := hu_lim.norm
    have ht_rhs :
        Tendsto (fun n ↦ C * ‖v‖ + 3 * C_band * (volume (B n)).toReal ^ (1 / 2 : ℝ))
          atTop (𝓝 (C * ‖v‖)) := by
      simpa using (tendsto_const_nhds (x := C * ‖v‖)).add (hB_tendsto.const_mul (3 * C_band))
    exact le_of_tendsto_of_tendsto ht_lhs ht_rhs (Eventually.of_forall hun_le)
  exact ⟨u_lim, hu_lim_val, hrestr, hnorm_lim⟩

end SmoothApproximation

section HypographExtensionTheorem

/-- Bounded $W^{2,2}$ extension operator from a Lipschitz hypograph
$H = \{y \in \mathbb{R}^3 : y_3 < \psi(y')\}$ to $\mathbb{R}^3$ for elements vanishing almost
everywhere outside a compact set, with operator norm constant depending only on the Lipschitz
constant $M$. -/
theorem exists_hypograph_wkp_two_extension {ψ : EuclideanSpace ℝ (Fin 2) → ℝ} {M : ℝ}
    (hM : 0 ≤ M)
    (hψ : ∀ x' z' : EuclideanSpace ℝ (Fin 2), |ψ x' - ψ z'| ≤ M * ‖x' - z'‖) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (K : Set Euclid3), IsCompact K →
        ∀ (u : TauCeti.Wkp volume
            ⟨{y : Euclid3 | verticalCoord y < ψ (tangentialCoord y)},
              PaperLib.MeasureTheory.isOpen_hypograph_of_lipschitz
                (LipschitzWith.of_dist_le_mul (K := ⟨M, hM⟩) fun x' z' ↦ by
                  rw [Real.dist_eq, dist_eq_norm]; exact hψ x' z')⟩ 2 2),
          (∀ᵐ y ∂volume.restrict {y : Euclid3 | verticalCoord y < ψ (tangentialCoord y)},
            y ∉ K → TauCeti.Wkp.value 2 u y = 0) →
          ∃ w : TauCeti.Wkp volume (⊤ : Opens Euclid3) 2 2,
            TauCeti.Wkp.restrictL (le_top :
              ⟨{y : Euclid3 | verticalCoord y < ψ (tangentialCoord y)},
                PaperLib.MeasureTheory.isOpen_hypograph_of_lipschitz
                  (LipschitzWith.of_dist_le_mul (K := ⟨M, hM⟩) fun x' z' ↦ by
                    rw [Real.dist_eq, dist_eq_norm]; exact hψ x' z')⟩ ≤ ⊤) 2 w = u ∧
            ‖w‖ ≤ C * ‖u‖ := by
  let H : Opens Euclid3 := ⟨{y | verticalCoord y < ψ (tangentialCoord y)},
    PaperLib.MeasureTheory.isOpen_hypograph_of_lipschitz (lipschitzWith_of_bound hM hψ)⟩
  obtain ⟨δ, C, hC, hex⟩ := exists_testFunction_steinExt_wkp hM hψ
  choose T hT_val hT_restr hT_norm using hex
  have hT_sub : ∀ φ₁ φ₂ : 𝓓((⊤ : Opens Euclid3), ℝ),
      T (φ₁ - φ₂) = T φ₁ - T φ₂ := by
    intro φ₁ φ₂
    have hv : ∀ φ : 𝓓((⊤ : Opens Euclid3), ℝ),
        (TauCeti.Wkp.value 2 (T φ) : Euclid3 → ℝ) =ᵐ[
          volume.restrict ((⊤ : Opens Euclid3) : Set Euclid3)]
            PaperLib.MeasureTheory.steinExt δ φ := fun φ ↦ by
      simpa only [Opens.coe_top, Measure.restrict_univ] using hT_val φ
    refine TauCeti.Wkp.ext 2 (Lp.ext ?_)
    have hvsub : TauCeti.Wkp.value 2 (T φ₁ - T φ₂) =
        TauCeti.Wkp.value 2 (T φ₁) - TauCeti.Wkp.value 2 (T φ₂) := by
      simp only [← TauCeti.Wkp.valueL_apply, map_sub]
    rw [hvsub]
    filter_upwards [hv (φ₁ - φ₂), Lp.coeFn_sub (TauCeti.Wkp.value 2 (T φ₁))
      (TauCeti.Wkp.value 2 (T φ₂)), hv φ₁, hv φ₂] with y h12 hsub h1 h2
    rw [h12, hsub, Pi.sub_apply, h1, h2]
    have hfun : (⇑(φ₁ - φ₂) : Euclid3 → ℝ) = fun z ↦ φ₁ z - φ₂ z := rfl
    rw [hfun]
    exact congrFun (PaperLib.MeasureTheory.steinExt_sub δ
      φ₁.contDiff.continuous φ₂.contDiff.continuous) y
  refine ⟨C, hC, fun K hK u hu ↦ ?_⟩
  let rOut : ℕ → ℝ := fun n ↦ 1 / (2 * (M + 1) * ((n : ℝ) + 1))
  let phi : ℕ → ContDiffBump (0 : Euclid3) := fun n ↦
    { rIn := rOut n / 2
      rOut := rOut n
      rIn_pos := by dsimp [rOut]; positivity
      rIn_lt_rOut := half_lt_self (by dsimp [rOut]; positivity) }
  let h : ℕ → Euclid3 := fun n ↦ (-(1 / ((n : ℝ) + 1))) • steinE2
  have h_inv_tendsto : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hphi_tendsto : Tendsto (fun n : ℕ ↦ (phi n).rOut) atTop (𝓝 0) := by
    have h1 : (fun n : ℕ ↦ (phi n).rOut) =
        fun n : ℕ ↦ (1 / (2 * (M + 1))) * (1 / ((n : ℝ) + 1)) := by
      ext n; dsimp [phi, rOut]; simp only [one_div, mul_inv]
    rw [h1]
    simpa using h_inv_tendsto.const_mul (1 / (2 * (M + 1)))
  have hh_tendsto : Tendsto h atTop (𝓝 0) := by
    simpa [h] using (h_inv_tendsto.neg).smul_const steinE2
  have hball : ∀ n : ℕ, ∀ x ∈ (H : Set Euclid3),
      closedBall (x + h n) (phi n).rOut ⊆ (H : Set Euclid3) ∨
        Disjoint (closedBall (x + h n) (phi n).rOut) K := by
    intro n x hx
    left
    intro z hz
    rw [mem_closedBall_iff_norm] at hz
    have hε_pos : 0 < 1 / ((n : ℝ) + 1) := by positivity
    have hr_eq : (phi n).rOut = (1 / ((n : ℝ) + 1)) / (2 * (M + 1)) := by
      dsimp [phi, rOut]; rw [div_div, mul_comm ((n : ℝ) + 1)]
    have htang_h : tangentialCoord (h n) = 0 := by
      have : h n = 0 - (1 / ((n : ℝ) + 1)) • steinE2 := by simp [h]
      rw [this, tangentialCoord_sub_smul_steinE2]
      ext i; simp [tangentialCoord_apply]
    have hvert_h : verticalCoord (h n) = -(1 / ((n : ℝ) + 1)) := by
      have : h n = 0 - (1 / ((n : ℝ) + 1)) • steinE2 := by simp [h]
      rw [this, verticalCoord_sub_smul_steinE2]
      simp [verticalCoord_apply_of_pos]
    have htang_diff : ‖tangentialCoord x - tangentialCoord z‖ ≤ (phi n).rOut := by
      rw [norm_sub_rev]
      have hsub : tangentialCoord z - tangentialCoord x = tangentialCoord (z - (x + h n)) := by
        ext i
        have hti : (tangentialCoord (h n)).ofLp i = 0 := by rw [htang_h]; rfl
        simp only [tangentialCoord_apply, PiLp.sub_apply, PiLp.add_apply] at hti ⊢
        linarith
      rw [hsub]
      exact (norm_tangentialCoord_le _).trans hz
    have hvert_le : verticalCoord z ≤ verticalCoord x - 1 / ((n : ℝ) + 1) + (phi n).rOut := by
      have hdiff : verticalCoord z - verticalCoord (x + h n) ≤ (phi n).rOut := by
        have hsub : verticalCoord z - verticalCoord (x + h n) = verticalCoord (z - (x + h n)) := by
          simp [verticalCoord_apply_of_pos]
        rw [hsub]
        calc verticalCoord (z - (x + h n)) ≤ |verticalCoord (z - (x + h n))| := le_abs_self _
          _ ≤ ‖z - (x + h n)‖ := by
              rw [verticalCoord_apply_of_pos (by omega)]
              exact PiLp.norm_apply_le (z - (x + h n)) (2 : Fin 3)
          _ ≤ (phi n).rOut := hz
      rw [verticalCoord_add, hvert_h] at hdiff
      linarith
    have hψ_diff : ψ (tangentialCoord x) - ψ (tangentialCoord z) ≤ M * (phi n).rOut := by
      calc ψ (tangentialCoord x) - ψ (tangentialCoord z)
          ≤ |ψ (tangentialCoord x) - ψ (tangentialCoord z)| := le_abs_self _
        _ ≤ M * ‖tangentialCoord x - tangentialCoord z‖ := hψ _ _
        _ ≤ M * (phi n).rOut := mul_le_mul_of_nonneg_left htang_diff hM
    have hx_lt : verticalCoord x < ψ (tangentialCoord x) := hx
    have hmargin : (M + 1) * (phi n).rOut = (1 / ((n : ℝ) + 1)) / 2 := by
      rw [hr_eq]; field_simp [(by linarith : M + 1 ≠ 0)]
    change verticalCoord z < ψ (tangentialCoord z)
    linarith
  have hmem_cl := TauCeti.Wkp.mem_closure_range_restrictL_ofTestFunctionₗ_top_of_shift
    (mu := volume) (Omega := H) (p := 2) (by simp) hK hphi_tendsto hh_tendsto hball 2 u hu
  obtain ⟨vseq, hvseq_mem, hvseq_tendsto⟩ := mem_closure_iff_seq_limit.mp hmem_cl
  choose φseq hφseq using fun n ↦ hvseq_mem n
  have hφ_tendsto : Tendsto (fun n ↦ TauCeti.Wkp.restrictL (le_top : H ≤ ⊤) 2
      (TauCeti.Wkp.ofTestFunctionₗ 2 (φseq n))) atTop (𝓝 u) := by
    simpa only [hφseq] using hvseq_tendsto
  have hT_cauchy : CauchySeq (fun n ↦ T (φseq n)) := by
    have hv_cauchy := hφ_tendsto.cauchySeq
    rw [Metric.cauchySeq_iff] at hv_cauchy ⊢
    intro ε' hε'
    obtain ⟨N, hN⟩ := hv_cauchy (ε' / (C + 1)) (div_pos hε' (by linarith))
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    rw [dist_eq_norm, ← hT_sub (φseq m) (φseq n)]
    have hbound := hT_norm (φseq m - φseq n)
    rw [map_sub, map_sub] at hbound
    have hmn := hN m hm n hn
    rw [dist_eq_norm] at hmn
    let Rφ : 𝓓((⊤ : Opens Euclid3), ℝ) → TauCeti.Wkp volume H 2 2 := fun ψ' ↦
      TauCeti.Wkp.restrictL (le_top : H ≤ ⊤) 2 (TauCeti.Wkp.ofTestFunctionₗ 2 ψ')
    calc ‖T (φseq m - φseq n)‖
        ≤ C * ‖Rφ (φseq m) - Rφ (φseq n)‖ := hbound
      _ ≤ (C + 1) * ‖Rφ (φseq m) - Rφ (φseq n)‖ :=
          mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ < (C + 1) * (ε' / (C + 1)) := mul_lt_mul_of_pos_left hmn (by linarith)
      _ = ε' := mul_div_cancel₀ ε' (by linarith)
  obtain ⟨w, hw_tendsto⟩ := cauchySeq_tendsto_of_complete hT_cauchy
  have hw_restr : TauCeti.Wkp.restrictL (le_top : H ≤ ⊤) 2 w = u := by
    have ht1 := (TauCeti.Wkp.restrictL (mu := volume) (p := 2) (le_top : H ≤ ⊤)
      2).continuous.tendsto w |>.comp hw_tendsto
    have ht2 : Tendsto (fun n ↦ TauCeti.Wkp.restrictL (le_top : H ≤ ⊤) 2 (T (φseq n))) atTop
        (𝓝 u) := by
      simpa only [hT_restr] using hφ_tendsto
    exact tendsto_nhds_unique ht1 ht2
  have hw_norm : ‖w‖ ≤ C * ‖u‖ := by
    have ht1 : Tendsto (fun n ↦ ‖T (φseq n)‖) atTop (𝓝 ‖w‖) := hw_tendsto.norm
    have ht2 : Tendsto (fun n ↦ C * ‖TauCeti.Wkp.restrictL (le_top : H ≤ ⊤) 2
        (TauCeti.Wkp.ofTestFunctionₗ 2 (φseq n))‖) atTop (𝓝 (C * ‖u‖)) :=
      (hφ_tendsto.norm).const_mul C
    exact le_of_tendsto_of_tendsto ht1 ht2 (Eventually.of_forall fun n ↦ hT_norm (φseq n))
  exact ⟨w, hw_restr, hw_norm⟩

end HypographExtensionTheorem

end MeasureTheory

