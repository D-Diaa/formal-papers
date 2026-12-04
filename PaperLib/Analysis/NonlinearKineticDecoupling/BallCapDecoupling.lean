module

public import PaperLib.Analysis.NonlinearKineticDecoupling.MixedRieszThorin
public import PaperLib.Analysis.NonlinearKineticDecoupling.ParabolicCaps
public import PaperLib.Analysis.NonlinearKineticDecoupling.ParaboloidDecoupling

import TauCeti.Analysis.Distribution.SchwartzSpace.Convolution
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.MeasureTheory.Function.Lp.Dilation

/-!
# Separated Ball-Cap Paraboloid Decoupling and Full-Range Riesz–Thorin Deduction

This module defines `HasBallCapDecoupling`, proves the $L^2$ Plancherel and trivial decoupling
bounds, parabolic rescaling invariance `hasBallCapDecoupling_rescale`, and the full-range
($2 \le p < \infty$) deduction from critical-exponent decoupling via `MixedRieszThorin`.
-/

@[expose] public section

open MeasureTheory Filter Complex ContinuousLinearMap FourierTransform
open scoped ENNReal NNReal SchwartzMap Convolution RealInnerProductSpace Real ContDiff

namespace MeasureTheory

section BallCapDecoupling

/-- Separated ball-cap $\ell^2 L^p \to L^p$ decoupling bound with constant `D` at scale `δ`. -/
def HasBallCapDecoupling (d : ℕ) (p : ℝ≥0∞) (δ : ℝ) (D : ℝ≥0∞) : Prop :=
  ∀ (S : Finset (EuclideanSpace ℝ (Fin (d - 1)))), IsSeparatedBallCaps d δ S →
    ∀ (f : EuclideanSpace ℝ (Fin (d - 1)) → 𝓢(EuclideanSpace ℝ (Fin d), ℂ)),
      (∀ c ∈ S, tsupport ((𝓕 (f c) : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
          EuclideanSpace ℝ (Fin d) → ℂ) ⊆ paraboloidBallCap d c δ) →
      eLpNorm (fun x ↦ ∑ c ∈ S, f c x) p volume ≤
        D * finsetL2Norm S (fun c ↦ eLpNorm (f c : EuclideanSpace ℝ (Fin d) → ℂ) p volume)

@[simp]
lemma hasBallCapDecoupling_iff {d : ℕ} {p : ℝ≥0∞} {δ : ℝ} {D : ℝ≥0∞} :
    HasBallCapDecoupling d p δ D ↔
      ∀ (S : Finset (EuclideanSpace ℝ (Fin (d - 1)))), IsSeparatedBallCaps d δ S →
        ∀ (f : EuclideanSpace ℝ (Fin (d - 1)) → 𝓢(EuclideanSpace ℝ (Fin d), ℂ)),
          (∀ c ∈ S, tsupport ((𝓕 (f c) : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
              EuclideanSpace ℝ (Fin d) → ℂ) ⊆ paraboloidBallCap d c δ) →
          eLpNorm (fun x ↦ ∑ c ∈ S, f c x) p volume ≤
            D * finsetL2Norm S (fun c ↦ eLpNorm (f c : EuclideanSpace ℝ (Fin d) → ℂ) p volume) :=
  Iff.rfl

lemma HasBallCapDecoupling.mono {d : ℕ} {p : ℝ≥0∞} {δ : ℝ} {D₁ D₂ : ℝ≥0∞}
    (h : HasBallCapDecoupling d p δ D₁) (hD : D₁ ≤ D₂) : HasBallCapDecoupling d p δ D₂ :=
  fun S hS f hf ↦ (h S hS f hf).trans (by gcongr)

/-- Exact Plancherel $L^2$ orthogonality for Schwartz functions with pairwise disjoint Fourier
supports. -/
lemma eLpNorm_sum_two_eq_finsetL2Norm {d : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
    (hdisj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
      Disjoint (tsupport ((𝓕 (f i) : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
          EuclideanSpace ℝ (Fin d) → ℂ))
        (tsupport ((𝓕 (f j) : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
          EuclideanSpace ℝ (Fin d) → ℂ))) :
    eLpNorm (fun x ↦ ∑ i ∈ s, f i x) 2 volume =
      finsetL2Norm s (fun i ↦ eLpNorm (f i : EuclideanSpace ℝ (Fin d) → ℂ) 2 volume) := by
  classical
  have hpl : ∀ g : 𝓢(EuclideanSpace ℝ (Fin d), ℂ),
      eLpNorm (g : EuclideanSpace ℝ (Fin d) → ℂ) 2 volume =
        eLpNorm ((𝓕 g : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
          EuclideanSpace ℝ (Fin d) → ℂ) 2 volume := by
    intro g
    have h1 := SchwartzMap.norm_fourier_toL2_eq g
    rw [SchwartzMap.norm_toLp, SchwartzMap.norm_toLp] at h1
    exact (ENNReal.toReal_eq_toReal_iff' (g.memLp 2 volume).eLpNorm_lt_top.ne
      ((𝓕 g).memLp 2 volume).eLpNorm_lt_top.ne).mp h1.symm
  have hsum_eq : (fun x ↦ ∑ i ∈ s, f i x) = ((∑ i ∈ s, f i : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
      EuclideanSpace ℝ (Fin d) → ℂ) := by
    ext x; simp
  rw [hsum_eq, hpl]
  have hFsum : ((𝓕 (∑ i ∈ s, f i) : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
      EuclideanSpace ℝ (Fin d) → ℂ) =
      fun ξ ↦ ∑ i ∈ s, (𝓕 (f i) : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) ξ := by
    ext ξ
    rw [← SchwartzMap.fourierTransformCLM_apply ℂ, map_sum]; simp
  rw [hFsum]
  have hpt : ∀ ξ, ‖∑ i ∈ s, (𝓕 (f i) : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) ξ‖ₑ ^ (2 : ℝ) =
      ∑ i ∈ s, ‖(𝓕 (f i) : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) ξ‖ₑ ^ (2 : ℝ) := by
    intro ξ
    by_cases hex : ∃ i ∈ s, (𝓕 (f i) : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) ξ ≠ 0
    · obtain ⟨i, hi, hne⟩ := hex
      have hzero : ∀ j ∈ s, j ≠ i → (𝓕 (f j) : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) ξ = 0 := by
        intro j hj hji
        by_contra hjne
        exact Set.disjoint_left.mp (hdisj i hi j hj hji.symm)
          (subset_tsupport _ hne) (subset_tsupport _ hjne)
      rw [Finset.sum_eq_single i (fun j hj hji ↦ hzero j hj hji) (fun h ↦ absurd hi h),
        Finset.sum_eq_single i (fun j hj hji ↦ by simp [hzero j hj hji]) (fun h ↦ absurd hi h)]
    · push Not at hex
      rw [Finset.sum_eq_zero hex, Finset.sum_eq_zero fun i hi ↦ by simp [hex i hi]]
      simp
  have hlhs : eLpNorm (fun ξ ↦ ∑ i ∈ s, (𝓕 (f i) : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) ξ) 2 volume =
      (∫⁻ ξ, ∑ i ∈ s, ‖(𝓕 (f i) : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) ξ‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      (Finset.aestronglyMeasurable_fun_sum s fun i _ ↦ (𝓕 (f i)).continuous.aestronglyMeasurable)]
    simp only [ENNReal.toReal_ofNat, one_div]
    congr 1
    exact lintegral_congr hpt
  rw [hlhs, lintegral_finsetSum _ fun i _ ↦
    ((𝓕 (f i)).continuous.eNorm.measurable.pow_const (2 : ℝ))]
  simp only [finsetL2Norm_def]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hpl (f i), eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
    (𝓕 (f i)).continuous.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat, one_div, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

/-- Exact `p = 2` ball-cap decoupling with constant `1` (by Plancherel on disjoint ball-caps). -/
theorem hasBallCapDecoupling_two {d : ℕ} {δ : ℝ} (hδ : 0 < δ) :
    HasBallCapDecoupling d 2 δ 1 := by
  intro S hS f hf
  rw [one_mul, eLpNorm_sum_two_eq_finsetL2Norm S f]
  intro c₁ hc₁ c₂ hc₂ hne
  rw [Set.disjoint_left]
  intro ξ h1 h2
  have hb1 := (hf c₁ hc₁ h1).1
  have hb2 := (hf c₂ hc₂ h2).1
  have hsep := hS.2 c₁ hc₁ c₂ hc₂ hne
  have htri : ‖c₁ - c₂‖ ≤ ‖euclidInit ξ - c₁‖ + ‖euclidInit ξ - c₂‖ := by
    calc ‖c₁ - c₂‖ = ‖(euclidInit ξ - c₂) - (euclidInit ξ - c₁)‖ := by abel_nf
      _ ≤ ‖euclidInit ξ - c₂‖ + ‖euclidInit ξ - c₁‖ := norm_sub_le _ _
      _ = ‖euclidInit ξ - c₁‖ + ‖euclidInit ξ - c₂‖ := add_comm _ _
  linarith [Real.rpow_pos_of_pos hδ (1 / 2 : ℝ)]

/-- Trivial Cauchy–Schwarz bound for ball-cap decoupling at any `1 ≤ p`. -/
theorem hasBallCapDecoupling_trivial {d : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    HasBallCapDecoupling d p δ
      (ENNReal.ofReal
        ((((d : ℝ) + 4) ^ (d - 1)) * δ ^ (-((d - 1 : ℕ) : ℝ) / 2)) ^ (1 / 2 : ℝ)) := by
  intro S hS f _
  have hfeq : (fun x ↦ ∑ c ∈ S, f c x) = ∑ c ∈ S, (f c : EuclideanSpace ℝ (Fin d) → ℂ) := by
    ext x; simp
  calc eLpNorm (fun x ↦ ∑ c ∈ S, f c x) p volume
      ≤ ∑ c ∈ S, eLpNorm (f c : EuclideanSpace ℝ (Fin d) → ℂ) p volume := by
        rw [hfeq]; exact eLpNorm_sum_le hp
    _ ≤ (S.card : ℝ≥0∞) ^ (1 / 2 : ℝ) *
          finsetL2Norm S (fun c ↦ eLpNorm (f c : EuclideanSpace ℝ (Fin d) → ℂ) p volume) :=
        sum_le_sqrt_card_mul_finsetL2Norm S _
    _ ≤ ENNReal.ofReal ((((d : ℝ) + 4) ^ (d - 1)) * δ ^ (-((d - 1 : ℕ) : ℝ) / 2)) ^ (1 / 2 : ℝ) *
          finsetL2Norm S (fun c ↦ eLpNorm (f c : EuclideanSpace ℝ (Fin d) → ℂ) p volume) := by
        gcongr
        rw [← ENNReal.ofReal_natCast]
        exact ENNReal.ofReal_le_ofReal (card_le_of_isSeparatedBallCaps hδ0 hδ1 hS)

/-- **Parabolic rescaling for ball-cap decoupling**: a cluster of `4 δ^{1/2}`-separated caps inside
`closedBall c₀ σ` inherits the decoupling constant at the rescaled scale `δ / σ²`. -/
theorem hasBallCapDecoupling_rescale {d : ℕ} (hd : 0 < d) {p : ℝ≥0∞} {δ σ : ℝ}
    (hδ : 0 < δ) (hσ : 0 < σ) {D : ℝ≥0∞}
    (hdec : HasBallCapDecoupling d p (δ / σ ^ 2) D)
    (c₀ : EuclideanSpace ℝ (Fin (d - 1)))
    (S : Finset (EuclideanSpace ℝ (Fin (d - 1))))
    (hball : ∀ c ∈ S, ‖c - c₀‖ ≤ σ)
    (hsep : ∀ c₁ ∈ S, ∀ c₂ ∈ S, c₁ ≠ c₂ → 4 * δ ^ (1 / 2 : ℝ) ≤ ‖c₁ - c₂‖)
    (f : EuclideanSpace ℝ (Fin (d - 1)) → 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
    (hf : ∀ c ∈ S, tsupport ((𝓕 (f c) : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
        EuclideanSpace ℝ (Fin d) → ℂ) ⊆ paraboloidBallCap d c δ) :
    eLpNorm (fun x ↦ ∑ c ∈ S, f c x) p volume ≤
      D * finsetL2Norm S (fun c ↦ eLpNorm (f c : EuclideanSpace ℝ (Fin d) → ℂ) p volume) := by
  classical
  let φ : EuclideanSpace ℝ (Fin (d - 1)) → EuclideanSpace ℝ (Fin (d - 1)) :=
    fun c ↦ σ⁻¹ • (c - c₀)
  have hφ_inj : Function.Injective φ := fun c₁ c₂ h ↦ by
    have h1 := congr_arg (σ • ·) h
    simp only [φ, smul_inv_smul₀ hσ.ne'] at h1
    exact sub_left_inj.mp h1
  let S' : Finset (EuclideanSpace ℝ (Fin (d - 1))) := S.image φ
  have hS' : IsSeparatedBallCaps d (δ / σ ^ 2) S' := by
    constructor
    · intro c' hc'
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hc'
      simp only [φ, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hσ]
      calc σ⁻¹ * ‖c - c₀‖ ≤ σ⁻¹ * σ := mul_le_mul_of_nonneg_left (hball c hc) (by positivity)
        _ = 1 := inv_mul_cancel₀ hσ.ne'
    · intro c₁' hc₁' c₂' hc₂' hne'
      obtain ⟨c₁, hc₁, rfl⟩ := Finset.mem_image.mp hc₁'
      obtain ⟨c₂, hc₂, rfl⟩ := Finset.mem_image.mp hc₂'
      have hne : c₁ ≠ c₂ := fun h ↦ hne' (congr_arg φ h)
      have hsub : φ c₁ - φ c₂ = σ⁻¹ • (c₁ - c₂) := by
        simp only [φ, ← smul_sub, sub_sub_sub_cancel_right]
      have hsqrt : (δ / σ ^ 2) ^ (1 / 2 : ℝ) = σ⁻¹ * δ ^ (1 / 2 : ℝ) := by
        rw [Real.div_rpow hδ.le (sq_nonneg σ), ← Real.rpow_natCast σ 2,
          ← Real.rpow_mul hσ.le]; norm_num [div_eq_inv_mul]
      rw [hsub, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hσ, hsqrt, ← mul_assoc,
        mul_comm 4 σ⁻¹, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hsep c₁ hc₁ c₂ hc₂ hne) (by positivity)
  let g : EuclideanSpace ℝ (Fin (d - 1)) → 𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
    fun c' ↦ parabolicZoomIn hd c₀ hσ (f (σ • c' + c₀))
  have hg_inv : ∀ c, σ • φ c + c₀ = c := fun c ↦ by
    simp [φ, smul_inv_smul₀ hσ.ne']
  have hg_supp : ∀ c' ∈ S', tsupport ((𝓕 (g c') : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
      EuclideanSpace ℝ (Fin d) → ℂ) ⊆ paraboloidBallCap d c' (δ / σ ^ 2) := by
    intro c' hc'
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hc'
    have hF : ((𝓕 (g (φ c)) : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
        EuclideanSpace ℝ (Fin d) → ℂ) =
        fun η ↦ (𝓕 (f c) : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) (parabolicAffineInv hd c₀ hσ η) := by
      ext η; simp [g, hg_inv, fourier_parabolicZoomIn_apply]
    rw [hF]
    have hcl : IsClosed ((parabolicAffineInv hd c₀ hσ) ⁻¹' paraboloidBallCap d c δ) := by
      have hsub : (parabolicAffineInv hd c₀ hσ) ⁻¹' paraboloidBallCap d c δ =
          paraboloidBallCap d (φ c) (δ / σ ^ 2) := by
        ext η
        have h1 := mem_paraboloidBallCap_parabolicAffine_iff hd c₀ c hσ hδ
          (parabolicAffineInv hd c₀ hσ η)
        simpa [φ] using h1.symm
      rw [hsub]
      have hinit : Continuous (euclidInit : EuclideanSpace ℝ (Fin d) →
          EuclideanSpace ℝ (Fin (d - 1))) :=
        (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ PiLp.continuous_apply 2 _ _)
      have hlast : Continuous (euclidLast : EuclideanSpace ℝ (Fin d) → ℝ) := by
        rw [show (euclidLast : EuclideanSpace ℝ (Fin d) → ℝ) =
          fun x ↦ x ⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩ from funext fun x ↦ euclidLast_of_pos hd x]
        exact PiLp.continuous_apply 2 _ _
      exact (isClosed_le (continuous_norm.comp (hinit.sub continuous_const)) continuous_const).inter
        (isClosed_le (continuous_abs.comp (hlast.sub ((continuous_norm.comp hinit).pow 2)))
          continuous_const)
    have hpre : tsupport (fun η ↦ (𝓕 (f c) : 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
        (parabolicAffineInv hd c₀ hσ η)) ⊆
        (parabolicAffineInv hd c₀ hσ) ⁻¹' paraboloidBallCap d c δ :=
      closure_minimal (fun η hη ↦ hf c hc (subset_tsupport _ hη)) hcl
    intro η hη
    have hmem : parabolicAffineInv hd c₀ hσ η ∈ paraboloidBallCap d c δ := hpre hη
    have hiff := mem_paraboloidBallCap_parabolicAffine_iff hd c₀ c hσ hδ
      (parabolicAffineInv hd c₀ hσ η)
    simpa [φ] using hiff.mpr hmem
  have hmain := hdec S' hS' g hg_supp
  let fac : ℝ≥0∞ := ENNReal.ofReal (σ⁻¹ ^ (d + 1)) * ENNReal.ofReal (σ ^ (d + 1)) ^ (1 / p).toReal
  have hfac_ne_zero : fac ≠ 0 :=
    mul_ne_zero (ENNReal.ofReal_pos.mpr (by positivity)).ne'
      (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr (by positivity)) ENNReal.ofReal_ne_top).ne'
  have hfac_ne_top : fac ≠ (∞ : ℝ≥0∞) :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg ENNReal.ofReal_ne_top)
  have hlhs : eLpNorm (fun x ↦ ∑ c' ∈ S', g c' x) p volume =
      fac * eLpNorm (fun x ↦ ∑ c ∈ S, f c x) p volume := by
    have hsum1 : (fun x ↦ ∑ c' ∈ S', g c' x) =
        ((parabolicZoomIn hd c₀ hσ (∑ c ∈ S, f c) : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
          EuclideanSpace ℝ (Fin d) → ℂ) := by
      ext x
      rw [Finset.sum_image (fun a _ b _ h ↦ hφ_inj h), map_sum]
      simp [g, hg_inv]
    have hsum2 : (fun x ↦ ∑ c ∈ S, f c x) =
        ((∑ c ∈ S, f c : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) : EuclideanSpace ℝ (Fin d) → ℂ) := by
      ext x; simp
    rw [hsum1, hsum2, eLpNorm_parabolicZoomIn hd c₀ hσ p]
  have hrhs : finsetL2Norm S' (fun c' ↦ eLpNorm (g c' : EuclideanSpace ℝ (Fin d) → ℂ) p volume) =
      fac * finsetL2Norm S (fun c ↦ eLpNorm (f c : EuclideanSpace ℝ (Fin d) → ℂ) p volume) := by
    have h1 : finsetL2Norm S' (fun c' ↦ eLpNorm (g c' : EuclideanSpace ℝ (Fin d) → ℂ) p volume) =
        finsetL2Norm S (fun c ↦ fac * eLpNorm (f c : EuclideanSpace ℝ (Fin d) → ℂ) p volume) := by
      simp only [finsetL2Norm_def]
      congr 1
      rw [Finset.sum_image (fun a _ b _ h ↦ hφ_inj h)]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      simp [g, hg_inv, eLpNorm_parabolicZoomIn hd c₀ hσ p, fac]
    rw [h1, finsetL2Norm_const_mul]
  rw [hlhs, hrhs, mul_left_comm] at hmain
  exact (ENNReal.mul_le_mul_iff_right hfac_ne_zero hfac_ne_top).mp hmain

private lemma schwartz_conv_bound_of_hasBallCapDecoupling {d : ℕ} (hd : 0 < d)
    {p : ℝ≥0∞} (hp : 1 ≤ p) {δ : ℝ} (hδ : 0 < δ) {D : ℝ≥0∞}
    (hdec : HasBallCapDecoupling d p (16 * δ) D)
    (S : Finset (EuclideanSpace ℝ (Fin (d - 1)))) (hS : IsSeparatedBallCaps d δ S)
    (f : EuclideanSpace ℝ (Fin (d - 1)) → 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    eLpNorm (fun x ↦ ∑ c ∈ S,
        (⇑(capKernel hd c (by positivity : 0 < 16 * δ)) ⋆[lsmul ℂ ℂ, volume] ⇑(f c)) x)
        p volume ≤
      (((8 * d + 2) ^ (d - 1) : ℕ) : ℝ≥0∞) ^ (1 / 2 : ℝ) * D *
        eLpNorm (capKernel0 d : EuclideanSpace ℝ (Fin d) → ℂ) 1 volume *
        finsetL2Norm S (fun c ↦ eLpNorm (f c : EuclideanSpace ℝ (Fin d) → ℂ) p volume) := by
  classical
  have h16 : (16 * δ) ^ (1 / 2 : ℝ) = 4 * δ ^ (1 / 2 : ℝ) := by
    rw [Real.mul_rpow (by norm_num) hδ.le, show (16 : ℝ) = 4 ^ 2 by norm_num,
      ← Real.rpow_natCast 4 2, ← Real.rpow_mul (by norm_num)]; norm_num
  obtain ⟨col, hcol⟩ := exists_coloring_separated (by positivity : 0 < 4 * δ ^ (1 / 2 : ℝ)) 4 hS.2
  let Ncol := Fin (d - 1) → Fin (2 * 4 * ((d - 1) + 1) + 2)
  let hpiece : EuclideanSpace ℝ (Fin (d - 1)) → 𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
    fun c ↦ SchwartzMap.fourierMultiplierCLM ℂ (capBump hd c (by positivity : 0 < 16 * δ)) (f c)
  have hpiece_eq : ∀ c x, hpiece c x =
      (⇑(capKernel hd c (by positivity : 0 < 16 * δ)) ⋆[lsmul ℂ ℂ, volume] ⇑(f c)) x := by
    intro c x
    dsimp only [hpiece]
    rw [SchwartzMap.fourierMultiplierCLM_eq_convolution, SchwartzMap.convolution_apply]
    rfl
  have hcard_col : Fintype.card Ncol ≤ (8 * d + 2) ^ (d - 1) := by
    simp only [Ncol, Fintype.card_pi, Fintype.card_fin, Finset.prod_const, Finset.card_univ]
    exact Nat.pow_le_pow_left (by omega) _
  have hsplit : (fun x ↦ ∑ c ∈ S,
      (⇑(capKernel hd c (by positivity : 0 < 16 * δ)) ⋆[lsmul ℂ ℂ, volume] ⇑(f c)) x) =
      ∑ a : Ncol, (fun x ↦ ∑ c ∈ S.filter (fun c ↦ col c = a), hpiece c x) := by
    ext x
    simp only [Finset.sum_apply, ← hpiece_eq]
    rw [← Finset.sum_fiberwise_of_maps_to (g := col) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)]
  have hcolor_bound : ∀ a : Ncol,
      eLpNorm (fun x ↦ ∑ c ∈ S.filter (fun c ↦ col c = a), hpiece c x) p volume ≤
        D * eLpNorm (capKernel0 d : EuclideanSpace ℝ (Fin d) → ℂ) 1 volume *
          finsetL2Norm (S.filter (fun c ↦ col c = a))
            (fun c ↦ eLpNorm (f c : EuclideanSpace ℝ (Fin d) → ℂ) p volume) := by
    intro a
    let Sa := S.filter (fun c ↦ col c = a)
    have hSa : IsSeparatedBallCaps d (16 * δ) Sa := by
      refine ⟨fun c hc ↦ hS.1 c (Finset.mem_filter.mp hc).1, fun c₁ hc₁ c₂ hc₂ hne ↦ ?_⟩
      have h1 := Finset.mem_filter.mp hc₁
      have h2 := Finset.mem_filter.mp hc₂
      have hsep := hcol c₁ h1.1 c₂ h2.1 hne (h1.2.trans h2.2.symm)
      rw [h16]
      linarith
    have hsupp : ∀ c ∈ Sa, tsupport ((𝓕 (hpiece c) : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
        EuclideanSpace ℝ (Fin d) → ℂ) ⊆ paraboloidBallCap d c (16 * δ) :=
      fun c _ ↦ tsupport_fourier_conv_capKernel_subset hd c (by positivity) (f c)
    have hd_a := hdec Sa hSa hpiece hsupp
    refine hd_a.trans ?_
    rw [mul_assoc]
    gcongr
    have hL2 : finsetL2Norm Sa
        (fun c ↦ eLpNorm (hpiece c : EuclideanSpace ℝ (Fin d) → ℂ) p volume) ≤
        finsetL2Norm Sa (fun c ↦
          eLpNorm (capKernel0 d : EuclideanSpace ℝ (Fin d) → ℂ) 1 volume *
            eLpNorm (f c : EuclideanSpace ℝ (Fin d) → ℂ) p volume) := by
      refine finsetL2Norm_mono fun c _ ↦ ?_
      have h1 := SchwartzMap.eLpNorm_fourierMultiplierCLM_le
        (capBump hd c (by positivity : 0 < 16 * δ)) (f c) hp
      rw [← SchwartzMap.fourierInv_coe] at h1
      change eLpNorm (hpiece c : EuclideanSpace ℝ (Fin d) → ℂ) p volume ≤
        eLpNorm (capKernel hd c (by positivity : 0 < 16 * δ) :
          EuclideanSpace ℝ (Fin d) → ℂ) 1 volume *
        eLpNorm (f c : EuclideanSpace ℝ (Fin d) → ℂ) p volume at h1
      rwa [eLpNorm_capKernel_one hd c (by positivity : 0 < 16 * δ)] at h1
    exact hL2.trans_eq (finsetL2Norm_const_mul Sa _ _)
  have hsum_L2 : finsetL2Norm (Finset.univ : Finset Ncol)
      (fun a ↦ finsetL2Norm (S.filter (fun c ↦ col c = a))
        (fun c ↦ eLpNorm (f c : EuclideanSpace ℝ (Fin d) → ℂ) p volume)) =
      finsetL2Norm S (fun c ↦ eLpNorm (f c : EuclideanSpace ℝ (Fin d) → ℂ) p volume) := by
    simp only [finsetL2Norm_def]
    congr 1
    have hsq : ∀ a : Ncol,
        ((∑ c ∈ S.filter (fun c ↦ col c = a),
          eLpNorm (f c : EuclideanSpace ℝ (Fin d) → ℂ) p volume ^ 2) ^ (1 / 2 : ℝ)) ^ 2 =
        ∑ c ∈ S.filter (fun c ↦ col c = a),
          eLpNorm (f c : EuclideanSpace ℝ (Fin d) → ℂ) p volume ^ 2 := fun a ↦ by
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
    simp_rw [hsq]
    exact Finset.sum_fiberwise_of_maps_to (g := col) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _) _
  calc eLpNorm (fun x ↦ ∑ c ∈ S,
          (⇑(capKernel hd c (by positivity : 0 < 16 * δ)) ⋆[lsmul ℂ ℂ, volume]
            ⇑(f c)) x) p volume
      ≤ ∑ a : Ncol, eLpNorm (fun x ↦ ∑ c ∈ S.filter (fun c ↦ col c = a), hpiece c x) p volume := by
        rw [hsplit]; exact eLpNorm_sum_le hp
    _ ≤ ∑ a : Ncol, D * eLpNorm (capKernel0 d : EuclideanSpace ℝ (Fin d) → ℂ) 1 volume *
          finsetL2Norm (S.filter (fun c ↦ col c = a))
            (fun c ↦ eLpNorm (f c : EuclideanSpace ℝ (Fin d) → ℂ) p volume) :=
        Finset.sum_le_sum fun a _ ↦ hcolor_bound a
    _ = (D * eLpNorm (capKernel0 d : EuclideanSpace ℝ (Fin d) → ℂ) 1 volume) *
          ∑ a : Ncol, finsetL2Norm (S.filter (fun c ↦ col c = a))
            (fun c ↦ eLpNorm (f c : EuclideanSpace ℝ (Fin d) → ℂ) p volume) := by
        rw [Finset.mul_sum]
    _ ≤ (D * eLpNorm (capKernel0 d : EuclideanSpace ℝ (Fin d) → ℂ) 1 volume) *
          (((Finset.univ : Finset Ncol).card : ℝ≥0∞) ^ (1 / 2 : ℝ) *
            finsetL2Norm (Finset.univ : Finset Ncol)
              (fun a ↦ finsetL2Norm (S.filter (fun c ↦ col c = a))
                (fun c ↦ eLpNorm (f c : EuclideanSpace ℝ (Fin d) → ℂ) p volume))) := by
        gcongr
        exact sum_le_sqrt_card_mul_finsetL2Norm Finset.univ _
    _ = ((Fintype.card Ncol : ℝ≥0∞) ^ (1 / 2 : ℝ) * D *
          eLpNorm (capKernel0 d : EuclideanSpace ℝ (Fin d) → ℂ) 1 volume) *
          finsetL2Norm S (fun c ↦ eLpNorm (f c : EuclideanSpace ℝ (Fin d) → ℂ) p volume) := by
        rw [Finset.card_univ, hsum_L2]; ring
    _ ≤ (((8 * d + 2) ^ (d - 1) : ℕ) : ℝ≥0∞) ^ (1 / 2 : ℝ) * D *
          eLpNorm (capKernel0 d : EuclideanSpace ℝ (Fin d) → ℂ) 1 volume *
          finsetL2Norm S (fun c ↦ eLpNorm (f c : EuclideanSpace ℝ (Fin d) → ℂ) p volume) := by
        gcongr

private lemma schwartz_conv_bound_two {d : ℕ} (hd : 0 < d) {δ : ℝ} (hδ : 0 < δ)
    (S : Finset (EuclideanSpace ℝ (Fin (d - 1)))) (hS : IsSeparatedBallCaps d δ S)
    (f : EuclideanSpace ℝ (Fin (d - 1)) → 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    eLpNorm (fun x ↦ ∑ c ∈ S,
        (⇑(capKernel hd c (by positivity : 0 < 16 * δ)) ⋆[lsmul ℂ ℂ, volume] ⇑(f c)) x)
        2 volume ≤
      (1 : ℝ≥0) *
        finsetL2Norm S (fun c ↦ eLpNorm (f c : EuclideanSpace ℝ (Fin d) → ℂ) 2 volume) := by
  let hpiece : EuclideanSpace ℝ (Fin (d - 1)) → 𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
    fun c ↦ SchwartzMap.fourierMultiplierCLM ℂ (capBump hd c (by positivity : 0 < 16 * δ)) (f c)
  have hpiece_eq : ∀ c x, hpiece c x =
      (⇑(capKernel hd c (by positivity : 0 < 16 * δ)) ⋆[lsmul ℂ ℂ, volume] ⇑(f c)) x := by
    intro c x
    dsimp only [hpiece]
    rw [SchwartzMap.fourierMultiplierCLM_eq_convolution, SchwartzMap.convolution_apply]
    rfl
  simp_rw [← hpiece_eq]
  rw [ENNReal.coe_one, one_mul, eLpNorm_sum_two_eq_finsetL2Norm S hpiece]
  · refine finsetL2Norm_mono fun c _ ↦ ?_
    have hpl : ∀ g : 𝓢(EuclideanSpace ℝ (Fin d), ℂ),
        eLpNorm (g : EuclideanSpace ℝ (Fin d) → ℂ) 2 volume =
          eLpNorm ((𝓕 g : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
            EuclideanSpace ℝ (Fin d) → ℂ) 2 volume := by
      intro g
      have h1 := SchwartzMap.norm_fourier_toL2_eq g
      rw [SchwartzMap.norm_toLp, SchwartzMap.norm_toLp] at h1
      exact (ENNReal.toReal_eq_toReal_iff' (g.memLp 2 volume).eLpNorm_lt_top.ne
        ((𝓕 g).memLp 2 volume).eLpNorm_lt_top.ne).mp h1.symm
    rw [hpl (hpiece c), hpl (f c)]
    refine eLpNorm_mono (𝓕 (hpiece c)).continuous.aestronglyMeasurable fun ξ ↦ ?_
    have hF : (𝓕 (hpiece c) : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) ξ =
        capBump hd c (by positivity : 0 < 16 * δ) ξ *
          (𝓕 (f c) : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) ξ := by
      dsimp only [hpiece]
      rw [SchwartzMap.fourierMultiplierCLM_apply, FourierInvPair.fourier_fourierInv_eq,
        SchwartzMap.smulLeftCLM_apply_apply (capBump hd c (by positivity)).hasTemperateGrowth,
        smul_eq_mul]
    rw [hF, norm_mul]
    calc ‖capBump hd c (by positivity : 0 < 16 * δ) ξ‖ *
            ‖(𝓕 (f c) : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) ξ‖
        ≤ 1 * ‖(𝓕 (f c) : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) ξ‖ := by
          gcongr; exact norm_capBump_le_one hd c (by positivity) ξ
      _ = ‖(𝓕 (f c) : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) ξ‖ := one_mul _
  · intro c₁ hc₁ c₂ hc₂ hne
    have hsub : ∀ c, tsupport ((𝓕 (hpiece c) : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
        EuclideanSpace ℝ (Fin d) → ℂ) ⊆
        tsupport (capBump hd c (by positivity : 0 < 16 * δ) :
          EuclideanSpace ℝ (Fin d) → ℂ) := by
      intro c ξ hξ
      have hF : ((𝓕 (hpiece c) : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
          EuclideanSpace ℝ (Fin d) → ℂ) =
          fun ζ ↦ capBump hd c (by positivity : 0 < 16 * δ) ζ *
            (𝓕 (f c) : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) ζ := by
        ext ζ
        dsimp only [hpiece]
        rw [SchwartzMap.fourierMultiplierCLM_apply, FourierInvPair.fourier_fourierInv_eq,
          SchwartzMap.smulLeftCLM_apply_apply (capBump hd c (by positivity)).hasTemperateGrowth,
          smul_eq_mul]
      rw [hF] at hξ
      exact closure_minimal (fun ζ hζ ↦ subset_tsupport _ (left_ne_zero_of_mul hζ))
        (isClosed_tsupport _) hξ
    exact (disjoint_tsupport_capBump_sixteen hd hδ (hS.2 c₁ hc₁ c₂ hc₂ hne)).mono
      (hsub c₁) (hsub c₂)

/-- **Full-range deduction from critical-exponent decoupling**: critical-exponent separated
ball-cap decoupling at $p_c = \frac{2(d+1)}{d-1}$ implies separated ball-cap decoupling for ALL
$2 \le p < \infty$ with the sharp Bourgain–Demeter exponent
$\max\!\bigl(0,\, \frac{d-1}{4} - \frac{d+1}{2p}\bigr)$. -/
theorem hasBallCapDecoupling_full_range_of_critical {d : ℕ} (hd : 2 ≤ d)
    (hcrit : ∀ ε > (0 : ℝ), ∃ C > (0 : ℝ), ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      HasBallCapDecoupling d (paraboloidCriticalExponent (d - 1)) δ
        (ENNReal.ofReal (C * δ ^ (-ε)))) :
    ∀ {p : ℝ}, 2 ≤ p → ∀ {ε : ℝ}, 0 < ε →
      ∃ C > (0 : ℝ), ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
        HasBallCapDecoupling d (ENNReal.ofReal p) δ
          (ENNReal.ofReal (C * δ ^ (-(max 0 (((d : ℝ) - 1) / 4 -
            ((d : ℝ) + 1) / (2 * p)) + ε)))) := by
  have hd0 : 0 < d := by omega
  have hd1 : 1 ≤ d - 1 := by omega
  let pcR : ℝ := 2 * ((d : ℝ) + 1) / ((d : ℝ) - 1)
  have hpc_eq : paraboloidCriticalExponent (d - 1) = ENNReal.ofReal pcR := by
    have hto : (paraboloidCriticalExponent (d - 1)).toReal = pcR := by
      rw [paraboloidCriticalExponent_toReal, Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
      dsimp only [pcR]; ring
    rw [← hto, ENNReal.ofReal_toReal (paraboloidCriticalExponent_ne_top hd1)]
  have hpc_gt2 : 2 < pcR := by
    dsimp only [pcR]
    have hd_sub : (0 : ℝ) < (d : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      linarith
    rw [lt_div_iff₀ hd_sub]; linarith
  have hpc_pos : 0 < pcR := by linarith
  intro p hp ε hε
  have hp_pos : 0 < p := by linarith
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)
  have hpc1 : (1 : ℝ≥0∞) ≤ paraboloidCriticalExponent (d - 1) := by
    rw [hpc_eq, ← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)
  have hK1_fin : eLpNorm (capKernel0 d : EuclideanSpace ℝ (Fin d) → ℂ) 1 volume ≠ (∞ : ℝ≥0∞) :=
    ((capKernel0 d).memLp 1 volume).eLpNorm_lt_top.ne
  let K1 : ℝ := (eLpNorm (capKernel0 d : EuclideanSpace ℝ (Fin d) → ℂ) 1 volume).toReal
  have hK1_nn : 0 ≤ K1 := ENNReal.toReal_nonneg
  have hK1_eq : eLpNorm (capKernel0 d : EuclideanSpace ℝ (Fin d) → ℂ) 1 volume =
      ENNReal.ofReal K1 := (ENNReal.ofReal_toReal hK1_fin).symm
  -- Large-scale trivial bound constant for `δ > 1/16`:
  let Ctriv : ℝ :=
    ((((d : ℝ) + 4) ^ (d - 1)) * (1 / 16 : ℝ) ^ (-((d - 1 : ℕ) : ℝ) / 2)) ^ (1 / 2 : ℝ)
  have hCtriv_pos : 0 < Ctriv := by positivity
  have hlarge : ∀ δ : ℝ, 1 / 16 < δ → δ ≤ 1 →
      HasBallCapDecoupling d (ENNReal.ofReal p) δ (ENNReal.ofReal Ctriv) := by
    intro δ hδ16 hδ1
    have hδ0 : 0 < δ := by linarith
    refine (hasBallCapDecoupling_trivial hp1 hδ0 hδ1).mono ?_
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)]
    dsimp only [Ctriv]
    refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (by positivity)
      (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos (by norm_num) hδ16.le
          (by have : (0 : ℝ) ≤ ((d - 1 : ℕ) : ℝ) := Nat.cast_nonneg _; linarith))
        (by positivity)) (by norm_num))
  rcases lt_trichotomy p pcR with hlt | rfl | hgt
  · -- Case 1: `2 ≤ p < pcR` (subcritical)
    have hmax0 : max 0 (((d : ℝ) - 1) / 4 - ((d : ℝ) + 1) / (2 * p)) = 0 := by
      refine max_eq_left ?_
      have hd_sub : (0 : ℝ) < (d : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
        linarith
      have h1 : p * ((d : ℝ) - 1) ≤ 2 * ((d : ℝ) + 1) := by
        have := (lt_div_iff₀ hd_sub).mp hlt; linarith
      rw [sub_nonpos, div_le_div_iff₀ (by norm_num) (by positivity)]
      linarith
    rw [hmax0, zero_add]
    rcases eq_or_lt_of_le hp with rfl | hp2
    · refine ⟨1, zero_lt_one, fun δ hδ0 hδ1 ↦ ?_⟩
      have h2 : ENNReal.ofReal 2 = 2 := by norm_num
      rw [h2]
      refine (hasBallCapDecoupling_two hδ0).mono ?_
      rw [one_mul, ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal
        (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hδ0 hδ1 (by linarith))
    · -- Interpolate between `p₀ = 2` and `p₁ = pcR`
      let θ : ℝ := (1 / 2 - 1 / p) / (1 / 2 - 1 / pcR)
      have hden_pos : 0 < 1 / 2 - 1 / pcR := by
        have : 1 / pcR < 1 / 2 := one_div_lt_one_div_of_lt (by norm_num) hpc_gt2
        linarith
      have hθ_mem : θ ∈ Set.Ioo (0 : ℝ) 1 := by
        constructor
        · refine div_pos ?_ hden_pos
          have : 1 / p < 1 / 2 := one_div_lt_one_div_of_lt (by norm_num) hp2
          linarith
        · rw [div_lt_one hden_pos]
          have : 1 / pcR < 1 / p := one_div_lt_one_div_of_lt hp_pos hlt
          linarith
      have hinv_eq : (ENNReal.ofReal p)⁻¹ =
          ENNReal.ofReal (1 - θ) * (2 : ℝ≥0∞)⁻¹ +
            ENNReal.ofReal θ * (paraboloidCriticalExponent (d - 1))⁻¹ := by
        have h2inv : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 2) := by
          rw [one_div, ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat]
        rw [hpc_eq, ← ENNReal.ofReal_inv_of_pos hp_pos, ← ENNReal.ofReal_inv_of_pos hpc_pos,
          h2inv, ← ENNReal.ofReal_mul (sub_nonneg.mpr hθ_mem.2.le),
          ← ENNReal.ofReal_mul hθ_mem.1.le,
          ← ENNReal.ofReal_add (mul_nonneg (sub_nonneg.mpr hθ_mem.2.le) (by norm_num))
            (mul_nonneg hθ_mem.1.le (inv_nonneg.mpr hpc_pos.le))]
        congr 1
        dsimp only [θ]
        field_simp [hden_pos.ne', hp_pos.ne', hpc_pos.ne']
        ring
      obtain ⟨C₀, hC₀_pos, hC₀⟩ := hcrit (ε / θ) (div_pos hε hθ_mem.1)
      let Ccol : ℝ := (((8 * d + 2) ^ (d - 1) : ℕ) : ℝ) ^ (1 / 2 : ℝ) * (K1 + 1)
      have hCcol_pos : 0 < Ccol := by positivity
      let C : ℝ := max Ctriv ((Ccol * C₀) ^ θ)
      refine ⟨C, by positivity, fun δ hδ0 hδ1 ↦ ?_⟩
      by_cases h16 : 16 * δ ≤ 1
      · intro S hS f hf
        let M1R : ℝ := Ccol * C₀ * (16 * δ) ^ (-(ε / θ))
        have hM1R_pos : 0 < M1R := by positivity
        let M1 : ℝ≥0 := ⟨M1R, hM1R_pos.le⟩
        have hM1_pos : 0 < M1 := hM1R_pos
        have hS2 : ∀ g : EuclideanSpace ℝ (Fin (d - 1)) → 𝓢(EuclideanSpace ℝ (Fin d), ℂ),
            eLpNorm (fun x ↦ ∑ c ∈ S, (⇑(capKernel hd0 c (by positivity : 0 < 16 * δ))
                ⋆[lsmul ℂ ℂ, volume] ⇑(g c)) x) 2 volume ≤
              (1 : ℝ≥0) *
                finsetL2Norm S (fun c ↦ eLpNorm (g c : EuclideanSpace ℝ (Fin d) → ℂ) 2 volume) :=
          schwartz_conv_bound_two hd0 hδ0 S hS
        have hSpc : ∀ g : EuclideanSpace ℝ (Fin (d - 1)) → 𝓢(EuclideanSpace ℝ (Fin d), ℂ),
            eLpNorm (fun x ↦ ∑ c ∈ S, (⇑(capKernel hd0 c (by positivity : 0 < 16 * δ))
                ⋆[lsmul ℂ ℂ, volume] ⇑(g c)) x) (paraboloidCriticalExponent (d - 1)) volume ≤
              M1 * finsetL2Norm S (fun c ↦
                eLpNorm (g c : EuclideanSpace ℝ (Fin d) → ℂ)
                  (paraboloidCriticalExponent (d - 1)) volume) := by
          intro g
          refine (schwartz_conv_bound_of_hasBallCapDecoupling hd0 hpc1 hδ0
            (hC₀ (16 * δ) (by positivity) h16) S hS g).trans ?_
          gcongr
          rw [hK1_eq, ← ENNReal.ofReal_natCast,
            ENNReal.ofReal_rpow_of_nonneg (Nat.cast_nonneg _) (by norm_num),
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_coe_nnreal]
          refine ENNReal.ofReal_le_ofReal ?_
          change (((8 * d + 2) ^ (d - 1) : ℕ) : ℝ) ^ (1 / 2 : ℝ) *
              (C₀ * (16 * δ) ^ (-(ε / θ))) * K1 ≤
              ((((8 * d + 2) ^ (d - 1) : ℕ) : ℝ) ^ (1 / 2 : ℝ) * (K1 + 1)) * C₀ *
                (16 * δ) ^ (-(ε / θ))
          have h1 : K1 ≤ K1 + 1 := by linarith
          nlinarith [mul_nonneg
            (by positivity : 0 ≤ (((8 * d + 2) ^ (d - 1) : ℕ) : ℝ) ^ (1 / 2 : ℝ))
            (by positivity : 0 ≤ C₀ * (16 * δ) ^ (-(ε / θ)))]
        have hU0 := simpleFunc_bound_of_schwartz_convolution_bound S
          (fun c ↦ capKernel hd0 c (by positivity : 0 < 16 * δ)) (by norm_num) ENNReal.ofNat_ne_top
          zero_lt_one hS2
        have hU1 := simpleFunc_bound_of_schwartz_convolution_bound S
          (fun c ↦ capKernel hd0 c (by positivity : 0 < 16 * δ)) hpc1
          (paraboloidCriticalExponent_ne_top hd1) hM1_pos hSpc
        have hinterp := eLpNorm_sum_convolution_le_rpow_mul_rpow_finsetL2 S
          (fun c ↦ capKernel hd0 c (by positivity : 0 < 16 * δ)) (by norm_num) hpc1 hθ_mem hinv_eq
          ENNReal.ofReal_ne_top hU0 hU1 f
        have hrep : (fun x ↦ ∑ c ∈ S, f c x) =
            fun x ↦ ∑ c ∈ S, (⇑(capKernel hd0 c (by positivity : 0 < 16 * δ))
              ⋆[lsmul ℂ ℂ, volume] ⇑(f c)) x := by
          ext x
          refine Finset.sum_congr rfl fun c hc ↦ ?_
          exact (congrFun (conv_capKernel_eq_self hd0 c hδ0 (hf c hc)) x).symm
        rw [hrep]
        refine hinterp.trans ?_
        gcongr
        rw [← ENNReal.ofReal_coe_nnreal]
        refine ENNReal.ofReal_le_ofReal ?_
        have hM1_rpow : ((1 : ℝ≥0) ^ (1 - θ) * M1 ^ θ : ℝ≥0) =
            (Ccol * C₀) ^ θ * (16 * δ) ^ (-ε) := by
          rw [NNReal.one_rpow, one_mul, NNReal.coe_rpow]
          change M1R ^ θ = _
          dsimp only [M1R]
          rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity)]
          congr 2; field_simp [hθ_mem.1.ne']
        rw [hM1_rpow]
        have h16_le : (16 * δ) ^ (-ε) ≤ δ ^ (-ε) :=
          Real.rpow_le_rpow_of_nonpos hδ0 (by linarith) (by linarith)
        calc (Ccol * C₀) ^ θ * (16 * δ) ^ (-ε)
            ≤ C * (16 * δ) ^ (-ε) := by gcongr; exact le_max_right _ _
          _ ≤ C * δ ^ (-ε) := by gcongr
      · push Not at h16
        refine (hlarge δ (by linarith) hδ1).mono ?_
        refine ENNReal.ofReal_le_ofReal ?_
        have hge : 1 ≤ δ ^ (-ε) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hδ0 hδ1 (by linarith)
        calc Ctriv ≤ C := le_max_left _ _
          _ = C * 1 := (mul_one _).symm
          _ ≤ C * δ ^ (-ε) := by gcongr
  · -- Case 2: `p = pcR` (critical)
    have hmax0 : max 0 (((d : ℝ) - 1) / 4 - ((d : ℝ) + 1) / (2 * pcR)) = 0 := by
      refine max_eq_left ?_
      have hd_sub : (0 : ℝ) < (d : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
        linarith
      dsimp only [pcR]
      have hzero :
          ((d : ℝ) - 1) / 4 - ((d : ℝ) + 1) / (2 * (2 * ((d : ℝ) + 1) / ((d : ℝ) - 1))) = 0 := by
        field_simp [hd_sub.ne', show (d : ℝ) + 1 ≠ 0 by positivity]; ring
      rw [hzero]
    rw [hmax0, zero_add, ← hpc_eq]
    exact hcrit ε hε
  · -- Case 3: `pcR < p` (supercritical)
    have hmax_pos : max 0 (((d : ℝ) - 1) / 4 - ((d : ℝ) + 1) / (2 * p)) =
        ((d : ℝ) - 1) / 4 - ((d : ℝ) + 1) / (2 * p) := by
      refine max_eq_right ?_
      have hd_sub : (0 : ℝ) < (d : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
        linarith
      have h1 : 2 * ((d : ℝ) + 1) < p * ((d : ℝ) - 1) := by
        have := (div_lt_iff₀ hd_sub).mp hgt; linarith
      rw [sub_nonneg, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    rw [hmax_pos]
    let θ : ℝ := 1 - pcR / p
    have hθ_mem : θ ∈ Set.Ioo (0 : ℝ) 1 := by
      constructor
      · dsimp only [θ]; rw [sub_pos, div_lt_one hp_pos]; exact hgt
      · dsimp only [θ]; have : 0 < pcR / p := div_pos hpc_pos hp_pos; linarith
    have hinv_eq : (ENNReal.ofReal p)⁻¹ =
        ENNReal.ofReal (1 - θ) * (paraboloidCriticalExponent (d - 1))⁻¹ +
          ENNReal.ofReal θ * (∞ : ℝ≥0∞)⁻¹ := by
      rw [hpc_eq, ENNReal.inv_top, mul_zero, add_zero, ← ENNReal.ofReal_inv_of_pos hp_pos,
        ← ENNReal.ofReal_inv_of_pos hpc_pos,
        ← ENNReal.ofReal_mul (sub_nonneg.mpr hθ_mem.2.le)]
      congr 1
      dsimp only [θ]
      field_simp [hp_pos.ne', hpc_pos.ne']; ring
    obtain ⟨C₀, hC₀_pos, hC₀⟩ := hcrit ε hε
    let Ccol : ℝ := (((8 * d + 2) ^ (d - 1) : ℕ) : ℝ) ^ (1 / 2 : ℝ) * (K1 + 1)
    let Ctop : ℝ := (K1 + 1) * (((d : ℝ) + 4) ^ (d - 1)) ^ (1 / 2 : ℝ)
    have hCcol_pos : 0 < Ccol := by positivity
    have hCtop_pos : 0 < Ctop := by positivity
    let C : ℝ := max Ctriv ((Ccol * C₀) ^ (1 - θ) * Ctop ^ θ)
    refine ⟨C, by positivity, fun δ hδ0 hδ1 ↦ ?_⟩
    by_cases h16 : 16 * δ ≤ 1
    · intro S hS f hf
      let M0R : ℝ := Ccol * C₀ * (16 * δ) ^ (-ε)
      have hM0R_pos : 0 < M0R := by positivity
      let M0 : ℝ≥0 := ⟨M0R, hM0R_pos.le⟩
      let M1R : ℝ := Ctop * δ ^ (-((d : ℝ) - 1) / 4)
      have hM1R_pos : 0 < M1R := by positivity
      let M1 : ℝ≥0 := ⟨M1R, hM1R_pos.le⟩
      have hSpc : ∀ g : EuclideanSpace ℝ (Fin (d - 1)) → 𝓢(EuclideanSpace ℝ (Fin d), ℂ),
          eLpNorm (fun x ↦ ∑ c ∈ S, (⇑(capKernel hd0 c (by positivity : 0 < 16 * δ))
              ⋆[lsmul ℂ ℂ, volume] ⇑(g c)) x) (paraboloidCriticalExponent (d - 1)) volume ≤
            M0 * finsetL2Norm S (fun c ↦
              eLpNorm (g c : EuclideanSpace ℝ (Fin d) → ℂ)
                (paraboloidCriticalExponent (d - 1)) volume) := by
        intro g
        refine (schwartz_conv_bound_of_hasBallCapDecoupling hd0 hpc1 hδ0
          (hC₀ (16 * δ) (by positivity) h16) S hS g).trans ?_
        gcongr
        rw [hK1_eq, ← ENNReal.ofReal_natCast,
          ENNReal.ofReal_rpow_of_nonneg (Nat.cast_nonneg _) (by norm_num),
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_coe_nnreal]
        refine ENNReal.ofReal_le_ofReal ?_
        change (((8 * d + 2) ^ (d - 1) : ℕ) : ℝ) ^ (1 / 2 : ℝ) * (C₀ * (16 * δ) ^ (-ε)) * K1 ≤
          ((((8 * d + 2) ^ (d - 1) : ℕ) : ℝ) ^ (1 / 2 : ℝ) * (K1 + 1)) * C₀ * (16 * δ) ^ (-ε)
        nlinarith [mul_nonneg (by positivity : 0 ≤ (((8 * d + 2) ^ (d - 1) : ℕ) : ℝ) ^ (1 / 2 : ℝ))
          (by positivity : 0 ≤ C₀ * (16 * δ) ^ (-ε))]
      have hU0 := simpleFunc_bound_of_schwartz_convolution_bound S
        (fun c ↦ capKernel hd0 c (by positivity : 0 < 16 * δ)) hpc1
        (paraboloidCriticalExponent_ne_top hd1) hM0R_pos hSpc
      have hU1 : ∀ u : EuclideanSpace ℝ (Fin (d - 1)) → SimpleFunc (EuclideanSpace ℝ (Fin d)) ℂ,
          eLpNorm ⇑(∑ c ∈ S, schwartzConvSimpleOp
              (capKernel hd0 c (by positivity : 0 < 16 * δ)) (u c)) (∞ : ℝ≥0∞) volume ≤
            M1 * finsetL2Norm S (fun c ↦ eLpNorm (u c) (∞ : ℝ≥0∞) volume) := by
        intro u
        refine (simpleFunc_top_bound_convolution S
          (fun c ↦ capKernel hd0 c (by positivity : 0 < 16 * δ)) u).trans ?_
        gcongr
        have hconst : finsetL2Norm S (fun c ↦
            eLpNorm (capKernel hd0 c (by positivity : 0 < 16 * δ) :
              EuclideanSpace ℝ (Fin d) → ℂ) 1 volume) =
            (S.card : ℝ≥0∞) ^ (1 / 2 : ℝ) * ENNReal.ofReal K1 := by
          have heq : (fun c ↦ eLpNorm (capKernel hd0 c (by positivity : 0 < 16 * δ) :
              EuclideanSpace ℝ (Fin d) → ℂ) 1 volume) = fun _ ↦ ENNReal.ofReal K1 := by
            ext c; rw [eLpNorm_capKernel_one hd0 c (by positivity), hK1_eq]
          rw [heq, finsetL2Norm_const]
        rw [hconst, ← ENNReal.ofReal_natCast,
          ENNReal.ofReal_rpow_of_nonneg (Nat.cast_nonneg _) (by norm_num),
          ← ENNReal.ofReal_mul (Real.rpow_nonneg (Nat.cast_nonneg _) _),
          ← ENNReal.ofReal_coe_nnreal]
        refine ENNReal.ofReal_le_ofReal ?_
        have hcard := card_le_of_isSeparatedBallCaps hδ0 hδ1 hS
        have hsqrt : (S.card : ℝ) ^ (1 / 2 : ℝ) ≤
            (((d : ℝ) + 4) ^ (d - 1)) ^ (1 / 2 : ℝ) * δ ^ (-((d : ℝ) - 1) / 4) := by
          calc (S.card : ℝ) ^ (1 / 2 : ℝ)
              ≤ ((((d : ℝ) + 4) ^ (d - 1)) * δ ^ (-((d - 1 : ℕ) : ℝ) / 2)) ^ (1 / 2 : ℝ) :=
                Real.rpow_le_rpow (Nat.cast_nonneg _) hcard (by norm_num)
            _ = (((d : ℝ) + 4) ^ (d - 1)) ^ (1 / 2 : ℝ) *
                  (δ ^ (-((d - 1 : ℕ) : ℝ) / 2)) ^ (1 / 2 : ℝ) :=
                Real.mul_rpow (by positivity) (by positivity)
            _ = (((d : ℝ) + 4) ^ (d - 1)) ^ (1 / 2 : ℝ) * δ ^ (-((d : ℝ) - 1) / 4) := by
                rw [← Real.rpow_mul hδ0.le, Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
                congr 2; ring
        change (S.card : ℝ) ^ (1 / 2 : ℝ) * K1 ≤ M1R
        dsimp only [M1R, Ctop]
        calc (S.card : ℝ) ^ (1 / 2 : ℝ) * K1
            ≤ ((((d : ℝ) + 4) ^ (d - 1)) ^ (1 / 2 : ℝ) * δ ^ (-((d : ℝ) - 1) / 4)) * (K1 + 1) :=
              mul_le_mul hsqrt (by linarith) hK1_nn (by positivity)
          _ = (K1 + 1) * (((d : ℝ) + 4) ^ (d - 1)) ^ (1 / 2 : ℝ) * δ ^ (-((d : ℝ) - 1) / 4) := by
              ring
      have hinterp := eLpNorm_sum_convolution_le_rpow_mul_rpow_finsetL2 S
        (fun c ↦ capKernel hd0 c (by positivity : 0 < 16 * δ)) hpc1 le_top hθ_mem hinv_eq
        ENNReal.ofReal_ne_top hU0 hU1 f
      have hrep : (fun x ↦ ∑ c ∈ S, f c x) =
          fun x ↦ ∑ c ∈ S, (⇑(capKernel hd0 c (by positivity : 0 < 16 * δ))
            ⋆[lsmul ℂ ℂ, volume] ⇑(f c)) x := by
        ext x
        refine Finset.sum_congr rfl fun c hc ↦ ?_
        exact (congrFun (conv_capKernel_eq_self hd0 c hδ0 (hf c hc)) x).symm
      rw [hrep]
      refine hinterp.trans ?_
      gcongr
      rw [← ENNReal.ofReal_coe_nnreal]
      refine ENNReal.ofReal_le_ofReal ?_
      have hexp : θ * (-((d : ℝ) - 1) / 4) = -(((d : ℝ) - 1) / 4 - ((d : ℝ) + 1) / (2 * p)) := by
        have hd_sub : (0 : ℝ) < (d : ℝ) - 1 := by
          have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
          linarith
        dsimp only [θ, pcR]
        field_simp [hd_sub.ne', hp_pos.ne']; ring
      have hM_calc : ((M0 ^ (1 - θ) * M1 ^ θ : ℝ≥0) : ℝ) ≤
          C * δ ^ (-((((d : ℝ) - 1) / 4 - ((d : ℝ) + 1) / (2 * p)) + ε)) := by
        rw [NNReal.coe_mul, NNReal.coe_rpow, NNReal.coe_rpow]
        change M0R ^ (1 - θ) * M1R ^ θ ≤ _
        dsimp only [M0R, M1R]
        rw [Real.mul_rpow (mul_nonneg hCcol_pos.le hC₀_pos.le) (by positivity),
          Real.mul_rpow hCtop_pos.le (by positivity),
          ← Real.rpow_mul (by positivity), ← Real.rpow_mul hδ0.le]
        have h16_le : (16 * δ) ^ (-ε * (1 - θ)) ≤ δ ^ (-ε) := by
          have h1 : (16 * δ) ^ (-ε * (1 - θ)) ≤ δ ^ (-ε * (1 - θ)) :=
            Real.rpow_le_rpow_of_nonpos hδ0 (by linarith)
              (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sub_nonneg.mpr hθ_mem.2.le))
          have h2 : δ ^ (-ε * (1 - θ)) ≤ δ ^ (-ε) :=
            Real.rpow_le_rpow_of_exponent_ge hδ0 hδ1 (by nlinarith [hθ_mem.1])
          exact h1.trans h2
        have hcomb : δ ^ (-ε) * δ ^ (-((d : ℝ) - 1) / 4 * θ) =
            δ ^ (-((((d : ℝ) - 1) / 4 - ((d : ℝ) + 1) / (2 * p)) + ε)) := by
          rw [← Real.rpow_add hδ0, mul_comm (-((d : ℝ) - 1) / 4) θ, hexp]
          congr 1; ring
        calc (Ccol * C₀) ^ (1 - θ) * (16 * δ) ^ (-ε * (1 - θ)) *
              (Ctop ^ θ * δ ^ (-((d : ℝ) - 1) / 4 * θ))
            = ((Ccol * C₀) ^ (1 - θ) * Ctop ^ θ) *
                ((16 * δ) ^ (-ε * (1 - θ)) * δ ^ (-((d : ℝ) - 1) / 4 * θ)) := by ring
          _ ≤ C * (δ ^ (-ε) * δ ^ (-((d : ℝ) - 1) / 4 * θ)) := by
              gcongr
              exact le_max_right _ _
          _ = C * δ ^ (-((((d : ℝ) - 1) / 4 - ((d : ℝ) + 1) / (2 * p)) + ε)) := by rw [hcomb]
      exact hM_calc
    · push Not at h16
      refine (hlarge δ (by linarith) hδ1).mono ?_
      refine ENNReal.ofReal_le_ofReal ?_
      have hd_sub : (0 : ℝ) < (d : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
        linarith
      have hexp_nn : 0 ≤ (((d : ℝ) - 1) / 4 - ((d : ℝ) + 1) / (2 * p)) + ε := by
        have h1 : 2 * ((d : ℝ) + 1) < p * ((d : ℝ) - 1) := by
          have := (div_lt_iff₀ hd_sub).mp hgt; linarith
        have h2 : 0 ≤ ((d : ℝ) - 1) / 4 - ((d : ℝ) + 1) / (2 * p) := by
          rw [sub_nonneg, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
        linarith
      have hge : 1 ≤ δ ^ (-((((d : ℝ) - 1) / 4 - ((d : ℝ) + 1) / (2 * p)) + ε)) :=
        Real.one_le_rpow_of_pos_of_le_one_of_nonpos hδ0 hδ1 (by linarith)
      calc Ctriv ≤ C := le_max_left _ _
        _ = C * 1 := (mul_one _).symm
        _ ≤ C * δ ^ (-((((d : ℝ) - 1) / 4 - ((d : ℝ) + 1) / (2 * p)) + ε)) := by gcongr

end BallCapDecoupling

end MeasureTheory
