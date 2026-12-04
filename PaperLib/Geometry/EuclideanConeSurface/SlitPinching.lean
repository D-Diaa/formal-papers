module

public import PaperLib.Geometry.Complex.MarkedSurface
public import PaperLib.Geometry.EuclideanConeSurface.ConicalMetric

import PaperLib.Geometry.Euclidean.ConeSurface.VerlindeUniqueness
import TauCeti.Analysis.InnerProductSpace.Harmonic.LogNorm
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Slit-Glued Degenerating Conical Surfaces and Pinching Coordinates

This module develops the complex pinching coordinates `(ξ, ζ)` and Joukowsky coordinate `q` for
cross-glued slit degenerations of conical Riemann surfaces, proves the exact genus-`0` prime-form
coordinate convergence identities and the Yamada canonical bimeromorphic remainder identity with
quantitative `O(‖ε‖² / d⁴)` estimate, defines the geometric `SlitPinchedFamily` carrier with
uniform flat slit charts, global annular collar charts, holomorphic isometric sheet embeddings, and
explicit `pinchZOfXi`/`pinchZOfZeta` gluing, derives collar flatness from the collar conformal
factor and local flatness near the slit basepoints, and proves marking invariance of off-pinch
same-sheet Verlinde potential limits given a limiting marking.

## Main definitions

- `PaperLib.ConicalSurface.pinchZOfXi`, `PaperLib.ConicalSurface.pinchZetaOfXi`,
  `PaperLib.ConicalSurface.pinchZOfZeta`, `PaperLib.ConicalSurface.joukowskyQ`,
  `PaperLib.ConicalSurface.slitSegment`, `PaperLib.ConicalSurface.genusZeroPinchBidiff`: complex
  pinching coordinates, Euclidean slit segment, and pulled-back genus-`0` squared prime-form
  bidifferential coefficient.
- `PaperLib.ConicalSurface.SlitPinchedFamily`: cross-glued slit degenerating geometric family of
  conical Riemann surfaces equipped with uniform flat slit-gluing charts, global annular collar
  charts, holomorphic isometric sheet embeddings, and canonical `pinchZetaChart` gluing.

## Main results

- `PaperLib.ConicalSurface.pinchZOfXi_apply`, `PaperLib.ConicalSurface.deriv_pinchZOfXi`,
  `PaperLib.ConicalSurface.pinchZetaOfXi_apply`, `PaperLib.ConicalSurface.joukowskyQ_apply`,
  `PaperLib.ConicalSurface.pinchZOfZeta_one`, `PaperLib.ConicalSurface.pinchZOfZeta_neg_one`,
  `PaperLib.ConicalSurface.pinchZOfZeta_pinchZetaOfXi`,
  `PaperLib.ConicalSurface.deriv_pinchZOfZeta`, `PaperLib.ConicalSurface.joukowskyQ_pinchZOfZeta`:
  coordinate evaluation, gluing, and complex derivative identities.
- `PaperLib.ConicalSurface.tendsto_genusZeroPinchBidiff_same_sheet`,
  `PaperLib.ConicalSurface.tendsto_genusZeroPinchBidiff_cross_sheet`,
  `PaperLib.ConicalSurface.yamada_slit_bimeromorphic_remainder_bound`: genus-`0` prime-form limits
  and Yamada canonical bimeromorphic remainder identity and bound.
- `PaperLib.ConicalSurface.SlitPinchedFamily.pinchZetaOfXi_mem_target`,
  `PaperLib.ConicalSurface.SlitPinchedFamily.pinchZetaOfXi_mem_target_of_norm_lt_half`,
  `PaperLib.ConicalSurface.SlitPinchedFamily.chartRho_pinchZetaChart_eq_inv_norm_deriv`,
  `PaperLib.ConicalSurface.SlitPinchedFamily.gaussianCurvature_eq_zero_of_mem_pinchZetaChart`,
  `PaperLib.ConicalSurface.SlitPinchedFamily.flat_near_P₁`,
  `PaperLib.ConicalSurface.SlitPinchedFamily.flat_near_P₂`,
  `PaperLib.ConicalSurface.SlitPinchedFamily.isEmpty_of_gaussianCurvature_ne_zero_left`,
  `PaperLib.ConicalSurface.SlitPinchedFamily.isEmpty_of_gaussianCurvature_ne_zero_right`,
  `PaperLib.ConicalSurface.SlitPinchedFamily.tendsto_verlindePhi_embedPlus_of_marking`,
  `PaperLib.ConicalSurface.SlitPinchedFamily.tendsto_verlindePhi_embedMinus_of_marking`: collar
  coverage, derivative-norm conformal factor identity, derived collar flatness, local-flatness
  rigidity near slit basepoints, and marking invariance of off-pinch same-sheet Verlinde potential
  limits.

## References

- J. D. Fay, *Theta Functions on Riemann Surfaces*, Lecture Notes in Mathematics, Vol. 352,
  Springer (1973), Ch. III.
- A. Yamada, *Precise variational formulas for abelian differentials*, Kodai Math. J. **3**
  (1980), 114--143.
-/

public noncomputable section

universe u₁ u₂ v

open Complex Filter Function MeasureTheory Metric PaperLib.RiemannSurface Set Topology
open scoped ENNReal InnerProductSpace Interval Manifold UpperHalfPlane

namespace PaperLib.ConicalSurface

/-! ### Pinching Coordinates and Genus-`0` Prime-Form Limits -/

/-- Local slit coordinate map `z_±(ξ) = ε / (1 - ξ²)` near a slit of length `ε`. -/
@[expose]
def pinchZOfXi (ε ξ : ℂ) : ℂ :=
  ε / (1 - ξ ^ 2)

/-- Evaluation of `pinchZOfXi`. -/
@[grind =]
theorem pinchZOfXi_apply (ε ξ : ℂ) : pinchZOfXi ε ξ = ε / (1 - ξ ^ 2) := by
  rfl

/-- Complex derivative `d/dξ (ε / (1 - ξ²)) = 2 ε ξ / (1 - ξ²)²` for `1 - ξ² ≠ 0`. -/
theorem deriv_pinchZOfXi (ε : ℂ) {ξ : ℂ} (hξ : 1 - ξ ^ 2 ≠ 0) :
    deriv (pinchZOfXi ε) ξ = 2 * ε * ξ / (1 - ξ ^ 2) ^ 2 := by
  have hd_den : HasDerivAt (fun w : ℂ ↦ 1 - w ^ 2) (-(2 * ξ)) ξ :=
    ((hasDerivAt_const ξ (1 : ℂ)).sub ((hasDerivAt_id' ξ).pow 2)).congr_deriv (by push_cast; ring)
  have hd : HasDerivAt (pinchZOfXi ε) (2 * ε * ξ / (1 - ξ ^ 2) ^ 2) ξ :=
    ((hasDerivAt_const ξ ε).div hd_den hξ).congr_deriv (by ring)
  exact hd.deriv

/-- Annular pinching coordinate `ζ(ξ) = (ξ - 1) / (ξ + 1)` mapping `ξ = ∞, 0` to `ζ = 1, -1`. -/
@[expose]
def pinchZetaOfXi (ξ : ℂ) : ℂ :=
  (ξ - 1) / (ξ + 1)

/-- Evaluation of `pinchZetaOfXi`. -/
@[grind =]
theorem pinchZetaOfXi_apply (ξ : ℂ) : pinchZetaOfXi ξ = (ξ - 1) / (ξ + 1) := by
  rfl

/-- Rescaled slit coordinate `q_± = 2 z_± / ε - 1` for matched inner expansions. -/
@[expose]
def joukowskyQ (ε z : ℂ) : ℂ :=
  2 * z / ε - 1

/-- Evaluation of `joukowskyQ`. -/
@[grind =]
theorem joukowskyQ_apply (ε z : ℂ) : joukowskyQ ε z = 2 * z / ε - 1 := by
  rfl

/-- Local flat coordinate `z_±(ζ) = -ε (1 - ζ)² / (4 ζ)` expressed in the global annular pinching
coordinate `ζ = (ξ - 1) / (ξ + 1)` covering both `4π` slit endpoints `ζ = 1` (`z = 0`) and
`ζ = -1` (`z = ε`). -/
@[expose]
def pinchZOfZeta (ε ζ : ℂ) : ℂ :=
  -ε * (1 - ζ) ^ 2 / (4 * ζ)

/-- `pinchZOfZeta ε 1 = 0`, identifying the `4π` cone point `Q(ε)` at `ζ = 1`. -/
@[simp]
theorem pinchZOfZeta_one (ε : ℂ) : pinchZOfZeta ε 1 = 0 := by
  simp [pinchZOfZeta]

/-- `pinchZOfZeta ε (-1) = ε`, identifying the `4π` cone point `Q'(ε)` at `ζ = -1`. -/
@[simp]
theorem pinchZOfZeta_neg_one (ε : ℂ) : pinchZOfZeta ε (-1) = ε := by
  unfold pinchZOfZeta
  ring

/-- Exact coordinate compatibility `pinchZOfZeta ε (pinchZetaOfXi ξ) = pinchZOfXi ε ξ` for
`ξ ≠ ±1`. -/
theorem pinchZOfZeta_pinchZetaOfXi (ε : ℂ) {ξ : ℂ} (hξ₁ : ξ ≠ 1) (hξ₂ : ξ ≠ -1) :
    pinchZOfZeta ε (pinchZetaOfXi ξ) = pinchZOfXi ε ξ := by
  have hsub : ξ - 1 ≠ 0 := sub_ne_zero.mpr hξ₁
  have hadd : ξ + 1 ≠ 0 := by
    intro h
    exact hξ₂ (by linear_combination h)
  have h1sq : 1 - ξ ^ 2 ≠ 0 := by
    intro h
    have hfac : (1 - ξ) * (1 + ξ) = 0 := by linear_combination h
    rcases mul_eq_zero.mp hfac with h1 | h2
    · exact hξ₁ (by linear_combination -h1)
    · exact hξ₂ (by linear_combination h2)
  unfold pinchZOfZeta pinchZetaOfXi pinchZOfXi
  field_simp [hsub, hadd, h1sq]
  ring

/-- Complex derivative `d/dζ (-ε (1 - ζ)² / (4 ζ)) = ε (1 - ζ²) / (4 ζ²)` for `ζ ≠ 0`, yielding
the exact flat collar conformal factor `ρ_ζ = ‖z'(ζ)‖⁻¹ = 4 ‖ζ‖² / (ε ‖1 - ζ²‖)` away from
`ζ = ±1`. -/
theorem deriv_pinchZOfZeta (ε : ℂ) {ζ : ℂ} (hζ : ζ ≠ 0) :
    deriv (pinchZOfZeta ε) ζ = ε * (1 - ζ ^ 2) / (4 * ζ ^ 2) := by
  have hnum : HasDerivAt (fun w : ℂ ↦ -ε * (1 - w) ^ 2) (2 * ε * (1 - ζ)) ζ := by
    have h1 : HasDerivAt (fun w : ℂ ↦ 1 - w) (-1) ζ :=
      ((hasDerivAt_const ζ (1 : ℂ)).sub (hasDerivAt_id' ζ)).congr_deriv (by ring)
    have h2 : HasDerivAt (fun w : ℂ ↦ (1 - w) ^ 2) (-(2 * (1 - ζ))) ζ :=
      (h1.pow 2).congr_deriv (by push_cast; ring)
    exact (h2.const_mul (-ε)).congr_deriv (by ring)
  have hden : HasDerivAt (fun w : ℂ ↦ 4 * w) 4 ζ :=
    ((hasDerivAt_id' ζ).const_mul (4 : ℂ)).congr_deriv (by ring)
  have h4ζ : 4 * ζ ≠ 0 := mul_ne_zero (by norm_num) hζ
  have hd : HasDerivAt (pinchZOfZeta ε) (ε * (1 - ζ ^ 2) / (4 * ζ ^ 2)) ζ := by
    refine (hnum.div hden h4ζ).congr_deriv ?_
    field_simp [hζ]
    ring
  exact hd.deriv

/-- Joukowsky identity `joukowskyQ ε (pinchZOfZeta ε ζ) = -(ζ + ζ⁻¹) / 2` for `ε ≠ 0`, `ζ ≠ 0`. -/
theorem joukowskyQ_pinchZOfZeta {ε ζ : ℂ} (hε : ε ≠ 0) (hζ : ζ ≠ 0) :
    joukowskyQ ε (pinchZOfZeta ε ζ) = -(ζ + ζ⁻¹) / 2 := by
  unfold joukowskyQ pinchZOfZeta
  field_simp [hε, hζ]
  ring

/-- Closed Euclidean slit segment `{x ∈ e.source | e x ∈ [0, ε]}` cut in a flat holomorphic chart
`e` centered at a smooth point (`e P = 0`). -/
@[expose]
def slitSegment {X : Type*} [TopologicalSpace X] (e : OpenPartialHomeomorph X ℂ) (ε : ℝ) :
    Set X :=
  {x : X | x ∈ e.source ∧ ∃ t ∈ Set.Icc (0 : ℝ) ε, e x = (t : ℂ)}

/-- Pulled-back genus-`0` squared prime-form bidifferential coefficient
`(ξ₁ - ξ₂)² (dz₁ / dξ₁) (dz₂ / dξ₂) = 4 ε² (ξ₁ - ξ₂)² ξ₁ ξ₂ / ((1 - ξ₁²)² (1 - ξ₂²)²)`. -/
@[expose]
def genusZeroPinchBidiff (ε ξ₁ ξ₂ : ℂ) : ℂ :=
  (ξ₁ - ξ₂) ^ 2 * ξ₁ * ξ₂ / ((1 - ξ₁ ^ 2) ^ 2 * (1 - ξ₂ ^ 2) ^ 2) * (4 * ε ^ 2)

/-- **Genus-`0` same-sheet prime-form convergence**: along the positive-branch sheet
`1 - ξᵢ(ε)² = ε / zᵢ` with `ξᵢ(ε) → 1` (`z₁, z₂ ≠ 0`),
`genusZeroPinchBidiff ε (ξ₁ ε) (ξ₂ ε) → (z₁ - z₂) ^ 2` as `ε → 0` (`ε ≠ 0`). -/
theorem tendsto_genusZeroPinchBidiff_same_sheet {z₁ z₂ : ℂ} (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0)
    {ξ₁ ξ₂ : ℂ → ℂ}
    (hrel₁ : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), 1 - ξ₁ ε ^ 2 = ε / z₁)
    (hrel₂ : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), 1 - ξ₂ ε ^ 2 = ε / z₂)
    (hlim₁ : Tendsto ξ₁ (𝓝[≠] (0 : ℂ)) (𝓝 1))
    (hlim₂ : Tendsto ξ₂ (𝓝[≠] (0 : ℂ)) (𝓝 1)) :
    Tendsto (fun ε : ℂ ↦ genusZeroPinchBidiff ε (ξ₁ ε) (ξ₂ ε))
      (𝓝[≠] (0 : ℂ)) (𝓝 ((z₁ - z₂) ^ 2)) := by
  have hsum_lim : Tendsto (fun ε : ℂ ↦ ξ₁ ε + ξ₂ ε) (𝓝[≠] (0 : ℂ)) (𝓝 (2 : ℂ)) := by
    simpa only [one_add_one_eq_two] using hlim₁.add hlim₂
  have hsum_ne : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), ξ₁ ε + ξ₂ ε ≠ 0 :=
    hsum_lim.eventually (isOpen_ne.mem_nhds two_ne_zero)
  have hcont : Tendsto
      (fun ε : ℂ ↦ 4 * (z₁ - z₂) ^ 2 * ξ₁ ε * ξ₂ ε / (ξ₁ ε + ξ₂ ε) ^ 2)
      (𝓝[≠] (0 : ℂ))
      (𝓝 (4 * (z₁ - z₂) ^ 2 * 1 * 1 / (2 : ℂ) ^ 2)) := by
    refine (((tendsto_const_nhds.mul hlim₁).mul hlim₂).div (hsum_lim.pow 2) (by norm_num))
  have htarget : 4 * (z₁ - z₂) ^ 2 * 1 * 1 / (2 : ℂ) ^ 2 = (z₁ - z₂) ^ 2 := by ring
  rw [htarget] at hcont
  refine hcont.congr' ?_
  filter_upwards [self_mem_nhdsWithin, hrel₁, hrel₂, hsum_ne] with ε hε h1 h2 hsum
  have hε0 : ε ≠ 0 := hε
  have hdiff_sq : ξ₁ ε ^ 2 - ξ₂ ε ^ 2 = ε * (z₁ - z₂) / (z₁ * z₂) := by
    have ha : ξ₁ ε ^ 2 = 1 - ε / z₁ := by linear_combination -h1
    have hb : ξ₂ ε ^ 2 = 1 - ε / z₂ := by linear_combination -h2
    rw [ha, hb]
    field_simp [hz₁, hz₂]
    ring
  have hsub_xi : ξ₁ ε - ξ₂ ε = (ε * (z₁ - z₂) / (z₁ * z₂)) / (ξ₁ ε + ξ₂ ε) := by
    have hfac : (ξ₁ ε - ξ₂ ε) * (ξ₁ ε + ξ₂ ε) = ξ₁ ε ^ 2 - ξ₂ ε ^ 2 := by ring
    rw [← hdiff_sq, ← hfac, mul_div_cancel_right₀ _ hsum]
  unfold genusZeroPinchBidiff
  rw [h1, h2, hsub_xi]
  field_simp [hε0, hz₁, hz₂, hsum]

/-- **Genus-`0` cross-sheet prime-form asymptotic**: when `ξ₁(ε) → 1` (`1 - ξ₁² = ε / z₁`) and
`ξ₂(ε) → -1` (`1 - ξ₂² = ε / z₂`), the scaled cross-sheet product
`ε² * genusZeroPinchBidiff ε (ξ₁ ε) (ξ₂ ε)` converges to `-16 * z₁² * z₂²`. -/
theorem tendsto_genusZeroPinchBidiff_cross_sheet {z₁ z₂ : ℂ} (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0)
    {ξ₁ ξ₂ : ℂ → ℂ}
    (hrel₁ : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), 1 - ξ₁ ε ^ 2 = ε / z₁)
    (hrel₂ : ∀ᶠ ε in 𝓝[≠] (0 : ℂ), 1 - ξ₂ ε ^ 2 = ε / z₂)
    (hlim₁ : Tendsto ξ₁ (𝓝[≠] (0 : ℂ)) (𝓝 1))
    (hlim₂ : Tendsto ξ₂ (𝓝[≠] (0 : ℂ)) (𝓝 (-1))) :
    Tendsto (fun ε : ℂ ↦ ε ^ 2 * genusZeroPinchBidiff ε (ξ₁ ε) (ξ₂ ε))
      (𝓝[≠] (0 : ℂ)) (𝓝 (-16 * z₁ ^ 2 * z₂ ^ 2)) := by
  have hcomb : Tendsto
      (fun ε : ℂ ↦ 4 * z₁ ^ 2 * z₂ ^ 2 * (ξ₁ ε - ξ₂ ε) ^ 2 * ξ₁ ε * ξ₂ ε)
      (𝓝[≠] (0 : ℂ))
      (𝓝 (4 * z₁ ^ 2 * z₂ ^ 2 * (1 - (-1 : ℂ)) ^ 2 * 1 * (-1))) :=
    (((tendsto_const_nhds.mul ((hlim₁.sub hlim₂).pow 2)).mul hlim₁).mul hlim₂)
  have htarget : 4 * z₁ ^ 2 * z₂ ^ 2 * (1 - (-1 : ℂ)) ^ 2 * 1 * (-1) =
      -16 * z₁ ^ 2 * z₂ ^ 2 := by ring
  rw [htarget] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [self_mem_nhdsWithin, hrel₁, hrel₂] with ε hε h1 h2
  have hε0 : ε ≠ 0 := hε
  unfold genusZeroPinchBidiff
  rw [h1, h2]
  field_simp [hε0, hz₁, hz₂]

/-- **Slit-coordinate canonical bimeromorphic remainder identity and quantitative bound**
(Yamada 1980, Lemma 1): on the positive-branch sheet `1 / 2 ≤ ξ₁.re`, `1 / 2 ≤ ξ₂.re` with
`1 - ξ₁² = ε / z₁` and `1 - ξ₂² = ε / z₂` (`ε ≠ 0`, `z₁ ≠ z₂`) at distance `0 < d ≤ ‖z₁‖, ‖z₂‖`
from the slit origin, the pulled-back genus-`0` canonical bimeromorphic kernel
`1 / genusZeroPinchBidiff ε ξ₁ ξ₂` differs from the unperturbed Cauchy kernel `1 / (z₁ - z₂)²` by
`ε² / (4 ξ₁ ξ₂ (ξ₁ + ξ₂)² z₁² z₂²)`, whose norm is bounded by `‖ε‖² / d⁴`. -/
theorem yamada_slit_bimeromorphic_remainder_bound {ε z₁ z₂ ξ₁ ξ₂ : ℂ} {d : ℝ}
    (hε : ε ≠ 0) (hd : 0 < d) (hz₁ : d ≤ ‖z₁‖) (hz₂ : d ≤ ‖z₂‖) (hne : z₁ ≠ z₂)
    (hre₁ : (1 / 2 : ℝ) ≤ ξ₁.re) (hre₂ : (1 / 2 : ℝ) ≤ ξ₂.re)
    (h1 : 1 - ξ₁ ^ 2 = ε / z₁) (h2 : 1 - ξ₂ ^ 2 = ε / z₂) :
    1 / genusZeroPinchBidiff ε ξ₁ ξ₂ - 1 / (z₁ - z₂) ^ 2 =
        ε ^ 2 / (4 * ξ₁ * ξ₂ * (ξ₁ + ξ₂) ^ 2 * z₁ ^ 2 * z₂ ^ 2) ∧
      ‖1 / genusZeroPinchBidiff ε ξ₁ ξ₂ - 1 / (z₁ - z₂) ^ 2‖ ≤ ‖ε‖ ^ 2 / d ^ 4 := by
  have hz₁0 : z₁ ≠ 0 := norm_pos_iff.mp (hd.trans_le hz₁)
  have hz₂0 : z₂ ≠ 0 := norm_pos_iff.mp (hd.trans_le hz₂)
  have hsub0 : z₁ - z₂ ≠ 0 := sub_ne_zero.mpr hne
  have hn₁ : (1 / 2 : ℝ) ≤ ‖ξ₁‖ := hre₁.trans (Complex.re_le_norm ξ₁)
  have hn₂ : (1 / 2 : ℝ) ≤ ‖ξ₂‖ := hre₂.trans (Complex.re_le_norm ξ₂)
  have hξ₁0 : ξ₁ ≠ 0 := norm_pos_iff.mp (by linarith)
  have hξ₂0 : ξ₂ ≠ 0 := norm_pos_iff.mp (by linarith)
  have hn_sum : (1 : ℝ) ≤ ‖ξ₁ + ξ₂‖ := by
    have hre_sum : (1 : ℝ) ≤ (ξ₁ + ξ₂).re := by simp only [Complex.add_re]; linarith
    exact hre_sum.trans (Complex.re_le_norm (ξ₁ + ξ₂))
  have hsum0 : ξ₁ + ξ₂ ≠ 0 := norm_pos_iff.mp (by linarith)
  have hdiff_sq : ξ₁ ^ 2 - ξ₂ ^ 2 = ε * (z₁ - z₂) / (z₁ * z₂) := by
    have ha : ξ₁ ^ 2 = 1 - ε / z₁ := by linear_combination -h1
    have hb : ξ₂ ^ 2 = 1 - ε / z₂ := by linear_combination -h2
    rw [ha, hb]
    field_simp [hz₁0, hz₂0]
    ring
  have hsub_xi : ξ₁ - ξ₂ = (ε * (z₁ - z₂) / (z₁ * z₂)) / (ξ₁ + ξ₂) := by
    have hfac : (ξ₁ - ξ₂) * (ξ₁ + ξ₂) = ξ₁ ^ 2 - ξ₂ ^ 2 := by ring
    rw [← hdiff_sq, ← hfac, mul_div_cancel_right₀ _ hsum0]
  have hbidiff : genusZeroPinchBidiff ε ξ₁ ξ₂ =
      4 * (z₁ - z₂) ^ 2 * ξ₁ * ξ₂ / (ξ₁ + ξ₂) ^ 2 := by
    unfold genusZeroPinchBidiff
    rw [h1, h2, hsub_xi]
    field_simp [hε, hz₁0, hz₂0, hsum0]
  have h4ne : (4 : ℂ) ≠ 0 := by norm_num
  have hden_ne : 4 * ξ₁ * ξ₂ * (ξ₁ + ξ₂) ^ 2 * z₁ ^ 2 * z₂ ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h4ne hξ₁0) hξ₂0)
      (pow_ne_zero 2 hsum0)) (pow_ne_zero 2 hz₁0)) (pow_ne_zero 2 hz₂0)
  have hid : 1 / genusZeroPinchBidiff ε ξ₁ ξ₂ - 1 / (z₁ - z₂) ^ 2 =
      ε ^ 2 / (4 * ξ₁ * ξ₂ * (ξ₁ + ξ₂) ^ 2 * z₁ ^ 2 * z₂ ^ 2) := by
    have hstep1 : 1 / (4 * (z₁ - z₂) ^ 2 * ξ₁ * ξ₂ / (ξ₁ + ξ₂) ^ 2) - 1 / (z₁ - z₂) ^ 2 =
        (ξ₁ - ξ₂) ^ 2 / (4 * ξ₁ * ξ₂ * (z₁ - z₂) ^ 2) := by
      field_simp [hsub0, hξ₁0, hξ₂0, hsum0]
      ring
    have hstep2 : (ε * (z₁ - z₂) / (z₁ * z₂) / (ξ₁ + ξ₂)) ^ 2 /
        (4 * ξ₁ * ξ₂ * (z₁ - z₂) ^ 2) =
        ε ^ 2 / (4 * ξ₁ * ξ₂ * (ξ₁ + ξ₂) ^ 2 * z₁ ^ 2 * z₂ ^ 2) := by
      rw [eq_div_iff hden_ne]
      have h1' : (ε * (z₁ - z₂) / (z₁ * z₂) / (ξ₁ + ξ₂)) ^ 2 =
          ε ^ 2 * (z₁ - z₂) ^ 2 / (z₁ ^ 2 * z₂ ^ 2 * (ξ₁ + ξ₂) ^ 2) := by
        rw [div_pow, div_pow, mul_pow, mul_pow, div_div]
      rw [h1', div_div, div_mul_eq_mul_div, div_eq_iff
        (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hz₁0) (pow_ne_zero 2 hz₂0))
          (pow_ne_zero 2 hsum0))
          (mul_ne_zero (mul_ne_zero (mul_ne_zero h4ne hξ₁0) hξ₂0) (pow_ne_zero 2 hsub0)))]
      ring
    rw [hbidiff, hstep1, hsub_xi, hstep2]
  refine ⟨hid, ?_⟩
  rw [hid]
  simp only [norm_div, norm_mul, norm_pow, Complex.norm_ofNat]
  have h4xi : (1 : ℝ) ≤ 4 * ‖ξ₁‖ * ‖ξ₂‖ * ‖ξ₁ + ξ₂‖ ^ 2 := by
    have hxi12 : (1 : ℝ) ≤ 4 * ‖ξ₁‖ * ‖ξ₂‖ := by nlinarith
    have hsum_sq : (1 : ℝ) ≤ ‖ξ₁ + ξ₂‖ ^ 2 := by nlinarith
    nlinarith
  have hz12_sq : d ^ 4 ≤ ‖z₁‖ ^ 2 * ‖z₂‖ ^ 2 := by
    calc d ^ 4 = d ^ 2 * d ^ 2 := by ring
      _ ≤ ‖z₁‖ ^ 2 * ‖z₂‖ ^ 2 :=
        mul_le_mul (pow_le_pow_left₀ hd.le hz₁ 2) (pow_le_pow_left₀ hd.le hz₂ 2)
          (sq_nonneg d) (sq_nonneg ‖z₁‖)
  have hden_ge : d ^ 4 ≤ 4 * ‖ξ₁‖ * ‖ξ₂‖ * ‖ξ₁ + ξ₂‖ ^ 2 * ‖z₁‖ ^ 2 * ‖z₂‖ ^ 2 := by
    calc d ^ 4 = 1 * d ^ 4 := (one_mul _).symm
      _ ≤ (4 * ‖ξ₁‖ * ‖ξ₂‖ * ‖ξ₁ + ξ₂‖ ^ 2) * (‖z₁‖ ^ 2 * ‖z₂‖ ^ 2) :=
        mul_le_mul h4xi hz12_sq (by positivity) (by positivity)
      _ = 4 * ‖ξ₁‖ * ‖ξ₂‖ * ‖ξ₁ + ξ₂‖ ^ 2 * ‖z₁‖ ^ 2 * ‖z₂‖ ^ 2 := by ring
  exact div_le_div_of_nonneg_left (sq_nonneg ‖ε‖) (pow_pos hd 4) hden_ge

/-! ### Slit-Glued Degenerating Conical Families -/

/-- A **slit-glued degenerating family** `X(ε)` (`ε ∈ (0, epsMax)`) obtained by cutting two closed
connected Riemann surfaces `(X₁, g₁)` and `(X₂, g₂)` along Euclidean segments `[0, ε]` at smooth
points `P₁ ∉ g₁.coneSet`, `P₂ ∉ g₂.coneSet` where `g₁, g₂` are locally flat, and cross-gluing
the slit complements into a closed connected Riemann surface `surf ε` of area `g₁.area + g₂.area`
with two additional conical points `pinchQ ε`, `pinchQ' ε` of angle `4π` at distance `ε`. -/
structure SlitPinchedFamily
    {X₁ : Type u₁} {X₂ : Type u₂}
    [TopologicalSpace X₁] [T2Space X₁] [SecondCountableTopology X₁]
    [CompactSpace X₁] [ConnectedSpace X₁] [ChartedSpace ℂ X₁] [IsManifold 𝓘(ℂ) 1 X₁]
    [TopologicalSpace X₂] [T2Space X₂] [SecondCountableTopology X₂]
    [CompactSpace X₂] [ConnectedSpace X₂] [ChartedSpace ℂ X₂] [IsManifold 𝓘(ℂ) 1 X₂]
    (g₁ : ConicalConformalMetric X₁) (g₂ : ConicalConformalMetric X₂)
    (P₁ : X₁) (P₂ : X₂) where
  /-- Smooth-conical regularity of `g₁`. -/
  hsmooth₁ : g₁.IsSmoothConicalMetric
  /-- Smooth-conical regularity of `g₂`. -/
  hsmooth₂ : g₂.IsSmoothConicalMetric
  /-- Flatness of `g₁` near its conical singularities. -/
  hflat₁ : g₁.IsFlatNearCones
  /-- Flatness of `g₂` near its conical singularities. -/
  hflat₂ : g₂.IsFlatNearCones
  /-- Positive upper threshold `epsMax > 0` for the slit length `ε ∈ (0, epsMax)`. -/
  epsMax : ℝ
  /-- Positivity of `epsMax`. -/
  epsMax_pos : 0 < epsMax
  /-- Cross-glued closed Riemann surface `X(ε)` for `ε ∈ (0, epsMax)`. -/
  surf : Set.Ioo (0 : ℝ) epsMax → Type v
  /-- Topology on `surf ε`. -/
  instTop : ∀ ε, TopologicalSpace (surf ε)
  /-- Hausdorffness of `surf ε`. -/
  instT2 : ∀ ε, @T2Space (surf ε) (instTop ε)
  /-- Second countability of `surf ε`. -/
  instSecondCountable : ∀ ε, @SecondCountableTopology (surf ε) (instTop ε)
  /-- Compactness of `surf ε`. -/
  instCompact : ∀ ε, @CompactSpace (surf ε) (instTop ε)
  /-- Connectedness of `surf ε`. -/
  instConnected : ∀ ε, @ConnectedSpace (surf ε) (instTop ε)
  /-- Complex coordinate atlas on `surf ε`. -/
  instCharted : ∀ ε, @ChartedSpace ℂ _ (surf ε) (instTop ε)
  /-- Complex `1`-manifold structure on `surf ε`. -/
  instManifold : ∀ ε,
    let _ := instTop ε; let _ := instCharted ε
    IsManifold 𝓘(ℂ) 1 (surf ε)
  /-- Glued conical metric `𝔗(ε)` on `surf ε`. -/
  metric : ∀ ε,
    let _ := instTop ε; let _ := instCharted ε; have _ := instManifold ε
    ConicalConformalMetric (surf ε)
  /-- Area additivity `A(ε) = A₁ + A₂`, smooth-conical regularity, and flatness near cones for
  `ε ∈ (0, epsMax)`. -/
  metric_props : ∀ ε,
    let _ := instTop ε; let _ := instCharted ε; have _ := instManifold ε
    (metric ε).area = g₁.area + g₂.area ∧
      (metric ε).IsSmoothConicalMetric ∧
      (metric ε).IsFlatNearCones
  /-- First `4π` conical point `Q(ε)` created at the slit endpoints `z_± = 0`. -/
  pinchQ : ∀ ε, surf ε
  /-- Second `4π` conical point `Q'(ε)` created at the slit endpoints `z_± = ε`. -/
  pinchQ' : ∀ ε, surf ε
  /-- Cone angles `4π` (`coneOrder = 1`) and exact slit separation `d(Q(ε), Q'(ε)) = ε`. -/
  pinch_cones : ∀ ε,
    let _ := instTop ε; let _ := instCharted ε; have _ := instManifold ε
    pinchQ ε ∈ (metric ε).coneSet ∧ pinchQ' ε ∈ (metric ε).coneSet ∧
      (metric ε).coneAngle (pinchQ ε) = 4 * Real.pi ∧
      (metric ε).coneAngle (pinchQ' ε) = 4 * Real.pi ∧
      (metric ε).geodesicDist (pinchQ ε) (pinchQ' ε) = ε.1
  /-- Sheet inclusion from `X₁` into `surf ε` (isometric outside the `[0, ε]` slit). -/
  embedPlus : ∀ ε, X₁ → surf ε
  /-- Sheet inclusion from `X₂` into `surf ε` (isometric outside the `[0, ε]` slit). -/
  embedMinus : ∀ ε, X₂ → surf ε
  /-- Points of `X_± \ ({P_±} ∪ coneSet)` map outside `(metric ε).coneSet` for small `ε > 0`. -/
  embed_not_mem_coneSet :
    (∀ x ∈ (g₁.coneSet : Set X₁)ᶜ, x ≠ P₁ →
      ∀ᶠ ε : Set.Ioo (0 : ℝ) epsMax in comap Subtype.val (𝓝[>] (0 : ℝ)),
        let _ := instTop ε; let _ := instCharted ε; have _ := instManifold ε
        embedPlus ε x ∉ (metric ε).coneSet) ∧
    (∀ y ∈ (g₂.coneSet : Set X₂)ᶜ, y ≠ P₂ →
      ∀ᶠ ε : Set.Ioo (0 : ℝ) epsMax in comap Subtype.val (𝓝[>] (0 : ℝ)),
        let _ := instTop ε; let _ := instCharted ε; have _ := instManifold ε
        embedMinus ε y ∉ (metric ε).coneSet)
  /-- Continuity, injectivity, and sheet-image disjointness of `embedPlus ε` and `embedMinus ε`
  outside the `ε`-balls around `P₁` and `P₂`. -/
  embed_injOn_and_disjoint : ∀ ε,
    let _ := instTop ε
    ContinuousOn (embedPlus ε) {x : X₁ | ε.1 < g₁.geodesicDist x P₁} ∧
      ContinuousOn (embedMinus ε) {y : X₂ | ε.1 < g₂.geodesicDist y P₂} ∧
      Set.InjOn (embedPlus ε) {x : X₁ | ε.1 < g₁.geodesicDist x P₁} ∧
      Set.InjOn (embedMinus ε) {y : X₂ | ε.1 < g₂.geodesicDist y P₂} ∧
      Disjoint (embedPlus ε '' {x : X₁ | ε.1 < g₁.geodesicDist x P₁})
        (embedMinus ε '' {y : X₂ | ε.1 < g₂.geodesicDist y P₂})
  /-- Local isometric preservation of `geodesicDist` by `embedPlus` and `embedMinus` away from
  the slit basepoints `P₁, P₂` for sufficiently small `ε > 0`. -/
  embed_local_isometry :
    (∀ x : X₁, x ≠ P₁ → ∀ᶠ x' in 𝓝 x,
      ∀ᶠ ε : Set.Ioo (0 : ℝ) epsMax in comap Subtype.val (𝓝[>] (0 : ℝ)),
        let _ := instTop ε; let _ := instCharted ε; have _ := instManifold ε
        (metric ε).geodesicDist (embedPlus ε x') (embedPlus ε x) = g₁.geodesicDist x' x) ∧
    (∀ y : X₂, y ≠ P₂ → ∀ᶠ y' in 𝓝 y,
      ∀ᶠ ε : Set.Ioo (0 : ℝ) epsMax in comap Subtype.val (𝓝[>] (0 : ℝ)),
        let _ := instTop ε; let _ := instCharted ε; have _ := instManifold ε
        (metric ε).geodesicDist (embedMinus ε y') (embedMinus ε y) = g₂.geodesicDist y' y)
  /-- Uniform flat-disk radius around `P₁` on `X₁` for the slit gluing charts. -/
  slitRadiusPlus : ℝ
  /-- Uniform flat-disk radius around `P₂` on `X₂` for the slit gluing charts. -/
  slitRadiusMinus : ℝ
  /-- Strict positivity of `slitRadiusPlus`. -/
  slitRadiusPlus_pos : 0 < slitRadiusPlus
  /-- Strict positivity of `slitRadiusMinus`. -/
  slitRadiusMinus_pos : 0 < slitRadiusMinus
  /-- The slit-length threshold stays strictly below half the common flat-disk radius. -/
  epsMax_lt_slitRadius : epsMax < min slitRadiusPlus slitRadiusMinus / 2
  /-- Flat holomorphic coordinate chart on `X₁` centered at `P₁`. -/
  chartPlus : OpenPartialHomeomorph X₁ ℂ
  /-- Admissibility, centering, cone-disjointness, and Euclidean flatness (`ρ = 1`) of
  `chartPlus` on `Metric.ball 0 slitRadiusPlus`. -/
  chartPlus_spec :
    chartPlus ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 X₁ ∧
    P₁ ∈ chartPlus.source ∧
    chartPlus P₁ = 0 ∧
    chartPlus.target = Metric.ball 0 slitRadiusPlus ∧
    (∀ q ∈ chartPlus.source, q ∉ g₁.coneSet) ∧
    (∀ z ∈ Metric.ball 0 slitRadiusPlus, g₁.chartRho chartPlus z = 1)
  /-- Flat holomorphic coordinate chart on `X₂` centered at `P₂`. -/
  chartMinus : OpenPartialHomeomorph X₂ ℂ
  /-- Admissibility, centering, cone-disjointness, and Euclidean flatness (`ρ = 1`) of
  `chartMinus` on `Metric.ball 0 slitRadiusMinus`. -/
  chartMinus_spec :
    chartMinus ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 X₂ ∧
    P₂ ∈ chartMinus.source ∧
    chartMinus P₂ = 0 ∧
    chartMinus.target = Metric.ball 0 slitRadiusMinus ∧
    (∀ q ∈ chartMinus.source, q ∉ g₂.coneSet) ∧
    (∀ z ∈ Metric.ball 0 slitRadiusMinus, g₂.chartRho chartMinus z = 1)
  /-- Global annular pinching chart `ζ` covering the entire cross-glued flat `ε`-collar
  (including both `4π` cone points `pinchQ ε` at `ζ = 1` and `pinchQ' ε` at `ζ = -1` and the
  entire glued slit `‖ζ‖ = 1`). -/
  pinchZetaChart : ∀ ε, let _ := instTop ε; OpenPartialHomeomorph (surf ε) ℂ
  /-- Exact holomorphic collar structure, flat collar conformal factor
  `ρ_ζ = 4 ‖ζ‖² / (ε ‖1 - ζ²‖)`, and explicit `pinchZOfXi` / `pinchZetaOfXi` slit-gluing
  compatibility on both sheets. -/
  pinchZetaChart_spec : ∀ ε,
    let _ := instTop ε; let _ := instCharted ε; have _ := instManifold ε
    pinchZetaChart ε ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 (surf ε) ∧
      (pinchZetaChart ε).target =
        {ζ : ℂ | ζ ≠ 0 ∧ ‖pinchZOfZeta (ε.1 : ℂ) ζ‖ < min slitRadiusPlus slitRadiusMinus} ∧
      pinchQ ε ∈ (pinchZetaChart ε).source ∧ pinchZetaChart ε (pinchQ ε) = 1 ∧
      pinchQ' ε ∈ (pinchZetaChart ε).source ∧ pinchZetaChart ε (pinchQ' ε) = -1 ∧
      (∀ p ∈ (pinchZetaChart ε).source,
        p ∈ (metric ε).coneSet ↔ p = pinchQ ε ∨ p = pinchQ' ε) ∧
      (∀ ζ ∈ (pinchZetaChart ε).target, ζ ≠ 1 → ζ ≠ -1 →
        (metric ε).chartRho (pinchZetaChart ε) ζ =
          4 * ‖ζ‖ ^ 2 / (ε.1 * ‖1 - ζ ^ 2‖)) ∧
      (∀ ξ : ℂ, 0 < ξ.re → ξ ≠ 1 →
        ‖pinchZOfXi (ε.1 : ℂ) ξ‖ < min slitRadiusPlus slitRadiusMinus →
        (pinchZetaChart ε).symm (pinchZetaOfXi ξ) =
          embedPlus ε (chartPlus.symm (pinchZOfXi (ε.1 : ℂ) ξ))) ∧
      (∀ ξ : ℂ, ξ.re < 0 → ξ ≠ -1 →
        ‖pinchZOfXi (ε.1 : ℂ) ξ‖ < min slitRadiusPlus slitRadiusMinus →
        (pinchZetaChart ε).symm (pinchZetaOfXi ξ) =
          embedMinus ε (chartMinus.symm (pinchZOfXi (ε.1 : ℂ) ξ)))
  /-- Holomorphic isometric embedding of the slit complements `(slitSegment chartPlus/Minus ε.1)ᶜ`
  onto disjoint open subsets of `surf ε`. -/
  embed_holomorphic_isometry : ∀ ε,
    let _ := instTop ε; let _ := instCharted ε; have _ := instManifold ε
    Set.InjOn (embedPlus ε) (slitSegment chartPlus ε.1)ᶜ ∧
      Set.InjOn (embedMinus ε) (slitSegment chartMinus ε.1)ᶜ ∧
      IsOpen (embedPlus ε '' (slitSegment chartPlus ε.1)ᶜ) ∧
      IsOpen (embedMinus ε '' (slitSegment chartMinus ε.1)ᶜ) ∧
      Disjoint (embedPlus ε '' (slitSegment chartPlus ε.1)ᶜ)
        (embedMinus ε '' (slitSegment chartMinus ε.1)ᶜ) ∧
      (∀ e₁ ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 X₁,
        ∀ e ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 (surf ε),
        ∀ x ∈ e₁.source \ slitSegment chartPlus ε.1, embedPlus ε x ∈ e.source →
          DifferentiableAt ℂ (e ∘ embedPlus ε ∘ e₁.symm) (e₁ x) ∧
          deriv (e ∘ embedPlus ε ∘ e₁.symm) (e₁ x) ≠ 0 ∧
          (x ∉ g₁.coneSet →
            (metric ε).chartRho e (e (embedPlus ε x)) =
              ‖deriv (e ∘ embedPlus ε ∘ e₁.symm) (e₁ x)‖ * g₁.chartRho e₁ (e₁ x))) ∧
      (∀ e₂ ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 X₂,
        ∀ e ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 (surf ε),
        ∀ y ∈ e₂.source \ slitSegment chartMinus ε.1, embedMinus ε y ∈ e.source →
          DifferentiableAt ℂ (e ∘ embedMinus ε ∘ e₂.symm) (e₂ y) ∧
          deriv (e ∘ embedMinus ε ∘ e₂.symm) (e₂ y) ≠ 0 ∧
          (y ∉ g₂.coneSet →
            (metric ε).chartRho e (e (embedMinus ε y)) =
              ‖deriv (e ∘ embedMinus ε ∘ e₂.symm) (e₂ y)‖ * g₂.chartRho e₂ (e₂ y))) ∧
      (∀ x ∈ g₁.coneSet, (metric ε).coneAngle (embedPlus ε x) = g₁.coneAngle x) ∧
      (∀ y ∈ g₂.coneSet, (metric ε).coneAngle (embedMinus ε y) = g₂.coneAngle y)
  /-- Global covering of `surf ε` by the two slit complements and the glued collar, and exact
  conical-locus decomposition `(metric ε).coneSet = Σ_+ ⊔ Σ_- ⊔ {Q(ε), Q'(ε)}`. -/
  surf_cover_and_coneSet : ∀ ε,
    let _ := instTop ε; let _ := instCharted ε; have _ := instManifold ε
    (embedPlus ε '' (slitSegment chartPlus ε.1)ᶜ) ∪
        (embedMinus ε '' (slitSegment chartMinus ε.1)ᶜ) ∪
        (pinchZetaChart ε).source = Set.univ ∧
      (by
        classical
        exact (metric ε).coneSet =
          g₁.coneSet.image (embedPlus ε) ∪ g₂.coneSet.image (embedMinus ε) ∪
            {pinchQ ε, pinchQ' ε})

namespace SlitPinchedFamily

section Geometric

variable {X₁ : Type u₁} {X₂ : Type u₂}
  [TopologicalSpace X₁] [T2Space X₁] [SecondCountableTopology X₁]
  [CompactSpace X₁] [ConnectedSpace X₁] [ChartedSpace ℂ X₁] [IsManifold 𝓘(ℂ) 1 X₁]
  [TopologicalSpace X₂] [T2Space X₂] [SecondCountableTopology X₂]
  [CompactSpace X₂] [ConnectedSpace X₂] [ChartedSpace ℂ X₂] [IsManifold 𝓘(ℂ) 1 X₂]
  {g₁ : ConicalConformalMetric X₁} {g₂ : ConicalConformalMetric X₂}
  {P₁ : X₁} {P₂ : X₂}

private lemma planarLaplacian_re_eq_zero_of_harmonicAt {f : ℂ → ℝ} {w : ℂ}
    (hf : InnerProductSpace.HarmonicAt f w) :
    (planarLaplacian (fun z : ℂ ↦ (f z : ℂ)) w).re = 0 := by
  have hcd : ContDiffAt ℝ 2 f w := hf.1
  have hdiff_fd : DifferentiableAt ℝ (fderiv ℝ f) w :=
    (hcd.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt one_ne_zero
  have hlap : Laplacian.laplacian f w = 0 := hf.2.self_of_nhds
  rw [TauCeti.laplacian_eq_fderiv_fderiv_apply_one_add_fderiv_fderiv_apply_I hdiff_fd] at hlap
  have hdir : ∀ v : ℂ, (fderiv ℝ (fun z ↦ fderiv ℝ (fun ζ : ℂ ↦ (f ζ : ℂ)) z v) w v).re =
      fderiv ℝ (fun z ↦ fderiv ℝ f z v) w v := fun v ↦ by
    let g : ℂ → ℝ := fun z ↦ fderiv ℝ f z v
    have hcd_ev : ∀ᶠ z in 𝓝 w, ContDiffAt ℝ 2 f z := hcd.eventually (by decide)
    have hev : (fun z ↦ fderiv ℝ (fun ζ : ℂ ↦ (f ζ : ℂ)) z v) =ᶠ[𝓝 w] fun z ↦ (g z : ℂ) := by
      filter_upwards [hcd_ev] with z hz
      rw [show (fun ζ : ℂ ↦ (f ζ : ℂ)) = Complex.ofRealCLM ∘ f from rfl,
        (Complex.ofRealCLM.hasFDerivAt.comp z
          (hz.differentiableAt two_ne_zero).hasFDerivAt).fderiv]; rfl
    have hg : DifferentiableAt ℝ g w :=
      (ContinuousLinearMap.apply ℝ ℝ v).differentiableAt.comp w hdiff_fd
    rw [hev.fderiv_eq, show (fun z ↦ (g z : ℂ)) = Complex.ofRealCLM ∘ g from rfl,
      (Complex.ofRealCLM.hasFDerivAt.comp w hg.hasFDerivAt).fderiv]; rfl
  rw [planarLaplacian_def, Complex.neg_re, Complex.add_re, hdir 1, hdir Complex.I, hlap, neg_zero]

/-- **Annular collar membership for `pinchZetaOfXi`**: whenever `ξ ≠ ±1` and
`‖pinchZOfXi ε ξ‖ < min F.slitRadiusPlus F.slitRadiusMinus`, `pinchZetaOfXi ξ` lies in the
target of the global annular collar chart `F.pinchZetaChart ε`. -/
theorem pinchZetaOfXi_mem_target
    (F : SlitPinchedFamily.{u₁, u₂, v} g₁ g₂ P₁ P₂) (ε : Set.Ioo (0 : ℝ) F.epsMax)
    {ξ : ℂ} (hξ₁ : ξ ≠ 1) (hξ₂ : ξ ≠ -1)
    (hnorm : ‖pinchZOfXi (ε.1 : ℂ) ξ‖ < min F.slitRadiusPlus F.slitRadiusMinus) :
    let _ := F.instTop ε
    pinchZetaOfXi ξ ∈ (F.pinchZetaChart ε).target := by
  let _ := F.instTop ε; let _ := F.instCharted ε; have _ := F.instManifold ε
  obtain ⟨-, htgt, -, -, -, -, -, -, -, -⟩ := F.pinchZetaChart_spec ε
  rw [htgt]
  refine ⟨div_ne_zero (sub_ne_zero.mpr hξ₁) (fun h ↦ hξ₂ (by linear_combination h)), ?_⟩
  simpa only [pinchZOfZeta_pinchZetaOfXi (ε.1 : ℂ) hξ₁ hξ₂] using hnorm

/-- **Inner collar coverage on `‖ξ‖ < 1 / 2`**: every `ξ` in the inner disk `‖ξ‖ < 1 / 2`
automatically maps via `pinchZetaOfXi` into `(F.pinchZetaChart ε).target`. -/
theorem pinchZetaOfXi_mem_target_of_norm_lt_half
    (F : SlitPinchedFamily.{u₁, u₂, v} g₁ g₂ P₁ P₂) (ε : Set.Ioo (0 : ℝ) F.epsMax)
    {ξ : ℂ} (hξ : ‖ξ‖ < 1 / 2) :
    let _ := F.instTop ε
    pinchZetaOfXi ξ ∈ (F.pinchZetaChart ε).target := by
  have hξ₁ : ξ ≠ 1 := fun h ↦ by linarith [show (1 : ℝ) = ‖(1 : ℂ)‖ by simp, h ▸ hξ]
  have hξ₂ : ξ ≠ -1 := fun h ↦ by linarith [show (1 : ℝ) = ‖(-1 : ℂ)‖ by simp, h ▸ hξ]
  have hsq : ‖ξ ^ 2‖ < 1 / 4 := by
    rw [norm_pow]
    nlinarith [norm_nonneg ξ]
  have hden : (3 / 4 : ℝ) < ‖1 - ξ ^ 2‖ := by
    have htri := norm_sub_norm_le (1 : ℂ) (ξ ^ 2)
    rw [norm_one] at htri
    linarith
  have hnorm : ‖pinchZOfXi (ε.1 : ℂ) ξ‖ < min F.slitRadiusPlus F.slitRadiusMinus := by
    rw [pinchZOfXi_apply, norm_div, Complex.norm_real, Real.norm_of_nonneg ε.2.1.le]
    have hlt1 : ε.1 / ‖1 - ξ ^ 2‖ < ε.1 / (3 / 4) :=
      div_lt_div_of_pos_left ε.2.1 (by norm_num) hden
    have hlt2 : ε.1 / (3 / 4) < min F.slitRadiusPlus F.slitRadiusMinus := by
      have hmin_pos : 0 < min F.slitRadiusPlus F.slitRadiusMinus :=
        lt_min F.slitRadiusPlus_pos F.slitRadiusMinus_pos
      linarith [ε.2.2, F.epsMax_lt_slitRadius]
    exact hlt1.trans hlt2
  exact F.pinchZetaOfXi_mem_target ε hξ₁ hξ₂ hnorm

/-- **Derivative-norm form of the collar conformal factor**: on
`(F.pinchZetaChart ε).target \ {1, -1}`, the collar conformal factor equals
`‖deriv (pinchZOfZeta ε) ζ‖⁻¹`. -/
theorem chartRho_pinchZetaChart_eq_inv_norm_deriv
    (F : SlitPinchedFamily.{u₁, u₂, v} g₁ g₂ P₁ P₂) (ε : Set.Ioo (0 : ℝ) F.epsMax)
    {ζ : ℂ} (hζ : let _ := F.instTop ε; ζ ∈ (F.pinchZetaChart ε).target)
    (h1 : ζ ≠ 1) (hneg1 : ζ ≠ -1) :
    let _ := F.instTop ε; let _ := F.instCharted ε; have _ := F.instManifold ε
    (F.metric ε).chartRho (F.pinchZetaChart ε) ζ =
      ‖deriv (pinchZOfZeta (ε.1 : ℂ)) ζ‖⁻¹ := by
  let _ := F.instTop ε; let _ := F.instCharted ε; have _ := F.instManifold ε
  obtain ⟨-, htgt, -, -, -, -, -, hrho, -, -⟩ := F.pinchZetaChart_spec ε
  have hζ0 : ζ ≠ 0 := (htgt ▸ hζ).1
  rw [hrho ζ hζ h1 hneg1, deriv_pinchZOfZeta (ε.1 : ℂ) hζ0, norm_div, norm_mul, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg ε.2.1.le, Complex.norm_ofNat, norm_pow, inv_div]

/-- **Derived collar flatness of a `SlitPinchedFamily`**: for every `ε ∈ (0, F.epsMax)`, the
glued metric `F.metric ε` has zero Gaussian curvature throughout the annular collar chart
`(F.pinchZetaChart ε).source`, derived from the collar conformal factor via harmonicity of
`log ‖· - a‖` and Liouville's curvature formula. -/
theorem gaussianCurvature_eq_zero_of_mem_pinchZetaChart
    (F : SlitPinchedFamily.{u₁, u₂, v} g₁ g₂ P₁ P₂) (ε : Set.Ioo (0 : ℝ) F.epsMax)
    {p : F.surf ε} (hp : let _ := F.instTop ε; p ∈ (F.pinchZetaChart ε).source) :
    let _ := F.instTop ε; let _ := F.instCharted ε; have _ := F.instManifold ε
    (F.metric ε).gaussianCurvature p = 0 := by
  let _ := F.instTop ε; let _ := F.instCharted ε; have _ := F.instManifold ε
  by_cases hp_cone : p ∈ (F.metric ε).coneSet
  · exact (F.metric ε).gaussianCurvature_eq_zero_of_mem p hp_cone
  · obtain ⟨hchart, htgt, -, hQ, -, hQ', hcones, hrho, -, -⟩ := F.pinchZetaChart_spec ε
    let ζ : ℂ := F.pinchZetaChart ε p
    have hζ_tgt : ζ ∈ (F.pinchZetaChart ε).target := (F.pinchZetaChart ε).map_source hp
    have hζ0 : ζ ≠ 0 := (htgt ▸ hζ_tgt).1
    have hp_not_Q : p ≠ F.pinchQ ε := fun h ↦ hp_cone ((hcones p hp).2 (Or.inl h))
    have hp_not_Q' : p ≠ F.pinchQ' ε := fun h ↦ hp_cone ((hcones p hp).2 (Or.inr h))
    have hζ1 : ζ ≠ 1 := fun h ↦
      hp_not_Q ((F.pinchZetaChart ε).injOn hp (F.pinchZetaChart_spec ε).2.2.1 (h.trans hQ.symm))
    have hζneg1 : ζ ≠ -1 := fun h ↦
      hp_not_Q' ((F.pinchZetaChart ε).injOn hp (F.pinchZetaChart_spec ε).2.2.2.2.1
        (h.trans hQ'.symm))
    let f : ℂ → ℝ := fun w ↦
      Real.log (4 / ε.1) + 2 * Real.log ‖w - 0‖ - Real.log ‖w - 1‖ - Real.log ‖w - (-1)‖
    have hopen : IsOpen ((F.pinchZetaChart ε).target ∩ {0}ᶜ ∩ {1}ᶜ ∩ {-1}ᶜ) :=
      (((F.pinchZetaChart ε).open_target.inter isOpen_ne).inter isOpen_ne).inter isOpen_ne
    have hmem : ζ ∈ (F.pinchZetaChart ε).target ∩ {0}ᶜ ∩ {1}ᶜ ∩ {-1}ᶜ :=
      ⟨⟨⟨hζ_tgt, hζ0⟩, hζ1⟩, hζneg1⟩
    have hev : (fun w : ℂ ↦ (Real.log ((F.metric ε).chartRho (F.pinchZetaChart ε) w) : ℂ)) =ᶠ[𝓝 ζ]
        fun w : ℂ ↦ (f w : ℂ) := by
      filter_upwards [hopen.mem_nhds hmem] with w hw
      have hw_tgt : w ∈ (F.pinchZetaChart ε).target := hw.1.1.1
      have hw0 : w ≠ 0 := hw.1.1.2
      have hw1 : w ≠ 1 := hw.1.2
      have hwneg1 : w ≠ -1 := hw.2
      rw [hrho w hw_tgt hw1 hwneg1]
      have h1w : ‖1 - w ^ 2‖ = ‖w - 1‖ * ‖w - (-1)‖ := by
        rw [show (1 - w ^ 2 : ℂ) = (1 - w) * (1 + w) by ring, norm_mul, norm_sub_rev 1 w,
          sub_neg_eq_add, add_comm w 1]
      have hnw0 : ‖w - 0‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hw0)
      have hnw1 : ‖w - 1‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hw1)
      have hnwneg1 : ‖w - (-1)‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hwneg1)
      have hval : 4 * ‖w‖ ^ 2 / (ε.1 * ‖1 - w ^ 2‖) =
          (4 / ε.1) * ‖w - 0‖ ^ 2 / (‖w - 1‖ * ‖w - (-1)‖) := by
        rw [h1w, sub_zero]
        ring
      have hlog : Real.log ((4 / ε.1) * ‖w - 0‖ ^ 2 / (‖w - 1‖ * ‖w - (-1)‖)) = f w := by
        have h4e : 0 < 4 / ε.1 := div_pos (by norm_num) ε.2.1
        rw [Real.log_div (mul_pos h4e (sq_pos_of_ne_zero hnw0)).ne'
            (mul_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hw1))
              (norm_pos_iff.mpr (sub_ne_zero.mpr hwneg1))).ne',
          Real.log_mul h4e.ne' (sq_pos_of_ne_zero hnw0).ne',
          Real.log_pow, Nat.cast_ofNat,
          Real.log_mul hnw1 hnwneg1]
        dsimp only [f]
        ring
      rw [hval, hlog]
    have hlog_harm : ∀ a : ℂ, ζ ≠ a →
        InnerProductSpace.HarmonicAt (fun w : ℂ ↦ Real.log ‖w - a‖) ζ := fun a ha ↦
      TauCeti.harmonicOnNhd_log_norm_sub_of_finrank_eq_two Complex.finrank_real_complex a ζ ha
    have hf_harm : InnerProductSpace.HarmonicAt f ζ :=
      (((InnerProductSpace.harmonicAt_const (Real.log (4 / ε.1))).add
        ((hlog_harm 0 hζ0).const_smul (c := 2))).sub
        (hlog_harm 1 hζ1)).sub (hlog_harm (-1) hζneg1)
    rw [(F.metric ε).gaussianCurvature_chart_eq (F.pinchZetaChart ε) hchart p hp hp_cone,
      planarLaplacian_congr_nhds hev, planarLaplacian_re_eq_zero_of_harmonicAt hf_harm, mul_zero]

/-- **Local flatness near `P₁`**: every `SlitPinchedFamily` forces `g₁.gaussianCurvature = 0` in
a neighborhood of `P₁`. -/
theorem flat_near_P₁
    (F : SlitPinchedFamily.{u₁, u₂, v} g₁ g₂ P₁ P₂) :
    ∀ᶠ x in 𝓝 P₁, g₁.gaussianCurvature x = 0 := by
  obtain ⟨hchart, hP₁, -, htgt, hdisj, hrho⟩ := F.chartPlus_spec
  filter_upwards [F.chartPlus.open_source.mem_nhds hP₁] with x hx
  have hxC : x ∉ g₁.coneSet := hdisj x hx
  have hmem : F.chartPlus x ∈ Metric.ball (0 : ℂ) F.slitRadiusPlus :=
    htgt ▸ F.chartPlus.map_source hx
  have hev : (fun w : ℂ ↦ (Real.log (g₁.chartRho F.chartPlus w) : ℂ)) =ᶠ[𝓝 (F.chartPlus x)]
      fun _ ↦ (0 : ℂ) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hmem] with w hw
    simp [hrho w hw]
  rw [g₁.gaussianCurvature_chart_eq F.chartPlus hchart x hx hxC,
    planarLaplacian_congr_nhds hev, planarLaplacian_const]
  simp

/-- **Local flatness near `P₂`**: every `SlitPinchedFamily` forces `g₂.gaussianCurvature = 0` in
a neighborhood of `P₂`. -/
theorem flat_near_P₂
    (F : SlitPinchedFamily.{u₁, u₂, v} g₁ g₂ P₁ P₂) :
    ∀ᶠ y in 𝓝 P₂, g₂.gaussianCurvature y = 0 := by
  obtain ⟨hchart, hP₂, -, htgt, hdisj, hrho⟩ := F.chartMinus_spec
  filter_upwards [F.chartMinus.open_source.mem_nhds hP₂] with y hy
  have hyC : y ∉ g₂.coneSet := hdisj y hy
  have hmem : F.chartMinus y ∈ Metric.ball (0 : ℂ) F.slitRadiusMinus :=
    htgt ▸ F.chartMinus.map_source hy
  have hev : (fun w : ℂ ↦ (Real.log (g₂.chartRho F.chartMinus w) : ℂ)) =ᶠ[𝓝 (F.chartMinus y)]
      fun _ ↦ (0 : ℂ) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hmem] with w hw
    simp [hrho w hw]
  rw [g₂.gaussianCurvature_chart_eq F.chartMinus hchart y hy hyC,
    planarLaplacian_congr_nhds hev, planarLaplacian_const]
  simp

/-- **Hypothesis-sharpness obstruction for local flatness at `P₁`**: if
`g₁.gaussianCurvature P₁ ≠ 0`, no `SlitPinchedFamily g₁ g₂ P₁ P₂` exists. -/
theorem isEmpty_of_gaussianCurvature_ne_zero_left (hK : g₁.gaussianCurvature P₁ ≠ 0) :
    IsEmpty (SlitPinchedFamily.{u₁, u₂, v} g₁ g₂ P₁ P₂) :=
  ⟨fun F ↦ hK F.flat_near_P₁.self_of_nhds⟩

/-- **Hypothesis-sharpness obstruction for local flatness at `P₂`**: if
`g₂.gaussianCurvature P₂ ≠ 0`, no `SlitPinchedFamily g₁ g₂ P₁ P₂` exists. -/
theorem isEmpty_of_gaussianCurvature_ne_zero_right (hK : g₂.gaussianCurvature P₂ ≠ 0) :
    IsEmpty (SlitPinchedFamily.{u₁, u₂, v} g₁ g₂ P₁ P₂) :=
  ⟨fun F ↦ hK F.flat_near_P₂.self_of_nhds⟩

end Geometric

section MarkingInvariance

variable {X₁ X₂ : Type}
  [TopologicalSpace X₁] [T2Space X₁] [SecondCountableTopology X₁]
  [CompactSpace X₁] [ConnectedSpace X₁] [ChartedSpace ℂ X₁] [IsManifold 𝓘(ℂ) 1 X₁]
  [TopologicalSpace X₂] [T2Space X₂] [SecondCountableTopology X₂]
  [CompactSpace X₂] [ConnectedSpace X₂] [ChartedSpace ℂ X₂] [IsManifold 𝓘(ℂ) 1 X₂]

/-- **Marking invariance of off-pinch same-sheet Verlinde potential limits on `X₁`**: for any
`F : SlitPinchedFamily.{0, 0, 0} g₁ g₂ P₁ P₂` and markings `M₁, M₁' : MarkedRiemannSurface X₁`,
if `(marking ε).verlindePhi (F.metric ε)` pulled back along `F.embedPlus ε` converges to
`M₁.verlindePhi g₁ x₁ x₂` as `ε → 0⁺`, then it converges to `M₁'.verlindePhi g₁ x₁ x₂`. -/
theorem tendsto_verlindePhi_embedPlus_of_marking
    {g₁ : ConicalConformalMetric X₁} {g₂ : ConicalConformalMetric X₂}
    {P₁ : X₁} {P₂ : X₂} (F : SlitPinchedFamily.{0, 0, 0} g₁ g₂ P₁ P₂)
    (M₁ M₁' : MarkedRiemannSurface X₁)
    (marking : ∀ ε : Set.Ioo (0 : ℝ) F.epsMax,
      let _ := F.instTop ε; let _ := F.instCharted ε; have _ := F.instManifold ε
      MarkedRiemannSurface (F.surf ε))
    {x₁ x₂ : X₁} (hx₁ : x₁ ∉ g₁.coneSet) (hx₂ : x₂ ∉ g₁.coneSet) (hne : x₁ ≠ x₂)
    (hlim : Tendsto (fun ε : Set.Ioo (0 : ℝ) F.epsMax ↦
      let _ := F.instTop ε; let _ := F.instCharted ε; have _ := F.instManifold ε
      (marking ε).verlindePhi (F.metric ε) (F.embedPlus ε x₁) (F.embedPlus ε x₂))
      (comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 (M₁.verlindePhi g₁ x₁ x₂))) :
    Tendsto (fun ε : Set.Ioo (0 : ℝ) F.epsMax ↦
      let _ := F.instTop ε; let _ := F.instCharted ε; have _ := F.instManifold ε
      (marking ε).verlindePhi (F.metric ε) (F.embedPlus ε x₁) (F.embedPlus ε x₂))
      (comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 (M₁'.verlindePhi g₁ x₁ x₂)) := by
  rw [verlindePhi_unique M₁' M₁ g₁ F.hsmooth₁ hx₁ hx₂ hne]
  exact hlim

/-- **Marking invariance of off-pinch same-sheet Verlinde potential limits on `X₂`**: for any
`F : SlitPinchedFamily.{0, 0, 0} g₁ g₂ P₁ P₂` and markings `M₂, M₂' : MarkedRiemannSurface X₂`,
if `(marking ε).verlindePhi (F.metric ε)` pulled back along `F.embedMinus ε` converges to
`M₂.verlindePhi g₂ y₁ y₂` as `ε → 0⁺`, then it converges to `M₂'.verlindePhi g₂ y₁ y₂`. -/
theorem tendsto_verlindePhi_embedMinus_of_marking
    {g₁ : ConicalConformalMetric X₁} {g₂ : ConicalConformalMetric X₂}
    {P₁ : X₁} {P₂ : X₂} (F : SlitPinchedFamily.{0, 0, 0} g₁ g₂ P₁ P₂)
    (M₂ M₂' : MarkedRiemannSurface X₂)
    (marking : ∀ ε : Set.Ioo (0 : ℝ) F.epsMax,
      let _ := F.instTop ε; let _ := F.instCharted ε; have _ := F.instManifold ε
      MarkedRiemannSurface (F.surf ε))
    {y₁ y₂ : X₂} (hy₁ : y₁ ∉ g₂.coneSet) (hy₂ : y₂ ∉ g₂.coneSet) (hne : y₁ ≠ y₂)
    (hlim : Tendsto (fun ε : Set.Ioo (0 : ℝ) F.epsMax ↦
      let _ := F.instTop ε; let _ := F.instCharted ε; have _ := F.instManifold ε
      (marking ε).verlindePhi (F.metric ε) (F.embedMinus ε y₁) (F.embedMinus ε y₂))
      (comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 (M₂.verlindePhi g₂ y₁ y₂))) :
    Tendsto (fun ε : Set.Ioo (0 : ℝ) F.epsMax ↦
      let _ := F.instTop ε; let _ := F.instCharted ε; have _ := F.instManifold ε
      (marking ε).verlindePhi (F.metric ε) (F.embedMinus ε y₁) (F.embedMinus ε y₂))
      (comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 (M₂'.verlindePhi g₂ y₁ y₂)) := by
  rw [verlindePhi_unique M₂' M₂ g₂ F.hsmooth₂ hy₁ hy₂ hne]
  exact hlim

end MarkingInvariance

end SlitPinchedFamily

end PaperLib.ConicalSurface
