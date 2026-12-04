module

public import PaperLib.Geometry.Integral.BuffonNeedle
public import PaperLib.Geometry.Integral.MultiscaleBallTree
public import Mathlib.Topology.Instances.CantorSet

import PaperLib.Geometry.Integral.FavardThickening
import PaperLib.Geometry.Integral.PureUnrectifiability
import PaperLib.Geometry.Integral.SectorCollision
import TauCeti.MeasureTheory.Measure.Lebesgue.CantorSet

/-!
# Besicovitch's Planar Projection Theorem, Favard Characterization, and the Cantor Carpet

This module establishes the full **Besicovitch planar projection theorem** for arbitrary (not
necessarily Borel measurable) purely $1$-unrectifiable subsets of $\mathbb{C}$ with finite
one-dimensional Hausdorff measure, derives the unconditional **Favard-length characterization of
pure $1$-unrectifiability** and its Buffon kinematic consequence, deduces vanishing Favard length
and level-union decay for annular-separated multi-scale closed-ball trees, and constructs both
finite-measure positive-$\mathcal{H}^1$ purely $1$-unrectifiable witnesses and the compact
infinite-measure **planar Cantor carpet** $\mathcal{C} \times_{\mathbb{C}} \mathcal{C}$ showing
sharpness of the $\mathcal{H}^1(E) < \infty$ hypothesis.

## Main declarations

- `ae_volume_image_lineProjCoord_eq_zero`, `ae_volume_image_lineProjCoord_eq_zero_real`,
  `ae_hausdorffMeasure_one_image_lineProj_eq_zero`, `favardLength_eq_zero_of_purelyUnrectifiable`:
  Besicovitch's planar projection theorem under $\mathcal{H}^1(E) < \infty$.
- `favardLengthENNReal_pos_of_lipschitzWith_inter_pos`, `favardLength_eq_zero_tfae`,
  `kinematicMeasure_planarLineHitSet_eq_zero_iff_purelyUnrectifiable`: unconditional Favard and
  kinematic characterizations of pure $1$-unrectifiability.
- `MultiscaleBallTree.favardLength_limitSet_eq_zero`,
  `MultiscaleBallTree.tendsto_favardLength_levelUnion_zero`: vanishing Favard length and level-union
  decay for annular-separated multi-scale ball trees in $\mathbb{C}$.
- `MeasureTheory.purelyUnrectifiable_one_reProdIm`, `planarCantorCarpet`,
  `favardLength_planarCantorCarpet_pos`, `hausdorffMeasure_one_planarCantorCarpet`: null Cartesian
  products and sharpness of $\mathcal{H}^1(E) < \infty$ via the planar Cantor carpet.
-/

@[expose] public section

section BesicovitchPlanarProjection

open MeasureTheory Filter Set
open scoped ENNReal Topology Pointwise

/-- **Besicovitch's planar projection theorem** on $[0, \pi]$: for any (not necessarily Borel
measurable) purely $1$-unrectifiable subset $E \subseteq \mathbb{C}$ satisfying
$\mathcal{H}^1(E) < \infty$, $\lambda_1(\pi_\theta(E)) = 0$ for $\lambda_1$-almost every
$\theta \in [0, \pi]$. -/
theorem ae_volume_image_lineProjCoord_eq_zero {E : Set ℂ}
    (hpure : PurelyUnrectifiable 1 E) (hfin : μH[1] E < ⊤) :
    ∀ᵐ θ ∂volume.restrict (Set.Icc 0 Real.pi), volume (lineProjCoord θ '' E) = 0 := by
  set G : Set ℂ := toMeasurable (μH[1] : Measure ℂ) E
  have hEG : E ⊆ G := subset_toMeasurable (μH[1] : Measure ℂ) E
  have hGm : MeasurableSet G := measurableSet_toMeasurable (μH[1] : Measure ℂ) E
  have hG_fin : μH[1] G < ⊤ := (measure_toMeasurable E).trans_lt hfin
  have hG_pure : PurelyUnrectifiable 1 G := purelyUnrectifiable_one_toMeasurable hpure hfin
  let μG : Measure ℂ := (μH[1] : Measure ℂ).restrict G
  have : IsFiniteMeasure μG := ⟨by rw [Measure.restrict_apply_univ]; exact hG_fin⟩
  have hex (n : ℕ) : ∃ K : Set ℂ, K ⊆ G ∧ IsCompact K ∧
      μH[1] (G \ K) < (((n + 1 : ℕ) : ℝ≥0∞))⁻¹ := by
    have hne : (((n + 1 : ℕ) : ℝ≥0∞))⁻¹ ≠ 0 :=
      ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top (n + 1))
    obtain ⟨K, hKG, hKc, hlt⟩ :=
      hGm.exists_isCompact_sdiff_lt (μ := μG) (measure_ne_top μG G) hne
    rw [Measure.restrict_eq_self _ sdiff_subset] at hlt
    exact ⟨K, hKG, hKc, hlt⟩
  choose K hKG hKc hK_sdiff using hex
  have hae : ∀ᵐ θ ∂volume.restrict (Set.Icc 0 Real.pi),
      ∀ n : ℕ, volume (lineProjCoord θ '' K n) = 0 :=
    ae_all_iff.mpr fun n ↦ ae_volume_image_lineProjCoord_eq_zero_of_isCompact (hKc n)
      (hG_pure.mono (hKG n)) ((measure_mono (hKG n)).trans_lt hG_fin)
  filter_upwards [hae] with θ hθ
  have hbound (n : ℕ) : volume (lineProjCoord θ '' E) ≤ (((n + 1 : ℕ) : ℝ≥0∞))⁻¹ := by
    have hcov : E ⊆ K n ∪ (G \ K n) := fun z hz ↦
      (em (z ∈ K n)).elim Or.inl fun hnot ↦ Or.inr ⟨hEG hz, hnot⟩
    calc volume (lineProjCoord θ '' E)
      _ ≤ volume (lineProjCoord θ '' K n ∪ lineProjCoord θ '' (G \ K n)) := by
          rw [← Set.image_union]; exact measure_mono (Set.image_mono hcov)
      _ ≤ volume (lineProjCoord θ '' K n) + volume (lineProjCoord θ '' (G \ K n)) :=
          measure_union_le _ _
      _ ≤ 0 + μH[1] (G \ K n) := by
          rw [hθ n]
          exact add_le_add_right (volume_image_lineProjCoord_le_hausdorffMeasure_one θ (G \ K n)) 0
      _ ≤ (((n + 1 : ℕ) : ℝ≥0∞))⁻¹ := by rw [zero_add]; exact (hK_sdiff n).le
  have htend : Tendsto (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ≥0∞))⁻¹) atTop (𝓝 0) :=
    ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
  exact nonpos_iff_eq_zero.mp (ge_of_tendsto' htend hbound)

/-- **Besicovitch's planar projection theorem** on $\mathbb{R}$: if $E \subseteq \mathbb{C}$ is
purely $1$-unrectifiable with $\mathcal{H}^1(E) < \infty$, then $\lambda_1(\pi_\theta(E)) = 0$ for
$\lambda_1$-almost every $\theta \in \mathbb{R}$. -/
theorem ae_volume_image_lineProjCoord_eq_zero_real {E : Set ℂ}
    (hpure : PurelyUnrectifiable 1 E) (hfin : μH[1] E < ⊤) :
    ∀ᵐ θ : ℝ ∂volume, volume (lineProjCoord θ '' E) = 0 := by
  have hIcc := (ae_restrict_iff' measurableSet_Icc).mp
    (ae_volume_image_lineProjCoord_eq_zero hpure hfin)
  rw [ae_iff] at hIcc ⊢
  set N : Set ℝ := {θ : ℝ | volume (lineProjCoord θ '' E) ≠ 0}
  have hN0 : volume (N ∩ Set.Icc 0 Real.pi) = 0 :=
    measure_mono_null (fun _ ⟨hθN, hθI⟩ ↦ by rw [Set.mem_ofPred_eq, not_imp]; exact ⟨hθI, hθN⟩) hIcc
  have hper := periodic_volume_image_lineProjCoord E
  have hshift_null (k : ℤ) :
      volume (((k : ℝ) * Real.pi + ·) '' (N ∩ Set.Icc 0 Real.pi)) = 0 := by
    rw [image_add_left, measure_preimage_add, hN0]
  have hcov : N ⊆ ⋃ k : ℤ, ((k : ℝ) * Real.pi + ·) '' (N ∩ Set.Icc 0 Real.pi) := fun θ hθ ↦ by
    let k : ℤ := ⌊θ / Real.pi⌋; let u : ℝ := θ - (k : ℝ) * Real.pi
    have hu0 : 0 ≤ u := sub_nonneg.mpr ((le_div_iff₀ Real.pi_pos).mp (Int.floor_le _))
    have hupi : u ≤ Real.pi := by
      have hlt := (div_lt_iff₀ Real.pi_pos).mp (Int.lt_floor_add_one (θ / Real.pi))
      dsimp [u, k]; linarith
    have huN : u ∈ N := by
      change volume (lineProjCoord u '' E) ≠ 0
      have hpu : volume (lineProjCoord (u + (k : ℝ) * Real.pi) '' E) =
          volume (lineProjCoord u '' E) := hper.int_mul k u
      rwa [← hpu, sub_add_cancel]
    exact Set.mem_iUnion.mpr ⟨k, u, ⟨huN, hu0, hupi⟩, add_sub_cancel _ _⟩
  exact measure_mono_null hcov (measure_iUnion_null hshift_null)

/-- Geometric orthogonal-projection form of Besicovitch's planar projection theorem on $[0, \pi]$:
if $E \subseteq \mathbb{C}$ is purely $1$-unrectifiable with $\mathcal{H}^1(E) < \infty$, then
$\mathcal{H}^1(P_\theta(E)) = 0$ for $\lambda_1$-almost every $\theta \in [0, \pi]$. -/
theorem ae_hausdorffMeasure_one_image_lineProj_eq_zero {E : Set ℂ}
    (hpure : PurelyUnrectifiable 1 E) (hfin : μH[1] E < ⊤) :
    ∀ᵐ θ ∂volume.restrict (Set.Icc 0 Real.pi), μH[1] (lineProj θ '' E) = 0 := by
  filter_upwards [ae_volume_image_lineProjCoord_eq_zero hpure hfin] with θ hθ
  rw [hausdorffMeasure_one_image_lineProj, hθ]

/-- Geometric orthogonal-projection form of Besicovitch's planar projection theorem on
$\mathbb{R}$: if $E \subseteq \mathbb{C}$ is purely $1$-unrectifiable with $\mathcal{H}^1(E) <
\infty$, then $\mathcal{H}^1(P_\theta(E)) = 0$ for $\lambda_1$-almost every
$\theta \in \mathbb{R}$. -/
theorem ae_hausdorffMeasure_one_image_lineProj_eq_zero_real {E : Set ℂ}
    (hpure : PurelyUnrectifiable 1 E) (hfin : μH[1] E < ⊤) :
    ∀ᵐ θ : ℝ ∂volume, μH[1] (lineProj θ '' E) = 0 := by
  filter_upwards [ae_volume_image_lineProjCoord_eq_zero_real hpure hfin] with θ hθ
  rw [hausdorffMeasure_one_image_lineProj, hθ]

/-- **Vanishing extended-real Favard length of purely $1$-unrectifiable finite-measure sets**: if
$E \subseteq \mathbb{C}$ is purely $1$-unrectifiable with $\mathcal{H}^1(E) < \infty$, then
$\mathrm{Fav}_\infty(E) = 0$. -/
theorem favardLengthENNReal_eq_zero_of_purelyUnrectifiable {E : Set ℂ}
    (hpure : PurelyUnrectifiable 1 E) (hfin : μH[1] E < ⊤) :
    favardLengthENNReal E = 0 := by
  rw [favardLengthENNReal_def,
    lintegral_congr_ae (ae_volume_image_lineProjCoord_eq_zero hpure hfin), lintegral_zero, mul_zero]

/-- **Vanishing real-valued Favard length of purely $1$-unrectifiable finite-measure sets**: if
$E \subseteq \mathbb{C}$ is purely $1$-unrectifiable with $\mathcal{H}^1(E) < \infty$, then
$\mathrm{Fav}(E) = 0$. -/
theorem favardLength_eq_zero_of_purelyUnrectifiable {E : Set ℂ}
    (hpure : PurelyUnrectifiable 1 E) (hfin : μH[1] E < ⊤) :
    favardLength E = 0 := by
  rw [favardLength_def, favardLengthENNReal_eq_zero_of_purelyUnrectifiable hpure hfin,
    ENNReal.toReal_zero]

end BesicovitchPlanarProjection

section FavardPureUnrectifiabilityIff

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology

/-- **Positivity of extended-real Favard length along a Lipschitz curve**: for any (not necessarily
Borel measurable and not necessarily $\mathcal{H}^1$-finite) subset $E \subseteq \mathbb{C}$, if a
Lipschitz map $g : \mathbb{R} \to \mathbb{C}$ satisfies $\mathcal{H}^1(E \cap \mathrm{range}\,g) >
0$, then $\mathrm{Fav}_\infty(E) > 0$. -/
theorem favardLengthENNReal_pos_of_lipschitzWith_inter_pos {E : Set ℂ} {K : ℝ≥0} {g : ℝ → ℂ}
    (hg : LipschitzWith K g) (hpos : 0 < μH[1] (E ∩ Set.range g)) :
    0 < favardLengthENNReal E := by
  let P_reg : Set ℝ := {t : ℝ | g t ∈ E ∧ DifferentiableAt ℝ g t ∧ deriv g t ≠ 0}
  have hPreg_pos : 0 < volume P_reg := volume_preimage_differentiableAt_deriv_ne_zero_pos hg hpos
  let Pm : ℕ → Set ℝ := fun m ↦ {t : ℝ | t ∈ P_reg ∧ ((m : ℝ) + 1)⁻¹ ≤ ‖deriv g t‖}
  have hcov_m : P_reg ⊆ ⋃ m : ℕ, Pm m := fun t ht ↦ by
    obtain ⟨m, hm⟩ := exists_nat_gt ‖deriv g t‖⁻¹
    exact Set.mem_iUnion.mpr ⟨m, ht,
      inv_le_of_inv_le₀ (norm_pos_iff.mpr ht.2.2) (hm.le.trans (by linarith))⟩
  obtain ⟨m, hm_pos⟩ := exists_measure_pos_of_not_measure_iUnion_null
    (fun h0 ↦ hPreg_pos.ne' (measure_mono_null hcov_m h0))
  set s : Set ℝ := Pm m
  set ε_real : ℝ := (8 * ((m : ℝ) + 1))⁻¹; have hc_pos : 0 < ε_real := by positivity
  let ε : ℝ≥0 := ⟨ε_real, hc_pos.le⟩; have hε_ne : ε ≠ 0 := NNReal.coe_ne_zero.mp hc_pos.ne'
  let f' : ℝ → ℝ →L[ℝ] ℂ := fun t ↦ ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv g t)
  obtain ⟨t_part, A_lin, -, -, hs_cov, hap, hval⟩ :=
    exists_partition_approximatesLinearOn_of_hasFDerivWithinAt g s f'
      (fun t ht ↦ ht.1.2.1.hasDerivAt.hasFDerivAt.hasFDerivWithinAt) (fun _ ↦ ε) (fun _ ↦ hε_ne)
  obtain ⟨n, hn_pos⟩ := exists_measure_pos_of_not_measure_iUnion_null
    (fun h0 ↦ hm_pos.ne' (measure_mono_null
      (Set.inter_iUnion _ _ ▸ Set.subset_inter Subset.rfl hs_cov) h0))
  obtain ⟨y₀, hy₀, hAn⟩ := hval (nonempty_of_measure_ne_zero hm_pos.ne') n
  set T : Set ℝ := s ∩ t_part n; set v₀ : ℂ := deriv g y₀
  have h8ε : 8 * ε_real ≤ ‖v₀‖ := by
    have heq : 8 * ε_real = ((m : ℝ) + 1)⁻¹ := by dsimp [ε_real]; field_simp
    exact heq.trans_le hy₀.2
  have hlin : ∀ x ∈ T, ∀ y ∈ T, ‖g x - g y - (x - y) • v₀‖ ≤ ε_real * |x - y| := by
    intro x hx y hy; have hraw := hap n x hx y hy
    rwa [hAn, show f' y₀ (x - y) = (x - y) • v₀ by
        simp only [ContinuousLinearMap.smulRight_apply, one_apply_eq_self, f', v₀],
      show (ε : ℝ) = ε_real from rfl, Real.norm_eq_abs] at hraw
  have hex_θ₀ : ∃ θ₀ ∈ Set.Ioo 0 Real.pi, 4 * ε_real ≤ |lineProjCoord θ₀ v₀| := by
    by_contra! hall
    have h1 := hall (Real.pi / 4) ⟨by positivity, by linarith [Real.pi_pos]⟩
    have h2 := hall (Real.pi / 4 + Real.pi / 2) ⟨by positivity, by linarith [Real.pi_pos]⟩
    have h4pos : 0 < 4 * ε_real := mul_pos (by norm_num) hc_pos
    have hsq1 : lineProjCoord (Real.pi / 4) v₀ ^ 2 < (4 * ε_real) ^ 2 :=
      sq_lt_sq.mpr (by rwa [abs_of_pos h4pos])
    have hsq2 : lineProjCoord (Real.pi / 4 + Real.pi / 2) v₀ ^ 2 < (4 * ε_real) ^ 2 :=
      sq_lt_sq.mpr (by rwa [abs_of_pos h4pos])
    nlinarith [lineProjCoord_sq_add_orth_sq (Real.pi / 4) v₀]
  obtain ⟨θ₀, hθ₀_mem, hθ₀_ge⟩ := hex_θ₀
  let J : Set ℝ := Set.Ioo 0 Real.pi ∩ {θ : ℝ | 2 * ε_real < |lineProjCoord θ v₀|}
  have hJ_open : IsOpen J := isOpen_Ioo.inter (isOpen_lt continuous_const
    ((continuous_lineProjCoord_uncurry.comp (continuous_id.prodMk continuous_const)).abs))
  have hθ₀J : θ₀ ∈ J := ⟨hθ₀_mem, by rw [Set.mem_ofPred_eq]; linarith⟩
  have hJ_pos : 0 < volume J := hJ_open.measure_pos volume ⟨θ₀, hθ₀J⟩
  have hJ_sub : J ⊆ Set.Icc 0 Real.pi := Set.inter_subset_left.trans Set.Ioo_subset_Icc_self
  have hvol_ge (θ : ℝ) (hθ : θ ∈ J) :
      ENNReal.ofReal ε_real * volume T ≤ volume (lineProjCoord θ '' E) := by
    let h : ℝ → ℝ := fun x ↦ lineProjCoord θ (g x)
    have hanti : ∀ x ∈ T, ∀ y ∈ T, ε_real * dist x y ≤ dist (h x) (h y) := by
      intro x hx y hy
      have hdecomp : h x - h y =
          lineProjCoord θ (g x - g y - (x - y) • v₀) + (x - y) * lineProjCoord θ v₀ := by
        dsimp only [h]
        rw [← lineProjCoord_sub, ← lineProjCoord_smul, ← lineProjCoord_add, sub_add_cancel]
      have hrem : |lineProjCoord θ (g x - g y - (x - y) • v₀)| ≤ ε_real * |x - y| :=
        (abs_lineProjCoord_le_norm θ _).trans (hlin x hx y hy)
      have hmain : 2 * ε_real * |x - y| ≤ |(x - y) * lineProjCoord θ v₀| := by
        rw [abs_mul, mul_comm |x - y|]
        exact mul_le_mul_of_nonneg_right hθ.2.le (abs_nonneg _)
      have hrev := abs_sub_abs_le_abs_sub ((x - y) * lineProjCoord θ v₀)
        (-lineProjCoord θ (g x - g y - (x - y) • v₀))
      rw [sub_neg_eq_add, add_comm ((x - y) * lineProjCoord θ v₀), ← hdecomp, abs_neg] at hrev
      rw [Real.dist_eq, Real.dist_eq]; linarith
    have hvol_T : volume T ≤ ENNReal.ofReal ε_real⁻¹ * volume (h '' T) :=
      volume_le_of_mul_dist_le hc_pos hanti
    have hT_sub_E : h '' T ⊆ lineProjCoord θ '' E := by
      rintro _ ⟨x, hxT, rfl⟩; exact ⟨g x, hxT.1.1.1, rfl⟩
    calc ENNReal.ofReal ε_real * volume T
      _ ≤ ENNReal.ofReal ε_real * (ENNReal.ofReal ε_real⁻¹ * volume (lineProjCoord θ '' E)) :=
          mul_le_mul_right (hvol_T.trans (mul_le_mul_right (measure_mono hT_sub_E) _)) _
      _ = volume (lineProjCoord θ '' E) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul hc_pos.le, mul_inv_cancel₀ hc_pos.ne',
            ENNReal.ofReal_one, one_mul]
  set c₀ : ℝ≥0∞ := ENNReal.ofReal ε_real * volume T
  have hc₀_pos : 0 < c₀ := ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hc_pos).ne' hn_pos.ne'
  have hind_le : ∀ θ : ℝ, J.indicator (fun _ ↦ c₀) θ ≤ volume (lineProjCoord θ '' E) := fun θ ↦ by
    by_cases hθ : θ ∈ J
    · rw [Set.indicator_of_mem hθ]; exact hvol_ge θ hθ
    · rw [Set.indicator_of_notMem hθ]; exact bot_le
  have hlint_pos : 0 < ∫⁻ θ in Set.Icc 0 Real.pi, volume (lineProjCoord θ '' E) := calc
    0 < c₀ * volume J := ENNReal.mul_pos hc₀_pos.ne' hJ_pos.ne'
    _ = ∫⁻ θ in Set.Icc 0 Real.pi, J.indicator (fun _ ↦ c₀) θ := by
        rw [lintegral_indicator_const hJ_open.measurableSet c₀,
          Measure.restrict_apply hJ_open.measurableSet, Set.inter_eq_left.mpr hJ_sub]
    _ ≤ ∫⁻ θ in Set.Icc 0 Real.pi, volume (lineProjCoord θ '' E) := lintegral_mono hind_le
  rw [favardLengthENNReal_def]
  exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (inv_pos.mpr Real.pi_pos)).ne' hlint_pos.ne'

/-- **Unconditional zero-Favard sufficiency for pure $1$-unrectifiability**: for any (not
necessarily Borel measurable and not necessarily $\mathcal{H}^1$-finite) subset
$E \subseteq \mathbb{C}$, if $\mathrm{Fav}_\infty(E) = 0$, then $E$ is purely
$1$-unrectifiable. -/
theorem purelyUnrectifiable_one_of_favardLengthENNReal_eq_zero {E : Set ℂ}
    (hfav : favardLengthENNReal E = 0) : PurelyUnrectifiable 1 E := by
  rw [purelyUnrectifiable_one_iff]; rintro g ⟨K, hg⟩; by_contra hne
  exact (favardLengthENNReal_pos_of_lipschitzWith_inter_pos hg (pos_iff_ne_zero.mpr hne)).ne' hfav

/-- When $\mathrm{Fav}_\infty(E) \neq \infty$, real-valued Favard length vanishes if and only if
extended-real Favard length vanishes. -/
theorem favardLength_eq_zero_iff_favardLengthENNReal_eq_zero {E : Set ℂ}
    (hfin : favardLengthENNReal E ≠ ⊤) : favardLength E = 0 ↔ favardLengthENNReal E = 0 := by
  rw [favardLength_def, ENNReal.toReal_eq_zero_iff, or_iff_left hfin]

/-- **Favard characterization of pure $1$-unrectifiability** (extended-real form): for any subset
$E \subseteq \mathbb{C}$ satisfying $\mathcal{H}^1(E) < \infty$, $\mathrm{Fav}_\infty(E) = 0$ if
and only if $E$ is purely $1$-unrectifiable. -/
theorem favardLengthENNReal_eq_zero_iff_purelyUnrectifiable {E : Set ℂ} (hfin : μH[1] E < ⊤) :
    favardLengthENNReal E = 0 ↔ PurelyUnrectifiable 1 E :=
  ⟨purelyUnrectifiable_one_of_favardLengthENNReal_eq_zero,
    fun hpure ↦ favardLengthENNReal_eq_zero_of_purelyUnrectifiable hpure hfin⟩

/-- **Favard characterization of pure $1$-unrectifiability** (real-valued form): for any subset
$E \subseteq \mathbb{C}$ satisfying $\mathcal{H}^1(E) < \infty$, $\mathrm{Fav}(E) = 0$ if and only
if $E$ is purely $1$-unrectifiable. -/
theorem favardLength_eq_zero_iff_purelyUnrectifiable {E : Set ℂ} (hfin : μH[1] E < ⊤) :
    favardLength E = 0 ↔ PurelyUnrectifiable 1 E := by
  have hfav_ne_top : favardLengthENNReal E ≠ ⊤ :=
    ((favardLengthENNReal_le_hausdorffMeasure_one E).trans_lt hfin).ne
  rw [favardLength_eq_zero_iff_favardLengthENNReal_eq_zero hfav_ne_top,
    favardLengthENNReal_eq_zero_iff_purelyUnrectifiable hfin]

/-- **Three-way equivalence (`List.TFAE`) for pure $1$-unrectifiability** under
$\mathcal{H}^1(E) < \infty$: $\mathrm{Fav}_\infty(E) = 0$, $\mathrm{Fav}(E) = 0$, and pure
$1$-unrectifiability of $E$ are equivalent. -/
theorem favardLength_eq_zero_tfae {E : Set ℂ} (hfin : μH[1] E < ⊤) :
    List.TFAE [favardLengthENNReal E = 0, favardLength E = 0, PurelyUnrectifiable 1 E] := by
  tfae_have 1 ↔ 3 := favardLengthENNReal_eq_zero_iff_purelyUnrectifiable hfin
  tfae_have 2 ↔ 3 := favardLength_eq_zero_iff_purelyUnrectifiable hfin
  tfae_finish

/-- **Kinematic-measure nullity of purely $1$-unrectifiable $\sigma$-compact sets**: if
$E \subseteq \mathbb{C}$ is $\sigma$-compact, purely $1$-unrectifiable, and satisfies
$\mathcal{H}^1(E) < \infty$, then $\mu_{\mathrm{kin}}(\mathcal{H}(E)) = 0$. -/
theorem kinematicMeasure_planarLineHitSet_eq_zero_of_purelyUnrectifiable {E : Set ℂ}
    (hσ : IsSigmaCompact E) (hpure : PurelyUnrectifiable 1 E) (hfin : μH[1] E < ⊤) :
    OrientedLine.kinematicMeasure (EuclideanSpace ℝ (Fin 2)) (planarLineHitSet E) = 0 := by
  rw [kinematicMeasure_planarLineHitSet hσ,
    favardLengthENNReal_eq_zero_of_purelyUnrectifiable hpure hfin, mul_zero]

/-- **Kinematic-measure characterization of pure $1$-unrectifiability** for $\sigma$-compact sets of
finite $\mathcal{H}^1$ measure: $\mu_{\mathrm{kin}}(\mathcal{H}(E)) = 0$ if and only if $E$ is
purely $1$-unrectifiable. -/
theorem kinematicMeasure_planarLineHitSet_eq_zero_iff_purelyUnrectifiable {E : Set ℂ}
    (hσ : IsSigmaCompact E) (hfin : μH[1] E < ⊤) :
    OrientedLine.kinematicMeasure (EuclideanSpace ℝ (Fin 2)) (planarLineHitSet E) = 0 ↔
      PurelyUnrectifiable 1 E := by
  rw [kinematicMeasure_planarLineHitSet hσ, mul_eq_zero,
    or_iff_right (ENNReal.ofReal_pos.mpr Real.two_pi_pos).ne',
    favardLengthENNReal_eq_zero_iff_purelyUnrectifiable hfin]

/-- For any compact purely $1$-unrectifiable subset $K \subseteq \mathbb{C}$ with
$\mathcal{H}^1(K) < \infty$, $\mathrm{Fav}(\overline{N}_\varepsilon(K)) \to 0$ as
$\varepsilon \to 0^+$. -/
theorem tendsto_favardLength_cthickening_zero_of_purelyUnrectifiable {K : Set ℂ}
    (hK : IsCompact K) (hpure : PurelyUnrectifiable 1 K) (hfin : μH[1] K < ⊤) :
    Tendsto (fun ε : ℝ ↦ favardLength (Metric.cthickening ε K)) (𝓝[>] 0) (𝓝 0) :=
  (tendsto_favardLength_cthickening_zero_iff hK).mpr
    (favardLength_eq_zero_of_purelyUnrectifiable hpure hfin)

/-- For any compact purely $1$-unrectifiable subset $K \subseteq \mathbb{C}$ with
$\mathcal{H}^1(K) < \infty$, $\mathrm{Fav}(N_\varepsilon^\circ(K)) \to 0$ as
$\varepsilon \to 0^+$. -/
theorem tendsto_favardLength_thickening_zero_of_purelyUnrectifiable {K : Set ℂ}
    (hK : IsCompact K) (hpure : PurelyUnrectifiable 1 K) (hfin : μH[1] K < ⊤) :
    Tendsto (fun ε : ℝ ↦ favardLength (Metric.thickening ε K)) (𝓝[>] 0) (𝓝 0) :=
  (tendsto_favardLength_thickening_zero_iff hK).mpr
    (favardLength_eq_zero_of_purelyUnrectifiable hpure hfin)

/-- For any compact purely $1$-unrectifiable subset $K \subseteq \mathbb{C}$ with
$\mathcal{H}^1(K) < \infty$, $\mathrm{Fav}_\infty(\overline{N}_\varepsilon(K)) \to 0$ within
$[0, \infty)$. -/
theorem tendsto_favardLengthENNReal_cthickening_zero_of_purelyUnrectifiable {K : Set ℂ}
    (hK : IsCompact K) (hpure : PurelyUnrectifiable 1 K) (hfin : μH[1] K < ⊤) :
    Tendsto (fun ε : ℝ ↦ favardLengthENNReal (Metric.cthickening ε K)) (𝓝[≥] 0) (𝓝 0) := by
  simpa only [favardLengthENNReal_eq_zero_of_purelyUnrectifiable hpure hfin] using
    tendsto_favardLengthENNReal_cthickening_of_isCompact hK

end FavardPureUnrectifiabilityIff

namespace MultiscaleBallTree

open Filter
open scoped ENNReal Topology

/-- The limit set $K_T$ of every annular-separated multi-scale closed-ball tree in $\mathbb{C}$ has
extended-real Favard length $0$. -/
theorem favardLengthENNReal_limitSet_eq_zero {b : ℕ} {T : MultiscaleBallTree b ℂ}
    (hT : T.IsAnnularSeparated) : favardLengthENNReal T.limitSet = 0 :=
  favardLengthENNReal_eq_zero_of_purelyUnrectifiable
    (T.purelyUnrectifiable_one_limitSet hT) (T.hausdorffMeasure_one_limitSet_lt_top hT.isNested)

/-- The limit set $K_T$ of every annular-separated multi-scale closed-ball tree in $\mathbb{C}$ has
real-valued Favard length $0$. -/
theorem favardLength_limitSet_eq_zero {b : ℕ} {T : MultiscaleBallTree b ℂ}
    (hT : T.IsAnnularSeparated) : favardLength T.limitSet = 0 :=
  favardLength_eq_zero_of_purelyUnrectifiable
    (T.purelyUnrectifiable_one_limitSet hT) (T.hausdorffMeasure_one_limitSet_lt_top hT.isNested)

/-- For every annular-separated multi-scale closed-ball tree in $\mathbb{C}$, the extended-real
Favard lengths of the depth-$n$ level unions $U_n$ converge to $0$ as $n \to \infty$. -/
theorem tendsto_favardLengthENNReal_levelUnion_zero {b : ℕ} {T : MultiscaleBallTree b ℂ}
    (hT : T.IsAnnularSeparated) :
    Tendsto (fun n : ℕ ↦ favardLengthENNReal (T.levelUnion n)) atTop (𝓝 0) := by
  rw [← T.favardLengthENNReal_limitSet_eq_zero hT, T.limitSet_def]
  exact tendsto_favardLengthENNReal_iInter_of_antitone_isCompact
    (T.antitone_levelUnion hT.isNested) T.isCompact_levelUnion

/-- For every annular-separated multi-scale closed-ball tree in $\mathbb{C}$, the real-valued Favard
lengths of the depth-$n$ level unions $U_n$ converge to $0$ as $n \to \infty$. -/
theorem tendsto_favardLength_levelUnion_zero {b : ℕ} {T : MultiscaleBallTree b ℂ}
    (hT : T.IsAnnularSeparated) :
    Tendsto (fun n : ℕ ↦ favardLength (T.levelUnion n)) atTop (𝓝 0) := by
  rw [← T.favardLength_limitSet_eq_zero hT, T.limitSet_def]
  exact tendsto_favardLength_iInter_of_antitone_isCompact
    (T.antitone_levelUnion hT.isNested) T.isCompact_levelUnion

/-- Concrete $3$-disk similarity witness: `planarThreeDiskTree.limitSet` has extended-real Favard
length $0$. -/
theorem favardLengthENNReal_planarThreeDiskTree_limitSet :
    favardLengthENNReal planarThreeDiskTree.limitSet = 0 :=
  planarThreeDiskTree.favardLengthENNReal_limitSet_eq_zero isAnnularSeparated_planarThreeDiskTree

/-- For every annular-separated multi-scale closed-ball tree in $\mathbb{C}$, the Favard lengths
$\mathrm{Fav}(\overline{N}_\varepsilon(K_T))$ decay to $0$ as $\varepsilon \to 0^+$. -/
theorem tendsto_favardLength_cthickening_limitSet_zero {b : ℕ} {T : MultiscaleBallTree b ℂ}
    (hT : T.IsAnnularSeparated) :
    Tendsto (fun ε : ℝ ↦ favardLength (Metric.cthickening ε T.limitSet)) (𝓝[>] 0) (𝓝 0) :=
  tendsto_favardLength_cthickening_zero_of_purelyUnrectifiable
    (T.isCompact_limitSet hT.isNested) (T.purelyUnrectifiable_one_limitSet hT)
    (T.hausdorffMeasure_one_limitSet_lt_top hT.isNested)

/-- For every annular-separated multi-scale closed-ball tree in $\mathbb{C}$, the Favard lengths
$\mathrm{Fav}(N_\varepsilon^\circ(K_T))$ decay to $0$ as $\varepsilon \to 0^+$. -/
theorem tendsto_favardLength_thickening_limitSet_zero {b : ℕ} {T : MultiscaleBallTree b ℂ}
    (hT : T.IsAnnularSeparated) :
    Tendsto (fun ε : ℝ ↦ favardLength (Metric.thickening ε T.limitSet)) (𝓝[>] 0) (𝓝 0) :=
  tendsto_favardLength_thickening_zero_of_purelyUnrectifiable
    (T.isCompact_limitSet hT.isNested) (T.purelyUnrectifiable_one_limitSet hT)
    (T.hausdorffMeasure_one_limitSet_lt_top hT.isNested)

/-- Concrete $3$-disk similarity witness: `planarThreeDiskTree.limitSet` has real-valued Favard
length $0$. -/
theorem favardLength_planarThreeDiskTree_limitSet :
    favardLength planarThreeDiskTree.limitSet = 0 :=
  planarThreeDiskTree.favardLength_limitSet_eq_zero isAnnularSeparated_planarThreeDiskTree

end MultiscaleBallTree

section WitnessesAndCantorCarpet

open MeasureTheory Set
open scoped ENNReal NNReal

/-- **Non-vacuity witness for Besicovitch's planar projection theorem**: there exists a nontrivial
compact purely $1$-unrectifiable subset $K \subseteq \mathbb{C}$ (realized by the $3$-disk
similarity Cantor limit set $K_{T_3}$) satisfying $0 < \mathcal{H}^1(K) < \infty$ and
$\mathrm{Fav}_\infty(K) = \mathrm{Fav}(K) = 0$. -/
theorem exists_nontrivial_isCompact_purelyUnrectifiable_favardLength_eq_zero :
    ∃ K : Set ℂ, K.Nontrivial ∧ IsCompact K ∧ PurelyUnrectifiable 1 K ∧
      0 < μH[1] K ∧ μH[1] K < ⊤ ∧ favardLengthENNReal K = 0 ∧ favardLength K = 0 := by
  have hT := MultiscaleBallTree.isAnnularSeparated_planarThreeDiskTree
  exact ⟨MultiscaleBallTree.planarThreeDiskTree.limitSet,
    MultiscaleBallTree.planarThreeDiskTree.nontrivial_limitSet hT,
    MultiscaleBallTree.planarThreeDiskTree.isCompact_limitSet hT.isNested,
    MultiscaleBallTree.planarThreeDiskTree.purelyUnrectifiable_one_limitSet hT,
    MultiscaleBallTree.planarThreeDiskTree.hausdorffMeasure_one_limitSet_pos hT,
    MultiscaleBallTree.planarThreeDiskTree.hausdorffMeasure_one_limitSet_lt_top hT.isNested,
    MultiscaleBallTree.favardLengthENNReal_planarThreeDiskTree_limitSet,
    MultiscaleBallTree.favardLength_planarThreeDiskTree_limitSet⟩

/-- **Non-tautology witness**: there exists a nontrivial compact subset $K \subseteq \mathbb{C}$ of
finite positive $\mathcal{H}^1$ measure (the unit horizontal segment `horizSegment 1`) that is not
purely $1$-unrectifiable and has strictly positive Favard length. -/
theorem exists_isCompact_favardLength_pos_and_not_purelyUnrectifiable :
    ∃ K : Set ℂ, K.Nontrivial ∧ IsCompact K ∧ ¬ PurelyUnrectifiable 1 K ∧
      0 < μH[1] K ∧ μH[1] K < ⊤ ∧ 0 < favardLength K := by
  have h1 : (1 : ℂ) ∈ horizSegment 1 := by
    simp only [mem_horizSegment_iff, Complex.one_im, Complex.one_re, Set.mem_Icc, zero_le_one,
      le_refl, and_self]
  have hnot : ¬ PurelyUnrectifiable 1 (horizSegment 1) := by
    rw [horizSegment_def]
    exact MeasureTheory.not_purelyUnrectifiable_one_image_ofReal_Icc_complex
  have hH1 : μH[1] (horizSegment 1) = 1 := by
    rw [hausdorffMeasure_one_horizSegment, ENNReal.ofReal_one]
  exact ⟨horizSegment 1, ⟨0, zero_mem_horizSegment_one, 1, h1, zero_ne_one⟩,
    isCompact_horizSegment 1, hnot, hH1 ▸ zero_lt_one, hH1 ▸ ENNReal.one_lt_top,
    favardLength_horizSegment_pos zero_lt_one⟩

/-- **Pure $1$-unrectifiability of Cartesian products of Lebesgue-null sets**: for any subsets
$A, B \subseteq \mathbb{R}$ with $\lambda_1(A) = \lambda_1(B) = 0$, the planar product
$A \times_{\mathbb{C}} B = \{z \in \mathbb{C} \mid \mathrm{Re}\,z \in A \text{ and } \mathrm{Im}\,z
\in B\}$ (`Complex.reProdIm A B`) is purely $1$-unrectifiable. -/
theorem MeasureTheory.purelyUnrectifiable_one_reProdIm {A B : Set ℝ}
    (hA : volume A = 0) (hB : volume B = 0) :
    PurelyUnrectifiable 1 (Complex.reProdIm A B) := by
  rw [purelyUnrectifiable_one_iff]; rintro g ⟨K, hg⟩; by_contra hne
  have hPreg_pos : 0 < volume
      {t : ℝ | g t ∈ Complex.reProdIm A B ∧ DifferentiableAt ℝ g t ∧ deriv g t ≠ 0} :=
    volume_preimage_differentiableAt_deriv_ne_zero_pos hg (pos_iff_ne_zero.mpr hne)
  let S_re : Set ℝ :=
    {t : ℝ | g t ∈ Complex.reProdIm A B ∧ DifferentiableAt ℝ g t ∧ (deriv g t).re ≠ 0}
  let S_im : Set ℝ :=
    {t : ℝ | g t ∈ Complex.reProdIm A B ∧ DifferentiableAt ℝ g t ∧ (deriv g t).im ≠ 0}
  have hSre_zero : volume S_re = 0 := by
    by_contra hpos_re
    have himg_pos := MeasureTheory.volume_image_pos_of_forall_hasDerivAt_ne_zero
      (h := fun x ↦ (g x).re) (h' := fun x ↦ (deriv g x).re) (pos_iff_ne_zero.mpr hpos_re)
      fun t ht ↦ ⟨Complex.reCLM.hasFDerivAt.comp_hasDerivAt t ht.2.1.hasDerivAt, ht.2.2⟩
    have hsub : (fun x ↦ (g x).re) '' S_re ⊆ A := by
      rintro _ ⟨t, ht, rfl⟩; exact (Complex.mem_reProdIm.mp ht.1).1
    exact himg_pos.ne' (measure_mono_null hsub hA)
  have hSim_zero : volume S_im = 0 := by
    by_contra hpos_im
    have himg_pos := MeasureTheory.volume_image_pos_of_forall_hasDerivAt_ne_zero
      (h := fun x ↦ (g x).im) (h' := fun x ↦ (deriv g x).im) (pos_iff_ne_zero.mpr hpos_im)
      fun t ht ↦ ⟨Complex.imCLM.hasFDerivAt.comp_hasDerivAt t ht.2.1.hasDerivAt, ht.2.2⟩
    have hsub : (fun x ↦ (g x).im) '' S_im ⊆ B := by
      rintro _ ⟨t, ht, rfl⟩; exact (Complex.mem_reProdIm.mp ht.1).2
    exact himg_pos.ne' (measure_mono_null hsub hB)
  have hcov : {t : ℝ | g t ∈ Complex.reProdIm A B ∧ DifferentiableAt ℝ g t ∧ deriv g t ≠ 0} ⊆
      S_re ∪ S_im := fun t ⟨htAB, hdiff, hne0⟩ ↦
    (em ((deriv g t).re = 0)).elim
      (fun hre ↦ Or.inr ⟨htAB, hdiff, fun him ↦ hne0 (Complex.ext hre him)⟩)
      (fun hre ↦ Or.inl ⟨htAB, hdiff, hre⟩)
  exact hPreg_pos.ne' (measure_mono_null hcov (measure_union_null hSre_zero hSim_zero))

/-- The **planar Cantor carpet** $K_{\mathcal{C}} := \mathcal{C} \times_{\mathbb{C}} \mathcal{C} =
\{z \in \mathbb{C} \mid \mathrm{Re}\,z \in \mathcal{C} \text{ and } \mathrm{Im}\,z \in
\mathcal{C}\}$, where $\mathcal{C} \subseteq [0, 1]$ is the ternary middle-thirds Cantor set. -/
noncomputable def planarCantorCarpet : Set ℂ := Complex.reProdIm cantorSet cantorSet

/-- Explicit `Complex.reProdIm` definition of `planarCantorCarpet`. -/
lemma planarCantorCarpet_def : planarCantorCarpet = Complex.reProdIm cantorSet cantorSet := rfl

/-- Membership in `planarCantorCarpet` holds iff both real and imaginary parts belong to
`cantorSet`. -/
@[grind =] theorem mem_planarCantorCarpet_iff {z : ℂ} :
    z ∈ planarCantorCarpet ↔ z.re ∈ cantorSet ∧ z.im ∈ cantorSet := Complex.mem_reProdIm

/-- `planarCantorCarpet` equals the decreasing intersection of the pre-Cantor squares
`Complex.reProdIm (preCantorSet n) (preCantorSet n)`. -/
theorem planarCantorCarpet_eq_iInter_preCantorSet :
    planarCantorCarpet = ⋂ n : ℕ, Complex.reProdIm (preCantorSet n) (preCantorSet n) := by
  ext z; simp only [mem_planarCantorCarpet_iff, Set.mem_iInter, Complex.mem_reProdIm]
  exact ⟨fun ⟨hre, him⟩ n ↦ ⟨Set.mem_iInter.mp hre n, Set.mem_iInter.mp him n⟩,
    fun h ↦ ⟨Set.mem_iInter.mpr fun n ↦ (h n).1, Set.mem_iInter.mpr fun n ↦ (h n).2⟩⟩

/-- Positive membership witness: $0 \in K_{\mathcal{C}}$. -/
theorem zero_mem_planarCantorCarpet : (0 : ℂ) ∈ planarCantorCarpet := by
  rw [mem_planarCantorCarpet_iff]; exact ⟨zero_mem_cantorSet, zero_mem_cantorSet⟩

/-- Negative membership witness: $\frac{1}{2} \notin K_{\mathcal{C}}$ (removed at the first
middle-third step). -/
theorem half_notMem_planarCantorCarpet : (1 / 2 : ℂ) ∉ planarCantorCarpet := by
  rw [mem_planarCantorCarpet_iff]; rintro ⟨hre, -⟩
  rw [show ((1 / 2 : ℂ)).re = 1 / 2 by norm_num] at hre
  have h1 : (1 / 2 : ℝ) ∈ preCantorSet 1 := Set.mem_iInter.mp hre 1
  rw [preCantorSet_succ, preCantorSet_zero] at h1
  rcases h1 with ⟨x, ⟨hx0, hx1⟩, hxeq⟩ | ⟨x, ⟨hx0, hx1⟩, hxeq⟩ <;> linarith

/-- Nontrivial membership and non-membership witnesses on $\mathbb{C}$ for `planarCantorCarpet`. -/
theorem exists_mem_and_notMem_planarCantorCarpet :
    (∃ z : ℂ, z ∈ planarCantorCarpet) ∧ (∃ z : ℂ, z ∉ planarCantorCarpet) :=
  ⟨⟨0, zero_mem_planarCantorCarpet⟩, ⟨1 / 2, half_notMem_planarCantorCarpet⟩⟩

/-- The planar Cantor carpet $K_{\mathcal{C}}$ is compact in $\mathbb{C}$. -/
theorem isCompact_planarCantorCarpet : IsCompact planarCantorCarpet :=
  isCompact_cantorSet.reProdIm isCompact_cantorSet

/-- The planar Cantor carpet $K_{\mathcal{C}}$ contains at least two distinct points. -/
theorem nontrivial_planarCantorCarpet : planarCantorCarpet.Nontrivial := by
  have hq : ((1 / 4 : ℝ) : ℂ) ∈ planarCantorCarpet := by
    rw [mem_planarCantorCarpet_iff]; exact ⟨quarter_mem_cantorSet, zero_mem_cantorSet⟩
  exact ⟨0, zero_mem_planarCantorCarpet, ((1 / 4 : ℝ) : ℂ), hq, by norm_num⟩

/-- The planar Cantor carpet $K_{\mathcal{C}}$ is purely $1$-unrectifiable. -/
theorem purelyUnrectifiable_one_planarCantorCarpet :
    PurelyUnrectifiable 1 planarCantorCarpet :=
  MeasureTheory.purelyUnrectifiable_one_reProdIm TauCeti.volume_cantorSet TauCeti.volume_cantorSet

private lemma subset_image_linearComb_preCantorSet_prod_of_le {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb2a : b ≤ 2 * a) (n : ℕ) :
    Set.Icc 0 (a + b) ⊆
      (fun p : ℝ × ℝ ↦ a * p.1 + b * p.2) '' (preCantorSet n ×ˢ preCantorSet n) := by
  induction n with
  | zero =>
    rintro t ⟨ht0, htab⟩; rw [preCantorSet_zero]
    rcases eq_or_lt_of_le (add_nonneg ha (ha.trans hab)) with h0 | hpos
    · have ht_eq : t = 0 := le_antisymm (htab.trans h0.symm.le) ht0
      exact ⟨(0, 0), ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩, by dsimp; rw [ht_eq]; ring⟩
    · refine ⟨(t / (a + b), t / (a + b)),
        ⟨⟨div_nonneg ht0 hpos.le, (div_le_one hpos).mpr htab⟩,
          ⟨div_nonneg ht0 hpos.le, (div_le_one hpos).mpr htab⟩⟩, ?_⟩
      dsimp; rw [← add_mul, mul_div_cancel₀ _ hpos.ne']
  | succ n ih =>
    rintro t ⟨ht0, htab⟩
    by_cases h1 : t ≤ (a + b) / 3
    · obtain ⟨⟨x, y⟩, ⟨hx, hy⟩, hxy⟩ := ih (show 3 * t ∈ _ from ⟨by linarith, by linarith⟩)
      refine ⟨(x / 3, y / 3), ⟨Or.inl ⟨x, hx, rfl⟩, Or.inl ⟨y, hy, rfl⟩⟩, ?_⟩
      dsimp at hxy ⊢; linear_combination hxy / 3
    · by_cases h2 : t ≤ (3 * a + b) / 3
      · obtain ⟨⟨x, y⟩, ⟨hx, hy⟩, hxy⟩ :=
          ih (show 3 * t - 2 * a ∈ _ from ⟨by linarith, by linarith⟩)
        refine ⟨((2 + x) / 3, y / 3), ⟨Or.inr ⟨x, hx, rfl⟩, Or.inl ⟨y, hy, rfl⟩⟩, ?_⟩
        dsimp at hxy ⊢; linear_combination hxy / 3
      · by_cases h3 : t ≤ (a + 3 * b) / 3
        · obtain ⟨⟨x, y⟩, ⟨hx, hy⟩, hxy⟩ :=
            ih (show 3 * t - 2 * b ∈ _ from ⟨by linarith, by linarith⟩)
          refine ⟨(x / 3, (2 + y) / 3), ⟨Or.inl ⟨x, hx, rfl⟩, Or.inr ⟨y, hy, rfl⟩⟩, ?_⟩
          dsimp at hxy ⊢; linear_combination hxy / 3
        · obtain ⟨⟨x, y⟩, ⟨hx, hy⟩, hxy⟩ :=
            ih (show 3 * t - 2 * a - 2 * b ∈ _ from ⟨by linarith, by linarith⟩)
          refine ⟨((2 + x) / 3, (2 + y) / 3), ⟨Or.inr ⟨x, hx, rfl⟩, Or.inr ⟨y, hy, rfl⟩⟩, ?_⟩
          dsimp at hxy ⊢; linear_combination hxy / 3

/-- **Pre-Cantor linear-combination interval-filling identity**: whenever $a, b \ge 0$ satisfy
$b \le 2 a$ and $a \le 2 b$, $a\,\mathcal{C}_n + b\,\mathcal{C}_n = [0, a + b]$ for every pre-Cantor
stage $n \in \mathbb{N}$. -/
theorem image_linearComb_preCantorSet_prod {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hb2a : b ≤ 2 * a) (ha2b : a ≤ 2 * b) (n : ℕ) :
    (fun p : ℝ × ℝ ↦ a * p.1 + b * p.2) '' (preCantorSet n ×ˢ preCantorSet n) =
      Set.Icc 0 (a + b) := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
    have hxI := preCantorSet_subset_unitInterval hx
    have hyI := preCantorSet_subset_unitInterval hy
    exact ⟨add_nonneg (mul_nonneg ha hxI.1) (mul_nonneg hb hyI.1), by nlinarith [hxI.2, hyI.2]⟩
  · rcases le_total a b with hab | hba
    · exact subset_image_linearComb_preCantorSet_prod_of_le ha hab hb2a n
    · intro t ht; rw [add_comm a b] at ht
      obtain ⟨⟨y, x⟩, ⟨hy, hx⟩, hyx⟩ :=
        subset_image_linearComb_preCantorSet_prod_of_le hb hba ha2b n ht
      exact ⟨(x, y), ⟨hx, hy⟩, by dsimp at hyx ⊢; linarith⟩

/-- **Exact interval-filling directional projection of `planarCantorCarpet`**: for every angle
$\theta \in \mathbb{R}$ with $\cos\theta \ge 0$, $\sin\theta \ge 0$, $\sin\theta \le 2\cos\theta$,
and $\cos\theta \le 2\sin\theta$, $\pi_\theta(K_{\mathcal{C}}) = [0, \cos\theta + \sin\theta]$. -/
theorem image_lineProjCoord_planarCantorCarpet_of_cos_sin {θ : ℝ}
    (hcos : 0 ≤ Real.cos θ) (hsin : 0 ≤ Real.sin θ)
    (hsin2 : Real.sin θ ≤ 2 * Real.cos θ) (hcos2 : Real.cos θ ≤ 2 * Real.sin θ) :
    lineProjCoord θ '' planarCantorCarpet = Set.Icc 0 (Real.cos θ + Real.sin θ) := by
  let K : ℕ → Set ℂ := fun n ↦ Complex.reProdIm (preCantorSet n) (preCantorSet n)
  have hK_anti : Antitone K := fun m n hmn z hz ↦
    ⟨preCantorSet_antitone hmn hz.1, preCantorSet_antitone hmn hz.2⟩
  have hpre_comp (n : ℕ) : IsCompact (preCantorSet n) :=
    isCompact_Icc.of_isClosed_subset (isClosed_preCantorSet n) preCantorSet_subset_unitInterval
  have hK_comp (n : ℕ) : IsCompact (K n) := (hpre_comp n).reProdIm (hpre_comp n)
  have hK_proj (n : ℕ) : lineProjCoord θ '' K n = Set.Icc 0 (Real.cos θ + Real.sin θ) := by
    rw [← image_linearComb_preCantorSet_prod hcos hsin hsin2 hcos2 n]
    ext t; simp only [Set.mem_image, K, Complex.mem_reProdIm, Prod.exists, Set.mem_prod,
      lineProjCoord_def]
    refine ⟨fun ⟨z, ⟨hzx, hzy⟩, hzt⟩ ↦ ⟨z.re, z.im, ⟨hzx, hzy⟩, by linarith⟩,
      fun ⟨x, y, ⟨hx, hy⟩, hxy⟩ ↦ ⟨(x : ℂ) + (y : ℂ) * Complex.I, ?_, ?_⟩⟩
    · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
        Complex.I_re, mul_zero, Complex.I_im, sub_zero, add_zero, Complex.add_im,
        Complex.mul_im, mul_one, zero_add]
      exact ⟨hx, hy⟩
    · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
        Complex.I_re, mul_zero, Complex.I_im, sub_zero, add_zero, Complex.add_im,
        Complex.mul_im, mul_one, zero_add]
      linarith
  rw [planarCantorCarpet_eq_iInter_preCantorSet,
    image_lineProjCoord_iInter_of_antitone_isCompact hK_anti hK_comp θ]
  simp_rw [hK_proj]; exact Set.iInter_const _

/-- Extended-real Favard length of the planar Cantor carpet is strictly positive. -/
theorem favardLengthENNReal_planarCantorCarpet_pos :
    0 < favardLengthENNReal planarCantorCarpet := by
  let J : Set ℝ := Set.Ioo 0 Real.pi ∩
    {θ : ℝ | 1 / 2 < Real.cos θ ∧ 1 / 2 < Real.sin θ ∧
      Real.sin θ < 2 * Real.cos θ ∧ Real.cos θ < 2 * Real.sin θ}
  have hJ_open : IsOpen J := isOpen_Ioo.inter
    ((isOpen_lt continuous_const Real.continuous_cos).inter
      ((isOpen_lt continuous_const Real.continuous_sin).inter
        ((isOpen_lt Real.continuous_sin (continuous_const.mul Real.continuous_cos)).inter
          (isOpen_lt Real.continuous_cos (continuous_const.mul Real.continuous_sin)))))
  have hpi4 : Real.pi / 4 ∈ J := by
    have hsqrt : (1 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt zero_le_one]; norm_num
    refine ⟨⟨by positivity, by linarith [Real.pi_pos]⟩, ?_⟩
    rw [Set.mem_ofPred_eq, Real.cos_pi_div_four, Real.sin_pi_div_four]
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hJ_pos : 0 < volume J := hJ_open.measure_pos volume ⟨Real.pi / 4, hpi4⟩
  have hJ_sub : J ⊆ Set.Icc 0 Real.pi := Set.inter_subset_left.trans Set.Ioo_subset_Icc_self
  have hind_le : ∀ θ : ℝ,
      J.indicator (1 : ℝ → ℝ≥0∞) θ ≤ volume (lineProjCoord θ '' planarCantorCarpet) := fun θ ↦ by
    by_cases hθ : θ ∈ J
    · rw [Set.indicator_of_mem hθ, Pi.one_apply]
      obtain ⟨-, hc, hs, hs2, hc2⟩ := hθ
      rw [image_lineProjCoord_planarCantorCarpet_of_cos_sin (by linarith) (by linarith)
        hs2.le hc2.le, Real.volume_Icc, sub_zero, ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    · rw [Set.indicator_of_notMem hθ]; exact bot_le
  have hlint_pos : 0 < ∫⁻ θ in Set.Icc 0 Real.pi,
      volume (lineProjCoord θ '' planarCantorCarpet) := calc
    0 < volume J := hJ_pos
    _ = ∫⁻ θ in Set.Icc 0 Real.pi, J.indicator (1 : ℝ → ℝ≥0∞) θ := by
        rw [lintegral_indicator_one hJ_open.measurableSet,
          Measure.restrict_apply hJ_open.measurableSet, Set.inter_eq_left.mpr hJ_sub]
    _ ≤ ∫⁻ θ in Set.Icc 0 Real.pi, volume (lineProjCoord θ '' planarCantorCarpet) :=
        lintegral_mono hind_le
  rw [favardLengthENNReal_def]
  exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (inv_pos.mpr Real.pi_pos)).ne' hlint_pos.ne'

/-- **Positive Favard length of the planar Cantor carpet**: $\mathrm{Fav}(K_{\mathcal{C}}) > 0$,
demonstrating sharpness of the $\mathcal{H}^1(E) < \infty$ hypothesis in Besicovitch's planar
projection theorem. -/
theorem favardLength_planarCantorCarpet_pos : 0 < favardLength planarCantorCarpet := by
  rw [favardLength_def]
  exact ENNReal.toReal_pos favardLengthENNReal_planarCantorCarpet_pos.ne'
    (favardLengthENNReal_ne_top_of_isCompact isCompact_planarCantorCarpet)

/-- **Infinite $1$-dimensional Hausdorff measure of the planar Cantor carpet**:
$\mathcal{H}^1(K_{\mathcal{C}}) = \infty$. -/
theorem hausdorffMeasure_one_planarCantorCarpet : μH[1] planarCantorCarpet = ⊤ := by
  by_contra hne_top
  exact favardLengthENNReal_planarCantorCarpet_pos.ne'
    (favardLengthENNReal_eq_zero_of_purelyUnrectifiable
      purelyUnrectifiable_one_planarCantorCarpet (lt_top_iff_ne_top.mpr hne_top))

end WitnessesAndCantorCarpet
