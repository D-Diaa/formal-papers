module

public import PaperLib.Geometry.Convex.ConvolutionBody.Basic

import PaperLib.Analysis.Calculus.HermiteGenocchi.Basic
import PaperLib.Geometry.Convex.Soltan.Basic
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Minkowski Gauge Bounds and the Two-Body Simplex Characterization

Coordinate-free theory of Minkowski gauge bounds on cross covariograms and the
Alonso-Gutiérrez–Jiménez–Villa two-body simplex characterization for $\theta$-convolution bodies in
finite-dimensional real inner product spaces:

- **Two-body homothety inclusion and Minkowski gauge representation**:
  `PaperLib.Convex.vadd_smul_inter_neg_subset_inter_vadd_neg` and
  `PaperLib.Convex.gauge_add_mem_Icc_and_exists_smul_eq`.
- **Minkowski gauge lower bound**:
  `PaperLib.Convex.maxOverlap_mul_one_sub_gauge_pow_le_crossCovariogram`
  establishing $M(K, L)(1 - \mathrm{gauge}_{K + L}(z))^{\dim E} \le g_{K, L}(z)$ on $K + L$
  whenever $M(K, L) = g_{K, L}(0)$.
- **Two-body simplex characterization**: pairwise equivalences among
  (1) $K +_\theta L = (1 - \theta^{1/\dim E})(K + L)$ for all $\theta \in [0, 1]$,
  (2) $K +_\theta L = (1 - \theta^{1/\dim E})(K + L)$ for all $\theta \in [0, 1)$,
  (3) $M(K, L) = g_{K, L}(0)$ and
      $g_{K, L}(z) = M(K, L)(1 - \mathrm{gauge}_{K + L}(z))^{\dim E}$ on $K + L$, and
  (4) $K = -L$ and `Convex.IsSimplex K`, via Soltan's homothetic intersection theorem and unique
      maximum-overlap rigidity.
- **Two-dimensional simplex and unit-square witnesses**: explicit positive witness on
  $\Delta_2 = \mathrm{fullSimplex}\;2 \subseteq \mathbb{R}^2$ and $-\Delta_2$, and explicit
  negative witness on the unit square $Q = [0, 1]^2 \subseteq \mathbb{R}^2$ and $-Q$.

## Main declarations

- **Two-body homothety & gauge representation**:
  `PaperLib.Convex.vadd_smul_inter_neg_subset_inter_vadd_neg`,
  `PaperLib.Convex.gauge_add_mem_Icc_and_exists_smul_eq`.
- **Minkowski gauge lower bound**:
  `PaperLib.Convex.maxOverlap_mul_one_sub_gauge_pow_le_crossCovariogram`.
- **Two-body simplex characterization**:
  `PaperLib.Convex.thetaConvolutionBody_neg_right_of_isSimplex`,
  `PaperLib.Convex.thetaConvolutionBody_eq_one_sub_rpow_smul_add_iff_eq_neg_and_isSimplex`,
  `PaperLib.Convex.thetaConvolutionBody_eq_one_sub_rpow_smul_add_on_Ico_iff_eq_neg_and_isSimplex`,
  `PaperLib.Convex.crossCovariogram_eq_maxOverlap_mul_one_sub_gauge_pow_iff_eq_neg_and_isSimplex`,
  `PaperLib.Convex.thetaConvolutionBody_eq_one_sub_rpow_smul_add_iff_on_Ico`,
  `PaperLib.Convex.thetaConvolutionBody_eq_one_sub_rpow_smul_add_iff_crossCovariogram_eq`,
  `PaperLib.Convex.thetaConvolutionBody_eq_one_sub_rpow_smul_add_on_Ico_iff_crossCovariogram_eq`.
- **Concrete 2D simplex & unit-square witnesses**:
  `PaperLib.Convex.thetaConvolutionBody_fullSimplex_two_neg`,
  `PaperLib.Convex.crossCovariogram_fullSimplex_two_neg`,
  `PaperLib.Convex.fullSimplex_two_isSimplex_and_crossCovariogram_eq`,
  `PaperLib.Convex.unitSquare_gauge_and_crossCovariogram_neg`,
  `PaperLib.Convex.unitSquare_crossCovariogram_gt_maxOverlap_mul_one_sub_gauge_sq`,
  `PaperLib.Convex.unitSquare_thetaConvolutionBody_half_ne_one_sub_rpow_smul`.

## References

- C. A. Rogers and G. C. Shephard, *The difference body of a convex body*, Arch. Math. (1957).
  DOI: `10.1007/bf01899997`.
- M. Schmuckenschläger, *The distribution function of the convolution square of a convex symmetric
  body in $\mathbb{R}^n$*, Israel J. Math. (1992). DOI: `10.1007/bf02808061`.
- R. J. Gardner, *Geometric Tomography*, 2nd ed., Cambridge University Press, 2006.
  DOI: `10.1017/cbo9781107341029`.
- R. Schneider, *Convex Bodies: The Brunn–Minkowski Theory*, 2nd ed., Cambridge University Press,
  2013. DOI: `10.1017/cbo9781139003858`.
-/

public section

open Convex Filter MeasureTheory Metric Module Set
open scoped ENNReal Pointwise Topology

namespace PaperLib.Convex

/-! ### 1. Two-body homothety inclusion and Minkowski gauge representation -/

private lemma mem_vadd_neg_iff_sub_mem {E : Type*} [AddCommGroup E] (z y : E) (L : Set E) :
    y ∈ z +ᵥ (-L) ↔ z - y ∈ L := by
  rw [mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, Set.mem_neg, neg_add, neg_neg, ← sub_eq_add_neg]

section HomothetyInclusion

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- **Two-body homothety inclusion**: for convex sets `K, L ⊆ E`, `t ∈ [0, 1]`, `p ∈ K`, and
`q ∈ L`, the positive-or-degenerate homothet `t • p +ᵥ (1 - t) • (K ∩ (-L))` is contained in
`K ∩ ((t • (p + q)) +ᵥ (-L))`. -/
theorem vadd_smul_inter_neg_subset_inter_vadd_neg {K L : Set E}
    (hK : Convex ℝ K) (hL : Convex ℝ L) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    {p q : E} (hp : p ∈ K) (hq : q ∈ L) :
    (t • p) +ᵥ (1 - t) • (K ∩ (-L)) ⊆ K ∩ ((t • (p + q)) +ᵥ (-L)) := by
  rintro _ ⟨_, ⟨w, ⟨hwK, hwL⟩, rfl⟩, rfl⟩
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  have hsum : t + (1 - t) = 1 := add_sub_cancel t 1
  refine ⟨by simpa [vadd_eq_add] using hK hp hwK ht.1 h1t hsum,
    (mem_vadd_neg_iff_sub_mem _ _ _).mpr ?_⟩
  rw [Set.mem_neg] at hwL
  rw [show t • (p + q) - (t • p +ᵥ (1 - t) • w) = t • q + (1 - t) • (-w) by
    simp only [vadd_eq_add]; module]
  exact hL hq hwL ht.1 h1t hsum

end HomothetyInclusion

section GaugeRepresentation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- For compact convex sets `K, L ⊆ E` with `0 ∈ K + L` and any `z ∈ K + L`, the Minkowski gauge
`gauge (K + L) z` lies in `[0, 1]` and `z = gauge (K + L) z • (p + q)` for some `p ∈ K` and
`q ∈ L`. -/
theorem gauge_add_mem_Icc_and_exists_smul_eq {K L : Set E}
    (hK_cpt : IsCompact K) (hK_conv : Convex ℝ K)
    (hL_cpt : IsCompact L) (hL_conv : Convex ℝ L) (h0 : (0 : E) ∈ K + L)
    {z : E} (hz : z ∈ K + L) :
    gauge (K + L) z ∈ Set.Icc (0 : ℝ) 1 ∧
      ∃ p ∈ K, ∃ q ∈ L, z = gauge (K + L) z • (p + q) := by
  set t : ℝ := gauge (K + L) z
  have ht_mem : t ∈ Set.Icc (0 : ℝ) 1 := ⟨gauge_nonneg z, gauge_le_one_of_mem hz⟩
  refine ⟨ht_mem, ?_⟩
  have hKL_cpt : IsCompact (K + L) := hK_cpt.add hL_cpt
  have hstar : StarConvex ℝ 0 (K + L) := (hK_conv.add hL_conv).starConvex h0
  have hS_ne : {r ∈ Set.Ioi (0 : ℝ) | z ∈ r • (K + L)}.Nonempty :=
    ⟨1, zero_lt_one, by simpa using hz⟩
  have hinv_mem : ∀ {r : ℝ}, t < r → r⁻¹ • z ∈ K + L := fun {r} htr ↦ by
    rw [show t = sInf {s ∈ Set.Ioi (0 : ℝ) | z ∈ s • (K + L)} from gauge_def] at htr
    obtain ⟨s, ⟨hs_pos, hzs⟩, hsr⟩ := exists_lt_of_csInf_lt hS_ne htr
    have hr_pos : 0 < r := hs_pos.trans hsr
    have hsz : s⁻¹ • z ∈ K + L := (Set.mem_smul_set_iff_inv_smul_mem₀ hs_pos.ne' _ _).mp hzs
    have hdiv0 : 0 ≤ s / r := (div_pos hs_pos hr_pos).le
    have hdiv1 : s / r ≤ 1 := (div_le_one hr_pos).mpr hsr.le
    have hsm := hstar hsz (sub_nonneg.mpr hdiv1) hdiv0 (sub_add_cancel 1 (s / r))
    simpa [smul_smul, div_mul_eq_mul_div, mul_inv_cancel₀ hs_pos.ne', one_div] using hsm
  rcases ht_mem.1.eq_or_lt with ht0 | ht_pos
  · obtain ⟨R, hR⟩ := hKL_cpt.isBounded.subset_closedBall (0 : E)
    have hz0 : z = 0 := by
      by_contra hzne
      have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hzne
      set R' : ℝ := max R 1
      have hR'_pos : 0 < R' := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
      set r : ℝ := ‖z‖ / (2 * R')
      have hr_pos : 0 < r := div_pos hzn (by positivity)
      have hmem := hR (hinv_mem (ht0.symm.trans_lt hr_pos))
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le)] at hmem
      have hle : r⁻¹ * ‖z‖ ≤ R' := hmem.trans (le_max_left R 1)
      have hval : r⁻¹ * ‖z‖ = 2 * R' := by
        dsimp [r]; field_simp [hzn.ne', hR'_pos.ne']
      linarith
    obtain ⟨p, hp, q, hq, _⟩ := Set.mem_add.mp h0
    exact ⟨p, hp, q, hq, by rw [hz0, ← ht0, zero_smul]⟩
  · have hseq_mem (k : ℕ) : (t + 1 / ((k : ℝ) + 1))⁻¹ • z ∈ K + L :=
      hinv_mem (lt_add_of_pos_right t (by positivity))
    have hlim : Tendsto (fun k : ℕ ↦ t + 1 / ((k : ℝ) + 1)) atTop (𝓝 t) := by
      simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have htend : Tendsto (fun k : ℕ ↦ (t + 1 / ((k : ℝ) + 1))⁻¹ • z) atTop (𝓝 (t⁻¹ • z)) :=
      (hlim.inv₀ ht_pos.ne').smul tendsto_const_nhds
    have ht_in : t⁻¹ • z ∈ K + L :=
      hKL_cpt.isClosed.mem_of_tendsto htend (Eventually.of_forall hseq_mem)
    obtain ⟨p, hp, q, hq, hpq⟩ := Set.mem_add.mp ht_in
    exact ⟨p, hp, q, hq, by rw [hpq, smul_inv_smul₀ ht_pos.ne']⟩

end GaugeRepresentation

/-! ### 2. Minkowski gauge lower bound and two-body simplex characterization -/

section SimplexCharacterization

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Minkowski gauge lower bound on the cross covariogram**: in positive dimension, if
full-dimensional convex bodies `K, L ⊆ E` satisfy `maxOverlap K L = crossCovariogram K L 0`, then
$M(K, L)(1 - \mathrm{gauge}_{K + L}(z))^{\dim E} \le g_{K, L}(z)$ for every $z \in K + L$. -/
theorem maxOverlap_mul_one_sub_gauge_pow_le_crossCovariogram (hn : 0 < Module.finrank ℝ E)
    {K L : Set E} (hK : IsConvexBody K) (hL : IsConvexBody L)
    (hmax : maxOverlap K L = crossCovariogram K L 0) {z : E} (hz : z ∈ K + L) :
    maxOverlap K L * (1 - gauge (K + L) z) ^ (Module.finrank ℝ E) ≤
      crossCovariogram K L z := by
  have h0 : (0 : E) ∈ K + L :=
    interior_subset (zero_mem_interior_add_of_maxOverlap_eq_zero hK hL hmax)
  obtain ⟨ht, p, hp, q, hq, hzeq⟩ :=
    gauge_add_mem_Icc_and_exists_smul_eq hK.isCompact hK.convex hL.isCompact hL.convex h0 hz
  set t : ℝ := gauge (K + L) z
  rcases ht.2.eq_or_lt with ht1 | ht_lt
  · rw [ht1, sub_self, zero_pow hn.ne', mul_zero]
    exact crossCovariogram_nonneg K L z
  · have hsub : (t • p) +ᵥ (1 - t) • (K ∩ (-L)) ⊆ K ∩ (z +ᵥ (-L)) := by
      rw [hzeq]
      exact vadd_smul_inter_neg_subset_inter_vadd_neg hK.convex hL.convex ht hp hq
    have hvol : volume.real ((t • p) +ᵥ (1 - t) • (K ∩ (-L))) =
        maxOverlap K L * (1 - t) ^ (Module.finrank ℝ E) := by
      rw [measureReal_def, measure_vadd, ← measureReal_def,
        volumeReal_smul_nonneg (sub_pos.mpr ht_lt).le, ← crossCovariogram_zero, ← hmax, mul_comm]
    rw [crossCovariogram_def, ← hvol]
    exact measureReal_mono hsub
      (ne_top_of_le_ne_top hK.volume_ne_top (measure_mono inter_subset_left))

/-- Explicit $\theta$-convolution body formula for a simplex `K` and its reflection `-K`: in
positive dimension, for every $\theta \in [0, 1]$,
$K +_\theta (-K) = (1 - \theta^{1/\dim E})(K - K)$. -/
theorem thetaConvolutionBody_neg_right_of_isSimplex (hn : 0 < Module.finrank ℝ E) {K : Set E}
    (hK : IsSimplex K) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    thetaConvolutionBody θ K (-K) =
      (1 - θ ^ (1 / (Module.finrank ℝ E : ℝ))) • (K - K) := by
  have hsup := (isSimplex_iff_superlevel_covariogram hn hK.isCompact hK.convex
    hK.nonempty_interior).mp hK θ hθ
  rw [hsup, thetaConvolutionBody_def, ← sub_eq_add_neg,
    maxOverlap_neg_right hK.isCompact.measure_lt_top.ne]
  ext z
  simp only [Set.mem_sep_iff, crossCovariogram_neg_right]

private lemma imp_four_one (hn : 0 < Module.finrank ℝ E) {K L : Set E}
    (h : K = -L ∧ IsSimplex K) :
    ∀ θ ∈ Set.Icc (0 : ℝ) 1,
      thetaConvolutionBody θ K L =
        (1 - θ ^ (1 / (Module.finrank ℝ E : ℝ))) • (K + L) := by
  obtain ⟨hKL, hK_simp⟩ := h
  have hLK : L = -K := by rw [hKL, neg_neg]
  intro θ hθ
  rw [hLK, ← sub_eq_add_neg]
  exact thetaConvolutionBody_neg_right_of_isSimplex hn hK_simp hθ

private lemma imp_two_three (hn : 0 < Module.finrank ℝ E) {K L : Set E}
    (hK : IsConvexBody K) (hL : IsConvexBody L)
    (hIco : ∀ θ ∈ Set.Ico (0 : ℝ) 1,
      thetaConvolutionBody θ K L =
        (1 - θ ^ (1 / (Module.finrank ℝ E : ℝ))) • (K + L)) :
    maxOverlap K L = crossCovariogram K L 0 ∧
      ∀ z ∈ K + L,
        crossCovariogram K L z =
          maxOverlap K L * (1 - gauge (K + L) z) ^ (Module.finrank ℝ E) := by
  set n : ℕ := Module.finrank ℝ E
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  obtain ⟨z₀, hz₀_add, hz₀_eq⟩ := exists_mem_add_crossCovariogram_eq_maxOverlap hK hL
  obtain ⟨R, hR⟩ := (hK.add hL).isBounded.subset_closedBall (0 : E)
  have hz₀_zero : z₀ = 0 := by
    by_contra hz₀_ne
    have hzn : 0 < ‖z₀‖ := norm_pos_iff.mpr hz₀_ne
    set R' : ℝ := max R 1
    have hR'_pos : 0 < R' := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
    set s : ℝ := min 1 (‖z₀‖ / (2 * R'))
    have hs_pos : 0 < s := lt_min zero_lt_one (div_pos hzn (by positivity))
    have hs_le1 : s ≤ 1 := min_le_left _ _
    set θ : ℝ := (1 - s) ^ n
    have hθ0 : 0 ≤ θ := pow_nonneg (sub_nonneg.mpr hs_le1) _
    have hθ1 : θ < 1 := pow_lt_one₀ (sub_nonneg.mpr hs_le1) (by linarith) hn.ne'
    have hz₀_mem : z₀ ∈ thetaConvolutionBody θ K L := mem_thetaConvolutionBody_iff.mpr ⟨hz₀_add, by
      rw [hz₀_eq]
      exact (mul_le_mul_of_nonneg_right hθ1.le (maxOverlap_nonneg K L)).trans_eq (one_mul _)⟩
    rw [hIco θ ⟨hθ0, hθ1⟩] at hz₀_mem
    have hrpow : 1 - θ ^ (1 / (n : ℝ)) = s := by
      dsimp [θ]
      rw [one_div, Real.pow_rpow_inv_natCast (sub_nonneg.mpr hs_le1) hn.ne', sub_sub_cancel]
    rw [hrpow] at hz₀_mem
    obtain ⟨w, hw, hwz⟩ := hz₀_mem
    have hnorm : ‖z₀‖ ≤ s * R' := by
      rw [← hwz, norm_smul, Real.norm_of_nonneg hs_pos.le]
      exact mul_le_mul_of_nonneg_left
        ((mem_closedBall_zero_iff.mp (hR hw)).trans (le_max_left R 1)) hs_pos.le
    have hsR : s * R' ≤ ‖z₀‖ / 2 := by
      calc s * R' ≤ (‖z₀‖ / (2 * R')) * R' :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) hR'_pos.le
        _ = ‖z₀‖ / 2 := by field_simp [hR'_pos.ne']
    linarith
  have hmax : maxOverlap K L = crossCovariogram K L 0 := by rw [← hz₀_eq, hz₀_zero]
  refine ⟨hmax, fun z hz ↦ le_antisymm ?_
    (maxOverlap_mul_one_sub_gauge_pow_le_crossCovariogram hn hK hL hmax hz)⟩
  set M : ℝ := maxOverlap K L
  have hM : 0 < M := maxOverlap_pos hK hL
  set b : ℝ := (1 - gauge (K + L) z) ^ n
  have hgz_le : gauge (K + L) z ≤ 1 := gauge_le_one_of_mem hz
  have hb0 : 0 ≤ b := pow_nonneg (sub_nonneg.mpr hgz_le) _
  by_contra! hlt
  set a : ℝ := crossCovariogram K L z / M
  have hba : b < a := (lt_div_iff₀ hM).mpr (by simpa [mul_comm] using hlt)
  have ha1 : a ≤ 1 := (div_le_one hM).mpr (crossCovariogram_le_maxOverlap hK.volume_ne_top L z)
  set θ : ℝ := (b + a) / 2
  have hθ0 : 0 ≤ θ := by dsimp [θ]; linarith
  have hθ1 : θ < 1 := by dsimp [θ]; linarith
  have hθa : θ * M ≤ crossCovariogram K L z :=
    (le_div_iff₀ hM).mp (by dsimp [θ]; linarith)
  have hz_mem : z ∈ thetaConvolutionBody θ K L := mem_thetaConvolutionBody_iff.mpr ⟨hz, hθa⟩
  rw [hIco θ ⟨hθ0, hθ1⟩] at hz_mem
  have h1θ : 0 ≤ 1 - θ ^ (1 / (n : ℝ)) :=
    sub_nonneg.mpr (Real.rpow_le_one hθ0 hθ1.le (by positivity))
  have hgle : gauge (K + L) z ≤ 1 - θ ^ (1 / (n : ℝ)) := gauge_le_of_mem h1θ hz_mem
  have hrpow_le : θ ^ (1 / (n : ℝ)) ≤ 1 - gauge (K + L) z := by linarith
  have hpow := pow_le_pow_left₀ (Real.rpow_nonneg hθ0 _) hrpow_le n
  rw [← Real.rpow_natCast, ← Real.rpow_mul hθ0, one_div_mul_cancel hn_pos.ne',
    Real.rpow_one] at hpow
  have hbθ : b < θ := by dsimp [θ]; linarith
  exact hbθ.not_ge hpow

private lemma imp_three_four (hn : 0 < Module.finrank ℝ E) {K L : Set E}
    (hK : IsConvexBody K) (hL : IsConvexBody L)
    (h : maxOverlap K L = crossCovariogram K L 0 ∧
      ∀ z ∈ K + L,
        crossCovariogram K L z =
          maxOverlap K L * (1 - gauge (K + L) z) ^ (Module.finrank ℝ E)) :
    K = -L ∧ IsSimplex K := by
  obtain ⟨hmax, hcov⟩ := h
  set n : ℕ := Module.finrank ℝ E
  have h0_int : (0 : E) ∈ interior (K + L) :=
    zero_mem_interior_add_of_maxOverlap_eq_zero hK hL hmax
  have h0 : (0 : E) ∈ K + L := interior_subset h0_int
  have hS_int : (interior (K ∩ (-L))).Nonempty :=
    nonempty_interior_inter_neg_of_maxOverlap_eq_zero hK hL hmax
  have h_hom : ∀ z : E, (interior (K ∩ (z +ᵥ (-L)))).Nonempty →
      ∃ v : E, ∃ r : ℝ, 0 < r ∧ K ∩ (z +ᵥ (-L)) = v +ᵥ r • (K ∩ (-L)) := fun z hz_int ↦ by
    have hB_body : IsConvexBody (K ∩ (z +ᵥ (-L))) :=
      ⟨hK.convex.inter (hL.convex.neg.vadd z), hK.isCompact.inter (hL.isCompact.neg.vadd z),
        hz_int⟩
    have hg_pos : 0 < crossCovariogram K L z := by
      rw [crossCovariogram_def]; exact hB_body.volumeReal_pos
    have hz_in_int : z ∈ interior (K + L) := by
      rw [← support_crossCovariogram_eq_interior_add hK hL]; exact hg_pos.ne'
    have hz_add : z ∈ K + L := interior_subset hz_in_int
    obtain ⟨ht, p, hp, q, hq, hzeq⟩ :=
      gauge_add_mem_Icc_and_exists_smul_eq hK.isCompact hK.convex hL.isCompact hL.convex h0 hz_add
    set t : ℝ := gauge (K + L) z
    have ht_ne1 : t ≠ 1 := fun ht1 ↦ by
      have h0_cov := hcov z hz_add
      change crossCovariogram K L z = maxOverlap K L * (1 - t) ^ n at h0_cov
      rw [ht1, sub_self, zero_pow hn.ne', mul_zero] at h0_cov
      linarith
    have hr : 0 < 1 - t := sub_pos.mpr (ht.2.lt_of_ne ht_ne1)
    have hsub : (t • p) +ᵥ (1 - t) • (K ∩ (-L)) ⊆ K ∩ (z +ᵥ (-L)) := by
      rw [hzeq]
      exact vadd_smul_inter_neg_subset_inter_vadd_neg hK.convex hL.convex ht hp hq
    have hvol_le : volume.real (K ∩ (z +ᵥ (-L))) ≤
        volume.real ((t • p) +ᵥ (1 - t) • (K ∩ (-L))) := by
      rw [← crossCovariogram_def, hcov z hz_add, measureReal_def, measure_vadd, ← measureReal_def,
        volumeReal_smul_nonneg hr.le, ← crossCovariogram_zero, ← hmax, mul_comm]
    have heq := eq_of_subset_of_volume_real_le
      (((hK.isCompact.inter hL.isCompact.neg).smul (1 - t)).vadd (t • p)).isClosed
      hB_body.convex (IsHomotheticSet.nonempty_interior ⟨t • p, 1 - t, hr, rfl⟩ hS_int)
      hsub hB_body.isBounded hvol_le
    exact ⟨t • p, 1 - t, hr, heq.symm⟩
  obtain ⟨⟨s₁, hs₁⟩, _, a, r, hr, hnegL⟩ :=
    exists_simplex_and_homothetic_of_forall_inter_vsub_homothetic
      hK.isCompact hK.convex hL.isCompact hL.convex hS_int h_hom
  have hK_simp : IsSimplex K := isSimplex_iff_of_finiteDimensional.mpr ⟨s₁, hs₁⟩
  have huniq : ∀ z ∈ K + L, crossCovariogram K L z = maxOverlap K L → z = 0 := fun z hz heq ↦ by
    obtain ⟨ht, p, _, q, _, hzeq⟩ :=
      gauge_add_mem_Icc_and_exists_smul_eq hK.isCompact hK.convex hL.isCompact hL.convex h0 hz
    have hM : 0 < maxOverlap K L := maxOverlap_pos hK hL
    have hpow1 : (1 - gauge (K + L) z) ^ n = 1 := by
      have h1 := (hcov z hz).symm.trans heq
      exact mul_left_cancel₀ hM.ne' (h1.trans (mul_one _).symm)
    have hg0 : gauge (K + L) z = 0 := by
      by_contra hg_ne
      have hg_pos : 0 < gauge (K + L) z := ht.1.lt_of_ne' hg_ne
      have hlt1 : (1 - gauge (K + L) z) ^ n < 1 :=
        pow_lt_one₀ (sub_nonneg.mpr ht.2) (by linarith) hn.ne'
      linarith
    rw [hzeq, hg0, zero_smul]
  have hmem_add_of_inter : ∀ {z y : E}, y ∈ K ∩ (z +ᵥ (-L)) → z ∈ K + L :=
    fun {z y} ⟨hyK, hyL⟩ ↦ ⟨y, hyK, z - y, (mem_vadd_neg_iff_sub_mem z y L).mp hyL,
      add_sub_cancel y z⟩
  have : Nontrivial E := Module.nontrivial_of_finrank_pos hn
  obtain ⟨x₀, hx₀_int⟩ := hK.nonempty_interior
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x₀ hx₀_int
  obtain ⟨u, hu⟩ := exists_ne (0 : E)
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  set x₁ : E := x₀ + (ε / (2 * ‖u‖)) • u
  have hx₀ : x₀ ∈ K := interior_subset hx₀_int
  have hx₁ : x₁ ∈ K := interior_subset <| hball <| by
    rw [Metric.mem_ball, dist_eq_norm, show x₁ - x₀ = (ε / (2 * ‖u‖)) • u by dsimp [x₁]; abel,
      norm_smul, Real.norm_of_nonneg (by positivity)]
    have hval : ε / (2 * ‖u‖) * ‖u‖ = ε / 2 := by field_simp [hu_pos.ne']
    linarith
  have hx_diff : x₀ - x₁ ≠ 0 := fun hdiff ↦ hu <| by
    have hsm : (ε / (2 * ‖u‖)) • u = 0 := by
      have := sub_eq_zero.mp hdiff; dsimp [x₁] at this
      calc (ε / (2 * ‖u‖)) • u = (x₀ + (ε / (2 * ‖u‖)) • u) - x₀ := by abel
        _ = x₀ - x₀ := by rw [← this]
        _ = 0 := sub_self x₀
    exact (smul_eq_zero.mp hsm).resolve_left (div_pos hε (by positivity)).ne'
  refine ⟨?_, hK_simp⟩
  rcases le_or_gt 1 r with hr1 | hr_lt1
  · have hz_zero : ∀ x ∈ K, -a - (r - 1) • x = 0 := fun x hx ↦ by
      set zx : E := -a - (r - 1) • x
      have hsub : K ⊆ zx +ᵥ (-L) := fun y hy ↦ by
        rw [hnegL, vadd_vadd]
        have hrinv_le : r⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hr1
        have hcomb : r⁻¹ • y + (1 - r⁻¹) • x ∈ K :=
          hK.convex hy hx (inv_pos.mpr hr).le (sub_nonneg.mpr hrinv_le) (add_sub_cancel _ 1)
        refine ⟨r • (r⁻¹ • y + (1 - r⁻¹) • x), ⟨_, hcomb, rfl⟩, ?_⟩
        dsimp [zx]
        rw [smul_add, smul_smul, mul_inv_cancel₀ hr.ne', one_smul, smul_smul,
          mul_sub, mul_one, mul_inv_cancel₀ hr.ne']
        abel
      have hzx_add : zx ∈ K + L := hmem_add_of_inter ⟨hx, hsub hx⟩
      have hcov_zx : crossCovariogram K L zx = maxOverlap K L := by
        have hv : crossCovariogram K L zx = volume.real K := by
          rw [crossCovariogram_def, inter_eq_left.mpr hsub]
        exact le_antisymm (crossCovariogram_le_maxOverlap hK.volume_ne_top L zx)
          (hv ▸ maxOverlap_le_left hK.volume_ne_top L)
      exact huniq zx hzx_add hcov_zx
    have h0 := hz_zero x₀ hx₀
    have h1 := hz_zero x₁ hx₁
    have hr_sub : (r - 1) • (x₀ - x₁) = 0 := by
      calc (r - 1) • (x₀ - x₁) = (-a - (r - 1) • x₁) - (-a - (r - 1) • x₀) := by module
        _ = 0 := by rw [h0, h1, sub_self]
    have hr_eq : r = 1 := sub_eq_zero.mp ((smul_eq_zero.mp hr_sub).resolve_right hx_diff)
    have ha_eq : a = 0 := by
      rw [hr_eq, sub_self, zero_smul, sub_zero, neg_eq_zero] at h0; exact h0
    rw [hnegL, ha_eq, hr_eq, one_smul, zero_vadd]
  · exfalso
    have hz_zero : ∀ x ∈ K, -a + (1 - r) • x = 0 := fun x hx ↦ by
      set zx : E := -a + (1 - r) • x
      have hsub : zx +ᵥ (-L) ⊆ K := by
        rw [hnegL, vadd_vadd]
        rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
        have hcomb : zx + a = (1 - r) • x := by dsimp [zx]; abel
        dsimp only
        rw [vadd_eq_add, hcomb]
        exact hK.convex hx hy (sub_pos.mpr hr_lt1).le hr.le (sub_add_cancel 1 r)
      have hx_in : x ∈ zx +ᵥ (-L) := by
        rw [hnegL, vadd_vadd]
        refine ⟨r • x, ⟨x, hx, rfl⟩, ?_⟩
        dsimp [zx]; module
      have hzx_add : zx ∈ K + L := hmem_add_of_inter ⟨hx, hx_in⟩
      have hcov_zx : crossCovariogram K L zx = maxOverlap K L := by
        have hv : crossCovariogram K L zx = volume.real L := by
          rw [crossCovariogram_def, inter_eq_right.mpr hsub, measureReal_def, measure_vadd,
            ← measureReal_def, volumeReal_neg]
        have hle_right : maxOverlap K L ≤ volume.real L := by
          rw [maxOverlap_def]
          refine csSup_le ⟨crossCovariogram K L 0, 0, rfl⟩ ?_
          rintro _ ⟨w, rfl⟩
          have hw_vol : volume.real (w +ᵥ (-L)) = volume.real L := by
            rw [measureReal_def, measure_vadd, ← measureReal_def, volumeReal_neg]
          have hw_fin : volume (w +ᵥ (-L)) ≠ ⊤ := by
            rw [measure_vadd, show -L = (-1 : ℝ) • L by ext; simp, Measure.addHaar_smul]
            exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hL.volume_ne_top
          rw [crossCovariogram_def, ← hw_vol]
          exact measureReal_mono inter_subset_right hw_fin
        exact le_antisymm (crossCovariogram_le_maxOverlap hK.volume_ne_top L zx)
          (hv ▸ hle_right)
      exact huniq zx hzx_add hcov_zx
    have h0 := hz_zero x₀ hx₀
    have h1 := hz_zero x₁ hx₁
    have hr_sub : (1 - r) • (x₀ - x₁) = 0 := by
      calc (1 - r) • (x₀ - x₁) = (-a + (1 - r) • x₀) - (-a + (1 - r) • x₁) := by module
        _ = 0 := by rw [h0, h1, sub_self]
    have hr_eq : 1 - r = 0 := (smul_eq_zero.mp hr_sub).resolve_right hx_diff
    linarith

/-- **Alonso-Gutiérrez–Jiménez–Villa two-body simplex characterization (`[0, 1]` form)**: for
full-dimensional convex bodies `K, L ⊆ E` in positive dimension,
$K +_\theta L = (1 - \theta^{1/\dim E})(K + L)$ holds for all $\theta \in [0, 1]$ if and only if
$K = -L$ and `K` is a simplex. -/
theorem thetaConvolutionBody_eq_one_sub_rpow_smul_add_iff_eq_neg_and_isSimplex
    (hn : 0 < Module.finrank ℝ E) {K L : Set E} (hK : IsConvexBody K) (hL : IsConvexBody L) :
    (∀ θ ∈ Set.Icc (0 : ℝ) 1,
      thetaConvolutionBody θ K L =
        (1 - θ ^ (1 / (Module.finrank ℝ E : ℝ))) • (K + L)) ↔
      K = -L ∧ IsSimplex K :=
  ⟨fun hIcc ↦ imp_three_four hn hK hL
    (imp_two_three hn hK hL fun θ hθ ↦ hIcc θ (Set.Ico_subset_Icc_self hθ)), imp_four_one hn⟩

/-- **Alonso-Gutiérrez–Jiménez–Villa two-body simplex characterization (`[0, 1)` form)**: for
full-dimensional convex bodies `K, L ⊆ E` in positive dimension,
$K +_\theta L = (1 - \theta^{1/\dim E})(K + L)$ holds for all $\theta \in [0, 1)$ if and only if
$K = -L$ and `K` is a simplex. -/
theorem thetaConvolutionBody_eq_one_sub_rpow_smul_add_on_Ico_iff_eq_neg_and_isSimplex
    (hn : 0 < Module.finrank ℝ E) {K L : Set E} (hK : IsConvexBody K) (hL : IsConvexBody L) :
    (∀ θ ∈ Set.Ico (0 : ℝ) 1,
      thetaConvolutionBody θ K L =
        (1 - θ ^ (1 / (Module.finrank ℝ E : ℝ))) • (K + L)) ↔
      K = -L ∧ IsSimplex K :=
  ⟨fun hIco ↦ imp_three_four hn hK hL (imp_two_three hn hK hL hIco),
    fun h θ hθ ↦ imp_four_one hn h θ (Set.Ico_subset_Icc_self hθ)⟩

/-- **Alonso-Gutiérrez–Jiménez–Villa two-body simplex characterization (cross-covariogram gauge
form)**: for full-dimensional convex bodies `K, L ⊆ E` in positive dimension,
$M(K, L) = g_{K, L}(0)$ and $g_{K, L}(z) = M(K, L)(1 - \mathrm{gauge}_{K + L}(z))^{\dim E}$ for
all $z \in K + L$ hold if and only if $K = -L$ and `K` is a simplex. -/
theorem crossCovariogram_eq_maxOverlap_mul_one_sub_gauge_pow_iff_eq_neg_and_isSimplex
    (hn : 0 < Module.finrank ℝ E) {K L : Set E} (hK : IsConvexBody K) (hL : IsConvexBody L) :
    (maxOverlap K L = crossCovariogram K L 0 ∧
      ∀ z ∈ K + L,
        crossCovariogram K L z =
          maxOverlap K L * (1 - gauge (K + L) z) ^ (Module.finrank ℝ E)) ↔
      K = -L ∧ IsSimplex K :=
  ⟨imp_three_four hn hK hL, fun h ↦
    imp_two_three hn hK hL fun θ hθ ↦ imp_four_one hn h θ (Set.Ico_subset_Icc_self hθ)⟩

/-- Equivalence of the $\theta \in [0, 1]$ and $\theta \in [0, 1)$ scaling identities for
`PaperLib.Convex.thetaConvolutionBody` on full-dimensional convex bodies in positive dimension. -/
theorem thetaConvolutionBody_eq_one_sub_rpow_smul_add_iff_on_Ico
    (hn : 0 < Module.finrank ℝ E) {K L : Set E} (hK : IsConvexBody K) (hL : IsConvexBody L) :
    (∀ θ ∈ Set.Icc (0 : ℝ) 1,
      thetaConvolutionBody θ K L =
        (1 - θ ^ (1 / (Module.finrank ℝ E : ℝ))) • (K + L)) ↔
      ∀ θ ∈ Set.Ico (0 : ℝ) 1,
        thetaConvolutionBody θ K L =
          (1 - θ ^ (1 / (Module.finrank ℝ E : ℝ))) • (K + L) :=
  (thetaConvolutionBody_eq_one_sub_rpow_smul_add_iff_eq_neg_and_isSimplex hn hK hL).trans
    (thetaConvolutionBody_eq_one_sub_rpow_smul_add_on_Ico_iff_eq_neg_and_isSimplex hn hK hL).symm

/-- Equivalence of the $\theta \in [0, 1]$ scaling identity for
`PaperLib.Convex.thetaConvolutionBody` and pointwise equality in the Minkowski gauge bound for
full-dimensional convex bodies in positive dimension. -/
theorem thetaConvolutionBody_eq_one_sub_rpow_smul_add_iff_crossCovariogram_eq
    (hn : 0 < Module.finrank ℝ E) {K L : Set E} (hK : IsConvexBody K) (hL : IsConvexBody L) :
    (∀ θ ∈ Set.Icc (0 : ℝ) 1,
      thetaConvolutionBody θ K L =
        (1 - θ ^ (1 / (Module.finrank ℝ E : ℝ))) • (K + L)) ↔
      maxOverlap K L = crossCovariogram K L 0 ∧
        ∀ z ∈ K + L,
          crossCovariogram K L z =
            maxOverlap K L * (1 - gauge (K + L) z) ^ (Module.finrank ℝ E) :=
  (thetaConvolutionBody_eq_one_sub_rpow_smul_add_iff_eq_neg_and_isSimplex hn hK hL).trans
    (crossCovariogram_eq_maxOverlap_mul_one_sub_gauge_pow_iff_eq_neg_and_isSimplex hn hK hL).symm

/-- Equivalence of the $\theta \in [0, 1)$ scaling identity for
`PaperLib.Convex.thetaConvolutionBody` and pointwise equality in the Minkowski gauge bound for
full-dimensional convex bodies in positive dimension. -/
theorem thetaConvolutionBody_eq_one_sub_rpow_smul_add_on_Ico_iff_crossCovariogram_eq
    (hn : 0 < Module.finrank ℝ E) {K L : Set E} (hK : IsConvexBody K) (hL : IsConvexBody L) :
    (∀ θ ∈ Set.Ico (0 : ℝ) 1,
      thetaConvolutionBody θ K L =
        (1 - θ ^ (1 / (Module.finrank ℝ E : ℝ))) • (K + L)) ↔
      maxOverlap K L = crossCovariogram K L 0 ∧
        ∀ z ∈ K + L,
          crossCovariogram K L z =
            maxOverlap K L * (1 - gauge (K + L) z) ^ (Module.finrank ℝ E) :=
  (thetaConvolutionBody_eq_one_sub_rpow_smul_add_on_Ico_iff_eq_neg_and_isSimplex hn hK hL).trans
    (crossCovariogram_eq_maxOverlap_mul_one_sub_gauge_pow_iff_eq_neg_and_isSimplex hn hK hL).symm

end SimplexCharacterization

/-! ### 3. Concrete two-dimensional simplex and unit-square witnesses -/

section PlanarWitnesses

private lemma isConvexBody_fullSimplex (n : ℕ) : IsConvexBody (TauCeti.fullSimplex n) :=
  ⟨TauCeti.convex_fullSimplex n, TauCeti.isCompact_fullSimplex n,
    TauCeti.nonempty_interior_fullSimplex n⟩

private lemma max_zero_sub_max_zero_neg (a : ℝ) : max 0 a - max 0 (-a) = a := by
  rcases le_total 0 a with h | h
  · rw [max_eq_right h, max_eq_left (by linarith), sub_zero]
  · rw [max_eq_left h, max_eq_right (by linarith), zero_sub, neg_neg]

private lemma max_pos_part_sum_two (a b : ℝ) :
    max (max 0 a + max 0 b) (max 0 (-a) + max 0 (-b)) = max (max |a| |b|) |a + b| := by
  rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
  · rw [max_eq_right ha, max_eq_right hb, max_eq_left (show -a ≤ 0 by linarith),
      max_eq_left (show -b ≤ 0 by linarith), abs_of_nonneg ha, abs_of_nonneg hb,
      abs_of_nonneg (by linarith), add_zero]
    exact (max_eq_left (by linarith)).trans
      (max_eq_right (max_le (by linarith) (by linarith))).symm
  · have hab : |a + b| ≤ max a (-b) :=
      abs_le.mpr ⟨by linarith [le_max_right a (-b)], by linarith [le_max_left a (-b)]⟩
    rw [max_eq_right ha, max_eq_left hb, max_eq_left (show -a ≤ 0 by linarith),
      max_eq_right (show 0 ≤ -b by linarith), add_zero, zero_add, abs_of_nonneg ha,
      abs_of_nonpos hb, max_eq_left hab]
  · have hab : |a + b| ≤ max (-a) b :=
      abs_le.mpr ⟨by linarith [le_max_left (-a) b], by linarith [le_max_right (-a) b]⟩
    rw [max_eq_left ha, max_eq_right hb, max_eq_right (show 0 ≤ -a by linarith),
      max_eq_left (show -b ≤ 0 by linarith), zero_add, add_zero, abs_of_nonpos ha,
      abs_of_nonneg hb, max_comm b (-a), max_eq_left hab]
  · have habs_sum : |a + b| = -a + -b := by rw [abs_of_nonpos (by linarith)]; ring
    rw [max_eq_left ha, max_eq_left hb, max_eq_right (show 0 ≤ -a by linarith),
      max_eq_right (show 0 ≤ -b by linarith), add_zero, abs_of_nonpos ha, abs_of_nonpos hb,
      habs_sum]
    exact (max_eq_right (by linarith)).trans
      (max_eq_right (max_le (by linarith) (by linarith))).symm

private lemma gauge_eq_of_mem_iff_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Set E} (hΩ : IsCenteredSymmetricConvexBody Ω) (γ : E → ℝ)
    (hγ0 : ∀ w, 0 ≤ γ w) (hγ_zero : ∀ w, γ w = 0 → w = 0)
    (hγ_smul : ∀ {r : ℝ}, 0 ≤ r → ∀ w, γ (r • w) = r * γ w)
    (hmem : ∀ w, w ∈ Ω ↔ γ w ≤ 1) (z : E) :
    gauge Ω z = γ z := by
  rcases (hγ0 z).eq_or_lt with h0 | hpos
  · rw [← h0, hγ_zero z h0.symm, gauge_zero]
  · have hg_pos : 0 < gauge Ω z := hΩ.pos_gauge_of_ne_zero fun hz0 ↦ by
      have h00 := hγ_smul (le_refl (0 : ℝ)) 0
      rw [zero_smul, zero_mul] at h00
      exact hpos.ne' (hz0 ▸ h00)
    refine le_antisymm ?_ ?_
    · have hle := hΩ.mem_iff_gauge_le_one.mp ((hmem _).mpr <| by
        rw [hγ_smul (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne'])
      rw [hΩ.gauge_smul, abs_of_pos (inv_pos.mpr hpos)] at hle
      exact (inv_mul_le_one₀ hpos).mp hle
    · have hle := (hmem _).mp (hΩ.mem_iff_gauge_le_one.mpr <| by
        rw [hΩ.gauge_smul, abs_of_pos (inv_pos.mpr hg_pos), inv_mul_cancel₀ hg_pos.ne'])
      rw [hγ_smul (inv_nonneg.mpr hg_pos.le)] at hle
      exact (inv_mul_le_one₀ hg_pos).mp hle

private lemma gauge_fullSimplex_two_add_neg (z : EuclideanSpace ℝ (Fin 2)) :
    gauge (TauCeti.fullSimplex 2 + (-TauCeti.fullSimplex 2)) z =
      max (max |z 0| |z 1|) |z 0 + z 1| := by
  rw [← sub_eq_add_neg]
  refine gauge_eq_of_mem_iff_le
    (isCenteredSymmetricConvexBody_sub_self (TauCeti.isCompact_fullSimplex 2)
      (TauCeti.convex_fullSimplex 2) (TauCeti.nonempty_interior_fullSimplex 2))
    (fun w ↦ max (max |w 0| |w 1|) |w 0 + w 1|)
    (fun w ↦ (abs_nonneg (w 0 + w 1)).trans (le_max_right _ _))
    (fun w hw ↦ by
      ext i; fin_cases i
      · exact abs_nonpos_iff.mp (((le_max_left _ _).trans (le_max_left _ _)).trans hw.le)
      · exact abs_nonpos_iff.mp (((le_max_right _ _).trans (le_max_left _ _)).trans hw.le))
    (fun {r} hr w ↦ by
      have h0 : |r * w 0| = r * |w 0| := by rw [abs_mul, abs_of_nonneg hr]
      have h1 : |r * w 1| = r * |w 1| := by rw [abs_mul, abs_of_nonneg hr]
      have h01 : |r * w 0 + r * w 1| = r * |w 0 + w 1| := by
        rw [← mul_add, abs_mul, abs_of_nonneg hr]
      change max (max |r * w 0| |r * w 1|) |r * w 0 + r * w 1| = _
      rw [h0, h1, h01, ← mul_max_of_nonneg _ _ hr, ← mul_max_of_nonneg _ _ hr])
    (fun w ↦ ⟨?_, ?_⟩) z
  · rintro ⟨p, hp, q, hq, rfl⟩
    rw [TauCeti.mem_fullSimplex_iff] at hp hq
    have hp0 := hp.1 0; have hp1 := hp.1 1
    have hpsum : p 0 + p 1 ≤ 1 := by simpa [Fin.sum_univ_two] using hp.2
    have hq0 := hq.1 0; have hq1 := hq.1 1
    have hqsum : q 0 + q 1 ≤ 1 := by simpa [Fin.sum_univ_two] using hq.2
    refine max_le (max_le ?_ ?_) ?_
    · change |p 0 - q 0| ≤ 1; exact abs_le.mpr ⟨by linarith, by linarith⟩
    · change |p 1 - q 1| ≤ 1; exact abs_le.mpr ⟨by linarith, by linarith⟩
    · change |(p 0 - q 0) + (p 1 - q 1)| ≤ 1; exact abs_le.mpr ⟨by linarith, by linarith⟩
  · intro hle
    rw [← max_pos_part_sum_two] at hle
    refine ⟨WithLp.toLp 2 (fun i ↦ max 0 (w i)),
      TauCeti.mem_fullSimplex_iff.mpr ⟨fun i ↦ le_max_left _ _, by
        rw [Fin.sum_univ_two]; exact (le_max_left _ _).trans hle⟩,
      WithLp.toLp 2 (fun i ↦ max 0 (-w i)),
      TauCeti.mem_fullSimplex_iff.mpr ⟨fun i ↦ le_max_left _ _, by
        rw [Fin.sum_univ_two]; exact (le_max_right _ _).trans hle⟩, ?_⟩
    ext i; exact max_zero_sub_max_zero_neg (w i)

/-- Positive two-dimensional witness for `PaperLib.Convex.thetaConvolutionBody`: on the standard
$2$-simplex $\Delta_2 = \mathrm{fullSimplex}\;2 \subseteq \mathbb{R}^2$ and $-\Delta_2$, for all
$\theta \in [0, 1]$,
$\Delta_2 +_\theta (-\Delta_2) = (1 - \theta^{1/2})(\Delta_2 + (-\Delta_2))$. -/
theorem thetaConvolutionBody_fullSimplex_two_neg {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    thetaConvolutionBody θ (TauCeti.fullSimplex 2) (-TauCeti.fullSimplex 2) =
      (1 - θ ^ (1 / (2 : ℝ))) • (TauCeti.fullSimplex 2 + (-TauCeti.fullSimplex 2)) := by
  have hΔ := isConvexBody_fullSimplex 2
  have hiff := (thetaConvolutionBody_eq_one_sub_rpow_smul_add_iff_eq_neg_and_isSimplex
    (by simp : 0 < Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))) hΔ hΔ.neg).mpr
    ⟨by rw [neg_neg],
      Affine.Simplex.stdEuclideanSimplex_closedSimplex 2 ▸ isSimplex_stdEuclideanSimplex 2⟩
  simpa [finrank_euclideanSpace_fin] using hiff θ hθ

/-- Positive two-dimensional witness for `PaperLib.Convex.crossCovariogram`: on the standard
$2$-simplex $\Delta_2 = \mathrm{fullSimplex}\;2 \subseteq \mathbb{R}^2$ and $-\Delta_2$, equality
holds in the Minkowski gauge bound on all of $\Delta_2 + (-\Delta_2)$. -/
theorem crossCovariogram_fullSimplex_two_neg {z : EuclideanSpace ℝ (Fin 2)}
    (hz : z ∈ TauCeti.fullSimplex 2 + (-TauCeti.fullSimplex 2)) :
    crossCovariogram (TauCeti.fullSimplex 2) (-TauCeti.fullSimplex 2) z =
      maxOverlap (TauCeti.fullSimplex 2) (-TauCeti.fullSimplex 2) *
        (1 - gauge (TauCeti.fullSimplex 2 + (-TauCeti.fullSimplex 2)) z) ^ 2 := by
  have hΔ := isConvexBody_fullSimplex 2
  have hiff := (crossCovariogram_eq_maxOverlap_mul_one_sub_gauge_pow_iff_eq_neg_and_isSimplex
    (by simp : 0 < Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))) hΔ hΔ.neg).mpr
    ⟨by rw [neg_neg],
      Affine.Simplex.stdEuclideanSimplex_closedSimplex 2 ▸ isSimplex_stdEuclideanSimplex 2⟩
  simpa [finrank_euclideanSpace_fin] using hiff.2 z hz

/-- Explicit two-dimensional simplex benchmark on $\Delta_2 = \mathrm{fullSimplex}\;2$:
$\Delta_2$ is a full-dimensional simplex with $M(\Delta_2, -\Delta_2) = 1/2$,
$\mathrm{gauge}_{\Delta_2 + (-\Delta_2)}(z) = \max(|z_0|, |z_1|, |z_0 + z_1|)$, and
$g_{\Delta_2, -\Delta_2}(z) = \frac{1}{2}(1 - \max(|z_0|, |z_1|, |z_0 + z_1|))^2$ on
$\Delta_2 + (-\Delta_2)$. -/
theorem fullSimplex_two_isSimplex_and_crossCovariogram_eq :
    let Δ₂ : Set (EuclideanSpace ℝ (Fin 2)) := TauCeti.fullSimplex 2
    IsConvexBody Δ₂ ∧ IsSimplex Δ₂ ∧ maxOverlap Δ₂ (-Δ₂) = 1 / 2 ∧
      (∀ z : EuclideanSpace ℝ (Fin 2),
        gauge (Δ₂ + (-Δ₂)) z = max (max |z 0| |z 1|) |z 0 + z 1|) ∧
      ∀ z ∈ Δ₂ + (-Δ₂),
        crossCovariogram Δ₂ (-Δ₂) z =
          (1 / 2 : ℝ) * (1 - max (max |z 0| |z 1|) |z 0 + z 1|) ^ 2 := by
  intro Δ₂
  have hΔ : IsConvexBody Δ₂ := isConvexBody_fullSimplex 2
  have hmax : maxOverlap Δ₂ (-Δ₂) = 1 / 2 := by
    rw [maxOverlap_neg_right hΔ.volume_ne_top, TauCeti.volume_real_fullSimplex 2]
    norm_num
  refine ⟨hΔ, (by simpa [Δ₂] using isSimplex_stdEuclideanSimplex 2),
    hmax, gauge_fullSimplex_two_add_neg, fun z hz ↦ ?_⟩
  rw [crossCovariogram_fullSimplex_two_neg hz, hmax, gauge_fullSimplex_two_add_neg]

private lemma volume_real_euclideanTwo_box (a b : Fin 2 → ℝ) (hab : ∀ i, a i ≤ b i) :
    volume.real {y : EuclideanSpace ℝ (Fin 2) | ∀ i, y i ∈ Icc (a i) (b i)} =
      (b 0 - a 0) * (b 1 - a 1) := by
  have hpre : {y : EuclideanSpace ℝ (Fin 2) | ∀ i, y i ∈ Icc (a i) (b i)} =
      WithLp.ofLp ⁻¹' (Set.univ.pi fun i : Fin 2 ↦ Icc (a i) (b i)) := by
    ext y; simp only [mem_ofPred_eq, mem_preimage, Set.mem_univ_pi]
  rw [measureReal_def, hpre,
    (PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage
      (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).nullMeasurableSet,
    volume_pi_pi, Fin.prod_univ_two, Real.volume_Icc, Real.volume_Icc, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (hab 0)), ENNReal.toReal_ofReal (sub_nonneg.mpr (hab 1))]

/-- Explicit maximum overlap, Minkowski gauge, and cross covariogram of the unit square
$Q = [0, 1]^2 \subseteq \mathbb{R}^2$ and $-Q$: $M(Q, -Q) = 1$,
$\mathrm{gauge}_{Q + (-Q)}(z) = \max(|z_0|, |z_1|)$, and
$g_{Q, -Q}(z) = \max(0, 1 - |z_0|)\max(0, 1 - |z_1|)$ for all $z \in \mathbb{R}^2$. -/
theorem unitSquare_gauge_and_crossCovariogram_neg :
    let Q : Set (EuclideanSpace ℝ (Fin 2)) := {x | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1}
    maxOverlap Q (-Q) = 1 ∧
      (∀ z : EuclideanSpace ℝ (Fin 2), gauge (Q + (-Q)) z = max |z 0| |z 1|) ∧
      ∀ z : EuclideanSpace ℝ (Fin 2),
        crossCovariogram Q (-Q) z = max 0 (1 - |z 0|) * max 0 (1 - |z 1|) := by
  intro Q
  obtain ⟨hQ_cpt, hQ_conv, hQ_int, _, _, _, _, _⟩ := unitSquare_covariogram_ne_simplex_formula
  have hQ_vol : volume.real Q = 1 := by
    simpa [Q] using volume_real_euclideanTwo_box (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ zero_le_one)
  have hmax : maxOverlap Q (-Q) = 1 := by
    rw [maxOverlap_neg_right hQ_cpt.measure_lt_top.ne, hQ_vol]
  have hQ_sub : Q - Q = {z : EuclideanSpace ℝ (Fin 2) | ∀ i, z i ∈ Icc (-1 : ℝ) 1} := by
    ext z; simp only [Set.mem_sub, Q, mem_ofPred_eq]
    refine ⟨fun ⟨p, hp, q, hq, h⟩ i ↦ by
        rw [← h]; change p i - q i ∈ Icc (-1 : ℝ) 1
        exact ⟨by linarith [(hp i).1, (hq i).2], by linarith [(hp i).2, (hq i).1]⟩,
      fun hz ↦ ⟨WithLp.toLp 2 (fun i ↦ max 0 (z i)),
        fun i ↦ ⟨le_max_left _ _, max_le zero_le_one (hz i).2⟩,
        WithLp.toLp 2 (fun i ↦ max 0 (-z i)),
        fun i ↦ ⟨le_max_left _ _, max_le zero_le_one (by linarith [(hz i).1])⟩, ?_⟩⟩
    ext i; exact max_zero_sub_max_zero_neg (z i)
  have hgauge (z : EuclideanSpace ℝ (Fin 2)) : gauge (Q + (-Q)) z = max |z 0| |z 1| := by
    rw [← sub_eq_add_neg]
    refine gauge_eq_of_mem_iff_le
      (isCenteredSymmetricConvexBody_sub_self hQ_cpt hQ_conv hQ_int)
      (fun w ↦ max |w 0| |w 1|)
      (fun w ↦ (abs_nonneg (w 0)).trans (le_max_left _ _))
      (fun w hw ↦ by
        ext i; fin_cases i
        · exact abs_nonpos_iff.mp ((le_max_left _ _).trans hw.le)
        · exact abs_nonpos_iff.mp ((le_max_right _ _).trans hw.le))
      (fun {c} hc w ↦ by
        have h0' : |c * w 0| = c * |w 0| := by rw [abs_mul, abs_of_nonneg hc]
        have h1' : |c * w 1| = c * |w 1| := by rw [abs_mul, abs_of_nonneg hc]
        change max |c * w 0| |c * w 1| = _; rw [h0', h1', mul_max_of_nonneg _ _ hc])
      (fun w ↦ by
        rw [hQ_sub, mem_ofPred_eq]
        exact ⟨fun hw ↦ max_le (abs_le.mpr (hw 0)) (abs_le.mpr (hw 1)), fun hle i ↦ by
          fin_cases i
          · exact abs_le.mp ((le_max_left _ _).trans hle)
          · exact abs_le.mp ((le_max_right _ _).trans hle)⟩) z
  refine ⟨hmax, hgauge, fun z ↦ ?_⟩
  rw [crossCovariogram_neg_right]
  by_cases hz : |z 0| ≤ 1 ∧ |z 1| ≤ 1
  · have hlen (a : ℝ) (ha : |a| ≤ 1) : min 1 (1 + a) - max 0 a = max 0 (1 - |a|) := by
      have habs := abs_le.mp ha
      rcases le_total 0 a with ha0 | ha0
      · rw [abs_of_nonneg ha0, min_eq_left (by linarith), max_eq_right ha0,
          max_eq_right (by linarith)]
      · rw [abs_of_nonpos ha0, min_eq_right (by linarith), max_eq_left ha0, sub_zero,
          max_eq_right (by linarith)]
        ring
    have hinter : Q ∩ (z +ᵥ Q) = {y : EuclideanSpace ℝ (Fin 2) |
        ∀ i, y i ∈ Icc (max 0 (z i)) (min 1 (1 + z i))} := by
      ext y
      simp only [mem_inter_iff, mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, Q, mem_ofPred_eq]
      refine ⟨fun ⟨hy, hyz⟩ i ↦ ?_, fun hy ↦ ⟨fun i ↦ ?_, fun i ↦ ?_⟩⟩
      · have h2 := hyz i; change -z i + y i ∈ Icc 0 1 at h2
        exact ⟨max_le (hy i).1 (by linarith [h2.1]), le_min (hy i).2 (by linarith [h2.2])⟩
      · exact ⟨(le_max_left _ _).trans (hy i).1, (hy i).2.trans (min_le_left _ _)⟩
      · change -z i + y i ∈ Icc 0 1
        exact ⟨by linarith [(le_max_right 0 (z i)).trans (hy i).1],
          by linarith [(hy i).2.trans (min_le_right 1 (1 + z i))]⟩
    have hab : ∀ i : Fin 2, max 0 (z i) ≤ min 1 (1 + z i) := fun i ↦ by
      fin_cases i <;> dsimp
      · have h0 := abs_le.mp hz.1
        exact max_le (le_min zero_le_one (by linarith)) (le_min (by linarith) (by linarith))
      · have h1 := abs_le.mp hz.2
        exact max_le (le_min zero_le_one (by linarith)) (le_min (by linarith) (by linarith))
    rw [covariogram_def, hinter, volume_real_euclideanTwo_box _ _ hab, hlen (z 0) hz.1,
      hlen (z 1) hz.2]
  · have hnot : z ∉ Q - Q := by
      rw [hQ_sub, mem_ofPred_eq]; intro hmem
      exact hz ⟨abs_le.mpr (hmem 0), abs_le.mpr (hmem 1)⟩
    rw [covariogram_eq_zero_of_notMem_sub hnot]
    rcases not_and_or.mp hz with h0 | h1
    · rw [max_eq_left (by linarith [lt_of_not_ge h0] : 1 - |z 0| ≤ 0), zero_mul]
    · rw [max_eq_left (by linarith [lt_of_not_ge h1] : 1 - |z 1| ≤ 0), mul_zero]

/-- Negative two-dimensional witness on the unit square $Q = [0, 1]^2 \subseteq \mathbb{R}^2$:
`Q` is a full-dimensional convex body that is not a simplex, and at $z = (1/2, 0) \in Q + (-Q)$
strict inequality holds in the Minkowski gauge bound:
$M(Q, -Q)(1 - \mathrm{gauge}_{Q + (-Q)}(z))^2 = 1/4 < 1/2 = g_{Q, -Q}(z)$. -/
theorem unitSquare_crossCovariogram_gt_maxOverlap_mul_one_sub_gauge_sq :
    let Q : Set (EuclideanSpace ℝ (Fin 2)) := {x | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1}
    let z : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 / 2 : ℝ)
    IsConvexBody Q ∧ ¬ IsSimplex Q ∧ z ∈ Q + (-Q) ∧
      maxOverlap Q (-Q) * (1 - gauge (Q + (-Q)) z) ^ 2 = 1 / 4 ∧
      crossCovariogram Q (-Q) z = 1 / 2 ∧
      maxOverlap Q (-Q) * (1 - gauge (Q + (-Q)) z) ^ 2 < crossCovariogram Q (-Q) z := by
  intro Q z
  obtain ⟨hQ_cpt, hQ_conv, hQ_int, hQ_not_simp, hz_sub, hcov_z, hval, _⟩ :=
    unitSquare_covariogram_ne_simplex_formula
  have hQ_body : IsConvexBody Q := ⟨hQ_conv, hQ_cpt, hQ_int⟩
  rw [finrank_euclideanSpace_fin] at hval
  have hval' : maxOverlap Q (-Q) * (1 - gauge (Q + (-Q)) z) ^ 2 = 1 / 4 := by
    rwa [maxOverlap_neg_right hQ_body.volume_ne_top, ← sub_eq_add_neg]
  have hcov' : crossCovariogram Q (-Q) z = 1 / 2 := by
    rwa [crossCovariogram_neg_right]
  exact ⟨hQ_body, hQ_not_simp, sub_eq_add_neg Q Q ▸ hz_sub, hval', hcov',
    by rw [hval', hcov']; norm_num⟩

/-- Negative two-dimensional witness for `PaperLib.Convex.thetaConvolutionBody` on the unit square
$Q = [0, 1]^2 \subseteq \mathbb{R}^2$: at $\theta = 1/2$,
$Q +_{1/2} (-Q) \neq (1 - (1/2)^{1/2})(Q + (-Q))$. -/
theorem unitSquare_thetaConvolutionBody_half_ne_one_sub_rpow_smul :
    let Q : Set (EuclideanSpace ℝ (Fin 2)) := {x | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1}
    thetaConvolutionBody (1 / 2) Q (-Q) ≠
      (1 - (1 / 2 : ℝ) ^ (1 / (2 : ℝ))) • (Q + (-Q)) := by
  intro Q heq
  obtain ⟨hmax, hgauge, _⟩ := unitSquare_gauge_and_crossCovariogram_neg
  obtain ⟨_, _, hz_mem_add, _, hcov_z, _⟩ :=
    unitSquare_crossCovariogram_gt_maxOverlap_mul_one_sub_gauge_sq
  let z : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 / 2 : ℝ)
  have hz_mem : z ∈ thetaConvolutionBody (1 / 2) Q (-Q) :=
    mem_thetaConvolutionBody_iff.mpr ⟨hz_mem_add, by rw [hmax, hcov_z]; norm_num⟩
  rw [heq] at hz_mem
  have h1r : 0 ≤ 1 - (1 / 2 : ℝ) ^ (1 / (2 : ℝ)) :=
    sub_nonneg.mpr (Real.rpow_le_one (by norm_num) (by norm_num) (by positivity))
  have hgle : gauge (Q + (-Q)) z ≤ 1 - (1 / 2 : ℝ) ^ (1 / (2 : ℝ)) :=
    gauge_le_of_mem h1r hz_mem
  have hgz : gauge (Q + (-Q)) z = 1 / 2 := by
    have hz0 : z 0 = 1 / 2 := by simp [z]
    have hz1 : z 1 = 0 := by simp [z]
    rw [hgauge z, hz0, hz1]; norm_num
  have hr_le : (1 / 2 : ℝ) ^ (1 / (2 : ℝ)) ≤ 1 / 2 := by linarith
  have hsq := pow_le_pow_left₀ (Real.rpow_nonneg (by norm_num) _) hr_le 2
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 2),
    show (1 / (2 : ℝ)) * (2 : ℕ) = 1 by norm_num, Real.rpow_one] at hsq
  norm_num at hsq

end PlanarWitnesses

end PaperLib.Convex
