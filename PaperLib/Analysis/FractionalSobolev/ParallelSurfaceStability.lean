module

public import PaperLib.Analysis.FractionalSobolev.ParallelSurfaceBarriers
public import PaperLib.Analysis.FractionalSobolev.ParallelSurfaceGeometry
public import PaperLib.Analysis.PDE.OverdeterminedSerrinStability
public import PaperLib.Analysis.Holder.LipschitzEnvelope.Basic

/-!
# Fractional Parallel-Surface Torsion Stability via Quantitative Moving Planes

This module completes the direct standard-axiom proof of the Ciraolo–Dipierro–Poggesi–Pollastro–
Valdinoci fractional parallel-surface torsion stability theorem (Ciraolo, Dipierro, Poggesi,
Pollastro, and Valdinoci, *Trans. Amer. Math. Soc.* **376** (2023), no. 5, 3515–3540, Thm. 1.2)
without any `megatheorem` dependencies.

## Main Declarations

* `PaperLib.FractionalSobolev.directional_weighted_sdiff_bound`: applies
  `antisymm_hopf_lower_bound` with `nearBarrier (R / 2)` (near-hyperplane and orthogonal-normal
  cases) and `farBarrier (R / 8)` (far-from-hyperplane case) to bound the weighted symmetric
  difference integral `∫_{(Ω \ Ω₁) ∩ (G + B_{R - ρ})} (⟪x, e⟫ - critLevel Ω e) ≤ C_dir ρ^{-s} L`.
* `PaperLib.FractionalSobolev.critLevel_gap_eq_weighted_sdiff`: exact barycenter identity relating
  `volume.real Ω * (-critLevel Ω (-e) - critLevel Ω e)` to the sum of the two opposite-direction
  weighted symmetric-difference integrals.
* `PaperLib.FractionalSobolev.ciraolo_parallel_surface_torsion_stability_aux`: combines the
  directional weighted symmetric-difference bound with the Kneser collar volume estimate
  `volume_add_ball_sdiff_le`, optimizes `ρ = L ^ (1 / (s + 1))`, and applies
  `ballDefect_le_of_critLevel_gap` (and `Metric.ballDefect_le_diam` for large `L`) to conclude
  `Metric.ballDefect (G + ball 0 R) ≤ C * (lipSeminormOn (frontier G) u) ^ (1 / (s + 2))`.

## References

* G. Ciraolo, S. Dipierro, G. Poggesi, L. Pollastro, and E. Valdinoci, *Symmetry and quantitative
  stability for the parallel surface fractional torsion problem*, Trans. Amer. Math. Soc. **376**
  (2023), no. 5, 3515–3540, Theorem 1.2. DOI: `10.1090/tran/8837`.
* G. Ciraolo, A. Figalli, F. Maggi, and M. Novaga, *Rigidity and sharp stability estimates for
  hypersurfaces with constant and almost-constant nonlocal mean curvature*, J. Reine Angew. Math.
  **741** (2018), 275–294. DOI: `10.1515/crelle-2015-0088`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TauCeti TauCeti.PDE TauCeti.RealFracSobolev Topology
open PaperLib (RealFracSobolev)
open PaperLib.RealFracSobolev
open scoped NNReal ENNReal Pointwise RealInnerProductSpace

namespace PaperLib.FractionalSobolev

/-! ### Section 1: Directional Weighted Symmetric-Difference Bound -/

private lemma weighted_sdiff_near_case {n : ℕ} [NeZero n] {s R D_max C_n c₀ lam L : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) (hR : 0 < R) (hD : 0 < D_max) (hC_n : 0 < C_n) (hc₀ : 0 < c₀)
    {Ωr : Set (EuclideanSpace ℝ (Fin n))} (hΩr_open : IsOpen Ωr)
    (hΩr_bdd : Bornology.IsBounded Ωr) (hΩr_diam : Metric.diam Ωr ≤ D_max)
    (hfoldr : ∀ y ∈ Ωr ∩ leftHalfSpace n lam, hyperplaneReflect lam y ∈ Ωr)
    {ur : EuclideanSpace ℝ (Fin n) → ℝ} (hur_cont : Continuous ur)
    (hur_cd : ContDiffOn ℝ 2 ur Ωr) (hur_ext : ∀ y ∉ Ωr, ur y = 0)
    (hur_nn : ∀ y, 0 ≤ ur y) (hur_lap : ∀ y ∈ Ωr, fracLaplacianPointwise s ur y = 1)
    (hnear_bd : ∀ (l : ℝ) (z_bar : EuclideanSpace ℝ (Fin n)), z_bar 0 = l →
      ∀ x, |fracLaplacianPointwise s (nearBarrier (R / 2) l z_bar) x| ≤ C_n * |l - x 0|)
    {D : Set (EuclideanSpace ℝ (Fin n))} (hD_meas : MeasurableSet D)
    (hD_left : D ⊆ leftHalfSpace n lam) (hD_out : ∀ y ∈ D, y ∉ Ωr)
    (hD_refl : ∀ y ∈ D, hyperplaneReflect lam y ∈ Ωr)
    (hD_ge : ∀ y ∈ D, c₀ ≤ ur (hyperplaneReflect lam y) - ur y)
    {zr : EuclideanSpace ℝ (Fin n)} (hball_zr : ball zr R ⊆ Ωr)
    (hzr_left : zr ∈ leftHalfSpace n lam) (hnear : lam - zr 0 ≤ R / 4)
    (hv_le : ur (hyperplaneReflect lam zr) - ur zr ≤ L * (2 * (lam - zr 0))) :
    (MeasureTheory.fractionalKernelConst n (2 * s) * ((n : ℝ) + 2 * s) /
      (D_max ^ ((n : ℝ) + 2 * s + 2) * C_n)) * c₀ * (∫ y in D, (lam - y 0)) * (3 / 4 : ℝ) ^ 4 ≤
      2 * L := by
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single (0 : Fin n) (1 : ℝ)
  let z_bar : EuclideanSpace ℝ (Fin n) := zr + (lam - zr 0) • e₀
  have hpos_d : 0 < lam - zr 0 := sub_pos.mpr ((mem_leftHalfSpace_iff lam zr).mp hzr_left)
  have hz_bar0 : z_bar 0 = lam := by
    dsimp only [z_bar, e₀]
    rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have h0 : (EuclideanSpace.single (0 : Fin n) (1 : ℝ)) 0 = 1 := by simp [EuclideanSpace.single]
    rw [h0, mul_one]; ring
  have hzr_bar_norm : ‖zr - z_bar‖ = lam - zr 0 := by
    have hd : zr - z_bar = -((lam - zr 0) • e₀) := by dsimp only [z_bar]; abel
    rw [hd, norm_neg, norm_smul, Real.norm_of_nonneg hpos_d.le,
      PiLp.norm_single, Real.norm_eq_abs, abs_one, mul_one]
  have hball_bar : ball z_bar (R / 2) ⊆ Ωr := fun y hy ↦ by
    apply hball_zr
    rw [mem_ball, dist_eq_norm] at hy ⊢
    have htri := norm_add_le (y - z_bar) (z_bar - zr)
    have hd : y - zr = (y - z_bar) + (z_bar - zr) := by abel
    rw [← hd, norm_sub_rev z_bar zr, hzr_bar_norm] at htri
    linarith
  let φ : EuclideanSpace ℝ (Fin n) → ℝ := nearBarrier (R / 2) lam z_bar
  have hφ_cd : ContDiff ℝ 3 φ := contDiff_nearBarrier (R / 2) lam z_bar
  have hφ_supp : ∀ y ∈ leftHalfSpace n lam, y ∉ Ωr → φ y = 0 := fun y _ hy ↦ by
    dsimp only [φ]
    rw [nearBarrier_apply,
      scaledBump4_eq_zero_of_not_mem_ball (half_pos hR) (fun hb ↦ hy (hball_bar hb)), mul_zero]
  have hφ_ls : MemWeightedLs s φ :=
    memWeightedLs_of_continuous_zero_outside_bounded hs₀
      (isBounded_ball (x := z_bar) (r := R / 2)) hφ_cd.continuous fun y hy ↦ by
        dsimp only [φ]
        rw [nearBarrier_apply, scaledBump4_eq_zero_of_not_mem_ball (half_pos hR) hy, mul_zero]
  have hφ_lap : ∀ x ∈ leftHalfSpace n lam,
      |fracLaplacianPointwise s φ x| ≤ C_n * (lam - x 0) := fun x hx ↦ by
    have h := hnear_bd lam z_bar hz_bar0 x
    rwa [abs_of_pos (sub_pos.mpr ((mem_leftHalfSpace_iff lam x).mp hx))] at h
  have hhopf := antisymm_hopf_lower_bound hs₀ hs₁ hD hC_n hc₀
    hΩr_open hΩr_bdd hΩr_diam hfoldr hur_cont hur_cd hur_ext hur_nn hur_lap
    hφ_cd.continuous
    (IsLocC11On.of_contDiffOn_two isOpen_univ (hφ_cd.of_le (by norm_num)).contDiffOn)
    hφ_ls (nearBarrier_antisymm (R / 2) lam hz_bar0) hφ_supp hφ_lap
    hD_meas hD_left hD_out hD_refl hD_ge zr hzr_left
  have hφ_val : (3 / 4 : ℝ) ^ 4 * (lam - zr 0) ≤ φ zr := by
    dsimp only [φ]
    rw [nearBarrier_apply, scaledBump4_apply]
    have harg : ‖(R / 2)⁻¹ • (zr - z_bar)‖ ≤ 1 / 2 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr (half_pos hR)).le, hzr_bar_norm,
        ← div_eq_inv_mul, div_le_iff₀ (half_pos hR)]
      linarith
    have hbase : 3 / 4 ≤ 1 - ‖(R / 2)⁻¹ • (zr - z_bar)‖ ^ 2 := by
      nlinarith [norm_nonneg ((R / 2)⁻¹ • (zr - z_bar))]
    have hpow : (3 / 4 : ℝ) ^ 4 ≤ max (1 - ‖(R / 2)⁻¹ • (zr - z_bar)‖ ^ 2) 0 ^ 4 := by
      rw [max_eq_left (by linarith)]
      exact pow_le_pow_left₀ (by positivity) hbase 4
    nlinarith
  have hI_nn : 0 ≤ ∫ y in D, (lam - y 0) := setIntegral_nonneg hD_meas fun y hy ↦
    sub_nonneg.mpr ((mem_leftHalfSpace_iff lam y).mp (hD_left hy)).le
  have hc_ker : 0 < MeasureTheory.fractionalKernelConst n (2 * s) :=
    MeasureTheory.fractionalKernelConst_pos n (by positivity) (by linarith)
  have heps_nn : 0 ≤ (MeasureTheory.fractionalKernelConst n (2 * s) * ((n : ℝ) + 2 * s) /
      (D_max ^ ((n : ℝ) + 2 * s + 2) * C_n)) * c₀ * (∫ y in D, (lam - y 0)) := by positivity
  have h1 := mul_le_mul_of_nonneg_left hφ_val heps_nn
  have hstep : ((MeasureTheory.fractionalKernelConst n (2 * s) * ((n : ℝ) + 2 * s) /
      (D_max ^ ((n : ℝ) + 2 * s + 2) * C_n)) * c₀ * (∫ y in D, (lam - y 0)) * (3 / 4 : ℝ) ^ 4) *
      (lam - zr 0) ≤ (2 * L) * (lam - zr 0) := by linarith
  exact le_of_mul_le_mul_right hstep hpos_d

private lemma weighted_sdiff_far_case {n : ℕ} [NeZero n] {s R D_max C_f c₀ lam L : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) (hR : 0 < R) (hD : 0 < D_max) (hC_f : 0 < C_f) (hc₀ : 0 < c₀)
    {Ωr : Set (EuclideanSpace ℝ (Fin n))} (hΩr_open : IsOpen Ωr)
    (hΩr_bdd : Bornology.IsBounded Ωr) (hΩr_diam : Metric.diam Ωr ≤ D_max)
    (hfoldr : ∀ y ∈ Ωr ∩ leftHalfSpace n lam, hyperplaneReflect lam y ∈ Ωr)
    {ur : EuclideanSpace ℝ (Fin n) → ℝ} (hur_cont : Continuous ur)
    (hur_cd : ContDiffOn ℝ 2 ur Ωr) (hur_ext : ∀ y ∉ Ωr, ur y = 0)
    (hur_nn : ∀ y, 0 ≤ ur y) (hur_lap : ∀ y ∈ Ωr, fracLaplacianPointwise s ur y = 1)
    (hfar_bd : ∀ (l : ℝ) (z x : EuclideanSpace ℝ (Fin n)),
      |fracLaplacianPointwise s (farBarrier (R / 8) l z) x| ≤ C_f * |l - x 0|)
    {D : Set (EuclideanSpace ℝ (Fin n))} (hD_meas : MeasurableSet D)
    (hD_left : D ⊆ leftHalfSpace n lam) (hD_out : ∀ y ∈ D, y ∉ Ωr)
    (hD_refl : ∀ y ∈ D, hyperplaneReflect lam y ∈ Ωr)
    (hD_ge : ∀ y ∈ D, c₀ ≤ ur (hyperplaneReflect lam y) - ur y)
    {zr : EuclideanSpace ℝ (Fin n)} (hball_zr : ball zr R ⊆ Ωr)
    (hzr_left : zr ∈ leftHalfSpace n lam) (hfar : R / 4 < lam - zr 0)
    (hv_le : ur (hyperplaneReflect lam zr) - ur zr ≤ L * D_max) :
    (MeasureTheory.fractionalKernelConst n (2 * s) * ((n : ℝ) + 2 * s) /
      (D_max ^ ((n : ℝ) + 2 * s + 2) * C_f)) * c₀ * (∫ y in D, (lam - y 0)) ≤ L * D_max := by
  let φ : EuclideanSpace ℝ (Fin n) → ℝ := farBarrier (R / 8) lam zr
  have hφ_cd : ContDiff ℝ 3 φ := contDiff_farBarrier (R / 8) lam zr
  have hφ_supp : ∀ y ∈ leftHalfSpace n lam, y ∉ Ωr → φ y = 0 := fun y hy hyΩ ↦ by
    dsimp only [φ]
    rw [farBarrier_apply]
    have h1 : y ∉ ball zr (R / 8) := fun hb ↦ hyΩ (hball_zr (ball_subset_ball (by linarith) hb))
    have h2 : y ∉ ball (hyperplaneReflect lam zr) (R / 8) := fun hb ↦ by
      rw [mem_ball, dist_eq_norm] at hb
      have hcoord : |y 0 - (hyperplaneReflect lam zr) 0| ≤ ‖y - hyperplaneReflect lam zr‖ := by
        have := PiLp.norm_apply_le (y - hyperplaneReflect lam zr) (0 : Fin n)
        simpa only [PiLp.sub_apply, Real.norm_eq_abs] using this
      rw [hyperplaneReflect_apply] at hcoord
      simp only [↓reduceIte] at hcoord
      have hyl : y 0 < lam := (mem_leftHalfSpace_iff lam y).mp hy
      have habs : 2 * lam - zr 0 - y 0 ≤ |y 0 - (2 * lam - zr 0)| := by
        rw [abs_sub_comm]; exact le_abs_self _
      linarith
    rw [scaledBump4_eq_zero_of_not_mem_ball (by positivity) h1,
      scaledBump4_eq_zero_of_not_mem_ball (by positivity) h2, sub_self]
  have hφ_ls : MemWeightedLs s φ := by
    have hφ_eq : φ = scaledBump4 (R / 8) zr - scaledBump4 (R / 8) (hyperplaneReflect lam zr) :=
      funext fun x ↦ farBarrier_apply (R / 8) lam zr x
    rw [hφ_eq]
    exact (memWeightedLs_of_continuous_zero_outside_bounded hs₀
      (isBounded_ball (x := zr) (r := R / 8))
      (contDiff_scaledBump4 (R / 8) zr).continuous
      fun y hy ↦ scaledBump4_eq_zero_of_not_mem_ball (by positivity) hy).sub
      (memWeightedLs_of_continuous_zero_outside_bounded hs₀
        (isBounded_ball (x := hyperplaneReflect lam zr) (r := R / 8))
        (contDiff_scaledBump4 (R / 8) (hyperplaneReflect lam zr)).continuous
        fun y hy ↦ scaledBump4_eq_zero_of_not_mem_ball (by positivity) hy)
  have hφ_lap : ∀ x ∈ leftHalfSpace n lam,
      |fracLaplacianPointwise s φ x| ≤ C_f * (lam - x 0) := fun x hx ↦ by
    have h := hfar_bd lam zr x
    rwa [abs_of_pos (sub_pos.mpr ((mem_leftHalfSpace_iff lam x).mp hx))] at h
  have hhopf := antisymm_hopf_lower_bound hs₀ hs₁ hD hC_f hc₀
    hΩr_open hΩr_bdd hΩr_diam hfoldr hur_cont hur_cd hur_ext hur_nn hur_lap
    hφ_cd.continuous
    (IsLocC11On.of_contDiffOn_two isOpen_univ (hφ_cd.of_le (by norm_num)).contDiffOn)
    hφ_ls (farBarrier_antisymm (R / 8) lam zr) hφ_supp hφ_lap
    hD_meas hD_left hD_out hD_refl hD_ge zr hzr_left
  have hφ_zr : φ zr = 1 := by
    dsimp only [φ]
    rw [farBarrier_apply, scaledBump4_self]
    have hnot : zr ∉ ball (hyperplaneReflect lam zr) (R / 8) := fun hb ↦ by
      rw [mem_ball, dist_eq_norm] at hb
      have hcoord : |zr 0 - (hyperplaneReflect lam zr) 0| ≤
          ‖zr - hyperplaneReflect lam zr‖ := by
        have := PiLp.norm_apply_le (zr - hyperplaneReflect lam zr) (0 : Fin n)
        simpa only [PiLp.sub_apply, Real.norm_eq_abs] using this
      rw [hyperplaneReflect_apply] at hcoord
      simp only [↓reduceIte] at hcoord
      have habs : 2 * (lam - zr 0) ≤ |zr 0 - (2 * lam - zr 0)| := by
        rw [abs_sub_comm]
        have : 2 * lam - zr 0 - zr 0 = 2 * (lam - zr 0) := by ring
        rw [← this]; exact le_abs_self _
      linarith
    rw [scaledBump4_eq_zero_of_not_mem_ball (by positivity) hnot, sub_zero]
  rw [hφ_zr, mul_one] at hhopf
  exact hhopf.trans hv_le

private lemma weighted_sdiff_orth_case {n : ℕ} [NeZero n] {s R D_max C_n c₀ lam L : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) (hR : 0 < R) (hD : 0 < D_max) (hC_n : 0 < C_n) (hc₀ : 0 < c₀)
    {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1)
    {Ωr : Set (EuclideanSpace ℝ (Fin n))} (hΩr_open : IsOpen Ωr)
    (hΩr_bdd : Bornology.IsBounded Ωr) (hΩr_diam : Metric.diam Ωr ≤ D_max)
    (hfoldr : ∀ y ∈ Ωr ∩ leftHalfSpace n lam, hyperplaneReflect lam y ∈ Ωr)
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hur_cont : Continuous (u ∘ (orthoToFirstCoord he).symm))
    (hur_cd : ContDiffOn ℝ 2 (u ∘ (orthoToFirstCoord he).symm) Ωr)
    (hur_ext : ∀ y ∉ Ωr, (u ∘ (orthoToFirstCoord he).symm) y = 0)
    (hur_nn : ∀ y, 0 ≤ (u ∘ (orthoToFirstCoord he).symm) y)
    (hur_lap : ∀ y ∈ Ωr, fracLaplacianPointwise s (u ∘ (orthoToFirstCoord he).symm) y = 1)
    (hnear_bd : ∀ (l : ℝ) (z_bar : EuclideanSpace ℝ (Fin n)), z_bar 0 = l →
      ∀ x, |fracLaplacianPointwise s (nearBarrier (R / 2) l z_bar) x| ≤ C_n * |l - x 0|)
    {D : Set (EuclideanSpace ℝ (Fin n))} (hD_meas : MeasurableSet D)
    (hD_left : D ⊆ leftHalfSpace n lam) (hD_out : ∀ y ∈ D, y ∉ Ωr)
    (hD_refl : ∀ y ∈ D, hyperplaneReflect lam y ∈ Ωr)
    (hD_ge : ∀ y ∈ D, c₀ ≤ (u ∘ (orthoToFirstCoord he).symm) (hyperplaneReflect lam y) -
      (u ∘ (orthoToFirstCoord he).symm) y)
    {z : EuclideanSpace ℝ (Fin n)} (hball_Qz : ball (orthoToFirstCoord he z) R ⊆ Ωr)
    (hz_eq_lam : ⟪z, e⟫ = lam) (hu_fd : HasFDerivAt u (fderiv ℝ u z) z)
    (hdir_le : |fderiv ℝ u z e| ≤ L) :
    (MeasureTheory.fractionalKernelConst n (2 * s) * ((n : ℝ) + 2 * s) /
      (D_max ^ ((n : ℝ) + 2 * s + 2) * C_n)) * c₀ * (∫ y in D, (lam - y 0)) ≤ 2 * L := by
  let Q := orthoToFirstCoord he
  let zr : EuclideanSpace ℝ (Fin n) := Q z
  have hzr_zero : zr 0 = lam := by rw [orthoToFirstCoord_apply_zero he z, hz_eq_lam]
  let φ : EuclideanSpace ℝ (Fin n) → ℝ := nearBarrier (R / 2) lam zr
  have hφ_cd : ContDiff ℝ 3 φ := contDiff_nearBarrier (R / 2) lam zr
  have hφ_supp : ∀ y ∈ leftHalfSpace n lam, y ∉ Ωr → φ y = 0 := fun y _ hy ↦ by
    dsimp only [φ]
    rw [nearBarrier_apply, scaledBump4_eq_zero_of_not_mem_ball (half_pos hR)
      (fun hb ↦ hy (hball_Qz (ball_subset_ball (by linarith) hb))), mul_zero]
  have hφ_ls : MemWeightedLs s φ :=
    memWeightedLs_of_continuous_zero_outside_bounded hs₀ (isBounded_ball (x := zr) (r := R / 2))
      hφ_cd.continuous fun y hy ↦ by
        dsimp only [φ]
        rw [nearBarrier_apply, scaledBump4_eq_zero_of_not_mem_ball (half_pos hR) hy, mul_zero]
  have hφ_lap : ∀ x ∈ leftHalfSpace n lam,
      |fracLaplacianPointwise s φ x| ≤ C_n * (lam - x 0) := fun x hx ↦ by
    have h := hnear_bd lam zr hzr_zero x
    rwa [abs_of_pos (sub_pos.mpr ((mem_leftHalfSpace_iff lam x).mp hx))] at h
  have hhopf := antisymm_hopf_lower_bound hs₀ hs₁ hD hC_n hc₀
    hΩr_open hΩr_bdd hΩr_diam hfoldr hur_cont hur_cd hur_ext hur_nn hur_lap
    hφ_cd.continuous
    (IsLocC11On.of_contDiffOn_two isOpen_univ (hφ_cd.of_le (by norm_num)).contDiffOn)
    hφ_ls (nearBarrier_antisymm (R / 2) lam hzr_zero) hφ_supp hφ_lap
    hD_meas hD_left hD_out hD_refl hD_ge
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single (0 : Fin n) (1 : ℝ)
  have hQ_symm_e₀ : Q.symm e₀ = e := by
    apply Q.injective; rw [Q.apply_symm_apply, orthoToFirstCoord_apply_self he]
  let pref : ℝ := (MeasureTheory.fractionalKernelConst n (2 * s) * ((n : ℝ) + 2 * s) /
      (D_max ^ ((n : ℝ) + 2 * s + 2) * C_n)) * c₀ * (∫ y in D, (lam - y 0))
  have hstep_ray : ∀ t : ℝ, 0 < t →
      pref * scaledBump4 (R / 2) zr (zr - t • e₀) ≤
        t⁻¹ * (u (z + t • e) - u (z - t • e)) := fun t ht ↦ by
    have he₀0 : e₀ 0 = 1 := by simp [e₀, EuclideanSpace.single]
    have hxt_left : zr - t • e₀ ∈ leftHalfSpace n lam := by
      rw [mem_leftHalfSpace_iff, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
        hzr_zero, he₀0, mul_one]
      linarith
    have hval := hhopf (zr - t • e₀) hxt_left
    have hφ_t : φ (zr - t • e₀) = t * scaledBump4 (R / 2) zr (zr - t • e₀) := by
      dsimp only [φ]
      rw [nearBarrier_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hzr_zero, he₀0,
        mul_one, sub_sub_cancel]
    have hrefl_t : hyperplaneReflect lam (zr - t • e₀) = zr + t • e₀ := by
      ext i
      simp only [hyperplaneReflect_apply, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul]
      split_ifs with hi
      · subst hi; rw [hzr_zero, he₀0]; ring
      · have hs : e₀ i = 0 := by simp [e₀, EuclideanSpace.single, hi]
        rw [hs]; ring
    have hu_t : (u ∘ (orthoToFirstCoord he).symm) (hyperplaneReflect lam (zr - t • e₀)) -
        (u ∘ (orthoToFirstCoord he).symm) (zr - t • e₀) =
        u (z + t • e) - u (z - t • e) := by
      rw [hrefl_t]
      dsimp only [zr, Q, Function.comp_apply]
      rw [map_add, map_sub, map_smul, LinearIsometryEquiv.symm_apply_apply, hQ_symm_e₀]
    dsimp only at hval
    rw [hφ_t, hu_t] at hval
    have hval' : t * (pref * scaledBump4 (R / 2) zr (zr - t • e₀)) ≤
        u (z + t • e) - u (z - t • e) := by
      have : pref * (t * scaledBump4 (R / 2) zr (zr - t • e₀)) ≤
          u (z + t • e) - u (z - t • e) := hval
      linarith
    have hmul := mul_le_mul_of_nonneg_left hval' (inv_pos.mpr ht).le
    rwa [← mul_assoc, inv_mul_cancel₀ ht.ne', one_mul] at hmul
  have hlhs_tend : Tendsto (fun t : ℝ ↦ pref * scaledBump4 (R / 2) zr (zr - t • e₀))
      (𝓝[>] 0) (𝓝 pref) := by
    have hc : Continuous (fun t : ℝ ↦ pref * scaledBump4 (R / 2) zr (zr - t • e₀)) :=
      continuous_const.mul ((contDiff_scaledBump4 (R / 2) zr).continuous.comp
        (continuous_const.sub (continuous_id.smul continuous_const)))
    have h0 : pref * scaledBump4 (R / 2) zr (zr - (0 : ℝ) • e₀) = pref := by
      simp [scaledBump4_self]
    exact (hc.tendsto' 0 _ h0).mono_left nhdsWithin_le_nhds
  have hrhs_tend : Tendsto (fun t : ℝ ↦ t⁻¹ * (u (z + t • e) - u (z - t • e)))
      (𝓝[>] 0) (𝓝 (2 * fderiv ℝ u z e)) := by
    have hd_p : HasDerivAt (fun t : ℝ ↦ u (z + t • e)) (fderiv ℝ u z e) 0 := by
      have h1 : HasDerivAt (fun t : ℝ ↦ z + t • e) e 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add z
      exact (show HasFDerivAt u (fderiv ℝ u z) (z + (0 : ℝ) • e) by simpa using hu_fd)
        |>.comp_hasDerivAt 0 h1
    have hd_m : HasDerivAt (fun t : ℝ ↦ u (z - t • e)) (-(fderiv ℝ u z e)) 0 := by
      have h1 : HasDerivAt (fun t : ℝ ↦ z - t • e) (-e) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_sub z
      have h2 := (show HasFDerivAt u (fderiv ℝ u z) (z - (0 : ℝ) • e) by simpa using hu_fd)
        |>.comp_hasDerivAt 0 h1
      exact h2.congr_deriv (map_neg (fderiv ℝ u z) e)
    have hd_sub : HasDerivAt (fun t : ℝ ↦ u (z + t • e) - u (z - t • e))
        (2 * fderiv ℝ u z e) 0 := (hd_p.sub hd_m).congr_deriv (by ring)
    simpa only [zero_add, zero_smul, add_zero, sub_zero, sub_self, smul_eq_mul] using
      hd_sub.tendsto_slope_zero_right
  have hlim : pref ≤ 2 * fderiv ℝ u z e :=
    le_of_tendsto_of_tendsto hlhs_tend hrhs_tend
      (Eventually.mono self_mem_nhdsWithin fun t ht ↦ hstep_ray t ht)
  exact hlim.trans (by linarith [le_abs_self (fderiv ℝ u z e), hdir_le])

/-- **Directional weighted symmetric-difference bound**: for `n ≥ 2`, `0 < s < 1`, `0 < R`,
`0 < D_max`, there exists `C_dir > 0` depending only on `(n, s, R, D_max)` such that for every
`C¹` domain `G`, parallel `C²` domain `Ω = G + ball 0 R` with `diam Ω ≤ D_max`, torsion solution
`u`, unit direction `e`, and `ρ ∈ (0, R)`, writing `lam = critLevel Ω e` and
`Ω₁ = cap Ω e lam ∪ reflectPlane e lam '' cap Ω e lam`,
`∫ x in (Ω \ Ω₁) ∩ (G + ball 0 (R - ρ)), (⟪x, e⟫ - lam) ≤ C_dir * ρ ^ (-s) * L`. -/
theorem directional_weighted_sdiff_bound {n : ℕ} (hn : 2 ≤ n)
    {s R D_max : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) (hR : 0 < R) (hD : 0 < D_max) :
    ∃ C_dir : ℝ, 0 < C_dir ∧
      ∀ (G : Set (EuclideanSpace ℝ (Fin n))) (u : EuclideanSpace ℝ (Fin n) → ℝ)
        (e : EuclideanSpace ℝ (Fin n)) (ρ : ℝ),
        IsBoundedCkHolderDomain 1 0 G →
        IsBoundedCkHolderDomain 2 0 (G + ball 0 R) →
        Metric.diam (G + ball 0 R) ≤ D_max →
        Continuous u →
        ContDiffOn ℝ 2 u (G + ball 0 R) →
        (∀ x ∉ G + ball 0 R, u x = 0) →
        (∀ x ∈ G + ball 0 R, 0 < u x) →
        (∀ x ∈ G + ball 0 R, fracLaplacianPointwise s u x = 1) →
        BddAbove (PaperLib.Metric.lipQuotientSetOn (frontier G) u) →
        ‖e‖ = 1 →
        0 < ρ → ρ < R →
        let Ω : Set (EuclideanSpace ℝ (Fin n)) := G + ball 0 R
        let lam : ℝ := critLevel Ω e
        let Ω₁ : Set (EuclideanSpace ℝ (Fin n)) :=
          cap Ω e lam ∪ reflectPlane e lam '' cap Ω e lam
        ∫ x in (Ω \ Ω₁) ∩ (G + ball (0 : EuclideanSpace ℝ (Fin n)) (R - ρ)),
          (⟪x, e⟫ - lam) ≤
            C_dir * ρ ^ (-s) * PaperLib.Metric.lipSeminormOn (frontier G) u := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨C_n, hC_n, hnear_bd⟩ := exists_nearBarrier_fracLap_bound (n := n) hs₀ hs₁ (half_pos hR)
  obtain ⟨C_f, hC_f, hfar_bd⟩ :=
    exists_farBarrier_fracLap_bound (n := n) hs₀ hs₁ (by positivity : 0 < R / 8)
  have hc_ker : 0 < MeasureTheory.fractionalKernelConst n (2 * s) :=
    MeasureTheory.fractionalKernelConst_pos n (by positivity) (by linarith)
  have hc_tor : 0 < MeasureTheory.ballTorsionConst n s :=
    MeasureTheory.ballTorsionConst_pos (by omega) hs₀ hs₁
  let c_in : ℝ := (MeasureTheory.ballTorsionConst n s)⁻¹ * R ^ s
  have hc_in : 0 < c_in := by dsimp only [c_in]; positivity
  let K_n : ℝ := (MeasureTheory.fractionalKernelConst n (2 * s) * ((n : ℝ) + 2 * s) /
    (D_max ^ ((n : ℝ) + 2 * s + 2) * C_n)) * c_in
  let K_f : ℝ := (MeasureTheory.fractionalKernelConst n (2 * s) * ((n : ℝ) + 2 * s) /
    (D_max ^ ((n : ℝ) + 2 * s + 2) * C_f)) * c_in
  have hK_n : 0 < K_n := by dsimp only [K_n]; positivity
  have hK_f : 0 < K_f := by dsimp only [K_f]; positivity
  let C_dir : ℝ := max (2 / ((3 / 4 : ℝ) ^ 4 * K_n)) (D_max / K_f)
  have hC_dir : 0 < C_dir := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨C_dir, hC_dir, fun G u e ρ hG hΩ hdiam hu_cont hu_cd hu_ext hu_pos hu_lap
    hL_bdd he hρ₀ hρR ↦ ?_⟩
  intro Ω lam Ω₁
  set L : ℝ := PaperLib.Metric.lipSeminormOn (frontier G) u
  have hL_nn : 0 ≤ L := PaperLib.Metric.lipSeminormOn_nonneg (frontier G) u
  have hL_lip : ∀ x ∈ frontier G, ∀ y ∈ frontier G, |u x - u y| ≤ L * dist x y :=
    (PaperLib.Metric.lipSeminormOn_le_iff_real hL_nn hL_bdd
      fun _ _ _ _ hd ↦ congrArg u (dist_eq_zero.mp hd)).mp le_rfl
  have hG_open : IsOpen G := hG.isOpen
  have hG_bdd : Bornology.IsBounded G := hG.isBounded
  have hΩ_open : IsOpen Ω := hΩ.isOpen
  have hΩ_ne : Ω.Nonempty := hΩ.nonempty
  have hΩ_bdd : Bornology.IsBounded Ω := hΩ.isBounded
  obtain ⟨r₀G, M_G, hG_c1⟩ := (isBoundedCkHolderDomain_iff.mp hG).2.2.2
  obtain ⟨r₀Ω, M_Ω, hΩ_c2⟩ := (isBoundedCkHolderDomain_iff.mp hΩ).2.2.2
  obtain ⟨_, hquad⟩ := ckHolderBoundary_quadratic_trap_and_balls hΩ_c2
  classical
  let ν : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun z ↦
    if hz : z ∈ frontier Ω then -(hquad z hz).choose else 0
  have hν : ∀ z ∈ frontier Ω, HasOutwardUnitNormalAt Ω (ν z) z := fun z hz ↦ by
    dsimp only [ν]; simp only [hz, ↓reduceDIte]; exact (hquad z hz).choose_spec.2.1
  have hballs : ∀ z ∈ frontier Ω, ball (z - R • ν z) R ⊆ Ω := fun z hz ↦
    (parallel_frontier_shift_mem_frontier hG_open hG_bdd hR hz (hν z hz)).2.1
  obtain ⟨hfold_lam, p, hp_fr, z, _, hball_z, hpz_vec, hz_le_lam, hcases⟩ :=
    exists_critical_touching_point_geom hΩ_ne hΩ_bdd hΩ_c2 hR hν hballs he
  have hz_eq_shift : z = p - R • ν p := by rw [← hpz_vec]; abel
  obtain ⟨hz_frG, _, hdisj_p⟩ := by
    have h := parallel_frontier_shift_mem_frontier hG_open hG_bdd hR hp_fr (hν p hp_fr)
    rwa [← hz_eq_shift] at h
  have hνp_u : ‖ν p‖ = 1 := by
    have hn := (hasInwardUnitNormalAt_iff.mp (hasOutwardUnitNormalAt_iff.mp (hν p hp_fr)).1).2.1
    rwa [norm_neg] at hn
  -- Rotate coordinates so `e ↦ e₀`
  let Q : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) := orthoToFirstCoord he
  let Ωr : Set (EuclideanSpace ℝ (Fin n)) := Q '' Ω
  let ur : EuclideanSpace ℝ (Fin n) → ℝ := u ∘ Q.symm
  have hΩr_open : IsOpen Ωr := Q.toHomeomorph.isOpenMap Ω hΩ_open
  have hΩr_bdd : Bornology.IsBounded Ωr := Q.isometry.lipschitzWith.isBounded_image hΩ_bdd
  have hΩr_diam : Metric.diam Ωr ≤ D_max := by
    have heq : Metric.diam Ωr = Metric.diam Ω := Q.isometry.diam_image Ω
    rw [heq]; exact hdiam
  have hfoldr : ∀ y ∈ Ωr ∩ leftHalfSpace n lam, hyperplaneReflect lam y ∈ Ωr := by
    rintro y ⟨⟨x, hxΩ, rfl⟩, hy_left⟩
    have hx_lt : ⟪x, e⟫ < lam := by
      rw [← orthoToFirstCoord_apply_zero he x]; exact (mem_leftHalfSpace_iff lam (Q x)).mp hy_left
    rw [← orthoToFirstCoord_reflectPlane he lam x]
    exact ⟨reflectPlane e lam x, hfold_lam x (mem_cap_iff.mpr ⟨hxΩ, hx_lt⟩), rfl⟩
  have hur_cont : Continuous ur := hu_cont.comp Q.symm.continuous
  have hur_cd : ContDiffOn ℝ 2 ur Ωr :=
    hu_cd.comp Q.symm.contDiff.contDiffOn
      (by rintro _ ⟨x, hx, rfl⟩; simpa only [LinearIsometryEquiv.symm_apply_apply] using hx)
  have hur_ext : ∀ y ∉ Ωr, ur y = 0 := fun y hy ↦ by
    apply hu_ext
    intro hmem
    exact hy ⟨Q.symm y, hmem, Q.apply_symm_apply y⟩
  have hur_nn : ∀ y, 0 ≤ ur y := fun y ↦ by
    dsimp only [ur, Function.comp_apply]
    by_cases hy : Q.symm y ∈ Ω
    · exact (hu_pos _ hy).le
    · rw [hu_ext _ hy]
  have hur_lap : ∀ y ∈ Ωr, fracLaplacianPointwise s ur y = 1 := by
    rintro _ ⟨x, hx, rfl⟩
    rw [show ur = u ∘ Q.symm from rfl,
      fracLaplacianPointwise_comp_linearIsometryEquiv Q.symm, Q.symm_apply_apply]
    exact hu_lap x hx
  -- Set up `S_ρ` and `D_ρ`
  let U_ρ : Set (EuclideanSpace ℝ (Fin n)) := (Ω \ Ω₁) ∩ (G + ball 0 (R - ρ))
  let S_ρ : Set (EuclideanSpace ℝ (Fin n)) := U_ρ ∩ {x | lam < ⟪x, e⟫}
  have hΩ₁_open : IsOpen Ω₁ := by
    refine (isOpen_cap_of_isOpen hΩ_open e lam).union ?_
    have heq : reflectPlane e lam '' cap Ω e lam = reflectPlane e lam ⁻¹' cap Ω e lam := by
      ext y; simp only [mem_image, mem_preimage]
      exact ⟨fun ⟨a, ha, hay⟩ ↦ hay ▸ (reflectPlane_involutive_unit he lam a).symm ▸ ha,
        fun hy ↦ ⟨reflectPlane e lam y, hy, reflectPlane_involutive_unit he lam y⟩⟩
    rw [heq]
    exact (isOpen_cap_of_isOpen hΩ_open e lam).preimage
      ((reflectPlaneAffineEquiv he lam).continuous.congr (reflectPlaneAffineEquiv_apply he lam))
  have hU_ρ_meas : MeasurableSet U_ρ :=
    (hΩ_open.measurableSet.diff hΩ₁_open.measurableSet).inter hG_open.add_right.measurableSet
  have hS_ρ_meas : MeasurableSet S_ρ :=
    hU_ρ_meas.inter
      (isOpen_lt continuous_const (continuous_id.inner continuous_const)).measurableSet
  have hU_ge : ∀ x ∈ U_ρ, lam ≤ ⟪x, e⟫ := fun x hx ↦ by
    by_contra hlt
    exact hx.1.2 (Or.inl (mem_cap_iff.mpr ⟨hx.1.1, not_le.mp hlt⟩))
  have hU_eq_S : ∫ x in U_ρ, (⟪x, e⟫ - lam) = ∫ x in S_ρ, (⟪x, e⟫ - lam) := by
    have hsplit : U_ρ = S_ρ ∪ (U_ρ \ S_ρ) := (union_sdiff_cancel inter_subset_left).symm
    have hint_U : IntegrableOn (fun x ↦ ⟪x, e⟫ - lam) U_ρ volume := by
      have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦ ⟪x, e⟫ - lam) :=
        (continuous_id.inner continuous_const).sub continuous_const
      exact (hcont.continuousOn.integrableOn_compact hΩ_bdd.isCompact_closure).mono_set
        (inter_subset_left.trans (sdiff_subset.trans subset_closure))
    have hzero : ∫ x in U_ρ \ S_ρ, (⟪x, e⟫ - lam) = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
      have hge := hU_ge x hx.1
      have hle : ⟪x, e⟫ ≤ lam := by
        by_contra hgt; exact hx.2 ⟨hx.1, not_le.mp hgt⟩
      linarith
    conv_lhs => rw [hsplit]
    rw [setIntegral_union disjoint_sdiff_self_right (hU_ρ_meas.diff hS_ρ_meas)
      (hint_U.mono_set inter_subset_left) (hint_U.mono_set sdiff_subset), hzero, add_zero]
  let T : EuclideanSpace ℝ (Fin n) ≃ᵢ EuclideanSpace ℝ (Fin n) :=
    Q.toIsometryEquiv.trans (hyperplaneReflectEquiv lam)
  have hT_apply : ∀ x, T x = hyperplaneReflect lam (Q x) := fun x ↦
    hyperplaneReflectEquiv_apply lam (Q x)
  let D_ρ : Set (EuclideanSpace ℝ (Fin n)) := T '' S_ρ
  have hD_meas : MeasurableSet D_ρ :=
    T.toHomeomorph.measurableEmbedding.measurableSet_image.mpr hS_ρ_meas
  have hD_left : D_ρ ⊆ leftHalfSpace n lam := by
    rintro _ ⟨x, hx, rfl⟩
    rw [mem_leftHalfSpace_iff, hT_apply, hyperplaneReflect_apply]
    simp only [↓reduceIte]
    rw [orthoToFirstCoord_apply_zero he x]
    have hgt : lam < ⟪x, e⟫ := hx.2
    linarith
  have hD_out : ∀ y ∈ D_ρ, y ∉ Ωr := by
    rintro _ ⟨x, hx, rfl⟩ ⟨w, hwΩ, hweq⟩
    have hxeq : w = reflectPlane e lam x := by
      apply Q.injective
      rw [hT_apply] at hweq
      rw [hweq, orthoToFirstCoord_reflectPlane he lam x]
    have hw_lt : ⟪w, e⟫ < lam := by
      have hgt : lam < ⟪x, e⟫ := hx.2
      rw [hxeq, reflectPlane_apply, inner_add_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq, he, one_pow, mul_one]
      linarith
    have hx_mem : x ∈ reflectPlane e lam '' cap Ω e lam :=
      ⟨w, mem_cap_iff.mpr ⟨hwΩ, hw_lt⟩, by rw [hxeq, reflectPlane_involutive_unit he lam]⟩
    exact hx.1.1.2 (Or.inr hx_mem)
  have hD_refl : ∀ y ∈ D_ρ, hyperplaneReflect lam y ∈ Ωr := by
    rintro _ ⟨x, hx, rfl⟩
    rw [hT_apply, hyperplaneReflect_involutive]
    exact ⟨x, hx.1.1.1, rfl⟩
  have hD_ge : ∀ y ∈ D_ρ, c_in * ρ ^ s ≤ ur (hyperplaneReflect lam y) - ur y := by
    rintro y hy
    rw [hur_ext y (hD_out y hy), sub_zero]
    rcases hy with ⟨x, hx, rfl⟩
    dsimp only [ur, Function.comp_apply]
    rw [hT_apply, hyperplaneReflect_involutive, Q.symm_apply_apply]
    exact parallel_interior_lower_bound (by omega) hs₀ hs₁ hρ₀ hρR hG_open hG_bdd hu_cont hu_cd
      hu_ext hu_pos hu_lap x hx.1.2
  have hT_mp : MeasurePreserving T volume volume := by
    have hhr_mp : MeasurePreserving (hyperplaneReflectEquiv (n := n) lam) volume volume := by
      have heq : (hyperplaneReflectEquiv lam : EuclideanSpace ℝ (Fin n) → _) =
          reflectPlane (EuclideanSpace.single 0 1) lam := by
        ext x i
        rw [hyperplaneReflectEquiv_apply, hyperplaneReflect_apply, reflectPlane_apply,
          PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, EuclideanSpace.inner_single_right,
          conj_trivial]
        have hs : (EuclideanSpace.single (0 : Fin n) (1 : ℝ)) i = if i = 0 then 1 else 0 := by
          simp [EuclideanSpace.single]
        rw [hs]
        split_ifs with h
        · subst h; ring
        · ring
      have he₀_u : ‖EuclideanSpace.single (0 : Fin n) (1 : ℝ)‖ = 1 := by
        rw [PiLp.norm_single, Real.norm_eq_abs, abs_one]
      have hdecomp : reflectPlane (EuclideanSpace.single (0 : Fin n) (1 : ℝ)) lam =
          (fun y ↦ y + (2 * lam) • EuclideanSpace.single (0 : Fin n) (1 : ℝ)) ∘
            ⇑(reflectPlaneLinearEquiv he₀_u) := by
        funext y
        simp only [Function.comp_apply, reflectPlaneLinearEquiv_apply, reflectPlane_apply]
        rw [mul_sub, sub_smul]; abel
      rw [heq, hdecomp]
      exact (measurePreserving_add_right volume _).comp
        (reflectPlaneLinearEquiv he₀_u).measurePreserving
    exact hhr_mp.comp Q.measurePreserving
  have hI_eq : ∫ y in D_ρ, (lam - y 0) = ∫ x in U_ρ, (⟪x, e⟫ - lam) := by
    rw [hU_eq_S]
    have hmap := hT_mp.setIntegral_image_emb T.toHomeomorph.measurableEmbedding
      (fun y : EuclideanSpace ℝ (Fin n) ↦ lam - y 0) S_ρ
    rw [show D_ρ = T '' S_ρ from rfl, hmap]
    refine setIntegral_congr_fun hS_ρ_meas fun x _ ↦ ?_
    rw [hT_apply, hyperplaneReflect_apply]
    simp only [↓reduceIte]
    rw [orthoToFirstCoord_apply_zero he x]
    ring
  set I_D : ℝ := ∫ y in D_ρ, (lam - y 0)
  rw [← hI_eq]
  have hI_nn : 0 ≤ I_D := setIntegral_nonneg hD_meas fun y hy ↦
    sub_nonneg.mpr ((mem_leftHalfSpace_iff lam y).mp (hD_left hy)).le
  have hball_Qz : ball (Q z) R ⊆ Ωr := fun y hy ↦ by
    refine ⟨Q.symm y, hball_z ?_, Q.apply_symm_apply y⟩
    rw [mem_ball, dist_eq_norm] at hy ⊢
    simpa only [Q.symm_apply_apply, LinearIsometryEquiv.norm_map, map_sub] using
      (show ‖Q.symm (y - Q z)‖ < R by simpa only [LinearIsometryEquiv.norm_map] using hy)
  -- Split on Case A (internal boundary touching) vs Case B (orthogonal-normal touching)
  rcases hcases with ⟨hp_lt, hp'_fr, hνp'_eq⟩ | ⟨hp_eq, hz_eq_lam, hνe_zero⟩
  · -- Case A: `⟪p, e⟫ < lam`, `p' = reflectPlane e lam p ∈ frontier Ω`
    let p' : EuclideanSpace ℝ (Fin n) := reflectPlane e lam p
    let z' : EuclideanSpace ℝ (Fin n) := reflectPlane e lam z
    have hz'_eq : z' = p' - R • ν p' := by
      dsimp only [z', p']
      rw [hνp'_eq, reflectPlane_apply, reflectPlane_apply, smul_sub, smul_smul]
      have hpe : ⟪p, e⟫ = ⟪z, e⟫ + R * ⟪ν p, e⟫ := by
        have h1 : ⟪p - z, e⟫ = R * ⟪ν p, e⟫ := by rw [hpz_vec, real_inner_smul_left]
        rw [inner_sub_left] at h1; linarith
      have hcoef : 2 * (lam - ⟪z, e⟫) = 2 * (lam - ⟪p, e⟫) + R * (2 * ⟪ν p, e⟫) := by linarith
      rw [hcoef, add_smul]
      calc z + ((2 * (lam - ⟪p, e⟫)) • e + (R * (2 * ⟪ν p, e⟫)) • e)
          = (p - R • ν p) + ((2 * (lam - ⟪p, e⟫)) • e + (R * (2 * ⟪ν p, e⟫)) • e) := by
              rw [hz_eq_shift]
        _ = p + (2 * (lam - ⟪p, e⟫)) • e - (R • ν p - (R * (2 * ⟪ν p, e⟫)) • e) := by abel
    obtain ⟨hz'_frG, hball_z', hdisj_p'⟩ := by
      have h := parallel_frontier_shift_mem_frontier hG_open hG_bdd hR hp'_fr (hν p' hp'_fr)
      rwa [← hz'_eq] at h
    have hz_lt_lam : ⟪z, e⟫ < lam := by
      rcases eq_or_lt_of_le hz_le_lam with hz_eq | hz_lt
      · exfalso
        obtain ⟨ν_in, hν_in_u, hout_G⟩ := c1_hasOutwardUnitNormalAt hG_c1 hz_frG
        have hνp_eq : ν p = -ν_in :=
          ext_ball_normal_eq_neg_inward_c1 hR hν_in_u hνp_u hout_G hdisj_p hpz_vec
        have hz'_self : z' = z := by
          dsimp only [z']; rw [reflectPlane_apply, hz_eq, sub_self, mul_zero, zero_smul, add_zero]
        have hp'z_vec : p' - z = R • ν p' := by rw [← hz'_self, hz'_eq]; abel
        have hνp'_u : ‖ν p'‖ = 1 := by
          have hn :=
            (hasInwardUnitNormalAt_iff.mp (hasOutwardUnitNormalAt_iff.mp (hν p' hp'_fr)).1).2.1
          rwa [norm_neg] at hn
        have hνp'_eq2 : ν p' = -ν_in :=
          ext_ball_normal_eq_neg_inward_c1 hR hν_in_u hνp'_u hout_G hdisj_p' hp'z_vec
        have hsmul0 : (2 * ⟪ν p, e⟫) • e = 0 := by
          have h1 : ν p' = ν p := hνp'_eq2.trans hνp_eq.symm
          rw [hνp'_eq] at h1
          exact sub_eq_self.mp h1
        have he_ne : e ≠ 0 := by intro h0; rw [h0, norm_zero] at he; norm_num at he
        have hνe0 : ⟪ν p, e⟫ = 0 := by
          have := (smul_eq_zero.mp hsmul0).resolve_right he_ne; linarith
        have hpe : ⟪p, e⟫ = ⟪z, e⟫ + R * ⟪ν p, e⟫ := by
          have h1 : ⟪p - z, e⟫ = R * ⟪ν p, e⟫ := by rw [hpz_vec, real_inner_smul_left]
          rw [inner_sub_left] at h1; linarith
        rw [hνe0, mul_zero, add_zero] at hpe
        linarith
      · exact hz_lt
    let zr : EuclideanSpace ℝ (Fin n) := Q z
    have hzr_zero : zr 0 = ⟪z, e⟫ := orthoToFirstCoord_apply_zero he z
    have hzr_left : zr ∈ leftHalfSpace n lam := by
      rw [mem_leftHalfSpace_iff, hzr_zero]; exact hz_lt_lam
    have hv_zr_eq : ur (hyperplaneReflect lam zr) - ur zr = u z' - u z := by
      dsimp only [ur, zr, z', Function.comp_apply]
      rw [orthoToFirstCoord_symm_hyperplaneReflect he lam (Q z), Q.symm_apply_apply]
    have hv_zr_le_dist : ur (hyperplaneReflect lam zr) - ur zr ≤ L * (2 * (lam - zr 0)) := by
      rw [hv_zr_eq]
      have hlip := hL_lip z' hz'_frG z hz_frG
      have hdist : dist z' z = 2 * (lam - zr 0) := by
        rw [dist_eq_norm, hzr_zero]
        dsimp only [z']
        rw [reflectPlane_apply, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
          abs_of_pos (by linarith : 0 < 2 * (lam - ⟪z, e⟫)), he, mul_one]
      rw [hdist] at hlip
      exact (le_abs_self _).trans hlip
    by_cases hnear : lam - zr 0 ≤ R / 4
    · -- Subcase A1: near hyperplane (`lam - zr 0 ≤ R / 4`)
      have hcancel := weighted_sdiff_near_case hs₀ hs₁ hR hD hC_n (by positivity : 0 < c_in * ρ ^ s)
        hΩr_open hΩr_bdd hΩr_diam hfoldr hur_cont hur_cd hur_ext hur_nn hur_lap hnear_bd
        hD_meas hD_left hD_out hD_refl hD_ge hball_Qz hzr_left hnear hv_zr_le_dist
      have hcancel' : K_n * ρ ^ s * I_D * (3 / 4 : ℝ) ^ 4 ≤ 2 * L := by
        simpa only [K_n, I_D, mul_assoc] using hcancel
      have hI_le : I_D ≤ (2 / ((3 / 4 : ℝ) ^ 4 * K_n)) * ρ ^ (-s) * L := by
        rw [Real.rpow_neg hρ₀.le]
        have hden : 0 < (3 / 4 : ℝ) ^ 4 * K_n * ρ ^ s := by positivity
        rw [show (2 / ((3 / 4 : ℝ) ^ 4 * K_n)) * (ρ ^ s)⁻¹ * L =
            (2 * L) / ((3 / 4 : ℝ) ^ 4 * K_n * ρ ^ s) by field_simp]
        rw [le_div_iff₀ hden]
        linarith
      calc I_D ≤ (2 / ((3 / 4 : ℝ) ^ 4 * K_n)) * ρ ^ (-s) * L := hI_le
        _ ≤ C_dir * ρ ^ (-s) * L := by gcongr; exact le_max_left _ _
    · -- Subcase A2: far from hyperplane (`R / 4 < lam - zr 0`)
      push Not at hnear
      have hv_zr_le_D : ur (hyperplaneReflect lam zr) - ur zr ≤ L * D_max := by
        rw [hv_zr_eq]
        have hlip := hL_lip z' hz'_frG z hz_frG
        have hz_Ω : z ∈ Ω := hball_z (mem_ball_self hR)
        have hz'_Ω : z' ∈ Ω := hball_z' (mem_ball_self hR)
        have hdist : dist z' z ≤ D_max :=
          (Metric.dist_le_diam_of_mem hΩ_bdd hz'_Ω hz_Ω).trans hdiam
        exact ((le_abs_self _).trans hlip).trans (mul_le_mul_of_nonneg_left hdist hL_nn)
      have hstep := weighted_sdiff_far_case hs₀ hs₁ hR hD hC_f (by positivity : 0 < c_in * ρ ^ s)
        hΩr_open hΩr_bdd hΩr_diam hfoldr hur_cont hur_cd hur_ext hur_nn hur_lap hfar_bd
        hD_meas hD_left hD_out hD_refl hD_ge hball_Qz hzr_left hnear hv_zr_le_D
      have hstep' : K_f * ρ ^ s * I_D ≤ L * D_max := by
        simpa only [K_f, I_D, mul_assoc] using hstep
      have hI_le : I_D ≤ (D_max / K_f) * ρ ^ (-s) * L := by
        rw [Real.rpow_neg hρ₀.le]
        have hden : 0 < K_f * ρ ^ s := by positivity
        rw [show (D_max / K_f) * (ρ ^ s)⁻¹ * L = (L * D_max) / (K_f * ρ ^ s) by field_simp]
        rw [le_div_iff₀ hden]
        linarith
      calc I_D ≤ (D_max / K_f) * ρ ^ (-s) * L := hI_le
        _ ≤ C_dir * ρ ^ (-s) * L := by gcongr; exact le_max_right _ _
  · -- Case B: orthogonal-normal touching (`⟪p, e⟫ = lam`, `⟪z, e⟫ = lam`, `⟪ν p, e⟫ = 0`)
    obtain ⟨ν_in, hν_in_u, hout_G⟩ := c1_hasOutwardUnitNormalAt hG_c1 hz_frG
    have hνp_eq : ν p = -ν_in :=
      ext_ball_normal_eq_neg_inward_c1 hR hν_in_u hνp_u hout_G hdisj_p hpz_vec
    have he_orth : ⟪e, ν_in⟫ = 0 := by
      have h1 : ν_in = -ν p := by rw [hνp_eq, neg_neg]
      rw [h1, inner_neg_right, real_inner_comm, hνe_zero, neg_zero]
    obtain ⟨hin_G, _, _, _⟩ := hasOutwardUnitNormalAt_iff.mp hout_G
    rw [neg_neg] at hin_G
    obtain ⟨_, _, _, htan_G⟩ := hasInwardUnitNormalAt_iff.mp hin_G
    obtain ⟨γ, hγ0, hγd, hγev⟩ := htan_G e he_orth
    have hz_Ω : z ∈ Ω := hball_z (mem_ball_self hR)
    have hu_fd : HasFDerivAt u (fderiv ℝ u z) z :=
      ((hu_cd.contDiffAt (hΩ_open.mem_nhds hz_Ω)).differentiableAt two_ne_zero).hasFDerivAt
    have hduγ : HasDerivAt (u ∘ γ) (fderiv ℝ u z e) 0 := by
      have h1 : HasFDerivAt u (fderiv ℝ u z) (γ 0) := by rwa [hγ0]
      exact h1.comp_hasDerivAt (0 : ℝ) hγd
    have hdir_le : |fderiv ℝ u z e| ≤ L := by
      have hslope_u : Tendsto (fun t : ℝ ↦ |t⁻¹ * (u (γ t) - u z)|) (𝓝[>] 0)
          (𝓝 |fderiv ℝ u z e|) := by
        have h := hduγ.tendsto_slope_zero_right.abs
        simpa only [Function.comp_apply, zero_add, hγ0, smul_eq_mul] using h
      have hslope_γ : Tendsto (fun t : ℝ ↦ L * ‖t⁻¹ • (γ t - z)‖) (𝓝[>] 0) (𝓝 (L * ‖e‖)) := by
        have h := (hγd.tendsto_slope_zero_right.norm).const_mul L
        simpa only [zero_add, hγ0] using h
      rw [he, mul_one] at hslope_γ
      refine le_of_tendsto_of_tendsto hslope_u hslope_γ ?_
      filter_upwards [nhdsWithin_le_nhds hγev, self_mem_nhdsWithin] with t ht ht_pos
      have ht_p : 0 < t := ht_pos
      rw [abs_mul, abs_of_pos (inv_pos.mpr ht_p), norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr ht_p)]
      have hlip := hL_lip (γ t) ht z hz_frG
      rw [dist_eq_norm] at hlip
      calc t⁻¹ * |u (γ t) - u z| ≤ t⁻¹ * (L * ‖γ t - z‖) :=
            mul_le_mul_of_nonneg_left hlip (inv_pos.mpr ht_p).le
        _ = L * (t⁻¹ * ‖γ t - z‖) := by ring
    have hbound_raw := weighted_sdiff_orth_case hs₀ hs₁ hR hD hC_n
      (by positivity : 0 < c_in * ρ ^ s) he hΩr_open hΩr_bdd hΩr_diam hfoldr hur_cont hur_cd
      hur_ext hur_nn hur_lap hnear_bd hD_meas hD_left hD_out hD_refl hD_ge hball_Qz hz_eq_lam
      hu_fd hdir_le
    have hbound : K_n * ρ ^ s * I_D ≤ 2 * L := by
      simpa only [K_n, I_D, mul_assoc] using hbound_raw
    have hI_le : I_D ≤ (2 / ((3 / 4 : ℝ) ^ 4 * K_n)) * ρ ^ (-s) * L := by
      have h1 : (3 / 4 : ℝ) ^ 4 * K_n * ρ ^ s * I_D ≤ 2 * L := by
        have h34 : (3 / 4 : ℝ) ^ 4 ≤ 1 := by norm_num
        have hnn : 0 ≤ K_n * ρ ^ s * I_D := by positivity
        nlinarith
      rw [Real.rpow_neg hρ₀.le]
      have hden : 0 < (3 / 4 : ℝ) ^ 4 * K_n * ρ ^ s := by positivity
      rw [show (2 / ((3 / 4 : ℝ) ^ 4 * K_n)) * (ρ ^ s)⁻¹ * L =
          (2 * L) / ((3 / 4 : ℝ) ^ 4 * K_n * ρ ^ s) by field_simp]
      rw [le_div_iff₀ hden]
      linarith
    calc I_D ≤ (2 / ((3 / 4 : ℝ) ^ 4 * K_n)) * ρ ^ (-s) * L := hI_le
      _ ≤ C_dir * ρ ^ (-s) * L := by gcongr; exact le_max_left _ _

/-! ### Section 2: Opposite-Direction Critical-Level Gap Identity and Final Stability Theorem -/

/-- Exact barycenter identity relating the opposite critical-plane gap
`-critLevel Ω (-e) - critLevel Ω e` to the two directional weighted symmetric-difference
integrals. -/
theorem critLevel_gap_eq_weighted_sdiff {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ_open : IsOpen Ω)
    (hΩ_bdd : Bornology.IsBounded Ω)
    {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1)
    (hfold_e : ∀ x ∈ cap Ω e (critLevel Ω e), reflectPlane e (critLevel Ω e) x ∈ Ω)
    (hfold_neg : ∀ x ∈ cap Ω (-e) (critLevel Ω (-e)),
      reflectPlane (-e) (critLevel Ω (-e)) x ∈ Ω) :
    let Ω₁_e : Set (EuclideanSpace ℝ (Fin n)) :=
      cap Ω e (critLevel Ω e) ∪ reflectPlane e (critLevel Ω e) '' cap Ω e (critLevel Ω e)
    let Ω₁_neg : Set (EuclideanSpace ℝ (Fin n)) :=
      cap Ω (-e) (critLevel Ω (-e)) ∪
        reflectPlane (-e) (critLevel Ω (-e)) '' cap Ω (-e) (critLevel Ω (-e))
    volume.real Ω * (-critLevel Ω (-e) - critLevel Ω e) =
      (∫ x in Ω \ Ω₁_e, (⟪x, e⟫ - critLevel Ω e)) +
        ∫ x in Ω \ Ω₁_neg, (⟪x, -e⟫ - critLevel Ω (-e)) := by
  intro Ω₁_e Ω₁_neg
  have hsingle : ∀ (v : EuclideanSpace ℝ (Fin n)), ‖v‖ = 1 →
      (∀ x ∈ cap Ω v (critLevel Ω v), reflectPlane v (critLevel Ω v) x ∈ Ω) →
      ∫ x in Ω, (⟪x, v⟫ - critLevel Ω v) =
        ∫ x in Ω \ (cap Ω v (critLevel Ω v) ∪
          reflectPlane v (critLevel Ω v) '' cap Ω v (critLevel Ω v)),
          (⟪x, v⟫ - critLevel Ω v) := fun v hv hfold ↦ by
    set μ : ℝ := critLevel Ω v
    let A : Set (EuclideanSpace ℝ (Fin n)) := cap Ω v μ
    let B : Set (EuclideanSpace ℝ (Fin n)) := reflectPlane v μ '' A
    have hA_open : IsOpen A := isOpen_cap_of_isOpen hΩ_open v μ
    have hmp : MeasurePreserving (reflectPlane v μ) volume volume := by
      have heq : reflectPlane v μ =
          (fun y ↦ y + (2 * μ) • v) ∘ ⇑(reflectPlaneLinearEquiv hv) := by
        funext y
        simp only [Function.comp_apply, reflectPlaneLinearEquiv_apply, reflectPlane_apply]
        rw [mul_sub, sub_smul]; abel
      rw [heq]
      exact (measurePreserving_add_right volume ((2 * μ) • v)).comp
        (reflectPlaneLinearEquiv hv).measurePreserving
    let hhomeo : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n) :=
      { toFun := reflectPlane v μ
        invFun := reflectPlane v μ
        left_inv := reflectPlane_involutive_unit hv μ
        right_inv := reflectPlane_involutive_unit hv μ
        continuous_toFun := (reflectPlaneAffineEquiv hv μ).continuous.congr
          (reflectPlaneAffineEquiv_apply hv μ)
        continuous_invFun := (reflectPlaneAffineEquiv hv μ).continuous.congr
          (reflectPlaneAffineEquiv_apply hv μ) }
    have hB_open : IsOpen B := by
      have hpre : B = reflectPlane v μ ⁻¹' A := by
        ext y; simp only [B, mem_image, mem_preimage]
        exact ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ (reflectPlane_involutive_unit hv μ x).symm ▸ hx,
          fun hy ↦ ⟨reflectPlane v μ y, hy, reflectPlane_involutive_unit hv μ y⟩⟩
      rw [hpre]; exact hA_open.preimage hhomeo.continuous
    have hA_sub : A ⊆ Ω := fun _ hz ↦ (mem_cap_iff.mp hz).1
    have hB_sub : B ⊆ Ω := by rintro _ ⟨x, hx, rfl⟩; exact hfold x hx
    have hinner_refl : ∀ x : EuclideanSpace ℝ (Fin n),
        ⟪reflectPlane v μ x, v⟫ = 2 * μ - ⟪x, v⟫ := fun x ↦ by
      rw [reflectPlane_apply, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hv]
      ring
    have hdisj_AB : Disjoint A B := Set.disjoint_left.mpr fun y hyA ⟨x, hxA, hxy⟩ ↦ by
      have h1 := (mem_cap_iff.mp hyA).2
      have h2 := (mem_cap_iff.mp hxA).2
      rw [← hxy, hinner_refl] at h1
      linarith only [h1, h2]
    let f : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ ⟪x, v⟫ - μ
    have hf_int : IntegrableOn f Ω volume :=
      (((continuous_id.inner continuous_const).sub
        continuous_const).continuousOn.integrableOn_compact
        hΩ_bdd.isCompact_closure).mono_set subset_closure
    have hB_int : ∫ y in B, f y = -∫ x in A, f x := by
      rw [hmp.setIntegral_image_emb hhomeo.measurableEmbedding f A]
      have hcomp : ∀ x, f (reflectPlane v μ x) = -f x := fun x ↦ by
        dsimp only [f]; rw [hinner_refl]; ring
      simp_rw [hcomp]
      exact integral_neg f
    have hunion : (A ∪ B) ∪ (Ω \ (A ∪ B)) = Ω := union_sdiff_cancel (union_subset hA_sub hB_sub)
    conv_lhs => rw [← hunion]
    rw [setIntegral_union disjoint_sdiff_self_right
      (hΩ_open.measurableSet.diff (hA_open.union hB_open).measurableSet)
      (hf_int.mono_set (union_subset hA_sub hB_sub)) (hf_int.mono_set sdiff_subset),
      setIntegral_union hdisj_AB hB_open.measurableSet
        (hf_int.mono_set hA_sub) (hf_int.mono_set hB_sub),
      hB_int, add_neg_cancel, zero_add]
  rw [← hsingle e he hfold_e, ← hsingle (-e) (by rwa [norm_neg]) hfold_neg]
  have hint_e : IntegrableOn (fun x ↦ ⟪x, e⟫ - critLevel Ω e) Ω volume :=
    (((continuous_id.inner continuous_const).sub
      continuous_const).continuousOn.integrableOn_compact
      hΩ_bdd.isCompact_closure).mono_set subset_closure
  have hint_neg : IntegrableOn (fun x ↦ ⟪x, -e⟫ - critLevel Ω (-e)) Ω volume :=
    (((continuous_id.inner continuous_const).sub
      continuous_const).continuousOn.integrableOn_compact
      hΩ_bdd.isCompact_closure).mono_set subset_closure
  rw [← integral_add hint_e hint_neg]
  have hconst : (fun x : EuclideanSpace ℝ (Fin n) ↦
      (⟪x, e⟫ - critLevel Ω e) + (⟪x, -e⟫ - critLevel Ω (-e))) =
      fun _ ↦ (-critLevel Ω (-e) - critLevel Ω e) := by
    funext x; rw [inner_neg_right]; ring
  rw [hconst, setIntegral_const, smul_eq_mul]

/-- **Direct standard-axiom proof of the Ciraolo–Dipierro–Poggesi–Pollastro–Valdinoci
fractional parallel-surface torsion stability theorem** (*Trans. Amer. Math. Soc.* **376** (2023),
no. 5, 3515–3540, Theorem 1.2). -/
theorem ciraolo_parallel_surface_torsion_stability_aux {n : ℕ} (hn : 2 ≤ n)
    {s R D_max : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) (hR : 0 < R) (hD : 0 < D_max) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (G : Set (EuclideanSpace ℝ (Fin n)))
        (u : EuclideanSpace ℝ (Fin n) → ℝ),
        IsBoundedCkHolderDomain 1 0 G →
        IsBoundedCkHolderDomain 2 0 (G + ball 0 R) →
        Metric.diam (G + ball 0 R) ≤ D_max →
        Continuous u →
        ContDiffOn ℝ 2 u (G + ball 0 R) →
        (∀ x ∉ G + ball 0 R, u x = 0) →
        (∀ x ∈ G + ball 0 R, 0 < u x) →
        (∀ x ∈ G + ball 0 R, fracLaplacianPointwise s u x = 1) →
        BddAbove (PaperLib.Metric.lipQuotientSetOn (frontier G) u) →
        Metric.ballDefect (G + ball 0 R) ≤
          C * (PaperLib.Metric.lipSeminormOn (frontier G) u) ^ (1 / (s + 2)) := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨C_dir, hC_dir, hdir_bd⟩ := directional_weighted_sdiff_bound hn hs₀ hs₁ hR hD
  have hvol_ball_pos : 0 < volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) R) := by
    rw [Measure.real]
    exact ENNReal.toReal_pos (measure_ball_pos volume 0 hR).ne'
      (isBounded_ball (x := (0 : EuclideanSpace ℝ (Fin n))) (r := R)).measure_lt_top.ne
  let A₁ : ℝ := 2 * D_max * ((n : ℝ) / R)
  let A₂ : ℝ := 2 * C_dir / volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) R)
  have hA₁ : 0 < A₁ := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    dsimp only [A₁]; positivity
  have hA₂ : 0 < A₂ := by dsimp only [A₂]; positivity
  let ε₀ : ℝ := min 1 (min ((R / 2) ^ (s + 1)) ((R / (4 * (A₁ + A₂))) ^ (s + 1)))
  have hε₀ : 0 < ε₀ := lt_min zero_lt_one (lt_min (Real.rpow_pos_of_pos (half_pos hR) _)
    (Real.rpow_pos_of_pos (div_pos hR (by positivity)) _))
  let C : ℝ := max (2 * (A₁ + A₂)) (D_max / ε₀ ^ (1 / (s + 2)))
  have hC : 0 < C := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨C, hC, fun G u hG hΩ hdiam hu_cont hu_cd hu_ext hu_pos hu_lap hL_bdd ↦ ?_⟩
  set Ω : Set (EuclideanSpace ℝ (Fin n)) := G + ball 0 R
  set L : ℝ := PaperLib.Metric.lipSeminormOn (frontier G) u
  have hL_nn : 0 ≤ L := PaperLib.Metric.lipSeminormOn_nonneg (frontier G) u
  have hG_open : IsOpen G := hG.isOpen
  have hG_ne : G.Nonempty := hG.nonempty
  have hG_bdd : Bornology.IsBounded G := hG.isBounded
  have hΩ_open : IsOpen Ω := hΩ.isOpen
  have hΩ_ne : Ω.Nonempty := hΩ.nonempty
  have hΩ_bdd : Bornology.IsBounded Ω := hΩ.isBounded
  obtain ⟨r₀Ω, M_Ω, hΩ_c2⟩ := (isBoundedCkHolderDomain_iff.mp hΩ).2.2.2
  obtain ⟨_, hquad⟩ := ckHolderBoundary_quadratic_trap_and_balls hΩ_c2
  classical
  let ν : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun z ↦
    if hz : z ∈ frontier Ω then -(hquad z hz).choose else 0
  have hν : ∀ z ∈ frontier Ω, HasOutwardUnitNormalAt Ω (ν z) z := fun z hz ↦ by
    dsimp only [ν]; simp only [hz, ↓reduceDIte]; exact (hquad z hz).choose_spec.2.1
  have hballs : ∀ z ∈ frontier Ω, ball (z - R • ν z) R ⊆ Ω := fun z hz ↦
    (parallel_frontier_shift_mem_frontier hG_open hG_bdd hR hz (hν z hz)).2.1
  have hvol_Ω_ge : volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) R) ≤ volume.real Ω := by
    obtain ⟨g₀, hg₀⟩ := hG_ne
    have hsub : ball g₀ R ⊆ Ω := fun x hx ↦
      Set.mem_add.mpr ⟨g₀, hg₀, x - g₀, by
        rw [mem_ball_zero_iff]; rwa [mem_ball, dist_eq_norm] at hx, add_sub_cancel g₀ x⟩
    have hpre : (g₀ + ·) ⁻¹' ball g₀ R = ball (0 : EuclideanSpace ℝ (Fin n)) R := by
      ext x; simp [mem_ball, dist_eq_norm]
    have htrans : volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) R) =
        volume.real (ball g₀ R) := by
      rw [Measure.real, Measure.real, ← hpre,
        (measurePreserving_add_left volume g₀).measure_preimage
          isOpen_ball.measurableSet.nullMeasurableSet]
    rw [htrans]
    exact measureReal_mono hsub hΩ_bdd.measure_lt_top.ne
  have hvol_Ω_pos : 0 < volume.real Ω := hvol_ball_pos.trans_le hvol_Ω_ge
  -- Master opposite-direction critical-level gap inequality for every `ρ ∈ (0, R)`
  have hgap_ρ : ∀ (ρ : ℝ), 0 < ρ → ρ < R →
      ∀ e : EuclideanSpace ℝ (Fin n), ‖e‖ = 1 →
        -critLevel Ω (-e) - critLevel Ω e ≤ A₁ * ρ + A₂ * ρ ^ (-s) * L := by
    intro ρ hρ₀ hρR e he
    have hneg_e : ‖-e‖ = 1 := by rwa [norm_neg]
    have hfold_e := (exists_critical_touching_point_geom hΩ_ne hΩ_bdd hΩ_c2 hR hν hballs he).1
    have hfold_neg :=
      (exists_critical_touching_point_geom hΩ_ne hΩ_bdd hΩ_c2 hR hν hballs hneg_e).1
    have hsingle_bd : ∀ v : EuclideanSpace ℝ (Fin n), ‖v‖ = 1 →
        let Ω₁ : Set (EuclideanSpace ℝ (Fin n)) :=
          cap Ω v (critLevel Ω v) ∪ reflectPlane v (critLevel Ω v) '' cap Ω v (critLevel Ω v)
        ∫ x in Ω \ Ω₁, (⟪x, v⟫ - critLevel Ω v) ≤
          D_max * ((n : ℝ) / R * volume.real Ω * ρ) + C_dir * ρ ^ (-s) * L := fun v hv ↦ by
      intro Ω₁
      set lam : ℝ := critLevel Ω v
      let V : Set (EuclideanSpace ℝ (Fin n)) := G + ball 0 (R - ρ)
      have hV_open : IsOpen V := hG_open.add_right
      have hΩ₁_open : IsOpen Ω₁ := by
        refine (isOpen_cap_of_isOpen hΩ_open v lam).union ?_
        have hpre : reflectPlane v lam '' cap Ω v lam = reflectPlane v lam ⁻¹' cap Ω v lam := by
          ext y; simp only [mem_image, mem_preimage]
          exact ⟨fun ⟨a, ha, hay⟩ ↦ hay ▸ (reflectPlane_involutive_unit hv lam a).symm ▸ ha,
            fun hy ↦ ⟨reflectPlane v lam y, hy, reflectPlane_involutive_unit hv lam y⟩⟩
        rw [hpre]
        exact (isOpen_cap_of_isOpen hΩ_open v lam).preimage
          ((reflectPlaneAffineEquiv hv lam).continuous.congr (reflectPlaneAffineEquiv_apply hv lam))
      have hdiff_meas : MeasurableSet (Ω \ Ω₁) :=
        hΩ_open.measurableSet.diff hΩ₁_open.measurableSet
      have hint_diff : IntegrableOn (fun x ↦ ⟪x, v⟫ - lam) (Ω \ Ω₁) volume :=
        (((continuous_id.inner continuous_const).sub
          continuous_const).continuousOn.integrableOn_compact
          hΩ_bdd.isCompact_closure).mono_set (sdiff_subset.trans subset_closure)
      have hsplit : Ω \ Ω₁ = ((Ω \ Ω₁) ∩ V) ∪ ((Ω \ Ω₁) \ V) :=
        (inter_union_sdiff (Ω \ Ω₁) V).symm
      have hdisj_sp : Disjoint ((Ω \ Ω₁) ∩ V) ((Ω \ Ω₁) \ V) :=
        Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ hx₂.2 hx₁.2
      rw [hsplit, setIntegral_union hdisj_sp (hdiff_meas.diff hV_open.measurableSet)
        (hint_diff.mono_set inter_subset_left) (hint_diff.mono_set sdiff_subset)]
      have h1 : ∫ x in (Ω \ Ω₁) ∩ V, (⟪x, v⟫ - lam) ≤ C_dir * ρ ^ (-s) * L :=
        hdir_bd G u v ρ hG hΩ hdiam hu_cont hu_cd hu_ext hu_pos hu_lap hL_bdd hv hρ₀ hρR
      have hmin := (exists_min_frontier_ball_and_critLevel hΩ_open hΩ_ne hΩ_bdd hR hν hballs).2 hv
      obtain ⟨p_min, hp_min_fr, hp_min_eq, _, _⟩ := hmin.1
      have hlam_ge_inf : infInner Ω v ≤ lam := by linarith [hmin.2.1]
      have h2 : ∫ x in (Ω \ Ω₁) \ V, (⟪x, v⟫ - lam) ≤
          D_max * ((n : ℝ) / R * volume.real Ω * ρ) := by
        have hsub_col : (Ω \ Ω₁) \ V ⊆ Ω \ V := fun x hx ↦ ⟨hx.1.1, hx.2⟩
        have hle_D : ∀ x ∈ (Ω \ Ω₁) \ V, ⟪x, v⟫ - lam ≤ D_max := fun x hx ↦ by
          have hdist : ‖x - p_min‖ ≤ D_max := by
            have := Metric.dist_le_diam_of_mem hΩ_bdd.closure (subset_closure hx.1.1)
              (frontier_subset_closure hp_min_fr)
            rw [Metric.diam_closure, dist_eq_norm] at this
            exact this.trans hdiam
          have hcs : ⟪x - p_min, v⟫ ≤ ‖x - p_min‖ := by
            have := real_inner_le_norm (x - p_min) v; rwa [hv, mul_one] at this
          rw [inner_sub_left, hp_min_eq] at hcs
          linarith
        have hint_col : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin n) ↦ D_max) (Ω \ V) volume :=
          integrableOn_const (hs := ((hΩ_bdd.subset sdiff_subset).measure_lt_top.ne))
        calc ∫ x in (Ω \ Ω₁) \ V, (⟪x, v⟫ - lam)
            ≤ ∫ x in (Ω \ Ω₁) \ V, D_max :=
              setIntegral_mono_on (hint_diff.mono_set sdiff_subset)
                (hint_col.mono_set hsub_col) (hdiff_meas.diff hV_open.measurableSet) hle_D
          _ ≤ ∫ x in Ω \ V, D_max :=
              setIntegral_mono_set hint_col (ae_of_all _ fun _ ↦ hD.le)
                (Eventually.of_forall hsub_col)
          _ = volume.real (Ω \ V) * D_max := by rw [setIntegral_const, smul_eq_mul]
          _ = D_max * volume.real (Ω \ V) := mul_comm _ _
          _ ≤ D_max * ((n : ℝ) / R * volume.real Ω * ρ) :=
              mul_le_mul_of_nonneg_left
                (volume_add_ball_sdiff_le hG_open hG_ne hG_bdd hρ₀ hρR) hD.le
      linarith
    have hid := critLevel_gap_eq_weighted_sdiff hΩ_open hΩ_bdd he hfold_e hfold_neg
    have hsum : volume.real Ω * (-critLevel Ω (-e) - critLevel Ω e) ≤
        2 * D_max * ((n : ℝ) / R * volume.real Ω * ρ) + 2 * C_dir * ρ ^ (-s) * L := by
      linarith [hsingle_bd e he, hsingle_bd (-e) hneg_e]
    rw [← le_div_iff₀' hvol_Ω_pos] at hsum
    have hdiv_eq : (2 * D_max * ((n : ℝ) / R * volume.real Ω * ρ) + 2 * C_dir * ρ ^ (-s) * L) /
        volume.real Ω = A₁ * ρ + (2 * C_dir / volume.real Ω) * ρ ^ (-s) * L := by
      dsimp only [A₁]; field_simp [hvol_Ω_pos.ne']
    rw [hdiv_eq] at hsum
    have hcoeff : 2 * C_dir / volume.real Ω ≤ A₂ := by
      dsimp only [A₂]
      exact div_le_div_of_nonneg_left (by positivity) hvol_ball_pos hvol_Ω_ge
    have hterm_nn : 0 ≤ ρ ^ (-s) * L := by positivity
    nlinarith
  -- Case split on `L = 0`, `0 < L ≤ ε₀`, `ε₀ < L`
  by_cases hL0 : L = 0
  · rw [hL0, Real.zero_rpow (by positivity), mul_zero]
    refine le_of_forall_pos_le_add fun η hη ↦ ?_
    rw [zero_add]
    set ρ : ℝ := min (R / 2) (min (R / (4 * A₁)) (η / (2 * A₁)))
    have hρ₀ : 0 < ρ := lt_min (half_pos hR) (lt_min (div_pos hR (by positivity))
      (div_pos hη (by positivity)))
    have hρR : ρ < R := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hR)
    have hρ_gap_small : 2 * (A₁ * ρ) < R := by
      have h1 : ρ ≤ R / (4 * A₁) := (min_le_right _ _).trans (min_le_left _ _)
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 4 * A₁)
      rw [mul_div_cancel₀ _ (by positivity)] at h2
      linarith
    have hρ_η : 2 * (A₁ * ρ) ≤ η := by
      have h1 : ρ ≤ η / (2 * A₁) := (min_le_right _ _).trans (min_le_right _ _)
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * A₁)
      rw [mul_div_cancel₀ _ (by positivity)] at h2
      linarith
    have hdef := ballDefect_le_of_critLevel_gap hΩ_open hΩ_ne hΩ_bdd hR (by positivity)
      hρ_gap_small hν hballs fun e he ↦ by
        have h := hgap_ρ ρ hρ₀ hρR e he
        rwa [hL0, mul_zero, add_zero] at h
    exact hdef.trans hρ_η
  · have hL_pos : 0 < L := lt_of_le_of_ne hL_nn (Ne.symm hL0)
    by_cases hL_le : L ≤ ε₀
    · set ρ : ℝ := L ^ (1 / (s + 1))
      have hρ₀ : 0 < ρ := Real.rpow_pos_of_pos hL_pos _
      have hρ_le_half : ρ ≤ R / 2 := by
        have h1 : L ≤ (R / 2) ^ (s + 1) :=
          hL_le.trans ((min_le_right _ _).trans (min_le_left _ _))
        calc ρ = L ^ (1 / (s + 1)) := rfl
          _ ≤ ((R / 2) ^ (s + 1)) ^ (1 / (s + 1)) :=
              Real.rpow_le_rpow hL_pos.le h1 (by positivity)
          _ = R / 2 := by
              rw [← Real.rpow_mul (half_pos hR).le, mul_one_div_cancel (by linarith),
                Real.rpow_one]
      have hρR : ρ < R := hρ_le_half.trans_lt (half_lt_self hR)
      have hρ_le_gap : ρ ≤ R / (4 * (A₁ + A₂)) := by
        have h1 : L ≤ (R / (4 * (A₁ + A₂))) ^ (s + 1) :=
          hL_le.trans ((min_le_right _ _).trans (min_le_right _ _))
        calc ρ = L ^ (1 / (s + 1)) := rfl
          _ ≤ ((R / (4 * (A₁ + A₂))) ^ (s + 1)) ^ (1 / (s + 1)) :=
              Real.rpow_le_rpow hL_pos.le h1 (by positivity)
          _ = R / (4 * (A₁ + A₂)) := by
              rw [← Real.rpow_mul (by positivity), mul_one_div_cancel (by linarith),
                Real.rpow_one]
      have hpow_id : ρ ^ (-s) * L = ρ := by
        dsimp only [ρ]
        rw [← Real.rpow_mul hL_pos.le]
        conv_lhs => rhs; rw [← Real.rpow_one L]
        rw [← Real.rpow_add hL_pos]
        congr 1; field_simp [show s + 1 ≠ 0 by linarith]; ring
      have hρ_small : 2 * ((A₁ + A₂) * ρ) < R := by
        have h2 := mul_le_mul_of_nonneg_left hρ_le_gap (by positivity : 0 ≤ 4 * (A₁ + A₂))
        rw [mul_div_cancel₀ _ (by positivity)] at h2
        linarith
      have hdef := ballDefect_le_of_critLevel_gap hΩ_open hΩ_ne hΩ_bdd hR (by positivity)
        hρ_small hν hballs fun e he ↦ by
          have h := hgap_ρ ρ hρ₀ hρR e he
          rw [mul_assoc A₂, hpow_id] at h
          linarith
      have hL_le1 : L ≤ 1 := hL_le.trans (min_le_left _ _)
      have hexp_le : 1 / (s + 2) ≤ 1 / (s + 1) :=
        one_div_le_one_div_of_le (by linarith) (by linarith)
      have hpow_le : ρ ≤ L ^ (1 / (s + 2)) :=
        Real.rpow_le_rpow_of_exponent_ge hL_pos hL_le1 hexp_le
      calc Metric.ballDefect Ω
          ≤ 2 * ((A₁ + A₂) * ρ) := hdef
        _ = (2 * (A₁ + A₂)) * ρ := by ring
        _ ≤ C * L ^ (1 / (s + 2)) :=
            mul_le_mul (le_max_left _ _) hpow_le hρ₀.le hC.le
    · push Not at hL_le
      have hdef_le : Metric.ballDefect Ω ≤ D_max :=
        (Metric.ballDefect_le_diam hΩ_ne hΩ_bdd).trans hdiam
      have hpow_ge : ε₀ ^ (1 / (s + 2)) ≤ L ^ (1 / (s + 2)) :=
        Real.rpow_le_rpow hε₀.le hL_le.le (by positivity)
      calc Metric.ballDefect Ω ≤ D_max := hdef_le
        _ = (D_max / ε₀ ^ (1 / (s + 2))) * ε₀ ^ (1 / (s + 2)) := by
            rw [div_mul_cancel₀ _ (Real.rpow_pos_of_pos hε₀ _).ne']
        _ ≤ C * L ^ (1 / (s + 2)) :=
            mul_le_mul (le_max_right _ _) hpow_ge (Real.rpow_pos_of_pos hε₀ _).le hC.le

end PaperLib.FractionalSobolev

end
