module

public import PaperLib.Analysis.EllipticPDE.RegularDomains
public import PaperLib.Analysis.Sobolev.C11Extension.Affine
public import TauCeti.Analysis.Sobolev.Wkp.Basic

import PaperLib.Analysis.Sobolev.C11Extension.Components
import PaperLib.Analysis.Sobolev.C11Extension.DenyLions
import PaperLib.Analysis.Sobolev.C11Extension.Global
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Sobolev.Wkp.Classical
import TauCeti.Analysis.Sobolev.Wkp.Gluing
import TauCeti.Analysis.Sobolev.Wkp.SmoothMultiplication
import TauCeti.MeasureTheory.Function.LpSeminorm.AddMeasure

/-!
# Affine-Subtracted $H^2$-Seminorm-Bounded Sobolev Extensions on $C^{1,1}$ Domains

This module proves the affine-subtracted $H^2$-seminorm-bounded $W^{2,2}$ extension theorem on
arbitrary (possibly disconnected) bounded $C^{1,1}$ domains $\Omega \subseteq \mathbb{R}^n$
($n \ge 1$), together with active 2D unit-ball and disconnected two-ball witnesses.

## Main declarations

* `TauCeti.PDE.IsC11Domain.exists_wkp2_seminorm_extension_nbhd`: affine-subtracted
  $H^2$-seminorm-bounded $W^{2,2}$ extension from any bounded $C^{1,1}$ domain `Ω ⊆ ℝⁿ`
  (`n ≥ 1`) to `ℝⁿ`, controlling `‖D²(w|_B)‖_{L²(B)}` on a neighborhood `B ⊇ closure Ω` solely by
  `‖D² u‖_{L²(Ω)}` and preserving affine functions (`‖D²(w|_B)‖ = 0`).
* `SobolevExtension.exists_wkp2_ball_extension_witness`: active 2D unit-ball witness exercising
  global extension, Deny–Lions, and $H^2$-seminorm-bounded extension on `1 - ‖x‖²`.
* `SobolevExtension.exists_wkp2_two_ball_extension_witness`: active 2D disconnected two-ball witness
  exhibiting `m ≥ 2` components, sharpness of `IsPreconnected` in Deny–Lions, and exact
  affine-preservation `D²(w|_B) = 0`.
-/

public section

noncomputable section

open MeasureTheory Metric Set Filter TopologicalSpace TauCeti TauCeti.PDE
open scoped ContDiff ENNReal InnerProductSpace NNReal Topology

namespace SobolevExtension

/-! ### Affine-subtracted $H^2$-seminorm-bounded extension on bounded $C^{1,1}$ domains -/

section SeminormExtension

private lemma exists_wkp2_top_affine_cutoff {n : ℕ}
    {B : Opens (EuclideanSpace ℝ (Fin n))}
    (hB : Bornology.IsBounded (B : Set (EuclideanSpace ℝ (Fin n)))) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (c : ℝ) (b : EuclideanSpace ℝ (Fin n)),
      ∃ q : Wkp (volume : Measure (EuclideanSpace ℝ (Fin n)))
          (⊤ : Opens (EuclideanSpace ℝ (Fin n))) 2 2,
        Wkp.restrictL (le_top : B ≤ ⊤) 2 q = affineToWkp hB c b ∧
        ‖q‖ ≤ K * (|c| + ‖b‖) := by
  obtain ⟨R, hR⟩ := hB.subset_ball (0 : EuclideanSpace ℝ (Fin n))
  let R₀ : ℝ := max R 1
  have hB_sub : (B : Set (EuclideanSpace ℝ (Fin n))) ⊆ closedBall 0 R₀ := fun x hx ↦
    ball_subset_closedBall (ball_subset_ball (le_max_left R 1) (hR hx))
  obtain ⟨χ, hχ_cd, _, hχ_one, hχ_cpt, _⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) R₀).exists_contDiff_cutoff
      isOpen_ball (closedBall_subset_ball (lt_add_one R₀))
  have htop_vol : (volume : Measure (EuclideanSpace ℝ (Fin n))).restrict
      ((⊤ : Opens (EuclideanSpace ℝ (Fin n))) : Set _) = volume := by
    simp
  have hχ_mem : ∀ i ≤ 2, MemLp (iteratedFDeriv ℝ i χ) 2
      (volume.restrict ((⊤ : Opens (EuclideanSpace ℝ (Fin n))) : Set _)) := by
    intro i _
    rw [htop_vol]
    exact ((hχ_cd.of_le (by simp)).continuous_iteratedFDeriv le_rfl).memLp_of_hasCompactSupport
      (hχ_cpt.iteratedFDeriv i)
  obtain ⟨p₀, hp₀⟩ := Wkp.exists_value_ae_eq_of_contDiffOn (mu := volume) (Omega := ⊤) (p := 2) 2
    (hχ_cd.of_le (by simp)).contDiffOn hχ_mem
  have hcoord : ∀ j : Fin n, ∃ p_j : Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ 2 2,
      (Wkp.value 2 p_j : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict
        ((⊤ : Opens (EuclideanSpace ℝ (Fin n))) : Set _)]
        fun x ↦ χ x * x j := by
    intro j
    let f : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ χ x * x j
    have hf_cd : ContDiff ℝ ∞ f :=
      hχ_cd.mul ((EuclideanSpace.proj j : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).contDiff.of_le le_top)
    have hf_cpt : HasCompactSupport f := hχ_cpt.mul_right
    have hf_mem : ∀ i ≤ 2, MemLp (iteratedFDeriv ℝ i f) 2
        (volume.restrict ((⊤ : Opens (EuclideanSpace ℝ (Fin n))) : Set _)) := by
      intro i _
      rw [htop_vol]
      exact ((hf_cd.of_le (by simp)).continuous_iteratedFDeriv le_rfl).memLp_of_hasCompactSupport
        (hf_cpt.iteratedFDeriv i)
    exact Wkp.exists_value_ae_eq_of_contDiffOn (mu := volume) (Omega := ⊤) (p := 2) 2
      (hf_cd.of_le (by simp)).contDiffOn hf_mem
  choose p hp using hcoord
  refine ⟨‖p₀‖ + ∑ j : Fin n, ‖p j‖,
    add_nonneg (norm_nonneg _) (Finset.sum_nonneg fun j _ ↦ norm_nonneg _), fun c b ↦ ?_⟩
  let q : Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ 2 2 :=
    c • p₀ + ∑ j : Fin n, b j • p j
  refine ⟨q, ?_, ?_⟩
  · refine Wkp.ext 2 (Lp.ext ?_)
    have hmono : ae (volume.restrict (B : Set (EuclideanSpace ℝ (Fin n)))) ≤
        ae (volume.restrict ((⊤ : Opens (EuclideanSpace ℝ (Fin n))) : Set _)) :=
      ae_mono (Measure.restrict_mono (SetLike.coe_subset_coe.mpr le_top) le_rfl)
    have hq_val : (Wkp.value 2 q : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[
        volume.restrict ((⊤ : Opens (EuclideanSpace ℝ (Fin n))) : Set _)]
        fun x ↦ c * Wkp.value 2 p₀ x + ∑ j : Fin n, b j * Wkp.value 2 (p j) x := by
      have hadd : (Wkp.value 2 (c • p₀ + ∑ j : Fin n, b j • p j) :
          EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[
          volume.restrict ((⊤ : Opens (EuclideanSpace ℝ (Fin n))) : Set _)]
          fun x ↦ Wkp.value 2 (c • p₀) x + Wkp.value 2 (∑ j : Fin n, b j • p j) x := by
        rw [Wkp.value_add]
        exact Lp.coeFn_add _ _
      have hsmul0 : (Wkp.value 2 (c • p₀) : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[
          volume.restrict ((⊤ : Opens (EuclideanSpace ℝ (Fin n))) : Set _)]
          fun x ↦ c * Wkp.value 2 p₀ x := by
        rw [Wkp.value_smul]
        filter_upwards [Lp.coeFn_smul c (Wkp.value 2 p₀)] with x hx
        simpa [smul_eq_mul] using hx
      have hsum : (Wkp.value 2 (∑ j : Fin n, b j • p j) : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[
          volume.restrict ((⊤ : Opens (EuclideanSpace ℝ (Fin n))) : Set _)]
          fun x ↦ ∑ j : Fin n, b j * Wkp.value 2 (p j) x := by
        have h1 := Wkp.value_finsetSum_ae 2 Finset.univ (fun j : Fin n ↦ b j • p j)
        have h2_each : ∀ j : Fin n,
            (Wkp.value 2 (b j • p j) : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[
              volume.restrict ((⊤ : Opens (EuclideanSpace ℝ (Fin n))) : Set _)]
              fun x ↦ b j * Wkp.value 2 (p j) x := fun j ↦ by
          rw [Wkp.value_smul]
          filter_upwards [Lp.coeFn_smul (b j) (Wkp.value 2 (p j))] with x hx
          simpa [smul_eq_mul] using hx
        filter_upwards [h1, ae_all_iff.2 h2_each] with x hx1 hx2
        rw [hx1]
        exact Finset.sum_congr rfl fun j _ ↦ hx2 j
      filter_upwards [hadd, hsmul0, hsum] with x h1 h2 h3
      rw [h1, h2, h3]
    filter_upwards [Wkp.value_restrictL_ae (le_top : B ≤ ⊤) 2 q, hq_val.filter_mono hmono,
      hp₀.filter_mono hmono, (ae_all_iff.2 hp).filter_mono hmono,
      affineToWkp_value_ae hB c b, ae_restrict_mem B.isOpen.measurableSet]
      with x hres hq hp0 hpj haff hxB
    rw [hres, hq, hp0, haff, affineFun_def]
    have hχ1 : χ x = 1 := interior_subset (hχ_one (hB_sub hxB))
    have hsum_j : ∑ j : Fin n, b j * Wkp.value 2 (p j) x =
        ∑ j : Fin n, b j * x j := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hpj j, hχ1, one_mul]
    rw [hχ1, mul_one, hsum_j]
    congr 1
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [mul_comm]
  · calc ‖q‖ ≤ ‖c • p₀‖ + ‖∑ j : Fin n, b j • p j‖ := norm_add_le _ _
      _ ≤ |c| * ‖p₀‖ + ∑ j : Fin n, ‖b j • p j‖ := by
          rw [norm_smul, Real.norm_eq_abs]
          exact add_le_add le_rfl (norm_sum_le _ _)
      _ = |c| * ‖p₀‖ + ∑ j : Fin n, |b j| * ‖p j‖ := by
          congr 1
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [norm_smul, Real.norm_eq_abs]
      _ ≤ (|c| + ‖b‖) * ‖p₀‖ + ∑ j : Fin n, (|c| + ‖b‖) * ‖p j‖ := by
          refine add_le_add
            (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (norm_nonneg b)) (norm_nonneg p₀))
            (Finset.sum_le_sum fun j _ ↦ ?_)
          have hbj : |b j| ≤ ‖b‖ := by simpa using PiLp.norm_apply_le b j
          exact mul_le_mul_of_nonneg_right (hbj.trans (le_add_of_nonneg_left (abs_nonneg c)))
            (norm_nonneg (p j))
      _ = (‖p₀‖ + ∑ j : Fin n, ‖p j‖) * (|c| + ‖b‖) := by
          rw [← Finset.mul_sum, ← mul_add, mul_comm]

private lemma exists_wkp2_seminorm_extension_of_isPreconnected {n : ℕ} {hn : 0 < n}
    {Omega B : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsC11Domain hn (Omega : Set (EuclideanSpace ℝ (Fin n))))
    (hconn : IsPreconnected (Omega : Set (EuclideanSpace ℝ (Fin n))))
    (hB : Bornology.IsBounded (B : Set (EuclideanSpace ℝ (Fin n))))
    (hΩB : Omega ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) Omega 2 2,
      ∃ w : Wkp (volume : Measure (EuclideanSpace ℝ (Fin n)))
          (⊤ : Opens (EuclideanSpace ℝ (Fin n))) 2 2,
        Wkp.restrictL le_top 2 w = u ∧
        ‖Wkp.iteratedGradient 1 (Wkp.restrictL (le_top : B ≤ ⊤) 2 w)‖ ≤
          C * ‖Wkp.iteratedGradient 1 u‖ ∧
        ‖w‖ ≤ C * ‖u‖ := by
  obtain ⟨C_ext, hC_ext, hext⟩ := hΩ.exists_wkp2_extension_norm_le
  obtain ⟨C_dl, hC_dl, hdl⟩ := hΩ.exists_affine_approx_w22 hconn
  obtain ⟨C_dl1, hC_dl1, hdl1⟩ := hΩ.exists_affine_approx_w12 hconn
  obtain ⟨M_aff, hM_aff, hparam⟩ := exists_affine_param_bound hΩ.isBounded hΩ.nonempty
  obtain ⟨K_cut, hK_cut, hcut⟩ := exists_wkp2_top_affine_cutoff hB
  let C : ℝ := max (C_ext * C_dl) (C_ext * C_dl + K_cut * (M_aff * (1 + C_dl)))
  have hC_pos : 0 < C := lt_of_lt_of_le (mul_pos hC_ext hC_dl) (le_max_left _ _)
  refine ⟨C, hC_pos, fun u ↦ ?_⟩
  obtain ⟨c, b, hcb⟩ := hdl u
  obtain ⟨w₀, hw₀_res, hw₀_norm⟩ := hext (u - affineToWkp hΩ.isBounded c b)
  obtain ⟨q, hq_res, hq_norm⟩ := hcut c b
  let w : Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ 2 2 := w₀ + q
  refine ⟨w, ?_, ?_, ?_⟩
  · have hq_res_Ω : Wkp.restrictL (le_top : Omega ≤ ⊤) 2 q = affineToWkp hΩ.isBounded c b := by
      have hcomp := Wkp.restrictL_restrictL (le_top : B ≤ ⊤) hΩB 2 q
      rw [hq_res, restrictL_affineToWkp hΩB hB c b] at hcomp
      exact hcomp.symm
    dsimp only [w]
    rw [map_add, hw₀_res, hq_res_Ω, sub_add_cancel]
  · have hhess_eq : Wkp.iteratedGradient 1 (Wkp.restrictL (le_top : B ≤ ⊤) 2 w) =
        Wkp.iteratedGradient 1 (Wkp.restrictL (le_top : B ≤ ⊤) 2 w₀) := by
      dsimp only [w]
      rw [map_add, hq_res, ← Wkp.iteratedGradientL_apply 1 (_ + affineToWkp hB c b),
        (Wkp.iteratedGradientL (mu := volume) (Omega := B) (p := 2) 1).map_add _
          (affineToWkp hB c b),
        Wkp.iteratedGradientL_apply 1 (affineToWkp hB c b), affineToWkp_iteratedGradient,
        add_zero, Wkp.iteratedGradientL_apply 1 _]
    rw [hhess_eq]
    have h1 : ‖Wkp.iteratedGradient 1 (Wkp.restrictL (le_top : B ≤ ⊤) 2 w₀)‖ ≤ ‖w₀‖ :=
      (Wkp.norm_iteratedGradient_le 1 (Wkp.restrictL (le_top : B ≤ ⊤) 2 w₀)).trans
        (Wkp.norm_restrictL_le le_top 2 w₀)
    have h2 : ‖w₀‖ ≤ C_ext * (C_dl * ‖Wkp.iteratedGradient 1 u‖) :=
      hw₀_norm.trans (mul_le_mul_of_nonneg_left hcb hC_ext.le)
    calc ‖Wkp.iteratedGradient 1 (Wkp.restrictL (le_top : B ≤ ⊤) 2 w₀)‖
        ≤ C_ext * C_dl * ‖Wkp.iteratedGradient 1 u‖ := by linarith
      _ ≤ C * ‖Wkp.iteratedGradient 1 u‖ :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
  · have hfo_aff : ‖affineToWkp1 hΩ.isBounded c b‖ ≤ (1 + C_dl) * ‖u‖ := by
      have hsub_fo : ‖Wkp.firstOrder 1 u - affineToWkp1 hΩ.isBounded c b‖ ≤ C_dl * ‖u‖ := by
        have hlo_sq : ‖Wkp.firstOrder 1 u - affineToWkp1 hΩ.isBounded c b‖ ≤
            ‖u - affineToWkp hΩ.isBounded c b‖ := by
          have hsq := Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq_succ 0
            (u - affineToWkp hΩ.isBounded c b)
          have hlo : ‖Wkp.lowerOrder 1 (u - affineToWkp hΩ.isBounded c b)‖ ^ 2 =
              ‖Wkp.firstOrder 1 u - affineToWkp1 hΩ.isBounded c b‖ ^ 2 := by
            have heq : Wkp.firstOrder 1 (u - affineToWkp hΩ.isBounded c b) =
                Wkp.firstOrder 1 u - affineToWkp1 hΩ.isBounded c b := by
              rw [← Wkp.firstOrderL_apply 1 (u - affineToWkp hΩ.isBounded c b), map_sub,
                Wkp.firstOrderL_apply 1 u, Wkp.firstOrderL_apply 1 (affineToWkp hΩ.isBounded c b),
                affineToWkp_firstOrder]
            rw [norm_lowerOrder_one_sq_eq_norm_firstOrder_one_sq, heq]
          rw [hlo] at hsq
          have hnn : 0 ≤ ‖Wkp.iteratedGradient 1 (u - affineToWkp hΩ.isBounded c b)‖ ^ 2 :=
            sq_nonneg _
          exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by linarith)
        exact hlo_sq.trans (hcb.trans (mul_le_mul_of_nonneg_left
          (Wkp.norm_iteratedGradient_le 1 u) hC_dl.le))
      have hfo_u : ‖Wkp.firstOrder 1 u‖ ≤ ‖u‖ := by
        have hsq := Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq_succ 0 u
        rw [norm_lowerOrder_one_sq_eq_norm_firstOrder_one_sq u] at hsq
        exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1
          (by linarith [sq_nonneg ‖Wkp.iteratedGradient 1 u‖])
      calc ‖affineToWkp1 hΩ.isBounded c b‖
          = ‖Wkp.firstOrder 1 u - (Wkp.firstOrder 1 u - affineToWkp1 hΩ.isBounded c b)‖ := by
            rw [sub_sub_cancel]
        _ ≤ ‖Wkp.firstOrder 1 u‖ + ‖Wkp.firstOrder 1 u - affineToWkp1 hΩ.isBounded c b‖ :=
            norm_sub_le _ _
        _ ≤ ‖u‖ + C_dl * ‖u‖ := add_le_add hfo_u hsub_fo
        _ = (1 + C_dl) * ‖u‖ := by ring
    have hcb_norm : |c| + ‖b‖ ≤ M_aff * (1 + C_dl) * ‖u‖ :=
      (hparam c b).trans (by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hfo_aff hM_aff.le)
    have hw₀_u : ‖w₀‖ ≤ C_ext * C_dl * ‖u‖ :=
      hw₀_norm.trans ((mul_le_mul_of_nonneg_left hcb hC_ext.le).trans (by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_left (Wkp.norm_iteratedGradient_le 1 u) (by positivity)))
    have hq_u : ‖q‖ ≤ K_cut * (M_aff * (1 + C_dl)) * ‖u‖ :=
      hq_norm.trans (by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (by simpa [mul_assoc] using hcb_norm) hK_cut)
    calc ‖w‖ ≤ ‖w₀‖ + ‖q‖ := norm_add_le _ _
      _ ≤ (C_ext * C_dl + K_cut * (M_aff * (1 + C_dl))) * ‖u‖ := by
          rw [add_mul]
          exact add_le_add hw₀_u hq_u
      _ ≤ C * ‖u‖ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg u)

private lemma eLpNorm_iteratedGradient_restrict_iUnion_le {n m : ℕ}
    {B : Opens (EuclideanSpace ℝ (Fin n))} {B_comp : Fin m → Opens (EuclideanSpace ℝ (Fin n))}
    (hcov : (B : Set (EuclideanSpace ℝ (Fin n))) = ⋃ i : Fin m, (B_comp i : Set _))
    (g : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (a : Fin m → ℝ)
    (hbound : ∀ i, eLpNorm g 2 (volume.restrict (B_comp i : Set _)) ≤ ENNReal.ofReal (a i)) :
    eLpNorm g 2 (volume.restrict (B : Set _)) ≤ ∑ i : Fin m, ENNReal.ofReal (a i) := by
  have hsub : (B : Set (EuclideanSpace ℝ (Fin n))) ⊆ ⋃ i : Fin m, (B_comp i : Set _) := by
    rw [hcov]
  have hle : eLpNorm g 2 (volume.restrict (B : Set (EuclideanSpace ℝ (Fin n)))) ≤
      ∑ i : Fin m, eLpNorm g 2 (volume.restrict (B_comp i : Set (EuclideanSpace ℝ (Fin n)))) :=
    eLpNorm_restrict_le_sum_of_subset_iUnion (μ := volume) (p := 2) g one_le_two hsub
  exact hle.trans (Finset.sum_le_sum fun i _ ↦ hbound i)

end SeminormExtension

end SobolevExtension

namespace TauCeti.PDE

open SobolevExtension

/-- **Affine-subtracted $H^2$-seminorm-bounded $W^{2,2}$ extension on bounded $C^{1,1}$ domains.**
For every (possibly disconnected) bounded $C^{1,1}$ domain $\Omega \subseteq \mathbb{R}^n$
($n \ge 1$), there exist an open neighborhood $B \supseteq \overline{\Omega}$ and a constant
$C > 0$ such that every $u \in W^{2,2}(\Omega)$ admits an extension $w \in W^{2,2}(\mathbb{R}^n)$
satisfying $w|_\Omega = u$,
$\lVert D^2(w|_B) \rVert_{L^2(B)} \le C \lVert D^2 u \rVert_{L^2(\Omega)}$, and
$\lVert w \rVert_{W^{2,2}(\mathbb{R}^n)} \le C \lVert u \rVert_{W^{2,2}(\Omega)}$. -/
theorem IsC11Domain.exists_wkp2_seminorm_extension_nbhd {n : ℕ} {hn : 0 < n}
    {Omega : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsC11Domain hn (Omega : Set (EuclideanSpace ℝ (Fin n)))) :
    ∃ (B : Opens (EuclideanSpace ℝ (Fin n))) (C : ℝ),
      closure (Omega : Set (EuclideanSpace ℝ (Fin n))) ⊆ (B : Set _) ∧ 0 < C ∧
      ∀ u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) Omega 2 2,
        ∃ w : Wkp (volume : Measure (EuclideanSpace ℝ (Fin n)))
            (⊤ : Opens (EuclideanSpace ℝ (Fin n))) 2 2,
          Wkp.restrictL le_top 2 w = u ∧
          ‖Wkp.iteratedGradient 1 (Wkp.restrictL (le_top : B ≤ ⊤) 2 w)‖ ≤
            C * ‖Wkp.iteratedGradient 1 u‖ ∧
          ‖w‖ ≤ C * ‖u‖ := by
  obtain ⟨m, C_comp, δ, hm_pos, hδ_pos, hC_sup, hC_ne, hC_pre, hC_c11, hC_disj, -, hsep⟩ :=
    hΩ.exists_finite_connectedComponents
  have hC_le : ∀ i : Fin m, C_comp i ≤ Omega := fun i ↦ by
    rw [← hC_sup]
    exact le_iSup C_comp i
  let B_comp : Fin m → Opens (EuclideanSpace ℝ (Fin n)) := fun i ↦
    ⟨⋃ x ∈ closure (C_comp i : Set (EuclideanSpace ℝ (Fin n))), ball x (δ / 4),
      isOpen_biUnion fun _ _ ↦ isOpen_ball⟩
  let B'_comp : Fin m → Opens (EuclideanSpace ℝ (Fin n)) := fun i ↦
    ⟨⋃ x ∈ closure (C_comp i : Set (EuclideanSpace ℝ (Fin n))), ball x (δ / 3),
      isOpen_biUnion fun _ _ ↦ isOpen_ball⟩
  let K_cut : Fin m → Set (EuclideanSpace ℝ (Fin n)) := fun i ↦
    (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ p.1 + p.2) ''
      (closure (C_comp i : Set (EuclideanSpace ℝ (Fin n))) ×ˢ
        closedBall (0 : EuclideanSpace ℝ (Fin n)) (δ / 4))
  have hB'_bdd : ∀ i, Bornology.IsBounded (B'_comp i : Set (EuclideanSpace ℝ (Fin n))) := by
    intro i
    obtain ⟨R, hR⟩ := (hC_c11 i).isCompact_closure.isBounded.subset_ball 0
    rw [isBounded_iff_subset_ball (0 : EuclideanSpace ℝ (Fin n))]
    refine ⟨R + δ / 3, fun z hz ↦ ?_⟩
    change z ∈ ⋃ x ∈ closure (C_comp i : Set (EuclideanSpace ℝ (Fin n))), ball x (δ / 3) at hz
    simp only [mem_iUnion, exists_prop] at hz
    obtain ⟨x, hx, hzx⟩ := hz
    have hzx' : dist z x < δ / 3 := mem_ball.1 hzx
    have hx0' : dist x 0 < R := mem_ball.1 (hR hx)
    rw [mem_ball]
    exact (dist_triangle z x 0).trans_lt (by linarith)
  have hB_bdd : ∀ i, Bornology.IsBounded (B_comp i : Set (EuclideanSpace ℝ (Fin n))) := fun i ↦
    (hB'_bdd i).subset fun z hz ↦ by
      change z ∈ ⋃ x ∈ closure (C_comp i : Set (EuclideanSpace ℝ (Fin n))), ball x (δ / 4) at hz
      change z ∈ ⋃ x ∈ closure (C_comp i : Set (EuclideanSpace ℝ (Fin n))), ball x (δ / 3)
      simp only [mem_iUnion, exists_prop] at hz ⊢
      obtain ⟨x, hx, hzx⟩ := hz
      exact ⟨x, hx, ball_subset_ball (by linarith) hzx⟩
  have hCB : ∀ i, closure (C_comp i : Set (EuclideanSpace ℝ (Fin n))) ⊆
      (B_comp i : Set (EuclideanSpace ℝ (Fin n))) := fun i x hx ↦ by
    change x ∈ ⋃ w ∈ closure (C_comp i : Set (EuclideanSpace ℝ (Fin n))), ball w (δ / 4)
    exact mem_iUnion₂.2 ⟨x, hx, mem_ball_self (by positivity)⟩
  have hC_le_B : ∀ i, C_comp i ≤ B_comp i := fun i ↦ subset_closure.trans (hCB i)
  have hB_le_B' : ∀ i, B_comp i ≤ B'_comp i := fun i z hz ↦ by
    change z ∈ ⋃ x ∈ closure (C_comp i : Set (EuclideanSpace ℝ (Fin n))), ball x (δ / 4) at hz
    change z ∈ ⋃ x ∈ closure (C_comp i : Set (EuclideanSpace ℝ (Fin n))), ball x (δ / 3)
    simp only [mem_iUnion, exists_prop] at hz ⊢
    obtain ⟨x, hx, hzx⟩ := hz
    exact ⟨x, hx, ball_subset_ball (by linarith) hzx⟩
  have hK_cpt : ∀ i, IsCompact (K_cut i) := fun i ↦
    ((hC_c11 i).isCompact_closure.prod (isCompact_closedBall 0 (δ / 4))).image
      (continuous_fst.add continuous_snd)
  have hB_sub_K : ∀ i, (B_comp i : Set (EuclideanSpace ℝ (Fin n))) ⊆ K_cut i := fun i z hz ↦ by
    change z ∈ ⋃ x ∈ closure (C_comp i : Set (EuclideanSpace ℝ (Fin n))), ball x (δ / 4) at hz
    simp only [mem_iUnion, exists_prop] at hz
    obtain ⟨x, hx, hzx⟩ := hz
    refine ⟨(x, z - x), ⟨hx, ?_⟩, add_sub_cancel x z⟩
    rw [mem_closedBall_zero_iff, ← dist_eq_norm]
    exact hzx.le
  have hK_sub_B' : ∀ i, K_cut i ⊆ (B'_comp i : Set (EuclideanSpace ℝ (Fin n))) := by
    rintro i _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
    change x + y ∈ ⋃ w ∈ closure (C_comp i : Set (EuclideanSpace ℝ (Fin n))), ball w (δ / 3)
    simp only [mem_iUnion, exists_prop]
    refine ⟨x, hx, ?_⟩
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
    exact (mem_closedBall_zero_iff.1 hy).trans_lt (by linarith)
  have hB'_disj : Pairwise fun i j ↦
      Disjoint (B'_comp i : Set (EuclideanSpace ℝ (Fin n)))
        (B'_comp j : Set (EuclideanSpace ℝ (Fin n))) := by
    intro i j hij
    rw [Set.disjoint_iff]
    rintro z ⟨hzi, hzj⟩
    change z ∈ ⋃ x ∈ closure (C_comp i : Set (EuclideanSpace ℝ (Fin n))), ball x (δ / 3) at hzi
    change z ∈ ⋃ x ∈ closure (C_comp j : Set (EuclideanSpace ℝ (Fin n))), ball x (δ / 3) at hzj
    simp only [mem_iUnion, exists_prop] at hzi hzj
    obtain ⟨x, hx, hzx⟩ := hzi
    obtain ⟨y, hy, hzy⟩ := hzj
    have hxy : dist x y < 2 * (δ / 3) := by
      calc dist x y ≤ dist x z + dist z y := dist_triangle x z y
        _ = dist z x + dist z y := by rw [dist_comm x z]
        _ < δ / 3 + δ / 3 := add_lt_add hzx hzy
        _ = 2 * (δ / 3) := by ring
    linarith [hsep hij x hx y hy]
  choose χ hχ_cd _ hχ_one hχ_cpt hχ_supp using
    fun i : Fin m ↦ (hK_cpt i).exists_contDiff_cutoff (B'_comp i).isOpen (hK_sub_B' i)
  choose K_ext hK_ext_pos hext_comp using fun i : Fin m ↦
    exists_wkp2_seminorm_extension_of_isPreconnected (hC_c11 i) (hC_pre i) (hB_bdd i) (hC_le_B i)
  let M_χ : ∀ i : Fin m, Wkp volume (B'_comp i) 2 2 →L[ℝ] Wkp volume (B'_comp i) 2 2 := fun i ↦
    Wkp.contDiffOnSMulL uniqueDiffOn_univ (hB'_bdd i).isCompact_closure (subset_univ _) 2
      (hχ_cd i).contDiffOn
  let B : Opens (EuclideanSpace ℝ (Fin n)) := ⨆ i : Fin m, B_comp i
  have hΩ_cl_B : closure (Omega : Set (EuclideanSpace ℝ (Fin n))) ⊆ (B : Set _) := by
    have hsup_set : (Omega : Set (EuclideanSpace ℝ (Fin n))) = ⋃ i : Fin m, (C_comp i : Set _) := by
      rw [← hC_sup, Opens.coe_iSup]
    rw [hsup_set, closure_iUnion_of_finite, Opens.coe_iSup]
    exact iUnion_mono hCB
  let C_tot : ℝ := max 1 (max (∑ i : Fin m, K_ext i) (∑ i : Fin m, ‖M_χ i‖ * K_ext i))
  have hC_tot_pos : 0 < C_tot := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨B, C_tot, hΩ_cl_B, hC_tot_pos, fun u ↦ ?_⟩
  let u_comp : ∀ i : Fin m, Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) (C_comp i) 2 2 :=
    fun i ↦ Wkp.restrictL (hC_le i) 2 u
  choose w_raw hw_raw_res hw_raw_hess hw_raw_norm using fun i ↦ hext_comp i (u_comp i)
  have hpiece : ∀ i : Fin m,
      ∃ w'_i : Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ 2 2,
        (Wkp.value 2 w'_i : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict
          ((⊤ : Opens (EuclideanSpace ℝ (Fin n))) : Set _)]
          (B'_comp i : Set _).indicator
            (Wkp.value 2 (M_χ i (Wkp.restrictL (le_top : B'_comp i ≤ ⊤) 2 (w_raw i)))) ∧
        ‖w'_i‖ ≤ ‖M_χ i‖ * K_ext i * ‖u‖ := fun i ↦ by
    let loc := M_χ i (Wkp.restrictL (le_top : B'_comp i ≤ ⊤) 2 (w_raw i))
    have hloc_val : (Wkp.value 2 loc : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict
        (B'_comp i : Set _)]
        fun x ↦ χ i x * Wkp.value 2 (Wkp.restrictL (le_top : B'_comp i ≤ ⊤) 2 (w_raw i)) x :=
      Wkp.value_contDiffOnSMulL_ae uniqueDiffOn_univ (hB'_bdd i).isCompact_closure
        (subset_univ _) 2 (hχ_cd i).contDiffOn _
    have hloc_zero : ∀ᵐ x ∂volume.restrict (B'_comp i : Set _),
        x ∉ tsupport (χ i) → Wkp.value 2 loc x = 0 := by
      filter_upwards [hloc_val] with x hx hnot
      rw [hx, image_eq_zero_of_notMem_tsupport hnot, zero_mul]
    have hsupp_sub : ((⊤ : Opens (EuclideanSpace ℝ (Fin n))) : Set _) ∩ tsupport (χ i) ⊆
        B'_comp i := fun x hx ↦ hχ_supp i hx.2
    obtain ⟨w'_i, hw'_val, hw'_norm⟩ :=
      exists_wkp2_indicator_norm_le (isClosed_tsupport (χ i)) hsupp_sub loc hloc_zero
    refine ⟨w'_i, hw'_val, ?_⟩
    calc ‖w'_i‖ ≤ ‖loc‖ := hw'_norm
      _ ≤ ‖M_χ i‖ * ‖Wkp.restrictL (le_top : B'_comp i ≤ ⊤) 2 (w_raw i)‖ := (M_χ i).le_opNorm _
      _ ≤ ‖M_χ i‖ * ‖w_raw i‖ :=
          mul_le_mul_of_nonneg_left (Wkp.norm_restrictL_le _ 2 _) (norm_nonneg _)
      _ ≤ ‖M_χ i‖ * (K_ext i * ‖u_comp i‖) :=
          mul_le_mul_of_nonneg_left (hw_raw_norm i) (norm_nonneg _)
      _ ≤ ‖M_χ i‖ * (K_ext i * ‖u‖) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (Wkp.norm_restrictL_le (hC_le i) 2 u) (hK_ext_pos i).le)
            (norm_nonneg _)
      _ = ‖M_χ i‖ * K_ext i * ‖u‖ := by ring
  choose w' hw'_val hw'_norm using hpiece
  let w : Wkp (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ 2 2 := ∑ i : Fin m, w' i
  have hw_on_Bi : ∀ i : Fin m,
      Wkp.restrictL (le_top : B_comp i ≤ ⊤) 2 w =
        Wkp.restrictL (le_top : B_comp i ≤ ⊤) 2 (w_raw i) := fun i ↦ by
    refine Wkp.ext 2 (Lp.ext ?_)
    have hmono_Bi : ae (volume.restrict (B_comp i : Set (EuclideanSpace ℝ (Fin n)))) ≤
        ae (volume.restrict ((⊤ : Opens (EuclideanSpace ℝ (Fin n))) : Set _)) :=
      ae_mono (Measure.restrict_mono (SetLike.coe_subset_coe.mpr le_top) le_rfl)
    have hmono_Bi_B' : ∀ j : Fin m, j = i →
        ae (volume.restrict (B_comp i : Set (EuclideanSpace ℝ (Fin n)))) ≤
          ae (volume.restrict (B'_comp j : Set _)) := fun j hji ↦
      ae_mono (Measure.restrict_mono (SetLike.coe_subset_coe.mpr (hji ▸ hB_le_B' i)) le_rfl)
    have hsum_val := (Wkp.value_finsetSum_ae 2 Finset.univ w').filter_mono hmono_Bi
    have hw'_B : ∀ j : Fin m,
        (Wkp.value 2 (w' j) : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict (B_comp i : Set _)]
          if j = i then Wkp.value 2 (w_raw i) else 0 := fun j ↦ by
      by_cases hji : j = i
      · subst hji
        have hloc_val : (Wkp.value 2 (M_χ j (Wkp.restrictL (le_top : B'_comp j ≤ ⊤) 2
              (w_raw j))) : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[
            volume.restrict (B'_comp j : Set _)]
            fun x ↦ χ j x *
              Wkp.value 2 (Wkp.restrictL (le_top : B'_comp j ≤ ⊤) 2 (w_raw j)) x :=
          Wkp.value_contDiffOnSMulL_ae uniqueDiffOn_univ (hB'_bdd j).isCompact_closure
            (subset_univ _) 2 (hχ_cd j).contDiffOn _
        filter_upwards [(hw'_val j).filter_mono hmono_Bi,
          hloc_val.filter_mono (hmono_Bi_B' j rfl),
          (Wkp.value_restrictL_ae (le_top : B'_comp j ≤ ⊤) 2 (w_raw j)).filter_mono
            (hmono_Bi_B' j rfl),
          ae_restrict_mem (B_comp j).isOpen.measurableSet] with x h1 h2 h3 hxB
        simp only [↓reduceIte]
        rw [h1, indicator_of_mem (hB_le_B' j hxB), h2, h3]
        have hχ1 : χ j x = 1 := interior_subset (hχ_one j (hB_sub_K j hxB))
        rw [hχ1, one_mul]
      · filter_upwards [(hw'_val j).filter_mono hmono_Bi,
          ae_restrict_mem (B_comp i).isOpen.measurableSet] with x h1 hxB
        simp only [hji, ↓reduceIte]
        rw [h1, Pi.zero_apply]
        have hnotB' : x ∉ (B'_comp j : Set (EuclideanSpace ℝ (Fin n))) := fun hxj ↦
          (hB'_disj (Ne.symm hji)).le_bot ⟨hB_le_B' i hxB, hxj⟩
        exact indicator_of_notMem hnotB' _
    filter_upwards [Wkp.value_restrictL_ae (le_top : B_comp i ≤ ⊤) 2 w, hsum_val,
      ae_all_iff.2 hw'_B, Wkp.value_restrictL_ae (le_top : B_comp i ≤ ⊤) 2 (w_raw i)]
      with x hres hsum hterms hraw
    rw [hres, hsum, hraw]
    calc ∑ j : Fin m, Wkp.value 2 (w' j) x
        = ∑ j : Fin m, if j = i then Wkp.value 2 (w_raw i) x else 0 := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hj := hterms j
          split_ifs at hj ⊢ <;> exact hj
      _ = Wkp.value 2 (w_raw i) x := by simp
  refine ⟨w, ?_, ?_, ?_⟩
  · have hC_cov : Omega ≤ ⨆ i : Fin m, C_comp i := le_of_eq hC_sup.symm
    refine Wkp.ext_of_restrictL_eq hC_le hC_cov 2 fun i ↦ ?_
    have hcomp_i : Wkp.restrictL (hC_le i) 2 (Wkp.restrictL (le_top : Omega ≤ ⊤) 2 w) =
        Wkp.restrictL (hC_le_B i) 2 (Wkp.restrictL (le_top : B_comp i ≤ ⊤) 2 w) :=
      (Wkp.restrictL_restrictL (le_top : Omega ≤ ⊤) (hC_le i) 2 w).trans
        (Wkp.restrictL_restrictL (le_top : B_comp i ≤ ⊤) (hC_le_B i) 2 w).symm
    rw [hcomp_i, hw_on_Bi i, Wkp.restrictL_restrictL, hw_raw_res i]
  · have hB_cov_set : (B : Set (EuclideanSpace ℝ (Fin n))) = ⋃ i : Fin m, (B_comp i : Set _) := by
      simp [B, Opens.coe_iSup]
    have hB_le : ∀ i : Fin m, B_comp i ≤ B := fun i ↦ le_iSup B_comp i
    have hgrad_Bi : ∀ i : Fin m,
        eLpNorm (Wkp.iteratedGradient 1 (Wkp.restrictL (le_top : B ≤ ⊤) 2 w)) 2
            (volume.restrict (B_comp i : Set _)) ≤
          ENNReal.ofReal (K_ext i * ‖Wkp.iteratedGradient 1 u‖) := fun i ↦ by
      have hcomm : Wkp.restrictL (hB_le i) 2 (Wkp.restrictL (le_top : B ≤ ⊤) 2 w) =
          Wkp.restrictL (le_top : B_comp i ≤ ⊤) 2 w :=
        Wkp.restrictL_restrictL (le_top : B ≤ ⊤) (hB_le i) 2 w
      have hae : (Wkp.iteratedGradient 1 (Wkp.restrictL (le_top : B ≤ ⊤) 2 w) :
            EuclideanSpace ℝ (Fin n) →
            EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) =ᵐ[
            volume.restrict (B_comp i : Set _)]
          Wkp.iteratedGradient 1 (Wkp.restrictL (le_top : B_comp i ≤ ⊤) 2 (w_raw i)) := by
        rw [← hw_on_Bi i, ← hcomm]
        exact (Wkp.iteratedGradient_restrictL_ae (hB_le i) 1 _).symm
      rw [eLpNorm_congr_ae hae]
      have hle1 : ‖Wkp.iteratedGradient 1 (Wkp.restrictL (le_top : B_comp i ≤ ⊤) 2 (w_raw i))‖ ≤
          K_ext i * ‖Wkp.iteratedGradient 1 (u_comp i)‖ := hw_raw_hess i
      have hle2 : ‖Wkp.iteratedGradient 1 (u_comp i)‖ ≤ ‖Wkp.iteratedGradient 1 u‖ := by
        have haeu := Wkp.iteratedGradient_restrictL_ae (hC_le i) 1 u
        rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae haeu]
        exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top _)
          (eLpNorm_mono_measure _ (Measure.restrict_mono (SetLike.coe_subset_coe.mpr (hC_le i))
            le_rfl))
      have hle3 : ‖Wkp.iteratedGradient 1 (Wkp.restrictL (le_top : B_comp i ≤ ⊤) 2 (w_raw i))‖ ≤
          K_ext i * ‖Wkp.iteratedGradient 1 u‖ :=
        hle1.trans (mul_le_mul_of_nonneg_left hle2 (hK_ext_pos i).le)
      rw [← ofReal_lpNorm (Lp.memLp (Wkp.iteratedGradient 1
        (Wkp.restrictL (le_top : B_comp i ≤ ⊤) 2 (w_raw i))))]
      exact ENNReal.ofReal_le_ofReal hle3
    have hsum_elp : eLpNorm (Wkp.iteratedGradient 1 (Wkp.restrictL (le_top : B ≤ ⊤) 2 w)) 2
          (volume.restrict (B : Set _)) ≤
        ∑ i : Fin m, ENNReal.ofReal (K_ext i * ‖Wkp.iteratedGradient 1 u‖) :=
      eLpNorm_iteratedGradient_restrict_iUnion_le hB_cov_set
        (Wkp.iteratedGradient 1 (Wkp.restrictL (le_top : B ≤ ⊤) 2 w) :
          EuclideanSpace ℝ (Fin n) →
          EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
        (fun i ↦ K_ext i * ‖Wkp.iteratedGradient 1 u‖) hgrad_Bi
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦
        mul_nonneg (hK_ext_pos i).le (norm_nonneg _)] at hsum_elp
    have hreal : ‖Wkp.iteratedGradient 1 (Wkp.restrictL (le_top : B ≤ ⊤) 2 w)‖ ≤
        ∑ i : Fin m, K_ext i * ‖Wkp.iteratedGradient 1 u‖ := by
      rw [Lp.norm_def]
      exact ENNReal.toReal_le_of_le_ofReal
        (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hK_ext_pos i).le (norm_nonneg _)) hsum_elp
    rw [← Finset.sum_mul] at hreal
    exact hreal.trans (mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans (le_max_right _ _)) (norm_nonneg _))
  · have hsum_norm : ‖w‖ ≤ ∑ i : Fin m, ‖w' i‖ := by
      dsimp only [w]
      exact norm_sum_le Finset.univ w'
    have hsum_le : ∑ i : Fin m, ‖w' i‖ ≤ ∑ i : Fin m, ‖M_χ i‖ * K_ext i * ‖u‖ :=
      Finset.sum_le_sum fun i _ ↦ hw'_norm i
    have hfin : (∑ i : Fin m, ‖M_χ i‖ * K_ext i) * ‖u‖ ≤ C_tot * ‖u‖ :=
      mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) (norm_nonneg u)
    rw [← Finset.sum_mul] at hsum_le
    exact (hsum_norm.trans hsum_le).trans hfin

end TauCeti.PDE

/-! ### Active 2D ball and disconnected two-ball witnesses -/

namespace SobolevExtension

open TauCeti.PDE

section Witnesses

/-- **Active 2D unit-ball witness** for global $W^{2,2}$ extension, Deny–Lions $P_1$-quotient
approximation, and $H^2$-seminorm-bounded extension on `q(x) = 1 - ‖x‖²`. -/
theorem exists_wkp2_ball_extension_witness :
    let hn : 0 < 2 := by norm_num
    let Omega : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨ball 0 1, isOpen_ball⟩
    ∃ (u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin 2))) Omega 2 2)
      (B : Opens (EuclideanSpace ℝ (Fin 2)))
      (w : Wkp (volume : Measure (EuclideanSpace ℝ (Fin 2)))
        (⊤ : Opens (EuclideanSpace ℝ (Fin 2))) 2 2)
      (C₁ C₂ : ℝ) (c : ℝ) (b : EuclideanSpace ℝ (Fin 2)),
      IsC11Domain hn (Omega : Set (EuclideanSpace ℝ (Fin 2))) ∧
      IsPreconnected (Omega : Set (EuclideanSpace ℝ (Fin 2))) ∧
      0 < C₁ ∧ 0 < C₂ ∧
      0 < ‖Wkp.iteratedGradient 1 u‖ ∧
      ‖Wkp.firstOrder 1 u - affineToWkp1
        (isBounded_ball : Bornology.IsBounded (ball (0 : EuclideanSpace ℝ (Fin 2)) 1))
        c b‖ ≤ C₁ * ‖Wkp.iteratedGradient 1 u‖ ∧
      closure (Omega : Set (EuclideanSpace ℝ (Fin 2))) ⊆
        (B : Set (EuclideanSpace ℝ (Fin 2))) ∧
      Wkp.restrictL le_top 2 w = u ∧
      ‖Wkp.iteratedGradient 1 (Wkp.restrictL (le_top : B ≤ ⊤) 2 w)‖ ≤
        C₂ * ‖Wkp.iteratedGradient 1 u‖ ∧
      ‖w‖ ≤ C₂ * ‖u‖ ∧
      0 < ‖w‖ := by
  intro hn Omega
  have hΩ : IsC11Domain hn (Omega : Set (EuclideanSpace ℝ (Fin 2))) :=
    isC11Domain_ball hn 0 zero_lt_one
  have hconn : IsPreconnected (Omega : Set (EuclideanSpace ℝ (Fin 2))) :=
    (convex_ball (0 : EuclideanSpace ℝ (Fin 2)) 1).isPreconnected
  let q : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ 1 - ‖x‖ ^ 2
  have hq_cd : ContDiff ℝ ∞ q :=
    contDiff_const.sub ((contDiff_norm_sq ℝ).of_le le_top)
  obtain ⟨u, hu_val⟩ := Wkp.exists_value_ae_eq_of_contDiffOn_of_isCompact (mu := volume)
    (Omega := Omega) (p := 2) 2 isOpen_univ (hq_cd.of_le (by simp)).contDiffOn
    hΩ.isCompact_closure subset_closure (subset_univ _)
  have hu_hess_pos : 0 < ‖Wkp.iteratedGradient 1 u‖ := by
    by_contra hle
    have h0 : Wkp.iteratedGradient 1 u = 0 := norm_le_zero_iff.mp (not_lt.mp hle)
    have hgrad_q : ∀ x, HasGradientAt q ((-2 : ℝ) • x) x := fun x ↦ by
      have h1 := ((hasFDerivAt_const (1 : ℝ) x).sub (hasStrictFDerivAt_norm_sq x).hasFDerivAt)
      have h2 : HasFDerivAt q (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))
          ((-2 : ℝ) • x)) x := by
        convert h1 using 1
        ext v
        simp [InnerProductSpace.toDual_apply_apply, smul_eq_mul]
      exact hasGradientAt_iff_hasFDerivAt.mpr h2
    have hweak_grad : HasWeakFDerivOn (volume : Measure _) Omega (W1p.value (Wkp.firstOrder 1 u))
        (fun x ↦ innerSL ℝ ((-2 : ℝ) • x)) := by
      have hcl : HasWeakFDerivOn (volume : Measure _) Omega q (fderiv ℝ q) :=
        hasWeakFDerivOn_of_differentiableOn
          (((hq_cd.of_le (by simp)).continuous_fderiv one_ne_zero).continuousOn.locallyIntegrableOn
            Omega.isOpen.measurableSet)
          fun x _ ↦ (hgrad_q x).differentiableAt
      have hval_fo : (W1p.value (Wkp.firstOrder 1 u) : EuclideanSpace ℝ (Fin 2) → ℝ)
          =ᵐ[volume.restrict (Omega : Set _)] q := by
        rw [Wkp.value_firstOrder]
        exact hu_val
      refine (hcl.congr_ae hval_fo.symm).congr_ae_deriv ?_
      filter_upwards with x
      rw [(hgrad_q x).hasFDerivAt.fderiv]
      ext v
      simp [InnerProductSpace.toDual_apply_apply, innerSL_apply_apply]
    have hgrad_eq : (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) :
          EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) =ᵐ[volume.restrict (Omega : Set _)]
          fun x ↦ (-2 : ℝ) • x := by
      have h1 := (W1p.hasWeakFDerivOn (Wkp.firstOrder 1 u)).ae_eq hweak_grad
      filter_upwards [h1] with x hx
      have h_eq : innerSL ℝ
          (Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u) x : EuclideanSpace ℝ (Fin 2)) =
          innerSL ℝ ((-2 : ℝ) • x) := by
        simpa [Wkp.firstOrder_one, Wkp.iteratedGradient_zero] using hx
      exact innerSL_inj.1 h_eq
    have hweak_hess : HasWeakFDerivOn (volume : Measure _) Omega
        (fun x : EuclideanSpace ℝ (Fin 2) ↦ (-2 : ℝ) • x) 0 := by
      have hw := (Wkp.hasWeakFDerivOn_iteratedGradient 0 u).congr_ae hgrad_eq
      refine hw.congr_ae_deriv ?_
      filter_upwards [show (Wkp.iteratedGradient 1 u : EuclideanSpace ℝ (Fin 2) →
          EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) =ᵐ[
          volume.restrict (Omega : Set _)] 0 from h0 ▸ Lp.coeFn_zero _ _ _] with x hx
      rw [hx, Pi.zero_apply]
    have hcl_hess : HasWeakFDerivOn (volume : Measure _) Omega
        (fun x : EuclideanSpace ℝ (Fin 2) ↦ (-2 : ℝ) • x)
        (fun _ ↦ (-2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) := by
      have hcd_lin : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 2) ↦ (-2 : ℝ) • x) :=
        contDiff_id.const_smul (-2 : ℝ)
      have hcl := hasWeakFDerivOn_of_differentiableOn (μ := volume) (Ω := Omega)
        ((hcd_lin.continuous_fderiv one_ne_zero).continuousOn.locallyIntegrableOn
          Omega.isOpen.measurableSet)
        fun x _ ↦ (differentiableAt_id.const_smul (-2 : ℝ))
      refine hcl.congr_ae_deriv (Filter.Eventually.of_forall fun x ↦ ?_)
      exact ((hasFDerivAt_id x).const_smul (-2 : ℝ)).fderiv
    have hae_hess := hweak_hess.ae_eq hcl_hess
    have : NeBot (ae (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 2))))) :=
      ae_neBot.2 (by simpa using (Omega.isOpen.measure_pos volume hΩ.nonempty).ne')
    obtain ⟨x, hx⟩ := hae_hess.exists
    have hval := congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] _ ↦
      (L (EuclideanSpace.single 0 (1 : ℝ))) 0) hx
    simp only [Pi.zero_apply, zero_apply, smul_apply, ContinuousLinearMap.id_apply,
      PiLp.smul_apply, smul_eq_mul, PiLp.single_apply, Fin.isValue, ↓reduceIte, mul_one] at hval
    norm_num at hval
  obtain ⟨C₁, hC₁, hdl⟩ := hΩ.exists_affine_approx_w12 hconn
  obtain ⟨c, b, hcb⟩ := hdl u
  obtain ⟨B, C₂, hB_sub, hC₂, hext⟩ := hΩ.exists_wkp2_seminorm_extension_nbhd
  obtain ⟨w, hw_res, hw_hess, hw_norm⟩ := hext u
  have hu_pos : 0 < ‖u‖ := hu_hess_pos.trans_le (Wkp.norm_iteratedGradient_le 1 u)
  have hw_pos : 0 < ‖w‖ := hu_pos.trans_le (hw_res ▸ Wkp.norm_restrictL_le le_top 2 w)
  exact ⟨u, B, w, C₁, C₂, c, b, hΩ, hconn, hC₁, hC₂, hu_hess_pos, hcb, hB_sub, hw_res, hw_hess,
    hw_norm, hw_pos⟩

/-- **Active 2D disconnected two-ball witness** demonstrating:
1. $m \ge 2$ connected components in `exists_finite_connectedComponents`,
2. failure of global single-affine Deny–Lions on disconnected domains (`‖D² u‖ = 0` while every
   global affine function differs strictly from `u` in `W^{1,2}`), and
3. exact affine-preservation `‖D²(w|_B)‖ = 0` of `exists_wkp2_seminorm_extension_nbhd` on
   the disconnected neighborhood `B ⊇ closure Ω`. -/
theorem exists_wkp2_two_ball_extension_witness :
    let hn : 0 < 2 := by norm_num
    let c₁ : EuclideanSpace ℝ (Fin 2) := 0
    let c₂ : EuclideanSpace ℝ (Fin 2) := (4 : ℝ) • EuclideanSpace.single 0 1
    let Omega : Opens (EuclideanSpace ℝ (Fin 2)) :=
      ⟨ball c₁ 1 ∪ ball c₂ 1, isOpen_ball.union isOpen_ball⟩
    ∃ (hΩ : IsC11Domain hn (Omega : Set _))
      (m : ℕ) (Comp : Fin m → Opens (EuclideanSpace ℝ (Fin 2))) (δ : ℝ)
      (u : Wkp (volume : Measure (EuclideanSpace ℝ (Fin 2))) Omega 2 2)
      (B : Opens (EuclideanSpace ℝ (Fin 2))) (C : ℝ)
      (w : Wkp (volume : Measure (EuclideanSpace ℝ (Fin 2)))
        (⊤ : Opens (EuclideanSpace ℝ (Fin 2))) 2 2),
      2 ≤ m ∧
      0 < δ ∧
      ⨆ i : Fin m, Comp i = Omega ∧
      Wkp.iteratedGradient 1 u = 0 ∧
      (∀ (c : ℝ) (b : EuclideanSpace ℝ (Fin 2)),
        0 < ‖Wkp.firstOrder 1 u - affineToWkp1 hΩ.isBounded c b‖) ∧
      closure (Omega : Set (EuclideanSpace ℝ (Fin 2))) ⊆
        (B : Set (EuclideanSpace ℝ (Fin 2))) ∧
      0 < C ∧
      Wkp.restrictL le_top 2 w = u ∧
      Wkp.iteratedGradient 1 (Wkp.restrictL (le_top : B ≤ ⊤) 2 w) = 0 ∧
      ‖w‖ ≤ C * ‖u‖ ∧
      0 < ‖w‖ := by
  intro hn c₁ c₂ Omega
  have hB₁_c11 : IsC11Domain hn (ball c₁ 1) := isC11Domain_ball hn c₁ zero_lt_one
  have hB₂_c11 : IsC11Domain hn (ball c₂ 1) := isC11Domain_ball hn c₂ zero_lt_one
  have hdist_c : dist c₁ c₂ = 4 := by
    rw [dist_zero_left, norm_smul, Real.norm_of_nonneg (by norm_num),
      PiLp.norm_single, norm_one, mul_one]
  have hdisj_cl : Disjoint (closure (ball c₁ 1)) (closure (ball c₂ 1)) := by
    rw [closure_ball c₁ one_ne_zero, closure_ball c₂ one_ne_zero, Set.disjoint_iff]
    rintro x ⟨hx₁, hx₂⟩
    rw [mem_closedBall] at hx₁ hx₂
    have htri := dist_triangle c₁ x c₂
    rw [dist_comm c₁ x] at htri
    linarith
  have hdisj_ball : Disjoint (ball c₁ 1) (ball c₂ 1) :=
    hdisj_cl.mono subset_closure subset_closure
  have hΩ : IsC11Domain hn (Omega : Set (EuclideanSpace ℝ (Fin 2))) :=
    IsC11Domain.union_of_disjoint_closure hB₁_c11 hB₂_c11 hdisj_cl
  obtain ⟨m, Comp, δ, hm_pos, hδ_pos, hC_sup, hC_ne, hC_pre, _, hC_disj, _, _⟩ :=
    hΩ.exists_finite_connectedComponents
  have hm_ge2 : 2 ≤ m := by
    have hc₁_mem : c₁ ∈ (Omega : Set (EuclideanSpace ℝ (Fin 2))) :=
      Or.inl (mem_ball_self zero_lt_one)
    have hc₂_mem : c₂ ∈ (Omega : Set (EuclideanSpace ℝ (Fin 2))) :=
      Or.inr (mem_ball_self zero_lt_one)
    have hc₁_sup : c₁ ∈ (⨆ i : Fin m, Comp i : Opens _) := hC_sup ▸ hc₁_mem
    have hc₂_sup : c₂ ∈ (⨆ i : Fin m, Comp i : Opens _) := hC_sup ▸ hc₂_mem
    rw [Opens.mem_iSup] at hc₁_sup hc₂_sup
    obtain ⟨i₁, hi₁⟩ := hc₁_sup
    obtain ⟨i₂, hi₂⟩ := hc₂_sup
    have hine : i₁ ≠ i₂ := by
      intro heq
      subst heq
      have hsub_union : (Comp i₁ : Set (EuclideanSpace ℝ (Fin 2))) ⊆ ball c₁ 1 ∪ ball c₂ 1 := by
        have h1 : Comp i₁ ≤ ⨆ i : Fin m, Comp i := le_iSup Comp i₁
        rw [hC_sup] at h1
        exact h1
      have hsub_left : (Comp i₁ : Set (EuclideanSpace ℝ (Fin 2))) ⊆ ball c₁ 1 :=
        (hC_pre i₁).subset_left_of_subset_union isOpen_ball isOpen_ball hdisj_ball hsub_union
          ⟨c₁, hi₁, mem_ball_self zero_lt_one⟩
      exact hdisj_ball.le_bot ⟨hsub_left hi₂, mem_ball_self zero_lt_one⟩
    have hcard : 1 < Fintype.card (Fin m) := Fintype.one_lt_card_iff.2 ⟨i₁, i₂, hine⟩
    exact Nat.succ_le_of_lt (by simpa using hcard)
  let O₁ : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨ball c₁ 1, isOpen_ball⟩
  let O₂ : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨ball c₂ 1, isOpen_ball⟩
  let V : Fin 2 → Opens (EuclideanSpace ℝ (Fin 2)) := ![O₁, O₂]
  have hV_le : ∀ i : Fin 2, V i ≤ Omega := by
    intro i; fin_cases i
    · exact fun x hx ↦ Or.inl hx
    · exact fun x hx ↦ Or.inr hx
  have hV_cov : Omega ≤ ⨆ i : Fin 2, V i := fun x hx ↦ by
    rcases hx with hx | hx
    · exact Opens.mem_iSup.2 ⟨0, hx⟩
    · exact Opens.mem_iSup.2 ⟨1, hx⟩
  let u₁ : Wkp (volume : Measure (EuclideanSpace ℝ (Fin 2))) O₁ 2 2 :=
    affineToWkp (isBounded_ball : Bornology.IsBounded (ball c₁ 1)) 1 0
  let u₂ : Wkp (volume : Measure (EuclideanSpace ℝ (Fin 2))) O₂ 2 2 :=
    affineToWkp (isBounded_ball : Bornology.IsBounded (ball c₂ 1)) (-1) 0
  let w_fam : ∀ i : Fin 2, Wkp (volume : Measure (EuclideanSpace ℝ (Fin 2))) (V i) 2 2 :=
    fun i ↦ match i with | 0 => u₁ | 1 => u₂
  have hcompat : ∀ i j : Fin 2,
      Wkp.restrictL (inf_le_left : V i ⊓ V j ≤ V i) 2 (w_fam i) =
      Wkp.restrictL (inf_le_right : V i ⊓ V j ≤ V j) 2 (w_fam j) := by
    intro i j
    fin_cases i <;> fin_cases j
    · rfl
    · refine Wkp.ext 2 (Lp.ext ?_)
      have hnull : (volume.restrict (SetLike.coe (V 0 ⊓ V 1))) univ = 0 := by
        rw [Measure.restrict_apply_univ]
        have hemp : SetLike.coe (V 0 ⊓ V 1) = (∅ : Set (EuclideanSpace ℝ (Fin 2))) := by
          change (O₁ : Set (EuclideanSpace ℝ (Fin 2))) ∩
              (O₂ : Set (EuclideanSpace ℝ (Fin 2))) = ∅
          exact hdisj_ball.inter_eq
        rw [hemp, measure_empty]
      rw [Filter.EventuallyEq, ae_iff]
      exact measure_mono_null (subset_univ _) hnull
    · refine Wkp.ext 2 (Lp.ext ?_)
      have hnull : (volume.restrict (SetLike.coe (V 1 ⊓ V 0))) univ = 0 := by
        rw [Measure.restrict_apply_univ]
        have hemp : SetLike.coe (V 1 ⊓ V 0) = (∅ : Set (EuclideanSpace ℝ (Fin 2))) := by
          change (O₂ : Set (EuclideanSpace ℝ (Fin 2))) ∩
              (O₁ : Set (EuclideanSpace ℝ (Fin 2))) = ∅
          exact hdisj_ball.symm.inter_eq
        rw [hemp, measure_empty]
      rw [Filter.EventuallyEq, ae_iff]
      exact measure_mono_null (subset_univ _) hnull
    · rfl
  obtain ⟨u, hu_res, -⟩ := Wkp.exists_glue_of_restrictL_eq hV_le hV_cov 2 w_fam hcompat
  have hu_hess : Wkp.iteratedGradient 1 u = 0 := by
    refine Lp.ext ?_
    have hV0 : (Wkp.iteratedGradient 1 u : EuclideanSpace ℝ (Fin 2) →
        EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) =ᵐ[volume.restrict (V 0 : Set _)]
        0 := by
      have hae := Wkp.iteratedGradient_restrictL_ae (hV_le 0) 1 u
      rw [hu_res 0] at hae
      have h0 : Wkp.iteratedGradient 1 (w_fam 0) = 0 := affineToWkp_iteratedGradient _ _ _
      exact hae.symm.trans (h0 ▸ Lp.coeFn_zero _ _ _)
    have hV1 : (Wkp.iteratedGradient 1 u : EuclideanSpace ℝ (Fin 2) →
        EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) =ᵐ[volume.restrict (V 1 : Set _)]
        0 := by
      have hae := Wkp.iteratedGradient_restrictL_ae (hV_le 1) 1 u
      rw [hu_res 1] at hae
      have h0 : Wkp.iteratedGradient 1 (w_fam 1) = 0 := affineToWkp_iteratedGradient _ _ _
      exact hae.symm.trans (h0 ▸ Lp.coeFn_zero _ _ _)
    have h0' : (Wkp.iteratedGradient 1 u : EuclideanSpace ℝ (Fin 2) →
        EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) =ᵐ[
        volume.restrict (V 0 : Set _) + volume.restrict (V 1 : Set _)] 0 := by
      rw [Filter.EventuallyEq, ae_iff, add_apply]
      have h0a : (volume.restrict (V 0 : Set _)) {a | Wkp.iteratedGradient 1 u a ≠ 0} = 0 :=
        ae_iff.1 hV0
      have h1a : (volume.restrict (V 1 : Set _)) {a | Wkp.iteratedGradient 1 u a ≠ 0} = 0 :=
        ae_iff.1 hV1
      simp only [Pi.zero_apply, h0a, h1a, add_zero]
    have hle : volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 2))) ≤
        volume.restrict (V 0 : Set _) + volume.restrict (V 1 : Set _) := by
      have heq : (Omega : Set (EuclideanSpace ℝ (Fin 2))) = (V 0 : Set _) ∪ (V 1 : Set _) := rfl
      rw [heq]
      exact Measure.restrict_union_le _ _
    exact (h0'.filter_mono (ae_mono hle)).trans (Lp.coeFn_zero _ _ _).symm
  have hdl_fail : ∀ (c : ℝ) (b : EuclideanSpace ℝ (Fin 2)),
      0 < ‖Wkp.firstOrder 1 u - affineToWkp1 hΩ.isBounded c b‖ := by
    intro c b
    by_contra hle
    have h0 : Wkp.firstOrder 1 u = affineToWkp1 hΩ.isBounded c b :=
      sub_eq_zero.1 (norm_le_zero_iff.mp (not_lt.mp hle))
    have hval_O1 : (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ)) =ᵐ[volume.restrict (O₁ : Set _)]
        affineFun c b := by
      have hu0_val := Wkp.value_restrictL_ae (hV_le 0) 2 u
      rw [hu_res 0] at hu0_val
      have hv_eq : Wkp.value 2 u = W1p.value (affineToWkp1 hΩ.isBounded c b) := by
        rw [← h0, Wkp.value_firstOrder]
      have haff_O1 := ae_restrict_of_ae_restrict_of_subset
        (SetLike.coe_subset_coe.mpr (hV_le 0)) (affineToWkp1_value_ae hΩ.isBounded c b)
      have hu_O1 := ae_restrict_of_ae_restrict_of_subset
        (SetLike.coe_subset_coe.mpr (hV_le 0)) (by
          simpa only [hv_eq] using Filter.EventuallyEq.rfl :
            (Wkp.value 2 u : _ → ℝ) =ᵐ[volume.restrict (Omega : Set _)]
              W1p.value (affineToWkp1 hΩ.isBounded c b))
      have h_u1_ae : (Wkp.value 2 (w_fam 0) : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[
          volume.restrict (O₁ : Set _)] affineFun 1 0 :=
        affineToWkp_value_ae (isBounded_ball : Bornology.IsBounded (ball c₁ 1)) 1 0
      filter_upwards [h_u1_ae, hu0_val, hu_O1, haff_O1] with x h1 h2 h3 h4
      have h1' : Wkp.value 2 (w_fam 0) x = 1 := by simpa [affineFun_def] using h1
      rw [← h1', h2, h3, h4]
    have hval_O2 : (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (-1 : ℝ)) =ᵐ[volume.restrict (O₂ : Set _)]
        affineFun c b := by
      have hu1_val := Wkp.value_restrictL_ae (hV_le 1) 2 u
      rw [hu_res 1] at hu1_val
      have hv_eq : Wkp.value 2 u = W1p.value (affineToWkp1 hΩ.isBounded c b) := by
        rw [← h0, Wkp.value_firstOrder]
      have haff_O2 := ae_restrict_of_ae_restrict_of_subset
        (SetLike.coe_subset_coe.mpr (hV_le 1)) (affineToWkp1_value_ae hΩ.isBounded c b)
      have hu_O2 := ae_restrict_of_ae_restrict_of_subset
        (SetLike.coe_subset_coe.mpr (hV_le 1)) (by
          simpa only [hv_eq] using Filter.EventuallyEq.rfl :
            (Wkp.value 2 u : _ → ℝ) =ᵐ[volume.restrict (Omega : Set _)]
              W1p.value (affineToWkp1 hΩ.isBounded c b))
      have h_u2_ae : (Wkp.value 2 (w_fam 1) : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[
          volume.restrict (O₂ : Set _)] affineFun (-1) 0 :=
        affineToWkp_value_ae (isBounded_ball : Bornology.IsBounded (ball c₂ 1)) (-1) 0
      filter_upwards [h_u2_ae, hu1_val, hu_O2, haff_O2] with x h1 h2 h3 h4
      have h1' : Wkp.value 2 (w_fam 1) x = -1 := by simpa [affineFun_def] using h1
      rw [← h1', h2, h3, h4]
    have hgrad0 : W1p.gradient (affineToWkp1 hΩ.isBounded c b) = 0 := by
      have hgrad_O1 : (W1p.gradient (affineToWkp1 hΩ.isBounded c b) :
            EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) =ᵐ[volume.restrict (O₁ : Set _)]
            0 := by
        rw [← h0, Wkp.gradient_firstOrder_one u]
        refine (Wkp.iteratedGradient_restrictL_ae (hV_le 0) 0 (Wkp.lowerOrder 1 u)).symm.trans ?_
        rw [← Wkp.lowerOrder_restrictL (hV_le 0) 1 u, hu_res 0]
        have h2 : Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 (w_fam 0)) = 0 := by
          change Wkp.iteratedGradient 0 (Wkp.lowerOrder 1 u₁) = 0
          rw [Wkp.iteratedGradient_zero (Wkp.lowerOrder 1 u₁), affineToWkp_lowerOrder]
          exact Lp.ext ((affineToWkp1_gradient_ae _ 1 0).trans (Lp.coeFn_zero _ _ _).symm)
        exact h2 ▸ Lp.coeFn_zero _ _ _
      have : NeBot (ae (volume.restrict (O₁ : Set (EuclideanSpace ℝ (Fin 2))))) :=
        ae_neBot.2 (by
          simpa using (O₁.isOpen.measure_pos volume ⟨c₁, mem_ball_self zero_lt_one⟩).ne')
      have hb_ae : (fun _ : EuclideanSpace ℝ (Fin 2) ↦ b) =ᵐ[volume.restrict (O₁ : Set _)] 0 := by
        filter_upwards [ae_restrict_of_ae_restrict_of_subset
            (SetLike.coe_subset_coe.mpr (hV_le 0)) (affineToWkp1_gradient_ae hΩ.isBounded c b),
            hgrad_O1] with x h1 h2
        exact h1.symm.trans h2
      obtain ⟨_, hb0⟩ := hb_ae.exists
      have hb_eq : b = 0 := hb0
      rw [hb_eq]
      exact Lp.ext ((affineToWkp1_gradient_ae hΩ.isBounded c 0).trans (Lp.coeFn_zero _ _ _).symm)
    have hb_zero : b = 0 := by
      have : NeBot (ae (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 2))))) :=
        ae_neBot.2 (by simpa using (Omega.isOpen.measure_pos volume hΩ.nonempty).ne')
      have hb_ae : (fun _ : EuclideanSpace ℝ (Fin 2) ↦ b) =ᵐ[volume.restrict (Omega : Set _)]
          0 := by
        filter_upwards [affineToWkp1_gradient_ae hΩ.isBounded c b,
          hgrad0 ▸ Lp.coeFn_zero _ _ _] with x h1 h2
        exact h1.symm.trans h2
      obtain ⟨_, hb_pt⟩ := hb_ae.exists
      exact hb_pt
    have hO1_ne : NeBot (ae (volume.restrict (O₁ : Set (EuclideanSpace ℝ (Fin 2))))) :=
      ae_neBot.2 (by simpa using (O₁.isOpen.measure_pos volume ⟨c₁, mem_ball_self zero_lt_one⟩).ne')
    have hO2_ne : NeBot (ae (volume.restrict (O₂ : Set (EuclideanSpace ℝ (Fin 2))))) :=
      ae_neBot.2 (by simpa using (O₂.isOpen.measure_pos volume ⟨c₂, mem_ball_self zero_lt_one⟩).ne')
    obtain ⟨_, hx1⟩ := hval_O1.exists
    obtain ⟨_, hx2⟩ := hval_O2.exists
    simp only [affineFun_def, hb_zero, inner_zero_left, add_zero] at hx1 hx2
    linarith
  obtain ⟨B, C, hB_sub, hC_pos, hext⟩ := hΩ.exists_wkp2_seminorm_extension_nbhd
  obtain ⟨w, hw_res, hw_hess, hw_norm⟩ := hext u
  have hw_hess0 : Wkp.iteratedGradient 1 (Wkp.restrictL (le_top : B ≤ ⊤) 2 w) = 0 := by
    rw [hu_hess, norm_zero, mul_zero] at hw_hess
    exact norm_le_zero_iff.mp hw_hess
  have hu_pos : 0 < ‖u‖ := by
    by_contra hle
    have hu0 : u = 0 := norm_le_zero_iff.mp (not_lt.mp hle)
    have hfail := hdl_fail 0 0
    rw [hu0, ← Wkp.firstOrderL_apply 1 0, map_zero, affineToWkp1_zero, sub_self, norm_zero] at hfail
    exact lt_irrefl 0 hfail
  have hw_pos : 0 < ‖w‖ := hu_pos.trans_le (hw_res ▸ Wkp.norm_restrictL_le le_top 2 w)
  exact ⟨hΩ, m, Comp, δ, u, B, C, w, hm_ge2, hδ_pos, hC_sup, hu_hess, hdl_fail, hB_sub,
    hC_pos, hw_res, hw_hess0, hw_norm, hw_pos⟩

end Witnesses

end SobolevExtension
