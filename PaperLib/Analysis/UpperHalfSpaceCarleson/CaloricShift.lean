module

public import PaperLib.Analysis.UpperHalfSpaceCarleson.CaloricBlochBesov

import PaperLib.Analysis.ParabolicCauchyRegularity.TychonoffUniqueness.Uniqueness
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.PDE.HeatKernel.Bounds
import TauCeti.Analysis.PDE.HeatKernel.CauchyPotential
import TauCeti.Analysis.PDE.HeatKernel.Derivatives
import TauCeti.Analysis.PDE.HeatKernel.HeatEquation

/-!
# Parabolic Shift Representation and Shift Stability on Caloric Carleson Spaces

Building on `PaperLib.Analysis.UpperHalfSpaceCarleson.CaloricCutoff` and Tychonoff Cauchy
uniqueness (`PaperLib.Analysis.ParabolicCauchyRegularity.TychonoffUniqueness.Uniqueness`), this
module establishes part (ii) of `\label{lem:uhc-caloric-interior}`:

1. **Heat-kernel Gaussian-tail regularity** (`integrable_heatKernel_mul_of_linearGrowth`,
   `isCaloricOnUpperHalfSpace_heatExtension_of_gaussianTail`): whenever `f : E → ℝ` is
   `AEStronglyMeasurable` and `∀ t > 0, Integrable (fun y ↦ TauCeti.heatKernel t y * f y) volume`
   (in particular whenever `|f y| ≤ A + B * ‖y‖`), `heatExtension f` is caloric on `E × (0, ∞)`.
2. **Global spatial Lipschitz and linear growth of `T^{α, 2}` time slices**: for `u ∈ T^{α, 2}` and
   `δ > 0`, `y ↦ u y δ` is globally Lipschitz, hence satisfies linear growth and Gaussian-tail
   integrability.
3. **Parabolic shift representation** (`heatExtension_timeShift_eq_of_memCaloricCarleson`): for
   every `u ∈ T^{α, 2}`, `δ > 0`, `t > 0`, and `x : E`,
   `u x (t + δ) = heatExtension (fun y ↦ u y δ) x t`, proved via Tychonoff uniqueness applied to
   `TauCeti.heatCauchyPotential (fun y ↦ u y δ)`.
4. **Parabolic shift stability** (`caloricCarlesonSeminorm_timeShift_le`,
   `memCaloricCarleson_timeShift`): for `α < 1`, there exists `C(E, α) > 0` such that for all
   `u ∈ T^{α, 2}` and `δ > 0`, `‖u(·, · + δ)‖_{T^{α, 2}} ≤ C ‖u‖_{T^{α, 2}}`.

## Main declarations

* `MeasureTheory.integrable_heatKernel_mul_of_linearGrowth`,
  `MeasureTheory.isCaloricOnUpperHalfSpace_heatExtension_of_gaussianTail`.
* `MeasureTheory.lipschitzWith_slice_of_memCaloricCarleson`,
  `MeasureTheory.integrable_heatKernel_mul_slice_of_memCaloricCarleson`.
* `MeasureTheory.isCaloricOnUpperHalfSpace_timeShift`,
  `MeasureTheory.spatialGradNormSq_timeShift`,
  `MeasureTheory.heatExtension_timeShift_eq_of_memCaloricCarleson`,
  `MeasureTheory.caloricCarlesonSeminorm_timeShift_le`,
  `MeasureTheory.memCaloricCarleson_timeShift`.
-/

@[expose] public section

noncomputable section

open Filter InnerProductSpace Laplacian MeasureTheory Metric Module Set Topology
open scoped Convolution ENNReal NNReal RealInnerProductSpace

namespace MeasureTheory

/-! ### 1. Caloricness of Gaussian-Integrable Heat Extensions -/

section GaussianHeatExtension

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- For `x ∈ closedBall x₀ 1` and `s ∈ Icc (t₀ / 2) (3 * t₀ / 2)`, `exp (-‖x - y‖² / (8 * s))`
is uniformly dominated by `C * TauCeti.heatKernel (6 * t₀) y`. -/
private lemma exists_exp_neg_div_eight_le_heatKernel (x₀ : E) {t₀ : ℝ} (ht₀ : 0 < t₀) :
    ∃ C > 0, ∀ x ∈ closedBall x₀ 1, ∀ s ∈ Icc (t₀ / 2) (3 * t₀ / 2), ∀ y : E,
      Real.exp (-‖x - y‖ ^ 2 / (8 * s)) ≤ C * TauCeti.heatKernel (6 * t₀) y := by
  set R : ℝ := ‖x₀‖ + 1; set n : ℝ := (finrank ℝ E : ℝ)
  set C : ℝ := (4 * Real.pi * (6 * t₀)) ^ (n / 2) * Real.exp (R ^ 2 / (12 * t₀))
  refine ⟨C, by positivity, fun x hx s hs y ↦ ?_⟩
  have hs_pos : 0 < s := by linarith [hs.1]
  have hx_norm : ‖x‖ ≤ R := by
    have h1 : ‖x - x₀‖ ≤ 1 := by simpa [mem_closedBall, dist_eq_norm] using hx
    linarith [norm_le_norm_sub_add x x₀]
  have htri : ‖y‖ ^ 2 ≤ 2 * ‖x - y‖ ^ 2 + 2 * ‖x‖ ^ 2 := by
    have h := norm_le_norm_sub_add y x; rw [norm_sub_rev] at h
    nlinarith [sq_nonneg (‖x - y‖ - ‖x‖), norm_nonneg y]
  have hexp_le : -‖x - y‖ ^ 2 / (8 * s) ≤ R ^ 2 / (12 * t₀) + -‖y‖ ^ 2 / (4 * (6 * t₀)) := by
    have h1 : -‖x - y‖ ^ 2 / (8 * s) ≤ -‖x - y‖ ^ 2 / (12 * t₀) := by
      rw [neg_div, neg_div, neg_le_neg_iff]
      exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith [hs.2])
    have h2 : -‖x - y‖ ^ 2 / (12 * t₀) ≤ ‖x‖ ^ 2 / (12 * t₀) + -‖y‖ ^ 2 / (4 * (6 * t₀)) := by
      have hd : ‖x‖ ^ 2 / (12 * t₀) + -‖y‖ ^ 2 / (4 * (6 * t₀)) - -‖x - y‖ ^ 2 / (12 * t₀) =
          (2 * ‖x - y‖ ^ 2 + 2 * ‖x‖ ^ 2 - ‖y‖ ^ 2) / (24 * t₀) := by field_simp; ring
      exact sub_nonneg.mp (hd ▸ div_nonneg (by linarith) (by positivity))
    have h3 : ‖x‖ ^ 2 / (12 * t₀) ≤ R ^ 2 / (12 * t₀) :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg x) hx_norm 2) (by positivity)
    linarith
  have hKeq : (4 * Real.pi * (6 * t₀)) ^ (n / 2) * TauCeti.heatKernel (6 * t₀) y =
      Real.exp (-‖y‖ ^ 2 / (4 * (6 * t₀))) := by
    rw [TauCeti.heatKernel_apply, ← mul_assoc, ← Real.rpow_add (by positivity),
      show n / 2 + -n / 2 = 0 by ring, Real.rpow_zero, one_mul]
  calc Real.exp (-‖x - y‖ ^ 2 / (8 * s))
    _ ≤ Real.exp (R ^ 2 / (12 * t₀) + -‖y‖ ^ 2 / (4 * (6 * t₀))) := Real.exp_le_exp.mpr hexp_le
    _ = Real.exp (R ^ 2 / (12 * t₀)) * Real.exp (-‖y‖ ^ 2 / (4 * (6 * t₀))) := Real.exp_add _ _
    _ = C * TauCeti.heatKernel (6 * t₀) y := by rw [← hKeq]; dsimp [C]; ring

/-- Uniform Gaussian bound for `‖∂_t^j D_x^m K_s(x - y)‖` on `closedBall x₀ 1 × Icc (t₀/2) (3t₀/2)`:
dominated by `B * K_{6 t₀} y`. -/
private lemma exists_norm_iteratedDeriv_iteratedFDeriv_heatKernel_le_gaussian (j m : ℕ)
    (x₀ : E) {t₀ : ℝ} (ht₀ : 0 < t₀) :
    ∃ B > 0, ∀ x ∈ closedBall x₀ 1, ∀ s ∈ Icc (t₀ / 2) (3 * t₀ / 2), ∀ y : E,
      ‖iteratedDeriv j (fun τ ↦ iteratedFDeriv ℝ m (TauCeti.heatKernel τ) (x - y)) s‖ ≤
        B * TauCeti.heatKernel (6 * t₀) y := by
  set n : ℝ := (finrank ℝ E : ℝ)
  obtain ⟨C, hC⟩ := TauCeti.exists_norm_iteratedDeriv_iteratedFDeriv_heatKernel_le (E := E) j m
  obtain ⟨C₁, hC₁, hexp⟩ := exists_exp_neg_div_eight_le_heatKernel x₀ ht₀
  set Cpos : ℝ := max C 0 + 1; set p : ℝ := (n + (m : ℝ) + 2 * (j : ℝ)) / 2
  refine ⟨Cpos * (t₀ / 2) ^ (-p) * C₁, by positivity, fun x hx s hs y ↦ ?_⟩
  have hs_pos : 0 < s := by linarith [hs.1]
  have h1 := hC s hs_pos (x - y)
  have hs_pow : s ^ (-p) ≤ (t₀ / 2) ^ (-p) :=
    Real.rpow_le_rpow_of_nonpos (half_pos ht₀) hs.1 (neg_nonpos.mpr (by dsimp [p]; positivity))
  rw [show -(n + (m : ℝ) + 2 * (j : ℝ)) / 2 = -p by dsimp [p]; ring] at h1
  calc ‖iteratedDeriv j (fun τ ↦ iteratedFDeriv ℝ m (TauCeti.heatKernel τ) (x - y)) s‖
    _ ≤ C * s ^ (-p) * Real.exp (-‖x - y‖ ^ 2 / (8 * s)) := h1
    _ ≤ Cpos * (t₀ / 2) ^ (-p) * (C₁ * TauCeti.heatKernel (6 * t₀) y) := by
        have hCp : C * s ^ (-p) ≤ Cpos * (t₀ / 2) ^ (-p) :=
          (mul_le_mul_of_nonneg_right (by linarith [le_max_left C 0])
            (Real.rpow_nonneg hs_pos.le _)).trans (mul_le_mul_of_nonneg_left hs_pow (by positivity))
        exact mul_le_mul hCp (hexp x hx s hs y) (Real.exp_pos _).le (by positivity)
    _ = Cpos * (t₀ / 2) ^ (-p) * C₁ * TauCeti.heatKernel (6 * t₀) y := by ring

variable [FiniteDimensional ℝ E]

/-- Uniform Gaussian bound for the joint space-time Fréchet derivative of order `k` of
`w ↦ (4π w.snd)^{-n/2} exp(-‖w.fst - y‖² / (4 w.snd))` on `closedBall (x₀, t₀) (min (t₀/2) 1)`. -/
private lemma exists_norm_iteratedFDeriv_heatKernel_spacetime_le_gaussian (x₀ : E) {t₀ : ℝ}
    (ht₀ : 0 < t₀) (k : ℕ) :
    ∃ B > 0, ∀ z ∈ closedBall (WithLp.toLp 2 (x₀, t₀)) (min (t₀ / 2) 1), ∀ y : E,
      ‖iteratedFDeriv ℝ k (fun w : WithLp 2 (E × ℝ) ↦
          (4 * Real.pi * w.snd) ^ (-(finrank ℝ E : ℝ) / 2) *
            Real.exp (-‖w.fst - y‖ ^ 2 / (4 * w.snd))) z‖ ≤
        B * TauCeti.heatKernel (6 * t₀) y := by
  set n : ℝ := (finrank ℝ E : ℝ); set r : ℝ := min (t₀ / 2) 1
  set U : Set (WithLp 2 (E × ℝ)) := upperHalfSpaceSet E
  set S : Set (WithLp 2 (E × ℝ)) := closedBall (WithLp.toLp 2 (x₀, t₀)) r
  have hU_open : IsOpen U := isOpen_upperHalfSpaceSet E
  have hU_ud : UniqueDiffOn ℝ U := hU_open.uniqueDiffOn
  have hS_cpt : IsCompact S := isCompact_closedBall _ _
  have hmem_bds : ∀ z ∈ S, z.fst ∈ closedBall x₀ 1 ∧ z.snd ∈ Icc (t₀ / 2) (3 * t₀ / 2) := by
    intro z hz; rw [mem_closedBall, dist_eq_norm] at hz
    have h1 : ‖z.fst - x₀‖ ≤ r :=
      (WithLp.norm_fst_le (p := 2) (x := z - WithLp.toLp 2 (x₀, t₀))).trans hz
    have h2 : |z.snd - t₀| ≤ r := by
      simpa [Real.norm_eq_abs] using
        (WithLp.norm_snd_le (p := 2) (x := z - WithLp.toLp 2 (x₀, t₀))).trans hz
    exact ⟨mem_closedBall.mpr (by rw [dist_eq_norm]; exact h1.trans (min_le_right _ _)),
      ⟨by linarith [(abs_le.mp h2).1, min_le_left (t₀ / 2) 1],
       by linarith [(abs_le.mp h2).2, min_le_left (t₀ / 2) 1]⟩⟩
  have hS_sub : S ⊆ U := fun z hz ↦ by change 0 < z.snd; linarith [(hmem_bds z hz).2.1]
  set a : WithLp 2 (E × ℝ) → ℝ := fun w ↦ (4 * Real.pi * w.snd) ^ (-n / 2)
  set b : WithLp 2 (E × ℝ) → ℝ := fun w ↦ -(4 * w.snd)⁻¹
  have hsnd_cd : ContDiff ℝ (⊤ : ℕ∞) (fun w : WithLp 2 (E × ℝ) ↦ w.snd) :=
    (WithLp.sndL 2 ℝ E ℝ).contDiff
  have ha_cd : ContDiffOn ℝ (⊤ : ℕ∞) a U :=
    (contDiffOn_const.mul hsnd_cd.contDiffOn).rpow_const_of_ne fun w hw ↦
      (mul_pos (mul_pos (by norm_num) Real.pi_pos) (show 0 < w.snd from hw)).ne'
  have hb_cd : ContDiffOn ℝ (⊤ : ℕ∞) b U :=
    ((contDiffOn_const.mul hsnd_cd.contDiffOn).inv fun w hw ↦
      (mul_pos (by norm_num) (show 0 < w.snd from hw)).ne').neg
  have hbd_unif {g : WithLp 2 (E × ℝ) → ℝ} (hg : ContDiffOn ℝ (⊤ : ℕ∞) g U) :
      ∃ M > 0, ∀ i ≤ k, ∀ z ∈ S, ‖iteratedFDeriv ℝ i g z‖ ≤ M := by
    have h1 (i : Fin (k + 1)) : ∃ M > 0, ∀ z ∈ S, ‖iteratedFDeriv ℝ (i : ℕ) g z‖ ≤ M := by
      have hc : ContinuousOn (fun z ↦ ‖iteratedFDeriv ℝ (i : ℕ) g z‖) S :=
        ((ContinuousOn.continuousOn_iteratedFDeriv hg hU_open (by simp)).mono hS_sub).norm
      obtain ⟨M, hM⟩ := hS_cpt.exists_bound_of_continuousOn hc
      exact ⟨max M 0 + 1, by positivity, fun z hz ↦ by
        have := hM z hz; rw [Real.norm_of_nonneg (norm_nonneg _)] at this
        linarith [le_max_left M 0]⟩
    choose f hf_pos hf_le using h1
    refine ⟨(∑ i : Fin (k + 1), f i) + 1, by
      have : 0 ≤ ∑ i : Fin (k + 1), f i := Finset.sum_nonneg fun i _ ↦ (hf_pos i).le
      linarith, fun i hi z hz ↦ ?_⟩
    have hsum : f ⟨i, Nat.lt_succ_of_le hi⟩ ≤ ∑ j : Fin (k + 1), f j :=
      Finset.single_le_sum (fun j _ ↦ (hf_pos j).le) (Finset.mem_univ _)
    linarith [hf_le ⟨i, Nat.lt_succ_of_le hi⟩ z hz]
  obtain ⟨Ma, hMa, ha_le⟩ := hbd_unif ha_cd
  obtain ⟨Mb, hMb, hb_le⟩ := hbd_unif hb_cd
  obtain ⟨d, C_ns, hC_ns, hns_le⟩ :=
    (Function.hasTemperateGrowth_norm_sq E).norm_iteratedFDeriv_le_uniform k
  have hfst_shift_le : ∀ (j : ℕ), j ≤ k → ∀ (z : WithLp 2 (E × ℝ)) (y : E),
      ‖iteratedFDeriv ℝ j (fun w : WithLp 2 (E × ℝ) ↦ ‖w.fst - y‖ ^ 2) z‖ ≤
        C_ns * (1 + ‖z.fst - y‖) ^ d := fun j hj z y ↦ by
    have hcd_v : ContDiff ℝ (⊤ : ℕ∞) (fun v : E ↦ ‖v - y‖ ^ 2) :=
      (Function.hasTemperateGrowth_norm_sq E).1.comp (contDiff_id.sub contDiff_const)
    have hcomp : (fun w : WithLp 2 (E × ℝ) ↦ ‖w.fst - y‖ ^ 2) =
        (fun v : E ↦ ‖v - y‖ ^ 2) ∘ (WithLp.fstL 2 ℝ E ℝ) := rfl
    rw [hcomp, ContinuousLinearMap.iteratedFDeriv_comp_right (WithLp.fstL 2 ℝ E ℝ) hcd_v z
      (by simp)]
    have hfst_op : ‖WithLp.fstL 2 ℝ E ℝ‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      fun w ↦ by simpa using WithLp.norm_fst_le (p := 2) (x := w)
    have hprod_le : ∏ _ : Fin j, ‖WithLp.fstL 2 ℝ E ℝ‖ ≤ 1 := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact pow_le_one₀ (norm_nonneg _) hfst_op
    have hnorm_comp : ‖(iteratedFDeriv ℝ j (fun v : E ↦ ‖v - y‖ ^ 2) z.fst).compContinuousLinearMap
        (fun _ ↦ WithLp.fstL 2 ℝ E ℝ)‖ ≤ ‖iteratedFDeriv ℝ j (fun v : E ↦ ‖v - y‖ ^ 2) z.fst‖ :=
      (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
        ((mul_le_mul_of_nonneg_left hprod_le (norm_nonneg _)).trans_eq (mul_one _))
    refine hnorm_comp.trans ?_
    have hshift : iteratedFDeriv ℝ j (fun v : E ↦ ‖v - y‖ ^ 2) z.fst =
        iteratedFDeriv ℝ j (fun v : E ↦ ‖v‖ ^ 2) (z.fst - y) := by
      have h1 := iteratedFDeriv_comp_add_right (𝕜 := ℝ) (n := j) (f := fun w : E ↦ ‖w‖ ^ 2)
        (-y) z.fst
      simpa [sub_eq_add_neg] using h1
    rw [hshift]; exact hns_le j hj (z.fst - y)
  set Cq : ℝ := (2 : ℝ) ^ k * Mb * C_ns
  have hq_le : ∀ (i : ℕ), i ≤ k → ∀ z ∈ S, ∀ y : E,
      ‖iteratedFDeriv ℝ i (fun w : WithLp 2 (E × ℝ) ↦ b w * ‖w.fst - y‖ ^ 2) z‖ ≤
        Cq * (1 + ‖z.fst - y‖) ^ d := fun i hi z hz y ↦ by
    have hcd_n : ContDiffOn ℝ (⊤ : ℕ∞) (fun w : WithLp 2 (E × ℝ) ↦ ‖w.fst - y‖ ^ 2) U :=
      (((Function.hasTemperateGrowth_norm_sq E).1.comp (contDiff_id.sub contDiff_const)).comp
        (WithLp.fstL 2 ℝ E ℝ).contDiff).contDiffOn
    have hmul := norm_iteratedFDerivWithin_mul_le hb_cd hcd_n hU_ud (hS_sub hz)
      (n := i) (by simp)
    simp_rw [iteratedFDerivWithin_of_isOpen _ hU_open (hS_sub hz)] at hmul
    refine hmul.trans ?_
    have hterm : ∀ j ∈ Finset.range (i + 1),
        (i.choose j : ℝ) * ‖iteratedFDeriv ℝ j b z‖ *
          ‖iteratedFDeriv ℝ (i - j) (fun w : WithLp 2 (E × ℝ) ↦ ‖w.fst - y‖ ^ 2) z‖ ≤
          (i.choose j : ℝ) * (Mb * (C_ns * (1 + ‖z.fst - y‖) ^ d)) := fun j hj ↦ by
      have hj_le : j ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (hb_le j (hj_le.trans hi) z hz)
        (hfst_shift_le (i - j) ((Nat.sub_le i j).trans hi) z y) (norm_nonneg _) hMb.le)
        (Nat.cast_nonneg _)
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]
    calc (2 : ℝ) ^ i * (Mb * (C_ns * (1 + ‖z.fst - y‖) ^ d))
      _ ≤ (2 : ℝ) ^ k * (Mb * (C_ns * (1 + ‖z.fst - y‖) ^ d)) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hi) (by positivity)
      _ = Cq * (1 + ‖z.fst - y‖) ^ d := by dsimp [Cq]; ring
  obtain ⟨C₁, hC₁, hexp_le⟩ := exists_exp_neg_div_eight_le_heatKernel x₀ ht₀
  set Cpol : ℝ := ((d * k).factorial : ℝ) * Real.exp (1 + 3 * t₀)
  set B : ℝ := (2 : ℝ) ^ k * Ma * (k.factorial : ℝ) * (1 + Cq) ^ k * Cpol * C₁
  refine ⟨B, by positivity, fun z hz y ↦ ?_⟩
  have hz_bds := hmem_bds z hz
  have hs_pos : 0 < z.snd := by linarith [hz_bds.2.1]
  set q : WithLp 2 (E × ℝ) → ℝ := fun w ↦ b w * ‖w.fst - y‖ ^ 2
  rw [show (fun w : WithLp 2 (E × ℝ) ↦
      (4 * Real.pi * w.snd) ^ (-n / 2) * Real.exp (-‖w.fst - y‖ ^ 2 / (4 * w.snd))) =
      fun w ↦ a w * (Real.exp ∘ q) w from funext fun w ↦ by
        simp only [a, q, b, Function.comp_apply]; congr 2; ring]
  have hq_cd : ContDiffOn ℝ (⊤ : ℕ∞) q U :=
    hb_cd.mul ((((Function.hasTemperateGrowth_norm_sq E).1.comp (contDiff_id.sub contDiff_const)
      ).comp (WithLp.fstL 2 ℝ E ℝ).contDiff).contDiffOn)
  have hexpq_cd : ContDiffOn ℝ (⊤ : ℕ∞) (Real.exp ∘ q) U :=
    (Real.contDiff_exp.of_le le_top).contDiffOn.comp hq_cd (mapsTo_univ _ _)
  have hcomp_bd : ∀ j ≤ k, ‖iteratedFDeriv ℝ j (Real.exp ∘ q) z‖ ≤
      (k.factorial : ℝ) * (1 + Cq) ^ k * (1 + ‖z.fst - y‖) ^ (d * k) * Real.exp (q z) := by
    intro j hj
    set D : ℝ := (1 + Cq) * (1 + ‖z.fst - y‖) ^ d
    have hD1 : 1 ≤ D := one_le_mul_of_one_le_of_one_le (by linarith [show 0 ≤ Cq by positivity])
      (one_le_pow₀ (by simp))
    have hiter_exp : ∀ i : ℕ, deriv^[i] Real.exp = Real.exp := fun i ↦ by
      induction i with
      | zero => rfl
      | succ i ih => rw [Function.iterate_succ_apply', ih]; exact Real.deriv_exp
    have hfb : ‖iteratedFDerivWithin ℝ j (Real.exp ∘ q) U z‖ ≤
        (j.factorial : ℝ) * Real.exp (q z) * D ^ j :=
      norm_iteratedFDerivWithin_comp_le (Real.contDiff_exp.of_le le_top).contDiffOn hq_cd
        (by simp) uniqueDiffOn_univ hU_ud (mapsTo_univ _ _) (hS_sub hz)
        (fun i _ ↦ by
          rw [iteratedFDerivWithin_univ, norm_iteratedFDeriv_eq_norm_iteratedDeriv,
            iteratedDeriv_eq_iterate, hiter_exp i, Real.norm_of_nonneg (Real.exp_pos _).le])
        (fun i hi1 hij ↦ by
          rw [iteratedFDerivWithin_of_isOpen i hU_open (hS_sub hz)]
          exact (hq_le i (hij.trans hj) z hz y).trans
            ((mul_le_mul_of_nonneg_right (by linarith) (by positivity) :
              Cq * (1 + ‖z.fst - y‖) ^ d ≤ D).trans (le_self_pow₀ hD1 (by omega))))
    rw [iteratedFDerivWithin_of_isOpen j hU_open (hS_sub hz)] at hfb
    refine hfb.trans ?_
    have hfac : (j.factorial : ℝ) ≤ (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_le hj
    have hDk : D ^ j ≤ D ^ k := pow_le_pow_right₀ hD1 hj
    have hDpow : D ^ k = (1 + Cq) ^ k * (1 + ‖z.fst - y‖) ^ (d * k) := by
      dsimp [D]; rw [mul_pow, ← pow_mul]
    calc (j.factorial : ℝ) * Real.exp (q z) * D ^ j
      _ ≤ (k.factorial : ℝ) * Real.exp (q z) * D ^ k := by gcongr
      _ = (k.factorial : ℝ) * (1 + Cq) ^ k * (1 + ‖z.fst - y‖) ^ (d * k) * Real.exp (q z) := by
          rw [hDpow]; ring
  have hleib := norm_iteratedFDerivWithin_mul_le ha_cd hexpq_cd hU_ud (hS_sub hz)
    (n := k) (by simp)
  simp_rw [iteratedFDerivWithin_of_isOpen _ hU_open (hS_sub hz)] at hleib
  have hsum_le : ∑ j ∈ Finset.range (k + 1),
      (k.choose j : ℝ) * ‖iteratedFDeriv ℝ j a z‖ *
        ‖iteratedFDeriv ℝ (k - j) (Real.exp ∘ q) z‖ ≤
      (2 : ℝ) ^ k * Ma * (k.factorial : ℝ) * (1 + Cq) ^ k *
        ((1 + ‖z.fst - y‖) ^ (d * k) * Real.exp (q z)) := by
    have hterm : ∀ j ∈ Finset.range (k + 1),
        (k.choose j : ℝ) * ‖iteratedFDeriv ℝ j a z‖ *
          ‖iteratedFDeriv ℝ (k - j) (Real.exp ∘ q) z‖ ≤
        (k.choose j : ℝ) * (Ma * ((k.factorial : ℝ) * (1 + Cq) ^ k *
          (1 + ‖z.fst - y‖) ^ (d * k) * Real.exp (q z))) := fun j hj ↦ by
      have hj_le : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (ha_le j hj_le z hz) (hcomp_bd (k - j) (Nat.sub_le k j))
          (norm_nonneg _) hMa.le) (Nat.cast_nonneg _)
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]
    ring_nf; exact le_rfl
  have hpol_abs : (1 + ‖z.fst - y‖) ^ (d * k) * Real.exp (q z) ≤
      Cpol * Real.exp (-‖z.fst - y‖ ^ 2 / (8 * z.snd)) := by
    set u : ℝ := ‖z.fst - y‖
    have hqz : q z = -u ^ 2 / (8 * z.snd) + -u ^ 2 / (8 * z.snd) := by
      dsimp [q, b, u]; field_simp; ring
    have hpow : (1 + u) ^ (d * k) ≤ ((d * k).factorial : ℝ) * Real.exp (1 + u) := by
      have h := Real.pow_div_factorial_le_exp (1 + u) (by positivity) (d * k)
      rw [div_le_iff₀ (by positivity)] at h
      linarith
    have hquad : 1 + u + -u ^ 2 / (8 * z.snd) ≤ 1 + 3 * t₀ := by
      have h1 : 1 + u + -u ^ 2 / (8 * z.snd) ≤ 1 + 2 * z.snd := by
        have hd : 1 + 2 * z.snd - (1 + u + -u ^ 2 / (8 * z.snd)) =
            (u - 4 * z.snd) ^ 2 / (8 * z.snd) := by field_simp; ring
        exact sub_nonneg.mp (hd ▸ div_nonneg (sq_nonneg _) (by positivity))
      linarith [hz_bds.2.2]
    rw [hqz, Real.exp_add]
    calc (1 + u) ^ (d * k) * (Real.exp (-u ^ 2 / (8 * z.snd)) * Real.exp (-u ^ 2 / (8 * z.snd)))
      _ = ((1 + u) ^ (d * k) * Real.exp (-u ^ 2 / (8 * z.snd))) *
            Real.exp (-u ^ 2 / (8 * z.snd)) := by ring
      _ ≤ Cpol * Real.exp (-u ^ 2 / (8 * z.snd)) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
          calc (1 + u) ^ (d * k) * Real.exp (-u ^ 2 / (8 * z.snd))
            _ ≤ ((d * k).factorial : ℝ) * Real.exp (1 + u) * Real.exp (-u ^ 2 / (8 * z.snd)) := by
                gcongr
            _ = ((d * k).factorial : ℝ) * Real.exp (1 + u + -u ^ 2 / (8 * z.snd)) := by
                rw [mul_assoc, ← Real.exp_add]
            _ ≤ Cpol := by dsimp [Cpol]; gcongr
  exact (hleib.trans (hsum_le.trans (mul_le_mul_of_nonneg_left
    (hpol_abs.trans (mul_le_mul_of_nonneg_left (hexp_le z.fst hz_bds.1 z.snd hz_bds.2 y)
      (by positivity))) (by positivity)))).trans_eq (by dsimp [B]; ring)

variable [MeasurableSpace E] [BorelSpace E]

/-- Any measurable function with at most linear growth `|f y| ≤ A + B * ‖y‖` is integrable against
every heat kernel `TauCeti.heatKernel t` (`t > 0`). -/
theorem integrable_heatKernel_mul_of_linearGrowth {f : E → ℝ}
    (hf_meas : AEStronglyMeasurable f volume) {A B : ℝ}
    (hgrow : ∀ y : E, |f y| ≤ A + B * ‖y‖) {t : ℝ} (ht : 0 < t) :
    Integrable (fun y : E ↦ TauCeti.heatKernel t y * f y) volume := by
  have hK : Integrable (fun y : E ↦ TauCeti.heatKernel t y) volume :=
    TauCeti.integrable_heatKernel ht
  have hK1 : Integrable (fun y : E ↦ ‖y‖ ^ (1 : ℝ) * TauCeti.heatKernel t y) volume :=
    TauCeti.integrable_norm_rpow_mul_heatKernel ht zero_le_one
  refine ((hK.const_mul (max A 0)).add (hK1.const_mul (max B 0))).mono'
    (((TauCeti.contDiff_heatKernel t (k := 0)).continuous).aestronglyMeasurable.mul hf_meas)
    (.of_forall fun y ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (TauCeti.heatKernel_pos ht y)]
  have h1 : |f y| ≤ max A 0 + max B 0 * ‖y‖ :=
    (hgrow y).trans (add_le_add (le_max_left _ _) (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (norm_nonneg y)))
  have hmul := mul_le_mul_of_nonneg_left h1 (TauCeti.heatKernel_pos ht y).le
  change TauCeti.heatKernel t y * |f y| ≤
    max A 0 * TauCeti.heatKernel t y + max B 0 * (‖y‖ ^ (1 : ℝ) * TauCeti.heatKernel t y)
  rw [Real.rpow_one]; linarith

/-- Local `C^m` smoothness of `z ↦ ∫ y, f y • F z y` against a Gaussian-integrable weight `f`. -/
private lemma contDiffOn_integral_smul_of_gaussian
    {U : Set (WithLp 2 (E × ℝ))} (hU : IsOpen U)
    {f : E → ℝ} {t₁ : ℝ} (ht₁ : 0 < t₁) (hf_meas : AEStronglyMeasurable f volume)
    (hf_abs : Integrable (fun y : E ↦ TauCeti.heatKernel t₁ y * |f y|) volume) :
    ∀ (m : ℕ) {G : Type u} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
      {F : WithLp 2 (E × ℝ) → E → G},
      (∀ y : E, ContDiffOn ℝ m (fun z ↦ F z y) U) →
      (∀ z ∈ U, ∀ k ≤ m,
        AEStronglyMeasurable (fun y : E ↦ iteratedFDeriv ℝ k (fun w ↦ F w y) z) volume) →
      (∀ k ≤ m, ∃ B > 0, ∀ z ∈ U, ∀ y : E,
        ‖iteratedFDeriv ℝ k (fun w ↦ F w y) z‖ ≤ B * TauCeti.heatKernel t₁ y) →
      ContDiffOn ℝ m (fun z ↦ ∫ y : E, f y • F z y) U
  | 0, G, _, _, _, F, hF_cd, hF_meas, hF_bd => by
      have hF0 (z : WithLp 2 (E × ℝ)) (hz : z ∈ U) :
          AEStronglyMeasurable (fun y ↦ F z y) volume := by
        let e := continuousMultilinearCurryFin0 ℝ (WithLp 2 (E × ℝ)) G
        have heq : (fun y ↦ F z y) = fun y ↦ e (iteratedFDeriv ℝ 0 (fun w ↦ F w y) z) := by
          ext y; simp [e, iteratedFDeriv_zero_apply]
        rw [heq]; exact e.continuous.comp_aestronglyMeasurable (hF_meas z hz 0 le_rfl)
      refine contDiffOn_zero.mpr fun z₀ hz₀ ↦ ContinuousAt.continuousWithinAt ?_
      obtain ⟨B, _, hB⟩ := hF_bd 0 le_rfl
      refine continuousAt_of_dominated (bound := fun y ↦ B * (TauCeti.heatKernel t₁ y * |f y|))
        (eventually_of_mem (hU.mem_nhds hz₀) fun z hz ↦ hf_meas.smul (hF0 z hz))
        (eventually_of_mem (hU.mem_nhds hz₀) fun z hz ↦ .of_forall fun y ↦ by
          have h0 := hB z hz y; rw [norm_iteratedFDeriv_zero] at h0
          rw [norm_smul, Real.norm_eq_abs]
          exact (mul_le_mul_of_nonneg_left h0 (abs_nonneg _)).trans_eq (by ring))
        (hf_abs.const_mul B)
        (.of_forall fun y ↦
          ((hF_cd y).continuousOn.continuousAt (hU.mem_nhds hz₀)).const_smul (f y))
  | m + 1, G, _, _, _, F, hF_cd, hF_meas, hF_bd => by
      set D : WithLp 2 (E × ℝ) → E → WithLp 2 (E × ℝ) →L[ℝ] G :=
        fun z y ↦ fderiv ℝ (fun w ↦ F w y) z
      have hF0 (z : WithLp 2 (E × ℝ)) (hz : z ∈ U) :
          AEStronglyMeasurable (fun y ↦ F z y) volume := by
        let e := continuousMultilinearCurryFin0 ℝ (WithLp 2 (E × ℝ)) G
        have heq : (fun y ↦ F z y) = fun y ↦ e (iteratedFDeriv ℝ 0 (fun w ↦ F w y) z) := by
          ext y; simp [e, iteratedFDeriv_zero_apply]
        rw [heq]; exact e.continuous.comp_aestronglyMeasurable (hF_meas z hz 0 (Nat.zero_le _))
      have hD_cd (y : E) : ContDiffOn ℝ m (fun z ↦ D z y) U := by
        have h1 : ContDiffOn ℝ ((m : WithTop ℕ∞) + 1) (fun z ↦ F z y) U := by exact_mod_cast hF_cd y
        exact h1.fderiv_of_isOpen hU le_rfl
      have hD_meas (z : WithLp 2 (E × ℝ)) (hz : z ∈ U) (k : ℕ) (hk : k ≤ m) :
          AEStronglyMeasurable (fun y : E ↦ iteratedFDeriv ℝ k (fun w ↦ D w y) z) volume := by
        let L := continuousMultilinearCurryRightEquiv' ℝ k (WithLp 2 (E × ℝ)) G
        have heq : (fun y : E ↦ iteratedFDeriv ℝ k (fun w ↦ D w y) z) =
            fun y : E ↦ L (iteratedFDeriv ℝ (k + 1) (fun w ↦ F w y) z) := by
          ext y; simp [L, D, iteratedFDeriv_succ_eq_comp_right]
        rw [heq]
        exact L.toContinuousLinearEquiv.continuous.comp_aestronglyMeasurable
          (hF_meas z hz (k + 1) (Nat.succ_le_succ hk))
      have hD0 (z : WithLp 2 (E × ℝ)) (hz : z ∈ U) :
          AEStronglyMeasurable (fun y ↦ D z y) volume := by
        let e := continuousMultilinearCurryFin0 ℝ (WithLp 2 (E × ℝ)) (WithLp 2 (E × ℝ) →L[ℝ] G)
        have heq : (fun y ↦ D z y) = fun y ↦ e (iteratedFDeriv ℝ 0 (fun w ↦ D w y) z) := by
          ext y; simp [e, iteratedFDeriv_zero_apply]
        rw [heq]; exact e.continuous.comp_aestronglyMeasurable (hD_meas z hz 0 (Nat.zero_le _))
      have hD_bd (k : ℕ) (hk : k ≤ m) : ∃ B > 0, ∀ z ∈ U, ∀ y : E,
          ‖iteratedFDeriv ℝ k (fun w ↦ D w y) z‖ ≤ B * TauCeti.heatKernel t₁ y := by
        obtain ⟨B, hB0, hB⟩ := hF_bd (k + 1) (Nat.succ_le_succ hk)
        exact ⟨B, hB0, fun z hz y ↦ (norm_iteratedFDeriv_fderiv (f := fun w ↦ F w y)).trans_le
          (hB z hz y)⟩
      have ih := contDiffOn_integral_smul_of_gaussian hU ht₁ hf_meas hf_abs m hD_cd hD_meas hD_bd
      obtain ⟨B₀, _, hB₀⟩ := hF_bd 0 (Nat.zero_le _)
      obtain ⟨B₁, _, hB₁⟩ := hF_bd 1 (Nat.succ_le_succ (Nat.zero_le _))
      have hhas (z₀ : WithLp 2 (E × ℝ)) (hz₀ : z₀ ∈ U) :
          HasFDerivAt (fun z ↦ ∫ y : E, f y • F z y) (∫ y : E, f y • D z₀ y) z₀ := by
        have hint0 : Integrable (fun y : E ↦ f y • F z₀ y) volume := by
          refine (hf_abs.const_mul B₀).mono' (hf_meas.smul (hF0 z₀ hz₀)) (.of_forall fun y ↦ ?_)
          have h0 := hB₀ z₀ hz₀ y; rw [norm_iteratedFDeriv_zero] at h0
          rw [norm_smul, Real.norm_eq_abs]
          exact (mul_le_mul_of_nonneg_left h0 (abs_nonneg _)).trans_eq (by ring)
        exact hasFDerivAt_integral_of_dominated_of_fderiv_le (hU.mem_nhds hz₀)
          (eventually_of_mem (hU.mem_nhds hz₀) fun z hz ↦ hf_meas.smul (hF0 z hz))
          hint0 (hf_meas.smul (hD0 z₀ hz₀))
          (.of_forall fun y z hz ↦ by
            have h1 := hB₁ z hz y; rw [norm_iteratedFDeriv_one] at h1
            rw [norm_smul, Real.norm_eq_abs]
            exact (mul_le_mul_of_nonneg_left h1 (abs_nonneg _)).trans_eq (by ring))
          (hf_abs.const_mul B₁)
          (.of_forall fun y z hz ↦
            ((((hF_cd y).contDiffAt (hU.mem_nhds hz)).differentiableAt
              (by simp)).hasFDerivAt).const_smul (f y))
      rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_fderiv_of_isOpen hU]
      exact ⟨fun z hz ↦ (hhas z hz).differentiableAt.differentiableWithinAt,
        by simp, ih.congr fun z hz ↦ (hhas z hz).fderiv⟩

/-- **Caloricity of Gaussian-integrable heat extensions**: if `f : E → ℝ` is `AEStronglyMeasurable`
and `y ↦ K_t(y) * f(y)` is integrable for every `t > 0`, then `heatExtension f` is caloric on
`E × (0, ∞)`. -/
theorem isCaloricOnUpperHalfSpace_heatExtension_of_gaussianTail {f : E → ℝ}
    (hf_meas : AEStronglyMeasurable f volume)
    (hf_gauss : ∀ {t : ℝ}, 0 < t → Integrable (fun y : E ↦ TauCeti.heatKernel t y * f y) volume) :
    IsCaloricOnUpperHalfSpace (heatExtension f) := by
  have hf_abs : ∀ {t : ℝ}, 0 < t → Integrable (fun y : E ↦ TauCeti.heatKernel t y * |f y|) volume :=
    fun {t} ht ↦ (hf_gauss ht).norm.congr (.of_forall fun y ↦ by
      change ‖TauCeti.heatKernel t y * f y‖ = TauCeti.heatKernel t y * |f y|
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (TauCeti.heatKernel_pos ht y)])
  -- Step 1: Joint `C²` smoothness on `upperHalfSpaceSet E`.
  have hcd2 : ContDiffOn ℝ 2 (toUpperHalfSpace (heatExtension f)) (upperHalfSpaceSet E) := by
    intro z₀ hz₀; apply ContDiffAt.contDiffWithinAt
    set x₀ : E := z₀.fst; set t₀ : ℝ := z₀.snd
    have ht₀ : 0 < t₀ := hz₀
    set r : ℝ := min (t₀ / 2) 1
    have hr : 0 < r := lt_min (half_pos ht₀) one_pos
    set U : Set (WithLp 2 (E × ℝ)) := ball z₀ r
    have hU_open : IsOpen U := isOpen_ball
    have hz₀U : z₀ ∈ U := mem_ball_self hr
    have hU_snd : ∀ z ∈ U, 0 < z.snd := fun z hz ↦ by
      have hz' : ‖z - z₀‖ < r := by rw [mem_ball, dist_eq_norm] at hz; exact hz
      have h1 : |z.snd - t₀| < r := by
        simpa [Real.norm_eq_abs] using (WithLp.norm_snd_le (p := 2) (x := z - z₀)).trans_lt hz'
      linarith [(abs_lt.mp h1).1, min_le_left (t₀ / 2) 1]
    set K_st : WithLp 2 (E × ℝ) → ℝ := fun w ↦
      (4 * Real.pi * w.snd) ^ (-(finrank ℝ E : ℝ) / 2) * Real.exp (-‖w.fst‖ ^ 2 / (4 * w.snd))
    have hK_st_cd : ContDiffOn ℝ (⊤ : ℕ∞) K_st (upperHalfSpaceSet E) := by
      have hfst : ContDiff ℝ (⊤ : ℕ∞) (fun w : WithLp 2 (E × ℝ) ↦ ‖w.fst‖ ^ 2) := by
        rw [show (fun w : WithLp 2 (E × ℝ) ↦ ‖w.fst‖ ^ 2) = fun w ↦ ⟪w.fst, w.fst⟫_ℝ from
          funext fun w ↦ (real_inner_self_eq_norm_sq _).symm]
        exact (WithLp.fstL 2 ℝ E ℝ).contDiff.inner ℝ (WithLp.fstL 2 ℝ E ℝ).contDiff
      have hsnd : ContDiff ℝ (⊤ : ℕ∞) (fun w : WithLp 2 (E × ℝ) ↦ w.snd) :=
        (WithLp.sndL 2 ℝ E ℝ).contDiff
      exact ((contDiffOn_const.mul hsnd.contDiffOn).rpow_const_of_ne fun w hw ↦
          (mul_pos (mul_pos (by norm_num) Real.pi_pos) (show 0 < w.snd from hw)).ne').mul
        ((hfst.contDiffOn.neg.div (contDiffOn_const.mul hsnd.contDiffOn) fun w hw ↦
          (mul_pos (by norm_num) (show 0 < w.snd from hw)).ne').exp)
    set F : WithLp 2 (E × ℝ) → E → ℝ := fun z y ↦ K_st (z - WithLp.toLp 2 (y, (0 : ℝ)))
    have hF_eq : ∀ z y, F z y =
        (4 * Real.pi * z.snd) ^ (-(finrank ℝ E : ℝ) / 2) *
          Real.exp (-‖z.fst - y‖ ^ 2 / (4 * z.snd)) := fun z y ↦ by simp [F, K_st]
    have hF_cd (y : E) : ContDiffOn ℝ (2 : ℕ) (fun z ↦ F z y) U :=
      (hK_st_cd.of_le (by simp)).comp (contDiff_id.sub contDiff_const).contDiffOn fun z hz ↦ by
        change 0 < (z - WithLp.toLp 2 (y, (0 : ℝ))).snd; simp [hU_snd z hz]
    have hF_meas (z : WithLp 2 (E × ℝ)) (hz : z ∈ U) (k : ℕ) (_ : k ≤ 2) :
        AEStronglyMeasurable (fun y : E ↦ iteratedFDeriv ℝ k (fun w ↦ F w y) z) volume := by
      have hshift (y : E) : iteratedFDeriv ℝ k (fun w ↦ F w y) z =
          iteratedFDeriv ℝ k K_st (z - WithLp.toLp 2 (y, (0 : ℝ))) := by
        rw [show (fun w ↦ F w y) = fun w ↦ K_st (w + -WithLp.toLp 2 (y, (0 : ℝ))) from
          funext fun w ↦ by simp [F, sub_eq_add_neg], iteratedFDeriv_comp_add_right,
          ← sub_eq_add_neg]
      simp_rw [hshift]
      have hmap : Continuous (fun y : E ↦ z - WithLp.toLp 2 (y, (0 : ℝ))) :=
        continuous_const.sub ((WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.continuous.comp
          (continuous_id.prodMk continuous_const))
      exact ((ContinuousOn.continuousOn_iteratedFDeriv hK_st_cd (isOpen_upperHalfSpaceSet E)
        (by simp)).comp_continuous hmap fun y ↦ by
          change 0 < (z - WithLp.toLp 2 (y, (0 : ℝ))).snd; simp [hU_snd z hz]).aestronglyMeasurable
    have hF_bd (k : ℕ) (_ : k ≤ 2) : ∃ B > 0, ∀ z ∈ U, ∀ y : E,
        ‖iteratedFDeriv ℝ k (fun w ↦ F w y) z‖ ≤ B * TauCeti.heatKernel (6 * t₀) y := by
      obtain ⟨B, hB0, hB⟩ := exists_norm_iteratedFDeriv_heatKernel_spacetime_le_gaussian x₀ ht₀ k
      refine ⟨B, hB0, fun z hz y ↦ ?_⟩
      rw [show (fun w ↦ F w y) = fun w : WithLp 2 (E × ℝ) ↦
          (4 * Real.pi * w.snd) ^ (-(finrank ℝ E : ℝ) / 2) *
            Real.exp (-‖w.fst - y‖ ^ 2 / (4 * w.snd)) from funext fun w ↦ hF_eq w y]
      have hz0 : WithLp.toLp 2 (x₀, t₀) = z₀ := rfl
      exact hB z (hz0 ▸ ball_subset_closedBall hz) y
    -- Lift `ℝ` into the universe of `E` via `ULift` so `G` shares universe with `E`.
    let eU : ℝ ≃ₗᵢ[ℝ] ULift.{_} ℝ :=
      { toFun := ULift.up, invFun := ULift.down, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl, norm_map' := fun _ ↦ rfl }
    have hcdU := contDiffOn_integral_smul_of_gaussian hU_open (by positivity : 0 < 6 * t₀)
      hf_meas (hf_abs (by positivity)) 2 (G := ULift ℝ) (F := fun z y ↦ eU (F z y))
      (fun y ↦ eU.toContinuousLinearMap.contDiff.comp_contDiffOn (hF_cd y))
      (fun z hz k hk ↦ by
        have hcomp (y : E) : iteratedFDeriv ℝ k (fun w ↦ eU (F w y)) z =
            eU.toContinuousLinearMap.compContinuousMultilinearMap
              (iteratedFDeriv ℝ k (fun w ↦ F w y) z) :=
          eU.toContinuousLinearMap.iteratedFDeriv_comp_left
            (((hF_cd y).contDiffAt (hU_open.mem_nhds hz)).of_le (by exact_mod_cast hk)) le_rfl
        simp_rw [hcomp]
        exact (eU.toContinuousLinearMap.compContinuousMultilinearMapL ℝ _ _ _).continuous
          |>.comp_aestronglyMeasurable (hF_meas z hz k hk))
      (fun k hk ↦ by
        obtain ⟨B, hB0, hB⟩ := hF_bd k hk
        refine ⟨B, hB0, fun z hz y ↦ ?_⟩
        rw [show (fun w ↦ eU (F w y)) = eU ∘ (fun w ↦ F w y) from rfl,
          eU.norm_iteratedFDeriv_comp_left]
        exact hB z hz y)
    have hcdU_R : ContDiffOn ℝ (2 : ℕ) (fun z ↦ ∫ y : E, f y • F z y) U := by
      have heq : (fun z ↦ ∫ y : E, f y • F z y) =
          fun z ↦ eU.symm (∫ y : E, f y • eU (F z y)) := by
        ext z
        by_cases hint : Integrable (fun y : E ↦ f y • F z y) volume
        · have h1 := eU.symm.toContinuousLinearMap.integral_comp_comm
            (eU.toContinuousLinearMap.integrable_comp hint)
          have h2 : (fun y : E ↦ eU.toContinuousLinearMap (f y • F z y)) =
              fun y ↦ f y • eU (F z y) := funext fun y ↦ map_smul eU (f y) (F z y)
          have h3 : (fun y : E ↦
              eU.symm.toContinuousLinearMap (eU.toContinuousLinearMap (f y • F z y))) =
              fun y ↦ f y • F z y := funext fun y ↦ eU.symm_apply_apply _
          rw [h2] at h1
          rw [h3] at h1
          exact h1
        · have hint' : ¬ Integrable (fun y : E ↦ f y • eU (F z y)) volume := fun h ↦
            hint (by
              have h1 := eU.symm.toContinuousLinearMap.integrable_comp h
              exact h1.congr (.of_forall fun y ↦ by
                change eU.symm (f y • eU (F z y)) = f y • F z y
                rw [map_smul, eU.symm_apply_apply]))
          rw [integral_undef hint, integral_undef hint', map_zero]
      rw [heq]; exact eU.symm.toContinuousLinearMap.contDiff.comp_contDiffOn hcdU
    refine (hcdU_R.contDiffAt (hU_open.mem_nhds hz₀U)).congr_of_eventuallyEq ?_
    filter_upwards [hU_open.mem_nhds hz₀U] with z hz
    simp only [toUpperHalfSpace_apply, heatExtension_def, smul_eq_mul]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    change TauCeti.heatKernel z.snd (z.fst - y) * f y = f y * F z y
    rw [hF_eq z y, TauCeti.heatKernel_apply, mul_comm]
  -- Step 2: Heat equation `∂_t (heatExtension f) = Δ_x (heatExtension f)` under the integral sign.
  refine ⟨hcd2, fun x {t} ht ↦ ?_⟩
  have hint_0 (z : E) {s : ℝ} (hs : s ∈ Icc (t / 2) (3 * t / 2)) (hz : z ∈ closedBall x 1) :
      Integrable (fun y : E ↦ TauCeti.heatKernel s (z - y) * f y) volume := by
    obtain ⟨B, _, hB⟩ := exists_norm_iteratedDeriv_iteratedFDeriv_heatKernel_le_gaussian 0 0 x ht
    refine ((hf_abs (by positivity : 0 < 6 * t)).const_mul B).mono'
      ((((TauCeti.contDiff_heatKernel s (k := 0)).continuous.comp
        (continuous_const.sub continuous_id)).aestronglyMeasurable).mul hf_meas)
      (.of_forall fun y ↦ ?_)
    have h0 := hB z hz s hs y
    simp only [iteratedDeriv_zero, norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h0
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_mul_of_nonneg_right h0 (abs_nonneg _)).trans_eq (by ring)
  have hhas1 (z : E) (hz : z ∈ ball x 1) :
      Integrable (fun y : E ↦ f y • fderiv ℝ (TauCeti.heatKernel t : E → ℝ) (z - y)) volume ∧
      HasFDerivAt (fun w : E ↦ heatExtension f w t)
        (∫ y : E, f y • fderiv ℝ (TauCeti.heatKernel t : E → ℝ) (z - y)) z := by
    obtain ⟨B, _, hB⟩ := exists_norm_iteratedDeriv_iteratedFDeriv_heatKernel_le_gaussian 0 1 x ht
    have hmeas1 (w : E) : AEStronglyMeasurable
        (fun y : E ↦ f y • fderiv ℝ (TauCeti.heatKernel t : E → ℝ) (w - y)) volume :=
      hf_meas.smul ((((TauCeti.contDiff_heatKernel t (k := 1)).continuous_fderiv one_ne_zero).comp
        (continuous_const.sub continuous_id)).aestronglyMeasurable)
    have hbd (y : E) (w : E) (hw : w ∈ ball x 1) :
        ‖f y • fderiv ℝ (TauCeti.heatKernel t : E → ℝ) (w - y)‖ ≤
          B * (TauCeti.heatKernel (6 * t) y * |f y|) := by
      have h1 := hB w (ball_subset_closedBall hw) t ⟨by linarith, by linarith⟩ y
      rw [iteratedDeriv_zero, norm_iteratedFDeriv_one] at h1
      rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_left h1 (abs_nonneg _)).trans_eq (by ring)
    refine ⟨((hf_abs (by positivity : 0 < 6 * t)).const_mul B).mono' (hmeas1 z)
      (.of_forall fun y ↦ hbd y z hz), ?_⟩
    exact hasFDerivAt_integral_of_dominated_of_fderiv_le
      (F := fun w y ↦ TauCeti.heatKernel t (w - y) * f y) (isOpen_ball.mem_nhds hz)
      (.of_forall fun w ↦ (((TauCeti.contDiff_heatKernel t (k := 0)).continuous.comp
        (continuous_const.sub continuous_id)).aestronglyMeasurable).mul hf_meas)
      (hint_0 z ⟨by linarith, by linarith⟩ (ball_subset_closedBall hz)) (hmeas1 z)
      (.of_forall hbd) ((hf_abs (by positivity : 0 < 6 * t)).const_mul B)
      (.of_forall fun y w _ ↦ by
        have hd : HasFDerivAt (fun u ↦ TauCeti.heatKernel t (u - y))
            (fderiv ℝ (TauCeti.heatKernel t : E → ℝ) (w - y)) w :=
          (((TauCeti.contDiff_heatKernel t (k := 1)).differentiable one_ne_zero (w - y)
            ).hasFDerivAt.comp w ((hasFDerivAt_id w).sub_const y)).congr_fderiv
            (by ext v; simp)
        simpa [mul_comm] using hd.mul_const (f y))
  have hhas2 :
      Integrable (fun y : E ↦ f y •
        fderiv ℝ (fderiv ℝ (TauCeti.heatKernel t : E → ℝ)) (x - y)) volume ∧
      HasFDerivAt (fderiv ℝ (fun w : E ↦ heatExtension f w t))
        (∫ y : E, f y • fderiv ℝ (fderiv ℝ (TauCeti.heatKernel t : E → ℝ)) (x - y)) x := by
    obtain ⟨B, _, hB⟩ := exists_norm_iteratedDeriv_iteratedFDeriv_heatKernel_le_gaussian 0 2 x ht
    have hmeas2 : AEStronglyMeasurable (fun y : E ↦ f y •
        fderiv ℝ (fderiv ℝ (TauCeti.heatKernel t : E → ℝ)) (x - y)) volume :=
      hf_meas.smul (((((TauCeti.contDiff_heatKernel t (k := 2)).fderiv_right (m := 1)
        (by norm_num)).continuous_fderiv one_ne_zero).comp
        (continuous_const.sub continuous_id)).aestronglyMeasurable)
    have hbd (y : E) (w : E) (hw : w ∈ ball x 1) :
        ‖f y • fderiv ℝ (fderiv ℝ (TauCeti.heatKernel t : E → ℝ)) (w - y)‖ ≤
          B * (TauCeti.heatKernel (6 * t) y * |f y|) := by
      have h2 := hB w (ball_subset_closedBall hw) t ⟨by linarith, by linarith⟩ y
      rw [iteratedDeriv_zero, ← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one] at h2
      rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_left h2 (abs_nonneg _)).trans_eq (by ring)
    have hint2 : Integrable (fun y : E ↦ f y •
        fderiv ℝ (fderiv ℝ (TauCeti.heatKernel t : E → ℝ)) (x - y)) volume :=
      ((hf_abs (by positivity : 0 < 6 * t)).const_mul B).mono' hmeas2
        (.of_forall fun y ↦ hbd y x (mem_ball_self one_pos))
    refine ⟨hint2, ?_⟩
    have hfd_ev : fderiv ℝ (fun w : E ↦ heatExtension f w t) =ᶠ[𝓝 x]
        fun z ↦ ∫ y : E, f y • fderiv ℝ (TauCeti.heatKernel t : E → ℝ) (z - y) :=
      Filter.eventually_of_mem (ball_mem_nhds x one_pos) fun z hz ↦ (hhas1 z hz).2.fderiv
    refine (hasFDerivAt_integral_of_dominated_of_fderiv_le
      (F := fun w y ↦ f y • fderiv ℝ (TauCeti.heatKernel t : E → ℝ) (w - y))
      (ball_mem_nhds x one_pos)
      (.of_forall fun w ↦ hf_meas.smul ((((TauCeti.contDiff_heatKernel t (k := 1)).continuous_fderiv
        one_ne_zero).comp (continuous_const.sub continuous_id)).aestronglyMeasurable))
      (hhas1 x (mem_ball_self one_pos)).1 hmeas2 (.of_forall hbd)
      ((hf_abs (by positivity : 0 < 6 * t)).const_mul B)
      (.of_forall fun y w _ ↦ by
        have hd : HasFDerivAt (fun u ↦ fderiv ℝ (TauCeti.heatKernel t : E → ℝ) (u - y))
            (fderiv ℝ (fderiv ℝ (TauCeti.heatKernel t : E → ℝ)) (w - y)) w :=
          (((((TauCeti.contDiff_heatKernel t (k := 2)).fderiv_right (m := 1)
            (by norm_num)).differentiable one_ne_zero (w - y)).hasFDerivAt).comp w
            ((hasFDerivAt_id w).sub_const y)).congr_fderiv (by ext v u'; simp)
        exact hd.const_smul (f y))).congr_of_eventuallyEq hfd_ev
  have hlap_eq : Δ (fun w : E ↦ heatExtension f w t) x =
      ∫ y : E, Δ (TauCeti.heatKernel t : E → ℝ) (x - y) * f y := by
    rw [TauCeti.laplacian_eq_traceL, hhas2.2.fderiv,
      ← ContinuousLinearMap.integral_comp_comm _ hhas2.1]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    change TauCeti.traceL (f y • fderiv ℝ (fderiv ℝ (TauCeti.heatKernel t : E → ℝ)) (x - y)) =
      Δ (TauCeti.heatKernel t : E → ℝ) (x - y) * f y
    rw [map_smul, smul_eq_mul, mul_comm, TauCeti.laplacian_eq_traceL]
  have htime : HasDerivAt (fun s : ℝ ↦ heatExtension f x s)
      (∫ y : E, Δ (TauCeti.heatKernel t : E → ℝ) (x - y) * f y) t := by
    obtain ⟨B, _, hB⟩ := exists_norm_iteratedDeriv_iteratedFDeriv_heatKernel_le_gaussian 1 0 x ht
    have hΔ_bd : ∀ y : E, ∀ s ∈ ball t (t / 2),
        ‖Δ (TauCeti.heatKernel s : E → ℝ) (x - y) * f y‖ ≤
          B * (TauCeti.heatKernel (6 * t) y * |f y|) := fun y s hs ↦ by
      rw [mem_ball, Real.dist_eq] at hs
      have hs_lo : t / 2 < s := by linarith [(abs_lt.mp hs).1]
      have hs_hi : s < 3 * t / 2 := by linarith [(abs_lt.mp hs).2]
      have h1 := hB x (mem_closedBall_self zero_le_one) s ⟨hs_lo.le, hs_hi.le⟩ y
      let e := continuousMultilinearCurryFin0 ℝ E ℝ
      have hiter1 : iteratedDeriv 1 (fun τ ↦ iteratedFDeriv ℝ 0 (TauCeti.heatKernel τ) (x - y)) s =
          e.symm (Δ (TauCeti.heatKernel s : E → ℝ) (x - y)) := by
        rw [iteratedDeriv_one]
        have heq : (fun τ ↦ iteratedFDeriv ℝ 0 (TauCeti.heatKernel τ) (x - y)) =
            (e.symm.toContinuousLinearMap : ℝ → (E [×0]→L[ℝ] ℝ)) ∘
              fun τ ↦ TauCeti.heatKernel τ (x - y) := by
          ext τ v; simp [e, iteratedFDeriv_zero_apply]
        rw [heq]
        exact (e.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s
          (TauCeti.hasDerivAt_heatKernel (by linarith) (x - y))).deriv
      have hnormΔ : |Δ (TauCeti.heatKernel s : E → ℝ) (x - y)| ≤
          B * TauCeti.heatKernel (6 * t) y := by
        rwa [hiter1, LinearIsometryEquiv.norm_map, Real.norm_eq_abs] at h1
      rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_mul_of_nonneg_right hnormΔ (abs_nonneg _)).trans_eq (by ring)
    have hΔ_cont : Continuous (fun y : E ↦ Δ (TauCeti.heatKernel t : E → ℝ) (x - y)) := by
      rw [show (fun y : E ↦ Δ (TauCeti.heatKernel t : E → ℝ) (x - y)) =
          fun y ↦ (‖x - y‖ ^ 2 / (4 * t ^ 2) - (finrank ℝ E : ℝ) / (2 * t)) *
            TauCeti.heatKernel t (x - y) from funext fun y ↦ TauCeti.laplacian_heatKernel t (x - y)]
      exact ((((continuous_const.sub continuous_id).norm.pow 2).div_const _).sub continuous_const
        ).mul ((TauCeti.contDiff_heatKernel t (k := 0)).continuous.comp
          (continuous_const.sub continuous_id))
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (ball_mem_nhds t (half_pos ht))
      (F := fun s y ↦ TauCeti.heatKernel s (x - y) * f y)
      (F' := fun s y ↦ Δ (TauCeti.heatKernel s : E → ℝ) (x - y) * f y)
      (eventually_of_mem (ball_mem_nhds t (half_pos ht)) fun s _ ↦
        (((TauCeti.contDiff_heatKernel s (k := 0)).continuous.comp
          (continuous_const.sub continuous_id)).aestronglyMeasurable).mul hf_meas)
      (hint_0 x ⟨by linarith, by linarith⟩ (mem_closedBall_self zero_le_one))
      (hΔ_cont.aestronglyMeasurable.mul hf_meas)
      (.of_forall hΔ_bd) ((hf_abs (by positivity : 0 < 6 * t)).const_mul B)
      (.of_forall fun y s hs ↦ by
        have hs0 : 0 < s := by rw [mem_ball, Real.dist_eq] at hs; linarith [(abs_lt.mp hs).1]
        exact (TauCeti.hasDerivAt_heatKernel hs0 (x - y)).mul_const (f y))).2
  rw [htime.deriv, hlap_eq]

end GaussianHeatExtension

/-! ### 2. Interior Spatial Gradient Bound, Time-Slice Lipschitz, and Shift Representation -/

section ShiftRepresentation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

@[simp] theorem spatialGradNormSq_timeShift (u : E → ℝ → ℝ) (δ : ℝ) (x : E) (t : ℝ) :
    spatialGradNormSq (fun y s ↦ u y (s + δ)) x t = spatialGradNormSq u x (t + δ) := rfl

variable [FiniteDimensional ℝ E]

private lemma isCaloricOnUpperHalfSpace_comp_add_left {u : E → ℝ → ℝ}
    (hu : IsCaloricOnUpperHalfSpace u) (a : E) :
    IsCaloricOnUpperHalfSpace (fun x t ↦ u (x + a) t) := by
  have heq : toUpperHalfSpace (fun x t ↦ u (x + a) t) =
      fun z ↦ toUpperHalfSpace u (z + WithLp.toLp 2 (a, (0 : ℝ))) := by
    ext z; simp [toUpperHalfSpace_apply]
  refine ⟨?_, fun x {t} ht ↦ ?_⟩
  · rw [heq]
    exact hu.1.comp (contDiff_id.add contDiff_const).contDiffOn fun z hz ↦
      show 0 < z.snd + 0 by linarith [show 0 < z.snd from hz]
  · rw [TauCeti.laplacian_comp_add_right (fun y ↦ u y t) a]; exact hu.2 (x + a) ht

/-- **Time-shifted caloric function**: for `δ > 0`, `fun x t ↦ u x (t + δ)` is caloric on
`E × (0, ∞)` whenever `u` is caloric on `E × (0, ∞)`. -/
theorem isCaloricOnUpperHalfSpace_timeShift {u : E → ℝ → ℝ} (hu : IsCaloricOnUpperHalfSpace u)
    {δ : ℝ} (hδ : 0 < δ) :
    IsCaloricOnUpperHalfSpace (fun x t ↦ u x (t + δ)) := by
  have heq : toUpperHalfSpace (fun x t ↦ u x (t + δ)) =
      fun z ↦ toUpperHalfSpace u (z + WithLp.toLp 2 ((0 : E), δ)) := by
    ext z; simp [toUpperHalfSpace_apply]
  refine ⟨?_, fun x {t} ht ↦ ?_⟩
  · rw [heq]
    exact hu.1.comp (contDiff_id.add contDiff_const).contDiffOn fun z hz ↦
      show 0 < z.snd + δ by linarith [show 0 < z.snd from hz]
  · rw [deriv_comp_add_const (fun s ↦ u x s) δ t]; exact hu.2 x (by linarith)

private lemma contDiff_spatial_slice_of_caloric {u : E → ℝ → ℝ}
    (hu : IsCaloricOnUpperHalfSpace u) {t : ℝ} (ht : 0 < t) :
    ContDiff ℝ 2 (fun y : E ↦ u y t) :=
  hu.1.comp_contDiff ((WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.contDiff.comp
    (contDiff_id.prodMk contDiff_const)) fun _ ↦ show 0 < t from ht

variable [MeasurableSpace E] [BorelSpace E]

/-- **Global spatial Lipschitz regularity of `T^{α, 2}` time slices**: for `u ∈ T^{α, 2}` and
`δ > 0`, the time slice `y ↦ u y δ` is globally Lipschitz on `E`. -/
theorem lipschitzWith_slice_of_memCaloricCarleson [Nontrivial E] {α : ℝ} {u : E → ℝ → ℝ}
    (hu : MemCaloricCarleson α u) {δ : ℝ} (hδ : 0 < δ) :
    ∃ K : ℝ≥0, LipschitzWith K (fun y : E ↦ u y δ) := by
  obtain ⟨C, _, hgrad⟩ := caloric_grad_interior_l2_bound (E := E) α
  set L : ℝ := Real.sqrt (C * δ ^ (α - 1) * (caloricCarlesonSeminorm α u).toReal ^ 2)
  refine ⟨L.toNNReal, lipschitzWith_of_nnNorm_fderiv_le
    ((contDiff_spatial_slice_of_caloric hu.1 hδ).differentiable (by norm_num)) fun y ↦ ?_⟩
  rw [← NNReal.coe_le_coe, coe_nnNorm]
  refine le_trans ?_ (Real.le_coe_toNNReal L)
  rw [← Real.sqrt_sq (norm_nonneg _)]
  exact Real.sqrt_le_sqrt (hgrad hu y hδ)

/-- Every time slice `y ↦ u y δ` (`δ > 0`) of `u ∈ T^{α, 2}` is integrable against every heat
kernel `TauCeti.heatKernel t` (`t > 0`). -/
theorem integrable_heatKernel_mul_slice_of_memCaloricCarleson [Nontrivial E] {α : ℝ}
    {u : E → ℝ → ℝ} (hu : MemCaloricCarleson α u) {δ t : ℝ} (hδ : 0 < δ) (ht : 0 < t) :
    Integrable (fun y : E ↦ TauCeti.heatKernel t y * u y δ) volume := by
  obtain ⟨K, hlip⟩ := lipschitzWith_slice_of_memCaloricCarleson hu hδ
  refine integrable_heatKernel_mul_of_linearGrowth hlip.continuous.aestronglyMeasurable
    (A := |u 0 δ|) (B := K) (fun y ↦ ?_) ht
  have h1 := hlip.dist_le_mul y 0
  rw [Real.dist_eq, dist_zero_right] at h1
  linarith [abs_sub_abs_le_abs_sub (u y δ) (u 0 δ)]

/-- **Parabolic shift representation** (`lem:uhc-caloric-interior`(ii)): for every
`u ∈ T^{α, 2}(E × (0, ∞))`, `δ > 0`, `t > 0`, and `x : E`,
`u x (t + δ) = heatExtension (fun y ↦ u y δ) x t`. -/
theorem heatExtension_timeShift_eq_of_memCaloricCarleson [Nontrivial E] {α : ℝ}
    {u : E → ℝ → ℝ} (hu : MemCaloricCarleson α u) {δ : ℝ} (hδ : 0 < δ)
    (x : E) {t : ℝ} (ht : 0 < t) :
    u x (t + δ) = heatExtension (fun y ↦ u y δ) x t := by
  set g : E → ℝ := fun y ↦ u y δ
  obtain ⟨K, hlip⟩ := lipschitzWith_slice_of_memCaloricCarleson hu hδ
  have hgc : Continuous g := hlip.continuous
  let e : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ E)) := (stdOrthonormalBasis ℝ E).repr
  set T : ℝ := t + 1
  set U₁ : ℝ → EuclideanSpace ℝ (Fin (finrank ℝ E)) → ℝ := fun s ξ ↦ u (e.symm ξ) (s + δ)
  set V₁ : ℝ → EuclideanSpace ℝ (Fin (finrank ℝ E)) → ℝ :=
    fun s ξ ↦ TauCeti.heatCauchyPotential g s (e.symm ξ)
  have hU₁_cont : ContinuousOn (Function.uncurry U₁) (Icc 0 T ×ˢ univ) := by
    have hmap : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin (finrank ℝ E)) ↦
        WithLp.toLp 2 (e.symm p.2, p.1 + δ)) :=
      (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.continuous.comp
        ((e.symm.continuous.comp continuous_snd).prodMk (continuous_fst.add continuous_const))
    exact hu.1.1.continuousOn.comp hmap.continuousOn fun p hp ↦
      show 0 < p.1 + δ by linarith [hp.1.1]
  have hV₁_cont : ContinuousOn (Function.uncurry V₁) (Icc 0 T ×ˢ univ) := by
    have hhold := TauCeti.holderWith_heatCauchyPotential hlip.holderWith hgc
    have hpar : Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin (finrank ℝ E)) ↦
        TauCeti.ParabolicSpaceTime.ofCoords (e.symm p.2) p.1) :=
      TauCeti.ParabolicSpaceTime.continuous_ofCoords.comp
        ((e.symm.continuous.comp continuous_snd).prodMk continuous_fst)
    exact ((hhold.continuous one_pos).comp hpar).continuousOn.congr fun p _ ↦ by
      simp [V₁, g, Function.uncurry, TauCeti.ParabolicSpaceTime.space_ofCoords,
        TauCeti.ParabolicSpaceTime.time_ofCoords]
  have hU₁_grow : TauCeti.PDE.HasTychonoffGrowthOn U₁ T := by
    rw [TauCeti.PDE.hasTychonoffGrowthOn_iff]
    obtain ⟨C, hC, hgrad⟩ := caloric_grad_interior_l2_bound (E := E) α
    have h0_cont : ContinuousOn (fun s : ℝ ↦ |u 0 (s + δ)|) (Icc 0 T) :=
      (hu.1.1.continuousOn.comp ((WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.continuous.comp
        (continuous_const.prodMk (continuous_id.add continuous_const))).continuousOn
        fun s hs ↦ show 0 < s + δ by linarith [hs.1]).abs
    obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn h0_cont
    set M0 : ℝ := max M₀ 0 + 1
    set W_s : ℝ := max (δ ^ (α - 1)) ((T + δ) ^ (α - 1))
    set L : ℝ := Real.sqrt (C * W_s * (caloricCarlesonSeminorm α u).toReal ^ 2)
    refine ⟨M0 + L, by positivity, 1, zero_le_one, fun {s} hs ξ ↦ ?_⟩
    have hsδ_pos : 0 < s + δ := by linarith [hs.1]
    have hpow_le : (s + δ) ^ (α - 1) ≤ W_s := by
      rcases le_or_gt 0 (α - 1) with hα | hα
      · exact (Real.rpow_le_rpow hsδ_pos.le (by linarith [hs.2]) hα).trans (le_max_right _ _)
      · exact (Real.rpow_le_rpow_of_nonpos hδ (by linarith [hs.1]) hα.le).trans (le_max_left _ _)
    have hlip_s : LipschitzWith L.toNNReal (fun y : E ↦ u y (s + δ)) := by
      refine lipschitzWith_of_nnNorm_fderiv_le
        ((contDiff_spatial_slice_of_caloric hu.1 hsδ_pos).differentiable (by norm_num)) fun y ↦ ?_
      rw [← NNReal.coe_le_coe, coe_nnNorm]
      refine le_trans ?_ (Real.le_coe_toNNReal L)
      rw [← Real.sqrt_sq (norm_nonneg _)]
      exact Real.sqrt_le_sqrt ((hgrad hu y hsδ_pos).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le hC.le) (sq_nonneg _)))
    have hdiff := hlip_s.dist_le_mul (e.symm ξ) 0
    rw [Real.dist_eq, dist_zero_right, LinearIsometryEquiv.norm_map,
      Real.coe_toNNReal L (Real.sqrt_nonneg _)] at hdiff
    have hu0 : |u 0 (s + δ)| ≤ M0 := by
      have := hM₀ s hs; rw [Real.norm_of_nonneg (abs_nonneg _)] at this
      linarith [le_max_left M₀ 0]
    have hlin : |U₁ s ξ| ≤ M0 + L * ‖ξ‖ := by
      dsimp only [U₁]; linarith [abs_sub_abs_le_abs_sub (u (e.symm ξ) (s + δ)) (u 0 (s + δ))]
    have h1le : (1 : ℝ) ≤ Real.exp (1 * ‖ξ‖ ^ 2) := by
      rw [one_mul]; exact Real.one_le_exp (sq_nonneg _)
    have hξle : ‖ξ‖ ≤ Real.exp (1 * ‖ξ‖ ^ 2) := by
      rw [one_mul]
      exact (show ‖ξ‖ ≤ ‖ξ‖ ^ 2 + 1 by nlinarith [sq_nonneg (‖ξ‖ - 1)]).trans
        (Real.add_one_le_exp (‖ξ‖ ^ 2))
    have hLnn : 0 ≤ L := Real.sqrt_nonneg _
    have hM0nn : 0 ≤ M0 := by dsimp [M0]; positivity
    nlinarith
  have hV₁_grow : TauCeti.PDE.HasTychonoffGrowthOn V₁ T := by
    rw [TauCeti.PDE.hasTychonoffGrowthOn_iff]
    have hhold := TauCeti.holderWith_heatCauchyPotential hlip.holderWith hgc
    set C_h : ℝ := ((K * (1 + TauCeti.heatKernelMoment E 1) : ℝ≥0) : ℝ)
    refine ⟨|g 0| + C_h * (1 + Real.sqrt T), by positivity, 1, zero_le_one, fun {s} hs ξ ↦ ?_⟩
    have hdist := hhold.dist_le (TauCeti.ParabolicSpaceTime.ofCoords (e.symm ξ) s)
      (TauCeti.ParabolicSpaceTime.ofCoords 0 0)
    rw [Real.dist_eq, TauCeti.ParabolicSpaceTime.dist_ofCoords,
      TauCeti.ParabolicSpaceTime.space_ofCoords, TauCeti.ParabolicSpaceTime.time_ofCoords,
      TauCeti.ParabolicSpaceTime.space_ofCoords, TauCeti.ParabolicSpaceTime.time_ofCoords,
      TauCeti.heatCauchyPotential_of_nonpos g le_rfl 0, dist_zero_right,
      LinearIsometryEquiv.norm_map, sub_zero, abs_of_nonneg hs.1, NNReal.coe_one,
      Real.rpow_one] at hdist
    have hsq : Real.sqrt s ≤ Real.sqrt T := Real.sqrt_le_sqrt hs.2
    have hval : |V₁ s ξ| ≤ |g 0| + C_h * (‖ξ‖ + Real.sqrt T) := by
      dsimp only [V₁, g]
      have htri := abs_sub_abs_le_abs_sub (TauCeti.heatCauchyPotential g s (e.symm ξ)) (g 0)
      have h1 : C_h * (‖ξ‖ + Real.sqrt s) ≤ C_h * (‖ξ‖ + Real.sqrt T) :=
        mul_le_mul_of_nonneg_left (by linarith) (NNReal.coe_nonneg _)
      dsimp only [g] at htri; dsimp only [C_h] at h1 ⊢; linarith
    have h1le : (1 : ℝ) ≤ Real.exp (1 * ‖ξ‖ ^ 2) := by
      rw [one_mul]; exact Real.one_le_exp (sq_nonneg _)
    have hξle : ‖ξ‖ ≤ Real.exp (1 * ‖ξ‖ ^ 2) := by
      rw [one_mul]
      exact (show ‖ξ‖ ≤ ‖ξ‖ ^ 2 + 1 by nlinarith [sq_nonneg (‖ξ‖ - 1)]).trans
        (Real.add_one_le_exp (‖ξ‖ ^ 2))
    have hCnn : 0 ≤ C_h := NNReal.coe_nonneg _
    have hTnn : 0 ≤ Real.sqrt T := Real.sqrt_nonneg T
    have h1 : |g 0| ≤ |g 0| * Real.exp (1 * ‖ξ‖ ^ 2) :=
      le_mul_of_one_le_right (abs_nonneg _) h1le
    have h2 : C_h * ‖ξ‖ ≤ C_h * Real.exp (1 * ‖ξ‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hξle hCnn
    have h3 : C_h * Real.sqrt T ≤ C_h * Real.sqrt T * Real.exp (1 * ‖ξ‖ ^ 2) :=
      le_mul_of_one_le_right (mul_nonneg hCnn hTnn) h1le
    calc |V₁ s ξ|
      _ ≤ |g 0| + C_h * ‖ξ‖ + C_h * Real.sqrt T := by linarith
      _ ≤ |g 0| * Real.exp (1 * ‖ξ‖ ^ 2) + C_h * Real.exp (1 * ‖ξ‖ ^ 2) +
            C_h * Real.sqrt T * Real.exp (1 * ‖ξ‖ ^ 2) := by linarith
      _ = (|g 0| + C_h * (1 + Real.sqrt T)) * Real.exp (1 * ‖ξ‖ ^ 2) := by ring
  have hV_cal : IsCaloricOnUpperHalfSpace (heatExtension g) :=
    isCaloricOnUpperHalfSpace_heatExtension_of_gaussianTail hgc.aestronglyMeasurable
      fun {_} hs ↦ integrable_heatKernel_mul_slice_of_memCaloricCarleson hu hδ hs
  have hV₁_eq_he (s : ℝ) (hs : 0 < s) (ξ : EuclideanSpace ℝ (Fin (finrank ℝ E))) :
      V₁ s ξ = heatExtension g (e.symm ξ) s := by
    dsimp only [V₁]
    rw [TauCeti.heatCauchyPotential_eq_convolution g hs (e.symm ξ), heatExtension_eq_convolution]
  have hU₁_cd : ∀ ⦃s⦄, s ∈ Ioo 0 T → ∀ ξ, ContDiffAt ℝ 2 (U₁ s) ξ := fun s hs ξ ↦
    ((contDiff_spatial_slice_of_caloric hu.1 (by linarith [hs.1])).comp
      e.symm.toContinuousLinearMap.contDiff).contDiffAt
  have hV₁_cd : ∀ ⦃s⦄, s ∈ Ioo 0 T → ∀ ξ, ContDiffAt ℝ 2 (V₁ s) ξ := fun s hs ξ ↦ by
    rw [show V₁ s = (fun y ↦ heatExtension g y s) ∘ e.symm from funext (hV₁_eq_he s hs.1)]
    exact ((contDiff_spatial_slice_of_caloric hV_cal hs.1).comp
      e.symm.toContinuousLinearMap.contDiff).contDiffAt
  have hU₁_diff : ∀ ⦃s⦄, s ∈ Ioo 0 T → ∀ ξ, DifferentiableAt ℝ (fun r ↦ U₁ r ξ) s := fun s hs ξ ↦ by
    have hcd := hu.1.1.contDiffAt ((isOpen_upperHalfSpaceSet E).mem_nhds
      (show WithLp.toLp 2 (e.symm ξ, s + δ) ∈ upperHalfSpaceSet E from by
        change 0 < s + δ; linarith [hs.1]))
    have hmap : DifferentiableAt ℝ (fun r : ℝ ↦ WithLp.toLp 2 (e.symm ξ, r + δ)) s :=
      ((WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.toContinuousLinearMap.differentiableAt.comp s
        ((differentiableAt_const (e.symm ξ)).prodMk (differentiableAt_id.add
          (differentiableAt_const δ))))
    exact show DifferentiableAt ℝ (toUpperHalfSpace u ∘ fun r ↦ WithLp.toLp 2 (e.symm ξ, r + δ)) s
      from (hcd.differentiableAt (by norm_num)).comp s hmap
  have hV₁_diff : ∀ ⦃s⦄, s ∈ Ioo 0 T → ∀ ξ, DifferentiableAt ℝ (fun r ↦ V₁ r ξ) s := fun s hs ξ ↦ by
    have hcd := hV_cal.1.contDiffAt ((isOpen_upperHalfSpaceSet E).mem_nhds
      (show WithLp.toLp 2 (e.symm ξ, s) ∈ upperHalfSpaceSet E from hs.1))
    have hmap : DifferentiableAt ℝ (fun r : ℝ ↦ WithLp.toLp 2 (e.symm ξ, r)) s :=
      ((WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).symm.toContinuousLinearMap.differentiableAt.comp s
        ((differentiableAt_const (e.symm ξ)).prodMk differentiableAt_id))
    have hd : DifferentiableAt ℝ (fun r ↦ heatExtension g (e.symm ξ) r) s :=
      show DifferentiableAt ℝ (toUpperHalfSpace (heatExtension g) ∘
        fun r ↦ WithLp.toLp 2 (e.symm ξ, r)) s from (hcd.differentiableAt (by norm_num)).comp s hmap
    exact hd.congr_of_eventuallyEq (Filter.eventually_of_mem (Ioi_mem_nhds hs.1) fun r hr ↦
      hV₁_eq_he r hr ξ)
  have hU₁_heat : ∀ ⦃s⦄, s ∈ Ioo 0 T → ∀ ξ, deriv (fun r ↦ U₁ r ξ) s = Δ (U₁ s) ξ := fun s hs ξ ↦ by
    dsimp only [U₁]
    rw [deriv_comp_add_const (fun r ↦ u (e.symm ξ) r) δ s, hu.1.2 (e.symm ξ) (by linarith [hs.1])]
    exact (congrFun (TauCeti.laplacian_comp_linearIsometryEquiv_right e.symm
      (fun y ↦ u y (s + δ))) ξ).symm
  have hV₁_heat : ∀ ⦃s⦄, s ∈ Ioo 0 T → ∀ ξ, deriv (fun r ↦ V₁ r ξ) s = Δ (V₁ s) ξ := fun s hs ξ ↦ by
    have hev : (fun r ↦ V₁ r ξ) =ᶠ[𝓝 s] fun r ↦ heatExtension g (e.symm ξ) r :=
      Filter.eventually_of_mem (Ioi_mem_nhds hs.1) fun r hr ↦ hV₁_eq_he r hr ξ
    rw [hev.deriv_eq, hV_cal.2 (e.symm ξ) hs.1,
      show V₁ s = (fun y ↦ heatExtension g y s) ∘ e.symm from funext (hV₁_eq_he s hs.1)]
    exact (congrFun (TauCeti.laplacian_comp_linearIsometryEquiv_right e.symm
      (fun y ↦ heatExtension g y s)) ξ).symm
  have hinit : ∀ ξ, U₁ 0 ξ = V₁ 0 ξ := fun ξ ↦ by simp [U₁, V₁, g]
  have heq := TauCeti.PDE.eq_of_deriv_eq_laplacian_of_hasTychonoffGrowthOn
    hU₁_cont hV₁_cont hU₁_grow hV₁_grow hU₁_cd hV₁_cd hU₁_diff hV₁_diff hU₁_heat hV₁_heat hinit
    (show t ∈ Icc 0 T from ⟨ht.le, by linarith⟩) (e x)
  simpa [U₁, V₁, hV₁_eq_he t ht (e x)] using heq

/-- **Parabolic shift stability on `T^{α, 2}`** (`lem:uhc-caloric-interior`(ii)): for `α < 1`,
there exists `C > 0` depending only on `E` and `α` such that for all `u ∈ T^{α, 2}` and `δ > 0`,
`caloricCarlesonSeminorm α (fun x t ↦ u x (t + δ))` is bounded by
`ENNReal.ofReal C * caloricCarlesonSeminorm α u`. -/
theorem caloricCarlesonSeminorm_timeShift_le [Nontrivial E] {α : ℝ} (hα : α < 1) :
    ∃ C > 0, ∀ {u : E → ℝ → ℝ}, MemCaloricCarleson α u → ∀ {δ : ℝ}, 0 < δ →
      caloricCarlesonSeminorm α (fun x t ↦ u x (t + δ)) ≤
        ENNReal.ofReal C * caloricCarlesonSeminorm α u := by
  set n : ℝ := (finrank ℝ E : ℝ)
  set ω : ℝ := volume.real (ball (0 : E) 1)
  have hω : 0 < ω := ENNReal.toReal_pos (measure_ball_pos volume (0 : E) one_pos).ne'
    measure_ball_lt_top.ne
  obtain ⟨C₁, hC₁, hgrad⟩ := caloric_grad_interior_l2_bound (E := E) α
  set Ksq : ℝ := max ((2 : ℝ) ^ (n + 2 * α)) (ω * C₁)
  have hKsq : 0 < Ksq := by positivity
  refine ⟨Real.sqrt Ksq, Real.sqrt_pos.mpr hKsq, fun {u} hu {δ} hδ ↦ ?_⟩
  have hsq : caloricCarlesonSeminorm α (fun x t ↦ u x (t + δ)) ^ 2 ≤
      ENNReal.ofReal Ksq * caloricCarlesonSeminorm α u ^ 2 := by
    rw [caloricCarlesonSeminorm_sq_le_iff]; intro x₀ r hr
    by_cases hδr : δ ≤ r ^ 2
    · have hshift (x : E) :
          ∫⁻ t in Ioo (0 : ℝ) (r ^ 2), ENNReal.ofReal (spatialGradNormSq u x (t + δ)) ≤
            ∫⁻ s in Ioo (0 : ℝ) ((2 * r) ^ 2), ENNReal.ofReal (spatialGradNormSq u x s) := by
        have hch := lintegral_add_right_eq_self (μ := (volume : Measure ℝ))
          (fun s ↦ (Ioo δ (r ^ 2 + δ)).indicator
            (fun τ ↦ ENNReal.ofReal (spatialGradNormSq u x τ)) s) δ
        rw [lintegral_indicator measurableSet_Ioo] at hch
        rw [← lintegral_indicator measurableSet_Ioo]
        have hcongr : ∫⁻ t : ℝ, (Ioo (0 : ℝ) (r ^ 2)).indicator
            (fun τ ↦ ENNReal.ofReal (spatialGradNormSq u x (τ + δ))) t =
            ∫⁻ t : ℝ, (Ioo δ (r ^ 2 + δ)).indicator
              (fun τ ↦ ENNReal.ofReal (spatialGradNormSq u x τ)) (t + δ) :=
          lintegral_congr fun t ↦ by
            by_cases ht : t ∈ Ioo (0 : ℝ) (r ^ 2)
            · have ht' : t + δ ∈ Ioo δ (r ^ 2 + δ) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
              simp [ht, ht']
            · have ht' : t + δ ∉ Ioo δ (r ^ 2 + δ) :=
                fun h ↦ ht ⟨by linarith [h.1], by linarith [h.2]⟩
              simp [ht, ht']
        rw [hcongr, hch]
        exact lintegral_mono_set (Ioo_subset_Ioo hδ.le (by nlinarith [sq_pos_of_pos hr]))
      have hbox : ENNReal.ofReal (r ^ (-(2 * α + n))) *
            ∫⁻ x in ball x₀ r, ∫⁻ t in Ioo (0 : ℝ) (r ^ 2),
              ENNReal.ofReal (spatialGradNormSq (fun y s ↦ u y (s + δ)) x t) ≤
          ENNReal.ofReal ((2 : ℝ) ^ (n + 2 * α)) *
            (ENNReal.ofReal ((2 * r) ^ (-(2 * α + n))) *
              ∫⁻ x in ball x₀ (2 * r), ∫⁻ s in Ioo (0 : ℝ) ((2 * r) ^ 2),
                ENNReal.ofReal (spatialGradNormSq u x s)) := by
        have hcoef : r ^ (-(2 * α + n)) =
            (2 : ℝ) ^ (n + 2 * α) * (2 * r) ^ (-(2 * α + n)) := by
          rw [Real.mul_rpow zero_le_two hr.le, ← mul_assoc, ← Real.rpow_add two_pos,
            show n + 2 * α + -(2 * α + n) = 0 by ring, Real.rpow_zero, one_mul]
        rw [hcoef, ENNReal.ofReal_mul (by positivity), mul_assoc]
        refine mul_le_mul_right (mul_le_mul_right ?_ _) _
        exact (setLIntegral_mono' measurableSet_ball fun x _ ↦ hshift x).trans
          (lintegral_mono_set (ball_subset_ball (by linarith)))
      exact hbox.trans (mul_le_mul (ENNReal.ofReal_le_ofReal (le_max_left _ _))
        (le_caloricCarlesonSeminorm_sq x₀ (by positivity : 0 < 2 * r)) zero_le zero_le)
    · have hδr' : r ^ 2 < δ := lt_of_not_ge hδr
      set S : ℝ := (caloricCarlesonSeminorm α u).toReal
      have hpt (x : E) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) (r ^ 2)) :
          spatialGradNormSq u x (t + δ) ≤ C₁ * δ ^ (α - 1) * S ^ 2 := by
        have h1 := hgrad hu x (by linarith [ht.1] : 0 < t + δ)
        have hpow : (t + δ) ^ (α - 1) ≤ δ ^ (α - 1) :=
          Real.rpow_le_rpow_of_nonpos hδ (by linarith [ht.1]) (by linarith)
        exact h1.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hpow hC₁.le) (sq_nonneg _))
      have hint_le : ∫⁻ x in ball x₀ r, ∫⁻ t in Ioo (0 : ℝ) (r ^ 2),
            ENNReal.ofReal (spatialGradNormSq (fun y s ↦ u y (s + δ)) x t) ≤
          ENNReal.ofReal (C₁ * δ ^ (α - 1) * S ^ 2) * volume (Ioo (0 : ℝ) (r ^ 2)) *
            volume (ball x₀ r) := by
        calc _ ≤ ∫⁻ _ in ball x₀ r, ∫⁻ _ in Ioo (0 : ℝ) (r ^ 2),
                  ENNReal.ofReal (C₁ * δ ^ (α - 1) * S ^ 2) :=
              setLIntegral_mono' measurableSet_ball fun x _ ↦
                setLIntegral_mono' measurableSet_Ioo fun t ht ↦
                  ENNReal.ofReal_le_ofReal (hpt x ht)
          _ = _ := by rw [setLIntegral_const, setLIntegral_const]
      have hvol_Ioo : volume (Ioo (0 : ℝ) (r ^ 2)) = ENNReal.ofReal (r ^ 2) := by
        rw [Real.volume_Ioo, sub_zero]
      have hvol_ball : volume (ball x₀ r) = ENNReal.ofReal (r ^ n * ω) := by
        rw [Measure.addHaar_ball_of_pos volume x₀ hr, ENNReal.ofReal_mul (by positivity),
          ← Real.rpow_natCast r,
          ← ENNReal.ofReal_toReal (measure_ball_lt_top (μ := volume) (x := (0 : E)) (r := 1)).ne,
          ← measureReal_def]
      have hδ_pow : (r ^ 2) ^ (1 - α) * δ ^ (α - 1) ≤ 1 := by
        have h1 : (r ^ 2) ^ (1 - α) ≤ δ ^ (1 - α) :=
          Real.rpow_le_rpow (sq_nonneg r) hδr'.le (by linarith)
        calc (r ^ 2) ^ (1 - α) * δ ^ (α - 1)
          _ ≤ δ ^ (1 - α) * δ ^ (α - 1) := mul_le_mul_of_nonneg_right h1 (by positivity)
          _ = 1 := by rw [← Real.rpow_add hδ, show 1 - α + (α - 1) = 0 by ring, Real.rpow_zero]
      have hreal : r ^ (-(2 * α + n)) * (C₁ * δ ^ (α - 1) * S ^ 2 * r ^ 2 * (r ^ n * ω)) ≤
          (ω * C₁) * S ^ 2 := by
        have hr_pow : r ^ (-(2 * α + n)) * r ^ 2 * r ^ n = (r ^ 2) ^ (1 - α) := by
          rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr.le, ← Real.rpow_add hr,
            ← Real.rpow_add hr]
          congr 1; push_cast; ring
        calc r ^ (-(2 * α + n)) * (C₁ * δ ^ (α - 1) * S ^ 2 * r ^ 2 * (r ^ n * ω))
          _ = (ω * C₁) * ((r ^ (-(2 * α + n)) * r ^ 2 * r ^ n) * δ ^ (α - 1)) * S ^ 2 := by ring
          _ = (ω * C₁) * ((r ^ 2) ^ (1 - α) * δ ^ (α - 1)) * S ^ 2 := by rw [hr_pow]
          _ ≤ (ω * C₁) * 1 * S ^ 2 := by gcongr
          _ = (ω * C₁) * S ^ 2 := by ring
      calc ENNReal.ofReal (r ^ (-(2 * α + n))) *
            ∫⁻ x in ball x₀ r, ∫⁻ t in Ioo (0 : ℝ) (r ^ 2),
              ENNReal.ofReal (spatialGradNormSq (fun y s ↦ u y (s + δ)) x t)
        _ ≤ ENNReal.ofReal (r ^ (-(2 * α + n))) *
              (ENNReal.ofReal (C₁ * δ ^ (α - 1) * S ^ 2) * ENNReal.ofReal (r ^ 2) *
                ENNReal.ofReal (r ^ n * ω)) := by
              rw [← hvol_Ioo, ← hvol_ball]; exact mul_le_mul_right hint_le _
        _ = ENNReal.ofReal (r ^ (-(2 * α + n)) *
              (C₁ * δ ^ (α - 1) * S ^ 2 * r ^ 2 * (r ^ n * ω))) := by
              rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
                ← ENNReal.ofReal_mul (by positivity)]
        _ ≤ ENNReal.ofReal (Ksq * S ^ 2) := ENNReal.ofReal_le_ofReal (hreal.trans
              (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)))
        _ = ENNReal.ofReal Ksq * caloricCarlesonSeminorm α u ^ 2 := by
              rw [ENNReal.ofReal_mul hKsq.le, ENNReal.ofReal_pow ENNReal.toReal_nonneg,
                ENNReal.ofReal_toReal hu.2.ne]
  have hr := ENNReal.rpow_le_rpow hsq (by positivity : (0 : ℝ) ≤ 1 / 2)
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
    ENNReal.ofReal_rpow_of_nonneg hKsq.le (by positivity), ← Real.sqrt_eq_rpow] at hr
  simpa [show ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1 by norm_num] using hr

/-- **Time-shift membership stability on `T^{α, 2}`**: for `α < 1`, `u ∈ T^{α, 2}` and `δ > 0`
imply `(x, t) ↦ u x (t + δ) ∈ T^{α, 2}`. -/
theorem memCaloricCarleson_timeShift [Nontrivial E] {α : ℝ} (hα : α < 1) {u : E → ℝ → ℝ}
    (hu : MemCaloricCarleson α u) {δ : ℝ} (hδ : 0 < δ) :
    MemCaloricCarleson α (fun x t ↦ u x (t + δ)) := by
  obtain ⟨C, _, hle⟩ := caloricCarlesonSeminorm_timeShift_le (E := E) hα
  exact ⟨isCaloricOnUpperHalfSpace_timeShift hu.1 hδ,
    (hle hu hδ).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hu.2)⟩

end ShiftRepresentation

end MeasureTheory
