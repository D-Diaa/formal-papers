/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import PaperLib.Analysis.PorousMedium.GrowingCauchy

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Topology.Bases
import Mathlib.Topology.MetricSpace.Sequences

/-!
# Spatial `C²` Interpolation and Equi-Lipschitz Compact Convergence

General Euclidean analysis lemmas under standard Lean axioms (`{propext, Classical.choice,
Quot.sound}`) supporting local `C²_x` passage to the limit for porous medium approximations:
1. Spatial `C²` interpolation: uniform `C⁰` convergence on a ball together with a uniform
   `C^{2, 1/2}` bound on second derivatives implies `C²` convergence at the center and a
   `C^{2, 1/2}` bound on the limit on the half-ball.
2. Equi-Lipschitz compactness: pointwise convergence + equi-Lipschitzness implies uniform
   convergence on compact sets, together with Cantor diagonal extraction on `ℝ^d × [0, η]`.

## References

- P. Bénilan, M. G. Crandall, M. Pierre, *Solutions of the porous medium equation in ℝ^N under
  optimal conditions on initial values*, Indiana Univ. Math. J. 33 (1984), no. 1, 51–87.
- O. A. Ladyženskaja, V. A. Solonnikov, N. N. Ural'ceva, *Linear and Quasi-linear Equations of
  Parabolic Type*, Transl. Math. Monogr. 23, AMS, 1968, Ch. IV–V.
-/

public section
noncomputable section

namespace PaperLib.PorousMedium

open Filter Metric Real Set Topology
open scoped ContDiff

/-! ### 1. Pure Spatial `C²` Interpolation and Uniform Derivative Limits -/

private lemma opNorm_clm_le_mul_of_basis {d : ℕ} {M : ℝ} (hM : 0 ≤ M)
    (L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
    (hL : ∀ i : Fin d, |L (EuclideanSpace.single i 1)| ≤ M) :
    ‖L‖ ≤ (d : ℝ) * M := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  have hv_sum : v = ∑ i : Fin d, v i • EuclideanSpace.single i (1 : ℝ) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  have hlin : L v = ∑ i : Fin d, v i * L (EuclideanSpace.single i 1) := by
    conv_lhs => rw [hv_sum]
    simp [map_sum, map_smul, smul_eq_mul]
  rw [hlin, Real.norm_eq_abs]
  calc |∑ i : Fin d, v i * L (EuclideanSpace.single i 1)|
      ≤ ∑ i : Fin d, |v i * L (EuclideanSpace.single i 1)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin d, (‖v‖ * M) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [abs_mul]
        exact mul_le_mul (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v i) (hL i)
          (abs_nonneg _) (norm_nonneg v)
    _ = (d : ℝ) * M * ‖v‖ := by simp [Finset.sum_const, nsmul_eq_mul]; ring

private lemma opNorm_bilin_le_mul_of_basis {d : ℕ} {M : ℝ} (hM : 0 ≤ M)
    (B : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
    (hB : ∀ i j : Fin d, |B (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)| ≤ M) :
    ‖B‖ ≤ (d : ℝ) ^ 2 * M := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦ ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  have hu_sum : u = ∑ i : Fin d, u i • EuclideanSpace.single i (1 : ℝ) := by
    ext k; simp [Finset.sum_apply, Pi.single_apply]
  have hv_sum : v = ∑ j : Fin d, v j • EuclideanSpace.single j (1 : ℝ) := by
    ext k; simp [Finset.sum_apply, Pi.single_apply]
  have hbil : B u v = ∑ i : Fin d, ∑ j : Fin d,
      u i * v j * B (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
    conv_lhs => rw [hu_sum]
    simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
      Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    conv_lhs => rw [hv_sum]
    simp only [map_sum, map_smul, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hbil, Real.norm_eq_abs]
  calc |∑ i : Fin d, ∑ j : Fin d,
          u i * v j * B (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)|
      ≤ ∑ i : Fin d, ∑ j : Fin d,
          |u i * v j * B (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)| :=
        (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ _i : Fin d, ∑ _j : Fin d, (‖u‖ * ‖v‖ * M) := by
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
        rw [abs_mul, abs_mul]
        have hui : |u i| ≤ ‖u‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le u i
        have hvj : |v j| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v j
        exact mul_le_mul (mul_le_mul hui hvj (abs_nonneg _) (norm_nonneg u)) (hB i j)
          (abs_nonneg _) (mul_nonneg (norm_nonneg u) (norm_nonneg v))
    _ = (d : ℝ) ^ 2 * M * ‖u‖ * ‖v‖ := by
        simp [Finset.sum_const, nsmul_eq_mul]; ring

private lemma norm_second_fderiv_le_of_sup_holder {d : ℕ} {x₀ : EuclideanSpace ℝ (Fin d)}
    {R δ L_H r : ℝ} (hδ : 0 ≤ δ) (hL : 0 ≤ L_H) (hr0 : 0 < r) (hrR : 16 * r ≤ R)
    {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hdiff : ∀ y ∈ Metric.ball x₀ R,
      DifferentiableAt ℝ g y ∧ DifferentiableAt ℝ (fderiv ℝ g) y)
    (hsup : ∀ y ∈ Metric.ball x₀ R, |g y| ≤ δ)
    (hhold : ∀ y ∈ Metric.ball x₀ R, ∀ z ∈ Metric.ball x₀ R,
      ‖fderiv ℝ (fderiv ℝ g) y - fderiv ℝ (fderiv ℝ g) z‖ ≤ L_H * (dist y z) ^ (1 / 2 : ℝ))
    {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ Metric.ball x₀ (3 * R / 4)) :
    ‖fderiv ℝ (fderiv ℝ g) y‖ ≤ (d : ℝ) ^ 2 * (L_H * (2 * r) ^ (1 / 2 : ℝ) + 4 * δ / r ^ 2) := by
  have hM_nn : 0 ≤ L_H * (2 * r) ^ (1 / 2 : ℝ) + 4 * δ / r ^ 2 := by positivity
  refine opNorm_bilin_le_mul_of_basis hM_nn (fderiv ℝ (fderiv ℝ g) y) fun m i ↦ ?_
  let ei : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i 1
  let em : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single m 1
  have hei : ‖ei‖ = 1 := by simp [ei, PiLp.norm_single]
  have hem : ‖em‖ = 1 := by simp [em, PiLp.norm_single]
  have hmem : ∀ s ∈ Set.Icc 0 r, ∀ t ∈ Set.Icc 0 r, y + s • ei + t • em ∈ Metric.ball x₀ R := by
    intro s hs t ht
    rw [Metric.mem_ball] at hy ⊢
    calc dist (y + s • ei + t • em) x₀
        ≤ dist (y + s • ei + t • em) (y + s • ei) + dist (y + s • ei) y + dist y x₀ := by
          linarith [dist_triangle (y + s • ei + t • em) (y + s • ei) x₀,
            dist_triangle (y + s • ei) y x₀]
      _ = ‖t • em‖ + ‖s • ei‖ + dist y x₀ := by simp [dist_eq_norm]
      _ = t + s + dist y x₀ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg ht.1, abs_of_nonneg hs.1, hem, hei, mul_one, mul_one]
      _ < R := by linarith [hs.2, ht.2]
  let φ : ℝ → ℝ := fun s ↦ g (y + s • ei + r • em) - g (y + s • ei)
  have hφ_deriv : ∀ s ∈ Set.Icc 0 r, HasDerivAt φ
      (fderiv ℝ g (y + s • ei + r • em) ei - fderiv ℝ g (y + s • ei) ei) s := fun s hs ↦ by
    have h1 : HasDerivAt (fun u : ℝ ↦ y + u • ei + r • em) ei s := by
      have := (((hasDerivAt_id s).smul_const ei).const_add y).add_const (r • em)
      simpa using this
    have h2 : HasDerivAt (fun u : ℝ ↦ y + u • ei) ei s := by
      simpa using ((hasDerivAt_id s).smul_const ei).const_add y
    have hd1 := (hdiff _ (hmem s hs r ⟨hr0.le, le_rfl⟩)).1.hasFDerivAt.comp_hasDerivAt s h1
    have hd2 :=
      (hdiff _ (by simpa using hmem s hs 0 ⟨le_rfl, hr0.le⟩)).1.hasFDerivAt.comp_hasDerivAt s h2
    exact hd1.sub hd2
  obtain ⟨s₀, hs₀, hφ_mvt⟩ := exists_hasDerivAt_eq_slope φ _ hr0
    (fun s hs ↦ (hφ_deriv s hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ hφ_deriv s ⟨hs.1.le, hs.2.le⟩)
  let ψ : ℝ → ℝ := fun t ↦ fderiv ℝ g (y + s₀ • ei + t • em) ei
  have hψ_deriv : ∀ t ∈ Set.Icc 0 r, HasDerivAt ψ
      (fderiv ℝ (fderiv ℝ g) (y + s₀ • ei + t • em) em ei) t := fun t ht ↦ by
    have hlin : HasDerivAt (fun u : ℝ ↦ y + s₀ • ei + u • em) em t := by
      simpa using ((hasDerivAt_id t).smul_const em).const_add (y + s₀ • ei)
    have hD2 := (hdiff _ (hmem s₀ ⟨hs₀.1.le, hs₀.2.le⟩ t ht)).2.hasFDerivAt.comp_hasDerivAt t hlin
    simpa [ψ] using hD2.clm_apply (hasDerivAt_const t ei)
  obtain ⟨t₀, ht₀, hψ_mvt⟩ := exists_hasDerivAt_eq_slope ψ _ hr0
    (fun t ht ↦ (hψ_deriv t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ hψ_deriv t ⟨ht.1.le, ht.2.le⟩)
  let z₀ : EuclideanSpace ℝ (Fin d) := y + s₀ • ei + t₀ • em
  have hz₀_mem : z₀ ∈ Metric.ball x₀ R := hmem s₀ ⟨hs₀.1.le, hs₀.2.le⟩ t₀ ⟨ht₀.1.le, ht₀.2.le⟩
  have hy_mem : y ∈ Metric.ball x₀ R := Metric.ball_subset_ball (by linarith) hy
  have hval_z₀ : |fderiv ℝ (fderiv ℝ g) z₀ em ei| ≤ 4 * δ / r ^ 2 := by
    have hψ_sub : ψ r - ψ 0 = (φ r - φ 0) / r := by
      simpa [ψ, sub_zero] using hφ_mvt
    have heq : fderiv ℝ (fderiv ℝ g) z₀ em ei = (φ r - φ 0) / r ^ 2 := by
      rw [hψ_mvt, sub_zero, hψ_sub, div_div, sq]
    rw [heq, abs_div, abs_of_pos (sq_pos_of_pos hr0)]
    refine div_le_div_of_nonneg_right ?_ (sq_nonneg r)
    have h1 := hsup _ (hmem r ⟨hr0.le, le_rfl⟩ r ⟨hr0.le, le_rfl⟩)
    have h2 := hsup _ (by simpa using hmem r ⟨hr0.le, le_rfl⟩ 0 ⟨le_rfl, hr0.le⟩)
    have h3 := hsup _ (by simpa using hmem 0 ⟨le_rfl, hr0.le⟩ r ⟨hr0.le, le_rfl⟩)
    have h4 := hsup _ (by simpa using hmem 0 ⟨le_rfl, hr0.le⟩ 0 ⟨le_rfl, hr0.le⟩)
    dsimp only [φ]
    have ha := abs_sub (g (y + r • ei + r • em) - g (y + r • ei))
      (g (y + 0 • ei + r • em) - g (y + 0 • ei))
    have hb := abs_sub (g (y + r • ei + r • em)) (g (y + r • ei))
    have hc := abs_sub (g (y + 0 • ei + r • em)) (g (y + 0 • ei))
    simp only [zero_smul, add_zero] at *
    linarith
  have hdist_yz₀ : dist y z₀ ≤ 2 * r := by
    rw [dist_comm, dist_eq_norm]
    have heq : z₀ - y = s₀ • ei + t₀ • em := by dsimp [z₀]; abel
    rw [heq]
    calc ‖s₀ • ei + t₀ • em‖ ≤ ‖s₀ • ei‖ + ‖t₀ • em‖ := norm_add_le _ _
      _ = s₀ + t₀ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_pos hs₀.1, abs_of_pos ht₀.1, hei, hem, mul_one, mul_one]
      _ ≤ 2 * r := by linarith [hs₀.2, ht₀.2]
  have hdiff_yz₀ : |fderiv ℝ (fderiv ℝ g) y em ei - fderiv ℝ (fderiv ℝ g) z₀ em ei| ≤
      L_H * (2 * r) ^ (1 / 2 : ℝ) := by
    calc |fderiv ℝ (fderiv ℝ g) y em ei - fderiv ℝ (fderiv ℝ g) z₀ em ei|
        = ‖((fderiv ℝ (fderiv ℝ g) y - fderiv ℝ (fderiv ℝ g) z₀) em) ei‖ := by
          rw [_root_.sub_apply, _root_.sub_apply, Real.norm_eq_abs]
      _ ≤ ‖fderiv ℝ (fderiv ℝ g) y - fderiv ℝ (fderiv ℝ g) z₀‖ * ‖em‖ * ‖ei‖ := by
          exact (ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _))
      _ ≤ L_H * (dist y z₀) ^ (1 / 2 : ℝ) := by
          rw [hem, hei, mul_one, mul_one]; exact hhold y hy_mem z₀ hz₀_mem
      _ ≤ L_H * (2 * r) ^ (1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg hdist_yz₀ (by norm_num)) hL
  have htri := abs_sub_le (fderiv ℝ (fderiv ℝ g) y em ei) (fderiv ℝ (fderiv ℝ g) z₀ em ei) 0
  simp only [sub_zero] at htri
  linarith

private lemma norm_fderiv_le_of_sup_and_snd {d : ℕ} {x₀ : EuclideanSpace ℝ (Fin d)}
    {R δ M₂ r : ℝ} (hδ : 0 ≤ δ) (hM₂ : 0 ≤ M₂) (hr0 : 0 < r) (hrR : 4 * r ≤ R)
    {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hdiff : ∀ y ∈ Metric.ball x₀ (3 * R / 4),
      DifferentiableAt ℝ g y ∧ DifferentiableAt ℝ (fderiv ℝ g) y)
    (hsup : ∀ y ∈ Metric.ball x₀ (3 * R / 4), |g y| ≤ δ)
    (hsnd : ∀ y ∈ Metric.ball x₀ (3 * R / 4), ‖fderiv ℝ (fderiv ℝ g) y‖ ≤ M₂)
    {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ Metric.ball x₀ (R / 2)) :
    ‖fderiv ℝ g y‖ ≤ (d : ℝ) * (2 * δ / r + M₂ * r) := by
  have hM_nn : 0 ≤ 2 * δ / r + M₂ * r := by positivity
  refine opNorm_clm_le_mul_of_basis hM_nn (fderiv ℝ g y) fun i ↦ ?_
  let ei : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i 1
  have hei : ‖ei‖ = 1 := by simp [ei, PiLp.norm_single]
  have hmem : ∀ s ∈ Set.Icc 0 r, y + s • ei ∈ Metric.ball x₀ (3 * R / 4) := fun s hs ↦ by
    rw [Metric.mem_ball] at hy ⊢
    calc dist (y + s • ei) x₀ ≤ dist (y + s • ei) y + dist y x₀ := dist_triangle _ _ _
      _ = s + dist y x₀ := by
          simp [dist_eq_norm, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1, hei]
      _ < 3 * R / 4 := by linarith [hs.2]
  have hφ_deriv : ∀ s ∈ Set.Icc 0 r, HasDerivAt (fun u : ℝ ↦ g (y + u • ei))
      (fderiv ℝ g (y + s • ei) ei) s := fun s hs ↦ by
    have hlin : HasDerivAt (fun u : ℝ ↦ y + u • ei) ei s := by
      simpa using ((hasDerivAt_id s).smul_const ei).const_add y
    exact (hdiff _ (hmem s hs)).1.hasFDerivAt.comp_hasDerivAt s hlin
  obtain ⟨s₁, hs₁, hmvt⟩ := exists_hasDerivAt_eq_slope (fun u : ℝ ↦ g (y + u • ei)) _ hr0
    (fun s hs ↦ (hφ_deriv s hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ hφ_deriv s ⟨hs.1.le, hs.2.le⟩)
  have hval_s₁ : |fderiv ℝ g (y + s₁ • ei) ei| ≤ 2 * δ / r := by
    rw [hmvt, sub_zero, abs_div, abs_of_pos hr0]
    refine div_le_div_of_nonneg_right ?_ hr0.le
    have h1 := hsup _ (hmem r ⟨hr0.le, le_rfl⟩)
    have h2 := hsup _ (by simpa using hmem 0 ⟨le_rfl, hr0.le⟩)
    have h3 := abs_sub (g (y + r • ei)) (g (y + 0 • ei))
    simp only [zero_smul, add_zero] at *
    linarith
  have hseg : ‖fderiv ℝ g (y + s₁ • ei) - fderiv ℝ g y‖ ≤ M₂ * r := by
    have h1 := Convex.norm_image_sub_le_of_norm_fderiv_le
      (f := fderiv ℝ g) (s := Metric.ball x₀ (3 * R / 4)) (C := M₂)
      (fun z hz ↦ (hdiff z hz).2) hsnd (convex_ball x₀ (3 * R / 4))
      (by simpa using hmem 0 ⟨le_rfl, hr0.le⟩) (hmem s₁ ⟨hs₁.1.le, hs₁.2.le⟩)
    have hdist : ‖(y + s₁ • ei) - y‖ ≤ r := by
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hs₁.1, hei, mul_one]
      exact hs₁.2.le
    exact h1.trans (mul_le_mul_of_nonneg_left hdist hM₂)
  have hdiff_s₁ : |fderiv ℝ g y ei - fderiv ℝ g (y + s₁ • ei) ei| ≤ M₂ * r := by
    rw [abs_sub_comm]
    calc |fderiv ℝ g (y + s₁ • ei) ei - fderiv ℝ g y ei|
        = ‖(fderiv ℝ g (y + s₁ • ei) - fderiv ℝ g y) ei‖ := by
          rw [_root_.sub_apply, Real.norm_eq_abs]
      _ ≤ ‖fderiv ℝ g (y + s₁ • ei) - fderiv ℝ g y‖ * ‖ei‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ M₂ * r := by rw [hei, mul_one]; exact hseg
  have htri := abs_sub_le (fderiv ℝ g y ei) (fderiv ℝ g (y + s₁ • ei) ei) 0
  simp only [sub_zero] at htri
  linarith

private lemma exists_tendstoUniformlyOn_of_uniformCauchyOn {ι α β : Type*}
    [NormedAddCommGroup β] [CompleteSpace β] {l : Filter ι} [NeBot l] {s : Set α}
    {F : ι → α → β}
    (hcauchy : ∀ ε > 0, ∀ᶠ p : ι × ι in l ×ˢ l, ∀ y ∈ s, ‖F p.1 y - F p.2 y‖ ≤ ε) :
    ∃ G : α → β, TendstoUniformlyOn F G l s := by
  have hpt : ∀ y ∈ s, ∃ v : β, Tendsto (fun k ↦ F k y) l (𝓝 v) := fun y hy ↦ by
    have hcy : Cauchy (l.map fun k ↦ F k y) := by
      rw [Metric.cauchy_iff]
      refine ⟨Filter.NeBot.map inferInstance _, fun ε hε ↦ ?_⟩
      obtain ⟨U, hU, V, hV, hUV⟩ := Filter.mem_prod_iff.mp (hcauchy (ε / 2) (half_pos hε))
      refine ⟨(fun k ↦ F k y) '' (U ∩ V),
        Filter.image_mem_map (Filter.inter_mem hU hV), ?_⟩
      rintro _ ⟨k₁, hk₁, rfl⟩ _ ⟨k₂, hk₂, rfl⟩
      rw [dist_eq_norm]
      exact (hUV (Set.mk_mem_prod hk₁.1 hk₂.2) y hy).trans_lt (half_lt_self hε)
    exact CompleteSpace.complete hcy
  classical
  let G : α → β := fun y ↦ if hy : y ∈ s then (hpt y hy).choose else 0
  have hG : ∀ y ∈ s, Tendsto (fun k ↦ F k y) l (𝓝 (G y)) := fun y hy ↦ by
    simpa [G, hy] using (hpt y hy).choose_spec
  refine ⟨G, Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ ?_⟩
  obtain ⟨U, hU, V, hV, hUV⟩ := Filter.mem_prod_iff.mp (hcauchy (ε / 2) (half_pos hε))
  refine Filter.mem_of_superset hU fun k hk y hy ↦ ?_
  rw [dist_comm, dist_eq_norm]
  have hlim : Tendsto (fun j ↦ ‖F k y - F j y‖) l (𝓝 ‖F k y - G y‖) :=
    ((tendsto_const_nhds.sub (hG y hy)).norm)
  have hle : ‖F k y - G y‖ ≤ ε / 2 :=
    le_of_tendsto hlim (Filter.mem_of_superset hV fun j hj ↦ hUV (Set.mk_mem_prod hk hj) y hy)
  exact hle.trans_lt (half_lt_self hε)

/-- **Pure Spatial `C²` Interpolation Lemma**: uniform convergence on `ball x₀ R` together with an
eventual uniform `C^{2, 1/2}` bound on `ball x₀ R` implies pointwise `C²` convergence at `x₀`,
twice differentiability of the limit `f` on `ball x₀ (R / 2)`, and the same `C_H`-`1/2`-Hölder
bound for `D² f` on `ball x₀ (R / 2)`. -/
theorem tendstoSpatialC2At_of_tendstoUniformlyOn_holderSndDeriv {d : ℕ} {ι : Type*}
    {l : Filter ι} [NeBot l] {x₀ : EuclideanSpace ℝ (Fin d)} {R C_H : ℝ}
    (hR : 0 < R) (hCH : 0 ≤ C_H)
    {fSeq : ι → EuclideanSpace ℝ (Fin d) → ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hunif : TendstoUniformlyOn fSeq f l (Metric.ball x₀ R))
    (hreg : ∀ᶠ k in l,
      (∀ y ∈ Metric.ball x₀ R,
        DifferentiableAt ℝ (fSeq k) y ∧ DifferentiableAt ℝ (fderiv ℝ (fSeq k)) y) ∧
      (∀ y ∈ Metric.ball x₀ R, ∀ z ∈ Metric.ball x₀ R,
        ‖fderiv ℝ (fderiv ℝ (fSeq k)) y - fderiv ℝ (fderiv ℝ (fSeq k)) z‖ ≤
          C_H * (dist y z) ^ (1 / 2 : ℝ))) :
    Tendsto (fun k ↦ fSeq k x₀) l (𝓝 (f x₀)) ∧
    (∀ i : Fin d, Tendsto (fun k ↦ _root_.PorousMedium.pDeriv i (fSeq k) x₀) l
      (𝓝 (_root_.PorousMedium.pDeriv i f x₀))) ∧
    (∀ i j : Fin d, Tendsto (fun k ↦ TauCeti.PDE.hessianMatrix (fSeq k) x₀ i j) l
      (𝓝 (TauCeti.PDE.hessianMatrix f x₀ i j))) ∧
    (∀ y ∈ Metric.ball x₀ (R / 2),
      DifferentiableAt ℝ f y ∧ DifferentiableAt ℝ (fderiv ℝ f) y) ∧
    (∀ y ∈ Metric.ball x₀ (R / 2), ∀ z ∈ Metric.ball x₀ (R / 2),
      ‖fderiv ℝ (fderiv ℝ f) y - fderiv ℝ (fderiv ℝ f) z‖ ≤ C_H * (dist y z) ^ (1 / 2 : ℝ)) := by
  have hunif_cauchy : ∀ δ > 0, ∀ᶠ p : ι × ι in l ×ˢ l,
      ∀ y ∈ Metric.ball x₀ R, |fSeq p.1 y - fSeq p.2 y| ≤ δ := fun δ hδ ↦ by
    have h1 := Metric.tendstoUniformlyOn_iff.mp hunif (δ / 2) (half_pos hδ)
    filter_upwards [h1.prod_mk h1] with p ⟨hp1, hp2⟩ y hy
    have hdist1 : |f y - fSeq p.1 y| < δ / 2 := by simpa [Real.dist_eq] using hp1 y hy
    have hdist2 : |f y - fSeq p.2 y| < δ / 2 := by simpa [Real.dist_eq] using hp2 y hy
    have htri := abs_sub_le (fSeq p.1 y) (f y) (fSeq p.2 y)
    rw [abs_sub_comm (fSeq p.1 y) (f y)] at htri
    linarith
  have hD2_cauchy : ∀ ε > 0, ∀ᶠ p : ι × ι in l ×ˢ l, ∀ y ∈ Metric.ball x₀ (3 * R / 4),
      ‖fderiv ℝ (fderiv ℝ (fSeq p.1)) y - fderiv ℝ (fderiv ℝ (fSeq p.2)) y‖ ≤ ε := fun ε hε ↦ by
    let D2 : ℝ := (d : ℝ) ^ 2 + 1
    have hD2_pos : 0 < D2 := by dsimp [D2]; positivity
    let r : ℝ := min (R / 16) ((ε / (2 * D2 * (2 * C_H + 1))) ^ 2 / 2)
    have hr0 : 0 < r := lt_min (by positivity) (by positivity)
    have hrR : 16 * r ≤ R := by
      linarith [min_le_left (R / 16) ((ε / (2 * D2 * (2 * C_H + 1))) ^ 2 / 2)]
    have hr_small : (d : ℝ) ^ 2 * (2 * C_H * (2 * r) ^ (1 / 2 : ℝ)) ≤ ε / 2 := by
      have h2r : 2 * r ≤ (ε / (2 * D2 * (2 * C_H + 1))) ^ 2 := by
        linarith [min_le_right (R / 16) ((ε / (2 * D2 * (2 * C_H + 1))) ^ 2 / 2)]
      have hsqrt : (2 * r) ^ (1 / 2 : ℝ) ≤ ε / (2 * D2 * (2 * C_H + 1)) := by
        rw [← Real.sqrt_eq_rpow]
        exact (Real.sqrt_le_sqrt h2r).trans (by rw [Real.sqrt_sq (by positivity)])
      calc (d : ℝ) ^ 2 * (2 * C_H * (2 * r) ^ (1 / 2 : ℝ))
          ≤ D2 * ((2 * C_H + 1) * (ε / (2 * D2 * (2 * C_H + 1)))) := by
            refine mul_le_mul (by dsimp [D2]; linarith)
              (mul_le_mul (by linarith) hsqrt (by positivity) (by positivity))
              (by positivity) hD2_pos.le
        _ = ε / 2 := by field_simp [hD2_pos.ne', (show (0 : ℝ) < 2 * C_H + 1 by positivity).ne']
    let δ : ℝ := ε * r ^ 2 / (8 * D2)
    have hδ0 : 0 < δ := by positivity
    filter_upwards [hreg.prod_mk hreg, hunif_cauchy δ hδ0] with p ⟨hp1, hp2⟩ hsup y hy
    let g : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ fSeq p.1 z - fSeq p.2 z
    have hdiff_g : ∀ z ∈ Metric.ball x₀ R,
        DifferentiableAt ℝ g z ∧ DifferentiableAt ℝ (fderiv ℝ g) z := fun z hz ↦ by
      have h1 := (hp1.1 z hz).1.sub (hp2.1 z hz).1
      have hfd_eq : fderiv ℝ g =ᶠ[𝓝 z] fun w ↦ fderiv ℝ (fSeq p.1) w - fderiv ℝ (fSeq p.2) w := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hz] with w hw
        exact fderiv_sub (hp1.1 w hw).1 (hp2.1 w hw).1
      exact ⟨h1, ((hp1.1 z hz).2.sub (hp2.1 z hz).2).congr_of_eventuallyEq hfd_eq⟩
    have hD2_g : ∀ z ∈ Metric.ball x₀ R,
        fderiv ℝ (fderiv ℝ g) z =
          fderiv ℝ (fderiv ℝ (fSeq p.1)) z - fderiv ℝ (fderiv ℝ (fSeq p.2)) z := fun z hz ↦ by
      have hfd_eq : fderiv ℝ g =ᶠ[𝓝 z] fun w ↦ fderiv ℝ (fSeq p.1) w - fderiv ℝ (fSeq p.2) w := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hz] with w hw
        exact fderiv_sub (hp1.1 w hw).1 (hp2.1 w hw).1
      rw [hfd_eq.fderiv_eq]
      exact ((hp1.1 z hz).2.hasFDerivAt.sub (hp2.1 z hz).2.hasFDerivAt).fderiv
    have hhold_g : ∀ z₁ ∈ Metric.ball x₀ R, ∀ z₂ ∈ Metric.ball x₀ R,
        ‖fderiv ℝ (fderiv ℝ g) z₁ - fderiv ℝ (fderiv ℝ g) z₂‖ ≤
          (2 * C_H) * (dist z₁ z₂) ^ (1 / 2 : ℝ) := fun z₁ hz₁ z₂ hz₂ ↦ by
      rw [hD2_g z₁ hz₁, hD2_g z₂ hz₂]
      have hre : (fderiv ℝ (fderiv ℝ (fSeq p.1)) z₁ - fderiv ℝ (fderiv ℝ (fSeq p.2)) z₁) -
          (fderiv ℝ (fderiv ℝ (fSeq p.1)) z₂ - fderiv ℝ (fderiv ℝ (fSeq p.2)) z₂) =
          (fderiv ℝ (fderiv ℝ (fSeq p.1)) z₁ - fderiv ℝ (fderiv ℝ (fSeq p.1)) z₂) -
          (fderiv ℝ (fderiv ℝ (fSeq p.2)) z₁ - fderiv ℝ (fderiv ℝ (fSeq p.2)) z₂) := by abel
      rw [hre]
      calc ‖(fderiv ℝ (fderiv ℝ (fSeq p.1)) z₁ - fderiv ℝ (fderiv ℝ (fSeq p.1)) z₂) -
              (fderiv ℝ (fderiv ℝ (fSeq p.2)) z₁ - fderiv ℝ (fderiv ℝ (fSeq p.2)) z₂)‖
          ≤ ‖fderiv ℝ (fderiv ℝ (fSeq p.1)) z₁ - fderiv ℝ (fderiv ℝ (fSeq p.1)) z₂‖ +
              ‖fderiv ℝ (fderiv ℝ (fSeq p.2)) z₁ - fderiv ℝ (fderiv ℝ (fSeq p.2)) z₂‖ :=
            norm_sub_le _ _
        _ ≤ C_H * (dist z₁ z₂) ^ (1 / 2 : ℝ) + C_H * (dist z₁ z₂) ^ (1 / 2 : ℝ) :=
            add_le_add (hp1.2 z₁ hz₁ z₂ hz₂) (hp2.2 z₁ hz₁ z₂ hz₂)
        _ = (2 * C_H) * (dist z₁ z₂) ^ (1 / 2 : ℝ) := by ring
    have hbd := norm_second_fderiv_le_of_sup_holder hδ0.le (by positivity) hr0 hrR hdiff_g hsup
      hhold_g hy
    rw [hD2_g y (Metric.ball_subset_ball (by linarith) hy)] at hbd
    have hterm2 : (d : ℝ) ^ 2 * (4 * δ / r ^ 2) ≤ ε / 2 := by
      have hle : (d : ℝ) ^ 2 ≤ D2 := by dsimp [D2]; linarith
      calc (d : ℝ) ^ 2 * (4 * δ / r ^ 2) ≤ D2 * (4 * δ / r ^ 2) :=
            mul_le_mul_of_nonneg_right hle (by positivity)
        _ = ε / 2 := by dsimp [δ]; field_simp [hD2_pos.ne', hr0.ne']; norm_num
    calc ‖fderiv ℝ (fderiv ℝ (fSeq p.1)) y - fderiv ℝ (fderiv ℝ (fSeq p.2)) y‖
        ≤ (d : ℝ) ^ 2 * (2 * C_H * (2 * r) ^ (1 / 2 : ℝ) + 4 * δ / r ^ 2) := hbd
      _ = (d : ℝ) ^ 2 * (2 * C_H * (2 * r) ^ (1 / 2 : ℝ)) + (d : ℝ) ^ 2 * (4 * δ / r ^ 2) := by
          ring
      _ ≤ ε / 2 + ε / 2 := add_le_add hr_small hterm2
      _ = ε := add_halves ε
  have hD1_cauchy : ∀ ε > 0, ∀ᶠ p : ι × ι in l ×ˢ l, ∀ y ∈ Metric.ball x₀ (R / 2),
      ‖fderiv ℝ (fSeq p.1) y - fderiv ℝ (fSeq p.2) y‖ ≤ ε := fun ε hε ↦ by
    let D1 : ℝ := (d : ℝ) + 1
    have hD1_pos : 0 < D1 := by dsimp [D1]; positivity
    let r : ℝ := R / 4
    have hr0 : 0 < r := by dsimp [r]; positivity
    have hrR : 4 * r ≤ R := by dsimp [r]; linarith
    let δ : ℝ := ε * r / (4 * D1)
    let M₂ : ℝ := ε / (2 * D1 * r)
    have hδ0 : 0 < δ := by positivity
    have hM₂0 : 0 < M₂ := by positivity
    filter_upwards [hreg.prod_mk hreg, hunif_cauchy δ hδ0, hD2_cauchy M₂ hM₂0]
      with p ⟨hp1, hp2⟩ hsup hsnd y hy
    let g : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ fSeq p.1 z - fSeq p.2 z
    have hdiff_g : ∀ z ∈ Metric.ball x₀ (3 * R / 4),
        DifferentiableAt ℝ g z ∧ DifferentiableAt ℝ (fderiv ℝ g) z := fun z hz ↦ by
      have hzR : z ∈ Metric.ball x₀ R := Metric.ball_subset_ball (by linarith) hz
      have hfd_eq : fderiv ℝ g =ᶠ[𝓝 z] fun w ↦ fderiv ℝ (fSeq p.1) w - fderiv ℝ (fSeq p.2) w := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hzR] with w hw
        exact fderiv_sub (hp1.1 w hw).1 (hp2.1 w hw).1
      exact ⟨(hp1.1 z hzR).1.sub (hp2.1 z hzR).1,
        ((hp1.1 z hzR).2.sub (hp2.1 z hzR).2).congr_of_eventuallyEq hfd_eq⟩
    have hsnd_g : ∀ z ∈ Metric.ball x₀ (3 * R / 4), ‖fderiv ℝ (fderiv ℝ g) z‖ ≤ M₂ := fun z hz ↦ by
      have hzR : z ∈ Metric.ball x₀ R := Metric.ball_subset_ball (by linarith) hz
      have hfd_eq : fderiv ℝ g =ᶠ[𝓝 z] fun w ↦ fderiv ℝ (fSeq p.1) w - fderiv ℝ (fSeq p.2) w := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hzR] with w hw
        exact fderiv_sub (hp1.1 w hw).1 (hp2.1 w hw).1
      rw [hfd_eq.fderiv_eq,
        show fderiv ℝ (fun w ↦ fderiv ℝ (fSeq p.1) w - fderiv ℝ (fSeq p.2) w) z =
          fderiv ℝ (fderiv ℝ (fSeq p.1)) z - fderiv ℝ (fderiv ℝ (fSeq p.2)) z from
          ((hp1.1 z hzR).2.hasFDerivAt.sub (hp2.1 z hzR).2.hasFDerivAt).fderiv]
      exact hsnd z hz
    have hbd := norm_fderiv_le_of_sup_and_snd hδ0.le hM₂0.le hr0 hrR hdiff_g
      (fun z hz ↦ hsup z (Metric.ball_subset_ball (by linarith) hz)) hsnd_g hy
    have hyR : y ∈ Metric.ball x₀ R := Metric.ball_subset_ball (by linarith) hy
    rw [show fderiv ℝ g y = fderiv ℝ (fSeq p.1) y - fderiv ℝ (fSeq p.2) y from
      ((hp1.1 y hyR).1.hasFDerivAt.sub (hp2.1 y hyR).1.hasFDerivAt).fderiv] at hbd
    have hle : (d : ℝ) ≤ D1 := by dsimp [D1]; linarith
    calc ‖fderiv ℝ (fSeq p.1) y - fderiv ℝ (fSeq p.2) y‖
        ≤ (d : ℝ) * (2 * δ / r + M₂ * r) := hbd
      _ ≤ D1 * (2 * δ / r + M₂ * r) := mul_le_mul_of_nonneg_right hle (by positivity)
      _ = ε := by dsimp [δ, M₂]; field_simp [hD1_pos.ne', hr0.ne']; ring
  obtain ⟨L₁, hL₁⟩ := exists_tendstoUniformlyOn_of_uniformCauchyOn
    (s := Metric.ball x₀ (R / 2)) (F := fun k y ↦ fderiv ℝ (fSeq k) y) hD1_cauchy
  obtain ⟨L₂, hL₂⟩ := exists_tendstoUniformlyOn_of_uniformCauchyOn
    (s := Metric.ball x₀ (R / 2)) (F := fun k y ↦ fderiv ℝ (fderiv ℝ (fSeq k)) y)
    (fun ε hε ↦ (hD2_cauchy ε hε).mono fun p hp y hy ↦
      hp y (Metric.ball_subset_ball (by linarith) hy))
  have hfd1 : ∀ y ∈ Metric.ball x₀ (R / 2), HasFDerivAt f (L₁ y) y := fun y hy ↦ by
    have hyR : y ∈ Metric.ball x₀ R := Metric.ball_subset_ball (by linarith) hy
    have hfilt : TendstoUniformlyOnFilter (fun k z ↦ fderiv ℝ (fSeq k) z) L₁ l (𝓝 y) := by
      simpa [Metric.isOpen_ball.nhdsWithin_eq hy] using
        tendstoLocallyUniformlyOn_iff_filter.mp hL₁.tendstoLocallyUniformlyOn y hy
    have hhas : ∀ᶠ p : ι × EuclideanSpace ℝ (Fin d) in l ×ˢ 𝓝 y,
        HasFDerivAt (fSeq p.1) (fderiv ℝ (fSeq p.1) p.2) p.2 := by
      filter_upwards [hreg.prod_mk (Metric.isOpen_ball.mem_nhds hyR)] with p ⟨hp1, hp2⟩
      exact (hp1.1 p.2 hp2).1.hasFDerivAt
    have hpt : ∀ᶠ z in 𝓝 y, Tendsto (fun k ↦ fSeq k z) l (𝓝 (f z)) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hyR] with z hz
      exact hunif.tendsto_at hz
    exact hasFDerivAt_of_tendstoUniformlyOnFilter hfilt hhas hpt
  have hfderiv_eq : ∀ y ∈ Metric.ball x₀ (R / 2), fderiv ℝ f y = L₁ y := fun y hy ↦
    (hfd1 y hy).fderiv
  have hfd2 : ∀ y ∈ Metric.ball x₀ (R / 2), HasFDerivAt (fderiv ℝ f) (L₂ y) y := fun y hy ↦ by
    have hyR : y ∈ Metric.ball x₀ R := Metric.ball_subset_ball (by linarith) hy
    have hfilt : TendstoUniformlyOnFilter
        (fun k z ↦ fderiv ℝ (fderiv ℝ (fSeq k)) z) L₂ l (𝓝 y) := by
      simpa [Metric.isOpen_ball.nhdsWithin_eq hy] using
        tendstoLocallyUniformlyOn_iff_filter.mp hL₂.tendstoLocallyUniformlyOn y hy
    have hhas : ∀ᶠ p : ι × EuclideanSpace ℝ (Fin d) in l ×ˢ 𝓝 y,
        HasFDerivAt (fderiv ℝ (fSeq p.1)) (fderiv ℝ (fderiv ℝ (fSeq p.1)) p.2) p.2 := by
      filter_upwards [hreg.prod_mk (Metric.isOpen_ball.mem_nhds hyR)] with p ⟨hp1, hp2⟩
      exact (hp1.1 p.2 hp2).2.hasFDerivAt
    have hpt : ∀ᶠ z in 𝓝 y, Tendsto (fun k ↦ fderiv ℝ (fSeq k) z) l (𝓝 (fderiv ℝ f z)) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hy] with z hz
      rw [hfderiv_eq z hz]; exact hL₁.tendsto_at hz
    exact hasFDerivAt_of_tendstoUniformlyOnFilter hfilt hhas hpt
  have hfderiv2_eq : ∀ y ∈ Metric.ball x₀ (R / 2), fderiv ℝ (fderiv ℝ f) y = L₂ y := fun y hy ↦
    (hfd2 y hy).fderiv
  have hx₀_half : x₀ ∈ Metric.ball x₀ (R / 2) := Metric.mem_ball_self (half_pos hR)
  refine ⟨hunif.tendsto_at (Metric.mem_ball_self hR), fun i ↦ ?_, fun i j ↦ ?_,
    fun y hy ↦ ⟨(hfd1 y hy).differentiableAt, (hfd2 y hy).differentiableAt⟩, fun y hy z hz ↦ ?_⟩
  · have h1 := hL₁.tendsto_at hx₀_half
    rw [← hfderiv_eq x₀ hx₀_half] at h1
    let ev : (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)
    have h1' : Tendsto (fun k ↦ ev (fderiv ℝ (fSeq k) x₀)) l (𝓝 (ev (fderiv ℝ f x₀))) :=
      ev.continuous.continuousAt.tendsto.comp h1
    simpa only [_root_.PorousMedium.pDeriv_def, ev, ContinuousLinearMap.apply_apply] using h1'
  · have h2 := hL₂.tendsto_at hx₀_half
    rw [← hfderiv2_eq x₀ hx₀_half] at h2
    let evi := ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
      (EuclideanSpace.single i (1 : ℝ))
    let evj : (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)
    have h2' : Tendsto (fun k ↦ evj (evi (fderiv ℝ (fderiv ℝ (fSeq k)) x₀))) l
        (𝓝 (evj (evi (fderiv ℝ (fderiv ℝ f) x₀)))) :=
      evj.continuous.continuousAt.tendsto.comp (evi.continuous.continuousAt.tendsto.comp h2)
    simpa only [TauCeti.PDE.hessianMatrix_apply, evj, evi, ContinuousLinearMap.apply_apply] using
      h2'
  · have hty := hL₂.tendsto_at hy
    have htz := hL₂.tendsto_at hz
    rw [← hfderiv2_eq y hy] at hty
    rw [← hfderiv2_eq z hz] at htz
    have hlim : Tendsto (fun k ↦ ‖fderiv ℝ (fderiv ℝ (fSeq k)) y - fderiv ℝ (fderiv ℝ (fSeq k)) z‖)
        l (𝓝 ‖fderiv ℝ (fderiv ℝ f) y - fderiv ℝ (fderiv ℝ f) z‖) :=
      (hty.sub htz).norm
    exact le_of_tendsto hlim (hreg.mono fun k hk ↦
      hk.2 y (Metric.ball_subset_ball (by linarith) hy)
        z (Metric.ball_subset_ball (by linarith) hz))

/-! ### 2. Equi-Lipschitz Compact Convergence and Diagonal Extraction -/

theorem tendstoUniformlyOn_of_pointwise_of_equiLipschitz {ι X : Type*} [PseudoMetricSpace X]
    {l : Filter ι} [NeBot l] {K : Set X} (hK : IsCompact K) {L : ℝ} (hL : 0 ≤ L)
    {F : ι → X → ℝ} {G : X → ℝ}
    (hlip : ∀ᶠ k in l, ∀ p ∈ K, ∀ q ∈ K, |F k p - F k q| ≤ L * dist p q)
    (hpt : ∀ p ∈ K, Tendsto (fun k ↦ F k p) l (𝓝 (G p))) :
    TendstoUniformlyOn F G l K ∧ ∀ p ∈ K, ∀ q ∈ K, |G p - G q| ≤ L * dist p q := by
  have hGlip : ∀ p ∈ K, ∀ q ∈ K, |G p - G q| ≤ L * dist p q := fun p hp q hq ↦
    le_of_tendsto (((hpt p hp).sub (hpt q hq)).abs) (hlip.mono fun k hk ↦ hk p hp q hq)
  refine ⟨Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ ?_, hGlip⟩
  let δ : ℝ := ε / (4 * (L + 1))
  have hδ : 0 < δ := by positivity
  obtain ⟨S, hSK, hSfin, hScov⟩ := hK.elim_finite_subcover_image
    (fun p (_ : p ∈ K) ↦ Metric.isOpen_ball (x := p) (ε := δ))
    (fun p hp ↦ Set.mem_biUnion hp (Metric.mem_ball_self hδ))
  have hSpt : ∀ᶠ k in l, ∀ q ∈ S, |G q - F k q| < ε / 3 := by
    have h1 : ∀ q ∈ S, ∀ᶠ k in l, |G q - F k q| < ε / 3 := fun q hq ↦ by
      have ht := Metric.tendsto_nhds.mp (hpt q (hSK hq)) (ε / 3) (by positivity)
      exact ht.mono fun k hk ↦ by simpa [Real.dist_eq, abs_sub_comm] using hk
    exact hSfin.eventually_all.mpr h1
  filter_upwards [hlip, hSpt] with k hk_lip hk_pt p hp
  obtain ⟨q, hqS, hpq⟩ := Set.mem_iUnion₂.mp (hScov hp)
  have hqK : q ∈ K := hSK hqS
  have hdist : dist p q < δ := Metric.mem_ball.mp hpq
  have h1 : |G p - G q| ≤ L * δ :=
    (hGlip p hp q hqK).trans (mul_le_mul_of_nonneg_left hdist.le hL)
  have h2 : |G q - F k q| < ε / 3 := hk_pt q hqS
  have h3 : |F k q - F k p| ≤ L * δ := by
    rw [abs_sub_comm]
    exact (hk_lip p hp q hqK).trans (mul_le_mul_of_nonneg_left hdist.le hL)
  have hLδ : L * δ ≤ ε / 4 := by
    dsimp [δ]
    have hL1 : 0 < L + 1 := by linarith
    have hle : L / (L + 1) ≤ 1 := (div_le_one hL1).mpr (by linarith)
    calc L * (ε / (4 * (L + 1))) = (L / (L + 1)) * (ε / 4) := by field_simp [hL1.ne']
      _ ≤ 1 * (ε / 4) := mul_le_mul_of_nonneg_right hle (by positivity)
      _ = ε / 4 := one_mul _
  rw [Real.dist_eq]
  have htri1 := abs_sub_le (G p) (G q) (F k p)
  have htri2 := abs_sub_le (G q) (F k q) (F k p)
  linarith

theorem exists_subseq_tendstoUniformlyOn_compact {d : ℕ} {η : ℝ} (hη0 : 0 < η)
    {F : ℕ → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hbdd : ∀ R > 0, ∃ M L : ℝ, 0 ≤ M ∧ 0 ≤ L ∧ ∀ k : ℕ,
      (∀ x ∈ Metric.closedBall 0 R, ∀ t ∈ Set.Icc 0 η, |F k x t| ≤ M) ∧
      (∀ x₁ ∈ Metric.closedBall 0 R, ∀ t₁ ∈ Set.Icc 0 η,
       ∀ x₂ ∈ Metric.closedBall 0 R, ∀ t₂ ∈ Set.Icc 0 η,
        |F k x₁ t₁ - F k x₂ t₂| ≤ L * (dist x₁ x₂ + |t₁ - t₂|))) :
    ∃ (ψ : ℕ → ℕ) (G : EuclideanSpace ℝ (Fin d) → ℝ → ℝ),
      StrictMono ψ ∧
      ContinuousOn (Function.uncurry G) (Set.univ ×ˢ Set.Icc 0 η) ∧
      (∀ R > 0, TendstoUniformlyOn (fun k (p : EuclideanSpace ℝ (Fin d) × ℝ) ↦ F (ψ k) p.1 p.2)
        (Function.uncurry G) atTop (Metric.closedBall 0 R ×ˢ Set.Icc 0 η)) := by
  let S := {p : EuclideanSpace ℝ (Fin d) × ℝ // p.2 ∈ Set.Icc (0 : ℝ) η}
  have _ : Nonempty S := ⟨⟨(0, 0), left_mem_Icc.mpr hη0.le⟩⟩
  obtain ⟨q, hq_dense⟩ := TopologicalSpace.exists_dense_seq S
  have hstep : ∀ (m : ℕ) (φ : ℕ → ℕ), StrictMono φ →
      ∃ τ : ℕ → ℕ, StrictMono τ ∧
        ∃ a : ℝ, Tendsto (fun k ↦ F (φ (τ k)) (q m).1.1 (q m).1.2) atTop (𝓝 a) := by
    intro m φ _
    let R : ℝ := ‖(q m).1.1‖ + 1
    obtain ⟨M, _, hM, _, hML⟩ := hbdd R (by positivity)
    have hmem : ∀ k : ℕ, F (φ k) (q m).1.1 (q m).1.2 ∈ Metric.closedBall (0 : ℝ) M := fun k ↦ by
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
      exact (hML (φ k)).1 _ (by rw [Metric.mem_closedBall, dist_zero_right]; dsimp [R]; linarith)
        _ (q m).2
    obtain ⟨a, _, τ, hτ, hlim⟩ := tendsto_subseq_of_bounded Metric.isBounded_closedBall hmem
    exact ⟨τ, hτ, a, hlim⟩
  let build : ℕ → {φ : ℕ → ℕ // StrictMono φ} :=
    Nat.rec ⟨id, strictMono_id⟩ fun m prev ↦
      ⟨prev.1 ∘ (hstep m prev.1 prev.2).choose,
        prev.2.comp (hstep m prev.1 prev.2).choose_spec.1⟩
  have hbuild_conv : ∀ m : ℕ, ∃ a : ℝ,
      Tendsto (fun k ↦ F ((build (m + 1)).1 k) (q m).1.1 (q m).1.2) atTop (𝓝 a) := fun m ↦
    (hstep m (build m).1 (build m).2).choose_spec.2
  have hbuild_sub : ∀ m₁ m₂ : ℕ, m₁ ≤ m₂ → ∃ σ : ℕ → ℕ, StrictMono σ ∧
      (build m₂).1 = (build m₁).1 ∘ σ := by
    intro m₁ m₂ hle
    induction hle with
    | refl => exact ⟨id, strictMono_id, rfl⟩
    | @step m _ ih =>
      obtain ⟨σ, hσ, hEq⟩ := ih
      let τ := (hstep m (build m).1 (build m).2).choose
      have hτ : StrictMono τ := (hstep m (build m).1 (build m).2).choose_spec.1
      refine ⟨σ ∘ τ, hσ.comp hτ, ?_⟩
      change (build m).1 ∘ τ = (build m₁).1 ∘ (σ ∘ τ)
      rw [hEq]; rfl
  let ψ : ℕ → ℕ := fun k ↦ (build k).1 k
  have hψ_mono : StrictMono ψ := strictMono_nat_of_lt_succ fun k ↦ by
    let τ := (hstep k (build k).1 (build k).2).choose
    have hτ : StrictMono τ := (hstep k (build k).1 (build k).2).choose_spec.1
    change (build k).1 k < (build k).1 (τ (k + 1))
    exact (build k).2 (lt_of_lt_of_le (Nat.lt_succ_self k) (hτ.id_le (k + 1)))
  have hq_conv : ∀ m : ℕ, ∃ a : ℝ, Tendsto (fun k ↦ F (ψ k) (q m).1.1 (q m).1.2) atTop (𝓝 a) := by
    intro m
    obtain ⟨a, ha⟩ := hbuild_conv m
    refine ⟨a, Metric.tendsto_nhds.mpr fun ε hε ↦ ?_⟩
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (Metric.tendsto_nhds.mp ha ε hε)
    refine Filter.eventually_atTop.mpr ⟨max (m + 1) N, fun k hk ↦ ?_⟩
    obtain ⟨σ, hσ, hEq⟩ := hbuild_sub (m + 1) k (le_trans (le_max_left _ _) hk)
    have hψk : ψ k = (build (m + 1)).1 (σ k) := by
      dsimp only [ψ]; rw [hEq]; rfl
    rw [hψk]
    exact hN (σ k) (le_trans (le_trans (le_max_right _ _) hk) (hσ.id_le k))
  have hall_conv : ∀ p : EuclideanSpace ℝ (Fin d) × ℝ, p.2 ∈ Set.Icc 0 η →
      ∃ a : ℝ, Tendsto (fun k ↦ F (ψ k) p.1 p.2) atTop (𝓝 a) := fun p hp ↦ by
    have hcauchy : CauchySeq (fun k ↦ F (ψ k) p.1 p.2) := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      let R : ℝ := ‖p.1‖ + 2
      obtain ⟨_, L, _, hL, hML⟩ := hbdd R (by positivity)
      let δ : ℝ := min 1 (ε / (8 * (L + 1)))
      have hδ : 0 < δ := lt_min one_pos (by positivity)
      have hopen : IsOpen {s : S | dist s.1 p < δ} :=
        isOpen_lt (continuous_subtype_val.dist continuous_const) continuous_const
      have hne : {s : S | dist s.1 p < δ}.Nonempty := ⟨⟨p, hp⟩, by simpa using hδ⟩
      obtain ⟨m, hm⟩ := hq_dense.exists_mem_open hopen hne
      have hdist_m : dist (q m).1 p < δ := hm
      have hdist_max : dist (q m).1.1 p.1 < δ ∧ dist (q m).1.2 p.2 < δ :=
        max_lt_iff.mp (by rwa [← Prod.dist_eq])
      have hdist_x : dist (q m).1.1 p.1 < δ := hdist_max.1
      have hdist_t : |(q m).1.2 - p.2| < δ := by rw [← Real.dist_eq]; exact hdist_max.2
      have hp_R : p.1 ∈ Metric.closedBall 0 R := by
        rw [Metric.mem_closedBall, dist_zero_right]; dsimp [R]; linarith
      have hqm_R : (q m).1.1 ∈ Metric.closedBall 0 R := by
        rw [Metric.mem_closedBall, dist_zero_right]
        have h1 : ‖(q m).1.1‖ - ‖p.1‖ ≤ dist (q m).1.1 p.1 := by
          rw [dist_eq_norm]; exact norm_sub_norm_le _ _
        dsimp [R]; linarith [min_le_left (1 : ℝ) (ε / (8 * (L + 1)))]
      obtain ⟨a, ha⟩ := hq_conv m
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp ha.cauchySeq (ε / 2) (half_pos hε)
      refine ⟨N, fun k hk j hj ↦ ?_⟩
      have hk_lip : |F (ψ k) p.1 p.2 - F (ψ k) (q m).1.1 (q m).1.2| ≤ L * (2 * δ) := by
        have h1 := (hML (ψ k)).2 p.1 hp_R p.2 hp (q m).1.1 hqm_R (q m).1.2 (q m).2
        rw [dist_comm p.1, abs_sub_comm p.2] at h1
        exact h1.trans (mul_le_mul_of_nonneg_left (by linarith) hL)
      have hj_lip : |F (ψ j) p.1 p.2 - F (ψ j) (q m).1.1 (q m).1.2| ≤ L * (2 * δ) := by
        have h1 := (hML (ψ j)).2 p.1 hp_R p.2 hp (q m).1.1 hqm_R (q m).1.2 (q m).2
        rw [dist_comm p.1, abs_sub_comm p.2] at h1
        exact h1.trans (mul_le_mul_of_nonneg_left (by linarith) hL)
      have hL2δ : L * (2 * δ) < ε / 4 := by
        have hδle : δ ≤ ε / (8 * (L + 1)) := min_le_right _ _
        have hL1 : 0 < L + 1 := by linarith
        have hlt : L / (L + 1) < 1 := (div_lt_one hL1).mpr (by linarith)
        calc L * (2 * δ) ≤ L * (2 * (ε / (8 * (L + 1)))) := by gcongr
          _ = (L / (L + 1)) * (ε / 4) := by field_simp [hL1.ne']; ring
          _ < 1 * (ε / 4) := mul_lt_mul_of_pos_right hlt (by positivity)
          _ = ε / 4 := one_mul _
      have hmid : |F (ψ k) (q m).1.1 (q m).1.2 - F (ψ j) (q m).1.1 (q m).1.2| < ε / 2 := by
        simpa [Real.dist_eq] using hN k hk j hj
      rw [Real.dist_eq]
      have h1 := abs_sub_le (F (ψ k) p.1 p.2) (F (ψ k) (q m).1.1 (q m).1.2) (F (ψ j) p.1 p.2)
      have h2 := abs_sub_le (F (ψ k) (q m).1.1 (q m).1.2)
        (F (ψ j) (q m).1.1 (q m).1.2) (F (ψ j) p.1 p.2)
      rw [abs_sub_comm (F (ψ j) (q m).1.1 (q m).1.2) (F (ψ j) p.1 p.2)] at h2
      linarith
    exact cauchySeq_tendsto_of_complete hcauchy
  classical
  let G : EuclideanSpace ℝ (Fin d) → ℝ → ℝ := fun x t ↦
    if ht : t ∈ Set.Icc 0 η then (hall_conv (x, t) ht).choose else 0
  have hG_pt : ∀ x, ∀ t ∈ Set.Icc 0 η, Tendsto (fun k ↦ F (ψ k) x t) atTop (𝓝 (G x t)) :=
    fun x t ht ↦ by simp only [G, ht, ↓reduceDIte]; exact (hall_conv (x, t) ht).choose_spec
  have hG_unif : ∀ R > 0,
      TendstoUniformlyOn (fun k (p : EuclideanSpace ℝ (Fin d) × ℝ) ↦ F (ψ k) p.1 p.2)
        (Function.uncurry G) atTop (Metric.closedBall 0 R ×ˢ Set.Icc 0 η) := fun R hR ↦ by
    obtain ⟨_, L, _, hL, hML⟩ := hbdd R hR
    refine (tendstoUniformlyOn_of_pointwise_of_equiLipschitz
      (K := Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R ×ˢ Set.Icc 0 η)
      ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) R).prod isCompact_Icc)
      (by positivity : 0 ≤ 2 * L)
      (Filter.Eventually.of_forall fun k p hp q hq ↦ ?_)
      (fun p hp ↦ hG_pt p.1 p.2 hp.2)).1
    calc |F (ψ k) p.1 p.2 - F (ψ k) q.1 q.2|
        ≤ L * (dist p.1 q.1 + |p.2 - q.2|) := (hML (ψ k)).2 p.1 hp.1 p.2 hp.2 q.1 hq.1 q.2 hq.2
      _ ≤ L * (dist p q + dist p q) := mul_le_mul_of_nonneg_left
          (add_le_add (by rw [Prod.dist_eq]; exact le_max_left _ _)
            (by rw [Prod.dist_eq, ← Real.dist_eq]; exact le_max_right _ _)) hL
      _ = (2 * L) * dist p q := by ring
  have hG_cont : ContinuousOn (Function.uncurry G) (Set.univ ×ˢ Set.Icc 0 η) := by
    intro p hp
    let R : ℝ := ‖p.1‖ + 1
    have hR : 0 < R := by dsimp [R]; positivity
    have hcu : ContinuousOn (Function.uncurry G) (Metric.closedBall 0 R ×ˢ Set.Icc 0 η) := by
      obtain ⟨_, L, _, hL, hML⟩ := hbdd R hR
      have hlipG := (tendstoUniformlyOn_of_pointwise_of_equiLipschitz
        (K := Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R ×ˢ Set.Icc 0 η)
        ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) R).prod isCompact_Icc)
        (by positivity : 0 ≤ 2 * L)
        (Filter.Eventually.of_forall fun k a ha b hb ↦
          ((hML (ψ k)).2 a.1 ha.1 a.2 ha.2 b.1 hb.1 b.2 hb.2).trans
            (by
              calc L * (dist a.1 b.1 + |a.2 - b.2|)
                  ≤ L * (dist a b + dist a b) := mul_le_mul_of_nonneg_left
                      (add_le_add (by rw [Prod.dist_eq]; exact le_max_left _ _)
                        (by rw [Prod.dist_eq, ← Real.dist_eq]; exact le_max_right _ _)) hL
                _ = (2 * L) * dist a b := by ring))
        (fun a ha ↦ hG_pt a.1 a.2 ha.2)).2
      intro a ha
      rw [Metric.continuousWithinAt_iff]
      intro ε hε
      refine ⟨ε / (2 * L + 1), by positivity, fun b hb hdist ↦ ?_⟩
      rw [Real.dist_eq]
      calc |Function.uncurry G b - Function.uncurry G a|
          ≤ (2 * L) * dist b a := hlipG b hb a ha
        _ ≤ (2 * L) * (ε / (2 * L + 1)) := mul_le_mul_of_nonneg_left hdist.le (by positivity)
        _ < ε := by
            have h1 : 0 < 2 * L + 1 := by positivity
            have hlt : (2 * L) / (2 * L + 1) < 1 := (div_lt_one h1).mpr (by linarith)
            calc (2 * L) * (ε / (2 * L + 1)) = ((2 * L) / (2 * L + 1)) * ε := by
                  field_simp [h1.ne']
              _ < 1 * ε := mul_lt_mul_of_pos_right hlt hε
              _ = ε := one_mul ε
    have hmem_nhds : Metric.closedBall 0 R ×ˢ Set.Icc 0 η ∈
        𝓝[Set.univ ×ˢ Set.Icc 0 η] p := by
      have hball : Metric.ball p.1 1 ⊆ Metric.closedBall 0 R := fun x hx ↦ by
        rw [Metric.mem_closedBall, dist_zero_right]
        rw [Metric.mem_ball, dist_eq_norm] at hx
        have h1 : ‖x‖ - ‖p.1‖ ≤ ‖x - p.1‖ := norm_sub_norm_le x p.1
        dsimp [R]; linarith
      refine Filter.mem_of_superset (inter_mem_nhdsWithin _
        ((Metric.isOpen_ball.prod isOpen_univ).mem_nhds ⟨Metric.mem_ball_self one_pos, trivial⟩)) ?_
      rintro x ⟨⟨_, hx2⟩, ⟨hx1, _⟩⟩
      exact ⟨hball hx1, hx2⟩
    exact (hcu p ⟨by rw [Metric.mem_closedBall, dist_zero_right]; dsimp [R]; linarith,
      hp.2⟩).mono_of_mem_nhdsWithin hmem_nhds
  exact ⟨ψ, G, hψ_mono, hG_cont, hG_unif⟩

theorem tendstoUniformlyOn_atTop_of_subseq {X : Type*} {K : Set X}
    {F : ℕ → X → ℝ} {G : X → ℝ}
    (hsub : ∀ φ : ℕ → ℕ, StrictMono φ →
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ TendstoUniformlyOn (fun k ↦ F (φ (ψ k))) G atTop K) :
    TendstoUniformlyOn F G atTop K := by
  by_contra hnot
  rw [Metric.tendstoUniformlyOn_iff] at hnot
  push Not at hnot
  obtain ⟨ε, hε, hfreq⟩ := hnot
  obtain ⟨φ, hφ_mono, hφ_bad⟩ := Filter.extraction_of_frequently_atTop hfreq
  obtain ⟨ψ, hψ_mono, hlim⟩ := hsub φ hφ_mono
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp hlim ε hε)
  obtain ⟨x, hx, hbad⟩ := hφ_bad (ψ N)
  exact (not_lt.mpr hbad) (hN N le_rfl x hx)

/-! ### 3. Pointwise Operator-Norm Bounds from `gradNormSq` and `hessFrobSq` -/

theorem norm_fderiv_le_sqrt_gradNormSq {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)} :
    ‖fderiv ℝ f x‖ ≤ Real.sqrt (_root_.PorousMedium.gradNormSq f x) := by
  have hgn : _root_.PorousMedium.gradNormSq f x =
      ∑ i : Fin d, (fderiv ℝ f x (EuclideanSpace.single i 1)) ^ 2 := by
    rw [_root_.PorousMedium.gradNormSq_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [_root_.PorousMedium.pDeriv_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun v ↦ ?_
  have hv_sum : v = ∑ i : Fin d, v i • EuclideanSpace.single i (1 : ℝ) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  have hlin : fderiv ℝ f x v =
      ∑ i : Fin d, v i * fderiv ℝ f x (EuclideanSpace.single i 1) := by
    conv_lhs => rw [hv_sum]
    simp [map_sum, map_smul, smul_eq_mul]
  rw [hlin, Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs, hgn]
  have hcs : (∑ i : Fin d, v i * fderiv ℝ f x (EuclideanSpace.single i 1)) ^ 2 ≤
      (∑ i : Fin d, (v i) ^ 2) * ∑ i : Fin d, (fderiv ℝ f x (EuclideanSpace.single i 1)) ^ 2 :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
  have hv_norm : ∑ i : Fin d, (v i) ^ 2 = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs]
  rw [hv_norm] at hcs
  calc Real.sqrt ((∑ i : Fin d, v i * fderiv ℝ f x (EuclideanSpace.single i 1)) ^ 2)
      ≤ Real.sqrt (‖v‖ ^ 2 * ∑ i : Fin d, (fderiv ℝ f x (EuclideanSpace.single i 1)) ^ 2) :=
        Real.sqrt_le_sqrt hcs
    _ = Real.sqrt (‖v‖ ^ 2) *
          Real.sqrt (∑ i : Fin d, (fderiv ℝ f x (EuclideanSpace.single i 1)) ^ 2) :=
        Real.sqrt_mul (sq_nonneg _) _
    _ = Real.sqrt (∑ i : Fin d, (fderiv ℝ f x (EuclideanSpace.single i 1)) ^ 2) * ‖v‖ := by
        rw [Real.sqrt_sq (norm_nonneg v), mul_comm]

theorem norm_second_fderiv_le_sqrt_hessFrobSq {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)} :
    ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ Real.sqrt (_root_.PorousMedium.hessFrobSq f x) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun u ↦ ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg u))
    fun v ↦ ?_
  have hu_sum : u = ∑ i : Fin d, u i • EuclideanSpace.single i (1 : ℝ) := by
    ext k; simp [Finset.sum_apply, Pi.single_apply]
  have hv_sum : v = ∑ j : Fin d, v j • EuclideanSpace.single j (1 : ℝ) := by
    ext k; simp [Finset.sum_apply, Pi.single_apply]
  have hbil : fderiv ℝ (fderiv ℝ f) x u v =
      ∑ p : Fin d × Fin d, (u p.1 * v p.2) * TauCeti.PDE.hessianMatrix f x p.1 p.2 := by
    rw [Fintype.sum_prod_type]
    conv_lhs => rw [hu_sum]
    simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply,
      FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    conv_lhs => rw [hv_sum]
    simp only [map_sum, map_smul, smul_eq_mul, Finset.mul_sum, TauCeti.PDE.hessianMatrix_apply]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hcs : (fderiv ℝ (fderiv ℝ f) x u v) ^ 2 ≤
      (∑ p : Fin d × Fin d, (u p.1 * v p.2) ^ 2) *
      ∑ p : Fin d × Fin d, (TauCeti.PDE.hessianMatrix f x p.1 p.2) ^ 2 := by
    rw [hbil]; exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
  have huv_sq : ∑ p : Fin d × Fin d, (u p.1 * v p.2) ^ 2 = (‖u‖ * ‖v‖) ^ 2 := by
    rw [Fintype.sum_prod_type]
    have hnorm : ∀ w : EuclideanSpace ℝ (Fin d), ∑ i : Fin d, (w i) ^ 2 = ‖w‖ ^ 2 := fun w ↦ by
      rw [EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs]
    have h1 : ∀ i : Fin d, ∑ j : Fin d, (u i * v j) ^ 2 = (u i) ^ 2 * ‖v‖ ^ 2 := fun i ↦ by
      simp_rw [mul_pow, ← Finset.mul_sum, hnorm v]
    simp_rw [h1, ← Finset.sum_mul, hnorm u, mul_pow]
  have hh_sq : ∑ p : Fin d × Fin d, (TauCeti.PDE.hessianMatrix f x p.1 p.2) ^ 2 =
      _root_.PorousMedium.hessFrobSq f x := by
    rw [Fintype.sum_prod_type]; rfl
  rw [huv_sq, hh_sq] at hcs
  rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
  calc Real.sqrt ((fderiv ℝ (fderiv ℝ f) x u v) ^ 2)
      ≤ Real.sqrt ((‖u‖ * ‖v‖) ^ 2 * _root_.PorousMedium.hessFrobSq f x) := Real.sqrt_le_sqrt hcs
    _ = (‖u‖ * ‖v‖) * Real.sqrt (_root_.PorousMedium.hessFrobSq f x) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (mul_nonneg (norm_nonneg u) (norm_nonneg v))]
    _ = Real.sqrt (_root_.PorousMedium.hessFrobSq f x) * ‖u‖ * ‖v‖ := by ring

end PaperLib.PorousMedium
