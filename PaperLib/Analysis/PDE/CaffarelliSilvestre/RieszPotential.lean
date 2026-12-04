module

public import PaperLib.Analysis.PDE.Biharmonic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Caffarelli–Silvestre Thin Riesz Kernels and Surface Riesz Potentials

This module develops the radial fundamental-solution kernel `‖x - (y', 0)‖ ^ (-(N - 1 + a))` for
the degenerate Caffarelli–Silvestre operator `L_a u = div (|x_{N+1}|^a ∇ u)` on
`EuclideanSpace ℝ (Fin (N + 1))`, together with surface Riesz potentials supported on subsets of
the thin hyperplane `ℝ^N × {0}`, their far-field decay, Perron barrier lower bounds, and
second-order directional Hessian and second-difference decay at infinity.

## Main definitions

- `PaperLib.Analysis.PDE.CaffarelliSilvestre.thinRieszKernel`: the radial thin Riesz kernel
  `‖x - (y', 0)‖ ^ (-(N - 1 + a))`.
- `PaperLib.Analysis.PDE.CaffarelliSilvestre.thinRieszKernelDirDeriv`: first directional
  derivative of `thinRieszKernel` along `e`.
- `PaperLib.Analysis.PDE.CaffarelliSilvestre.thinRieszKernelDirHessian`: second directional
  derivative (Hessian quadratic form) of `thinRieszKernel` along `e`.
- `PaperLib.Analysis.PDE.CaffarelliSilvestre.thinRieszPotential`: surface Riesz potential of a
  density `f` supported on `K ⊆ ℝ^N`.

## Main results

- `PaperLib.Analysis.PDE.CaffarelliSilvestre.thinRieszKernel_reflectVertical`,
  `PaperLib.Analysis.PDE.CaffarelliSilvestre.thinRieszKernel_le_of_norm_ge`,
  `PaperLib.Analysis.PDE.CaffarelliSilvestre.contDiffAt_thinRieszKernel`,
  `PaperLib.Analysis.PDE.CaffarelliSilvestre.integrableOn_thinRieszKernel_of_isBounded`:
  vertical symmetry, far-field upper bound, off-pole smoothness, and local integrability
  (`a < 1`).
- `PaperLib.Analysis.PDE.CaffarelliSilvestre.hasFDerivAt_thinRieszKernel`,
  `PaperLib.Analysis.PDE.CaffarelliSilvestre.partialDeriv_thinRieszKernel`,
  `PaperLib.Analysis.PDE.CaffarelliSilvestre.partialDeriv_partialDeriv_thinRieszKernel`,
  `PaperLib.Analysis.PDE.CaffarelliSilvestre.thinRieszKernel_L_a_eq_zero`: exact derivatives and
  unconditional radial `L_a`-harmonicity away from `(y', 0)` and `{x_{N+1} = 0}`.
- `PaperLib.Analysis.PDE.CaffarelliSilvestre.thinRieszPotential_reflectVertical`,
  `PaperLib.Analysis.PDE.CaffarelliSilvestre.abs_thinRieszPotential_le`,
  `PaperLib.Analysis.PDE.CaffarelliSilvestre.tendsto_thinRieszPotential_atTop`,
  `PaperLib.Analysis.PDE.CaffarelliSilvestre.le_thinRieszPotential_const_of_mem_closedBall`,
  `PaperLib.Analysis.PDE.CaffarelliSilvestre.exists_pos_le_thinRieszPotential_const`: uniform
  `O(‖x‖ ^ (-(N - 1 + a)))` decay at infinity and Perron barrier lower bounds.
- `PaperLib.Analysis.PDE.CaffarelliSilvestre.hasDerivAt_thinRieszKernel_dir`,
  `PaperLib.Analysis.PDE.CaffarelliSilvestre.hasDerivAt_thinRieszKernelDirDeriv_dir`,
  `PaperLib.Analysis.PDE.CaffarelliSilvestre.abs_thinRieszKernelDirHessian_le_of_norm_ge`,
  `PaperLib.Analysis.PDE.CaffarelliSilvestre.hasDerivAt_thinRieszPotential_dir`,
  `PaperLib.Analysis.PDE.CaffarelliSilvestre.hasDerivAt_thinRieszPotential_dir_deriv`,
  `PaperLib.Analysis.PDE.CaffarelliSilvestre.abs_thinRieszPotentialDirHessian_le`,
  `PaperLib.Analysis.PDE.CaffarelliSilvestre.abs_secondDiff_thinRieszPotential_le`: directional
  derivatives and Hessians, twice differentiation under the integral sign,
  `O(‖x‖ ^ (-(N + 1 + a)))` Hessian decay, and second differences.
- `PaperLib.Analysis.PDE.CaffarelliSilvestre.thinRieszKernel_three_zero_apply_single`,
  `PaperLib.Analysis.PDE.CaffarelliSilvestre.thinRieszKernel_three_zero_L_a_eq_zero`,
  `PaperLib.Analysis.PDE.CaffarelliSilvestre.thinRieszPotential_three_zero_ball_pos`,
  `PaperLib.Analysis.PDE.CaffarelliSilvestre.thinRieszKernelDirHessian_three_zero_ne_zero`:
  nontrivial witnesses at `N = 3`, `a = 0`.

## References

- L. Caffarelli and L. Silvestre, *An extension problem related to the fractional Laplacian*,
  Comm. Partial Differential Equations 32 (2007), 1245–1260,
  DOI `10.1080/03605300600987306`.
- L. Silvestre, *Regularity of the obstacle problem for a fractional power of the Laplace
  operator*, Comm. Pure Appl. Math. 60 (2007), 67–112, DOI `10.1002/cpa.20153`.
-/

public section

noncomputable section

namespace PaperLib.Analysis.PDE.CaffarelliSilvestre

open Filter InnerProductSpace MeasureTheory Metric Set
open PaperLib.Analysis.PDE
  (partialDeriv partialDeriv_def partialDeriv_apply partialDeriv_congr_nhds)
open scoped _root_.ContDiff ENNReal RealInnerProductSpace Topology

/-! ### Private Euclidean Embedding, Calculus, and Integral Helpers -/

section PrivateHelpers

private lemma norm_thinEmbedAux {N : ℕ} (y' : EuclideanSpace ℝ (Fin N)) :
    ‖(WithLp.equiv 2 (Fin (N + 1) → ℝ)).symm (Fin.lastCases 0 fun i ↦ y' i)‖ = ‖y'‖ := by
  simp only [EuclideanSpace.norm_eq, Fin.sum_univ_castSucc]
  congr 1; simp [WithLp.equiv_symm_apply]

private lemma norm_thinEmbedAux_sub {N : ℕ} (x' y' : EuclideanSpace ℝ (Fin N)) :
    ‖(WithLp.equiv 2 (Fin (N + 1) → ℝ)).symm (Fin.lastCases 0 fun i ↦ x' i) -
      (WithLp.equiv 2 (Fin (N + 1) → ℝ)).symm (Fin.lastCases 0 fun i ↦ y' i)‖ = ‖x' - y'‖ := by
  have hsub : (WithLp.equiv 2 (Fin (N + 1) → ℝ)).symm (Fin.lastCases 0 fun i ↦ x' i) -
      (WithLp.equiv 2 (Fin (N + 1) → ℝ)).symm (Fin.lastCases 0 fun i ↦ y' i) =
      (WithLp.equiv 2 (Fin (N + 1) → ℝ)).symm (Fin.lastCases 0 fun i ↦ (x' - y') i) := by
    ext k; refine Fin.lastCases ?_ (fun i ↦ ?_) k <;> simp
  rw [hsub, norm_thinEmbedAux]

private lemma isometry_thinEmbedAux (N : ℕ) :
    Isometry (fun y' : EuclideanSpace ℝ (Fin N) ↦
      (WithLp.equiv 2 (Fin (N + 1) → ℝ)).symm (Fin.lastCases 0 fun i ↦ y' i)) :=
  isometry_iff_dist_eq.mpr fun x' y' ↦ by rw [dist_eq_norm, dist_eq_norm, norm_thinEmbedAux_sub]

private lemma norm_proj_sub_le_norm_sub_thinEmbedAux {N : ℕ}
    (x : EuclideanSpace ℝ (Fin (N + 1))) (y' : EuclideanSpace ℝ (Fin N)) :
    ‖(WithLp.equiv 2 (Fin N → ℝ)).symm (fun i ↦ x i.castSucc) - y'‖ ≤
      ‖x - (WithLp.equiv 2 (Fin (N + 1) → ℝ)).symm (Fin.lastCases 0 fun i ↦ y' i)‖ := by
  simp only [EuclideanSpace.norm_eq, Fin.sum_univ_castSucc, PiLp.sub_apply]
  have hcast : ∀ i : Fin N,
      ‖((WithLp.equiv 2 (Fin N → ℝ)).symm fun i ↦ x i.castSucc) i - y' i‖ ^ 2 =
        ‖x i.castSucc - ((WithLp.equiv 2 (Fin (N + 1) → ℝ)).symm
          (Fin.lastCases 0 fun i ↦ y' i)) i.castSucc‖ ^ 2 :=
    fun i ↦ by simp [WithLp.equiv_symm_apply]
  simp_rw [hcast]; exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))

private lemma norm_sub_thinEmbedAux_ge_half {N : ℕ} {R : ℝ}
    {x : EuclideanSpace ℝ (Fin (N + 1))} {y' : EuclideanSpace ℝ (Fin N)}
    (hy' : y' ∈ closedBall (0 : EuclideanSpace ℝ (Fin N)) R) (hx : max (2 * R) 1 ≤ ‖x‖) :
    ‖x‖ / 2 ≤ ‖x - (WithLp.equiv 2 (Fin (N + 1) → ℝ)).symm (Fin.lastCases 0 fun i ↦ y' i)‖ := by
  have hyR : ‖y'‖ ≤ R := by simpa [mem_closedBall_zero_iff] using hy'
  have htri := norm_sub_norm_le x
    ((WithLp.equiv 2 (Fin (N + 1) → ℝ)).symm (Fin.lastCases 0 fun i ↦ y' i))
  rw [norm_thinEmbedAux] at htri; linarith [le_trans (le_max_left _ _) hx]

private lemma sq_mul_rpow_neg_add_four {r α : ℝ} (hr : 0 < r) :
    r ^ 2 * r ^ (-(α + 4)) = r ^ (-(α + 2)) := by
  rw [← Real.rpow_natCast r 2, ← Real.rpow_add hr]; congr 1; push_cast; ring

private lemma half_rpow_neg (r β : ℝ) (hr : 0 ≤ r) : (r / 2) ^ (-β) = 2 ^ β * r ^ (-β) := by
  rw [Real.div_rpow hr (by norm_num : (0 : ℝ) ≤ 2),
    Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul, mul_comm]

private lemma sq_real_inner_le {d : ℕ} (z e : EuclideanSpace ℝ (Fin d)) :
    ⟪z, e⟫_ℝ ^ 2 ≤ ‖z‖ ^ 2 * ‖e‖ ^ 2 := by
  have h1 := abs_real_inner_le_norm z e
  simpa [sq_abs, mul_pow] using
    (show |⟪z, e⟫_ℝ| ^ 2 ≤ (‖z‖ * ‖e‖) ^ 2 by nlinarith [abs_nonneg ⟪z, e⟫_ℝ, norm_nonneg z])

private lemma ae_restrict_ne_point {N : ℕ} (hN : 0 < N)
    (s : Set (EuclideanSpace ℝ (Fin N))) (x' : EuclideanSpace ℝ (Fin N)) :
    ∀ᵐ y' ∂(volume.restrict s), y' ≠ x' := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  rw [ae_iff]
  exact measure_mono_null (fun y' hy' ↦ by simpa using hy')
    (le_antisymm ((Measure.restrict_apply_le _ _).trans_eq (measure_singleton x')) bot_le)

private lemma hasFDerivAt_norm_sq_sub {d : ℕ} (z₀ x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun w : EuclideanSpace ℝ (Fin d) ↦ ‖w - z₀‖ ^ 2)
      ((2 : ℝ) • (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (x - z₀))) x := by
  have h1 := ((hasFDerivAt_id x).sub_const z₀).inner ℝ ((hasFDerivAt_id x).sub_const z₀)
  dsimp only [id_eq] at h1
  have heq : (fun w : EuclideanSpace ℝ (Fin d) ↦ ⟪w - z₀, w - z₀⟫_ℝ) = (fun w ↦ ‖w - z₀‖ ^ 2) :=
    funext fun w ↦ real_inner_self_eq_norm_sq (w - z₀)
  rw [heq] at h1; convert h1 using 1; ext v
  simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, fderivInnerCLM_apply, InnerProductSpace.toDual_apply_apply,
    smul_eq_mul, real_inner_comm v (x - z₀)]; ring

private lemma hasFDerivAt_norm_sub_rpow_neg {d : ℕ} (β : ℝ)
    {z₀ x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ z₀) :
    HasFDerivAt (fun w : EuclideanSpace ℝ (Fin d) ↦ ‖w - z₀‖ ^ (-β))
      ((-β * ‖x - z₀‖ ^ (-(β + 2))) •
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (x - z₀))) x := by
  have hpos : 0 < ‖x - z₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
  have hcomp := (Real.hasDerivAt_rpow_const (p := -β / 2)
    (Or.inl (sq_pos_of_pos hpos).ne')).comp_hasFDerivAt x (hasFDerivAt_norm_sq_sub z₀ x)
  have hfun : (fun w : EuclideanSpace ℝ (Fin d) ↦ (‖w - z₀‖ ^ 2) ^ (-β / 2)) =
      (fun w ↦ ‖w - z₀‖ ^ (-β)) := funext fun w ↦ by
    rw [← Real.rpow_natCast ‖w - z₀‖ 2, ← Real.rpow_mul (norm_nonneg _)]; congr 1; push_cast; ring
  rw [Function.comp_def, hfun] at hcomp; convert hcomp using 1; ext v
  simp only [smul_apply, InnerProductSpace.toDual_apply_apply, smul_eq_mul]
  have hpow : (‖x - z₀‖ ^ 2) ^ (-β / 2 - 1) = ‖x - z₀‖ ^ (-(β + 2)) := by
    rw [← Real.rpow_natCast ‖x - z₀‖ 2, ← Real.rpow_mul (norm_nonneg _)]; congr 1; push_cast; ring
  rw [hpow]; ring

private lemma norm_rpow_neg_le_of_mem_Icc {β r r_max t : ℝ} (hr : 0 < r) (ht1 : r ≤ t)
    (ht2 : t ≤ r_max) : t ^ (-β) ≤ max (r ^ (-β)) (r_max ^ (-β)) := by
  rcases le_total 0 β with hβ | hβ
  · exact (Real.rpow_le_rpow_of_nonpos hr ht1 (by linarith)).trans (le_max_left _ _)
  · exact (Real.rpow_le_rpow (hr.le.trans ht1) ht2 (by linarith)).trans (le_max_right _ _)

private lemma norm_add_smul_sub_thinEmbedAux_bounds {N : ℕ} {R : ℝ}
    {x e : EuclideanSpace ℝ (Fin (N + 1))} {y' : EuclideanSpace ℝ (Fin N)} {t₀ t : ℝ}
    (hy' : y' ∈ closedBall (0 : EuclideanSpace ℝ (Fin N)) R)
    (ht : t ∈ ball t₀ (((‖x + t₀ • e‖ - R) / 2) / (‖e‖ + 1))) :
    (‖x + t₀ • e‖ - R) / 2 ≤
        ‖(x + t • e) - (WithLp.equiv 2 (Fin (N + 1) → ℝ)).symm (Fin.lastCases 0 fun i ↦ y' i)‖ ∧
      ‖(x + t • e) - (WithLp.equiv 2 (Fin (N + 1) → ℝ)).symm (Fin.lastCases 0 fun i ↦ y' i)‖ ≤
        ‖x + t₀ • e‖ + (‖x + t₀ • e‖ - R) / 2 + R := by
  set r := (‖x + t₀ • e‖ - R) / 2 with hr_eq
  have hyR : ‖y'‖ ≤ R := by simpa [mem_closedBall_zero_iff] using hy'
  have hdist : |t - t₀| < r / (‖e‖ + 1) := by simpa [Metric.mem_ball, Real.dist_eq] using ht
  have hstep : ‖(t - t₀) • e‖ ≤ r := by
    rw [norm_smul, Real.norm_eq_abs]
    linarith [(lt_div_iff₀ (show 0 < ‖e‖ + 1 by linarith [norm_nonneg e])).mp hdist,
      mul_le_mul_of_nonneg_left (show ‖e‖ ≤ ‖e‖ + 1 by linarith) (abs_nonneg (t - t₀))]
  rw [show x + t • e = (x + t₀ • e) + (t - t₀) • e by rw [sub_smul]; abel]
  set z₀ := (WithLp.equiv 2 (Fin (N + 1) → ℝ)).symm (Fin.lastCases 0 fun i ↦ y' i)
  have hz₀ : ‖z₀‖ = ‖y'‖ := norm_thinEmbedAux y'
  constructor
  · have h1 := norm_sub_norm_le ((x + t₀ • e) + (t - t₀) • e) z₀
    have h2 := norm_sub_norm_le (x + t₀ • e) (-((t - t₀) • e))
    rw [sub_neg_eq_add, norm_neg] at h2; rw [hz₀] at h1; linarith
  · exact (norm_sub_le _ _).trans
      ((add_le_add_left (norm_add_le _ _) _).trans (by rw [hz₀]; linarith))

private lemma abs_setIntegral_mul_le_of_bound {N : ℕ} {R M C_ker : ℝ}
    {K : Set (EuclideanSpace ℝ (Fin N))} {f k : EuclideanSpace ℝ (Fin N) → ℝ}
    (hK_meas : MeasurableSet K) (hKR : K ⊆ closedBall (0 : EuclideanSpace ℝ (Fin N)) R)
    (hf_meas : AEStronglyMeasurable f (volume.restrict K))
    (hk_meas : Measurable k) (hf_bound : ∀ y' ∈ K, |f y'| ≤ M)
    (hk_bound : ∀ y' ∈ K, |k y'| ≤ C_ker) :
    |∫ y' in K, f y' * k y'| ≤ volume.real K * (M * C_ker) := by
  have hconst_int : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin N) ↦ M * C_ker) K volume :=
    integrableOn_const ((measure_mono hKR).trans_lt (isCompact_closedBall 0 R).measure_lt_top).ne
  have hae : ∀ᵐ y' ∂(volume.restrict K), |f y' * k y'| ≤ M * C_ker := by
    filter_upwards [ae_restrict_mem hK_meas] with y' hy'
    rw [abs_mul]
    exact mul_le_mul (hf_bound y' hy') (hk_bound y' hy') (abs_nonneg _)
      ((abs_nonneg _).trans (hf_bound y' hy'))
  have hint : IntegrableOn (fun y' ↦ f y' * k y') K volume :=
    hconst_int.mono' (hf_meas.mul hk_meas.aestronglyMeasurable)
      (hae.mono fun _ h ↦ by simpa only [Real.norm_eq_abs] using h)
  calc
    |∫ y' in K, f y' * k y'|
        ≤ ∫ y' in K, |f y' * k y'| := by
          simpa only [Real.norm_eq_abs] using
            norm_integral_le_integral_norm (f := fun y' ↦ f y' * k y')
    _ ≤ ∫ _ in K, M * C_ker := setIntegral_mono_ae_restrict hint.abs hconst_int hae
    _ = volume.real K * (M * C_ker) := by rw [setIntegral_const, smul_eq_mul]

private lemma hasDerivAt_setIntegral_of_thinBall_bound {N : ℕ} {R M t₀ : ℝ}
    {K : Set (EuclideanSpace ℝ (Fin N))} {f : EuclideanSpace ℝ (Fin N) → ℝ}
    {e x : EuclideanSpace ℝ (Fin (N + 1))}
    {G G' : EuclideanSpace ℝ (Fin (N + 1)) → EuclideanSpace ℝ (Fin N) → ℝ}
    (hK_meas : MeasurableSet K) (hKR : K ⊆ closedBall (0 : EuclideanSpace ℝ (Fin N)) R)
    (hf_meas : AEStronglyMeasurable f (volume.restrict K))
    (hf_bound : ∀ y' ∈ K, |f y'| ≤ M) (hx : R < ‖x + t₀ • e‖)
    (hG_meas : ∀ z, Measurable (G z)) (hG'_meas : Measurable (G' (x + t₀ • e)))
    (hG_bound : ∃ C₀ : ℝ, ∀ y' ∈ K, |G (x + t₀ • e) y'| ≤ C₀)
    (hG'_bound : ∃ C₁ : ℝ, ∀ y' ∈ K,
      ∀ t ∈ ball t₀ (((‖x + t₀ • e‖ - R) / 2) / (‖e‖ + 1)), |G' (x + t • e) y'| ≤ C₁)
    (hdiff : ∀ y' ∈ K, ∀ t ∈ ball t₀ (((‖x + t₀ • e‖ - R) / 2) / (‖e‖ + 1)),
      HasDerivAt (fun s : ℝ ↦ G (x + s • e) y') (G' (x + t • e) y') t) :
    HasDerivAt (fun t : ℝ ↦ ∫ y' in K, f y' * G (x + t • e) y')
      (∫ y' in K, f y' * G' (x + t₀ • e) y') t₀ := by
  rcases K.eq_empty_or_nonempty with rfl | ⟨y₀, hy₀⟩
  · simp [hasDerivAt_const]
  have hM : 0 ≤ M := (abs_nonneg _).trans (hf_bound y₀ hy₀)
  have hK_fin : volume K < ⊤ :=
    (measure_mono hKR).trans_lt (isCompact_closedBall 0 R).measure_lt_top
  set ε := ((‖x + t₀ • e‖ - R) / 2) / (‖e‖ + 1)
  have hε : 0 < ε := div_pos (by linarith) (by linarith [norm_nonneg e])
  obtain ⟨C₀, hC₀⟩ := hG_bound; obtain ⟨C₁, hC₁⟩ := hG'_bound
  have hF_int : Integrable (fun y' ↦ f y' * G (x + t₀ • e) y') (volume.restrict K) := by
    refine (integrableOn_const (C := M * C₀) hK_fin.ne).mono'
      (hf_meas.mul (hG_meas (x + t₀ • e)).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem hK_meas] with y' hy'
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hf_bound y' hy') (hC₀ y' hy') (abs_nonneg _) hM
  have h_bound : ∀ᵐ y' ∂(volume.restrict K), ∀ t ∈ ball t₀ ε,
      ‖f y' * G' (x + t • e) y'‖ ≤ M * C₁ := by
    filter_upwards [ae_restrict_mem hK_meas] with y' hy' t ht
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hf_bound y' hy') (hC₁ y' hy' t ht) (abs_nonneg _) hM
  have h_diff : ∀ᵐ y' ∂(volume.restrict K), ∀ t ∈ ball t₀ ε,
      HasDerivAt (fun s : ℝ ↦ f y' * G (x + s • e) y') (f y' * G' (x + t • e) y') t := by
    filter_upwards [ae_restrict_mem hK_meas] with y' hy' t ht
    exact (hdiff y' hy' t ht).const_mul (f y')
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (ball_mem_nhds t₀ hε)
    (Eventually.of_forall fun t ↦ hf_meas.mul (hG_meas (x + t • e)).aestronglyMeasurable)
    hF_int (hf_meas.mul hG'_meas.aestronglyMeasurable) h_bound
    (integrableOn_const hK_fin.ne) h_diff).2

private lemma abs_secondDiff_le_of_hasDerivAt {g g' g'' : ℝ → ℝ} {B : ℝ}
    (hg : ∀ t ∈ Icc (-1 : ℝ) 1, HasDerivAt g (g' t) t)
    (hg' : ∀ t ∈ Icc (-1 : ℝ) 1, HasDerivAt g' (g'' t) t)
    (hB : 0 ≤ B) (hbound : ∀ t ∈ Icc (-1 : ℝ) 1, |g'' t| ≤ B) :
    |g 1 - 2 * g 0 + g (-1)| ≤ 2 * B := by
  have hg_cont : ContinuousOn g (Icc (-1 : ℝ) 1) :=
    fun t ht ↦ (hg t ht).continuousAt.continuousWithinAt
  have hg'_cont : ContinuousOn g' (Icc (-1 : ℝ) 1) :=
    fun t ht ↦ (hg' t ht).continuousAt.continuousWithinAt
  obtain ⟨c₁, hc₁, hs₁⟩ := exists_hasDerivAt_eq_slope g g' (by norm_num : (0 : ℝ) < 1)
    (hg_cont.mono (Icc_subset_Icc (by norm_num) le_rfl))
    (fun t ht ↦ hg t ⟨by linarith [ht.1], ht.2.le⟩)
  obtain ⟨c₂, hc₂, hs₂⟩ := exists_hasDerivAt_eq_slope g g' (by norm_num : (-1 : ℝ) < 0)
    (hg_cont.mono (Icc_subset_Icc le_rfl (by norm_num)))
    (fun t ht ↦ hg t ⟨ht.1.le, by linarith [ht.2]⟩)
  have hc₂₁ : c₂ < c₁ := lt_trans hc₂.2 hc₁.1
  have hsub : Icc c₂ c₁ ⊆ Icc (-1 : ℝ) 1 := Icc_subset_Icc hc₂.1.le hc₁.2.le
  obtain ⟨c₃, hc₃, hs₃⟩ := exists_hasDerivAt_eq_slope g' g'' hc₂₁
    (hg'_cont.mono hsub) (fun t ht ↦ hg' t (hsub ⟨ht.1.le, ht.2.le⟩))
  have heq : g 1 - 2 * g 0 + g (-1) = g'' c₃ * (c₁ - c₂) := by
    have h1 : g' c₁ = g 1 - g 0 := by simpa using hs₁
    have h2 : g' c₂ = g 0 - g (-1) := by simpa using hs₂
    have h3 : g'' c₃ * (c₁ - c₂) = g' c₁ - g' c₂ :=
      (eq_div_iff (sub_pos.mpr hc₂₁).ne').mp hs₃
    rw [h3, h1, h2]; ring
  rw [heq, abs_mul, abs_of_pos (sub_pos.mpr hc₂₁)]
  exact (mul_le_mul (hbound c₃ (hsub ⟨hc₃.1.le, hc₃.2.le⟩))
    (show c₁ - c₂ ≤ 2 by linarith [hc₁.2, hc₂.1]) (sub_pos.mpr hc₂₁).le hB).trans_eq (by ring)

end PrivateHelpers

/-! ### Caffarelli–Silvestre Thin Riesz Kernel -/

section ThinRieszKernel

/-- The Caffarelli–Silvestre thin Riesz kernel `‖x - (y', 0)‖ ^ (-(N - 1 + a))` on
`EuclideanSpace ℝ (Fin (N + 1)) × EuclideanSpace ℝ (Fin N)`. -/
@[expose] def thinRieszKernel (N : ℕ) (a : ℝ) (x : EuclideanSpace ℝ (Fin (N + 1)))
    (y' : EuclideanSpace ℝ (Fin N)) : ℝ :=
  ‖x - (WithLp.equiv 2 (Fin (N + 1) → ℝ)).symm (Fin.lastCases 0 fun i ↦ y' i)‖ ^
    (-((N : ℝ) - 1 + a))

theorem thinRieszKernel_def (N : ℕ) (a : ℝ) (x : EuclideanSpace ℝ (Fin (N + 1)))
    (y' : EuclideanSpace ℝ (Fin N)) :
    thinRieszKernel N a x y' =
      ‖x - (WithLp.equiv 2 (Fin (N + 1) → ℝ)).symm (Fin.lastCases 0 fun i ↦ y' i)‖ ^
        (-((N : ℝ) - 1 + a)) := rfl

/-- Nonnegativity of the thin Riesz kernel. -/
theorem thinRieszKernel_nonneg (N : ℕ) (a : ℝ) (x : EuclideanSpace ℝ (Fin (N + 1)))
    (y' : EuclideanSpace ℝ (Fin N)) : 0 ≤ thinRieszKernel N a x y' :=
  Real.rpow_nonneg (norm_nonneg _) _

/-- Strict positivity of the thin Riesz kernel away from the pole `(y', 0)`. -/
theorem thinRieszKernel_pos_of_ne {N : ℕ} {a : ℝ} {x : EuclideanSpace ℝ (Fin (N + 1))}
    {y' : EuclideanSpace ℝ (Fin N)}
    (hx : x ≠ (WithLp.equiv 2 (Fin (N + 1) → ℝ)).symm (Fin.lastCases 0 fun i ↦ y' i)) :
    0 < thinRieszKernel N a x y' :=
  Real.rpow_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hx)) _

private lemma measurable_thinRieszKernel (N : ℕ) (a : ℝ) (x : EuclideanSpace ℝ (Fin (N + 1))) :
    Measurable (fun y' : EuclideanSpace ℝ (Fin N) ↦ thinRieszKernel N a x y') :=
  (continuous_norm.comp
    (continuous_const.sub (isometry_thinEmbedAux N).continuous)).measurable.pow_const
      (-((N : ℝ) - 1 + a))

/-- Vertical symmetry of the thin Riesz kernel across the hyperplane `{x_{N+1} = 0}`. -/
@[simp, grind =]
theorem thinRieszKernel_reflectVertical (N : ℕ) (a : ℝ) (x : EuclideanSpace ℝ (Fin (N + 1)))
    (y' : EuclideanSpace ℝ (Fin N)) :
    thinRieszKernel N a
      (WithLp.toLp 2 (Fin.lastCases (-x (Fin.last N)) fun i ↦ x i.castSucc)) y' =
      thinRieszKernel N a x y' := by
  simp only [thinRieszKernel_def]; congr 1
  simp only [EuclideanSpace.norm_eq, Fin.sum_univ_castSucc, PiLp.sub_apply]
  congr 1; simp [WithLp.equiv_symm_apply]

/-- Far-field upper bound for the thin Riesz kernel: when `y' ∈ closedBall 0 R`,
`max (2 * R) 1 ≤ ‖x‖`, and `0 ≤ N - 1 + a`, the kernel is bounded by
`(‖x‖ / 2) ^ (-(N - 1 + a))`. -/
theorem thinRieszKernel_le_of_norm_ge {N : ℕ} {a R : ℝ}
    {x : EuclideanSpace ℝ (Fin (N + 1))} {y' : EuclideanSpace ℝ (Fin N)}
    (hy' : y' ∈ closedBall (0 : EuclideanSpace ℝ (Fin N)) R)
    (hx : max (2 * R) 1 ≤ ‖x‖) (hα : 0 ≤ (N : ℝ) - 1 + a) :
    thinRieszKernel N a x y' ≤ (‖x‖ / 2) ^ (-((N : ℝ) - 1 + a)) := by
  have hx1 : 1 ≤ ‖x‖ := le_trans (le_max_right _ _) hx
  exact Real.rpow_le_rpow_of_nonpos (by linarith)
    (norm_sub_thinEmbedAux_ge_half hy' hx) (by linarith)

/-- Smoothness (`C^∞`) of the thin Riesz kernel in `x` away from the pole `(y', 0)`. -/
theorem contDiffAt_thinRieszKernel {N : ℕ} {a : ℝ} {x : EuclideanSpace ℝ (Fin (N + 1))}
    {y' : EuclideanSpace ℝ (Fin N)}
    (hx : x ≠ (WithLp.equiv 2 (Fin (N + 1) → ℝ)).symm (Fin.lastCases 0 fun i ↦ y' i)) :
    ContDiffAt ℝ ∞ (fun z ↦ thinRieszKernel N a z y') x := by
  have hsub := sub_ne_zero.mpr hx
  exact (Real.contDiffAt_rpow_const_of_ne (norm_ne_zero_iff.mpr hsub)).comp x
    ((contDiffAt_id.sub contDiffAt_const).norm ℝ hsub)

/-- Exact Fréchet derivative of the thin Riesz kernel away from the pole `(y', 0)`. -/
theorem hasFDerivAt_thinRieszKernel {N : ℕ} {a : ℝ} {x : EuclideanSpace ℝ (Fin (N + 1))}
    {y' : EuclideanSpace ℝ (Fin N)}
    (hx : x ≠ (WithLp.equiv 2 (Fin (N + 1) → ℝ)).symm (Fin.lastCases 0 fun i ↦ y' i)) :
    HasFDerivAt (fun z ↦ thinRieszKernel N a z y')
      ((-((N : ℝ) - 1 + a) *
          ‖x - (WithLp.equiv 2 (Fin (N + 1) → ℝ)).symm (Fin.lastCases 0 fun i ↦ y' i)‖ ^
            (-(((N : ℝ) - 1 + a) + 2))) •
        InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (N + 1)))
          (x - (WithLp.equiv 2 (Fin (N + 1) → ℝ)).symm (Fin.lastCases 0 fun i ↦ y' i))) x :=
  hasFDerivAt_norm_sub_rpow_neg ((N : ℝ) - 1 + a) hx

/-- Exact coordinate partial derivative of the thin Riesz kernel away from `(y', 0)`. -/
theorem partialDeriv_thinRieszKernel {N : ℕ} {a : ℝ} {x : EuclideanSpace ℝ (Fin (N + 1))}
    {y' : EuclideanSpace ℝ (Fin N)} (k : Fin (N + 1))
    (hx : x ≠ (WithLp.equiv 2 (Fin (N + 1) → ℝ)).symm (Fin.lastCases 0 fun i ↦ y' i)) :
    partialDeriv k (fun z ↦ thinRieszKernel N a z y') x =
      -((N : ℝ) - 1 + a) *
        (x - (WithLp.equiv 2 (Fin (N + 1) → ℝ)).symm (Fin.lastCases 0 fun i ↦ y' i)) k *
        ‖x - (WithLp.equiv 2 (Fin (N + 1) → ℝ)).symm (Fin.lastCases 0 fun i ↦ y' i)‖ ^
          (-(((N : ℝ) - 1 + a) + 2)) := by
  rw [partialDeriv_apply, (hasFDerivAt_thinRieszKernel (a := a) hx).fderiv]
  simp only [smul_apply, InnerProductSpace.toDual_apply_apply, smul_eq_mul,
    EuclideanSpace.inner_single_right, conj_trivial, one_mul]
  ring

/-- First directional derivative of `thinRieszKernel` along `e`, given explicitly by
`-α * ⟪z, e⟫_ℝ * ‖z‖ ^ (-(α + 2))` where `α = N - 1 + a` and `z = x - (y', 0)`. -/
@[expose] def thinRieszKernelDirDeriv (N : ℕ) (a : ℝ) (e x : EuclideanSpace ℝ (Fin (N + 1)))
    (y' : EuclideanSpace ℝ (Fin N)) : ℝ :=
  let α := (N : ℝ) - 1 + a
  let z := x - (WithLp.equiv 2 (Fin (N + 1) → ℝ)).symm (Fin.lastCases 0 fun i ↦ y' i)
  (-α) * ⟪z, e⟫_ℝ * ‖z‖ ^ (-(α + 2))

theorem thinRieszKernelDirDeriv_def (N : ℕ) (a : ℝ) (e x : EuclideanSpace ℝ (Fin (N + 1)))
    (y' : EuclideanSpace ℝ (Fin N)) :
    thinRieszKernelDirDeriv N a e x y' =
      -((N : ℝ) - 1 + a) *
        ⟪x - (WithLp.equiv 2 (Fin (N + 1) → ℝ)).symm (Fin.lastCases 0 fun i ↦ y' i), e⟫_ℝ *
        ‖x - (WithLp.equiv 2 (Fin (N + 1) → ℝ)).symm (Fin.lastCases 0 fun i ↦ y' i)‖ ^
          (-(((N : ℝ) - 1 + a) + 2)) := rfl

@[simp, grind =]
theorem thinRieszKernelDirDeriv_zero (N : ℕ) (a : ℝ) (x : EuclideanSpace ℝ (Fin (N + 1)))
    (y' : EuclideanSpace ℝ (Fin N)) : thinRieszKernelDirDeriv N a 0 x y' = 0 := by
  simp [thinRieszKernelDirDeriv_def]

private lemma measurable_thinRieszKernelDirDeriv (N : ℕ) (a : ℝ)
    (e x : EuclideanSpace ℝ (Fin (N + 1))) :
    Measurable (fun y' : EuclideanSpace ℝ (Fin N) ↦ thinRieszKernelDirDeriv N a e x y') := by
  have hsub : Continuous (fun y' : EuclideanSpace ℝ (Fin N) ↦
      x - (WithLp.equiv 2 (Fin (N + 1) → ℝ)).symm (Fin.lastCases 0 fun i ↦ y' i)) :=
    continuous_const.sub (isometry_thinEmbedAux N).continuous
  exact (measurable_const.mul (hsub.inner continuous_const).measurable).mul
    ((continuous_norm.comp hsub).measurable.pow_const _)

/-- Second directional derivative (Hessian quadratic form) of `thinRieszKernel` along `e`, given
explicitly by `α * ((α + 2) * ⟪z, e⟫_ℝ ^ 2 - ‖z‖ ^ 2 * ‖e‖ ^ 2) * ‖z‖ ^ (-(α + 4))` where
`α = N - 1 + a` and `z = x - (y', 0)`. -/
@[expose] def thinRieszKernelDirHessian (N : ℕ) (a : ℝ) (e x : EuclideanSpace ℝ (Fin (N + 1)))
    (y' : EuclideanSpace ℝ (Fin N)) : ℝ :=
  let α := (N : ℝ) - 1 + a
  let z := x - (WithLp.equiv 2 (Fin (N + 1) → ℝ)).symm (Fin.lastCases 0 fun i ↦ y' i)
  α * ((α + 2) * ⟪z, e⟫_ℝ ^ 2 - ‖z‖ ^ 2 * ‖e‖ ^ 2) * ‖z‖ ^ (-(α + 4))

theorem thinRieszKernelDirHessian_def (N : ℕ) (a : ℝ) (e x : EuclideanSpace ℝ (Fin (N + 1)))
    (y' : EuclideanSpace ℝ (Fin N)) :
    thinRieszKernelDirHessian N a e x y' =
      ((N : ℝ) - 1 + a) *
        ((((N : ℝ) - 1 + a) + 2) *
            ⟪x - (WithLp.equiv 2 (Fin (N + 1) → ℝ)).symm (Fin.lastCases 0 fun i ↦ y' i), e⟫_ℝ ^ 2 -
          ‖x - (WithLp.equiv 2 (Fin (N + 1) → ℝ)).symm (Fin.lastCases 0 fun i ↦ y' i)‖ ^ 2 *
            ‖e‖ ^ 2) *
        ‖x - (WithLp.equiv 2 (Fin (N + 1) → ℝ)).symm (Fin.lastCases 0 fun i ↦ y' i)‖ ^
          (-(((N : ℝ) - 1 + a) + 4)) := rfl

@[simp, grind =]
theorem thinRieszKernelDirHessian_zero (N : ℕ) (a : ℝ) (x : EuclideanSpace ℝ (Fin (N + 1)))
    (y' : EuclideanSpace ℝ (Fin N)) : thinRieszKernelDirHessian N a 0 x y' = 0 := by
  simp [thinRieszKernelDirHessian_def]

private lemma measurable_thinRieszKernelDirHessian (N : ℕ) (a : ℝ)
    (e x : EuclideanSpace ℝ (Fin (N + 1))) :
    Measurable (fun y' : EuclideanSpace ℝ (Fin N) ↦ thinRieszKernelDirHessian N a e x y') := by
  have hsub : Continuous (fun y' : EuclideanSpace ℝ (Fin N) ↦
      x - (WithLp.equiv 2 (Fin (N + 1) → ℝ)).symm (Fin.lastCases 0 fun i ↦ y' i)) :=
    continuous_const.sub (isometry_thinEmbedAux N).continuous
  exact (measurable_const.mul ((measurable_const.mul
      ((hsub.inner continuous_const).pow 2).measurable).sub
      (((continuous_norm.comp hsub).pow 2).measurable.mul measurable_const))).mul
    ((continuous_norm.comp hsub).measurable.pow_const _)

private lemma hasFDerivAt_thinRieszKernelDirDeriv {N : ℕ} {a : ℝ}
    {e x : EuclideanSpace ℝ (Fin (N + 1))} {y' : EuclideanSpace ℝ (Fin N)}
    (hx : x ≠ (WithLp.equiv 2 (Fin (N + 1) → ℝ)).symm (Fin.lastCases 0 fun i ↦ y' i)) :
    let α := (N : ℝ) - 1 + a
    let z := x - (WithLp.equiv 2 (Fin (N + 1) → ℝ)).symm (Fin.lastCases 0 fun i ↦ y' i)
    HasFDerivAt (fun w ↦ thinRieszKernelDirDeriv N a e w y')
      ((-α * ‖z‖ ^ (-(α + 2))) • InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (N + 1))) e +
        (α * (α + 2) * ⟪z, e⟫_ℝ * ‖z‖ ^ (-(α + 4))) •
          InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (N + 1))) z) x := by
  set α := (N : ℝ) - 1 + a
  set z₀ := (WithLp.equiv 2 (Fin (N + 1) → ℝ)).symm (Fin.lastCases 0 fun i ↦ y' i)
  set z := x - z₀
  have hlin : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin (N + 1)) ↦ -α * ⟪w - z₀, e⟫_ℝ)
      ((-α) • InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (N + 1))) e) x := by
    have h0 := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (N + 1))) e).hasFDerivAt.comp x
      ((hasFDerivAt_id x).sub_const z₀)
    have hfun : ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (N + 1))) e) ∘
        fun w ↦ w - z₀) = fun w ↦ ⟪w - z₀, e⟫_ℝ := by
      funext w; simp [InnerProductSpace.toDual_apply_apply, real_inner_comm]
    dsimp only [id_eq] at h0; rw [hfun, ContinuousLinearMap.comp_id] at h0
    simpa [smul_eq_mul] using h0.const_mul (-α)
  have hpow : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin (N + 1)) ↦ ‖w - z₀‖ ^ (-(α + 2)))
      ((-(α + 2) * ‖z‖ ^ (-(α + 4))) •
        InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (N + 1))) z) x := by
    have h4 : α + 2 + 2 = α + 4 := by ring
    simpa only [h4] using hasFDerivAt_norm_sub_rpow_neg (α + 2) hx
  have hclm :
      (-α * ⟪z, e⟫_ℝ) • ((-(α + 2) * ‖z‖ ^ (-(α + 4))) •
          InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (N + 1))) z) +
        (‖z‖ ^ (-(α + 2))) • ((-α) •
          InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (N + 1))) e) =
      (-α * ‖z‖ ^ (-(α + 2))) • InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (N + 1))) e +
        (α * (α + 2) * ⟪z, e⟫_ℝ * ‖z‖ ^ (-(α + 4))) •
          InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (N + 1))) z := by
    ext v; simp only [add_apply, smul_apply, InnerProductSpace.toDual_apply_apply, smul_eq_mul]
    ring
  dsimp only; rw [← hclm]; exact hlin.mul hpow

/-- Exact pure second coordinate partial derivative of the thin Riesz kernel away from `(y', 0)`. -/
theorem partialDeriv_partialDeriv_thinRieszKernel {N : ℕ} {a : ℝ}
    {x : EuclideanSpace ℝ (Fin (N + 1))} {y' : EuclideanSpace ℝ (Fin N)} (k : Fin (N + 1))
    (hx : x ≠ (WithLp.equiv 2 (Fin (N + 1) → ℝ)).symm (Fin.lastCases 0 fun i ↦ y' i)) :
    partialDeriv k (partialDeriv k (fun z ↦ thinRieszKernel N a z y')) x =
      ((N : ℝ) - 1 + a) *
        ((((N : ℝ) - 1 + a) + 2) *
            ((x - (WithLp.equiv 2 (Fin (N + 1) → ℝ)).symm (Fin.lastCases 0 fun i ↦ y' i)) k) ^ 2 -
          ‖x - (WithLp.equiv 2 (Fin (N + 1) → ℝ)).symm (Fin.lastCases 0 fun i ↦ y' i)‖ ^ 2) *
        ‖x - (WithLp.equiv 2 (Fin (N + 1) → ℝ)).symm (Fin.lastCases 0 fun i ↦ y' i)‖ ^
          (-(((N : ℝ) - 1 + a) + 4)) := by
  set α := (N : ℝ) - 1 + a
  set e := EuclideanSpace.single k (1 : ℝ)
  have hev : partialDeriv k (fun w ↦ thinRieszKernel N a w y') =ᶠ[𝓝 x]
      (fun w ↦ thinRieszKernelDirDeriv N a e w y') := by
    filter_upwards [isOpen_ne.mem_nhds hx] with w hw
    rw [partialDeriv_thinRieszKernel k hw, thinRieszKernelDirDeriv_def]
    simp [e, EuclideanSpace.inner_single_right]
  rw [partialDeriv_congr_nhds k hev, partialDeriv_apply,
    (hasFDerivAt_thinRieszKernelDirDeriv (a := a) (e := e) hx).fderiv]
  simp only [add_apply, smul_apply, InnerProductSpace.toDual_apply_apply, smul_eq_mul,
    e, EuclideanSpace.inner_single_right, conj_trivial, one_mul, PiLp.single_apply, ite_true]
  rw [← sq_mul_rpow_neg_add_four (α := α) (norm_pos_iff.mpr (sub_ne_zero.mpr hx))]; ring

/-- **Radial `L_a`-harmonicity of the thin Riesz kernel**: for every `N : ℕ`, `a : ℝ`,
`y' ∈ ℝ^N`, and `x ∈ ℝ^{N+1}` with `x ≠ (y', 0)` and `x_{N+1} ≠ 0`, the kernel satisfies
`Δ x K + (a / x_{N+1}) ∂_{N+1} K = 0` unconditionally under standard Lean axioms. -/
theorem thinRieszKernel_L_a_eq_zero {N : ℕ} {a : ℝ} {x : EuclideanSpace ℝ (Fin (N + 1))}
    {y' : EuclideanSpace ℝ (Fin N)}
    (hx : x ≠ (WithLp.equiv 2 (Fin (N + 1) → ℝ)).symm (Fin.lastCases 0 fun i ↦ y' i))
    (hxlast : x (Fin.last N) ≠ 0) :
    (∑ i : Fin N,
        partialDeriv i.castSucc (partialDeriv i.castSucc (fun z ↦ thinRieszKernel N a z y')) x) +
      partialDeriv (Fin.last N) (partialDeriv (Fin.last N) (fun z ↦ thinRieszKernel N a z y')) x +
      (a / x (Fin.last N)) * partialDeriv (Fin.last N) (fun z ↦ thinRieszKernel N a z y') x =
      0 := by
  set α := (N : ℝ) - 1 + a
  set z₀ := (WithLp.equiv 2 (Fin (N + 1) → ℝ)).symm (Fin.lastCases 0 fun i ↦ y' i)
  set z := x - z₀
  rw [← Fin.sum_univ_castSucc (f := fun k : Fin (N + 1) ↦
    partialDeriv k (partialDeriv k (fun w ↦ thinRieszKernel N a w y')) x)]
  have hterm : ∀ k : Fin (N + 1),
      partialDeriv k (partialDeriv k (fun w ↦ thinRieszKernel N a w y')) x =
        α * ((α + 2) * (z k) ^ 2 - ‖z‖ ^ 2) * ‖z‖ ^ (-(α + 4)) :=
    fun k ↦ partialDeriv_partialDeriv_thinRieszKernel k hx
  simp_rw [hterm, ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_sub_distrib,
    ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hnorm_sq : ∑ k : Fin (N + 1), (z k) ^ 2 = ‖z‖ ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [Real.norm_eq_abs, sq_abs]
  rw [hnorm_sq, partialDeriv_thinRieszKernel (Fin.last N) hx]
  have hzlast : z (Fin.last N) = x (Fin.last N) := by simp [z, z₀]
  change α * ((α + 2) * ‖z‖ ^ 2 - (↑(N + 1) : ℝ) * ‖z‖ ^ 2) * ‖z‖ ^ (-(α + 4)) +
    (a / x (Fin.last N)) * (-α * z (Fin.last N) * ‖z‖ ^ (-(α + 2))) = 0
  rw [hzlast]
  have hcancel : (a / x (Fin.last N)) * (-α * x (Fin.last N) * ‖z‖ ^ (-(α + 2))) =
      -a * α * ‖z‖ ^ (-(α + 2)) := by field_simp [hxlast]
  have hcoeff : α * ((α + 2) * ‖z‖ ^ 2 - (↑(N + 1) : ℝ) * ‖z‖ ^ 2) * ‖z‖ ^ (-(α + 4)) =
      α * ((α + 2) - (↑(N + 1) : ℝ)) * (‖z‖ ^ 2 * ‖z‖ ^ (-(α + 4))) := by ring
  rw [hcancel, hcoeff, sq_mul_rpow_neg_add_four (norm_pos_iff.mpr (sub_ne_zero.mpr hx))]
  dsimp only [α]; push_cast; ring

/-- **Local integrability of the thin Riesz kernel**: for every `N : ℕ`, `a < 1`, bounded
`K ⊆ ℝ^N`, and `x ∈ ℝ^{N+1}`, the kernel `y' ↦ thinRieszKernel N a x y'` is Lebesgue integrable
on `K`. -/
theorem integrableOn_thinRieszKernel_of_isBounded {N : ℕ} {a : ℝ} (ha : a < 1)
    {K : Set (EuclideanSpace ℝ (Fin N))} (hK : Bornology.IsBounded K)
    (x : EuclideanSpace ℝ (Fin (N + 1))) :
    IntegrableOn (fun y' ↦ thinRieszKernel N a x y') K volume := by
  set α := (N : ℝ) - 1 + a
  rcases le_or_gt 0 α with hα | hα
  · have hNpos : 0 < N := by exact_mod_cast (show (0 : ℝ) < N by dsimp only [α] at hα; linarith)
    set x' : EuclideanSpace ℝ (Fin N) := (WithLp.equiv 2 (Fin N → ℝ)).symm fun i ↦ x i.castSucc
    obtain ⟨R, hKR⟩ := hK.subset_ball x'
    have hs : -(Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) : ℝ) < -α := by
      rw [finrank_euclideanSpace_fin]; dsimp only [α]; linarith
    have hball : IntegrableOn (fun y' ↦ thinRieszKernel N a x y') (ball x' R) volume := by
      refine (TauCeti.integrableOn_norm_sub_rpow_ball hs x').mono'
        (measurable_thinRieszKernel N a x).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_ne_point hNpos (ball x' R) x'] with y' hy'
      rw [Real.norm_of_nonneg (thinRieszKernel_nonneg N a x y'), thinRieszKernel_def]
      exact Real.rpow_le_rpow_of_nonpos (norm_pos_iff.mpr (sub_ne_zero.mpr hy'.symm))
        (norm_proj_sub_le_norm_sub_thinEmbedAux x y') (by linarith)
    exact hball.mono_set hKR
  · obtain ⟨R, hKR⟩ := hK.subset_closedBall (0 : EuclideanSpace ℝ (Fin N))
    have hcont : Continuous (fun y' ↦ thinRieszKernel N a x y') :=
      (continuous_norm.comp
        (continuous_const.sub (isometry_thinEmbedAux N).continuous)).rpow_const
        fun _ ↦ Or.inr (by linarith)
    exact (hcont.continuousOn.integrableOn_compact (isCompact_closedBall 0 R)).mono_set hKR

end ThinRieszKernel

/-! ### Surface Riesz Potentials, Far-Field Decay, and Perron Barrier Bounds -/

section ThinRieszPotential

/-- The Caffarelli–Silvestre surface Riesz potential of a density `f` supported on `K ⊆ ℝ^N`:
`thinRieszPotential N a K f x = ∫ y' in K, f y' * thinRieszKernel N a x y'`. -/
@[expose] def thinRieszPotential (N : ℕ) (a : ℝ) (K : Set (EuclideanSpace ℝ (Fin N)))
    (f : EuclideanSpace ℝ (Fin N) → ℝ) (x : EuclideanSpace ℝ (Fin (N + 1))) : ℝ :=
  ∫ y' in K, f y' * thinRieszKernel N a x y'

theorem thinRieszPotential_def (N : ℕ) (a : ℝ) (K : Set (EuclideanSpace ℝ (Fin N)))
    (f : EuclideanSpace ℝ (Fin N) → ℝ) (x : EuclideanSpace ℝ (Fin (N + 1))) :
    thinRieszPotential N a K f x = ∫ y' in K, f y' * thinRieszKernel N a x y' := rfl

@[simp, grind =]
theorem thinRieszPotential_empty (N : ℕ) (a : ℝ) (f : EuclideanSpace ℝ (Fin N) → ℝ)
    (x : EuclideanSpace ℝ (Fin (N + 1))) : thinRieszPotential N a ∅ f x = 0 := by
  simp [thinRieszPotential_def]

@[simp, grind =]
theorem thinRieszPotential_zero (N : ℕ) (a : ℝ) (K : Set (EuclideanSpace ℝ (Fin N)))
    (x : EuclideanSpace ℝ (Fin (N + 1))) : thinRieszPotential N a K 0 x = 0 := by
  simp [thinRieszPotential_def]

@[simp, grind =]
theorem thinRieszPotential_smul (N : ℕ) (a : ℝ) (K : Set (EuclideanSpace ℝ (Fin N)))
    (c : ℝ) (f : EuclideanSpace ℝ (Fin N) → ℝ) (x : EuclideanSpace ℝ (Fin (N + 1))) :
    thinRieszPotential N a K (c • f) x = c * thinRieszPotential N a K f x := by
  simp only [thinRieszPotential_def, Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul]

/-- Constant-multiple linearity of the surface Riesz potential. -/
theorem thinRieszPotential_const_mul (N : ℕ) (a : ℝ) (K : Set (EuclideanSpace ℝ (Fin N)))
    (c : ℝ) (f : EuclideanSpace ℝ (Fin N) → ℝ) (x : EuclideanSpace ℝ (Fin (N + 1))) :
    thinRieszPotential N a K (fun y' ↦ c * f y') x = c * thinRieszPotential N a K f x :=
  thinRieszPotential_smul N a K c f x

/-- Nonnegativity of the surface Riesz potential of a nonnegative density on a measurable set. -/
theorem thinRieszPotential_nonneg {N : ℕ} {a : ℝ} {K : Set (EuclideanSpace ℝ (Fin N))}
    {f : EuclideanSpace ℝ (Fin N) → ℝ} (hK : MeasurableSet K) (hf : ∀ y' ∈ K, 0 ≤ f y')
    (x : EuclideanSpace ℝ (Fin (N + 1))) : 0 ≤ thinRieszPotential N a K f x :=
  setIntegral_nonneg hK fun y' hy' ↦ mul_nonneg (hf y' hy') (thinRieszKernel_nonneg N a x y')

/-- Vertical symmetry of the surface Riesz potential across `{x_{N+1} = 0}`. -/
@[simp, grind =]
theorem thinRieszPotential_reflectVertical (N : ℕ) (a : ℝ) (K : Set (EuclideanSpace ℝ (Fin N)))
    (f : EuclideanSpace ℝ (Fin N) → ℝ) (x : EuclideanSpace ℝ (Fin (N + 1))) :
    thinRieszPotential N a K f
      (WithLp.toLp 2 (Fin.lastCases (-x (Fin.last N)) fun i ↦ x i.castSucc)) =
      thinRieszPotential N a K f x := by
  simp only [thinRieszPotential_def, thinRieszKernel_reflectVertical]

/-- Integrability of the surface Riesz potential integrand in the far-field region
`max (2 * R) 1 ≤ ‖x‖`. -/
theorem integrableOn_thinRieszKernel_mul_of_norm_ge {N : ℕ} {a R M : ℝ}
    {K : Set (EuclideanSpace ℝ (Fin N))} {f : EuclideanSpace ℝ (Fin N) → ℝ}
    {x : EuclideanSpace ℝ (Fin (N + 1))}
    (hK_meas : MeasurableSet K) (hKR : K ⊆ closedBall (0 : EuclideanSpace ℝ (Fin N)) R)
    (hf_meas : AEStronglyMeasurable f (volume.restrict K))
    (hf_bound : ∀ y' ∈ K, |f y'| ≤ M) (hα : 0 ≤ (N : ℝ) - 1 + a) (hx : max (2 * R) 1 ≤ ‖x‖) :
    IntegrableOn (fun y' ↦ f y' * thinRieszKernel N a x y') K volume := by
  have hK_fin : volume K < ⊤ :=
    (measure_mono hKR).trans_lt (isCompact_closedBall 0 R).measure_lt_top
  refine (integrableOn_const (C := M * (‖x‖ / 2) ^ (-((N : ℝ) - 1 + a)))
    (hs := hK_fin.ne)).mono' (hf_meas.mul (measurable_thinRieszKernel N a x).aestronglyMeasurable)
    ?_
  filter_upwards [ae_restrict_mem hK_meas] with y' hy'
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (thinRieszKernel_nonneg N a x y')]
  exact mul_le_mul (hf_bound y' hy') (thinRieszKernel_le_of_norm_ge (hKR hy') hx hα)
    (thinRieszKernel_nonneg N a x y') ((abs_nonneg _).trans (hf_bound y' hy'))

/-- **Uniform far-field decay bound for surface Riesz potentials**: if `K ⊆ closedBall 0 R` is
measurable, `f` is a.e. strongly measurable on `K` with `|f| ≤ M` on `K`, and `0 ≤ N - 1 + a`,
then for `‖x‖ ≥ max (2 * R) 1`,
`|thinRieszPotential N a K f x| ≤ (2 ^ (N - 1 + a) * M * volume.real K) * ‖x‖ ^ (-(N - 1 + a))`. -/
theorem abs_thinRieszPotential_le {N : ℕ} {a R M : ℝ}
    {K : Set (EuclideanSpace ℝ (Fin N))} {f : EuclideanSpace ℝ (Fin N) → ℝ}
    {x : EuclideanSpace ℝ (Fin (N + 1))}
    (hK_meas : MeasurableSet K) (hKR : K ⊆ closedBall (0 : EuclideanSpace ℝ (Fin N)) R)
    (hf_meas : AEStronglyMeasurable f (volume.restrict K))
    (hf_bound : ∀ y' ∈ K, |f y'| ≤ M) (hα : 0 ≤ (N : ℝ) - 1 + a) (hx : max (2 * R) 1 ≤ ‖x‖) :
    |thinRieszPotential N a K f x| ≤
      (2 ^ ((N : ℝ) - 1 + a) * M * volume.real K) * ‖x‖ ^ (-((N : ℝ) - 1 + a)) := by
  have hle := abs_setIntegral_mul_le_of_bound hK_meas hKR hf_meas (measurable_thinRieszKernel N a x)
    hf_bound fun y' hy' ↦ by
      rw [abs_of_nonneg (thinRieszKernel_nonneg N a x y')]
      exact thinRieszKernel_le_of_norm_ge (hKR hy') hx hα
  rw [thinRieszPotential_def]; rw [half_rpow_neg ‖x‖ _ (norm_nonneg x)] at hle; linarith

/-- **Uniform vanishing at infinity of surface Riesz potentials**: under bounded measurable
support `K ⊆ closedBall 0 R`, bounded a.e. strongly measurable density `f`, and `0 < N - 1 + a`,
`thinRieszPotential N a K f x → 0` uniformly as `‖x‖ → ∞`. -/
theorem tendsto_thinRieszPotential_atTop {N : ℕ} {a R M : ℝ}
    {K : Set (EuclideanSpace ℝ (Fin N))} {f : EuclideanSpace ℝ (Fin N) → ℝ}
    (hK_meas : MeasurableSet K) (hKR : K ⊆ closedBall (0 : EuclideanSpace ℝ (Fin N)) R)
    (hf_meas : AEStronglyMeasurable f (volume.restrict K))
    (hf_bound : ∀ y' ∈ K, |f y'| ≤ M) (hα : 0 < (N : ℝ) - 1 + a) :
    Tendsto (thinRieszPotential N a K f) (Filter.comap norm atTop) (𝓝 0) := by
  set C := 2 ^ ((N : ℝ) - 1 + a) * M * volume.real K
  have hlim : Tendsto (fun x : EuclideanSpace ℝ (Fin (N + 1)) ↦
      C * ‖x‖ ^ (-((N : ℝ) - 1 + a))) (Filter.comap norm atTop) (𝓝 0) := by
    simpa only [mul_zero, Function.comp_def] using
      ((tendsto_rpow_neg_atTop hα).const_mul C).comp (tendsto_comap (f := norm))
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [tendsto_comap.eventually (Filter.eventually_ge_atTop (max (2 * R) 1))] with x hx
  rw [Real.norm_eq_abs]; exact abs_thinRieszPotential_le hK_meas hKR hf_meas hf_bound hα.le hx

/-- **Positive lower bound for the Perron Riesz barrier** on `closedBall 0 R × {0}`: for measurable
`Ω ⊆ closedBall 0 R`, `a < 1`, `0 ≤ N - 1 + a`, `0 ≤ c`, and `x' ∈ closedBall 0 R`, the surface
potential of the constant density `c` on `Ω` is bounded below by
`c * (2 * R) ^ (-(N - 1 + a)) * volume.real Ω`. -/
theorem le_thinRieszPotential_const_of_mem_closedBall {N : ℕ} {a R c : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} {x' : EuclideanSpace ℝ (Fin N)}
    (hΩ_meas : MeasurableSet Ω) (hΩR : Ω ⊆ closedBall (0 : EuclideanSpace ℝ (Fin N)) R)
    (ha : a < 1) (hα : 0 ≤ (N : ℝ) - 1 + a) (hc : 0 ≤ c)
    (hx' : x' ∈ closedBall (0 : EuclideanSpace ℝ (Fin N)) R) :
    c * (2 * R) ^ (-((N : ℝ) - 1 + a)) * volume.real Ω ≤
      thinRieszPotential N a Ω (fun _ ↦ c)
        ((WithLp.equiv 2 (Fin (N + 1) → ℝ)).symm (Fin.lastCases 0 fun i ↦ x' i)) := by
  have hNpos : 0 < N := by exact_mod_cast (show (0 : ℝ) < N by linarith)
  have hΩ_fin : volume Ω < ⊤ :=
    (measure_mono hΩR).trans_lt (isCompact_closedBall 0 R).measure_lt_top
  set x := (WithLp.equiv 2 (Fin (N + 1) → ℝ)).symm (Fin.lastCases 0 fun i ↦ x' i)
  have hint :=
    (integrableOn_thinRieszKernel_of_isBounded ha (isBounded_closedBall.subset hΩR) x).const_mul c
  have hmono : ∫ _ in Ω, c * (2 * R) ^ (-((N : ℝ) - 1 + a)) ≤
      ∫ y' in Ω, c * thinRieszKernel N a x y' := by
    refine setIntegral_mono_ae_restrict (integrableOn_const hΩ_fin.ne) hint ?_
    filter_upwards [ae_restrict_mem hΩ_meas, ae_restrict_ne_point hNpos Ω x'] with y' hy' hyx
    refine mul_le_mul_of_nonneg_left ?_ hc
    rw [thinRieszKernel_def, norm_thinEmbedAux_sub]
    have hxR : ‖x'‖ ≤ R := by simpa [mem_closedBall_zero_iff] using hx'
    have hyR : ‖y'‖ ≤ R := by simpa [mem_closedBall_zero_iff] using hΩR hy'
    exact Real.rpow_le_rpow_of_nonpos (norm_pos_iff.mpr (sub_ne_zero.mpr hyx.symm))
      ((norm_sub_le x' y').trans (by linarith)) (by linarith)
  rwa [setIntegral_const, smul_eq_mul, mul_comm] at hmono

/-- **Perron barrier domination**: on any nonempty open bounded set `Ω ⊆ closedBall 0 R`, for any
`a < 1` with `0 ≤ N - 1 + a` and any target height `M : ℝ`, there exists `c > 0` such that the
constant-density surface Riesz potential on `Ω` is at least `M` everywhere on `closedBall 0 R × {0}`
(and in particular on `Ω × {0}`). -/
theorem exists_pos_le_thinRieszPotential_const {N : ℕ} {a R : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ_open : IsOpen Ω) (hΩ_ne : Ω.Nonempty)
    (hΩR : Ω ⊆ closedBall (0 : EuclideanSpace ℝ (Fin N)) R)
    (ha : a < 1) (hα : 0 ≤ (N : ℝ) - 1 + a) (M : ℝ) :
    ∃ c > 0, ∀ x' ∈ closedBall (0 : EuclideanSpace ℝ (Fin N)) R,
      M ≤ thinRieszPotential N a Ω (fun _ ↦ c)
        ((WithLp.equiv 2 (Fin (N + 1) → ℝ)).symm (Fin.lastCases 0 fun i ↦ x' i)) := by
  have hNpos : 0 < N := by exact_mod_cast (show (0 : ℝ) < N by linarith)
  have : Nonempty (Fin N) := ⟨⟨0, hNpos⟩⟩
  have hΩ_pos : 0 < volume Ω := hΩ_open.measure_pos volume hΩ_ne
  have hΩ_lt : volume Ω < ⊤ :=
    (measure_mono hΩR).trans_lt (isCompact_closedBall 0 R).measure_lt_top
  have hR_pos : 0 < R := by
    by_contra hR; push Not at hR
    have hsub : closedBall (0 : EuclideanSpace ℝ (Fin N)) R ⊆ {0} := fun z hz ↦ by
      simp only [mem_closedBall_zero_iff] at hz
      exact mem_singleton_iff.mpr (norm_eq_zero.mp (le_antisymm (hz.trans hR) (norm_nonneg z)))
    exact hΩ_pos.ne' (measure_mono_null (hΩR.trans hsub) (measure_singleton 0))
  set K₀ := (2 * R) ^ (-((N : ℝ) - 1 + a)) * volume.real Ω
  have hK₀_pos : 0 < K₀ :=
    mul_pos (Real.rpow_pos_of_pos (by linarith) _) (ENNReal.toReal_pos hΩ_pos.ne' hΩ_lt.ne)
  refine ⟨max 1 (M / K₀), lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun x' hx' ↦ ?_⟩
  have hlow := le_thinRieszPotential_const_of_mem_closedBall (c := max 1 (M / K₀))
    hΩ_open.measurableSet hΩR ha hα (le_trans zero_le_one (le_max_left _ _)) hx'
  calc
    M = (M / K₀) * K₀ := (div_mul_cancel₀ M hK₀_pos.ne').symm
    _ ≤ max 1 (M / K₀) * K₀ := mul_le_mul_of_nonneg_right (le_max_right _ _) hK₀_pos.le
    _ = max 1 (M / K₀) * (2 * R) ^ (-((N : ℝ) - 1 + a)) * volume.real Ω := by dsimp only [K₀]; ring
    _ ≤ thinRieszPotential N a Ω (fun _ ↦ max 1 (M / K₀))
          ((WithLp.equiv 2 (Fin (N + 1) → ℝ)).symm (Fin.lastCases 0 fun i ↦ x' i)) := hlow

end ThinRieszPotential

/-! ### Directional Derivatives, Explicit Hessian, and Second-Difference Far-Field Bounds -/

section ThinRieszHessian

/-- Exact first directional derivative of `thinRieszKernel` along `e` at `t₀`, provided
`x + t₀ • e ≠ (y', 0)`. -/
theorem hasDerivAt_thinRieszKernel_dir {N : ℕ} {a t₀ : ℝ}
    {e x : EuclideanSpace ℝ (Fin (N + 1))} {y' : EuclideanSpace ℝ (Fin N)}
    (hx : x + t₀ • e ≠ (WithLp.equiv 2 (Fin (N + 1) → ℝ)).symm (Fin.lastCases 0 fun i ↦ y' i)) :
    HasDerivAt (fun t : ℝ ↦ thinRieszKernel N a (x + t • e) y')
      (thinRieszKernelDirDeriv N a e (x + t₀ • e) y') t₀ := by
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • e) e t₀ := by
    simpa using ((hasDerivAt_id t₀).smul_const e).const_add x
  refine ((hasFDerivAt_thinRieszKernel (a := a) hx).comp_hasDerivAt t₀ hline).congr_deriv ?_
  simp only [thinRieszKernelDirDeriv_def, smul_apply, InnerProductSpace.toDual_apply_apply,
    smul_eq_mul]; ring

/-- Exact second directional derivative of `thinRieszKernel` along `e` at `t₀`, provided
`x + t₀ • e ≠ (y', 0)`. -/
theorem hasDerivAt_thinRieszKernelDirDeriv_dir {N : ℕ} {a t₀ : ℝ}
    {e x : EuclideanSpace ℝ (Fin (N + 1))} {y' : EuclideanSpace ℝ (Fin N)}
    (hx : x + t₀ • e ≠ (WithLp.equiv 2 (Fin (N + 1) → ℝ)).symm (Fin.lastCases 0 fun i ↦ y' i)) :
    HasDerivAt (fun t : ℝ ↦ thinRieszKernelDirDeriv N a e (x + t • e) y')
      (thinRieszKernelDirHessian N a e (x + t₀ • e) y') t₀ := by
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • e) e t₀ := by
    simpa using ((hasDerivAt_id t₀).smul_const e).const_add x
  set α := (N : ℝ) - 1 + a
  set z := (x + t₀ • e) - (WithLp.equiv 2 (Fin (N + 1) → ℝ)).symm (Fin.lastCases 0 fun i ↦ y' i)
  refine ((hasFDerivAt_thinRieszKernelDirDeriv (a := a) (e := e) hx).comp_hasDerivAt t₀
    hline).congr_deriv ?_
  simp only [thinRieszKernelDirHessian_def, add_apply, smul_apply,
    InnerProductSpace.toDual_apply_apply, smul_eq_mul, real_inner_self_eq_norm_sq]
  change (-α * ‖z‖ ^ (-(α + 2))) * ‖e‖ ^ 2 +
      α * (α + 2) * ⟪z, e⟫_ℝ * ‖z‖ ^ (-(α + 4)) * ⟪z, e⟫_ℝ =
    α * ((α + 2) * ⟪z, e⟫_ℝ ^ 2 - ‖z‖ ^ 2 * ‖e‖ ^ 2) * ‖z‖ ^ (-(α + 4))
  rw [← sq_mul_rpow_neg_add_four (α := α) (norm_pos_iff.mpr (sub_ne_zero.mpr hx))]; ring

/-- Pointwise bound on `|thinRieszKernelDirDeriv|` away from the pole `(y', 0)`. -/
theorem abs_thinRieszKernelDirDeriv_le {N : ℕ} {a : ℝ}
    {e x : EuclideanSpace ℝ (Fin (N + 1))} {y' : EuclideanSpace ℝ (Fin N)}
    (hx : x ≠ (WithLp.equiv 2 (Fin (N + 1) → ℝ)).symm (Fin.lastCases 0 fun i ↦ y' i)) :
    |thinRieszKernelDirDeriv N a e x y'| ≤
      |(N : ℝ) - 1 + a| * ‖e‖ *
        ‖x - (WithLp.equiv 2 (Fin (N + 1) → ℝ)).symm (Fin.lastCases 0 fun i ↦ y' i)‖ ^
          (-((N : ℝ) + a)) := by
  set α := (N : ℝ) - 1 + a
  set z := x - (WithLp.equiv 2 (Fin (N + 1) → ℝ)).symm (Fin.lastCases 0 fun i ↦ y' i)
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
  rw [thinRieszKernelDirDeriv_def, abs_mul, abs_mul, abs_neg,
    abs_of_nonneg (Real.rpow_nonneg (norm_nonneg z) _)]
  have hcs : |⟪z, e⟫_ℝ| ≤ ‖z‖ * ‖e‖ := abs_real_inner_le_norm z e
  have hpow : ‖z‖ * ‖z‖ ^ (-(α + 2)) = ‖z‖ ^ (-((N : ℝ) + a)) := by
    conv_lhs => arg 1; rw [← Real.rpow_one ‖z‖]
    rw [← Real.rpow_add hz_pos]; congr 1; dsimp only [α]; ring
  calc
    |α| * |⟪z, e⟫_ℝ| * ‖z‖ ^ (-(α + 2)) ≤ |α| * (‖z‖ * ‖e‖) * ‖z‖ ^ (-(α + 2)) := by gcongr
    _ = |α| * ‖e‖ * (‖z‖ * ‖z‖ ^ (-(α + 2))) := by ring
    _ = |α| * ‖e‖ * ‖z‖ ^ (-((N : ℝ) + a)) := by rw [hpow]

private lemma abs_thinRieszKernelDirHessian_le_max {N : ℕ} {a : ℝ}
    {e x : EuclideanSpace ℝ (Fin (N + 1))} {y' : EuclideanSpace ℝ (Fin N)}
    (hx : x ≠ (WithLp.equiv 2 (Fin (N + 1) → ℝ)).symm (Fin.lastCases 0 fun i ↦ y' i)) :
    |thinRieszKernelDirHessian N a e x y'| ≤
      |(N : ℝ) - 1 + a| * max ((N : ℝ) + a) (max 1 (1 - ((N : ℝ) + a))) * ‖e‖ ^ 2 *
        ‖x - (WithLp.equiv 2 (Fin (N + 1) → ℝ)).symm (Fin.lastCases 0 fun i ↦ y' i)‖ ^
          (-((N : ℝ) + 1 + a)) := by
  set α := (N : ℝ) - 1 + a
  set z := x - (WithLp.equiv 2 (Fin (N + 1) → ℝ)).symm (Fin.lastCases 0 fun i ↦ y' i)
  set K := max ((N : ℝ) + a) (max 1 (1 - ((N : ℝ) + a)))
  have hcs_sq := sq_real_inner_le z e
  have hmid : |(α + 2) * ⟪z, e⟫_ℝ ^ 2 - ‖z‖ ^ 2 * ‖e‖ ^ 2| ≤ K * (‖z‖ ^ 2 * ‖e‖ ^ 2) := by
    have hk1 : (N : ℝ) + a ≤ K := le_max_left _ _
    have hk2 : 1 ≤ K := (le_max_left _ _).trans (le_max_right _ _)
    have hk3 : 1 - ((N : ℝ) + a) ≤ K := (le_max_right _ _).trans (le_max_right _ _)
    rcases le_total 0 (α + 2) with _hα2 | _hα2 <;>
      exact abs_le.mpr ⟨by nlinarith [sq_nonneg ⟪z, e⟫_ℝ], by nlinarith [sq_nonneg ⟪z, e⟫_ℝ]⟩
  have hα2 : α + 2 = (N : ℝ) + 1 + a := by dsimp only [α]; ring
  rw [thinRieszKernelDirHessian_def, abs_mul, abs_mul,
    abs_of_nonneg (Real.rpow_nonneg (norm_nonneg z) _)]
  calc
    |α| * |(α + 2) * ⟪z, e⟫_ℝ ^ 2 - ‖z‖ ^ 2 * ‖e‖ ^ 2| * ‖z‖ ^ (-(α + 4))
        ≤ |α| * (K * (‖z‖ ^ 2 * ‖e‖ ^ 2)) * ‖z‖ ^ (-(α + 4)) := by gcongr
    _ = |α| * K * ‖e‖ ^ 2 * (‖z‖ ^ 2 * ‖z‖ ^ (-(α + 4))) := by ring
    _ = |α| * K * ‖e‖ ^ 2 * ‖z‖ ^ (-((N : ℝ) + 1 + a)) := by
      rw [sq_mul_rpow_neg_add_four (norm_pos_iff.mpr (sub_ne_zero.mpr hx)), hα2]

/-- Sharp pointwise bound on `|thinRieszKernelDirHessian|` away from `(y', 0)` for
`0 ≤ N - 1 + a`. -/
theorem abs_thinRieszKernelDirHessian_le {N : ℕ} {a : ℝ}
    {e x : EuclideanSpace ℝ (Fin (N + 1))} {y' : EuclideanSpace ℝ (Fin N)}
    (hx : x ≠ (WithLp.equiv 2 (Fin (N + 1) → ℝ)).symm (Fin.lastCases 0 fun i ↦ y' i))
    (hα : 0 ≤ (N : ℝ) - 1 + a) :
    |thinRieszKernelDirHessian N a e x y'| ≤
      ((N : ℝ) - 1 + a) * ((N : ℝ) + a) * ‖e‖ ^ 2 *
        ‖x - (WithLp.equiv 2 (Fin (N + 1) → ℝ)).symm (Fin.lastCases 0 fun i ↦ y' i)‖ ^
          (-((N : ℝ) + 1 + a)) := by
  have hmax : max ((N : ℝ) + a) (max 1 (1 - ((N : ℝ) + a))) = (N : ℝ) + a :=
    max_eq_left (max_le (by linarith) (by linarith))
  simpa only [abs_of_nonneg hα, hmax] using
    abs_thinRieszKernelDirHessian_le_max (a := a) (e := e) hx

/-- Sharp far-field kernel Hessian bound for `y' ∈ closedBall 0 R`, `max (2 * R) 1 ≤ ‖x‖`, and
`0 ≤ N - 1 + a`. -/
theorem abs_thinRieszKernelDirHessian_le_of_norm_ge {N : ℕ} {a R : ℝ}
    {e x : EuclideanSpace ℝ (Fin (N + 1))} {y' : EuclideanSpace ℝ (Fin N)}
    (hy' : y' ∈ closedBall (0 : EuclideanSpace ℝ (Fin N)) R)
    (hx : max (2 * R) 1 ≤ ‖x‖) (hα : 0 ≤ (N : ℝ) - 1 + a) :
    |thinRieszKernelDirHessian N a e x y'| ≤
      (2 ^ ((N : ℝ) + 1 + a) * ((N : ℝ) - 1 + a) * ((N : ℝ) + a)) * ‖e‖ ^ 2 *
        ‖x‖ ^ (-((N : ℝ) + 1 + a)) := by
  have hx2 : 0 < ‖x‖ / 2 := by linarith [le_trans (le_max_right _ _) hx]
  have hge := norm_sub_thinEmbedAux_ge_half hy' hx
  have h1 := abs_thinRieszKernelDirHessian_le (e := e)
    (sub_ne_zero.mp (norm_pos_iff.mp (lt_of_lt_of_le hx2 hge))) hα
  have h2 := Real.rpow_le_rpow_of_nonpos hx2 hge (show -((N : ℝ) + 1 + a) ≤ 0 by linarith)
  have hα1 : 0 ≤ (N : ℝ) + a := by linarith
  calc
    |thinRieszKernelDirHessian N a e x y'|
        ≤ ((N : ℝ) - 1 + a) * ((N : ℝ) + a) * ‖e‖ ^ 2 * (‖x‖ / 2) ^ (-((N : ℝ) + 1 + a)) :=
          h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
    _ = (2 ^ ((N : ℝ) + 1 + a) * ((N : ℝ) - 1 + a) * ((N : ℝ) + a)) * ‖e‖ ^ 2 *
          ‖x‖ ^ (-((N : ℝ) + 1 + a)) := by rw [half_rpow_neg ‖x‖ _ (norm_nonneg x)]; ring

private lemma norm_add_smul_ne_and_rpow_le {N : ℕ} {R t₀ t : ℝ} (β : ℝ)
    {e x : EuclideanSpace ℝ (Fin (N + 1))} {y' : EuclideanSpace ℝ (Fin N)}
    (hy' : y' ∈ closedBall (0 : EuclideanSpace ℝ (Fin N)) R) (hx : R < ‖x + t₀ • e‖)
    (ht : t ∈ ball t₀ (((‖x + t₀ • e‖ - R) / 2) / (‖e‖ + 1))) :
    x + t • e ≠ (WithLp.equiv 2 (Fin (N + 1) → ℝ)).symm (Fin.lastCases 0 fun i ↦ y' i) ∧
      ‖(x + t • e) - (WithLp.equiv 2 (Fin (N + 1) → ℝ)).symm (Fin.lastCases 0 fun i ↦ y' i)‖ ^
          (-β) ≤
        max (((‖x + t₀ • e‖ - R) / 2) ^ (-β))
          ((‖x + t₀ • e‖ + (‖x + t₀ • e‖ - R) / 2 + R) ^ (-β)) := by
  have hr : 0 < (‖x + t₀ • e‖ - R) / 2 := by linarith
  have hb := norm_add_smul_sub_thinEmbedAux_bounds hy' ht
  exact ⟨sub_ne_zero.mp (norm_pos_iff.mp (lt_of_lt_of_le hr hb.1)),
    norm_rpow_neg_le_of_mem_Icc hr hb.1 hb.2⟩

/-- **First directional derivative under the integral sign** for the surface Riesz potential,
valid whenever `K ⊆ closedBall 0 R` and `R < ‖x + t₀ • e‖`. -/
theorem hasDerivAt_thinRieszPotential_dir {N : ℕ} {a R M t₀ : ℝ}
    {K : Set (EuclideanSpace ℝ (Fin N))} {f : EuclideanSpace ℝ (Fin N) → ℝ}
    {e x : EuclideanSpace ℝ (Fin (N + 1))}
    (hK_meas : MeasurableSet K) (hKR : K ⊆ closedBall (0 : EuclideanSpace ℝ (Fin N)) R)
    (hf_meas : AEStronglyMeasurable f (volume.restrict K))
    (hf_bound : ∀ y' ∈ K, |f y'| ≤ M) (hx : R < ‖x + t₀ • e‖) :
    HasDerivAt (fun t : ℝ ↦ thinRieszPotential N a K f (x + t • e))
      (∫ y' in K, f y' * thinRieszKernelDirDeriv N a e (x + t₀ • e) y') t₀ := by
  set r := (‖x + t₀ • e‖ - R) / 2; set r_max := ‖x + t₀ • e‖ + r + R
  have hε : 0 < r / (‖e‖ + 1) := div_pos (by dsimp [r]; linarith) (by linarith [norm_nonneg e])
  refine hasDerivAt_setIntegral_of_thinBall_bound hK_meas hKR hf_meas hf_bound hx
    (fun z ↦ measurable_thinRieszKernel N a z)
    (measurable_thinRieszKernelDirDeriv N a e (x + t₀ • e))
    ⟨max (r ^ (-((N : ℝ) - 1 + a))) (r_max ^ (-((N : ℝ) - 1 + a))), fun y' hy' ↦ by
      rw [abs_of_nonneg (thinRieszKernel_nonneg N a _ y'), thinRieszKernel_def]
      exact (norm_add_smul_ne_and_rpow_le _ (hKR hy') hx (mem_ball_self hε)).2⟩
    ⟨|(N : ℝ) - 1 + a| * ‖e‖ * max (r ^ (-((N : ℝ) + a))) (r_max ^ (-((N : ℝ) + a))),
      fun y' hy' t ht ↦ by
        obtain ⟨hne, hle⟩ := norm_add_smul_ne_and_rpow_le ((N : ℝ) + a) (hKR hy') hx ht
        exact (abs_thinRieszKernelDirDeriv_le (a := a) (e := e) hne).trans
          (mul_le_mul_of_nonneg_left hle (mul_nonneg (abs_nonneg _) (norm_nonneg _)))⟩
    fun y' hy' t ht ↦ hasDerivAt_thinRieszKernel_dir
      (norm_add_smul_ne_and_rpow_le 0 (hKR hy') hx ht).1

/-- **Second directional derivative under the integral sign** for the surface Riesz potential,
valid whenever `K ⊆ closedBall 0 R` and `R < ‖x + t₀ • e‖`. -/
theorem hasDerivAt_thinRieszPotential_dir_deriv {N : ℕ} {a R M t₀ : ℝ}
    {K : Set (EuclideanSpace ℝ (Fin N))} {f : EuclideanSpace ℝ (Fin N) → ℝ}
    {e x : EuclideanSpace ℝ (Fin (N + 1))}
    (hK_meas : MeasurableSet K) (hKR : K ⊆ closedBall (0 : EuclideanSpace ℝ (Fin N)) R)
    (hf_meas : AEStronglyMeasurable f (volume.restrict K))
    (hf_bound : ∀ y' ∈ K, |f y'| ≤ M) (hx : R < ‖x + t₀ • e‖) :
    HasDerivAt
      (fun t : ℝ ↦ ∫ y' in K, f y' * thinRieszKernelDirDeriv N a e (x + t • e) y')
      (∫ y' in K, f y' * thinRieszKernelDirHessian N a e (x + t₀ • e) y') t₀ := by
  set r := (‖x + t₀ • e‖ - R) / 2; set r_max := ‖x + t₀ • e‖ + r + R
  have hε : 0 < r / (‖e‖ + 1) := div_pos (by dsimp [r]; linarith) (by linarith [norm_nonneg e])
  refine hasDerivAt_setIntegral_of_thinBall_bound hK_meas hKR hf_meas hf_bound hx
    (fun z ↦ measurable_thinRieszKernelDirDeriv N a e z)
    (measurable_thinRieszKernelDirHessian N a e (x + t₀ • e))
    ⟨|(N : ℝ) - 1 + a| * ‖e‖ * max (r ^ (-((N : ℝ) + a))) (r_max ^ (-((N : ℝ) + a))),
      fun y' hy' ↦ by
        obtain ⟨hne, hle⟩ :=
          norm_add_smul_ne_and_rpow_le ((N : ℝ) + a) (hKR hy') hx (mem_ball_self hε)
        exact (abs_thinRieszKernelDirDeriv_le (a := a) (e := e) hne).trans
          (mul_le_mul_of_nonneg_left hle (mul_nonneg (abs_nonneg _) (norm_nonneg _)))⟩
    ⟨|(N : ℝ) - 1 + a| * max ((N : ℝ) + a) (max 1 (1 - ((N : ℝ) + a))) * ‖e‖ ^ 2 *
        max (r ^ (-((N : ℝ) + 1 + a))) (r_max ^ (-((N : ℝ) + 1 + a))),
      fun y' hy' t ht ↦ by
        obtain ⟨hne, hle⟩ := norm_add_smul_ne_and_rpow_le ((N : ℝ) + 1 + a) (hKR hy') hx ht
        exact (abs_thinRieszKernelDirHessian_le_max (a := a) (e := e) hne).trans
          (mul_le_mul_of_nonneg_left hle (by positivity))⟩
    fun y' hy' t ht ↦ hasDerivAt_thinRieszKernelDirDeriv_dir
      (norm_add_smul_ne_and_rpow_le 0 (hKR hy') hx ht).1

/-- **Sharp `O(‖x‖ ^ (-(N + 1 + a)))` Hessian decay** of surface Riesz potentials in the
far-field region `max (2 * R) 1 ≤ ‖x‖`. -/
theorem abs_thinRieszPotentialDirHessian_le {N : ℕ} {a R M : ℝ}
    {K : Set (EuclideanSpace ℝ (Fin N))} {f : EuclideanSpace ℝ (Fin N) → ℝ}
    {e x : EuclideanSpace ℝ (Fin (N + 1))}
    (hK_meas : MeasurableSet K) (hKR : K ⊆ closedBall (0 : EuclideanSpace ℝ (Fin N)) R)
    (hf_meas : AEStronglyMeasurable f (volume.restrict K))
    (hf_bound : ∀ y' ∈ K, |f y'| ≤ M) (hα : 0 ≤ (N : ℝ) - 1 + a) (hx : max (2 * R) 1 ≤ ‖x‖) :
    |∫ y' in K, f y' * thinRieszKernelDirHessian N a e x y'| ≤
      (2 ^ ((N : ℝ) + 1 + a) * ((N : ℝ) - 1 + a) * ((N : ℝ) + a) * M * volume.real K) *
        ‖e‖ ^ 2 * ‖x‖ ^ (-((N : ℝ) + 1 + a)) := by
  have hle := abs_setIntegral_mul_le_of_bound hK_meas hKR hf_meas
    (measurable_thinRieszKernelDirHessian N a e x) hf_bound
    fun y' hy' ↦ abs_thinRieszKernelDirHessian_le_of_norm_ge (hKR hy') hx hα
  linarith

/-- **Second-difference far-field bound** for surface Riesz potentials: whenever
`K ⊆ closedBall 0 R` is measurable, `f` is a.e. strongly measurable with `|f| ≤ M` on `K`,
`0 ≤ N - 1 + a`, and `max (2 * R) 1 ≤ ‖x‖ - ‖h‖`, the centered second difference decays at rate
`O(‖h‖ ^ 2 * (‖x‖ - ‖h‖) ^ (-(N + 1 + a)))`. -/
theorem abs_secondDiff_thinRieszPotential_le {N : ℕ} {a R M : ℝ}
    {K : Set (EuclideanSpace ℝ (Fin N))} {f : EuclideanSpace ℝ (Fin N) → ℝ}
    {x h : EuclideanSpace ℝ (Fin (N + 1))}
    (hK_meas : MeasurableSet K) (hKR : K ⊆ closedBall (0 : EuclideanSpace ℝ (Fin N)) R)
    (hf_meas : AEStronglyMeasurable f (volume.restrict K))
    (hf_bound : ∀ y' ∈ K, |f y'| ≤ M) (hα : 0 ≤ (N : ℝ) - 1 + a)
    (hx : max (2 * R) 1 ≤ ‖x‖ - ‖h‖) :
    |thinRieszPotential N a K f (x + h) - 2 * thinRieszPotential N a K f x +
        thinRieszPotential N a K f (x - h)| ≤
      2 * (2 ^ ((N : ℝ) + 1 + a) * ((N : ℝ) - 1 + a) * ((N : ℝ) + a) * M * volume.real K) *
        ‖h‖ ^ 2 * (‖x‖ - ‖h‖) ^ (-((N : ℝ) + 1 + a)) := by
  rcases K.eq_empty_or_nonempty with rfl | ⟨y₀, hy₀⟩
  · simp
  have hM_nonneg : 0 ≤ M := (abs_nonneg _).trans (hf_bound y₀ hy₀)
  have hnorm_ge : ∀ t ∈ Icc (-1 : ℝ) 1, ‖x‖ - ‖h‖ ≤ ‖x + t • h‖ := fun t ht ↦ by
    have habs : |t| ≤ 1 := abs_le.mpr ht
    have htri := norm_sub_norm_le x (-(t • h))
    rw [sub_neg_eq_add, norm_neg, norm_smul, Real.norm_eq_abs] at htri; nlinarith [norm_nonneg h]
  have hgtR : ∀ t ∈ Icc (-1 : ℝ) 1, R < ‖x + t • h‖ := fun t ht ↦ by
    have h1 := hx.trans (hnorm_ge t ht)
    linarith [le_trans (le_max_left _ _) h1, le_trans (le_max_right _ _) h1]
  set C := 2 ^ ((N : ℝ) + 1 + a) * ((N : ℝ) - 1 + a) * ((N : ℝ) + a) * M * volume.real K
  have hC_nonneg : 0 ≤ C := by
    dsimp only [C]; have : 0 ≤ (N : ℝ) + a := by linarith
    positivity
  have hpos_xh : 0 < ‖x‖ - ‖h‖ := lt_of_lt_of_le zero_lt_one (le_trans (le_max_right _ _) hx)
  have hB : 0 ≤ C * ‖h‖ ^ 2 * (‖x‖ - ‖h‖) ^ (-((N : ℝ) + 1 + a)) :=
    mul_nonneg (mul_nonneg hC_nonneg (sq_nonneg _)) (Real.rpow_nonneg hpos_xh.le _)
  have hmain := abs_secondDiff_le_of_hasDerivAt
    (g := fun t : ℝ ↦ thinRieszPotential N a K f (x + t • h))
    (g' := fun t : ℝ ↦ ∫ y' in K, f y' * thinRieszKernelDirDeriv N a h (x + t • h) y')
    (g'' := fun t : ℝ ↦ ∫ y' in K, f y' * thinRieszKernelDirHessian N a h (x + t • h) y')
    (fun t ht ↦ hasDerivAt_thinRieszPotential_dir hK_meas hKR hf_meas hf_bound (hgtR t ht))
    (fun t ht ↦ hasDerivAt_thinRieszPotential_dir_deriv hK_meas hKR hf_meas hf_bound (hgtR t ht))
    hB fun t ht ↦
      (abs_thinRieszPotentialDirHessian_le (e := h) hK_meas hKR hf_meas hf_bound hα
        (hx.trans (hnorm_ge t ht))).trans
        (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos hpos_xh (hnorm_ge t ht) (by linarith))
          (mul_nonneg hC_nonneg (sq_nonneg _)))
  have hsimp : thinRieszPotential N a K f (x + (1 : ℝ) • h) -
      2 * thinRieszPotential N a K f (x + (0 : ℝ) • h) +
      thinRieszPotential N a K f (x + (-1 : ℝ) • h) =
      thinRieszPotential N a K f (x + h) - 2 * thinRieszPotential N a K f x +
        thinRieszPotential N a K f (x - h) := by simp [sub_eq_add_neg]
  rw [hsimp] at hmain; linarith

end ThinRieszHessian

/-! ### Non-Vacuity Witnesses (`N = 3`, `a = 0`) -/

section NonVacuityWitnesses

private lemma thinEmbedAux_zero_three :
    (WithLp.equiv 2 (Fin 4 → ℝ)).symm
      (Fin.lastCases (0 : ℝ) fun i : Fin 3 ↦ (0 : EuclideanSpace ℝ (Fin 3)) i) = 0 := by
  ext k; refine Fin.lastCases rfl (fun i ↦ ?_) k; simp [WithLp.equiv_symm_apply]

/-- Concrete evaluation of the thin Riesz kernel at `N = 3`, `a = 0`, `x = e₄`, `y' = 0`. -/
theorem thinRieszKernel_three_zero_apply_single :
    thinRieszKernel 3 0 (EuclideanSpace.single (Fin.last 3) (1 : ℝ)) 0 = 1 := by
  rw [thinRieszKernel_def, thinEmbedAux_zero_three, sub_zero, PiLp.norm_single, norm_one,
    Real.one_rpow]

/-- Non-vacuous witness of radial `L_0`-harmonicity at `N = 3`, `a = 0`, `x = e₄`, `y' = 0`. -/
theorem thinRieszKernel_three_zero_L_a_eq_zero :
    (∑ i : Fin 3,
        partialDeriv i.castSucc (partialDeriv i.castSucc
          (fun z ↦ thinRieszKernel 3 0 z 0)) (EuclideanSpace.single (Fin.last 3) (1 : ℝ))) +
      partialDeriv (Fin.last 3) (partialDeriv (Fin.last 3)
        (fun z ↦ thinRieszKernel 3 0 z 0)) (EuclideanSpace.single (Fin.last 3) (1 : ℝ)) +
      (0 / (EuclideanSpace.single (Fin.last 3) (1 : ℝ)) (Fin.last 3)) *
        partialDeriv (Fin.last 3) (fun z ↦ thinRieszKernel 3 0 z 0)
          (EuclideanSpace.single (Fin.last 3) (1 : ℝ)) = 0 := by
  refine thinRieszKernel_L_a_eq_zero ?_ (by simp)
  rw [thinEmbedAux_zero_three]; intro h
  have hval := congrArg (fun v : EuclideanSpace ℝ (Fin 4) ↦ v (Fin.last 3)) h
  simp at hval

/-- Non-vacuous positivity witness for the surface Riesz potential on the open unit ball in `ℝ³`
at `N = 3`, `a = 0`. -/
theorem thinRieszPotential_three_zero_ball_pos :
    0 < thinRieszPotential 3 0 (ball (0 : EuclideanSpace ℝ (Fin 3)) 1) (fun _ ↦ 1) 0 := by
  rw [← thinEmbedAux_zero_three]
  have hlow := le_thinRieszPotential_const_of_mem_closedBall (N := 3) (a := 0) (R := 1) (c := 1)
    isOpen_ball.measurableSet ball_subset_closedBall (by norm_num) (by norm_num) zero_le_one
    (mem_closedBall_self zero_le_one)
  have hvol : 0 < volume.real (ball (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    ENNReal.toReal_pos
      (isOpen_ball.measure_pos volume ⟨0, mem_ball_self zero_lt_one⟩).ne' measure_ball_lt_top.ne
  exact lt_of_lt_of_le (by positivity) hlow

/-- Non-degeneracy witness for the directional Hessian of the thin Riesz kernel at `N = 3`,
`a = 0`, `x = e = e₄`, `y' = 0`, where the Hessian evaluates to `6 ≠ 0`. -/
theorem thinRieszKernelDirHessian_three_zero_ne_zero :
    thinRieszKernelDirHessian 3 0 (EuclideanSpace.single (Fin.last 3) (1 : ℝ))
      (EuclideanSpace.single (Fin.last 3) (1 : ℝ)) 0 = 6 := by
  rw [thinRieszKernelDirHessian_def, thinEmbedAux_zero_three, sub_zero,
    real_inner_self_eq_norm_sq, PiLp.norm_single, norm_one]; norm_num

end NonVacuityWitnesses

end PaperLib.Analysis.PDE.CaffarelliSilvestre
