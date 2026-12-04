module

public import PaperLib.Geometry.IndexTheory.GaussianDecay
public import PaperLib.Geometry.Riemannian.SecondFundamentalForm
public import TauCeti.Geometry.Manifold.Riemannian.Laplacian
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.ChangeOfVariables
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Volume

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Calculus.SecondOrderExpansion
import TauCeti.Analysis.Calculus.Taylor.Integral
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Euclidean
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Basic
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Coordinates
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Expansion

/-!
# Normal-Coordinate Expansions and Gaussian Ball Moments

Euclidean Gaussian moment identities, parabolic ball rescaling limits, and second-order geodesic
normal-coordinate expansions for the Riemannian volume density, ambient submanifold chordal
distance, and Riemannian Hessian (Lee, *Introduction to Riemannian Manifolds*, Ch. 5–6; Belkin
and Niyogi, 2008).

## Main declarations

- `TauCeti.Manifold.integral_stdGaussian_norm`,
  `TauCeti.Manifold.integral_bilin_self_stdGaussian`,
  `TauCeti.Manifold.integral_ball_clm_mul_stdGaussian_eq_zero`: zeroth, linear, and quadratic
  moments of the `d`-dimensional standard Gaussian density `TauCeti.stdGaussian d`.
- `TauCeti.Manifold.integrable_one_add_norm_pow_mul_exp_neg_sq_div_eight`,
  `TauCeti.Manifold.integrableOn_ball_of_le_stdGaussian`,
  `TauCeti.Manifold.abs_exp_neg_div_sub_exp_neg_div_le`,
  `TauCeti.Manifold.stdGaussian_eq_exp_smul`: polynomial-Gaussian integrability and exponential
  comparison bounds.
- `TauCeti.Manifold.mapsTo_smul_sqrt_ball`,
  `TauCeti.Manifold.setIntegral_rescaled_ball`,
  `TauCeti.Manifold.tendsto_div_sqrt_atTop`,
  `TauCeti.Manifold.tendsto_setIntegral_ball_div_sqrt_of_integrable`,
  `TauCeti.Manifold.tendsto_setIntegral_ball_div_sqrt_stdGaussian`,
  `TauCeti.Manifold.tendsto_setIntegral_ball_div_sqrt_bilin`: parabolic ball change of variables
  `u = √t • w` and dominated convergence on `B(0, r / √t)` as `t → 0⁺`.
- `TauCeti.Manifold.exists_riemannianJacobian_sub_one_le`,
  `TauCeti.Manifold.second_deriv_submanifold_orthogonal`,
  `TauCeti.Manifold.exists_ambient_norm_sq_sub_le`,
  `TauCeti.Manifold.fderiv_fderiv_comp_exp_eq_hessian`: local normal-coordinate Taylor estimates
  for the Riemannian volume density, ambient squared chordal distance, and Riemannian Hessian.

## Source correspondence

- J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Springer, 2018 (Ch. 5–6).
- M. Belkin and P. Niyogi, *Towards a theoretical foundation for Laplacian-based manifold
  methods*, J. Comput. System Sci. 74 (2008), no. 8, 1289–1308 (Section 3).
-/

@[expose] public section

open Bundle CovariantDerivative Filter Function InnerProductSpace Manifold MeasureTheory Metric
  Module Set Topology
open PaperLib.Geometry.Riemannian
open scoped ContDiff ENNReal InnerProductSpace Manifold Matrix TauCeti Topology

noncomputable section

namespace TauCeti.Manifold

/-! ### 1. Euclidean Gaussian moments and parabolic ball rescaling -/

section GaussianMoments

private lemma continuous_stdGaussian (d : ℕ) : Continuous (TauCeti.stdGaussian d) := by
  rw [show TauCeti.stdGaussian d = fun w : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-‖w‖ ^ 2 / 4)
    from funext (TauCeti.stdGaussian_def d)]; fun_prop

private lemma integral_mul_exp_neg_sq_div_four : ∫ x : ℝ, x * Real.exp (-x ^ 2 / 4) = 0 := by
  have hneg := (Measure.measurePreserving_neg volume).integral_comp
    (Homeomorph.neg ℝ).measurableEmbedding (fun x : ℝ ↦ x * Real.exp (-x ^ 2 / 4))
  rw [show (fun x : ℝ ↦ (-x) * Real.exp (-(-x) ^ 2 / 4)) =
    fun x ↦ -(x * Real.exp (-x ^ 2 / 4)) by funext x; ring_nf, integral_neg] at hneg
  linarith

private lemma integral_exp_neg_sq_div_four :
    ∫ x : ℝ, Real.exp (-x ^ 2 / 4) = 2 * Real.sqrt Real.pi := by
  rw [show (fun x : ℝ ↦ Real.exp (-x ^ 2 / 4)) =
    fun x : ℝ ↦ Real.exp (-(1 / 4 : ℝ) * x ^ 2) by funext x; ring_nf,
    integral_gaussian (1 / 4 : ℝ), show Real.pi / (1 / 4 : ℝ) = 4 * Real.pi by ring,
    Real.sqrt_mul (by norm_num),
    show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]

private lemma integral_sq_mul_exp_neg_sq_div_four :
    ∫ x : ℝ, x ^ 2 * Real.exp (-x ^ 2 / 4) = 4 * Real.sqrt Real.pi := by
  have h1 : Integrable (fun x : ℝ ↦ Real.exp (-x ^ 2 / 4)) := by
    simpa [div_eq_mul_inv, mul_comm] using integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)
  have h2 : Integrable (fun x : ℝ ↦ x ^ 2 * Real.exp (-x ^ 2 / 4)) := by
    let g₁ : EuclideanSpace ℝ (Fin 1) → ℝ :=
      fun w ↦ (1 + ‖w‖) ^ 2 * TauCeti.stdGaussian 1 w
    have hm : Integrable (g₁ ∘ WithLp.toLp 2) :=
      ((PiLp.volume_preserving_toLp (Fin 1)).integrable_comp_emb (g := g₁)
        (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).measurableEmbedding).mpr
        (TauCeti.integrable_one_add_norm_pow_mul_stdGaussian 1 2)
    refine (((volume_preserving_funUnique (Fin 1) ℝ).symm.integrable_comp_emb
      (g := g₁ ∘ WithLp.toLp 2)
      (MeasurableEquiv.funUnique (Fin 1) ℝ).symm.measurableEmbedding).mpr hm).mono'
      (by fun_prop) (ae_of_all _ fun x ↦ ?_)
    have hnorm : ‖WithLp.toLp 2 ((MeasurableEquiv.funUnique (Fin 1) ℝ).symm x)‖ = |x| := by
      change ‖WithLp.toLp 2 (fun _ : Fin 1 ↦ x)‖ = |x|
      simp [EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs]
    simp only [g₁, Function.comp_apply, TauCeti.stdGaussian_def, hnorm, Real.norm_eq_abs,
      abs_mul, abs_of_pos (Real.exp_pos _), abs_pow, sq_abs]
    exact mul_le_mul_of_nonneg_right (by nlinarith [abs_nonneg x, sq_abs x]) (Real.exp_pos _).le
  let F : ℝ → ℝ := fun x ↦ -2 * x * Real.exp (-x ^ 2 / 4)
  have hF_deriv : ∀ x : ℝ, HasDerivAt F (x ^ 2 * Real.exp (-x ^ 2 / 4) -
      2 * Real.exp (-x ^ 2 / 4)) x := fun x ↦ by
    have hd1 := (hasDerivAt_id x).const_mul (-2 : ℝ); simp only [id_eq, mul_one] at hd1
    have hd2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-t ^ 2 / 4))
        (Real.exp (-x ^ 2 / 4) * (-x / 2)) x :=
      (by convert ((hasDerivAt_pow 2 x).neg.div_const (4 : ℝ)) using 1; ring :
        HasDerivAt (fun t : ℝ ↦ -t ^ 2 / 4) (-x / 2) x).exp
    convert hd1.mul hd2 using 1; ring
  have hF_lim : Tendsto F atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
        ((tendsto_const_nhds (x := 2 * (2 * ((2 : ℝ) + 1)) ^ 2)).div_atTop tendsto_id))
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have hle : x ^ 2 * Real.exp (-x ^ 2 / 4) ≤ (2 * ((2 : ℝ) + 1)) ^ 2 :=
      (mul_le_mul_of_nonneg_right (by nlinarith) (Real.exp_pos _).le).trans
        (TauCeti.one_add_pow_mul_exp_neg_sq_div_four_le 2 hx.le)
    simp only [F, id_eq, Real.norm_eq_abs, abs_mul, abs_of_neg (by norm_num : (-2 : ℝ) < 0),
      abs_of_pos hx, abs_of_pos (Real.exp_pos _)]
    rw [le_div_iff₀ hx]
    nlinarith
  have hF_bot : Tendsto F atBot (𝓝 0) := by
    have h1 : Tendsto (F ∘ Neg.neg) atTop (𝓝 (-0)) := by
      rw [show F ∘ Neg.neg = fun x ↦ -F x by funext x; simp [F]]; exact hF_lim.neg
    simpa [Function.comp_def] using h1.comp tendsto_neg_atBot_atTop
  have hftc := integral_of_hasDerivAt_of_tendsto hF_deriv (h2.sub (h1.const_mul 2)) hF_bot hF_lim
  rw [sub_self, integral_sub h2 (h1.const_mul 2), integral_const_mul,
    integral_exp_neg_sq_div_four] at hftc
  linarith

/-- Normalization of the `d`-dimensional standard Gaussian density `w ↦ exp(-‖w‖² / 4)`:
`(4 π)^(-d / 2) ∫_{ℝ^d} exp(-‖w‖² / 4) dw = 1`. -/
theorem integral_stdGaussian_norm (d : ℕ) :
    (4 * Real.pi) ^ (-(d : ℝ) / 2) *
      ∫ w : EuclideanSpace ℝ (Fin d), TauCeti.stdGaussian d w = 1 := by
  rw [← (PiLp.volume_preserving_toLp (Fin d)).integral_comp
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding (TauCeti.stdGaussian d),
    show (fun x : Fin d → ℝ ↦ TauCeti.stdGaussian d (WithLp.toLp 2 x)) =
      fun x : Fin d → ℝ ↦ ∏ i : Fin d, Real.exp (-(1 / 4 : ℝ) * (x i) ^ 2) by
      funext x; simp only [TauCeti.stdGaussian_def, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs,
        sq_abs]; rw [← Real.exp_sum, ← Finset.mul_sum]; congr 1; ring,
    MeasureTheory.integral_fintype_prod_volume_eq_pow
      (f := fun t : ℝ ↦ Real.exp (-(1 / 4 : ℝ) * t ^ 2)), Fintype.card_fin,
    integral_gaussian (1 / 4 : ℝ), show Real.pi / (1 / 4 : ℝ) = 4 * Real.pi by ring,
    Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
    ← Real.rpow_add (by positivity),
    show -(d : ℝ) / 2 + (1 / 2 : ℝ) * (d : ℝ) = 0 by ring, Real.rpow_zero]

private lemma integral_coord_mul_coord_stdGaussian (d : ℕ) (i j : Fin d) :
    (4 * Real.pi) ^ (-(d : ℝ) / 2) *
      ∫ w : EuclideanSpace ℝ (Fin d), (w i * w j) * TauCeti.stdGaussian d w =
      if i = j then 2 else 0 := by
  rw [← (PiLp.volume_preserving_toLp (Fin d)).integral_comp
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding
    (fun w : EuclideanSpace ℝ (Fin d) ↦ (w i * w j) * TauCeti.stdGaussian d w)]
  by_cases hij : i = j
  · subst hij
    have hEq : (fun x : Fin d → ℝ ↦
          ((WithLp.toLp 2 x) i * (WithLp.toLp 2 x) i) * TauCeti.stdGaussian d (WithLp.toLp 2 x)) =
        fun x : Fin d → ℝ ↦ ∏ k : Fin d,
          (if k = i then x k ^ 2 * Real.exp (-x k ^ 2 / 4) else Real.exp (-x k ^ 2 / 4)) := by
      funext x; simp only [TauCeti.stdGaussian_def, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs,
        sq_abs]
      have hprod : (∏ k : Fin d,
            if k = i then x k ^ 2 * Real.exp (-x k ^ 2 / 4) else Real.exp (-x k ^ 2 / 4)) =
          (∏ k : Fin d, if k = i then x k ^ 2 else 1) * ∏ k : Fin d, Real.exp (-x k ^ 2 / 4) := by
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun k _ ↦ by split_ifs <;> ring
      rw [hprod, Finset.prod_ite_eq' Finset.univ i (fun k ↦ x k ^ 2),
        ← Real.exp_sum, ← Finset.sum_neg_distrib, ← Finset.sum_div, sq]; simp
    have h2pi : (2 * Real.sqrt Real.pi) ^ d = (4 * Real.pi) ^ ((d : ℝ) / 2) := by
      rw [← Real.rpow_natCast, show 2 * Real.sqrt Real.pi = Real.sqrt (4 * Real.pi) by
        rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]],
        Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]; ring_nf
    rw [show (if i = i then (2 : ℝ) else 0) = 2 by simp, hEq,
      MeasureTheory.integral_fintype_prod_volume_eq_prod
        (f := fun k (t : ℝ) ↦ if k = i then t ^ 2 * Real.exp (-t ^ 2 / 4)
          else Real.exp (-t ^ 2 / 4)),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    have herase : ∏ k ∈ Finset.univ.erase i,
        ∫ t : ℝ, (if k = i then t ^ 2 * Real.exp (-t ^ 2 / 4) else Real.exp (-t ^ 2 / 4)) =
        (2 * Real.sqrt Real.pi) ^ (d - 1) := by
      rw [Finset.prod_congr (g := fun _ ↦ ∫ t : ℝ, Real.exp (-t ^ 2 / 4)) rfl
          (fun k hk ↦ by simp only [Finset.ne_of_mem_erase hk, ↓reduceIte]),
        Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
        Fintype.card_fin, integral_exp_neg_sq_div_four]
    rw [herase]; simp only [↓reduceIte, integral_sq_mul_exp_neg_sq_div_four]
    rw [show (4 * Real.pi) ^ (-(d : ℝ) / 2) *
          (4 * Real.sqrt Real.pi * (2 * Real.sqrt Real.pi) ^ (d - 1)) =
        2 * ((4 * Real.pi) ^ (-(d : ℝ) / 2) *
          ((2 * Real.sqrt Real.pi) ^ (d - 1) * (2 * Real.sqrt Real.pi))) by ring,
      ← pow_succ, Nat.sub_add_cancel (Fin.pos i), h2pi, ← Real.rpow_add (by positivity),
      show -(d : ℝ) / 2 + (d : ℝ) / 2 = 0 by ring, Real.rpow_zero, mul_one]
  · rw [show (if i = j then (2 : ℝ) else 0) = 0 by simp [hij]]
    have hEq : (fun x : Fin d → ℝ ↦
          ((WithLp.toLp 2 x) i * (WithLp.toLp 2 x) j) * TauCeti.stdGaussian d (WithLp.toLp 2 x)) =
        fun x : Fin d → ℝ ↦ ∏ k : Fin d,
          (if k = i then x k * Real.exp (-x k ^ 2 / 4)
           else if k = j then x k * Real.exp (-x k ^ 2 / 4)
           else Real.exp (-x k ^ 2 / 4)) := by
      funext x; simp only [TauCeti.stdGaussian_def, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs,
        sq_abs]
      have hfactor : (∏ k : Fin d,
            if k = i then x k * Real.exp (-x k ^ 2 / 4)
            else if k = j then x k * Real.exp (-x k ^ 2 / 4)
            else Real.exp (-x k ^ 2 / 4)) =
          ((∏ k : Fin d, if k = i then x k else 1) * (∏ k : Fin d, if k = j then x k else 1)) *
            ∏ k : Fin d, Real.exp (-x k ^ 2 / 4) := by
        rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun k _ ↦ ?_
        by_cases hki : k = i <;> by_cases hkj : k = j <;> simp_all
      rw [hfactor, Finset.prod_ite_eq' Finset.univ i (fun k ↦ x k),
        Finset.prod_ite_eq' Finset.univ j (fun k ↦ x k),
        ← Real.exp_sum, ← Finset.sum_neg_distrib, ← Finset.sum_div]; simp
    rw [hEq, MeasureTheory.integral_fintype_prod_volume_eq_prod
        (f := fun k (t : ℝ) ↦ if k = i then t * Real.exp (-t ^ 2 / 4)
          else if k = j then t * Real.exp (-t ^ 2 / 4) else Real.exp (-t ^ 2 / 4)),
      mul_eq_zero]
    exact Or.inr (Finset.prod_eq_zero (Finset.mem_univ i)
      (by simp [integral_mul_exp_neg_sq_div_four]))

private lemma integral_finset_sum_volume {d : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → EuclideanSpace ℝ (Fin d) → ℝ) (hf : ∀ i ∈ s, Integrable (f i)) :
    ∫ w : EuclideanSpace ℝ (Fin d), ∑ i ∈ s, f i w =
      ∑ i ∈ s, ∫ w : EuclideanSpace ℝ (Fin d), f i w := by
  classical
  have hint_sum : ∀ (t : Finset ι), (∀ i ∈ t, Integrable (f i)) →
      Integrable (fun w ↦ ∑ i ∈ t, f i w) := by
    intro t; induction t using Finset.induction_on with
    | empty => intro _; simp
    | @insert a t ha ih =>
      intro ht; simp only [Finset.sum_insert ha]
      exact (ht a (Finset.mem_insert_self a t)).add
        (ih fun i hi ↦ ht i (Finset.mem_insert_of_mem hi))
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (hint_sum s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- Second-moment trace identity for a continuous bilinear form `B` against `TauCeti.stdGaussian d`:
`(4 π)^(-d / 2) ∫_{ℝ^d} B(w, w) exp(-‖w‖² / 4) dw = 2 ∑_{i=1}^d B(e_i, e_i)`. -/
theorem integral_bilin_self_stdGaussian (d : ℕ)
    (B : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) :
    (4 * Real.pi) ^ (-(d : ℝ) / 2) *
      ∫ w : EuclideanSpace ℝ (Fin d), B w w * TauCeti.stdGaussian d w =
      2 * ∑ i : Fin d, B (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) := by
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  have hexp (w : EuclideanSpace ℝ (Fin d)) :
      B w w = ∑ i : Fin d, ∑ j : Fin d,
        (w i * w j) * B (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
    have hw : w = ∑ i : Fin d, w i • EuclideanSpace.single i (1 : ℝ) := by
      simpa [b, EuclideanSpace.basisFun_apply] using (b.sum_repr w).symm
    conv_lhs => rw [hw]
    simp only [map_sum, sum_apply, map_smul, smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hint (i j : Fin d) :
      Integrable (fun w : EuclideanSpace ℝ (Fin d) ↦
        ((w i * w j) * B (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) *
          TauCeti.stdGaussian d w) := by
    refine ((TauCeti.integrable_one_add_norm_pow_mul_stdGaussian d 2).const_mul
      |B (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)|).mono'
      ((((continuous_apply i).comp (PiLp.continuous_ofLp 2 _)).mul
        ((continuous_apply j).comp (PiLp.continuous_ofLp 2 _)) |>.mul continuous_const).mul
        (continuous_stdGaussian d)).aestronglyMeasurable (ae_of_all _ fun w ↦ ?_)
    simp only [Real.norm_eq_abs, abs_mul, abs_of_pos (TauCeti.stdGaussian_pos d w)]
    have hmul : |w i| * |w j| ≤ (1 + ‖w‖) ^ 2 := by
      rw [sq]; exact mul_le_mul ((PiLp.norm_apply_le w i).trans (by linarith))
        ((PiLp.norm_apply_le w j).trans (by linarith)) (abs_nonneg _) (by positivity)
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hmul (abs_nonneg _))
      (TauCeti.stdGaussian_pos d w).le).trans_eq (by ring)
  have hint_i (i : Fin d) : Integrable (fun w : EuclideanSpace ℝ (Fin d) ↦
      ∑ j : Fin d, ((w i * w j) * B (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) *
        TauCeti.stdGaussian d w) := by
    classical
    suffices h : ∀ s : Finset (Fin d), Integrable (fun w ↦ ∑ j ∈ s,
        ((w i * w j) * B (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) *
          TauCeti.stdGaussian d w) from h Finset.univ
    intro s; induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih => simp only [Finset.sum_insert ha]; exact (hint i a).add ih
  rw [show (fun w : EuclideanSpace ℝ (Fin d) ↦ B w w * TauCeti.stdGaussian d w) =
      fun w ↦ ∑ i : Fin d, ∑ j : Fin d,
        ((w i * w j) * B (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) *
          TauCeti.stdGaussian d w by funext w; rw [hexp]; simp only [Finset.sum_mul],
    integral_finset_sum_volume (Finset.univ : Finset (Fin d)) _ (fun i _ ↦ hint_i i),
    Finset.mul_sum]
  conv_rhs => rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hrhs_i : 2 * B (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) =
      ∑ j : Fin d,
        if j = i then 2 * B (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) else 0 := by
    simp
  rw [integral_finset_sum_volume (Finset.univ : Finset (Fin d)) _ (fun j _ ↦ hint i j),
    Finset.mul_sum (s := Finset.univ), hrhs_i]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [show (fun w : EuclideanSpace ℝ (Fin d) ↦
        ((w i * w j) * B (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) *
          TauCeti.stdGaussian d w) =
      fun w ↦ B (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) *
        ((w i * w j) * TauCeti.stdGaussian d w) by funext w; ring,
    integral_const_mul, ← mul_assoc, mul_comm _ (B _ _), mul_assoc,
    integral_coord_mul_coord_stdGaussian d i j]
  by_cases hij : j = i
  · subst hij; simp [mul_comm]
  · simp [hij, Ne.symm hij]

/-- Vanishing of the odd linear Gaussian integral `∫_{B(0, R)} L(w) exp(-‖w‖² / 4) dw = 0` for any
continuous linear functional `L`. -/
theorem integral_ball_clm_mul_stdGaussian_eq_zero (d : ℕ)
    (L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) (R : ℝ) :
    ∫ w in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R, L w * TauCeti.stdGaussian d w = 0 := by
  have h1 := (Measure.measurePreserving_neg
    (volume : Measure (EuclideanSpace ℝ (Fin d)))).setIntegral_preimage_emb
    (Homeomorph.neg _).measurableEmbedding
    (fun w : EuclideanSpace ℝ (Fin d) ↦ L w * TauCeti.stdGaussian d w) (Metric.ball 0 R)
  rw [show (Neg.neg : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) ⁻¹'
    Metric.ball 0 R = Metric.ball 0 R by ext w; simp,
    show (fun w : EuclideanSpace ℝ (Fin d) ↦ L (-w) * TauCeti.stdGaussian d (-w)) =
    fun w ↦ -(L w * TauCeti.stdGaussian d w) by
      funext w; simp [map_neg, TauCeti.stdGaussian_def, norm_neg, neg_mul],
    integral_neg] at h1
  linarith

/-- Global integrability of `(1 + ‖w‖)^k * exp(-‖w‖² / 8)` on `EuclideanSpace ℝ (Fin d)`. -/
theorem integrable_one_add_norm_pow_mul_exp_neg_sq_div_eight (d k : ℕ) :
    Integrable (fun w : EuclideanSpace ℝ (Fin d) ↦
      (1 + ‖w‖) ^ k * Real.exp (-‖w‖ ^ 2 / 8)) := by
  have hmeas : AEStronglyMeasurable (fun w : EuclideanSpace ℝ (Fin d) ↦
      (1 + ‖w‖) ^ k * Real.exp (-‖w‖ ^ 2 / 8)) volume :=
    (((continuous_const.add continuous_norm).pow k).mul
      (Real.continuous_exp.comp ((continuous_norm.pow 2).neg.div_const 8))).aestronglyMeasurable
  refine ((TauCeti.integrable_exp_neg_mul_norm_sq d (by norm_num : (0 : ℝ) < 1 / 16)).const_mul
    ((4 * ((k : ℝ) + 1)) ^ k)).mono' hmeas (ae_of_all _ fun w ↦ ?_)
  have hnn : 0 ≤ (1 + ‖w‖) ^ k * Real.exp (-‖w‖ ^ 2 / 8) :=
    mul_nonneg (pow_nonneg (by linarith [norm_nonneg w]) k) (Real.exp_pos _).le
  rw [Real.norm_of_nonneg hnn]
  have hb := TauCeti.one_add_pow_mul_exp_neg_sq_div_four_le k (r := ‖w‖ / 2) (by positivity)
  have h1 : (1 + ‖w‖) ^ k * Real.exp (-‖w‖ ^ 2 / 16) ≤ (4 * ((k : ℝ) + 1)) ^ k := by
    have hpow : (1 + ‖w‖) ^ k ≤ (2 * (1 + ‖w‖ / 2)) ^ k :=
      pow_le_pow_left₀ (by linarith [norm_nonneg w]) (by linarith) k
    rw [show -(‖w‖ / 2) ^ 2 / 4 = -‖w‖ ^ 2 / 16 by ring] at hb
    calc (1 + ‖w‖) ^ k * Real.exp (-‖w‖ ^ 2 / 16)
        ≤ (2 * (1 + ‖w‖ / 2)) ^ k * Real.exp (-‖w‖ ^ 2 / 16) :=
          mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le
      _ = 2 ^ k * ((1 + ‖w‖ / 2) ^ k * Real.exp (-‖w‖ ^ 2 / 16)) := by rw [mul_pow]; ring
      _ ≤ 2 ^ k * (2 * ((k : ℝ) + 1)) ^ k := mul_le_mul_of_nonneg_left hb (by positivity)
      _ = (4 * ((k : ℝ) + 1)) ^ k := by rw [← mul_pow]; ring
  calc (1 + ‖w‖) ^ k * Real.exp (-‖w‖ ^ 2 / 8)
      = ((1 + ‖w‖) ^ k * Real.exp (-‖w‖ ^ 2 / 16)) * Real.exp (-(1 / 16 : ℝ) * ‖w‖ ^ 2) := by
        rw [mul_assoc, ← Real.exp_add,
          show -‖w‖ ^ 2 / 16 + -(1 / 16 : ℝ) * ‖w‖ ^ 2 = -‖w‖ ^ 2 / 8 by ring]
    _ ≤ (4 * ((k : ℝ) + 1)) ^ k * Real.exp (-(1 / 16 : ℝ) * ‖w‖ ^ 2) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le

/-- Local integrability on `Metric.ball 0 R` for functions dominated by
`C * (1 + ‖w‖)^k * TauCeti.stdGaussian d w`. -/
theorem integrableOn_ball_of_le_stdGaussian {d k : ℕ} {R C : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : AEStronglyMeasurable f (volume.restrict (Metric.ball 0 R)))
    (hpt : ∀ w ∈ Metric.ball 0 R, ‖f w‖ ≤ C * ((1 + ‖w‖) ^ k * TauCeti.stdGaussian d w)) :
    IntegrableOn f (Metric.ball 0 R) volume :=
  ((TauCeti.integrable_one_add_norm_pow_mul_stdGaussian d k).const_mul C).integrableOn.mono' hf
    (ae_restrict_mem Metric.isOpen_ball.measurableSet |>.mono hpt)

/-- Mean-value bound `|exp(-a / (4t)) - exp(-b / (4t))| ≤ exp(-b / (8t)) * (|a - b| / (4t))`
whenever `0 ≤ b` and `b / 2 ≤ a`. -/
theorem abs_exp_neg_div_sub_exp_neg_div_le {a b t : ℝ} (ht : 0 < t)
    (ha : b / 2 ≤ a) (hb : 0 ≤ b) :
    |Real.exp (-a / (4 * t)) - Real.exp (-b / (4 * t))| ≤
      Real.exp (-b / (8 * t)) * (|a - b| / (4 * t)) := by
  have h4t : 0 < 4 * t := mul_pos (by norm_num) ht
  have ha_mem : -a / (4 * t) ∈ Iic (-b / (8 * t)) := by
    simp only [Set.mem_Iic]; rw [div_le_div_iff₀ h4t (by positivity)]; nlinarith
  have hb_mem : -b / (4 * t) ∈ Iic (-b / (8 * t)) := by
    simp only [Set.mem_Iic]; rw [div_le_div_iff₀ h4t (by positivity)]; nlinarith
  have hmvt := (convex_Iic (-b / (8 * t))).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x _ ↦ (Real.hasDerivAt_exp x).hasDerivWithinAt)
    (fun x hx ↦ by rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact Real.exp_le_exp.mpr hx)
    hb_mem ha_mem
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    show |-a / (4 * t) - -b / (4 * t)| = |a - b| / (4 * t) by
      rw [show -a / (4 * t) - -b / (4 * t) = -(a - b) / (4 * t) by ring, abs_div, abs_neg,
        abs_of_pos h4t]] at hmvt
  exact hmvt

/-- Rescaling identity `TauCeti.stdGaussian d w = Real.exp (-‖Real.sqrt t • w‖ ^ 2 / (4 * t))` for
`0 < t`. -/
theorem stdGaussian_eq_exp_smul (d : ℕ) {t : ℝ} (ht : 0 < t)
    (w : EuclideanSpace ℝ (Fin d)) :
    TauCeti.stdGaussian d w = Real.exp (-‖Real.sqrt t • w‖ ^ 2 / (4 * t)) := by
  rw [← TauCeti.scaledGaussian_eq_exp d ht, TauCeti.scaledGaussian_def, smul_smul,
    inv_mul_cancel₀ (Real.sqrt_pos.mpr ht).ne', one_smul]

/-- Parabolic rescaling `w ↦ Real.sqrt t • w` maps `Metric.ball 0 (r / Real.sqrt t)` into
`Metric.ball 0 r` for `0 < t`. -/
theorem mapsTo_smul_sqrt_ball (d : ℕ) {r t : ℝ} (ht : 0 < t) :
    MapsTo (fun w : EuclideanSpace ℝ (Fin d) ↦ Real.sqrt t • w)
      (Metric.ball 0 (r / Real.sqrt t)) (Metric.ball 0 r) := fun w hw ↦ by
  simpa [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg t),
    lt_div_iff₀ (Real.sqrt_pos.mpr ht), mul_comm] using hw

/-- Change of variables `u = Real.sqrt t • w` for Gaussian ball integrals on
`EuclideanSpace ℝ (Fin d)`. -/
theorem setIntegral_rescaled_ball (d : ℕ) {r t : ℝ} (ht : 0 < t)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) :
    (4 * Real.pi * t) ^ (-(d : ℝ) / 2) *
      ∫ u in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r,
        Real.exp (-‖u‖ ^ 2 / (4 * t)) * g u =
      (4 * Real.pi) ^ (-(d : ℝ) / 2) *
        ∫ w in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (r / Real.sqrt t),
          TauCeti.stdGaussian d w * g (Real.sqrt t • w) := by
  have hs_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have hs_ne : Real.sqrt t ≠ 0 := hs_pos.ne'
  have hmap := Measure.map_addHaar_smul (volume : Measure (EuclideanSpace ℝ (Fin d))) hs_ne
  rw [finrank_euclideanSpace_fin, abs_of_pos (by positivity)] at hmap
  have hpre : (fun w : EuclideanSpace ℝ (Fin d) ↦ Real.sqrt t • w) ⁻¹'
      Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r =
      Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (r / Real.sqrt t) := by
    ext w; simp [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hs_pos.le,
      lt_div_iff₀ hs_pos, mul_comm]
  have hint_map : ∫ u in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r,
      Real.exp (-‖u‖ ^ 2 / (4 * t)) * g u =
      (Real.sqrt t) ^ d *
        ∫ w in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (r / Real.sqrt t),
          TauCeti.stdGaussian d w * g (Real.sqrt t • w) := by
    have h1 := ((Homeomorph.smulOfNeZero (Real.sqrt t) hs_ne).measurableEmbedding).setIntegral_map
      (μ := volume) (fun u : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-‖u‖ ^ 2 / (4 * t)) * g u)
      (Metric.ball 0 r)
    change ∫ y in Metric.ball 0 r, Real.exp (-‖y‖ ^ 2 / (4 * t)) * g y
        ∂Measure.map (fun x : EuclideanSpace ℝ (Fin d) ↦ Real.sqrt t • x) volume =
      ∫ x in (fun w : EuclideanSpace ℝ (Fin d) ↦ Real.sqrt t • w) ⁻¹' Metric.ball 0 r,
        Real.exp (-‖Real.sqrt t • x‖ ^ 2 / (4 * t)) * g (Real.sqrt t • x) at h1
    rw [hmap, Measure.restrict_smul, integral_smul_measure, smul_eq_mul, hpre,
      ENNReal.toReal_ofReal (by positivity)] at h1
    have hinv_cancel : (Real.sqrt t) ^ d * ((Real.sqrt t ^ d)⁻¹ *
        ∫ u in Metric.ball 0 r, Real.exp (-‖u‖ ^ 2 / (4 * t)) * g u) =
        ∫ u in Metric.ball 0 r, Real.exp (-‖u‖ ^ 2 / (4 * t)) * g u := by
      rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero d hs_ne), one_mul]
    rw [← hinv_cancel, h1]
    congr 1; refine setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun w _ ↦ ?_
    rw [← stdGaussian_eq_exp_smul d ht w]
  rw [hint_map, ← mul_assoc, Real.mul_rpow (by positivity : (0 : ℝ) ≤ 4 * Real.pi) ht.le]
  have hpow_cancel : t ^ (-(d : ℝ) / 2) * (Real.sqrt t) ^ d = 1 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ht.le, ← Real.rpow_add ht,
      show -(d : ℝ) / 2 + (1 / 2 : ℝ) * (d : ℝ) = 0 by ring, Real.rpow_zero]
  linear_combination ((4 * Real.pi) ^ (-(d : ℝ) / 2) *
    ∫ w in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (r / Real.sqrt t),
      TauCeti.stdGaussian d w * g (Real.sqrt t • w)) * hpow_cancel

/-- Rescaled radius `r / Real.sqrt t` diverges to `+∞` as `t → 0⁺` whenever `0 < r`. -/
theorem tendsto_div_sqrt_atTop {r : ℝ} (hr : 0 < r) :
    Tendsto (fun t : ℝ ↦ r / Real.sqrt t) (𝓝[>] 0) atTop := by
  have h0 : Tendsto Real.sqrt (𝓝 0) (𝓝 0) := by
    simpa [Real.sqrt_zero] using Real.continuous_sqrt.tendsto (0 : ℝ)
  have hsqrt : Tendsto Real.sqrt (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨h0.mono_left nhdsWithin_le_nhds,
      eventually_of_mem self_mem_nhdsWithin fun t ht ↦ Real.sqrt_pos.mpr ht⟩
  simpa [div_eq_mul_inv] using Tendsto.const_mul_atTop hr (tendsto_inv_nhdsGT_zero.comp hsqrt)

/-- Dominated convergence on expanding balls `Metric.ball 0 (r / Real.sqrt t)` as `t → 0⁺` for
globally integrable functions on `EuclideanSpace ℝ (Fin d)`. -/
theorem tendsto_setIntegral_ball_div_sqrt_of_integrable
    {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Integrable f volume)
    {r : ℝ} (hr : 0 < r) :
    Tendsto (fun t ↦ ∫ w in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (r / Real.sqrt t), f w)
      (𝓝[>] 0) (nhds (∫ w, f w)) := by
  simp_rw [← integral_indicator Metric.isOpen_ball.measurableSet]
  refine tendsto_integral_filter_of_dominated_convergence (fun w ↦ ‖f w‖)
    (Eventually.of_forall fun _ ↦
      hf.aestronglyMeasurable.indicator Metric.isOpen_ball.measurableSet)
    (Eventually.of_forall fun t ↦ ae_of_all _ fun w ↦ by
      by_cases hw : w ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (r / Real.sqrt t) <;> simp [hw])
    hf.norm (ae_of_all _ fun w ↦ tendsto_const_nhds.congr' ?_)
  filter_upwards [(tendsto_div_sqrt_atTop hr).eventually_gt_atTop ‖w‖] with t ht
  simp [Metric.mem_ball, dist_zero_right, ht]

/-- Convergence of the normalized Gaussian integral on `Metric.ball 0 (r / Real.sqrt t)` to `1` as
`t → 0⁺`. -/
theorem tendsto_setIntegral_ball_div_sqrt_stdGaussian (d : ℕ) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun t ↦ (4 * Real.pi) ^ (-(d : ℝ) / 2) *
      ∫ w in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (r / Real.sqrt t),
        TauCeti.stdGaussian d w)
      (𝓝[>] 0) (nhds 1) := by
  rw [← integral_stdGaussian_norm d]
  exact (tendsto_setIntegral_ball_div_sqrt_of_integrable
    (TauCeti.integrable_stdGaussian d) hr).const_mul _

/-- Convergence of the normalized quadratic Gaussian moment on `Metric.ball 0 (r / Real.sqrt t)`
to `2 ∑ i, B e_i e_i` as `t → 0⁺`. -/
theorem tendsto_setIntegral_ball_div_sqrt_bilin (d : ℕ)
    (B : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun t ↦ (4 * Real.pi) ^ (-(d : ℝ) / 2) *
      ∫ w in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (r / Real.sqrt t),
        B w w * TauCeti.stdGaussian d w)
      (𝓝[>] 0)
      (nhds (2 * ∑ i : Fin d, B (EuclideanSpace.single i 1) (EuclideanSpace.single i 1))) := by
  have hint_fn : Integrable (fun w : EuclideanSpace ℝ (Fin d) ↦
      B w w * TauCeti.stdGaussian d w) := by
    refine ((TauCeti.integrable_one_add_norm_pow_mul_stdGaussian d 2).const_mul ‖B‖).mono'
      ((B.continuous₂.comp₂ continuous_id' continuous_id').mul
        (continuous_stdGaussian d)).aestronglyMeasurable (ae_of_all _ fun w ↦ ?_)
    rw [norm_mul, Real.norm_of_nonneg (TauCeti.stdGaussian_pos d w).le]
    have h2 : ‖w‖ * ‖w‖ ≤ (1 + ‖w‖) ^ 2 := by
      rw [sq]; exact mul_le_mul (by linarith) (by linarith) (norm_nonneg _) (by positivity)
    have hB : ‖B w w‖ ≤ ‖B‖ * (1 + ‖w‖) ^ 2 :=
      (B.le_opNorm₂ w w).trans_eq (mul_assoc _ _ _) |>.trans
        (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))
    exact (mul_le_mul_of_nonneg_right hB (TauCeti.stdGaussian_pos d w).le).trans_eq
      (mul_assoc _ _ _)
  rw [← integral_bilin_self_stdGaussian d B]
  exact (tendsto_setIntegral_ball_div_sqrt_of_integrable hint_fn hr).const_mul _

end GaussianMoments

/-! ### 2. Normal-coordinate Jacobian, ambient distance, and Hessian estimates -/

section NormalEstimates

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- Quadratic normal-coordinate volume density estimate `|J(u) - 1| ≤ C * ‖u‖²` near `0`, using
that the pullback metric `G(u)` satisfies `G(0) = I_d` and `DG(0) = 0`. -/
theorem exists_riemannianJacobian_sub_one_le (p : M)
    (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I p)) :
    ∃ r > 0, ∃ C ≥ 0, ∀ u ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) r,
      |TauCeti.riemannianJacobian (I := I)
        (EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ).toBasis
        (riemannianExp I M p ∘ b.repr.symm) u - 1| ≤ C * ‖u‖ ^ 2 := by
  let d := Module.finrank ℝ E
  let e : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] TangentSpace I p := b.repr.symm
  let bStd := EuclideanSpace.basisFun (Fin d) ℝ
  let P : EuclideanSpace ℝ (Fin d) → Fin d → Fin d → ℝ :=
    fun u i j ↦ riemannianExpPullbackMetric I M p (e u) (b i) (b j)
  have he0 : e 0 = 0 := map_zero e
  have hP_ij_cd (i j : Fin d) : ContDiffAt ℝ ∞ (fun u ↦ P u i j) 0 := by
    have h1 : ContDiffAt ℝ ∞ (fun v : TangentSpace I p ↦
        riemannianExpPullbackMetric I M p v (b i) (b j)) (e 0) := by
      rw [he0]; exact ((contDiffAt_riemannianExpPullbackMetric (I := I) p).clm_apply
        contDiffAt_const).clm_apply contDiffAt_const
    exact h1.comp 0 e.toContinuousLinearEquiv.contDiff.contDiffAt
  have hd_inner (i j : Fin d) : fderiv ℝ (fun v : TangentSpace I p ↦
      riemannianExpPullbackMetric I M p v (b i) (b j)) 0 = 0 := by
    ext v
    have hclm := fderiv_clm_apply_const_apply₂
      ((contDiffAt_riemannianExpPullbackMetric (I := I) p).differentiableAt (by simp))
      (b i) (b j) v
    rwa [fderiv_riemannianExpPullbackMetric_zero] at hclm
  have hd_all (i j : Fin d) : fderiv ℝ (fun w ↦ P w i j) 0 = 0 := by
    have hf1 : DifferentiableAt ℝ (fun v : TangentSpace I p ↦
        riemannianExpPullbackMetric I M p v (b i) (b j)) (e 0) := by
      simpa using (((contDiffAt_riemannianExpPullbackMetric (I := I) p).clm_apply
        contDiffAt_const).clm_apply contDiffAt_const).differentiableAt (by simp)
    rw [show (fun w ↦ P w i j) = (fun v : TangentSpace I p ↦
        riemannianExpPullbackMetric I M p v (b i) (b j)) ∘ e from rfl,
      fderiv_comp 0 hf1 e.toContinuousLinearEquiv.differentiableAt, he0,
      hd_inner i j, ContinuousLinearMap.zero_comp]
  let T : Equiv.Perm (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun σ u ↦ ∏ i : Fin d, P u (σ i) i
  have hprod_cd (σ : Equiv.Perm (Fin d)) (s : Finset (Fin d)) :
      ContDiffAt ℝ 3 (fun u ↦ ∏ i ∈ s, P u (σ i) i) 0 := by
    classical
    induction s using Finset.induction_on with
    | empty => simpa using contDiffAt_const
    | @insert a s ha ih =>
      simp only [Finset.prod_insert ha]; exact ((hP_ij_cd (σ a) a).of_le (by simp)).mul ih
  have hT_cd (σ : Equiv.Perm (Fin d)) : ContDiffAt ℝ 3 (T σ) 0 := hprod_cd σ Finset.univ
  have hfT0 (σ : Equiv.Perm (Fin d)) : fderiv ℝ (T σ) 0 = 0 := by
    suffices h : ∀ s : Finset (Fin d),
        fderiv ℝ (fun u ↦ ∏ i ∈ s, P u (σ i) i) 0 = (0 : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) from
      h Finset.univ
    intro s; classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      have hdiff_a : DifferentiableAt ℝ (fun u ↦ P u (σ a) a) 0 :=
        (hP_ij_cd (σ a) a).differentiableAt (by simp)
      have hfa : HasFDerivAt (fun u ↦ P u (σ a) a) (0 : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) 0 := by
        rw [← hd_all (σ a) a]; exact hdiff_a.hasFDerivAt
      have hfs : HasFDerivAt (fun u ↦ ∏ i ∈ s, P u (σ i) i)
          (0 : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) 0 := by
        rw [← ih]
        exact ((hprod_cd σ s).differentiableAt (by norm_num : (3 : WithTop ℕ∞) ≠ 0)).hasFDerivAt
      have hmul := hfa.mul hfs; simp only [smul_zero, add_zero] at hmul
      simpa [Finset.prod_insert ha, Pi.mul_def] using hmul.fderiv
  let D : EuclideanSpace ℝ (Fin d) → ℝ := fun u ↦ (Matrix.of (P u)).det
  have hD_rew : D = fun u ↦ ∑ σ : Equiv.Perm (Fin d), (Equiv.Perm.sign σ : ℤ) • T σ u :=
    funext fun u ↦ Matrix.det_apply (Matrix.of (P u))
  have hD_cd : ContDiffAt ℝ 3 D 0 := by
    rw [hD_rew]; exact ContDiffAt.sum fun σ _ ↦ (hT_cd σ).const_smul _
  have hD0 : D 0 = 1 := by
    have h1 : Matrix.of (P 0) = 1 := by
      ext i j
      simp only [Matrix.of_apply, P, he0, riemannianExpPullbackMetric_zero, Matrix.one_apply]
      exact orthonormal_iff_ite.mp b.orthonormal i j
    simp [D, h1]
  have hfD0 : fderiv ℝ D 0 = 0 := by
    rw [hD_rew, ← Finset.sum_fn,
      fderiv_sum fun σ _ ↦ ((hT_cd σ).const_smul _).differentiableAt (by decide)]
    refine Finset.sum_eq_zero fun σ _ ↦ ?_
    have hsm : (fun y ↦ (Equiv.Perm.sign σ : ℤ) • T σ y) = (Equiv.Perm.sign σ : ℤ) • T σ := rfl
    rw [hsm, fderiv_const_smul ((hT_cd σ).differentiableAt (by decide)), hfT0 σ, smul_zero]
  obtain ⟨C₃, hC₃, hb⟩ := Asymptotics.isBigO_iff'.mp hD_cd.isBigO_sub_taylor_two
  simp only [sub_zero, hD0, hfD0, zero_apply,
    Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) 3)] at hb
  obtain ⟨r₀, hr₀, hball⟩ := Metric.eventually_nhds_iff_ball.mp
    (hb.and ((isOpen_expDomain (I := I) p).preimage e.continuous |>.mem_nhds (by simp)))
  let C : ℝ := (1 / 2 : ℝ) * ‖fderiv ℝ (fderiv ℝ D) 0‖ + C₃
  refine ⟨min r₀ 1, lt_min hr₀ zero_lt_one, C, by positivity, fun u hu ↦ ?_⟩
  have hu_r₀ : u ∈ Metric.ball 0 r₀ := (Metric.ball_subset_ball (min_le_left _ _)) hu
  have hu_one : ‖u‖ ≤ 1 := by
    have hlt : ‖u‖ < 1 := by
      simpa [dist_zero_right] using
        Metric.mem_ball.mp ((Metric.ball_subset_ball (min_le_right _ _)) hu)
    exact hlt.le
  have hgram : Matrix.gram ℝ (fun i ↦ mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) I
      (riemannianExp I M p ∘ e) u (bStd.toBasis i)) = Matrix.of (P u) := by
    ext i j
    have hcomp (k : Fin d) : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) I
        (riemannianExp I M p ∘ e) u (bStd.toBasis k) =
        mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (e u) (b k) := by
      have he_mfd : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, TangentSpace I p) e u =
          e.toContinuousLinearEquiv.toContinuousLinearMap :=
        e.toContinuousLinearEquiv.hasMFDerivAt.mfderiv
      have hb_eq : e (bStd.toBasis k) = b k := by
        have h1 : bStd.toBasis k = EuclideanSpace.single k 1 := by simp [bStd]
        rw [h1]
        exact b.repr_symm_single k
      have hm := mfderiv_comp_apply u
        ((contMDiffAt_riemannianExp (I := I) (hball u hu_r₀).2).mdifferentiableAt (by simp))
        e.toContinuousLinearEquiv.mdifferentiableAt (bStd.toBasis k)
      rw [he_mfd] at hm
      exact hm.trans (congrArg (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (e u)) hb_eq)
    simp only [Matrix.gram_apply, Matrix.of_apply, P, riemannianExpPullbackMetric_apply, hcomp]
  have hD_err : |D u - 1| ≤ C * ‖u‖ ^ 2 := by
    have hrem := (hball u hu_r₀).1; rw [Real.norm_eq_abs, smul_eq_mul] at hrem
    have hquad : |(2⁻¹ : ℝ) * fderiv ℝ (fderiv ℝ D) 0 u u| ≤
        (1 / 2 : ℝ) * ‖fderiv ℝ (fderiv ℝ D) 0‖ * ‖u‖ ^ 2 := by
      calc |(2⁻¹ : ℝ) * fderiv ℝ (fderiv ℝ D) 0 u u|
          = (1 / 2 : ℝ) * ‖fderiv ℝ (fderiv ℝ D) 0 u u‖ := by
            rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹), Real.norm_eq_abs]; ring
        _ ≤ (1 / 2 : ℝ) * (‖fderiv ℝ (fderiv ℝ D) 0‖ * ‖u‖ * ‖u‖) :=
            mul_le_mul_of_nonneg_left ((fderiv ℝ (fderiv ℝ D) 0).le_opNorm₂ u u) (by norm_num)
        _ = (1 / 2 : ℝ) * ‖fderiv ℝ (fderiv ℝ D) 0‖ * ‖u‖ ^ 2 := by ring
    have hcub : ‖u‖ ^ 3 ≤ ‖u‖ ^ 2 := by nlinarith [norm_nonneg u]
    have htri := abs_add_le (D u - 1 - (2⁻¹ : ℝ) * fderiv ℝ (fderiv ℝ D) 0 u u)
      ((2⁻¹ : ℝ) * fderiv ℝ (fderiv ℝ D) 0 u u)
    rw [sub_add_cancel] at htri
    calc |D u - 1| ≤ C₃ * ‖u‖ ^ 3 + (1 / 2 : ℝ) * ‖fderiv ℝ (fderiv ℝ D) 0‖ * ‖u‖ ^ 2 := by linarith
      _ ≤ C₃ * ‖u‖ ^ 2 + (1 / 2 : ℝ) * ‖fderiv ℝ (fderiv ℝ D) 0‖ * ‖u‖ ^ 2 := by gcongr
      _ = C * ‖u‖ ^ 2 := by simp only [C]; ring
  rw [TauCeti.riemannianJacobian_eq_sqrt_det_gram, hgram]
  have hdet_nn : 0 ≤ (Matrix.of (P u)).det := by
    rw [← hgram]; exact (Matrix.posSemidef_gram ℝ _).det_nonneg
  have habs_prod : |Real.sqrt (D u) - 1| * (Real.sqrt (D u) + 1) = |D u - 1| := by
    rw [← abs_of_pos (by linarith [Real.sqrt_nonneg (D u)] : 0 < Real.sqrt (D u) + 1),
      ← abs_mul]; congr 1; linear_combination Real.sq_sqrt hdet_nn
  exact (le_mul_of_one_le_right (abs_nonneg _)
    (by linarith [Real.sqrt_nonneg (D u)])).trans (habs_prod.trans_le hD_err)

/-- By the Gauss formula along the radial geodesic `s ↦ exp_p(s v)`, the second ambient
derivative `(d²/ds²)|_{s=0} ι(exp_p(s v))` equals `II_ι(p)(v, v)` and is therefore orthogonal to
`dι_p(v)`. -/
theorem second_deriv_submanifold_orthogonal
    {m : ℕ} {ι : M → EuclideanSpace ℝ (Fin m)} (hι : IsIsometricEmbedding I (𝓡 m) ∞ ι)
    (p : M) (v : TangentSpace I p) :
    inner ℝ (deriv (deriv (fun s : ℝ ↦ ι (riemannianExp I M p (s • v)))) 0)
      (mvfderiv I ι p v) = 0 := by
  let F := EuclideanSpace ℝ (Fin m)
  set σ : ℝ → M := maximalGeodesic I M p v
  rw [show (fun s : ℝ ↦ ι (riemannianExp I M p (s • v))) = ι ∘ σ from
    funext fun s ↦ congrArg ι (riemannianExp_smul p v s)]
  have hgeo := isGeodesicCurveOnFrom_maximalGeodesic p v
  have hs_open : IsOpen (geodesicInterval I M p v) := isOpen_geodesicInterval
  have hs_nhds : geodesicInterval I M p v ∈ 𝓝 (0 : ℝ) := hs_open.mem_nhds zero_mem_geodesicInterval
  have hσ_C2 : ContMDiffOn 𝓘(ℝ, ℝ) I 2 σ (geodesicInterval I M p v) :=
    hgeo.isGeodesicCurveOn.contMDiffOn
  have hι_C2 : ContMDiff I (𝓡 m) 2 ι := hι.contMDiff.of_le (by simp)
  have hvel_ev : curveVelocity (𝓡 m) (ι ∘ σ) =ᶠ[𝓝 (0 : ℝ)]
      fun s ↦ mfderiv I (𝓡 m) ι (σ s) (curveVelocity I σ s) := by
    filter_upwards [hs_nhds] with s hs
    have hσs : MDifferentiableAt 𝓘(ℝ, ℝ) I σ s :=
      (hσ_C2.contMDiffAt (hs_open.mem_nhds hs)).mdifferentiableAt (by simp)
    rw [← curveVelocityWithin_univ,
      curveVelocityWithin_map (hι_C2.mdifferentiableAt (by simp)) uniqueDiffWithinAt_univ
        hσs.mdifferentiableWithinAt,
      curveVelocityWithin_univ]
  have hacc_eq : acceleration (leviCivitaConnection (𝓡 m) F) (ι ∘ σ) 0 =
      manifoldSecondFundamentalForm I (𝓡 m) ι (σ 0)
        (curveVelocity I σ 0) (curveVelocity I σ 0) := by
    rw [acceleration_def, alongCurve_congr (leviCivitaConnection (𝓡 m) F) (ι ∘ σ) _ hvel_ev,
      alongCurve_mfderiv_eq_mfderiv_alongCurve_add_secondFundamentalForm
        (hι.isIsometricImmersion.of_le (by simp))
        ((hσ_C2.contMDiffAt hs_nhds).mdifferentiableAt (by simp))
        (differentiableAt_sectionCoord_curveVelocity σ hσ_C2 hs_open zero_mem_geodesicInterval)]
    have hgeod_acc : alongCurve (leviCivitaConnection I M) σ (curveVelocity I σ) 0 = 0 := by
      rw [← acceleration_def]
      exact ((isGeodesicCurveOn_iff_of_isOpen hs_open).1 hgeo.isGeodesicCurveOn).2 0
        zero_mem_geodesicInterval
    rw [hgeod_acc, map_zero, zero_add]
  have hacc_chart := accelerationWithin_eq_symmL (leviCivitaConnection (𝓡 m) F) (ι ∘ σ)
    hs_open.uniqueDiffOn (hι_C2.comp_contMDiffOn hσ_C2) zero_mem_geodesicInterval
    (FiberBundle.mem_baseSet_trivializationAt F (TangentSpace (𝓡 m)) ((ι ∘ σ) 0))
  have hdw_eq : derivWithin (ι ∘ σ) (geodesicInterval I M p v) =ᶠ[𝓝 (0 : ℝ)] deriv (ι ∘ σ) :=
    Filter.eventuallyEq_of_mem hs_nhds fun s hs ↦ derivWithin_of_mem_nhds (hs_open.mem_nhds hs)
  rw [(leviCivitaConnection (𝓡 m) F).accelerationWithin_of_mem_nhds (γ := ι ∘ σ) hs_nhds,
    show extChartAt (𝓡 m) ((ι ∘ σ) 0) ∘ (ι ∘ σ) = ι ∘ σ from rfl,
    derivWithin_of_mem_nhds hs_nhds, hdw_eq.deriv_eq,
    christoffelMap_leviCivita_model_space, zero_apply, zero_apply, add_zero] at hacc_chart
  have horth_mfd : inner ℝ (acceleration (leviCivitaConnection (𝓡 m) F) (ι ∘ σ) 0)
      (mfderiv I (𝓡 m) ι (σ 0) (curveVelocity I σ 0)) = 0 := by
    rw [hacc_eq]; exact inner_manifoldSecondFundamentalForm_mfderiv_eq_zero ι (σ 0)
      (curveVelocity I σ 0) (curveVelocity I σ 0) (curveVelocity I σ 0)
  rw [hacc_chart] at horth_mfd
  have hcast_all : ∀ (y : M) (hy : y = p) (w : TangentSpace I y) (hw : HEq w v),
      inner ℝ ((Trivialization.symmL ℝ (trivializationAt F (TangentSpace (𝓡 m)) (ι y)) (ι y))
          (deriv (deriv (ι ∘ σ)) 0)) (mfderiv I (𝓡 m) ι y w) =
      inner ℝ (deriv (deriv (ι ∘ σ)) 0) (mvfderiv I ι p v) := by
    rintro y rfl w hw; rcases heq_iff_eq.mp hw with rfl
    dsimp only [F]
    rw [mvfderiv_apply_eq_mfderiv_apply, TangentBundle.symmL_model_space]
    rfl
  have hv_heq : HEq (curveVelocity I σ 0) v := by
    rw [← curveVelocityWithin_of_mem_nhds hs_nhds]; exact hgeo.velocity_heq
  exact (hcast_all (σ 0) hgeo.base_eq (curveVelocity I σ 0) hv_heq).symm.trans horth_mfd

/-- Fourth-order ambient chordal distance expansion in normal coordinates:
`|‖ι p - ι (exp_p(e u))‖² - ‖u‖²| ≤ C * ‖u‖⁴` and `‖u‖² / 2 ≤ ‖ι p - ι (exp_p(e u))‖²` on a
small ball around `0`. -/
theorem exists_ambient_norm_sq_sub_le
    {m : ℕ} {ι : M → EuclideanSpace ℝ (Fin m)} (hι : IsIsometricEmbedding I (𝓡 m) ∞ ι)
    (p : M) (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I p)) :
    ∃ r > 0, ∃ C ≥ 0, ∀ u ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) r,
      |‖ι p - ι (riemannianExp I M p (b.repr.symm u))‖ ^ 2 - ‖u‖ ^ 2| ≤ C * ‖u‖ ^ 4 ∧
        ‖u‖ ^ 2 / 2 ≤ ‖ι p - ι (riemannianExp I M p (b.repr.symm u))‖ ^ 2 := by
  let d := Module.finrank ℝ E
  let e : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] TangentSpace I p := b.repr.symm
  let α : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) :=
    fun u ↦ ι (riemannianExp I M p (e u)) - ι p
  have he0 : e 0 = 0 := map_zero e
  have hα_cd : ContDiffAt ℝ 3 α 0 := by
    have hexp : ContMDiffAt 𝓘(ℝ, TangentSpace I p) I ∞ (riemannianExp I M p) (e 0) := by
      simpa using contMDiffAt_riemannianExp (I := I) (zero_mem_expDomain p)
    exact ((contMDiffAt_iff_contDiffAt.mp ((hι.contMDiff.contMDiffAt).comp 0
      (hexp.comp 0 e.toContinuousLinearEquiv.contDiff.contMDiff.contMDiffAt))).of_le
      (by simp)).sub contDiffAt_const
  have hfα0 : ∀ u : EuclideanSpace ℝ (Fin d), fderiv ℝ α 0 u = mvfderiv I ι p (e u) := fun u ↦ by
    have hγ_md : MDifferentiableAt 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (e 0) := by
      simpa [he0] using
        (contMDiffAt_riemannianExp (I := I) (zero_mem_expDomain p)).mdifferentiableAt (by simp)
    have hι_md : MDifferentiableAt I (𝓡 m) ι (riemannianExp I M p (e 0)) := by
      simpa [he0] using hι.contMDiff.mdifferentiableAt (by simp)
    have he_md : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, TangentSpace I p)
        e (0 : EuclideanSpace ℝ (Fin d)) :=
      e.toContinuousLinearEquiv.mdifferentiableAt
    have hsub : fderiv ℝ α 0 = fderiv ℝ (ι ∘ riemannianExp I M p ∘ e) 0 := by
      change fderiv ℝ (fun w ↦ (ι ∘ riemannianExp I M p ∘ e) w - ι p) 0 = _
      exact fderiv_sub_const _
    have hmfd_eq : (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (𝓡 m)
          (ι ∘ riemannianExp I M p ∘ e) (0 : EuclideanSpace ℝ (Fin d)) :
          EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin m)) =
        fderiv ℝ (ι ∘ riemannianExp I M p ∘ e) 0 := mfderiv_eq_fderiv
    have hstep1 := mfderiv_comp_apply (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin d)))
      (I' := I) (I'' := 𝓡 m) (0 : EuclideanSpace ℝ (Fin d))
      hι_md (hγ_md.comp (0 : EuclideanSpace ℝ (Fin d)) he_md) u
    have hstep2 := mfderiv_comp_apply (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin d)))
      (I' := 𝓘(ℝ, TangentSpace I p)) (I'' := I) (0 : EuclideanSpace ℝ (Fin d))
      hγ_md he_md u
    have he_mfd : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) 𝓘(ℝ, TangentSpace I p) e 0 =
        e.toContinuousLinearEquiv.toContinuousLinearMap :=
      e.toContinuousLinearEquiv.hasMFDerivAt.mfderiv
    rw [hsub, ← hmfd_eq]
    refine hstep1.trans ?_
    rw [hstep2, he_mfd]
    have hcast : ∀ (y : M) (hy : y = p) (w : TangentSpace I y) (hw : HEq w (e u)),
        mfderiv I (𝓡 m) ι y w = mvfderiv I ι p (e u) := by
      rintro y rfl w hw; rcases heq_iff_eq.mp hw with rfl; rw [mvfderiv_apply_eq_mfderiv_apply]
    refine hcast (riemannianExp I M p (e 0)) (by simp [he0]) _ ?_
    have hexp0 : (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) 0) (e u) ≍ e u :=
      heq_of_eq (mfderiv_riemannianExp_apply_zero p (e u))
    have hcongr : (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) (e 0)) (e u) ≍
        (mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) 0) (e u) := by
      rw [he0]
    exact hcongr.trans hexp0
  have hL_norm : ∀ u : EuclideanSpace ℝ (Fin d), ‖fderiv ℝ α 0 u‖ = ‖u‖ := fun u ↦ by
    rw [hfα0, ← norm_mfderiv_eq_norm_mvfderiv, hι.norm_mfderiv, e.norm_map]
  have horth : ∀ u : EuclideanSpace ℝ (Fin d),
      inner ℝ (fderiv ℝ (fderiv ℝ α) 0 u u) (fderiv ℝ α 0 u) = 0 := fun u ↦ by
    have hline := ContDiffAt.deriv_deriv_comp_add_smul (f := α) (x := 0) (t := (0 : ℝ)) (y := u)
      (by simpa using hα_cd.of_le (by norm_num))
    simp only [zero_add, zero_smul] at hline
    have hα_line : (fun s : ℝ ↦ α (s • u)) =
        fun s : ℝ ↦ ι (riemannianExp I M p (s • e u)) - ι p := by
      funext s; simp [α, map_smul]
    have hd_sub : deriv (fun s : ℝ ↦ ι (riemannianExp I M p (s • e u)) - ι p) =
        deriv (fun s : ℝ ↦ ι (riemannianExp I M p (s • e u))) :=
      funext fun s ↦ deriv_sub_const _
    rw [← hline, hα_line, hd_sub, hfα0]
    exact second_deriv_submanifold_orthogonal hι p (e u)
  obtain ⟨C₃, hC₃, hb⟩ := Asymptotics.isBigO_iff'.mp hα_cd.isBigO_sub_taylor_two
  simp only [sub_zero, show α 0 = 0 by simp [α],
    Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) 3)] at hb
  obtain ⟨r₀, hr₀, hball⟩ := Metric.eventually_nhds_iff_ball.mp hb
  let B := fderiv ℝ (fderiv ℝ α) 0
  let C : ℝ := 2 * C₃ + ((1 / 2 : ℝ) * ‖B‖ + C₃) ^ 2
  have hC0 : 0 ≤ C := by positivity
  let r : ℝ := min (min r₀ 1) (1 / Real.sqrt (2 * (C + 1)))
  refine ⟨r, lt_min (lt_min hr₀ zero_lt_one) (by positivity), C, hC0, fun u hu ↦ ?_⟩
  have hu_r₀ : u ∈ Metric.ball 0 r₀ :=
    (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _))) hu
  have hu_one : ‖u‖ ≤ 1 := by
    have hlt : ‖u‖ < 1 := by
      simpa [dist_zero_right] using Metric.mem_ball.mp
        ((Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _))) hu)
    exact hlt.le
  have hu_sq_bound : C * ‖u‖ ^ 2 ≤ 1 / 2 := by
    have h1 := Metric.mem_ball.mp ((Metric.ball_subset_ball (min_le_right _ _)) hu)
    rw [dist_zero_right, lt_div_iff₀ (Real.sqrt_pos.mpr (by positivity))] at h1
    have h2 := pow_le_pow_left₀ (by positivity) h1.le 2
    rw [mul_pow, Real.sq_sqrt (by positivity), one_pow] at h2
    have hsq : ‖u‖ ^ 2 ≤ 1 / (2 * (C + 1)) := by rw [le_div_iff₀ (by positivity)]; linarith
    calc C * ‖u‖ ^ 2 ≤ C * (1 / (2 * (C + 1))) := mul_le_mul_of_nonneg_left hsq hC0
      _ ≤ 1 / 2 := by rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  let L := fderiv ℝ α 0 u
  let Q := (2⁻¹ : ℝ) • B u u
  let R := α u - L - Q
  have hQ_norm : ‖Q‖ ≤ (1 / 2 : ℝ) * ‖B‖ * ‖u‖ ^ 2 := by
    simp only [Q, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹)]
    have h2 := B.le_opNorm₂ u u; nlinarith [norm_nonneg B, sq_nonneg ‖u‖]
  have hQR_norm : ‖Q + R‖ ≤ ((1 / 2 : ℝ) * ‖B‖ + C₃) * ‖u‖ ^ 2 := by
    have hcub : ‖u‖ ^ 3 ≤ ‖u‖ ^ 2 := by nlinarith [norm_nonneg u]
    calc ‖Q + R‖ ≤ ‖Q‖ + ‖R‖ := norm_add_le Q R
      _ ≤ (1 / 2 : ℝ) * ‖B‖ * ‖u‖ ^ 2 + C₃ * ‖u‖ ^ 3 := add_le_add hQ_norm (hball u hu_r₀)
      _ ≤ (1 / 2 : ℝ) * ‖B‖ * ‖u‖ ^ 2 + C₃ * ‖u‖ ^ 2 := by gcongr
      _ = ((1 / 2 : ℝ) * ‖B‖ + C₃) * ‖u‖ ^ 2 := by ring
  have hexpand : ‖α u‖ ^ 2 - ‖u‖ ^ 2 = 2 * inner ℝ L R + ‖Q + R‖ ^ 2 := by
    have hα_decomp : α u = L + (Q + R) := by simp [R]
    have hLQ : inner ℝ L Q = 0 := by
      dsimp only [Q, B, L]; rw [inner_smul_right, real_inner_comm _ ((fderiv ℝ α 0) u),
        horth u, mul_zero]
    rw [hα_decomp, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq]
    simp only [inner_add_left, inner_add_right, real_inner_comm Q L,
      real_inner_comm R L, real_inner_comm R Q]
    rw [show inner ℝ Q L = 0 by rw [real_inner_comm, hLQ],
      real_inner_self_eq_norm_sq L, hL_norm u, ← real_inner_self_eq_norm_sq u]
    ring
  have habs_le : |‖ι p - ι (riemannianExp I M p (e u))‖ ^ 2 - ‖u‖ ^ 2| ≤ C * ‖u‖ ^ 4 := by
    rw [norm_sub_rev, hexpand]
    have h1 : |2 * inner ℝ L R| ≤ 2 * C₃ * ‖u‖ ^ 4 := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hcs : |inner ℝ L R| ≤ ‖L‖ * ‖R‖ := abs_real_inner_le_norm L R; rw [hL_norm] at hcs
      calc 2 * |inner ℝ L R| ≤ 2 * (‖u‖ * ‖R‖) := mul_le_mul_of_nonneg_left hcs (by norm_num)
        _ ≤ 2 * (‖u‖ * (C₃ * ‖u‖ ^ 3)) := by gcongr; exact hball u hu_r₀
        _ = 2 * C₃ * ‖u‖ ^ 4 := by ring
    have h2 : ‖Q + R‖ ^ 2 ≤ ((1 / 2 : ℝ) * ‖B‖ + C₃) ^ 2 * ‖u‖ ^ 4 :=
      (pow_le_pow_left₀ (norm_nonneg _) hQR_norm 2).trans_eq (by ring)
    calc |2 * inner ℝ L R + ‖Q + R‖ ^ 2| ≤ |2 * inner ℝ L R| + |‖Q + R‖ ^ 2| := abs_add_le _ _
      _ = |2 * inner ℝ L R| + ‖Q + R‖ ^ 2 := by rw [abs_of_nonneg (sq_nonneg ‖Q + R‖)]
      _ ≤ 2 * C₃ * ‖u‖ ^ 4 + ((1 / 2 : ℝ) * ‖B‖ + C₃) ^ 2 * ‖u‖ ^ 4 := add_le_add h1 h2
      _ = C * ‖u‖ ^ 4 := by simp only [C]; ring
  refine ⟨habs_le, ?_⟩
  have hquad4 : C * ‖u‖ ^ 4 ≤ (1 / 2 : ℝ) * ‖u‖ ^ 2 := by nlinarith [sq_nonneg ‖u‖]
  linarith [(abs_le.mp habs_le).1]

/-- Second Fréchet derivative of `φ ∘ exp_p ∘ b.repr.symm` at `0` coincides with the Riemannian
Hessian `hessian I φ p (b.repr.symm u) (b.repr.symm u)`. -/
theorem fderiv_fderiv_comp_exp_eq_hessian
    (p : M) (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I p))
    {φ : M → ℝ} (hφ : ContMDiffAt I 𝓘(ℝ) 2 φ p)
    (u : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :
    fderiv ℝ (fderiv ℝ (φ ∘ riemannianExp I M p ∘ b.repr.symm)) 0 u u =
      hessian I φ p (b.repr.symm u) (b.repr.symm u) := by
  let e := b.repr.symm
  let ψ : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ := φ ∘ riemannianExp I M p ∘ e
  have hψ : ContDiffAt ℝ 2 ψ 0 := by
    have hexp : ContMDiffAt 𝓘(ℝ, TangentSpace I p) I ∞ (riemannianExp I M p) (e 0) := by
      simpa using contMDiffAt_riemannianExp (I := I) (zero_mem_expDomain p)
    have hφ0 : ContMDiffAt I 𝓘(ℝ) 2 φ (riemannianExp I M p (e 0)) := by
      simpa [riemannianExp_zero] using hφ
    exact contMDiffAt_iff_contDiffAt.mp
      (hφ0.comp 0 ((hexp.comp 0 e.toContinuousLinearEquiv.contDiff.contMDiff.contMDiffAt).of_le
        (by simp)))
  have hline := ContDiffAt.deriv_deriv_comp_add_smul (f := ψ) (x := 0) (t := (0 : ℝ)) (y := u)
    (by simpa using hψ)
  simp only [zero_add, zero_smul] at hline
  obtain ⟨r₀, hr₀, hU⟩ := exists_isNormalDomain_ball (I := I) p
  let v := e u
  let X := normalCoordinateField I M p (Metric.ball 0 r₀) v
  let σ : ℝ → M := fun s ↦ riemannianExp I M p (s • v)
  have hcurve : (fun s : ℝ ↦ ψ (s • u)) = φ ∘ σ := by funext s; simp [ψ, σ, v, map_smul]
  have hnear : ∀ᶠ s in 𝓝 (0 : ℝ), s • v ∈ Metric.ball (0 : TangentSpace I p) r₀ :=
    ((continuous_id.smul continuous_const).continuousAt (x := (0 : ℝ))).preimage_mem_nhds
      (by simpa using Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr₀))
  have hσ0_eq : σ 0 = p := by simp [σ, riemannianExp_zero]
  have hσ0_diff : MDifferentiableAt 𝓘(ℝ, ℝ) I σ 0 := by
    have hd : HasDerivAt (fun s : ℝ ↦ s • v) v 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const v
    have hexp0 : MDifferentiableAt 𝓘(ℝ, TangentSpace I p) I
        (riemannianExp I M p) ((0 : ℝ) • v) := by
      simpa using (contMDiffAt_riemannianExp (I := I) (zero_mem_expDomain p)).mdifferentiableAt
        (by simp)
    exact hexp0.comp (0 : ℝ) hd.differentiableAt.mdifferentiableAt
  have hφ_ev : ∀ᶠ s in 𝓝 (0 : ℝ), ContMDiffAt I 𝓘(ℝ) 2 φ (σ s) := by
    have hφ_nhds : ∀ᶠ x' in 𝓝 (σ 0), ContMDiffAt I 𝓘(ℝ) 2 φ x' := by
      rw [hσ0_eq]; exact (contMDiffAt_iff_contMDiffAt_nhds (by simp)).mp hφ
    exact hσ0_diff.continuousAt.tendsto.eventually hφ_nhds
  have hderiv1 : deriv (φ ∘ σ) =ᶠ[𝓝 (0 : ℝ)] fun s ↦ mvfderiv I φ (σ s) (X (σ s)) := by
    filter_upwards [hnear, hφ_ev] with s hs hφs
    have hσ_diff : MDifferentiableAt 𝓘(ℝ, ℝ) I σ s :=
      ((contMDiffAt_riemannianExp (I := I) (hU.subset_expDomain hs)).mdifferentiableAt
        (by simp)).comp s ((hasDerivAt_id s).smul_const v).differentiableAt.mdifferentiableAt
    have hd := (hasDerivAt_comp_curve (hφs.mdifferentiableAt (by norm_num))
      (hasMFDerivAt_curveVelocity hσ_diff)).deriv
    rwa [hU.curveVelocity_riemannianExp_smul_eq_normalCoordinateField hs] at hd
  have hderiv2 : deriv (deriv (φ ∘ σ)) 0 = mvfderiv I (fun y ↦ mvfderiv I φ y (X y)) p v := by
    rw [hderiv1.deriv_eq]
    have : IsManifold I (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) (by simp)
    have hmv_diff : MDiffAt (fun y ↦ mvfderiv I φ y (X y)) (σ 0) := by
      rw [hσ0_eq]; exact TauCeti.mdifferentiableAt_mvfderiv_apply hφ (by simp)
        (hU.mdifferentiableAt_normalCoordinateField v hU.self_mem_image)
    have hvel0 : curveVelocity I σ 0 = v := by
      have hd : HasDerivAt (fun s : ℝ ↦ s • v) v 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).smul_const v
      change curveVelocity I (riemannianExp I M p ∘ fun s : ℝ ↦ s • v) 0 = v
      rw [curveVelocity_riemannianExp_comp hd (by simp), zero_smul]
      exact mfderiv_riemannianExp_apply_zero p v
    have hd := (hasDerivAt_comp_curve hmv_diff (hasMFDerivAt_curveVelocity hσ0_diff)).deriv
    have hcast : ∀ (y : M) (hxy : y = p) (w : TangentSpace I y) (hw : HEq w v),
        mvfderiv I (fun z ↦ mvfderiv I φ z (X z)) y w =
          mvfderiv I (fun z ↦ mvfderiv I φ z (X z)) p v := by
      rintro y rfl w hw; rcases heq_iff_eq.mp hw with rfl; rfl
    rw [show (fun s ↦ mvfderiv I φ (σ s) (X (σ s))) = (fun y ↦ mvfderiv I φ y (X y)) ∘ σ from rfl,
      hd, hcast (σ 0) hσ0_eq (curveVelocity I σ 0) (by rw [hσ0_eq]; exact heq_of_eq hvel0)]
  have hhess := hessian_apply_eq_mvfderiv_sub p hφ X X
    (hU.mdifferentiableAt_normalCoordinateField v hU.self_mem_image)
  simp only [X, hU.normalCoordinateField_self, hU.leviCivitaConnection_normalCoordinateField_self,
    zero_apply, map_zero, sub_zero] at hhess
  rw [← hline, hcurve, hderiv2, hhess]

end NormalEstimates

end TauCeti.Manifold

end
