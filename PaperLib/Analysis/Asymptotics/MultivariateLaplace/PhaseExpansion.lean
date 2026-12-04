module

public import PaperLib.Analysis.Asymptotics.MultivariateLaplace.Basic

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.TaylorIntegral
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.MeasureTheory.Integral.DivergenceTheorem.CompactSupport
import TauCeti.MeasureTheory.Integral.OddSymmetric

/-!
# Second-Order Self-Normalized Laplace Phase Expansion and Benchmarks

Builds on `PaperLib.Analysis.Asymptotics.MultivariateLaplace.Basic` to prove:
1. The second-order $O(\lambda^{-2})$ self-normalized phase expansion
   `Asymptotics.isBigO_div_integral_mul_exp_neg_mul_sub` under local $C^4$ regularity at a
   global minimizer with positive-definite Euclidean Hessian, via compactly supported Euclidean
   divergence integration by parts and odd-cubic Gaussian symmetry cancellation.
2. The exact $\frac{d}{2\lambda}$ quadratic identity
   `Asymptotics.div_integral_half_quadForm_mul_exp_eq` for every positive-definite quadratic
   phase $\varphi(p) = \frac{1}{2}\langle p, H p\rangle$.
3. The degenerate $C^\infty$ quartic sharpness witness on $\mathbb{R}^1$
   (`Asymptotics.div_integral_quartic_mul_exp_eq`,
   `Asymptotics.not_posDef_euclideanHessian_quartic_zero`,
   `Asymptotics.not_isBigO_div_integral_quartic_sub`) showing that positive definiteness of the
   Hessian cannot be omitted.

## Main declarations

- `Asymptotics.isBigO_div_integral_mul_exp_neg_mul_sub`
- `Asymptotics.div_integral_half_quadForm_mul_exp_eq`
- `Asymptotics.div_integral_quartic_mul_exp_eq`
- `Asymptotics.not_posDef_euclideanHessian_quartic_zero`
- `Asymptotics.not_isBigO_div_integral_quartic_sub`
-/

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace Matrix Topology

namespace Asymptotics

/-! ### 1. Second-Order Self-Normalized Phase Expansion -/

section SecondOrderPhaseExpansion

private lemma abs_exp_sub_exp_le_of_le {u v a : ℝ} (hu : u ≤ -a) (hv : v ≤ -a) :
    |Real.exp u - Real.exp v| ≤ |u - v| * Real.exp (-a) := by
  have aux : ∀ {x y : ℝ}, x ≤ y → y ≤ -a → |Real.exp x - Real.exp y| ≤ |x - y| * Real.exp (-a) := by
    intro x y hxy hya
    have h1 : 1 - Real.exp (x - y) ≤ y - x := by linarith [Real.add_one_le_exp (x - y)]
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hxy)),
      show Real.exp y - Real.exp x = (1 - Real.exp (x - y)) * Real.exp y by
        rw [sub_mul, one_mul, ← Real.exp_add, sub_add_cancel],
      abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hxy)]
    exact mul_le_mul h1 (Real.exp_le_exp.mpr hya) (Real.exp_pos _).le (sub_nonneg.mpr hxy)
  rcases le_total u v with huv | hvu
  · exact aux huv hv
  · rw [abs_sub_comm (Real.exp u), abs_sub_comm u]; exact aux hvu hu

private lemma integral_euclideanDiv_eq_zero {n : ℕ}
    {V : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    (hV : ContDiff ℝ 1 V) (hc : HasCompactSupport V) :
    Integrable (EuclideanGeometry.euclideanDiv V) ∧
      (∫ q : EuclideanSpace ℝ (Fin (n + 1)), EuclideanGeometry.euclideanDiv V q) = 0 := by
  let E := EuclideanSpace ℝ (Fin (n + 1)); let P := Fin (n + 1) → ℝ
  let e : E ≃L[ℝ] P := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (n + 1) ↦ ℝ)
  let f : P → P := fun x ↦ e (V (e.symm x))
  have hf : ContDiff ℝ 1 f := e.contDiff.comp (hV.comp e.symm.contDiff)
  have hfc : HasCompactSupport f := HasCompactSupport.intro (hc.isCompact.image e.continuous)
    fun x hx ↦ by
      have hnot : e.symm x ∉ tsupport V := fun hmem ↦ hx ⟨e.symm x, hmem, e.apply_symm_apply x⟩
      simp [f, image_eq_zero_of_notMem_tsupport hnot]
  obtain ⟨hdiv_int, hdiv_zero⟩ := MeasureTheory.integral_divergence_eq_zero hf hfc
  have hdiv_eq : ∀ x : P, (∑ i : Fin (n + 1), fderiv ℝ f x (Pi.single i 1) i) =
      EuclideanGeometry.euclideanDiv V (WithLp.toLp 2 x) := fun x ↦ by
    rw [EuclideanGeometry.euclideanDiv_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    let ev_i : P →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) ↦ ℝ) i
    let pr_i : E →L[ℝ] ℝ := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin (n + 1) ↦ ℝ) i
    have h1 : fderiv ℝ f x (Pi.single i 1) i = fderiv ℝ (ev_i ∘ f) x (Pi.single i 1) := by
      rw [(ev_i.hasFDerivAt.comp x ((hf.differentiable one_ne_zero x).hasFDerivAt)).fderiv]; rfl
    have hVi_diff : DifferentiableAt ℝ (fun y : E ↦ V y i) (e.symm x) :=
      pr_i.differentiableAt.comp (e.symm x) (hV.differentiable one_ne_zero (e.symm x))
    rw [h1, show ev_i ∘ f = (fun y : E ↦ V y i) ∘ e.symm from rfl,
      fderiv_comp x hVi_diff e.symm.differentiableAt, ContinuousLinearMap.comp_apply, e.symm.fderiv]
    rfl
  refine ⟨?_, ?_⟩
  · rw [← (PiLp.volume_preserving_toLp (Fin (n + 1))).integrable_comp_emb
      (MeasurableEquiv.toLp 2 P).measurableEmbedding]
    exact hdiv_int.congr (Eventually.of_forall hdiv_eq)
  · rw [← (PiLp.volume_preserving_toLp (Fin (n + 1))).integral_comp
      (MeasurableEquiv.toLp 2 P).measurableEmbedding, ← hdiv_zero]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ (hdiv_eq x).symm)

private lemma euclideanDiv_cutoff_exp_smul_id {d : ℕ}
    {χ ψ : EuclideanSpace ℝ (Fin d) → ℝ} {lam : ℝ} {q : EuclideanSpace ℝ (Fin d)}
    (hχ : DifferentiableAt ℝ χ q) (hψ : DifferentiableAt ℝ ψ q) :
    EuclideanGeometry.euclideanDiv (fun y ↦ (χ y * Real.exp (-lam * ψ y)) • y) q =
      ((d : ℝ) * χ q + ⟪q, gradient χ q⟫_ℝ - lam * χ q * ⟪q, gradient ψ q⟫_ℝ) *
        Real.exp (-lam * ψ q) := by
  let E := EuclideanSpace ℝ (Fin d); let s : E → ℝ := fun y ↦ χ y * Real.exp (-lam * ψ y)
  have hs_fd : HasFDerivAt s (χ q • (Real.exp (-lam * ψ q) • (-lam • fderiv ℝ ψ q)) +
      Real.exp (-lam * ψ q) • fderiv ℝ χ q) q :=
    hχ.hasFDerivAt.mul ((hψ.hasFDerivAt.const_mul (-lam)).exp)
  have hV_fd : HasFDerivAt (fun y : E ↦ s y • y)
      (s q • ContinuousLinearMap.id ℝ E + (fderiv ℝ s q).smulRight q) q :=
    (hs_fd.differentiableAt.hasFDerivAt).smul (hasFDerivAt_id q)
  rw [EuclideanGeometry.euclideanDiv_eq_sum_inner hV_fd.differentiableAt, hV_fd.fderiv]
  have hsum_split : (∑ i : Fin d, ⟪EuclideanGeometry.stdBasisVec i,
      (s q • ContinuousLinearMap.id ℝ E + (fderiv ℝ s q).smulRight q)
        (EuclideanGeometry.stdBasisVec i)⟫_ℝ) = (d : ℝ) * s q + fderiv ℝ s q q := by
    let L_s : E →L[ℝ] ℝ := fderiv ℝ s q
    have hterm : ∀ i : Fin d, ⟪EuclideanGeometry.stdBasisVec i,
        (s q • ContinuousLinearMap.id ℝ E + L_s.smulRight q) (EuclideanGeometry.stdBasisVec i)⟫_ℝ =
        s q + q i * L_s (EuclideanGeometry.stdBasisVec i) := fun i ↦ by
      simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply,
        ContinuousLinearMap.smulRight_apply, inner_add_right, real_inner_smul_right,
        EuclideanGeometry.inner_stdBasisVec_left, EuclideanGeometry.stdBasisVec_apply, ite_true]
      ring
    have hfq : (∑ i : Fin d, q i * L_s (EuclideanGeometry.stdBasisVec i)) = L_s q := by
      conv_rhs => rw [← EuclideanGeometry.sum_smul_stdBasisVec q, map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul]
    change (∑ i : Fin d, ⟪EuclideanGeometry.stdBasisVec i,
      (s q • ContinuousLinearMap.id ℝ E + L_s.smulRight q) (EuclideanGeometry.stdBasisVec i)⟫_ℝ) =
      (d : ℝ) * s q + L_s q
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, hfq]
  rw [hsum_split, hs_fd.fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul]
  rw [← inner_gradient_left (f := χ), real_inner_comm (gradient χ q),
    ← inner_gradient_left (f := ψ), real_inner_comm (gradient ψ q)]
  dsimp only [s]; ring

private lemma ray_taylor_four_bounds {d : ℕ} {ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    {q : EuclideanSpace ℝ (Fin d)} {M₃ M₄ : ℝ} (hψ0 : ψ 0 = 0) (hd1 : fderiv ℝ ψ 0 = 0)
    (hseg_C4 : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 4 ψ (0 + t • q))
    (hbd₃ : ∀ t ∈ Icc (0 : ℝ) 1, ‖iteratedFDeriv ℝ 3 ψ (0 + t • q)‖ ≤ M₃)
    (hbd₄ : ∀ t ∈ Icc (0 : ℝ) 1, ‖iteratedFDeriv ℝ 4 ψ (0 + t • q)‖ ≤ M₄) :
    |ψ q - (1 / 2 : ℝ) * iteratedFDeriv ℝ 2 ψ 0 (fun _ ↦ q)| ≤ M₃ * ‖q‖ ^ 3 ∧
      |(ψ q - (1 / 2 : ℝ) * ⟪q, gradient ψ q⟫_ℝ) +
        (1 / 12 : ℝ) * iteratedFDeriv ℝ 3 ψ 0 (fun _ ↦ q)| ≤ M₄ * ‖q‖ ^ 4 := by
  let v : (k : ℕ) → ℝ → ℝ := fun k t ↦ iteratedFDeriv ℝ k ψ (0 + t • q) (fun _ : Fin k ↦ q)
  have hv_deriv : ∀ k : ℕ, k < 4 → ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (v k) (v (k + 1) t) t := by
    intro k hk t ht
    have hf' := (hseg_C4 t ht).differentiableAt_iteratedFDeriv (by exact_mod_cast hk)
    have hv_diff : DifferentiableAt ℝ (v k) t :=
      (hf'.continuousMultilinear_apply_const (fun _ ↦ q)).comp t
        ((differentiableAt_id.smul_const q).const_add 0)
    have hck : ContDiffAt ℝ (k + 1) ψ (0 + t • q) :=
      (hseg_C4 t ht).of_le (by exact_mod_cast Nat.succ_le_of_lt hk)
    exact hv_diff.hasDerivAt.congr_deriv hck.deriv_fderiv_add_smul
  have hv_cont : ∀ k : ℕ, k ≤ 4 → ContinuousOn (v k) (Set.uIcc 0 1) := fun k hk ↦ by
    rw [Set.uIcc_of_le zero_le_one]; intro t ht
    have hc := ((hseg_C4 t ht).iteratedFDeriv_right (i := k) (m := 0)
      (by exact_mod_cast (show 0 + k ≤ 4 by omega))).continuousAt
    exact (hc.comp (x := t) (by fun_prop)).continuousWithinAt.eval_const _
  have hv00 : v 0 0 = 0 := by simp [v, hψ0]
  have hv01 : v 0 1 = ψ q := by simp [v]
  have hv10 : v 1 0 = 0 := by simp [v, hd1]
  have hv11 : v 1 1 = ⟪q, gradient ψ q⟫_ℝ := by
    simp only [v, one_smul, zero_add, iteratedFDeriv_one_apply]
    rw [← inner_gradient_left, real_inner_comm]
  have hp1 : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t :=
    fun t ↦ ((hasDerivAt_id t).const_sub 1).congr_deriv (by ring)
  have hp2 : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * (1 - s) ^ 2) (-(1 - t)) t :=
    fun t ↦ (((hp1 t).pow 2).const_mul (1 / 2 : ℝ)).congr_deriv (by ring)
  have hp3 : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ (1 / 6 : ℝ) * (1 - s) ^ 3)
      (-(1 / 2 : ℝ) * (1 - t) ^ 2) t :=
    fun t ↦ (((hp1 t).pow 3).const_mul (1 / 6 : ℝ)).congr_deriv (by ring)
  let C_fn : ℝ → ℝ := fun t ↦ v 0 t + (1 - t) * v 1 t + (1 / 2 : ℝ) * (1 - t) ^ 2 * v 2 t
  have hC_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt C_fn ((1 / 2 : ℝ) * (1 - t) ^ 2 * v 3 t) t := by
    rw [Set.uIcc_of_le zero_le_one]; intro t ht
    exact (((hv_deriv 0 (by omega) t ht).add ((hp1 t).mul (hv_deriv 1 (by omega) t ht))).add
      ((hp2 t).mul (hv_deriv 2 (by omega) t ht))).congr_deriv (by ring)
  have hC_ftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hC_deriv
    (((Continuous.continuousOn (by fun_prop)).mul (hv_cont 3 (by omega))).intervalIntegrable)
  rw [show C_fn 1 - C_fn 0 = ψ q - (1 / 2 : ℝ) * iteratedFDeriv ℝ 2 ψ 0 (fun _ ↦ q) by
    dsimp only [C_fn]; rw [hv00, hv01, hv10]; simp only [v, zero_smul, add_zero]; ring] at hC_ftc
  let Φ_fn : ℝ → ℝ := fun t ↦
    (v 0 t + (1 - t) * v 1 t + (1 / 2 : ℝ) * (1 - t) ^ 2 * v 2 t +
      (1 / 6 : ℝ) * (1 - t) ^ 3 * v 3 t) -
      (1 / 2 : ℝ) * (v 1 t + (1 - t) * v 2 t + (1 / 2 : ℝ) * (1 - t) ^ 2 * v 3 t)
  have hΦ_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt Φ_fn (((1 / 6 : ℝ) * (1 - t) ^ 3 - (1 / 4 : ℝ) * (1 - t) ^ 2) * v 4 t) t := by
    rw [Set.uIcc_of_le zero_le_one]; intro t ht
    have hd1' := hv_deriv 1 (by omega) t ht; have hd2 := hv_deriv 2 (by omega) t ht
    have hd3 := hv_deriv 3 (by omega) t ht
    exact (((((hv_deriv 0 (by omega) t ht).add ((hp1 t).mul hd1')).add ((hp2 t).mul hd2)).add
      ((hp3 t).mul hd3)).sub (((hd1'.add ((hp1 t).mul hd2)).add ((hp2 t).mul hd3)).const_mul
      (1 / 2 : ℝ))).congr_deriv (by ring)
  have hΦ_ftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hΦ_deriv
    (((Continuous.continuousOn (by fun_prop)).mul (hv_cont 4 le_rfl)).intervalIntegrable)
  rw [show Φ_fn 1 - Φ_fn 0 =
      (ψ q - (1 / 2 : ℝ) * ⟪q, gradient ψ q⟫_ℝ) +
        (1 / 12 : ℝ) * iteratedFDeriv ℝ 3 ψ 0 (fun _ ↦ q) by
    dsimp only [Φ_fn]; rw [hv00, hv01, hv10, hv11]
    simp only [v, zero_smul, add_zero]; ring] at hΦ_ftc
  refine ⟨?_, ?_⟩
  · rw [← hC_ftc, ← Real.norm_eq_abs]
    have hpt : ∀ t ∈ Set.uIoc (0 : ℝ) 1, ‖(1 / 2 : ℝ) * (1 - t) ^ 2 * v 3 t‖ ≤ M₃ * ‖q‖ ^ 3 := by
      rw [Set.uIoc_of_le zero_le_one]; intro t ht
      have hop := (iteratedFDeriv ℝ 3 ψ (0 + t • q)).le_opNorm (fun _ : Fin 3 ↦ q)
      rw [Fin.prod_const] at hop
      rw [norm_mul, Real.norm_of_nonneg (by positivity)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (by nlinarith [ht.1, ht.2])).trans
        (hop.trans (mul_le_mul_of_nonneg_right (hbd₃ t ⟨ht.1.le, ht.2⟩)
          (pow_nonneg (norm_nonneg q) 3)))
    simpa using intervalIntegral.norm_integral_le_of_norm_le_const hpt
  · rw [← hΦ_ftc, ← Real.norm_eq_abs]
    have hpt : ∀ t ∈ Set.uIoc (0 : ℝ) 1,
        ‖((1 / 6 : ℝ) * (1 - t) ^ 3 - (1 / 4 : ℝ) * (1 - t) ^ 2) * v 4 t‖ ≤ M₄ * ‖q‖ ^ 4 := by
      rw [Set.uIoc_of_le zero_le_one]; intro t ht
      have hop := (iteratedFDeriv ℝ 4 ψ (0 + t • q)).le_opNorm (fun _ : Fin 4 ↦ q)
      rw [Fin.prod_const] at hop
      have hc_le : ‖(1 / 6 : ℝ) * (1 - t) ^ 3 - (1 / 4 : ℝ) * (1 - t) ^ 2‖ ≤ 1 := by
        rw [Real.norm_eq_abs, abs_le]
        have h0 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
        have hp2_le : (1 - t) ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
        exact ⟨by nlinarith [pow_nonneg h0 3], by nlinarith [sq_nonneg (1 - t), ht.1]⟩
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) hc_le).trans
        (hop.trans (mul_le_mul_of_nonneg_right (hbd₄ t ⟨ht.1.le, ht.2⟩)
          (pow_nonneg (norm_nonneg q) 4)))
    simpa using intervalIntegral.norm_integral_le_of_norm_le_const hpt

private lemma setIntegral_ball_le_norm_pow_gaussian {d : ℕ} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    {r c₀ lam A : ℝ} (k : ℕ) (hc₀ : 0 < c₀) (hlam : 0 < lam) (hA : 0 ≤ A)
    (hg_int : IntegrableOn g (ball 0 r))
    (hg_bd : ∀ q ∈ ball (0 : EuclideanSpace ℝ (Fin d)) r,
      ‖g q‖ ≤ A * (‖q‖ ^ k * Real.exp (-(c₀ * lam) * ‖q‖ ^ 2))) :
    ‖∫ q in ball (0 : EuclideanSpace ℝ (Fin d)) r, g q‖ ≤
      A * lam ^ (-(d : ℝ) / 2 - (k : ℝ) / 2) *
        ∫ y : EuclideanSpace ℝ (Fin d), ‖y‖ ^ k * Real.exp (-c₀ * ‖y‖ ^ 2) := by
  have hint := integrable_norm_pow_mul_exp_neg_mul_norm_sq (d := d) k (mul_pos hc₀ hlam)
  refine (norm_integral_le_integral_norm _).trans ((setIntegral_mono_on hg_int.norm
    (hint.const_mul A).integrableOn measurableSet_ball hg_bd).trans ?_)
  refine (setIntegral_le_integral (hint.const_mul A)
    (Eventually.of_forall fun _ ↦ mul_nonneg hA (by positivity))).trans_eq ?_
  rw [integral_const_mul, show (∫ q : EuclideanSpace ℝ (Fin d),
      ‖q‖ ^ k * Real.exp (-(c₀ * lam) * ‖q‖ ^ 2)) =
      ∫ q, ‖q‖ ^ k * Real.exp (-c₀ * lam * ‖q‖ ^ 2) from
    integral_congr_ae (Eventually.of_forall fun _ ↦ by ring_nf),
    integral_norm_pow_mul_exp_neg_mul_lam_norm_sq k hc₀ hlam, ← mul_assoc]

private lemma centered_phase_ball_bound {d : ℕ} {ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    {H : Matrix (Fin d) (Fin d) ℝ} {r c₀ M₃ M₄ lam : ℝ}
    (hc₀ : 0 < c₀) (hM₃0 : 0 ≤ M₃) (hM₄0 : 0 ≤ M₄) (hlam : 0 < lam)
    (hψ_cont : ContinuousOn ψ (closedBall 0 r))
    (hg_cont : ContinuousOn (gradient ψ) (closedBall 0 r))
    (hP₃_norm : ‖iteratedFDeriv ℝ 3 ψ 0‖ ≤ M₃)
    (hH_lo : ∀ q : EuclideanSpace ℝ (Fin d),
      c₀ * ‖q‖ ^ 2 ≤ (1 / 2 : ℝ) * ⟪q, EuclideanGeometry.matVecMul H q⟫_ℝ)
    (htaylor : ∀ q ∈ ball (0 : EuclideanSpace ℝ (Fin d)) r,
      |ψ q - (1 / 2 : ℝ) * ⟪q, EuclideanGeometry.matVecMul H q⟫_ℝ| ≤ M₃ * ‖q‖ ^ 3 ∧
        |(ψ q - (1 / 2 : ℝ) * ⟪q, gradient ψ q⟫_ℝ) +
          (1 / 12 : ℝ) * iteratedFDeriv ℝ 3 ψ 0 (fun _ : Fin 3 ↦ q)| ≤ M₄ * ‖q‖ ^ 4 ∧
        c₀ * ‖q‖ ^ 2 ≤ ψ q) :
    ‖∫ q in ball (0 : EuclideanSpace ℝ (Fin d)) r,
        (ψ q - (1 / 2 : ℝ) * ⟪q, gradient ψ q⟫_ℝ) * Real.exp (-lam * ψ q)‖ ≤
      (M₄ * (∫ y : EuclideanSpace ℝ (Fin d), ‖y‖ ^ 4 * Real.exp (-c₀ * ‖y‖ ^ 2)) +
        (1 / 12 : ℝ) * M₃ ^ 2 *
          ∫ y : EuclideanSpace ℝ (Fin d), ‖y‖ ^ 6 * Real.exp (-c₀ * ‖y‖ ^ 2)) *
        lam ^ (-(d : ℝ) / 2 - 2) := by
  let E := EuclideanSpace ℝ (Fin d); let B := ball (0 : E) r
  let ψ₂ : E → ℝ := fun q ↦ (1 / 2 : ℝ) * ⟪q, EuclideanGeometry.matVecMul H q⟫_ℝ
  let P₃ : E → ℝ := fun q ↦ iteratedFDeriv ℝ 3 ψ 0 (fun _ : Fin 3 ↦ q)
  let R₄ : E → ℝ := fun q ↦ (ψ q - (1 / 2 : ℝ) * ⟪q, gradient ψ q⟫_ℝ) + (1 / 12 : ℝ) * P₃ q
  have hP₃_cont : Continuous P₃ :=
    (map_continuous (iteratedFDeriv ℝ 3 ψ 0)).comp (continuous_pi fun _ ↦ continuous_id)
  have hint_on : ∀ {f : E → ℝ}, ContinuousOn f (closedBall 0 r) → IntegrableOn f B := fun hf ↦
    (hf.integrableOn_compact (isCompact_closedBall (0 : E) r)).mono_set ball_subset_closedBall
  have hexp_ψ_cont : ContinuousOn (fun q : E ↦ Real.exp (-lam * ψ q)) (closedBall 0 r) :=
    Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hψ_cont)
  have hR₄_int : IntegrableOn (fun q ↦ R₄ q * Real.exp (-lam * ψ q)) B := hint_on
    (((hψ_cont.sub (continuousOn_const.mul (continuousOn_id.inner hg_cont))).add
      (continuousOn_const.mul hP₃_cont.continuousOn)).mul hexp_ψ_cont)
  have hP₃_ψ_int : IntegrableOn (fun q ↦ P₃ q * Real.exp (-lam * ψ q)) B :=
    hint_on (hP₃_cont.continuousOn.mul hexp_ψ_cont)
  have hP₃_ψ₂_int : IntegrableOn (fun q ↦ P₃ q * Real.exp (-lam * ψ₂ q)) B := hint_on
    ((hP₃_cont.mul (Real.continuous_exp.comp (continuous_const.mul (continuous_const.mul
      (continuous_id.inner (Matrix.toEuclideanCLM (𝕜 := ℝ) H).continuous))))).continuousOn)
  have hodd_zero : ∫ q in B, P₃ q * Real.exp (-lam * ψ₂ q) = 0 := by
    rw [← integral_indicator measurableSet_ball]
    refine MeasureTheory.integral_eq_zero_of_odd fun q ↦ ?_
    have hmem_neg : -q ∈ B ↔ q ∈ B := by simp [B]
    by_cases hq : q ∈ B
    · rw [indicator_of_mem (hmem_neg.mpr hq), indicator_of_mem hq]
      have hP₃_odd : P₃ (-q) = -P₃ q := by
        dsimp only [P₃]
        rw [show (fun _ : Fin 3 ↦ -q) = fun _ : Fin 3 ↦ (-1 : ℝ) • q by ext; simp,
          ContinuousMultilinearMap.map_smul_univ, Fin.prod_const]; norm_num
      have hψ₂_even : ψ₂ (-q) = ψ₂ q := by
        dsimp only [ψ₂]
        rw [EuclideanGeometry.matVecMul_neg, inner_neg_left, inner_neg_right, neg_neg]
      rw [hP₃_odd, hψ₂_even]; ring
    · rw [indicator_of_notMem (mt hmem_neg.mp hq), indicator_of_notMem hq, neg_zero]
  have hdecomp : (∫ q in B, (ψ q - (1 / 2 : ℝ) * ⟪q, gradient ψ q⟫_ℝ) * Real.exp (-lam * ψ q)) =
      (∫ q in B, R₄ q * Real.exp (-lam * ψ q)) -
        (1 / 12 : ℝ) * ∫ q in B, P₃ q * (Real.exp (-lam * ψ q) - Real.exp (-lam * ψ₂ q)) := by
    rw [show (fun q ↦ (ψ q - (1 / 2 : ℝ) * ⟪q, gradient ψ q⟫_ℝ) * Real.exp (-lam * ψ q)) =
        fun q ↦ R₄ q * Real.exp (-lam * ψ q) - (1 / 12 : ℝ) * (P₃ q * Real.exp (-lam * ψ q)) by
      ext q; dsimp only [R₄]; ring,
      integral_sub hR₄_int (hP₃_ψ_int.const_mul _), integral_const_mul]
    congr 2
    rw [show (fun q ↦ P₃ q * (Real.exp (-lam * ψ q) - Real.exp (-lam * ψ₂ q))) =
        fun q ↦ P₃ q * Real.exp (-lam * ψ q) - P₃ q * Real.exp (-lam * ψ₂ q) by ext q; ring,
      integral_sub hP₃_ψ_int hP₃_ψ₂_int, hodd_zero, sub_zero]
  have hR₄_bd : ‖∫ q in B, R₄ q * Real.exp (-lam * ψ q)‖ ≤
      M₄ * (∫ y : E, ‖y‖ ^ 4 * Real.exp (-c₀ * ‖y‖ ^ 2)) * lam ^ (-(d : ℝ) / 2 - 2) := by
    refine (setIntegral_ball_le_norm_pow_gaussian 4 hc₀ hlam hM₄0 hR₄_int fun q hq ↦ ?_).trans_eq ?_
    · obtain ⟨-, hb4, hψ_ge⟩ := htaylor q hq
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), ← mul_assoc]
      exact mul_le_mul hb4 (Real.exp_le_exp.mpr (by nlinarith)) (Real.exp_pos _).le
        (mul_nonneg hM₄0 (pow_nonneg (norm_nonneg q) 4))
    · rw [show -(d : ℝ) / 2 - (4 : ℕ) / 2 = -(d : ℝ) / 2 - 2 by norm_num]; ring
  have hP₃_bd : ‖∫ q in B, P₃ q * (Real.exp (-lam * ψ q) - Real.exp (-lam * ψ₂ q))‖ ≤
      M₃ ^ 2 * (∫ y : E, ‖y‖ ^ 6 * Real.exp (-c₀ * ‖y‖ ^ 2)) * lam ^ (-(d : ℝ) / 2 - 2) := by
    have hint_sub : IntegrableOn
        (fun q ↦ P₃ q * (Real.exp (-lam * ψ q) - Real.exp (-lam * ψ₂ q))) B :=
      (hP₃_ψ_int.sub hP₃_ψ₂_int).congr_fun (fun _ _ ↦ by simp only [Pi.sub_apply]; ring)
        measurableSet_ball
    refine (setIntegral_ball_le_norm_pow_gaussian 6 hc₀ hlam (by positivity : 0 ≤ M₃ ^ 2 * lam)
      hint_sub fun q hq ↦ ?_).trans_eq ?_
    · obtain ⟨hb3, -, hψ_ge⟩ := htaylor q hq
      have hψ₂_ge : c₀ * ‖q‖ ^ 2 ≤ ψ₂ q := hH_lo q
      have hexp_diff : |Real.exp (-lam * ψ q) - Real.exp (-lam * ψ₂ q)| ≤
          (lam * M₃ * ‖q‖ ^ 3) * Real.exp (-(c₀ * lam * ‖q‖ ^ 2)) := by
        have h1 := abs_exp_sub_exp_le_of_le (u := -lam * ψ q) (v := -lam * ψ₂ q)
          (a := c₀ * lam * ‖q‖ ^ 2) (by nlinarith) (by nlinarith)
        have h2 : |-lam * ψ q - -lam * ψ₂ q| ≤ lam * (M₃ * ‖q‖ ^ 3) := by
          rw [show -lam * ψ q - -lam * ψ₂ q = -lam * (ψ q - ψ₂ q) by ring,
            abs_mul, abs_neg, abs_of_pos hlam]
          exact mul_le_mul_of_nonneg_left hb3 hlam.le
        exact h1.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le)
      have hP₃_le : |P₃ q| ≤ M₃ * ‖q‖ ^ 3 := by
        rw [← Real.norm_eq_abs]
        have hop := (iteratedFDeriv ℝ 3 ψ 0).le_opNorm (fun _ : Fin 3 ↦ q)
        rw [Fin.prod_const] at hop
        exact hop.trans (mul_le_mul_of_nonneg_right hP₃_norm (pow_nonneg (norm_nonneg q) 3))
      rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_mul hP₃_le hexp_diff (abs_nonneg _) (by positivity)).trans_eq
        (by rw [show -(c₀ * lam * ‖q‖ ^ 2) = -(c₀ * lam) * ‖q‖ ^ 2 by ring]; ring)
    · have hrp : lam * lam ^ (-(d : ℝ) / 2 - (6 : ℕ) / 2) = lam ^ (-(d : ℝ) / 2 - 2) := by
        have h1 := Real.rpow_add hlam 1 (-(d : ℝ) / 2 - (6 : ℕ) / 2)
        rw [Real.rpow_one] at h1; rw [← h1]; congr 1; norm_num; ring
      calc M₃ ^ 2 * lam * lam ^ (-(d : ℝ) / 2 - (6 : ℕ) / 2) *
            (∫ y : E, ‖y‖ ^ 6 * Real.exp (-c₀ * ‖y‖ ^ 2))
          = M₃ ^ 2 * (∫ y : E, ‖y‖ ^ 6 * Real.exp (-c₀ * ‖y‖ ^ 2)) *
              (lam * lam ^ (-(d : ℝ) / 2 - (6 : ℕ) / 2)) := by ring
        _ = _ := by rw [hrp]
  rw [hdecomp]
  have htri : ‖(∫ q in B, R₄ q * Real.exp (-lam * ψ q)) -
      (1 / 12 : ℝ) * ∫ q in B, P₃ q * (Real.exp (-lam * ψ q) - Real.exp (-lam * ψ₂ q))‖ ≤
      ‖∫ q in B, R₄ q * Real.exp (-lam * ψ q)‖ +
        (1 / 12 : ℝ) * ‖∫ q in B, P₃ q * (Real.exp (-lam * ψ q) - Real.exp (-lam * ψ₂ q))‖ := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, Real.norm_of_nonneg (show 0 ≤ (1 / 12 : ℝ) by positivity)]
  linarith [hR₄_bd, hP₃_bd]

private lemma centered_phase_tail_bounds {d : ℕ}
    {ψ χ : EuclideanSpace ℝ (Fin d) → ℝ} {σ₀ δ η M_χ M₁ lam : ℝ}
    (hδ : 0 < δ) (hη : 0 < η) (hM_χ0 : 0 ≤ M_χ) (hM₁0 : 0 ≤ M₁)
    (hlam : max 1 (σ₀ + 2 + 2 * |σ₀|) < lam)
    (hψ_nonneg : ∀ q, 0 ≤ ψ q) (hsep : ∀ q, δ / 2 ≤ ‖q‖ → η ≤ ψ q)
    (hψ_int : Integrable (fun q ↦ Real.exp (-σ₀ * ψ q)))
    (hint_num : Integrable (fun q ↦ (ψ q - (d : ℝ) / (2 * lam)) * Real.exp (-lam * ψ q)))
    (hχ_smooth : ContDiff ℝ ∞ χ) (hχ_range : range χ ⊆ Icc 0 1)
    (hχ_tsupp : tsupport χ ⊆ ball 0 δ) (hgrad_χ : ∀ q, ‖gradient χ q‖ ≤ M_χ)
    (hψ_diff_on : ∀ q ∈ ball (0 : EuclideanSpace ℝ (Fin d)) δ,
      DifferentiableAt ℝ ψ q ∧ ‖gradient ψ q‖ ≤ M₁)
    (hdiv_int : Integrable
      (EuclideanGeometry.euclideanDiv (fun q ↦ χ q • (Real.exp (-lam * ψ q) • q)))) :
    ‖∫ q in (ball (0 : EuclideanSpace ℝ (Fin d)) (δ / 2))ᶜ,
        (ψ q - (d : ℝ) / (2 * lam)) * Real.exp (-lam * ψ q)‖ +
      ‖(1 / (2 * lam)) * ∫ q in (ball (0 : EuclideanSpace ℝ (Fin d)) (δ / 2))ᶜ,
        EuclideanGeometry.euclideanDiv (fun q ↦ χ q • (Real.exp (-lam * ψ q) • q)) q‖ ≤
      (Real.exp (σ₀ * η) * (1 + (d : ℝ) / 2) * (∫ q, Real.exp (-σ₀ * ψ q)) +
        ((d : ℝ) + δ * M_χ + δ * M₁) * volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) δ)) *
        Real.exp (-(η / 2) * lam) := by
  let E := EuclideanSpace ℝ (Fin d); let B := ball (0 : E) (δ / 2)
  let V : E → E := fun q ↦ χ q • (Real.exp (-lam * ψ q) • q)
  have hlam_gt1 : 1 < lam := (le_max_left _ _).trans_lt hlam
  have hlam_pos : 0 < lam := zero_lt_one.trans hlam_gt1
  have hlam_hi : σ₀ + 2 + 2 * |σ₀| < lam := (le_max_right _ _).trans_lt hlam
  have h1_bd : ‖∫ q in Bᶜ, (ψ q - (d : ℝ) / (2 * lam)) * Real.exp (-lam * ψ q)‖ ≤
      Real.exp (σ₀ * η) * (1 + (d : ℝ) / 2) * (∫ q : E, Real.exp (-σ₀ * ψ q)) *
        Real.exp (-(η / 2) * lam) := by
    refine (norm_integral_le_integral_norm _).trans ?_
    refine (setIntegral_mono_on hint_num.norm.integrableOn (hψ_int.const_mul
      (Real.exp (σ₀ * η) * (1 + (d : ℝ) / 2) * Real.exp (-(η / 2) * lam))).integrableOn
      measurableSet_ball.compl fun q hq ↦ ?_).trans ?_
    · have hψ_η : η ≤ ψ q := hsep q (by simpa [B, mem_ball_zero_iff] using hq)
      have ht_exp : ψ q * Real.exp (-ψ q) ≤ 1 := by
        rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
        exact (le_add_of_nonneg_left zero_le_one).trans
          (by simpa [add_comm] using Real.add_one_le_exp (ψ q))
      have hexp1 : Real.exp (-(lam - σ₀ - 1) * ψ q) ≤
          Real.exp (σ₀ * η) * Real.exp (-(η / 2) * lam) := by
        rw [← Real.exp_add, Real.exp_le_exp]
        have hmul_η :=
          mul_le_mul_of_nonneg_left hψ_η (show 0 ≤ lam - σ₀ - 1 by linarith [le_abs_self σ₀])
        nlinarith [abs_nonneg σ₀, le_abs_self σ₀, neg_le_abs σ₀]
      have hexp2 : Real.exp (-(lam - σ₀) * ψ q) ≤
          Real.exp (σ₀ * η) * Real.exp (-(η / 2) * lam) :=
        (Real.exp_le_exp.mpr (by nlinarith [hψ_nonneg q])).trans hexp1
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hd_div : |(d : ℝ) / (2 * lam)| ≤ (d : ℝ) / 2 := by
        rw [abs_of_nonneg (by positivity)]
        exact div_le_div_of_nonneg_left (Nat.cast_nonneg d) zero_lt_two (by linarith)
      have habs : |ψ q - (d : ℝ) / (2 * lam)| ≤ ψ q + (d : ℝ) / 2 :=
        (abs_sub _ _).trans (by rw [abs_of_nonneg (hψ_nonneg q)]; linarith)
      have hp1 : ψ q * Real.exp (-lam * ψ q) ≤
          Real.exp (σ₀ * η) * Real.exp (-(η / 2) * lam) * Real.exp (-σ₀ * ψ q) := by
        rw [show ψ q * Real.exp (-lam * ψ q) =
          (ψ q * Real.exp (-ψ q)) * Real.exp (-(lam - σ₀ - 1) * ψ q) * Real.exp (-σ₀ * ψ q) by
          rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]; congr 2; ring]
        exact mul_le_mul_of_nonneg_right
          ((mul_le_of_le_one_left (Real.exp_pos _).le ht_exp).trans hexp1) (Real.exp_pos _).le
      have hp2 : ((d : ℝ) / 2) * Real.exp (-lam * ψ q) ≤
          ((d : ℝ) / 2) * (Real.exp (σ₀ * η) * Real.exp (-(η / 2) * lam)) *
            Real.exp (-σ₀ * ψ q) := by
        rw [show Real.exp (-lam * ψ q) = Real.exp (-(lam - σ₀) * ψ q) * Real.exp (-σ₀ * ψ q) by
          rw [← Real.exp_add]; congr 1; ring, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hexp2 (by positivity)) (Real.exp_pos _).le
      nlinarith [mul_le_mul_of_nonneg_right habs (Real.exp_pos (-lam * ψ q)).le]
    · rw [integral_const_mul]
      exact (mul_le_mul_of_nonneg_left
        (setIntegral_le_integral hψ_int (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le))
        (by positivity)).trans_eq (by ring)
  have h2_bd : ‖(1 / (2 * lam)) * ∫ q in Bᶜ, EuclideanGeometry.euclideanDiv V q‖ ≤
      ((d : ℝ) + δ * M_χ + δ * M₁) * volume.real (ball (0 : E) δ) * Real.exp (-(η / 2) * lam) := by
    rw [norm_mul, Real.norm_of_nonneg (by positivity)]
    let C_ann := ((d : ℝ) + δ * M_χ + lam * δ * M₁) * Real.exp (-lam * η)
    have hC_ann0 : 0 ≤ C_ann := by positivity
    have hind_int :=
      (integrableOn_const (μ := volume) (C := C_ann) measure_ball_lt_top.ne).integrable_indicator
        (s := ball (0 : E) δ) measurableSet_ball
    have hdiv_le : ‖∫ q in Bᶜ, EuclideanGeometry.euclideanDiv V q‖ ≤
        C_ann * volume.real (ball (0 : E) δ) := by
      refine (norm_integral_le_integral_norm _).trans ?_
      refine (setIntegral_mono_on hdiv_int.norm.integrableOn hind_int.integrableOn
        measurableSet_ball.compl fun q hq ↦ ?_).trans ?_
      · by_cases hq_δ : q ∈ ball (0 : E) δ
        · rw [indicator_of_mem hq_δ]
          have hq_le : ‖q‖ ≤ δ := (mem_ball_zero_iff.mp hq_δ).le
          have hψ_η : η ≤ ψ q := hsep q (by simpa [B, mem_ball_zero_iff] using hq)
          obtain ⟨hψ_d, hψ_g⟩ := hψ_diff_on q hq_δ
          have hV_eq : (fun y : E ↦ χ y • (Real.exp (-lam * ψ y) • y)) =
              fun y ↦ (χ y * Real.exp (-lam * ψ y)) • y :=
            funext fun y ↦ (mul_smul (χ y) (Real.exp (-lam * ψ y)) y).symm
          change ‖EuclideanGeometry.euclideanDiv
            (fun y : E ↦ χ y • (Real.exp (-lam * ψ y) • y)) q‖ ≤ _
          rw [hV_eq, euclideanDiv_cutoff_exp_smul_id ((hχ_smooth.differentiable (by simp)) q) hψ_d,
            Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
          have hχ_mem := hχ_range (mem_range_self q)
          have hχ_abs : |χ q| ≤ 1 := by rw [abs_of_nonneg hχ_mem.1]; exact hχ_mem.2
          have h1_le : |(d : ℝ) * χ q| ≤ (d : ℝ) := by
            rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg d)]
            exact mul_le_of_le_one_right (Nat.cast_nonneg d) hχ_abs
          have h2_le : |⟪q, gradient χ q⟫_ℝ| ≤ δ * M_χ :=
            (abs_real_inner_le_norm q _).trans (mul_le_mul hq_le (hgrad_χ q) (norm_nonneg _) hδ.le)
          have h3_le : |lam * χ q * ⟪q, gradient ψ q⟫_ℝ| ≤ lam * δ * M₁ := by
            rw [abs_mul, abs_mul, abs_of_pos hlam_pos]
            have hi := (abs_real_inner_le_norm q _).trans
              (mul_le_mul hq_le hψ_g (norm_nonneg _) hδ.le)
            exact (mul_le_mul (mul_le_mul_of_nonneg_left hχ_abs hlam_pos.le) hi
              (abs_nonneg _) (mul_nonneg hlam_pos.le zero_le_one)).trans_eq (by ring)
          have hcoef : |(d : ℝ) * χ q + ⟪q, gradient χ q⟫_ℝ - lam * χ q * ⟪q, gradient ψ q⟫_ℝ| ≤
              (d : ℝ) + δ * M_χ + lam * δ * M₁ :=
            (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add h1_le h2_le)) h3_le)
          exact mul_le_mul hcoef (Real.exp_le_exp.mpr (by nlinarith)) (Real.exp_pos _).le
            (by positivity)
        · simp only [indicator_of_notMem hq_δ]
          have hχ0 : χ =ᶠ[𝓝 q] 0 := notMem_tsupport_iff_eventuallyEq.mp fun h ↦ hq_δ (hχ_tsupp h)
          have hdiv0 : EuclideanGeometry.euclideanDiv V q = 0 := by
            rw [EuclideanGeometry.euclideanDiv_def]
            refine Finset.sum_eq_zero fun i _ ↦ ?_
            have hVi0 : (fun y : E ↦ V y i) =ᶠ[𝓝 q] fun _ ↦ (0 : ℝ) :=
              hχ0.mono fun y (hy : χ y = 0) ↦ by simp [V, hy]
            rw [hVi0.fderiv_eq, fderiv_const_apply, zero_apply]
          rw [hdiv0, norm_zero]
      · refine (setIntegral_le_integral hind_int (Eventually.of_forall fun q ↦ ?_)).trans_eq ?_
        · by_cases h : q ∈ ball (0 : E) δ <;> simp [h, hC_ann0]
        · rw [integral_indicator_const _ measurableSet_ball, smul_eq_mul, mul_comm]
    have hcoef_div : (1 / (2 * lam)) * ((d : ℝ) + δ * M_χ + lam * δ * M₁) ≤
        (d : ℝ) + δ * M_χ + δ * M₁ := by
      calc (1 / (2 * lam)) * ((d : ℝ) + δ * M_χ + lam * δ * M₁)
          = ((d : ℝ) + δ * M_χ) / (2 * lam) + (δ * M₁) / 2 := by field_simp [hlam_pos.ne']
        _ ≤ ((d : ℝ) + δ * M_χ) / 2 + (δ * M₁) / 2 := by gcongr; linarith
        _ ≤ (d : ℝ) + δ * M_χ + δ * M₁ := by
            linarith [Nat.cast_nonneg (α := ℝ) d, mul_nonneg hδ.le hM_χ0, mul_nonneg hδ.le hM₁0]
    refine (mul_le_mul_of_nonneg_left hdiv_le (by positivity)).trans ?_
    dsimp only [C_ann]
    rw [show (1 / (2 * lam)) * (((d : ℝ) + δ * M_χ + lam * δ * M₁) * Real.exp (-lam * η) *
        volume.real (ball (0 : E) δ)) = ((1 / (2 * lam)) * ((d : ℝ) + δ * M_χ + lam * δ * M₁)) *
        volume.real (ball (0 : E) δ) * Real.exp (-lam * η) by ring]
    exact mul_le_mul (mul_le_mul_of_nonneg_right hcoef_div measureReal_nonneg)
      (Real.exp_le_exp.mpr (by nlinarith)) (Real.exp_pos _).le (by positivity)
  linarith

private lemma isBigO_centered_laplace_phase_num {n : ℕ}
    {ψ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} {σ₀ : ℝ}
    (hψ_meas : Measurable ψ) (hψ0 : ψ 0 = 0) (hψ_nonneg : ∀ q, 0 ≤ ψ q)
    (hψ_C4 : ContDiffAt ℝ 4 ψ 0) (hψ_sep : ∀ δ > 0, ∃ η > 0, ∀ q, δ ≤ ‖q‖ → η ≤ ψ q)
    (hH : (EuclideanGeometry.euclideanHessian ψ 0).PosDef)
    (hψ_int : Integrable (fun q ↦ Real.exp (-σ₀ * ψ q))) :
    (fun lam : ℝ ↦ ∫ q, (ψ q - (n + 1 : ℝ) / (2 * lam)) * Real.exp (-lam * ψ q)) =O[atTop]
      (fun lam : ℝ ↦ lam ^ (-(n + 1 : ℝ) / 2 - 2)) := by
  let E := EuclideanSpace ℝ (Fin (n + 1)); let d := n + 1
  let H := EuclideanGeometry.euclideanHessian ψ 0
  have hd1 : fderiv ℝ ψ 0 = 0 :=
    IsLocalMin.fderiv_eq_zero (Eventually.of_forall fun q ↦ hψ0.symm ▸ hψ_nonneg q)
  obtain ⟨r₀, hr₀, hball_C4⟩ := Metric.eventually_nhds_iff.mp (hψ_C4.eventually (by simp))
  let δ₀ := r₀ / 2; have hδ₀ : 0 < δ₀ := half_pos hr₀
  have hsub_r₀ : closedBall (0 : E) δ₀ ⊆ ball (0 : E) r₀ :=
    closedBall_subset_ball (half_lt_self hr₀)
  have hcont_g : ContinuousOn (gradient ψ) (closedBall (0 : E) δ₀) := fun z hz ↦
    (((InnerProductSpace.toDual ℝ E).symm.toLinearIsometry.toContinuousLinearMap.contDiff
      |>.contDiffAt.comp z (((hball_C4 (hsub_r₀ hz)).of_le (m := 2) (by norm_num)).fderiv_right
        (m := 1) (by norm_num))).continuousAt).continuousWithinAt
  obtain ⟨M₁, hM₁⟩ := (isCompact_closedBall (0 : E) δ₀).exists_bound_of_continuousOn hcont_g
  obtain ⟨M₃, hM₃⟩ := (isCompact_closedBall (0 : E) δ₀).exists_bound_of_continuousOn
    (f := iteratedFDeriv ℝ 3 ψ) fun z hz ↦ (((hball_C4 (hsub_r₀ hz)).iteratedFDeriv_right (i := 3)
      (m := 0) (by norm_num)).continuousAt).continuousWithinAt
  obtain ⟨M₄, hM₄⟩ := (isCompact_closedBall (0 : E) δ₀).exists_bound_of_continuousOn
    (f := iteratedFDeriv ℝ 4 ψ) fun z hz ↦ (((hball_C4 (hsub_r₀ hz)).iteratedFDeriv_right (i := 4)
      (m := 0) (by norm_num)).continuousAt).continuousWithinAt
  have hM₁0 : 0 ≤ M₁ := (norm_nonneg _).trans (hM₁ 0 (mem_closedBall_self hδ₀.le))
  have hM₃0 : 0 ≤ M₃ := (norm_nonneg _).trans (hM₃ 0 (mem_closedBall_self hδ₀.le))
  have hM₄0 : 0 ≤ M₄ := (norm_nonneg _).trans (hM₄ 0 (mem_closedBall_self hδ₀.le))
  obtain ⟨c_H, _, hc_H, -, hH_bds⟩ := exists_pos_quadForm_bounds hH
  let c₀ := c_H / 4; have hc₀ : 0 < c₀ := by positivity
  let δ := min δ₀ (c₀ / (M₃ + 1)); have hδ : 0 < δ := lt_min hδ₀ (div_pos hc₀ (by positivity))
  have hδ_le_δ₀ : δ ≤ δ₀ := min_le_left _ _
  have hlocal_taylor : ∀ q ∈ ball (0 : E) (δ / 2),
      |ψ q - (1 / 2 : ℝ) * ⟪q, EuclideanGeometry.matVecMul H q⟫_ℝ| ≤ M₃ * ‖q‖ ^ 3 ∧
        |(ψ q - (1 / 2 : ℝ) * ⟪q, gradient ψ q⟫_ℝ) +
          (1 / 12 : ℝ) * iteratedFDeriv ℝ 3 ψ 0 (fun _ : Fin 3 ↦ q)| ≤ M₄ * ‖q‖ ^ 4 ∧
        c₀ * ‖q‖ ^ 2 ≤ ψ q := by
    intro q hq
    have hq_norm : ‖q‖ ≤ δ := (mem_ball_zero_iff.mp hq).le.trans (by linarith)
    have hseg_cb : ∀ t ∈ Icc (0 : ℝ) 1, 0 + t • q ∈ closedBall (0 : E) δ₀ := fun t ht ↦ by
      rw [mem_closedBall_zero_iff, zero_add, norm_smul, Real.norm_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg q) ht.2).trans (hq_norm.trans hδ_le_δ₀)
    obtain ⟨hb3, hb4⟩ := ray_taylor_four_bounds hψ0 hd1
      (fun t ht ↦ hball_C4 (hsub_r₀ (hseg_cb t ht)))
      (fun t ht ↦ hM₃ _ (hseg_cb t ht)) (fun t ht ↦ hM₄ _ (hseg_cb t ht))
    rw [iteratedFDeriv_two_eq_inner_matVecMul_euclideanHessian (hψ_C4.of_le (by norm_num)) q] at hb3
    have hM₃_δ : M₃ * δ ≤ c₀ := by
      have hpos : 0 < M₃ + 1 := by positivity
      exact (mul_le_mul (by linarith) (min_le_right _ _) hδ.le hpos.le).trans_eq
        (mul_div_cancel₀ c₀ hpos.ne')
    have h3_le : M₃ * ‖q‖ ^ 3 ≤ c₀ * ‖q‖ ^ 2 := by
      rw [show M₃ * ‖q‖ ^ 3 = (M₃ * ‖q‖) * ‖q‖ ^ 2 by ring]
      exact mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_left hq_norm hM₃0).trans hM₃_δ) (sq_nonneg _)
    exact ⟨hb3, hb4, by
      dsimp only [c₀, H] at hb3 h3_le ⊢; linarith [(hH_bds q).1, (abs_le.mp hb3).1]⟩
  obtain ⟨χ, M_χ, hχ_smooth, hχ_range, hχ_one_nhds, hχ_cpt, hχ_tsupp, hM_χ0, -, hgrad_χ⟩ :=
    (isCompact_closedBall (0 : E) (δ / 2)).exists_contDiff_cutoff_with_bounds
      isOpen_ball (closedBall_subset_ball (half_lt_self hδ))
  obtain ⟨η, hη, hsep⟩ := hψ_sep (δ / 2) (half_pos hδ)
  let K₁ := M₄ * (∫ y : E, ‖y‖ ^ 4 * Real.exp (-c₀ * ‖y‖ ^ 2)) +
    (1 / 12 : ℝ) * M₃ ^ 2 * ∫ y : E, ‖y‖ ^ 6 * Real.exp (-c₀ * ‖y‖ ^ 2)
  let K₂ := Real.exp (σ₀ * η) * (1 + (d : ℝ) / 2) * (∫ q : E, Real.exp (-σ₀ * ψ q)) +
    ((d : ℝ) + δ * M_χ + δ * M₁) * volume.real (ball (0 : E) δ)
  have hmain : ∀ᶠ lam : ℝ in atTop,
      ‖∫ q : E, (ψ q - (d : ℝ) / (2 * lam)) * Real.exp (-lam * ψ q)‖ ≤
        K₁ * lam ^ (-(d : ℝ) / 2 - 2) + K₂ * Real.exp (-(η / 2) * lam) := by
    filter_upwards [eventually_gt_atTop (max 1 (σ₀ + 2 + 2 * |σ₀|))] with lam hlam
    have hlam_pos : 0 < lam := zero_lt_one.trans ((le_max_left _ _).trans_lt hlam)
    have hlam_gt_σ₀ : σ₀ < lam := by linarith [(le_max_right 1 _).trans_lt hlam, le_abs_self σ₀]
    have hψ_min0 : ∀ q : E, ψ 0 ≤ ψ q := fun q ↦ hψ0.symm ▸ hψ_nonneg q
    have hint_num : Integrable (fun q : E ↦ (ψ q - (d : ℝ) / (2 * lam)) * Real.exp (-lam * ψ q)) :=
      ((integrable_mul_exp_neg_mul_of_lt hψ_meas hψ_min0 hψ_int hlam_gt_σ₀).sub
        ((integrable_exp_neg_mul_of_ge hψ_meas hψ_min0 hψ_int hlam_gt_σ₀.le).const_mul
          ((d : ℝ) / (2 * lam)))).congr
        (Eventually.of_forall fun _ ↦ by simp only [Pi.sub_apply]; ring)
    have hψ_C1_on : ContDiffOn ℝ 1 ψ (ball (0 : E) δ) := fun z hz ↦
      ((hball_C4 (hsub_r₀ (closedBall_subset_closedBall hδ_le_δ₀
        (ball_subset_closedBall hz)))).of_le (m := 1) (by norm_num)).contDiffWithinAt
    let V : E → E := fun q ↦ χ q • (Real.exp (-lam * ψ q) • q)
    have hV_C1 : ContDiff ℝ 1 V :=
      (((Real.contDiff_exp.comp_contDiffOn (contDiffOn_const.mul hψ_C1_on))).smul
        contDiffOn_id).contDiff_smul_of_tsupport_subset isOpen_ball
        ((hχ_smooth.of_le (by simp)).contDiffOn) hχ_tsupp
    have hV_cpt : HasCompactSupport V := hχ_cpt.mono' fun q hq ↦
      by_contra fun hn ↦ hq (by simp [V, image_eq_zero_of_notMem_tsupport hn])
    obtain ⟨hdiv_int, hdiv_zero⟩ := integral_euclideanDiv_eq_zero hV_C1 hV_cpt
    let B := ball (0 : E) (δ / 2)
    have hB_div_eq : EqOn (EuclideanGeometry.euclideanDiv V)
        (fun q ↦ ((d : ℝ) - lam * ⟪q, gradient ψ q⟫_ℝ) * Real.exp (-lam * ψ q)) B := fun q hq ↦ by
      have hq_δ : q ∈ ball (0 : E) δ := ball_subset_ball (by linarith) hq
      have hq_int : q ∈ interior (χ ⁻¹' {1}) := hχ_one_nhds (ball_subset_closedBall hq)
      have hχ1 : χ q = 1 := mem_preimage.mp (interior_subset hq_int)
      have hgχ0 : gradient χ q = 0 := by
        have hχ_ev : χ =ᶠ[𝓝 q] fun _ ↦ (1 : ℝ) :=
          eventually_of_mem (isOpen_interior.mem_nhds hq_int) fun _ hy ↦
            mem_preimage.mp (interior_subset hy)
        rw [gradient, hχ_ev.fderiv_eq, fderiv_const_apply, map_zero]
      have hψ_d := ((hψ_C1_on q hq_δ).differentiableWithinAt one_ne_zero).differentiableAt
        (isOpen_ball.mem_nhds hq_δ)
      rw [show V = fun y ↦ (χ y * Real.exp (-lam * ψ y)) • y from
          funext fun y ↦ (mul_smul (χ y) (Real.exp (-lam * ψ y)) y).symm,
        euclideanDiv_cutoff_exp_smul_id ((hχ_smooth.differentiable (by simp)) q) hψ_d, hχ1, hgχ0]
      simp [d]
    have hB_comb : (∫ q in B, (ψ q - (d : ℝ) / (2 * lam)) * Real.exp (-lam * ψ q)) +
        (1 / (2 * lam)) * (∫ q in B, EuclideanGeometry.euclideanDiv V q) =
        ∫ q in B, (ψ q - (1 / 2 : ℝ) * ⟪q, gradient ψ q⟫_ℝ) * Real.exp (-lam * ψ q) := by
      have hB_int2 : IntegrableOn
          (fun q ↦ (1 / (2 * lam)) *
            (((d : ℝ) - lam * ⟪q, gradient ψ q⟫_ℝ) * Real.exp (-lam * ψ q))) B :=
        IntegrableOn.congr_fun ((hdiv_int.const_mul (1 / (2 * lam))).integrableOn)
          (fun q hq ↦ congrArg ((1 / (2 * lam)) * ·) (hB_div_eq hq)) measurableSet_ball
      rw [setIntegral_congr_fun measurableSet_ball hB_div_eq, ← integral_const_mul,
        ← integral_add hint_num.integrableOn hB_int2]
      exact setIntegral_congr_fun measurableSet_ball fun _ _ ↦ by field_simp [hlam_pos.ne']; ring
    have hsplit : (∫ q : E, (ψ q - (d : ℝ) / (2 * lam)) * Real.exp (-lam * ψ q)) =
        (∫ q in B, (ψ q - (1 / 2 : ℝ) * ⟪q, gradient ψ q⟫_ℝ) * Real.exp (-lam * ψ q)) +
          ((∫ q in Bᶜ, (ψ q - (d : ℝ) / (2 * lam)) * Real.exp (-lam * ψ q)) +
            (1 / (2 * lam)) * ∫ q in Bᶜ, EuclideanGeometry.euclideanDiv V q) := by
      have hdiv_sp := congrArg ((1 / (2 * lam)) * ·)
        (integral_add_compl (s := B) measurableSet_ball hdiv_int)
      rw [hdiv_zero, mul_zero, mul_add] at hdiv_sp
      linarith [integral_add_compl (s := B) measurableSet_ball hint_num, hdiv_sp, hB_comb]
    have hB_bd := centered_phase_ball_bound hc₀ hM₃0 hM₄0 hlam_pos
      (hψ_C1_on.continuousOn.mono (closedBall_subset_ball (half_lt_self hδ)))
      (hcont_g.mono (closedBall_subset_closedBall (by linarith)))
      (hM₃ 0 (mem_closedBall_self hδ₀.le))
      (fun q ↦ by dsimp only [c₀, H]; nlinarith [(hH_bds q).1, sq_nonneg ‖q‖]) hlocal_taylor
    have htail_bd := centered_phase_tail_bounds hδ hη hM_χ0 hM₁0 hlam hψ_nonneg hsep hψ_int
      hint_num hχ_smooth hχ_range hχ_tsupp hgrad_χ
      (fun q hq ↦ ⟨((hψ_C1_on q hq).differentiableWithinAt one_ne_zero).differentiableAt
        (isOpen_ball.mem_nhds hq),
        hM₁ q (closedBall_subset_closedBall hδ_le_δ₀ (ball_subset_closedBall hq))⟩) hdiv_int
    rw [hsplit]
    exact (norm_add_le _ _).trans (add_le_add hB_bd ((norm_add_le _ _).trans htail_bd))
  have hexp_bigO : (fun lam : ℝ ↦ Real.exp (-(η / 2) * lam)) =O[atTop]
      (fun lam : ℝ ↦ lam ^ (-(d : ℝ) / 2 - 2)) := by
    refine (isLittleO_of_tendsto' ?_ ?_).isBigO
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam h0
      exact absurd h0 (Real.rpow_pos_of_pos hlam _).ne'
    · refine (tendsto_rpow_mul_exp_neg_mul_atTop_zero ((d : ℝ) / 2 + 2) (half_pos hη)).congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
      rw [show -(d : ℝ) / 2 - 2 = -((d : ℝ) / 2 + 2) by ring, Real.rpow_neg hlam.le,
        div_inv_eq_mul, mul_comm]
  obtain ⟨C_tot, hC_tot⟩ := isBigO_iff.mp
    (((isBigO_refl (fun lam : ℝ ↦ lam ^ (-(d : ℝ) / 2 - 2)) atTop).const_mul_left K₁).add
      (hexp_bigO.const_mul_left K₂))
  refine isBigO_iff.mpr ⟨C_tot, ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ), hmain, hC_tot] with lam hlam h1 h2
  have hK₁0 : 0 ≤ K₁ := add_nonneg (mul_nonneg hM₄0 (integral_nonneg fun _ ↦ by positivity))
    (mul_nonneg (by positivity) (integral_nonneg fun _ ↦ by positivity))
  have hK₂0 : 0 ≤ K₂ := add_nonneg
    (mul_nonneg (by positivity) (integral_nonneg fun _ ↦ (Real.exp_pos _).le))
    (mul_nonneg (add_nonneg (add_nonneg (Nat.cast_nonneg d) (mul_nonneg hδ.le hM_χ0))
      (mul_nonneg hδ.le hM₁0)) measureReal_nonneg)
  rw [Real.norm_of_nonneg (add_nonneg (mul_nonneg hK₁0 (Real.rpow_pos_of_pos hlam _).le)
    (mul_nonneg hK₂0 (Real.exp_pos _).le))] at h2
  simpa [d, Nat.cast_add, Nat.cast_one] using h1.trans h2

/-- **Second-Order Self-Normalized Phase Expansion.** Let
$\varphi \colon \mathbb{R}^d \to \mathbb{R}$ be measurable and $C^4$ at a global minimizer $p_*$
separated away from $p_*$ with positive-definite Hessian $H_\varphi(p_*)$. If
$\mathrm{e}^{-\sigma_0 \varphi}$ is integrable at some $\sigma_0 \in \mathbb{R}$, then
$(\int \varphi\,\mathrm{e}^{-\lambda \varphi}) / (\int \mathrm{e}^{-\lambda \varphi})
- \varphi(p_*) - \frac{d / 2}{\lambda} = O(\lambda^{-2})$ as $\lambda \to +\infty$. -/
theorem isBigO_div_integral_mul_exp_neg_mul_sub {d : ℕ}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {pStar : EuclideanSpace ℝ (Fin d)} {σ₀ : ℝ}
    (hφ_meas : Measurable φ) (hφ_C4 : ContDiffAt ℝ 4 φ pStar) (hφ_min : ∀ p, φ pStar ≤ φ p)
    (hφ_sep : ∀ δ > 0, ∃ η > 0, ∀ p, δ ≤ ‖p - pStar‖ → φ pStar + η ≤ φ p)
    (hH : (EuclideanGeometry.euclideanHessian φ pStar).PosDef)
    (hφ_int : Integrable (fun p ↦ Real.exp (-σ₀ * φ p))) :
    (fun lam : ℝ ↦ (∫ p, φ p * Real.exp (-lam * φ p)) / (∫ p, Real.exp (-lam * φ p)) -
      φ pStar - ((d : ℝ) / 2) / lam) =O[atTop] (fun lam : ℝ ↦ 1 / lam ^ 2) := by
  rcases d with _ | n
  · refine (isBigO_zero (fun lam : ℝ ↦ 1 / lam ^ 2) atTop).congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_gt_atTop σ₀] with lam hlam
    have hZ_pos : 0 < ∫ p : EuclideanSpace ℝ (Fin 0), Real.exp (-lam * φ p) :=
      integral_exp_neg_mul_pos (integrable_exp_neg_mul_of_ge hφ_meas hφ_min hφ_int hlam.le)
    have hnum_eq : (∫ p : EuclideanSpace ℝ (Fin 0), φ p * Real.exp (-lam * φ p)) =
        φ pStar * ∫ p : EuclideanSpace ℝ (Fin 0), Real.exp (-lam * φ p) := by
      rw [← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun p ↦ by
        dsimp only; rw [Subsingleton.elim p pStar])
    rw [hnum_eq, mul_div_cancel_right₀ _ hZ_pos.ne']; simp
  · let E := EuclideanSpace ℝ (Fin (n + 1)); let ψ : E → ℝ := fun q ↦ φ (pStar + q) - φ pStar
    have hψ_meas : Measurable ψ := (hφ_meas.comp (measurable_const_add pStar)).sub measurable_const
    have hψ0 : ψ 0 = 0 := by simp [ψ]
    have hψ_nonneg : ∀ q : E, 0 ≤ ψ q := fun q ↦ sub_nonneg.mpr (hφ_min (pStar + q))
    have hψ_C4 : ContDiffAt ℝ 4 ψ 0 :=
      (ContDiffAt.comp (g := φ) (f := fun q : E ↦ pStar + q) 0 (by simpa using hφ_C4)
        ((contDiff_const.add contDiff_id).contDiffAt)).sub contDiffAt_const
    have hψ_sep : ∀ δ > 0, ∃ η > 0, ∀ q : E, δ ≤ ‖q‖ → η ≤ ψ q := fun δ hδ ↦ by
      obtain ⟨η, hη, hsep⟩ := hφ_sep δ hδ
      exact ⟨η, hη, fun q hq ↦ by linarith [hsep (pStar + q) (by simpa using hq)]⟩
    have hH_ψ : (EuclideanGeometry.euclideanHessian ψ 0).PosDef := by
      have hgrad_ev : gradient ψ =ᶠ[𝓝 (0 : E)] fun q ↦ gradient φ (pStar + q) := by
        have hc : ContinuousAt (fun q : E ↦ pStar + q) 0 :=
          (continuous_const_add pStar).continuousAt
        filter_upwards [hc.eventually (by simpa using hφ_C4.eventually (by simp))] with q hq
        have hd : DifferentiableAt ℝ φ (pStar + q) := hq.differentiableAt (by norm_num)
        refine ext_inner_right ℝ fun v ↦ ?_
        have htr : HasFDerivAt (fun y : E ↦ pStar + y) (ContinuousLinearMap.id ℝ E) q := by
          simpa using (hasFDerivAt_id q).const_add pStar
        have hfd : HasFDerivAt ψ (fderiv ℝ φ (pStar + q)) q :=
          ((hd.hasFDerivAt.comp q htr).sub_const (φ pStar)).congr_fderiv (by ext; simp)
        rw [inner_gradient_left, inner_gradient_left, hfd.fderiv]
      have hHess_eq : EuclideanGeometry.euclideanHessian ψ 0 =
          EuclideanGeometry.euclideanHessian φ pStar := by
        ext i j
        rw [EuclideanGeometry.euclideanHessian_apply, EuclideanGeometry.euclideanHessian_apply]
        have hev_i : (fun y : E ↦ gradient ψ y i) =ᶠ[𝓝 (0 : E)]
            ((fun z : E ↦ gradient φ z i) ∘ fun y : E ↦ pStar + y) :=
          hgrad_ev.mono fun y hy ↦ congrArg (fun w : E ↦ w i) hy
        rw [hev_i.fderiv_eq]
        have hg_diff : DifferentiableAt ℝ (gradient φ) pStar :=
          ((InnerProductSpace.toDual ℝ E).symm.toLinearIsometry.toContinuousLinearMap.contDiff
            |>.contDiffAt.comp pStar ((hφ_C4.of_le (m := 2) (by norm_num)).fderiv_right (m := 1)
              (by norm_num))).differentiableAt one_ne_zero
        have hgi_diff : DifferentiableAt ℝ (fun z : E ↦ gradient φ z i) pStar :=
          (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin (n + 1) ↦ ℝ) i).differentiableAt.comp pStar hg_diff
        have htr : HasFDerivAt (fun y : E ↦ pStar + y) (ContinuousLinearMap.id ℝ E) 0 := by
          simpa using (hasFDerivAt_id (0 : E)).const_add pStar
        have hc : HasFDerivAt ((fun z : E ↦ gradient φ z i) ∘ fun y : E ↦ pStar + y)
            (fderiv ℝ (fun z : E ↦ gradient φ z i) pStar) 0 :=
          ((show DifferentiableAt ℝ (fun z : E ↦ gradient φ z i) (pStar + 0) by
            simpa using hgi_diff).hasFDerivAt.comp 0 htr).congr_fderiv (by ext; simp)
        rw [hc.fderiv]
      rwa [hHess_eq]
    have hψ_int : Integrable (fun q : E ↦ Real.exp (-σ₀ * ψ q)) :=
      ((hφ_int.comp_add_left pStar).const_mul (Real.exp (σ₀ * φ pStar))).congr
        (Eventually.of_forall fun q ↦ by dsimp only [ψ]; rw [← Real.exp_add]; congr 1; ring)
    obtain ⟨C_num, hC_num⟩ := isBigO_iff.mp
      (isBigO_centered_laplace_phase_num hψ_meas hψ0 hψ_nonneg hψ_C4 hψ_sep hH_ψ hψ_int)
    let C_H := (2 * Real.pi) ^ (((n + 1 : ℕ) : ℝ) / 2) /
      Real.sqrt (EuclideanGeometry.euclideanHessian ψ 0).det
    have hC_H_pos : 0 < C_H := div_pos (Real.rpow_pos_of_pos (by positivity) _)
      (Real.sqrt_pos.mpr hH_ψ.det_pos)
    have hZ_lim := tendsto_laplace_euclidean hψ_meas (hψ_C4.of_le (by norm_num))
      (fun q ↦ hψ0.symm ▸ hψ_nonneg q)
      (fun δ hδ ↦ by obtain ⟨η, hη, hs⟩ := hψ_sep δ hδ; exact ⟨η, hη, fun q hq ↦ by
        rw [hψ0, zero_add]; exact hs q (by simpa using hq)⟩)
      hH_ψ (h := fun _ ↦ (1 : ℝ)) continuousAt_const (by simpa using hψ_int)
    simp only [hψ0, mul_zero, Real.exp_zero, mul_one, one_mul] at hZ_lim
    refine isBigO_iff.mpr ⟨(|C_num| + 1) / (C_H / 2), ?_⟩
    filter_upwards [eventually_gt_atTop (max σ₀ 0), hC_num,
      hZ_lim.eventually (lt_mem_nhds (half_lt_self hC_H_pos))] with lam hlam hnum_le hZ_gt
    have hlam_pos : 0 < lam := (le_max_right σ₀ 0).trans_lt hlam
    have hlam_gt_σ₀ : σ₀ < lam := (le_max_left σ₀ 0).trans_lt hlam
    have hint_φ_exp := integrable_exp_neg_mul_of_ge hφ_meas hφ_min hφ_int hlam_gt_σ₀.le
    have hint_φ_mul := integrable_mul_exp_neg_mul_of_lt hφ_meas hφ_min hφ_int hlam_gt_σ₀
    have hint_ψ_exp := integrable_exp_neg_mul_of_ge hψ_meas (fun q ↦ hψ0.symm ▸ hψ_nonneg q)
      hψ_int hlam_gt_σ₀.le
    have hint_ψ_mul := integrable_mul_exp_neg_mul_of_lt hψ_meas (fun q ↦ hψ0.symm ▸ hψ_nonneg q)
      hψ_int hlam_gt_σ₀
    have hZ_φ_pos := integral_exp_neg_mul_pos hint_φ_exp
    have hZ_ψ_pos := integral_exp_neg_mul_pos hint_ψ_exp
    have hratio_eq : (∫ p : E, φ p * Real.exp (-lam * φ p)) / (∫ p : E, Real.exp (-lam * φ p)) -
        φ pStar - (((n + 1 : ℕ) : ℝ) / 2) / lam =
        (∫ q : E, (ψ q - (n + 1 : ℝ) / (2 * lam)) * Real.exp (-lam * ψ q)) /
          (∫ q : E, Real.exp (-lam * ψ q)) := by
      have hden_tr : (∫ p : E, Real.exp (-lam * φ p)) =
          Real.exp (-lam * φ pStar) * ∫ q : E, Real.exp (-lam * ψ q) := by
        rw [← integral_add_left_eq_self (fun p ↦ Real.exp (-lam * φ p)) pStar, ← integral_const_mul]
        exact integral_congr_ae (Eventually.of_forall fun q ↦ by
          dsimp only [ψ]; rw [← Real.exp_add]; congr 1; ring)
      have hnum_tr : (∫ p : E, φ p * Real.exp (-lam * φ p)) -
          φ pStar * (∫ p : E, Real.exp (-lam * φ p)) =
          Real.exp (-lam * φ pStar) * ∫ q : E, ψ q * Real.exp (-lam * ψ q) := by
        rw [← integral_const_mul, ← integral_sub hint_φ_mul (hint_φ_exp.const_mul _),
          show (∫ p : E, φ p * Real.exp (-lam * φ p) - φ pStar * Real.exp (-lam * φ p)) =
            ∫ p : E, (φ p - φ pStar) * Real.exp (-lam * φ p) from
              integral_congr_ae (Eventually.of_forall fun _ ↦ by dsimp only; ring),
          ← integral_add_left_eq_self (fun p ↦ (φ p - φ pStar) * Real.exp (-lam * φ p)) pStar,
          ← integral_const_mul]
        exact integral_congr_ae (Eventually.of_forall fun q ↦ by
          dsimp only [ψ]; rw [mul_comm (Real.exp _), mul_assoc, ← Real.exp_add]; congr 2; ring)
      rw [div_sub' hZ_φ_pos.ne', mul_comm (∫ p : E, _), hnum_tr, hden_tr,
        mul_div_mul_left _ _ (Real.exp_pos _).ne', div_sub' hZ_ψ_pos.ne']
      congr 1
      rw [mul_comm (∫ q : E, _), show (((n + 1 : ℕ) : ℝ) / 2) / lam *
          (∫ q : E, Real.exp (-lam * ψ q)) =
          ∫ q : E, ((n + 1 : ℝ) / (2 * lam)) * Real.exp (-lam * ψ q) by
        rw [integral_const_mul]; congr 1; push_cast; ring,
        ← integral_sub hint_ψ_mul (hint_ψ_exp.const_mul _)]
      exact integral_congr_ae (Eventually.of_forall fun _ ↦ by dsimp only; ring)
    rw [hratio_eq, norm_div, Real.norm_of_nonneg hZ_ψ_pos.le,
      Real.norm_of_nonneg (show 0 ≤ 1 / lam ^ 2 by positivity)]
    have hnum_le' : ‖∫ q : E, (ψ q - (n + 1 : ℝ) / (2 * lam)) * Real.exp (-lam * ψ q)‖ ≤
        (|C_num| + 1) * lam ^ (-(n + 1 : ℝ) / 2 - 2) := by
      rw [Real.norm_of_nonneg (Real.rpow_pos_of_pos hlam_pos _).le] at hnum_le
      exact hnum_le.trans (mul_le_mul_of_nonneg_right (by linarith [le_abs_self C_num])
        (Real.rpow_pos_of_pos hlam_pos _).le)
    have hZ_ge : (C_H / 2) * lam ^ (-(((n + 1 : ℕ) : ℝ) / 2)) ≤ ∫ q : E, Real.exp (-lam * ψ q) := by
      rw [Real.rpow_neg hlam_pos.le, ← div_eq_mul_inv,
        div_le_iff₀ (Real.rpow_pos_of_pos hlam_pos _), mul_comm]
      exact hZ_gt.le
    refine (div_le_div₀ (by positivity) hnum_le'
      (mul_pos (half_pos hC_H_pos) (Real.rpow_pos_of_pos hlam_pos _)) hZ_ge).trans_eq ?_
    have hrp_split : lam ^ (-(n + 1 : ℝ) / 2 - 2) =
        lam ^ (-(((n + 1 : ℕ) : ℝ) / 2)) * (1 / lam ^ 2) := by
      rw [show (1 / lam ^ 2 : ℝ) = lam ^ (-2 : ℝ) by
        rw [one_div, ← Real.rpow_natCast lam 2, ← Real.rpow_neg hlam_pos.le]; norm_num,
        ← Real.rpow_add hlam_pos]
      congr 1; push_cast; ring
    rw [hrp_split]
    have hrp_ne : lam ^ (-(((n + 1 : ℕ) : ℝ) / 2)) ≠ 0 := (Real.rpow_pos_of_pos hlam_pos _).ne'
    field_simp [hC_H_pos.ne', hrp_ne, hlam_pos.ne']

end SecondOrderPhaseExpansion

/-! ### 2. Concrete Benchmarks & Degenerate Quartic Sharpness Witness -/

section BenchmarksAndSharpness

private lemma euclideanHessian_half_quadForm {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ}
    (hSymm : H.IsSymm) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanGeometry.euclideanHessian
      (fun p : EuclideanSpace ℝ (Fin d) ↦ (1 / 2 : ℝ) * ⟪p, EuclideanGeometry.matVecMul H p⟫_ℝ)
      x = H := by
  let E := EuclideanSpace ℝ (Fin d); let L : E →L[ℝ] E := Matrix.toEuclideanCLM (𝕜 := ℝ) H
  let q : E → ℝ := fun p ↦ (1 / 2 : ℝ) * ⟪p, EuclideanGeometry.matVecMul H p⟫_ℝ
  have hgrad : gradient q = EuclideanGeometry.matVecMul H := by
    ext p i; suffices gradient q p = EuclideanGeometry.matVecMul H p by rw [this]
    refine ext_inner_right ℝ fun v ↦ ?_
    have hfd : HasFDerivAt q ((1 / 2 : ℝ) •
        ((isBoundedBilinearMap_inner (𝕜 := ℝ) (E := E)).deriv (p, L p) ∘L
          (ContinuousLinearMap.id ℝ E).prod L)) p :=
      (((isBoundedBilinearMap_inner (𝕜 := ℝ) (E := E)).hasFDerivAt (p, L p)).comp p
        ((hasFDerivAt_id p).prodMk L.hasFDerivAt)).const_mul (1 / 2 : ℝ)
    rw [inner_gradient_left, hfd.fderiv]
    simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, IsBoundedBilinearMap.deriv, smul_eq_mul]
    change (1 / 2 : ℝ) * (⟪p, EuclideanGeometry.matVecMul H v⟫_ℝ +
      ⟪v, EuclideanGeometry.matVecMul H p⟫_ℝ) = ⟪EuclideanGeometry.matVecMul H p, v⟫_ℝ
    rw [← EuclideanGeometry.inner_matVecMul_of_isSymm hSymm p v,
      real_inner_comm v (EuclideanGeometry.matVecMul H p)]; ring
  ext i j; rw [EuclideanGeometry.euclideanHessian_apply, hgrad]
  let pr_i : E →L[ℝ] ℝ := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d ↦ ℝ) i
  have hcomp : (fun y : E ↦ EuclideanGeometry.matVecMul H y i) = ⇑(pr_i.comp L) := rfl
  rw [hcomp, (pr_i.comp L).hasFDerivAt.fderiv, ContinuousLinearMap.comp_apply]
  exact EuclideanGeometry.matVecMul_stdBasisVec_apply H i j

/-- **Exact Quadratic Self-Normalized Laplace Identity.** For every positive-definite $d \times d$
real matrix $H$ and $\lambda > 0$, the self-normalized Laplace ratio of
$\varphi(p) = \frac{1}{2}\langle p, H p\rangle$ equals $\frac{d}{2\lambda}$. -/
theorem div_integral_half_quadForm_mul_exp_eq {d : ℕ} {H : Matrix (Fin d) (Fin d) ℝ}
    (hH : H.PosDef) {lam : ℝ} (hlam : 0 < lam) :
    (∫ p : EuclideanSpace ℝ (Fin d),
        ((1 / 2 : ℝ) * ⟪p, EuclideanGeometry.matVecMul H p⟫_ℝ) *
          Real.exp (-lam * ((1 / 2 : ℝ) * ⟪p, EuclideanGeometry.matVecMul H p⟫_ℝ))) /
      (∫ p : EuclideanSpace ℝ (Fin d),
        Real.exp (-lam * ((1 / 2 : ℝ) * ⟪p, EuclideanGeometry.matVecMul H p⟫_ℝ))) =
      (d : ℝ) / (2 * lam) := by
  let E := EuclideanSpace ℝ (Fin d)
  let q : E → ℝ := fun p ↦ (1 / 2 : ℝ) * ⟪p, EuclideanGeometry.matVecMul H p⟫_ℝ
  let R : ℝ → ℝ := fun s ↦ (∫ p : E, q p * Real.exp (-s * q p)) / (∫ p : E, Real.exp (-s * q p))
  have hscale : ∀ {s : ℝ}, 0 < s → R s = R 1 / s := fun {s} hs ↦ by
    let r := Real.sqrt s; have hr : 0 < r := Real.sqrt_pos.mpr hs
    have hq_smul : ∀ y : E, q (r⁻¹ • y) = s⁻¹ * q y := fun y ↦ by
      dsimp only [q, r]
      rw [EuclideanGeometry.matVecMul_smul, real_inner_smul_left, real_inner_smul_right,
        ← mul_assoc, ← mul_assoc, show (1 / 2 : ℝ) * (Real.sqrt s)⁻¹ * (Real.sqrt s)⁻¹ =
          s⁻¹ * (1 / 2) by rw [mul_assoc, ← sq, inv_pow, Real.sq_sqrt hs.le, mul_comm]]; ring
    have hsc : ∀ f : E → ℝ, (∫ p : E, f p) = (r ^ d)⁻¹ * ∫ y : E, f (r⁻¹ • y) := fun f ↦ by
      have hc := (volume : Measure E).integral_comp_smul f r⁻¹
      rw [finrank_euclideanSpace, Fintype.card_fin, inv_pow, inv_inv, abs_of_pos (pow_pos hr d),
        smul_eq_mul] at hc
      rw [hc, inv_mul_cancel_left₀ (pow_pos hr d).ne']
    dsimp only [R]
    rw [hsc (fun p ↦ q p * Real.exp (-s * q p)), hsc (fun p ↦ Real.exp (-s * q p)),
      mul_div_mul_left _ _ (inv_ne_zero (pow_pos hr d).ne')]
    have hn : (∫ y : E, q (r⁻¹ • y) * Real.exp (-s * q (r⁻¹ • y))) =
        s⁻¹ * ∫ y : E, q y * Real.exp (-1 * q y) := by
      rw [← integral_const_mul]; refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
      dsimp only; rw [hq_smul y, show -s * (s⁻¹ * q y) = -1 * q y by field_simp [hs.ne'], mul_assoc]
    have hd : (∫ y : E, Real.exp (-s * q (r⁻¹ • y))) = ∫ y : E, Real.exp (-1 * q y) :=
      integral_congr_ae (Eventually.of_forall fun y ↦ by
        dsimp only; rw [hq_smul y, show -s * (s⁻¹ * q y) = -1 * q y by field_simp [hs.ne']])
    rw [hn, hd]; ring
  obtain ⟨c_H, _, hc_H, -, hH_bds⟩ := exists_pos_quadForm_bounds hH
  have hq_smooth : ContDiff ℝ ∞ q := contDiff_const.mul
    ((isBoundedBilinearMap_inner (𝕜 := ℝ) (E := E)).contDiff.comp
      (contDiff_id.prodMk (Matrix.toEuclideanCLM (𝕜 := ℝ) H).contDiff))
  have hq_min : ∀ p : E, q 0 ≤ q p := fun p ↦ by
    dsimp only [q]; simp only [EuclideanGeometry.matVecMul_zero, inner_zero_right, mul_zero]
    nlinarith [(hH_bds p).1, sq_nonneg ‖p‖]
  have hq_sep : ∀ δ > 0, ∃ η > 0, ∀ p : E, δ ≤ ‖p - 0‖ → q 0 + η ≤ q p := fun δ hδ ↦
    ⟨(c_H / 2) * δ ^ 2, by positivity, fun p hp ↦ by
      rw [sub_zero] at hp; have := pow_le_pow_left₀ hδ.le hp 2
      dsimp only [q]
      simp only [EuclideanGeometry.matVecMul_zero, inner_zero_right, mul_zero, zero_add]
      nlinarith [(hH_bds p).1]⟩
  have hHess_pos : (EuclideanGeometry.euclideanHessian q 0).PosDef := by
    rwa [euclideanHessian_half_quadForm (by simpa [Matrix.IsSymm] using hH.1) 0]
  have hbigO := isBigO_div_integral_mul_exp_neg_mul_sub hq_smooth.continuous.measurable
    ((hq_smooth.of_le (m := 4) (by simp)).contDiffAt) hq_min hq_sep hHess_pos
    (integrable_exp_neg_mul_quadForm hH one_pos)
  have hR1_eq : R 1 = (d : ℝ) / 2 := by
    by_contra hne
    have hgap : 0 < |R 1 - (d : ℝ) / 2| := abs_pos.mpr (sub_ne_zero.mpr hne)
    obtain ⟨C, hC⟩ := isBigO_iff.mp hbigO; obtain ⟨L, hL⟩ := eventually_atTop.mp hC
    let s := max 1 (max L ((|C| + 1) / |R 1 - (d : ℝ) / 2|))
    have hs_pos : 0 < s := zero_lt_one.trans_le (le_max_left _ _)
    have hs_gt : (|C| + 1) / |R 1 - (d : ℝ) / 2| ≤ s := (le_max_right _ _).trans (le_max_right _ _)
    have hbd := hL s ((le_max_left _ _).trans (le_max_right _ _))
    change ‖R s - q 0 - ((d : ℝ) / 2) / s‖ ≤ C * ‖1 / s ^ 2‖ at hbd
    rw [hscale hs_pos, show q 0 = 0 by simp [q], sub_zero, ← sub_div, Real.norm_eq_abs, abs_div,
      abs_of_pos hs_pos, Real.norm_of_nonneg (show 0 ≤ 1 / s ^ 2 by positivity), mul_one_div] at hbd
    have hmul := (div_le_div_iff₀ hs_pos (by positivity)).mp
      (hbd.trans (div_le_div_of_nonneg_right (le_abs_self C) (by positivity)))
    nlinarith [(div_le_iff₀ hgap).mp hs_gt]
  change R lam = (d : ℝ) / (2 * lam); rw [hscale hlam, hR1_eq]; ring

private lemma integrable_pow_mul_exp_neg_mul_even_pow (s k : ℕ) {a : ℝ} (hk : 1 ≤ k) (ha : 0 < a) :
    Integrable (fun t : ℝ ↦ t ^ s * Real.exp (-a * t ^ (2 * k))) := by
  have hp : (0 : ℝ) < (2 * k : ℕ) := by positivity
  have hs : (-1 : ℝ) < (s : ℝ) := lt_of_lt_of_le (by norm_num) (Nat.cast_nonneg s)
  have hIoi : IntegrableOn (fun t : ℝ ↦ t ^ s * Real.exp (-a * t ^ (2 * k))) (Ioi 0) :=
    (integrableOn_rpow_mul_exp_neg_mul_rpow hs hp ha).congr_fun
      (fun _ _ ↦ by dsimp only; rw [Real.rpow_natCast, Real.rpow_natCast]) measurableSet_Ioi
  rw [← integrableOn_univ, ← @Iio_union_Ici _ _ (0 : ℝ), integrableOn_union,
    integrableOn_Ici_iff_integrableOn_Ioi]
  refine ⟨?_, hIoi⟩
  rw [← (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
    (Homeomorph.neg ℝ).measurableEmbedding]
  simp only [Function.comp_def, neg_preimage, neg_Iio, neg_zero]
  refine hIoi.mono' (Continuous.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [Even.neg_pow (even_two_mul k) t, Real.norm_eq_abs, abs_mul, abs_pow, abs_neg,
    abs_of_pos ht, abs_of_pos (Real.exp_pos _)]

private lemma integral_even_pow_mul_exp_neg_mul_even_pow {k : ℕ} {a : ℝ} (hk : 1 ≤ k) (ha : 0 < a) :
    (∫ t : ℝ, t ^ (2 * k) * Real.exp (-a * t ^ (2 * k))) =
      (1 / ((2 * k : ℝ) * a)) * ∫ t : ℝ, Real.exp (-a * t ^ (2 * k)) := by
  let m := 2 * k; have hm_ge : 1 ≤ m := by omega
  have hp : (1 : ℝ) < (m : ℕ) := by exact_mod_cast (show 1 < m by omega)
  let G : ℝ → ℝ := fun t ↦ -t * Real.exp (-a * t ^ m)
  let G' : ℝ → ℝ := fun t ↦ ((m : ℝ) * a * t ^ m - 1) * Real.exp (-a * t ^ m)
  have hderiv : ∀ t : ℝ, HasDerivAt G (G' t) t := fun t ↦ by
    have hd2 : HasDerivAt (fun x : ℝ ↦ Real.exp (-a * x ^ m))
        (Real.exp (-a * t ^ m) * (-a * ((m : ℝ) * t ^ (m - 1)))) t :=
      (((hasDerivAt_pow m t).const_mul (-a)).exp).congr_deriv (by ring)
    refine ((hasDerivAt_id t).neg.mul hd2).congr_deriv ?_
    dsimp only [G']
    have hpow : t * t ^ (m - 1) = t ^ m := by conv_rhs => rw [← Nat.sub_add_cancel hm_ge, pow_succ']
    calc (-1 : ℝ) * Real.exp (-a * t ^ m) +
          -t * (Real.exp (-a * t ^ m) * (-a * ((m : ℝ) * t ^ (m - 1))))
        = ((m : ℝ) * a * (t * t ^ (m - 1)) - 1) * Real.exp (-a * t ^ m) := by ring
      _ = _ := by rw [hpow]
  have hint0 : Integrable (fun t : ℝ ↦ Real.exp (-a * t ^ m)) := by
    simpa [m] using integrable_pow_mul_exp_neg_mul_even_pow 0 k hk ha
  have hintm := integrable_pow_mul_exp_neg_mul_even_pow m k hk ha
  have hG'_int : Integrable G' := ((hintm.const_mul ((m : ℝ) * a)).sub hint0).congr
    (Eventually.of_forall fun _ ↦ by dsimp only [G', Pi.sub_apply]; ring)
  have hG_top : Tendsto G atTop (𝓝 0) := by
    have hneg := ((rpow_mul_exp_neg_mul_rpow_isLittleO_exp_neg 1 hp ha).trans_tendsto
      (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num)))).neg
    rw [neg_zero] at hneg; refine hneg.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t _
    dsimp only [G]; rw [Real.rpow_one, Real.rpow_natCast]; ring
  have hG_bot : Tendsto G atBot (𝓝 0) := by
    have hcomp := (hG_top.comp tendsto_neg_atBot_atTop).neg; rw [neg_zero] at hcomp
    exact hcomp.congr fun t ↦ by
      dsimp only [G, Function.comp_apply]; rw [Even.neg_pow (even_two_mul k) t]; ring
  have hint_zero := integral_of_hasDerivAt_of_tendsto hderiv hG'_int hG_bot hG_top
  rw [sub_zero, show (∫ t : ℝ, G' t) = ((m : ℝ) * a) * (∫ t : ℝ, t ^ m * Real.exp (-a * t ^ m)) -
    ∫ t : ℝ, Real.exp (-a * t ^ m) by
    rw [show (∫ t : ℝ, G' t) = ∫ t : ℝ, (((m : ℝ) * a) * (t ^ m * Real.exp (-a * t ^ m)) -
      Real.exp (-a * t ^ m)) from integral_congr_ae (Eventually.of_forall fun _ ↦ by
        dsimp only [G']; ring),
      integral_sub (hintm.const_mul _) hint0, integral_const_mul], sub_eq_zero] at hint_zero
  have hma_ne : ((m : ℝ) * a) ≠ 0 :=
    (mul_pos (by exact_mod_cast (show 0 < m by omega)) ha).ne'
  rw [show (2 * k : ℝ) * a = (m : ℝ) * a by dsimp only [m]; push_cast; ring,
    ← hint_zero, ← mul_assoc, one_div_mul_cancel hma_ne, one_mul]

private lemma integral_fin_one_eq {g : ℝ → ℝ} :
    (∫ x : EuclideanSpace ℝ (Fin 1), g (x 0)) = ∫ t : ℝ, g t := by
  rw [← (PiLp.volume_preserving_toLp (Fin 1)).integral_comp
    (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).measurableEmbedding]
  change (∫ v : Fin 1 → ℝ, g (v 0)) = ∫ t : ℝ, g t
  rw [show (fun v : Fin 1 → ℝ ↦ g (v 0)) = fun v : Fin 1 → ℝ ↦ ∏ i : Fin 1, g (v i) from
    funext fun v ↦ (Fin.prod_univ_one (fun i : Fin 1 ↦ g (v i))).symm,
    integral_fintype_prod_volume_eq_prod (f := fun _ : Fin 1 ↦ g),
    Fin.prod_univ_one (fun _ : Fin 1 ↦ ∫ t : ℝ, g t)]

/-- **Degenerate Quartic Self-Normalized Laplace Ratio.** On $\mathbb{R}^1$, the smooth phase
$\varphi(x) = x_0^4$ has a unique global minimum at $0$, yet for every $\lambda > 0$ its
self-normalized Laplace ratio equals $\frac{1}{4\lambda}$ rather than $\frac{1}{2\lambda}$. -/
theorem div_integral_quartic_mul_exp_eq {lam : ℝ} (hlam : 0 < lam) :
    (∫ x : EuclideanSpace ℝ (Fin 1), (x 0) ^ 4 * Real.exp (-lam * (x 0) ^ 4)) /
      (∫ x : EuclideanSpace ℝ (Fin 1), Real.exp (-lam * (x 0) ^ 4)) = 1 / (4 * lam) := by
  rw [integral_fin_one_eq (g := fun t ↦ t ^ 4 * Real.exp (-lam * t ^ 4)),
    integral_fin_one_eq (g := fun t ↦ Real.exp (-lam * t ^ 4))]
  have hibp := integral_even_pow_mul_exp_neg_mul_even_pow (k := 2) (a := lam) (by decide) hlam
  have hZ_pos : 0 < ∫ t : ℝ, Real.exp (-lam * t ^ 4) := by
    have hint : Integrable (fun t : ℝ ↦ Real.exp (-lam * t ^ 4)) := by
      simpa using integrable_pow_mul_exp_neg_mul_even_pow 0 2 (by decide) hlam
    rw [integral_pos_iff_support_of_nonneg_ae
      (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le) hint,
      show Function.support (fun t : ℝ ↦ Real.exp (-lam * t ^ 4)) = Set.univ by
        ext; simp [(Real.exp_pos _).ne']]
    exact isOpen_univ.measure_pos volume Set.univ_nonempty
  rw [show (2 * 2 : ℕ) = 4 from rfl, show (1 / ((2 * (2 : ℕ) : ℝ) * lam)) = 1 / (4 * lam) by
    push_cast; ring] at hibp
  rw [hibp, mul_div_cancel_right₀ _ hZ_pos.ne']

/-- The Euclidean Hessian of the degenerate quartic phase $\varphi(x) = x_0^4$ on $\mathbb{R}^1$
at $x = 0$ fails to be positive definite. -/
theorem not_posDef_euclideanHessian_quartic_zero :
    ¬ (EuclideanGeometry.euclideanHessian
        (fun x : EuclideanSpace ℝ (Fin 1) ↦ (x 0) ^ 4) 0).PosDef := by
  let p : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 1 ↦ ℝ) 0
  let φ : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ (x 0) ^ 4
  have hφ_eq : φ = fun x ↦ (p x) ^ 4 := rfl
  have hfderiv : ∀ x : EuclideanSpace ℝ (Fin 1), fderiv ℝ φ x = (4 * (p x) ^ 3) • p := fun x ↦ by
    rw [hφ_eq]; exact ((p.hasFDerivAt.pow 4).congr_fderiv (by ext v; simp)).fderiv
  have hgrad : ∀ x : EuclideanSpace ℝ (Fin 1), gradient φ x 0 = 4 * (p x) ^ 3 := fun x ↦ by
    rw [← EuclideanGeometry.inner_stdBasisVec_left, real_inner_comm, inner_gradient_left, hfderiv x]
    simp [p, EuclideanGeometry.stdBasisVec_def]
  have hH00 : EuclideanGeometry.euclideanHessian φ 0 0 0 = 0 := by
    rw [EuclideanGeometry.euclideanHessian_apply,
      show (fun y : EuclideanSpace ℝ (Fin 1) ↦ gradient φ y 0) = fun y ↦ 4 * (p y) ^ 3 from
        funext hgrad]
    have hd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ 4 * (p y) ^ 3)
        ((4 * (3 * (p 0) ^ 2)) • p) 0 :=
      ((p.hasFDerivAt.pow 3).const_mul 4).congr_fderiv (by ext v; simp)
    rw [hd.fderiv]; simp [p]
  intro hpos
  have h1 := hpos.re_dotProduct_pos (x := fun _ : Fin 1 ↦ (1 : ℝ))
    (ne_of_apply_ne (fun v ↦ v 0) one_ne_zero)
  simp only [RCLike.re_to_real, star_trivial, Matrix.mulVec, dotProduct, Fin.sum_univ_one,
    mul_one, one_mul] at h1
  linarith [hH00]

/-- **Sharpness of Positive-Definite Hessian in `isBigO_div_integral_mul_exp_neg_mul_sub`.** For
the degenerate $C^\infty$ quartic phase $\varphi(x) = x_0^4$ on $\mathbb{R}^1$ ($d = 1$, $p_* = 0$),
the remainder relative to $\varphi(0) + \frac{d}{2\lambda} = \frac{1}{2\lambda}$ is
$-\frac{1}{4\lambda}$, which fails to be $O(\lambda^{-2})$ as $\lambda \to +\infty$. -/
theorem not_isBigO_div_integral_quartic_sub :
    ¬ ((fun lam : ℝ ↦
        (∫ x : EuclideanSpace ℝ (Fin 1), (x 0) ^ 4 * Real.exp (-lam * (x 0) ^ 4)) /
          (∫ x : EuclideanSpace ℝ (Fin 1), Real.exp (-lam * (x 0) ^ 4)) -
          0 - ((1 : ℝ) / 2) / lam) =O[atTop] (fun lam : ℝ ↦ 1 / lam ^ 2)) := by
  intro hbigO
  obtain ⟨C, hC⟩ := isBigO_iff.mp hbigO; obtain ⟨L, hL⟩ := eventually_atTop.mp hC
  let lam := max 1 (max L (4 * |C| + 1))
  have hlam_pos : 0 < lam := zero_lt_one.trans_le (le_max_left _ _)
  have hlam_gt : 4 * |C| + 1 ≤ lam := (le_max_right _ _).trans (le_max_right _ _)
  have hbd := hL lam ((le_max_left _ _).trans (le_max_right _ _))
  rw [div_integral_quartic_mul_exp_eq hlam_pos,
    show ‖1 / (4 * lam) - 0 - (1 : ℝ) / 2 / lam‖ = 1 / (4 * lam) by
      rw [show 1 / (4 * lam) - 0 - (1 : ℝ) / 2 / lam = -(1 / (4 * lam)) by
        field_simp [hlam_pos.ne']; ring,
        Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity)]] at hbd
  have hrhs : C * ‖1 / lam ^ 2‖ ≤ |C| / lam ^ 2 := by
    rw [Real.norm_of_nonneg (by positivity), mul_one_div]
    exact div_le_div_of_nonneg_right (le_abs_self C) (by positivity)
  have hmul := (div_le_div_iff₀ (by positivity) (by positivity)).mp (hbd.trans hrhs)
  nlinarith [abs_nonneg C]

end BenchmarksAndSharpness

end Asymptotics
