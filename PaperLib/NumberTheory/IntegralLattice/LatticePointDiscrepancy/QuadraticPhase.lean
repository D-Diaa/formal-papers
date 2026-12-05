module

public import PaperLib.Analysis.Microlocal.QuadraticStationaryPhase
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Determinant

import PaperLib.Analysis.FourierRestriction.StationaryPhase
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.Analysis.Calculus.ContDiff.Bounds
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.InverseFunctionTheorem
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear
import TauCeti.Analysis.Calculus.Morse.NormalForm
import TauCeti.Analysis.Fourier.Decay

/-!
# Two-Dimensional Quadratic and Definite Morse Stationary Phase

This module proves sharp $O(\lambda^{-2})$ remainder estimates for two-dimensional stationary-phase
integrals:

1. **Split-signature quadratic stationary phase in dimension two**: for $\dim E_- + \dim E_+ = 2$,
   five-fold Fourier decay combined with the Fresnel--Fourier dual identity and
   $|e^{i\theta} - 1| \le |\theta|$ yields the $O(A / \lambda^2)$ remainder.
2. **Tilted strictly convex two-dimensional Morse stationary phase**: parametric Morse congruence
   of the segment-averaged Hessian reduces
   $\psi(z_* + u) - \psi(z_*) - \langle \nabla\psi(z_*), u \rangle$ to $\frac{1}{2}\|w\|^2$,
   yielding a uniform $O(\lambda^{-2})$ asymptotic across all tilts $\mu \in \mathbb{R}^2$ and
   signs $\sigma \in \{1, -1\}$.

## Main results

* `PaperLib.LatticePointDiscrepancy.exists_norm_splitQuadraticIntegral_sub_leading_le_inv_sq`:
  second-order $O(A / \lambda^2)$ Fresnel--Fourier remainder in total dimension two.
* `PaperLib.LatticePointDiscrepancy.exists_tilted_convex_phase_oscillatory_asymptotic_2d`:
  uniform $O(\lambda^{-2})$ stationary and non-stationary oscillatory integral asymptotics for
  linearly tilted strictly convex smooth phases on two-dimensional balls.

## References

* E. Hlawka, *Über Integrale auf konvexen Körpern I* (1950), Monatshefte für Mathematik 54, 1--36.
* L. Hörmander, *The Analysis of Linear Partial Differential Operators I* (1990), Springer, §7.7.
* J. Milnor, *Morse Theory* (1963), Annals of Mathematics Studies 51, §2.
-/

public section

namespace PaperLib.LatticePointDiscrepancy

open Complex Filter Function InnerProductSpace MeasureTheory Metric Set
open scoped ContDiff FourierTransform Gradient InnerProductSpace Matrix Topology

/-! ### Split-signature quadratic stationary phase in dimension two -/

section SplitQuadratic2D

private lemma one_add_norm_inv_cube_le_japanese {E : Type*} [SeminormedAddCommGroup E] (η : E) :
    ((1 + ‖η‖ : ℝ) ^ 3)⁻¹ ≤ (1 + ‖η‖ ^ 2) ^ (-(3 : ℝ) / 2) := by
  have h1 : 1 + ‖η‖ ^ 2 ≤ (1 + ‖η‖) ^ 2 := by nlinarith [norm_nonneg η]
  have h2 : (1 + ‖η‖ ^ 2) ^ (1 / 2 : ℝ) ≤ 1 + ‖η‖ := by
    calc (1 + ‖η‖ ^ 2) ^ (1 / 2 : ℝ)
        ≤ ((1 + ‖η‖) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
          rw [Real.rpow_two]; exact Real.rpow_le_rpow (by positivity) h1 (by positivity)
      _ = 1 + ‖η‖ := by rw [← Real.rpow_mul (by positivity)]; norm_num
  have h3 : ((1 + ‖η‖ ^ 2) ^ (1 / 2 : ℝ)) ^ (3 : ℕ) ≤ (1 + ‖η‖) ^ (3 : ℕ) :=
    pow_le_pow_left₀ (by positivity) h2 3
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
    show (1 / 2 : ℝ) * (3 : ℕ) = (3 : ℝ) / 2 by norm_num] at h3
  rw [show -(3 : ℝ) / 2 = -((3 : ℝ) / 2) by ring, Real.rpow_neg (by positivity)]
  exact inv_anti₀ (by positivity) h3

/-- **Second-order split-signature quadratic stationary phase in dimension two**: when
$\dim_{\mathbb{R}} E_- + \dim_{\mathbb{R}} E_+ = 2$, `Microlocal.splitQuadraticIntegral` differs
from its leading stationary-phase term by $O(A / \lambda^2)$ for $C^5$ compactly supported $f$. -/
theorem exists_norm_splitQuadraticIntegral_sub_leading_le_inv_sq
    (Em Ep : Type*)
    [NormedAddCommGroup Em] [InnerProductSpace ℝ Em] [FiniteDimensional ℝ Em]
    [MeasurableSpace Em] [BorelSpace Em]
    [NormedAddCommGroup Ep] [InnerProductSpace ℝ Ep] [FiniteDimensional ℝ Ep]
    [MeasurableSpace Ep] [BorelSpace Ep]
    (hdim : Module.finrank ℝ Em + Module.finrank ℝ Ep = 2)
    {R : ℝ} (hR : 0 < R) :
    ∃ C > 0, ∀ {f : WithLp 2 (Em × Ep) → ℂ} {A : ℝ},
      0 ≤ A →
      ContDiff ℝ (5 : ℕ) f →
      tsupport f ⊆ Metric.closedBall 0 R →
      (∀ k ≤ 5, ∀ z, ‖iteratedFDeriv ℝ k f z‖ ≤ A) →
      ∀ {lam : ℝ}, 0 < lam →
        ‖Microlocal.splitQuadraticIntegral f lam -
          ((2 * Real.pi / lam : ℝ) : ℂ) *
            Complex.exp (Complex.I *
              ((Real.pi * ((Module.finrank ℝ Ep : ℝ) - (Module.finrank ℝ Em : ℝ)) / 4 : ℝ) : ℂ)) *
            f 0‖ ≤
          C * A / lam ^ 2 := by
  have hfinP : Module.finrank ℝ (WithLp 2 (Em × Ep)) = 2 :=
    ((WithLp.linearEquiv 2 ℝ (Em × Ep)).finrank_eq.trans Module.finrank_prod).trans hdim
  let g₀ : WithLp 2 (Em × Ep) → ℝ := fun η ↦ (1 + ‖η‖ ^ 2) ^ (-(3 : ℝ) / 2)
  have hg₀_int : Integrable g₀ := integrable_rpow_neg_one_add_norm_sq (by rw [hfinP]; norm_num)
  have hball_pos : 0 < volume (ball (0 : WithLp 2 (Em × Ep)) R) := measure_ball_pos volume _ hR
  have hS_fin : volume (closedBall (0 : WithLp 2 (Em × Ep)) R) ≠ ⊤ :=
    (isCompact_closedBall (0 : WithLp 2 (Em × Ep)) R).measure_lt_top.ne
  have hg₀_int_pos : 0 < ∫ η, g₀ η := by
    rw [integral_pos_iff_support_of_nonneg (fun _ ↦ by positivity) hg₀_int]
    have hsupp_univ : support g₀ = univ := eq_univ_of_forall fun _ ↦ (by positivity : 0 < g₀ _).ne'
    rw [hsupp_univ]; exact hball_pos.trans_le (measure_mono (subset_univ _))
  let K_R : ℝ := (2 : ℝ) ^ 5 * volume.real (closedBall (0 : WithLp 2 (Em × Ep)) R)
  have hK_R_pos : 0 < K_R := mul_pos (by positivity)
    (ENNReal.toReal_pos (hball_pos.trans_le (measure_mono ball_subset_closedBall)).ne' hS_fin)
  let C_main : ℝ := 4 * Real.pi ^ 3 * K_R * (∫ η, g₀ η)
  refine ⟨C_main, by positivity, fun {f A} hA hf hsupp hfA {lam} hlam ↦ ?_⟩
  have hdecay : ∀ η : WithLp 2 (Em × Ep), (1 + ‖η‖) ^ 5 * ‖𝓕 f η‖ ≤ K_R * A := fun η ↦ by
    simpa [K_R, mul_assoc, mul_left_comm, mul_comm] using
      TauCeti.one_add_norm_pow_mul_norm_fourier_le_of_tsupport_subset hf hS_fin hsupp hfA η
  have hf_cont : Continuous f := hf.continuous
  have hf_int : Integrable f := hf_cont.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : WithLp 2 (Em × Ep)) R) ((subset_tsupport f).trans hsupp))
  have hFf_cont : Continuous (𝓕 f) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (innerSL ℝ).continuous₂
      hf_int
  have hFf_int : Integrable (𝓕 f) :=
    (hg₀_int.const_mul (K_R * A)).mono' hFf_cont.aestronglyMeasurable (ae_of_all _ fun η ↦ by
      have h1 : ‖𝓕 f η‖ ≤ K_R * A * ((1 + ‖η‖) ^ 5)⁻¹ :=
        ((le_div_iff₀' (by positivity)).mpr (hdecay η)).trans_eq (div_eq_mul_inv _ _)
      have h2 : ((1 + ‖η‖) ^ 5)⁻¹ ≤ ((1 + ‖η‖) ^ 3)⁻¹ :=
        inv_anti₀ (by positivity) (pow_le_pow_right₀ (by linarith [norm_nonneg η]) (by omega))
      exact h1.trans (mul_le_mul_of_nonneg_left
        (h2.trans (one_add_norm_inv_cube_le_japanese η)) (by positivity)))
  have hweight_bound : ∀ η, ‖η‖ ^ 2 * ‖𝓕 f η‖ ≤ K_R * A * g₀ η := fun η ↦ by
    have h1 : (1 + ‖η‖) ^ 2 * ‖𝓕 f η‖ ≤ K_R * A * ((1 + ‖η‖) ^ 3)⁻¹ :=
      ((le_div_iff₀' (by positivity)).mpr
        (by simpa [show (1 + ‖η‖) ^ 5 = (1 + ‖η‖) ^ 3 * (1 + ‖η‖) ^ 2 by ring, mul_assoc] using
          hdecay η)).trans_eq (div_eq_mul_inv _ _)
    have hsq : ‖η‖ ^ 2 ≤ (1 + ‖η‖) ^ 2 := by nlinarith [norm_nonneg η]
    exact ((mul_le_mul_of_nonneg_right hsq (norm_nonneg _)).trans h1).trans
      (mul_le_mul_of_nonneg_left (one_add_norm_inv_cube_le_japanese η) (by positivity))
  have hf0 : f 0 = ∫ η : WithLp 2 (Em × Ep), 𝓕 f η := by
    rw [← congr_fun (hf_cont.fourierInv_fourier_eq hf_int hFf_int) 0, Real.fourierInv_eq']; simp
  have hdim_exp : ((Module.finrank ℝ Em + Module.finrank ℝ Ep : ℝ) / 2) = 1 := by
    have hcast : (Module.finrank ℝ Em + Module.finrank ℝ Ep : ℝ) = 2 := by exact_mod_cast hdim
    rw [hcast]; norm_num
  rw [Microlocal.splitQuadraticIntegral_eq_fourier_of_integrable hf_cont hf_int hFf_int hlam,
    hdim_exp, Real.rpow_one, hf0]
  set pref : ℂ := ((2 * Real.pi / lam : ℝ) : ℂ) *
    Complex.exp (Complex.I *
      ((Real.pi * ((Module.finrank ℝ Ep : ℝ) - (Module.finrank ℝ Em : ℝ)) / 4 : ℝ) : ℂ))
  have hpref_norm : ‖pref‖ = 2 * Real.pi / lam := by
    simp only [pref, norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
    exact Complex.norm_of_nonneg (by positivity)
  let phase (η : WithLp 2 (Em × Ep)) : ℂ :=
    Complex.exp (Complex.I * ((2 * Real.pi ^ 2 * (‖η.ofLp.1‖ ^ 2 - ‖η.ofLp.2‖ ^ 2) / lam : ℝ) : ℂ))
  have hphase_int : Integrable (fun η ↦ phase η * 𝓕 f η) :=
    hFf_int.norm.mono' ((by fun_prop : Continuous phase).aestronglyMeasurable.mul
      hFf_int.aestronglyMeasurable) (ae_of_all _ fun η ↦ by
        dsimp only [phase]
        rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul])
  have hsub : pref * (∫ η, phase η * 𝓕 f η) - pref * (∫ η, 𝓕 f η) =
      pref * ∫ η, (phase η - 1) * 𝓕 f η := by
    rw [← mul_sub, ← integral_sub hphase_int hFf_int]; congr 2 with η; ring
  change ‖pref * (∫ η, phase η * 𝓕 f η) - pref * (∫ η, 𝓕 f η)‖ ≤ _
  rw [hsub, norm_mul, hpref_norm]
  have hpnt : ∀ η, ‖(phase η - 1) * 𝓕 f η‖ ≤
      (2 * Real.pi ^ 2 / lam) * (K_R * A * g₀ η) := fun η ↦ by
    rw [norm_mul]
    have hθ : |2 * Real.pi ^ 2 * (‖η.ofLp.1‖ ^ 2 - ‖η.ofLp.2‖ ^ 2) / lam| ≤
        2 * Real.pi ^ 2 * ‖η‖ ^ 2 / lam := by
      rw [abs_div, abs_of_pos hlam, div_le_div_iff_of_pos_right hlam, abs_mul,
        abs_of_pos (by positivity : 0 < 2 * Real.pi ^ 2)]
      gcongr
      have h1 : η.fst = η.ofLp.1 := rfl
      have h2 : η.snd = η.ofLp.2 := rfl
      rw [WithLp.prod_norm_sq_eq_of_L2, h1, h2, abs_le]
      constructor <;> nlinarith [sq_nonneg ‖η.ofLp.1‖, sq_nonneg ‖η.ofLp.2‖]
    have hph1 : ‖phase η - 1‖ ≤ |2 * Real.pi ^ 2 * (‖η.ofLp.1‖ ^ 2 - ‖η.ofLp.2‖ ^ 2) / lam| := by
      dsimp only [phase]; exact Real.norm_exp_I_mul_ofReal_sub_one_le
    have hph : ‖phase η - 1‖ ≤ (2 * Real.pi ^ 2 / lam) * ‖η‖ ^ 2 :=
      (hph1.trans hθ).trans_eq (by ring)
    exact ((mul_le_mul_of_nonneg_right hph (norm_nonneg _)).trans_eq (by ring)).trans
      (mul_le_mul_of_nonneg_left (hweight_bound η) (by positivity))
  have hint_le : ‖∫ η, (phase η - 1) * 𝓕 f η‖ ≤
      (2 * Real.pi ^ 2 / lam) * (K_R * A * ∫ η, g₀ η) := by
    refine (norm_integral_le_integral_norm _).trans ?_
    refine (integral_mono ((hphase_int.sub hFf_int).norm.congr (ae_of_all _ fun η ↦ by
      simp [sub_mul])) ((hg₀_int.const_mul (K_R * A)).const_mul _) hpnt).trans_eq ?_
    rw [integral_const_mul, integral_const_mul]
  calc (2 * Real.pi / lam) * ‖∫ η, (phase η - 1) * 𝓕 f η‖
      ≤ (2 * Real.pi / lam) * ((2 * Real.pi ^ 2 / lam) * (K_R * A * ∫ η, g₀ η)) :=
        mul_le_mul_of_nonneg_left hint_le (by positivity)
    _ = C_main * A / lam ^ 2 := by dsimp [C_main]; ring

end SplitQuadratic2D

/-! ### Parametric Euclidean Morse normal form and 2D convex stationary phase -/

section ConvexMorse2D

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private abbrev E0 := EuclideanSpace ℝ (Fin 0)

private lemma fderiv_fderiv_eq_inner_fderiv_gradient {G : E2 → ℝ} (z v w : E2) :
    fderiv ℝ (fderiv ℝ G) z v w = ⟪fderiv ℝ (gradient G) z v, w⟫_ℝ := by
  have hfun : fderiv ℝ G = (InnerProductSpace.toDual ℝ E2).toContinuousLinearEquiv ∘ gradient G :=
    funext fun y ↦ ((InnerProductSpace.toDual ℝ E2).apply_symm_apply (fderiv ℝ G y)).symm
  rw [hfun, (InnerProductSpace.toDual ℝ E2).toContinuousLinearEquiv.comp_fderiv]
  simp [InnerProductSpace.toDual_apply_apply]

private lemma det_sq_eq_of_inner_map_eq {T H : E2 →ₗ[ℝ] E2}
    (h : ∀ v w : E2, ⟪T v, T w⟫_ℝ = ⟪H v, w⟫_ℝ) : T.det ^ 2 = H.det := by
  let ob := stdOrthonormalBasis ℝ E2
  let b := ob.toBasis
  have hmat (L : E2 →ₗ[ℝ] E2) (i j) : LinearMap.toMatrix b b L i j = ⟪ob i, L (ob j)⟫_ℝ := by
    rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
      OrthonormalBasis.repr_apply_apply, OrthonormalBasis.coe_toBasis]
  have hmul : (LinearMap.toMatrix b b T)ᵀ * LinearMap.toMatrix b b T =
      (LinearMap.toMatrix b b H)ᵀ := by
    ext i j; rw [Matrix.mul_apply, Matrix.transpose_apply]; simp_rw [Matrix.transpose_apply, hmat]
    calc ∑ k, ⟪ob k, T (ob i)⟫_ℝ * ⟪ob k, T (ob j)⟫_ℝ
        = ∑ k, ⟪T (ob i), ob k⟫_ℝ * ⟪ob k, T (ob j)⟫_ℝ :=
          Finset.sum_congr rfl fun k _ ↦ by rw [real_inner_comm (ob k)]
      _ = ⟪T (ob i), T (ob j)⟫_ℝ := ob.sum_inner_mul_inner _ _
      _ = ⟪ob j, H (ob i)⟫_ℝ := by rw [h, real_inner_comm]
  have hdet := congrArg Matrix.det hmul
  rwa [Matrix.det_mul, Matrix.det_transpose, Matrix.det_transpose,
    LinearMap.det_toMatrix, LinearMap.det_toMatrix, ← sq] at hdet

private lemma exists_pos_sqrt_equiv_of_coercive {H₀ : E2 →L[ℝ] E2}
    (hsymm : (H₀ : E2 →ₗ[ℝ] E2).IsSymmetric) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hHess : ∀ v : E2, c₀ * ‖v‖ ^ 2 ≤ ⟪H₀ v, v⟫_ℝ) :
    ∃ L₀ : E2 ≃L[ℝ] E2, 0 < L₀.toLinearMap.det ∧
      ∀ v w : E2, ⟪L₀ v, L₀ w⟫_ℝ = ⟪H₀ v, w⟫_ℝ := by
  have hfin2 : Module.finrank ℝ E2 = 2 := finrank_euclideanSpace_fin
  let eb : OrthonormalBasis (Fin 2) ℝ E2 := hsymm.eigenvectorBasis hfin2
  let ev : Fin 2 → ℝ := hsymm.eigenvalues hfin2
  have hev_pos (i : Fin 2) : 0 < ev i := by
    have h1 := hHess (eb i)
    have h2 : H₀ (eb i) = ev i • eb i := hsymm.apply_eigenvectorBasis hfin2 i
    rw [h2, real_inner_smul_left, real_inner_self_eq_norm_sq, eb.orthonormal.1 i, one_pow,
      mul_one] at h1
    linarith
  have hsqrt_pos (i : Fin 2) : 0 < Real.sqrt (ev i) := Real.sqrt_pos.mpr (hev_pos i)
  have hrepr_sum (c : Fin 2 → ℝ) (j : Fin 2) :
      (eb.repr (∑ i : Fin 2, c i • eb i)).ofLp j = c j := by
    rw [OrthonormalBasis.repr_apply_apply, inner_sum]
    simp_rw [real_inner_smul_right, orthonormal_iff_ite.mp eb.orthonormal]; simp
  let toFun : E2 → E2 := fun v ↦ ∑ i : Fin 2, (Real.sqrt (ev i) * (eb.repr v).ofLp i) • eb i
  let invFun : E2 → E2 := fun v ↦ ∑ i : Fin 2, ((Real.sqrt (ev i))⁻¹ * (eb.repr v).ofLp i) • eb i
  let L_lin : E2 ≃ₗ[ℝ] E2 :=
    { toFun := toFun, invFun := invFun
      left_inv := fun v ↦ eb.repr.injective <| WithLp.ofLp_injective 2 <| funext fun j ↦ by
        dsimp only [toFun, invFun, Function.comp_def]
        rw [hrepr_sum, hrepr_sum, inv_mul_cancel_left₀ (hsqrt_pos j).ne']
      right_inv := fun v ↦ eb.repr.injective <| WithLp.ofLp_injective 2 <| funext fun j ↦ by
        dsimp only [toFun, invFun, Function.comp_def]
        rw [hrepr_sum, hrepr_sum, mul_inv_cancel_left₀ (hsqrt_pos j).ne']
      map_add' := fun x y ↦ by
        dsimp only [toFun]; rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by simp [map_add, mul_add, add_smul]
      map_smul' := fun r x ↦ by
        dsimp only [toFun]; rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by
          simp only [map_smul, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
            ← mul_smul]; ring_nf }
  let L₀ : E2 ≃L[ℝ] E2 := L_lin.toContinuousLinearEquiv
  have hL_eb (j : Fin 2) : L₀ (eb j) = Real.sqrt (ev j) • eb j := by
    change ∑ i : Fin 2, (Real.sqrt (ev i) * (eb.repr (eb j)).ofLp i) • eb i = _
    rw [Finset.sum_eq_single j]
    · rw [OrthonormalBasis.repr_apply_apply, real_inner_self_eq_norm_sq, eb.orthonormal.1 j,
        one_pow, mul_one]
    · intro i _ hij; rw [OrthonormalBasis.repr_apply_apply, eb.orthonormal.2 hij, mul_zero,
        zero_smul]
    · intro hj; exact False.elim (hj (Finset.mem_univ j))
  have hmat_diag : LinearMap.toMatrix eb.toBasis eb.toBasis L₀.toLinearMap =
      Matrix.diagonal (fun i ↦ Real.sqrt (ev i)) := by
    ext i j
    rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
      show L₀.toLinearMap (eb j) = L₀ (eb j) from rfl, hL_eb j, map_smul, Finsupp.smul_apply,
      smul_eq_mul, show eb j = eb.toBasis j from rfl, eb.toBasis.repr_self, Finsupp.single_apply,
      Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Ne.symm hij]
  have hdet_pos : 0 < L₀.toLinearMap.det := by
    rw [← LinearMap.det_toMatrix eb.toBasis, hmat_diag, Matrix.det_diagonal]
    exact Finset.prod_pos fun i _ ↦ hsqrt_pos i
  refine ⟨L₀, hdet_pos, fun v w ↦ ?_⟩
  have hLHS : ⟪L₀ v, L₀ w⟫_ℝ = ∑ i : Fin 2, ev i * ((eb.repr v).ofLp i * (eb.repr w).ofLp i) := by
    rw [← eb.repr.inner_map_map]
    change ∑ i : Fin 2, (eb.repr (toFun w)).ofLp i * (eb.repr (toFun v)).ofLp i = _
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [hrepr_sum, hrepr_sum]
    calc (Real.sqrt (ev i) * (eb.repr w).ofLp i) * (Real.sqrt (ev i) * (eb.repr v).ofLp i)
        = (Real.sqrt (ev i) * Real.sqrt (ev i)) * ((eb.repr v).ofLp i * (eb.repr w).ofLp i) := by
          ring
      _ = ev i * ((eb.repr v).ofLp i * (eb.repr w).ofLp i) := by
          rw [Real.mul_self_sqrt (hev_pos i).le]
  have hHv : H₀ v = ∑ i : Fin 2, (ev i * (eb.repr v).ofLp i) • eb i := by
    conv_lhs => rw [← eb.sum_repr' v]
    rw [map_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    have heig : H₀ (eb i) = ev i • eb i := hsymm.apply_eigenvectorBasis hfin2 i
    rw [map_smul, heig, smul_smul, mul_comm, ← OrthonormalBasis.repr_apply_apply]
  have hRHS : ⟪H₀ v, w⟫_ℝ = ∑ i : Fin 2, ev i * ((eb.repr v).ofLp i * (eb.repr w).ofLp i) := by
    rw [← eb.repr.inner_map_map, hHv]
    change ∑ i : Fin 2, (eb.repr w).ofLp i *
      (eb.repr (∑ j : Fin 2, (ev j * (eb.repr v).ofLp j) • eb j)).ofLp i = _
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [hrepr_sum]; ring
  exact hLHS.trans hRHS.symm

private lemma det_pos_and_monotone_of_hessian_coercive {G : E2 → ℝ} (hG : ContDiff ℝ ∞ G)
    {r c : ℝ} (hc : 0 < c)
    (hcoer : ∀ z ∈ ball (0 : E2) r, ∀ v : E2, c * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (gradient G) z v, v⟫_ℝ) :
    (∀ z ∈ ball (0 : E2) r, 0 < (fderiv ℝ (gradient G) z).toLinearMap.det) ∧
    (∀ z₁ ∈ ball (0 : E2) r, ∀ z₂ ∈ ball (0 : E2) r,
      c * ‖z₂ - z₁‖ ≤ ‖gradient G z₂ - gradient G z₁‖) ∧
    IsOpen ((gradient G) '' ball (0 : E2) r) := by
  have hdet_pos (z : E2) (hz : z ∈ ball (0 : E2) r) :
      0 < (fderiv ℝ (gradient G) z).toLinearMap.det := by
    have hsymm : (fderiv ℝ (gradient G) z : E2 →ₗ[ℝ] E2).IsSymmetric :=
      Microlocal.isSymmetric_fderiv_gradient (hG.contDiffAt.of_le (by simp))
    obtain ⟨Lz, hLz_det, hLz_inner⟩ := exists_pos_sqrt_equiv_of_coercive hsymm hc (hcoer z hz)
    rw [← det_sq_eq_of_inner_map_eq (T := Lz.toLinearMap) hLz_inner]
    exact sq_pos_of_pos hLz_det
  have hgrad_smooth : ContDiff ℝ ∞ (gradient G) := hG.gradient_right (m := ∞) (by simp)
  have hmono (z₁ : E2) (hz₁ : z₁ ∈ ball (0 : E2) r) (z₂ : E2) (hz₂ : z₂ ∈ ball (0 : E2) r) :
      c * ‖z₂ - z₁‖ ≤ ‖gradient G z₂ - gradient G z₁‖ := by
    set v : E2 := z₂ - z₁
    rcases eq_or_ne v 0 with hv0 | hv_ne
    · simp [hv0]
    · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
      let g_seg : ℝ → ℝ := fun t ↦ ⟪gradient G (z₁ + t • v), v⟫_ℝ
      let dg_seg : ℝ → ℝ := fun t ↦ ⟪fderiv ℝ (gradient G) (z₁ + t • v) v, v⟫_ℝ
      have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt g_seg (dg_seg t) t := fun t _ ↦ by
        have hline : HasDerivAt (fun s : ℝ ↦ z₁ + s • v) v t := by
          simpa using ((hasDerivAt_id t).smul_const v).const_add z₁
        have hg_at := ((hgrad_smooth.differentiable (by simp)) (z₁ + t • v)).hasFDerivAt
        simpa [g_seg, dg_seg] using (hg_at.comp_hasDerivAt t hline).inner ℝ (hasDerivAt_const t v)
      have hcont' : Continuous dg_seg :=
        (((hgrad_smooth.fderiv_right (m := 0) (by simp)).continuous.comp
          (by fun_prop)).clm_apply continuous_const).inner continuous_const
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (hcont'.intervalIntegrable 0 1)
      have hg10 : g_seg 1 - g_seg 0 = ⟪gradient G z₂ - gradient G z₁, v⟫_ℝ := by
        simp [g_seg, v, inner_sub_left]
      have hint_lb : c * ‖v‖ ^ 2 ≤ ∫ t in (0 : ℝ)..1, dg_seg t := by
        rw [← show ∫ _t in (0 : ℝ)..1, c * ‖v‖ ^ 2 = c * ‖v‖ ^ 2 by simp]
        exact intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const
          (hcont'.intervalIntegrable 0 1) fun t ht ↦
            hcoer _ ((convex_ball (0 : E2) r).add_smul_mem hz₁ (by simpa [v] using hz₂) ht) v
      have hmul : (c * ‖v‖) * ‖v‖ ≤ ‖gradient G z₂ - gradient G z₁‖ * ‖v‖ := by
        nlinarith [hftc, hg10, hint_lb, real_inner_le_norm (gradient G z₂ - gradient G z₁) v]
      exact le_of_mul_le_mul_right hmul hv_pos
  have hopen : IsOpen ((gradient G) '' ball (0 : E2) r) := by
    rw [isOpen_iff_mem_nhds]; rintro _ ⟨z, hz, rfl⟩
    let ez : E2 ≃L[ℝ] E2 :=
      ((fderiv ℝ (gradient G) z).toLinearMap.equivOfDetNeZero (hdet_pos z hz).ne')
        |>.toContinuousLinearEquiv
    obtain ⟨Θg, hΘg_coe, hzΘg, hΘg_sub, -⟩ :=
      TauCeti.ContDiffOn.exists_openPartialHomeomorph hgrad_smooth.contDiffOn isOpen_ball hz
        (by simp) (show (ez : E2 →L[ℝ] E2) = fderiv ℝ (gradient G) z by ext w; rfl)
    refine Filter.mem_of_superset (Θg.open_target.mem_nhds (hΘg_coe ▸ Θg.map_source hzΘg))
      fun y hy ↦ ⟨Θg.symm y, hΘg_sub (Θg.map_target hy), by simpa [hΘg_coe] using Θg.right_inv hy⟩
  exact ⟨hdet_pos, hmono, hopen⟩

private lemma exists_global_convex_extension
    {r₀ c₀ : ℝ} (hr₀ : 0 < r₀) (hc₀ : 0 < c₀)
    {ψ : E2 → ℝ} (hψ : ContDiffOn ℝ ∞ ψ (ball 0 r₀))
    (hHess : ∀ v : E2, c₀ * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (gradient ψ) 0 v, v⟫_ℝ) :
    ∃ (G : E2 → ℝ) (L₀ : E2 ≃L[ℝ] E2) (r_conv : ℝ),
      0 < r_conv ∧ r_conv < r₀ / 2 ∧ ContDiff ℝ ∞ G ∧
      (∀ x ∈ ball (0 : E2) (r₀ / 2), G x = ψ x) ∧
      (∀ x ∈ ball (0 : E2) (r₀ / 2), gradient G x = gradient ψ x) ∧
      (∀ x ∈ ball (0 : E2) (r₀ / 2), fderiv ℝ (gradient G) x = fderiv ℝ (gradient ψ) x) ∧
      0 < L₀.toLinearMap.det ∧
      (∀ v w : E2, ⟪L₀ v, L₀ w⟫_ℝ = ⟪fderiv ℝ (gradient G) 0 v, w⟫_ℝ) ∧
      (∀ z ∈ ball (0 : E2) r_conv, ∀ v : E2,
        (c₀ / 2) * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (gradient G) z v, v⟫_ℝ) := by
  obtain ⟨G, hG, -, -, -, hG_nhds⟩ :=
    hψ.exists_contDiff_eventuallyEq_on_isCompact (isCompact_closedBall (0 : E2) (r₀ / 2))
      isOpen_ball (closedBall_subset_ball (half_lt_self hr₀))
  have hG_eq (x : E2) (hx : x ∈ ball (0 : E2) (r₀ / 2)) : G =ᶠ[𝓝 x] ψ :=
    hG_nhds x (ball_subset_closedBall hx)
  have hG_val (x : E2) (hx : x ∈ ball (0 : E2) (r₀ / 2)) : G x = ψ x := (hG_eq x hx).self_of_nhds
  have hG_grad (x : E2) (hx : x ∈ ball (0 : E2) (r₀ / 2)) : gradient G x = gradient ψ x := by
    rw [gradient, gradient, (hG_eq x hx).fderiv_eq]
  have hG_hess (x : E2) (hx : x ∈ ball (0 : E2) (r₀ / 2)) :
      fderiv ℝ (gradient G) x = fderiv ℝ (gradient ψ) x :=
    Filter.EventuallyEq.fderiv_eq (eventually_of_mem (isOpen_ball.mem_nhds hx) hG_grad)
  let H₀ : E2 →L[ℝ] E2 := fderiv ℝ (gradient G) 0
  have hH₀_eq : H₀ = fderiv ℝ (gradient ψ) 0 := hG_hess 0 (mem_ball_self (half_pos hr₀))
  have hH₀_symm : (H₀ : E2 →ₗ[ℝ] E2).IsSymmetric :=
    Microlocal.isSymmetric_fderiv_gradient (hG.contDiffAt.of_le (by simp))
  have hH₀_coer (v : E2) : c₀ * ‖v‖ ^ 2 ≤ ⟪H₀ v, v⟫_ℝ := by simpa [hH₀_eq] using hHess v
  obtain ⟨L₀, hL₀_det_pos, hL₀_inner⟩ :=
    exists_pos_sqrt_equiv_of_coercive hH₀_symm hc₀ hH₀_coer
  have hHG_cont : Continuous (fderiv ℝ (gradient G)) :=
    ((hG.gradient_right (m := ∞) (by simp)).fderiv_right (m := 0) (by simp)).continuous
  have hnear0 : ∀ᶠ z in 𝓝 (0 : E2), ‖fderiv ℝ (gradient G) z - H₀‖ < c₀ / 2 := by
    have htend : Tendsto (fun z ↦ ‖fderiv ℝ (gradient G) z - H₀‖) (𝓝 0) (𝓝 0) := by
      rw [← show ‖fderiv ℝ (gradient G) 0 - H₀‖ = 0 by simp [H₀]]
      exact ((hHG_cont.sub continuous_const).norm.continuousAt (x := (0 : E2))).tendsto
    exact htend.eventually (gt_mem_nhds (half_pos hc₀))
  obtain ⟨r_c, hr_c_pos, hr_c_ball⟩ := Metric.eventually_nhds_iff_ball.mp hnear0
  let r_conv : ℝ := min (r₀ / 4) r_c
  have hr_conv_pos : 0 < r_conv := lt_min (by positivity) hr_c_pos
  have hr_conv_lt : r_conv < r₀ / 2 := (min_le_left _ _).trans_lt (by linarith)
  have hG_coer (z : E2) (hz : z ∈ ball (0 : E2) r_conv) (v : E2) :
      (c₀ / 2) * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (gradient G) z v, v⟫_ℝ := by
    have hlt : ‖fderiv ℝ (gradient G) z - H₀‖ < c₀ / 2 :=
      hr_c_ball z (ball_subset_ball (min_le_right _ _) hz)
    have happ : |⟪(fderiv ℝ (gradient G) z - H₀) v, v⟫_ℝ| ≤ (c₀ / 2) * ‖v‖ ^ 2 := by
      calc |⟪(fderiv ℝ (gradient G) z - H₀) v, v⟫_ℝ|
          ≤ ‖(fderiv ℝ (gradient G) z - H₀) v‖ * ‖v‖ := abs_real_inner_le_norm _ _
        _ ≤ (‖fderiv ℝ (gradient G) z - H₀‖ * ‖v‖) * ‖v‖ :=
          mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ v) (norm_nonneg v)
        _ ≤ (c₀ / 2) * ‖v‖ ^ 2 := by nlinarith [hlt.le, norm_nonneg v]
    have heq : ⟪fderiv ℝ (gradient G) z v, v⟫_ℝ =
        ⟪H₀ v, v⟫_ℝ + ⟪(fderiv ℝ (gradient G) z - H₀) v, v⟫_ℝ := by
      rw [sub_apply, inner_sub_left]; ring
    linarith [hH₀_coer v, (abs_le.mp happ).1]
  exact ⟨G, L₀, r_conv, hr_conv_pos, hr_conv_lt, hG, hG_val, hG_grad, hG_hess,
    hL₀_det_pos, hL₀_inner, hG_coer⟩

private lemma exists_local_morse_ift_pair {G : E2 → ℝ} {L₀ : E2 ≃L[ℝ] E2}
    (hG : ContDiff ℝ ∞ G) (hL₀_det_pos : 0 < L₀.toLinearMap.det)
    (hL₀_inner : ∀ v w : E2, ⟪L₀ v, L₀ w⟫_ℝ = ⟪fderiv ℝ (gradient G) 0 v, w⟫_ℝ)
    (hdet0 : (fderiv ℝ (gradient G) 0).toLinearMap.det ≠ 0) :
    ∃ (M N : E2 × E2 → E2) (U_src W_tgt : Set (E2 × E2)),
      IsOpen U_src ∧ ((0 : E2), (0 : E2)) ∈ U_src ∧
      IsOpen W_tgt ∧ ((0 : E2), (0 : E2)) ∈ W_tgt ∧
      M (0, 0) = 0 ∧ ContDiffOn ℝ ∞ M U_src ∧ ContDiffOn ℝ ∞ N W_tgt ∧
      (∀ z u, (z, u) ∈ U_src → G (z + u) - G z - ⟪gradient G z, u⟫_ℝ = ‖M (z, u)‖ ^ 2 / 2) ∧
      (∀ z u, (z, u) ∈ U_src → N (z, M (z, u)) = u) ∧
      (∀ z w, (z, w) ∈ W_tgt → M (z, N (z, w)) = w) ∧
      (∀ z w, (z, w) ∈ W_tgt → 0 < (fderiv ℝ (fun w' ↦ N (z, w')) w).det) ∧
      (∀ z, (z, 0) ∈ U_src →
        ∃ Rz : E2 →L[ℝ] E2,
          HasFDerivAt (fun u ↦ M (z, u)) ((L₀ : E2 →L[ℝ] E2).comp Rz) 0 ∧
          ∀ v w, ⟪L₀ (Rz v), L₀ (Rz w)⟫_ℝ = ⟪fderiv ℝ (gradient G) z v, w⟫_ℝ) := by
  let B : E2 × E2 → E2 →L[ℝ] E2 →L[ℝ] ℝ :=
    fun p ↦ TauCeti.hessianAverage (fun y ↦ G (p.1 + y)) 0 p.2
  have hGg : ContDiff ℝ (((⊤ : ℕ∞) + 2 : ℕ∞)) (fun p : E2 × E2 ↦ G (p.1 + p.2)) := by
    rw [top_add]; exact hG.comp (contDiff_fst.add contDiff_snd)
  have hB_smooth : ContDiff ℝ ∞ B :=
    TauCeti.contDiff_hessianAverage_param (n := (⊤ : ℕ∞)) hGg (0 : E2)
  have hslice_c2 (z : E2) : ContDiff ℝ 2 (fun y ↦ G (z + y)) :=
    (hG.comp (contDiff_const.add contDiff_id)).of_le (by simp)
  have hB_symm (p : E2 × E2) (w w' : E2) : B p w w' = B p w' w :=
    TauCeti.hessianAverage_symm (hslice_c2 p.1) 0 p.2 w w'
  have hB_zero (z v w : E2) : B (z, 0) v w = ⟪fderiv ℝ (gradient G) z v, w⟫_ℝ := by
    dsimp only [B]; rw [TauCeti.hessianAverage_zero]
    have hfd1 : fderiv ℝ (fun y : E2 ↦ G (z + y)) = fun y ↦ fderiv ℝ G (z + y) :=
      funext fun y ↦ fderiv_comp_add_left (f := G) (x := y) z
    rw [hfd1, fderiv_comp_add_left (x := (0 : E2)) z, add_zero,
      fderiv_fderiv_eq_inner_fderiv_gradient]
  let B₀ : E2 ≃L[ℝ] (E2 →L[ℝ] ℝ) :=
    (((fderiv ℝ (gradient G) 0 : E2 →ₗ[ℝ] E2).equivOfDetNeZero hdet0).toContinuousLinearEquiv).trans
      (InnerProductSpace.toDual ℝ E2).toContinuousLinearEquiv
  have hB₀ : (B₀ : E2 →L[ℝ] E2 →L[ℝ] ℝ) = B (0, 0) := by ext v w; rw [hB_zero 0 v w]; rfl
  obtain ⟨R, U_R, hUR_open, h0UR, hR00, hR_smooth, hR_cong⟩ :=
    TauCeti.exists_congruence_of_symmetric_family (n := ∞) (a := ((0 : E2), (0 : E2)))
      hB_smooth hB_symm B₀ hB₀
  let M : E2 × E2 → E2 := fun p ↦ L₀ (R p p.2)
  let F : E2 × E2 → E2 × E2 := fun p ↦ (p.1, M p)
  have hM_smooth : ContDiffOn ℝ ∞ M U_R :=
    (L₀ : E2 →L[ℝ] E2).contDiff.comp_contDiffOn (hR_smooth.clm_apply contDiffOn_snd)
  have hF_smooth : ContDiffOn ℝ ∞ F U_R := contDiffOn_fst.prodMk hM_smooth
  have hB0_inner (v w : E2) : B₀ v w = ⟪L₀ v, L₀ w⟫_ℝ := (hL₀_inner v w).symm
  have hM_norm_sq (z u : E2) (hzu : (z, u) ∈ U_R) :
      G (z + u) - G z - ⟪gradient G z, u⟫_ℝ = ‖M (z, u)‖ ^ 2 / 2 := by
    have htaylor := TauCeti.map_add_eq_add_hessianAverage (hslice_c2 z) 0 u
    have hfd_slice : fderiv ℝ (fun y : E2 ↦ G (z + y)) 0 u = ⟪gradient G z, u⟫_ℝ := by
      have h1 : fderiv ℝ (fun y : E2 ↦ G (z + y)) 0 = fderiv ℝ G z := by
        simpa using fderiv_comp_add_left (f := G) (x := (0 : E2)) z
      rw [h1, ((hG.differentiable (by simp)) z).hasGradientAt.fderiv_apply]
    simp only [zero_add, add_zero, hfd_slice, smul_eq_mul] at htaylor
    have hcong : B (z, u) u u = ‖M (z, u)‖ ^ 2 := by
      rw [← hR_cong (z, u) hzu u u, hB0_inner, real_inner_self_eq_norm_sq]
    have hB_def : TauCeti.hessianAverage (fun y ↦ G (z + y)) 0 u u u = B (z, u) u u := rfl
    linarith [htaylor, hB_def, hcong]
  let dF0 : (E2 × E2) ≃L[ℝ] (E2 × E2) := (ContinuousLinearEquiv.refl ℝ E2).prodCongr L₀
  have hF_fd00 : HasFDerivAt F (dF0 : (E2 × E2) →L[ℝ] (E2 × E2)) (0, 0) := by
    have hR_at : DifferentiableAt ℝ R (0, 0) :=
      ((hR_smooth (0, 0) h0UR).contDiffAt (hUR_open.mem_nhds h0UR)).differentiableAt (by simp)
    have hRu : HasFDerivAt (fun p : E2 × E2 ↦ R p p.2)
        (ContinuousLinearMap.snd ℝ E2 E2) (0, 0) := by
      refine (hR_at.hasFDerivAt.clm_apply
        (hasFDerivAt_snd (𝕜 := ℝ) (p := ((0 : E2), (0 : E2))))).congr_fderiv ?_
      rw [hR00]; apply ContinuousLinearMap.ext; rintro ⟨_, _⟩; simp
    have hM00 := (L₀ : E2 →L[ℝ] E2).hasFDerivAt.comp (0, 0) hRu
    exact ((hasFDerivAt_fst (𝕜 := ℝ) (p := ((0 : E2), (0 : E2)))).prodMk hM00).congr_fderiv
      (ContinuousLinearMap.ext fun ⟨_, _⟩ ↦ rfl)
  obtain ⟨Θ, hΘ_coe, h0Θ, hΘ_sub, hΘ_symm_smooth⟩ :=
    TauCeti.ContDiffOn.exists_openPartialHomeomorph hF_smooth hUR_open h0UR (by simp)
      hF_fd00.fderiv.symm
  have hF00 : F (0, 0) = (0, 0) := by simp [F, M]
  have h0Θ_tgt : ((0 : E2), (0 : E2)) ∈ Θ.target := by simpa [hΘ_coe, hF00] using Θ.map_source h0Θ
  let N : E2 × E2 → E2 := fun q ↦ (Θ.symm q).2
  have hΘ_symm_eq (q : E2 × E2) (hq : q ∈ Θ.target) : Θ.symm q = (q.1, N q) := by
    refine Prod.ext ?_ rfl
    have hr := congrArg Prod.fst (Θ.right_inv hq); rwa [hΘ_coe] at hr
  have hN_smooth_tgt : ContDiffOn ℝ ∞ N Θ.target := hΘ_symm_smooth.snd
  let inr_clm : (E2 × E2 →L[ℝ] E2) →L[ℝ] (E2 →L[ℝ] E2) :=
    (ContinuousLinearMap.compL ℝ E2 (E2 × E2) E2).flip (ContinuousLinearMap.inr ℝ E2 E2)
  let dN : E2 × E2 → E2 →L[ℝ] E2 := fun q ↦ inr_clm (fderiv ℝ N q)
  have hdN_eq (q : E2 × E2) (hq : q ∈ Θ.target) : fderiv ℝ (fun w ↦ N (q.1, w)) q.2 = dN q := by
    have hNq := ((hN_smooth_tgt q hq).contDiffAt
      (Θ.open_target.mem_nhds hq)).differentiableAt (by simp)
    have hinr : HasFDerivAt (fun w : E2 ↦ (q.1, w)) (ContinuousLinearMap.inr ℝ E2 E2) q.2 :=
      ((hasFDerivAt_const (𝕜 := ℝ) q.1 q.2).prodMk (hasFDerivAt_id (𝕜 := ℝ) q.2)).congr_fderiv
        (by apply ContinuousLinearMap.ext; intro w; simp)
    exact (HasFDerivAt.comp (g := N) (f := fun w : E2 ↦ (q.1, w)) q.2 hNq.hasFDerivAt hinr).fderiv
  have hN00_det_pos : 0 < (fderiv ℝ (fun w ↦ N (0, w)) 0).det := by
    have hsymm0 : Θ.symm (0, 0) = (0, 0) := by simpa [hΘ_coe, hF00] using Θ.left_inv h0Θ
    have hΘ_diff : DifferentiableAt ℝ Θ.symm (0, 0) :=
      ((hΘ_symm_smooth (0, 0) h0Θ_tgt).contDiffAt
        (Θ.open_target.mem_nhds h0Θ_tgt)).differentiableAt (by simp)
    have hcomp_id : (Θ ∘ Θ.symm) =ᶠ[𝓝 (0, 0)] id :=
      eventually_of_mem (Θ.open_target.mem_nhds h0Θ_tgt) fun q hq ↦ Θ.right_inv hq
    have hΘ_fd0 : HasFDerivAt Θ (dF0 : (E2 × E2) →L[ℝ] (E2 × E2)) (Θ.symm (0, 0)) := by
      rw [hΘ_coe, hsymm0]; exact hF_fd00
    have hfd_comp := (hΘ_fd0.comp (0, 0) hΘ_diff.hasFDerivAt).fderiv
    rw [hcomp_id.fderiv_eq, fderiv_id] at hfd_comp
    have hLN_id : (L₀ : E2 →L[ℝ] E2).comp (fderiv ℝ (fun w ↦ N (0, w)) 0) =
        ContinuousLinearMap.id ℝ E2 := by
      rw [hdN_eq (0, 0) h0Θ_tgt]
      have hsnd : fderiv ℝ N (0, 0) =
          (ContinuousLinearMap.snd ℝ E2 E2).comp (fderiv ℝ Θ.symm (0, 0)) :=
        hΘ_diff.hasFDerivAt.snd.fderiv
      apply ContinuousLinearMap.ext; intro w
      change L₀ ((fderiv ℝ N (0, 0)) (0, w)) = w; rw [hsnd]
      simpa [dF0] using (congrArg (fun T : E2 × E2 →L[ℝ] E2 × E2 ↦ (T (0, w)).2) hfd_comp).symm
    have hdet_mul : L₀.toLinearMap.det * (fderiv ℝ (fun w ↦ N (0, w)) 0).det = 1 := by
      simpa [ContinuousLinearMap.det, LinearMap.det_comp] using
        congrArg ContinuousLinearMap.det hLN_id
    exact pos_of_mul_pos_right (by linarith) hL₀_det_pos.le
  have hdN_cont : ContinuousOn (fun q ↦ (dN q).det) Θ.target :=
    (ContinuousLinearMap.contDiff_det (r := 0)).continuous.comp_continuousOn
      (inr_clm.continuous.comp_continuousOn
        (hN_smooth_tgt.continuousOn_fderiv_of_isOpen Θ.open_target (by simp)))
  let W_tgt : Set (E2 × E2) := {q ∈ Θ.target | 0 < (dN q).det}
  have hW_tgt_open : IsOpen W_tgt := hdN_cont.isOpen_inter_preimage Θ.open_target isOpen_Ioi
  have h0W_tgt : ((0 : E2), (0 : E2)) ∈ W_tgt := ⟨h0Θ_tgt, by rwa [← hdN_eq (0, 0) h0Θ_tgt]⟩
  refine ⟨M, N, Θ.source, W_tgt, Θ.open_source, h0Θ, hW_tgt_open, h0W_tgt,
    by simp [M], hM_smooth.mono hΘ_sub, hN_smooth_tgt.mono (fun _ hp ↦ hp.1),
    fun z u hzu ↦ hM_norm_sq z u (hΘ_sub hzu),
    fun z u hzu ↦ by simpa [N, hΘ_coe, F] using congrArg Prod.snd (Θ.left_inv hzu),
    fun z w hzw ↦ ?_,
    fun z w hzw ↦ by rw [hdN_eq (z, w) hzw.1]; exact hzw.2,
    fun z hz0 ↦ ⟨R (z, 0), ?_, ?_⟩⟩
  · have hr := congrArg Prod.snd (Θ.right_inv hzw.1)
    rwa [hΘ_coe, hΘ_symm_eq (z, w) hzw.1] at hr
  · have hz0_UR := hΘ_sub hz0
    have hRz_diff : DifferentiableAt ℝ (fun u : E2 ↦ R (z, u)) 0 :=
      (((hR_smooth (z, 0) hz0_UR).contDiffAt
        (hUR_open.mem_nhds hz0_UR)).differentiableAt (by simp)).comp 0
        ((differentiableAt_const z).prodMk differentiableAt_id)
    have hRu0 : HasFDerivAt (fun u : E2 ↦ R (z, u) u) (R (z, 0)) 0 :=
      (hRz_diff.hasFDerivAt.clm_apply (hasFDerivAt_id (𝕜 := ℝ) (0 : E2))).congr_fderiv
        (by apply ContinuousLinearMap.ext; intro v; simp)
    exact (L₀ : E2 →L[ℝ] E2).hasFDerivAt.comp 0 hRu0
  · intro v w; rw [← hB0_inner, hR_cong (z, 0) (hΘ_sub hz0) v w, hB_zero z v w]

private theorem exists_parametric_euclid_morse_chart
    {r₀ c₀ : ℝ} (hr₀ : 0 < r₀) (hc₀ : 0 < c₀)
    {ψ : E2 → ℝ} (hψ : ContDiffOn ℝ ∞ ψ (ball 0 r₀))
    (hHess : ∀ v : E2, c₀ * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (gradient ψ) 0 v, v⟫_ℝ) :
    ∃ (η δ_z R₁ ρ : ℝ) (G : E2 → ℝ) (M N : E2 × E2 → E2),
      η ∈ Ioo (0 : ℝ) r₀ ∧ 0 < δ_z ∧ 0 < R₁ ∧ 0 < ρ ∧ η ≤ δ_z ∧
      ContDiff ℝ ∞ G ∧ (∀ x ∈ ball (0 : E2) (2 * η + 2 * ρ), G x = ψ x) ∧
      InjOn (gradient ψ) (ball 0 η) ∧ IsOpen ((gradient ψ) '' ball 0 η) ∧
      (∀ z ∈ ball (0 : E2) (2 * η), 0 < (fderiv ℝ (gradient ψ) z).toLinearMap.det) ∧
      (∀ z₁ ∈ ball (0 : E2) (2 * η), ∀ z₂ ∈ ball (0 : E2) (2 * η),
        (c₀ / 2) * ‖z₂ - z₁‖ ≤ ‖gradient ψ z₂ - gradient ψ z₁‖) ∧
      ContDiffOn ℝ ∞ N (ball 0 (2 * δ_z) ×ˢ ball 0 (2 * R₁)) ∧
      (∀ z ∈ closedBall (0 : E2) η, N (z, 0) = 0) ∧
      (∀ z ∈ ball (0 : E2) (2 * δ_z), ∀ w ∈ ball (0 : E2) (2 * R₁),
        0 < (fderiv ℝ (fun w' ↦ N (z, w')) w).det) ∧
      (∀ z ∈ closedBall (0 : E2) η,
        (fderiv ℝ (fun w ↦ N (z, w)) 0).det =
          (Real.sqrt (fderiv ℝ (gradient ψ) z).toLinearMap.det)⁻¹) ∧
      (∀ z ∈ closedBall (0 : E2) η, InjOn (fun w ↦ N (z, w)) (ball 0 R₁)) ∧
      (∀ z ∈ closedBall (0 : E2) η, ∀ w ∈ ball (0 : E2) R₁, M (z, N (z, w)) = w) ∧
      (∀ z ∈ closedBall (0 : E2) η, ∀ u ∈ closedBall (0 : E2) (2 * ρ),
        ‖M (z, u)‖ < R₁ / 2 ∧ N (z, M (z, u)) = u) ∧
      (∀ z ∈ closedBall (0 : E2) η, ∀ u ∈ closedBall (0 : E2) (2 * ρ),
        ψ (z + u) - ψ z - ⟪gradient ψ z, u⟫_ℝ = ‖M (z, u)‖ ^ 2 / 2) := by
  obtain ⟨G, L₀, r_conv, hr_conv_pos, hr_conv_lt, hG, hG_val, hG_grad, hG_hess,
    hL₀_det_pos, hL₀_inner, hG_coer⟩ := exists_global_convex_extension hr₀ hc₀ hψ hHess
  obtain ⟨hG_det_pos, hG_mono, _⟩ :=
    det_pos_and_monotone_of_hessian_coercive hG (half_pos hc₀) hG_coer
  obtain ⟨M, N, U_src, W_tgt, hUsrc_open, h0Usrc, hWtgt_open, h0Wtgt, hM00,
    hM_smooth, hN_smooth_W, hM_norm_sq, hNM_src, hMN_tgt, hN_det_W, hM_fd0⟩ :=
    exists_local_morse_ift_pair hG hL₀_det_pos hL₀_inner
      (hG_det_pos 0 (mem_ball_self hr_conv_pos)).ne'
  obtain ⟨r_tgt, hr_tgt_pos, hr_tgt_sub⟩ :=
    Metric.nhds_basis_ball.mem_iff.mp (hWtgt_open.mem_nhds h0Wtgt)
  let δ_z : ℝ := r_tgt / 4
  let R₁ : ℝ := r_tgt / 4
  have hδ_z_pos : 0 < δ_z := by positivity
  have hR₁_pos : 0 < R₁ := by positivity
  have hprod_W_tgt : ball (0 : E2) (2 * δ_z) ×ˢ ball (0 : E2) (2 * R₁) ⊆ W_tgt := by
    rintro ⟨z, w⟩ ⟨hz, hw⟩; apply hr_tgt_sub; rw [mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨(mem_ball.mp hz).trans_le (by dsimp [δ_z]; linarith),
      (mem_ball.mp hw).trans_le (by dsimp [R₁]; linarith)⟩
  have hM_cont00 : ContinuousAt M (0, 0) :=
    (hM_smooth (0, 0) h0Usrc).contDiffAt (hUsrc_open.mem_nhds h0Usrc) |>.continuousAt
  have hM0_ball : M (0, 0) ∈ ball (0 : E2) (R₁ / 2) := by
    rw [hM00]; exact mem_ball_self (half_pos hR₁_pos)
  obtain ⟨δ_u, hδ_u_pos, hδ_u_sub⟩ := Metric.nhds_basis_ball.mem_iff.mp
    (Filter.inter_mem (hUsrc_open.mem_nhds h0Usrc)
      (hM_cont00.preimage_mem_nhds (isOpen_ball.mem_nhds hM0_ball)))
  let η : ℝ := min (min (r_conv / 4) δ_z) (δ_u / 2)
  let ρ : ℝ := min (r_conv / 8) (δ_u / 4)
  have hη_pos : 0 < η := lt_min (lt_min (by positivity) hδ_z_pos) (by positivity)
  have hρ_pos : 0 < ρ := lt_min (by positivity) (by positivity)
  have hη_le_rc4 : η ≤ r_conv / 4 := (min_le_left _ _).trans (min_le_left _ _)
  have hη_le_δz : η ≤ δ_z := (min_le_left _ _).trans (min_le_right _ _)
  have hη_le_δu2 : η ≤ δ_u / 2 := min_le_right _ _
  have hρ_le_rc8 : ρ ≤ r_conv / 8 := min_le_left _ _
  have hρ_le_δu4 : ρ ≤ δ_u / 4 := min_le_right _ _
  have hη_lt_r0 : η < r₀ := by linarith [hr_conv_lt]
  have hball_sub_rc : ball (0 : E2) (2 * η + 2 * ρ) ⊆ ball (0 : E2) r_conv :=
    ball_subset_ball (by linarith)
  have h2η_sub_rc : ball (0 : E2) (2 * η) ⊆ ball (0 : E2) r_conv := ball_subset_ball (by linarith)
  have h2η_sub_half : ball (0 : E2) (2 * η) ⊆ ball (0 : E2) (r₀ / 2) :=
    h2η_sub_rc.trans (ball_subset_ball hr_conv_lt.le)
  have hψ_mono (z₁ : E2) (hz₁ : z₁ ∈ ball (0 : E2) (2 * η))
      (z₂ : E2) (hz₂ : z₂ ∈ ball (0 : E2) (2 * η)) :
      (c₀ / 2) * ‖z₂ - z₁‖ ≤ ‖gradient ψ z₂ - gradient ψ z₁‖ := by
    rw [← hG_grad z₁ (h2η_sub_half hz₁), ← hG_grad z₂ (h2η_sub_half hz₂)]
    exact hG_mono z₁ (h2η_sub_rc hz₁) z₂ (h2η_sub_rc hz₂)
  have hψ_inj : InjOn (gradient ψ) (ball 0 η) := fun z₁ hz₁ z₂ hz₂ heq ↦ by
    have hsub : ball (0 : E2) η ⊆ ball (0 : E2) (2 * η) := ball_subset_ball (by linarith)
    have hle := hψ_mono z₁ (hsub hz₁) z₂ (hsub hz₂)
    rw [heq, sub_self, norm_zero] at hle
    exact (sub_eq_zero.mp
      (norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right hle (half_pos hc₀)))).symm
  have hψ_open : IsOpen ((gradient ψ) '' ball 0 η) := by
    rw [image_congr fun z hz ↦
      (hG_grad z (h2η_sub_half (ball_subset_ball (by linarith) hz))).symm]
    exact (det_pos_and_monotone_of_hessian_coercive hG (half_pos hc₀)
      (fun z hz ↦ hG_coer z (ball_subset_ball (by linarith) hz))).2.2
  have hψ_det_pos (z : E2) (hz : z ∈ ball (0 : E2) (2 * η)) :
      0 < (fderiv ℝ (gradient ψ) z).toLinearMap.det := by
    rw [← hG_hess z (h2η_sub_half hz)]; exact hG_det_pos z (h2η_sub_rc hz)
  have hzu_src (z : E2) (hz : z ∈ closedBall (0 : E2) η)
      (u : E2) (hu : u ∈ closedBall (0 : E2) (2 * ρ)) :
      (z, u) ∈ U_src ∧ ‖M (z, u)‖ < R₁ / 2 := by
    have hp : ((z, u) : E2 × E2) ∈ ball (0, 0) δ_u := by
      rw [mem_ball, Prod.dist_eq, max_lt_iff]
      exact ⟨lt_of_le_of_lt (mem_closedBall.mp hz) (by linarith),
        lt_of_le_of_lt (mem_closedBall.mp hu) (by linarith)⟩
    exact ⟨(hδ_u_sub hp).1, mem_ball_zero_iff.mp (hδ_u_sub hp).2⟩
  have hM_z0 (z : E2) (hz : z ∈ closedBall (0 : E2) η) : M (z, 0) = 0 := by
    have h0 := hM_norm_sq z 0 (hzu_src z hz 0 (mem_closedBall_self (by positivity))).1
    simp only [add_zero, sub_self, inner_zero_right] at h0
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))
  have hN_zero (z : E2) (hz : z ∈ closedBall (0 : E2) η) : N (z, 0) = 0 := by
    have h := hNM_src z 0 (hzu_src z hz 0 (mem_closedBall_self (by positivity))).1
    rwa [hM_z0 z hz] at h
  have hN_det_pos (z : E2) (hz : z ∈ ball (0 : E2) (2 * δ_z))
      (w : E2) (hw : w ∈ ball (0 : E2) (2 * R₁)) :
      0 < (fderiv ℝ (fun w' ↦ N (z, w')) w).det := hN_det_W z w (hprod_W_tgt ⟨hz, hw⟩)
  have hMN_right (z : E2) (hz : z ∈ closedBall (0 : E2) η) (w : E2) (hw : w ∈ ball (0 : E2) R₁) :
      M (z, N (z, w)) = w :=
    hMN_tgt z w (hprod_W_tgt ⟨closedBall_subset_ball (by linarith) hz,
      ball_subset_ball (by linarith) hw⟩)
  have hN_inj (z : E2) (hz : z ∈ closedBall (0 : E2) η) :
      InjOn (fun w ↦ N (z, w)) (ball 0 R₁) := fun w₁ hw₁ w₂ hw₂ heq ↦ by
    have h1 := hMN_right z hz w₁ hw₁; dsimp only at heq; rw [heq] at h1
    exact h1.symm.trans (hMN_right z hz w₂ hw₂)
  have hMN_left (z : E2) (hz : z ∈ closedBall (0 : E2) η)
      (u : E2) (hu : u ∈ closedBall (0 : E2) (2 * ρ)) :
      ‖M (z, u)‖ < R₁ / 2 ∧ N (z, M (z, u)) = u := by
    obtain ⟨hsrc, hM_lt⟩ := hzu_src z hz u hu; exact ⟨hM_lt, hNM_src z u hsrc⟩
  have hN_smooth : ContDiffOn ℝ ∞ N (ball 0 (2 * δ_z) ×ˢ ball 0 (2 * R₁)) :=
    hN_smooth_W.mono hprod_W_tgt
  have hN_det_zero (z : E2) (hz : z ∈ closedBall (0 : E2) η) :
      (fderiv ℝ (fun w ↦ N (z, w)) 0).det =
        (Real.sqrt (fderiv ℝ (gradient ψ) z).toLinearMap.det)⁻¹ := by
    have hz_2η : z ∈ ball (0 : E2) (2 * η) := closedBall_subset_ball (by linarith) hz
    obtain ⟨Rz, hMu0, hRz_inner⟩ :=
      hM_fd0 z (hzu_src z hz 0 (mem_closedBall_self (by positivity))).1
    have hz0_box : (z, (0 : E2)) ∈ ball (0 : E2) (2 * δ_z) ×ˢ ball (0 : E2) (2 * R₁) :=
      ⟨closedBall_subset_ball (by linarith) hz, mem_ball_self (by positivity)⟩
    have hNw0_diff : DifferentiableAt ℝ (fun w : E2 ↦ N (z, w)) 0 :=
      (((hN_smooth (z, 0) hz0_box).contDiffAt
        ((isOpen_ball.prod isOpen_ball).mem_nhds hz0_box)).differentiableAt (by simp)).comp 0
        ((differentiableAt_const z).prodMk differentiableAt_id)
    have hMN_ev : (fun w : E2 ↦ M (z, N (z, w))) =ᶠ[𝓝 0] id :=
      eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self hR₁_pos)) (hMN_right z hz)
    have hMu0' : HasFDerivAt (fun u ↦ M (z, u)) ((L₀ : E2 →L[ℝ] E2).comp Rz) (N (z, 0)) := by
      rw [hN_zero z hz]; exact hMu0
    have hcomp_fd := (hMu0'.comp 0 hNw0_diff.hasFDerivAt).fderiv
    change fderiv ℝ (fun w ↦ M (z, N (z, w))) 0 = _ at hcomp_fd
    rw [hMN_ev.fderiv_eq, fderiv_id] at hcomp_fd
    let Tz : E2 →ₗ[ℝ] E2 := ((L₀ : E2 →L[ℝ] E2).comp Rz).toLinearMap
    let Hz : E2 →ₗ[ℝ] E2 := (fderiv ℝ (gradient ψ) z).toLinearMap
    have hTz_sq : Tz.det ^ 2 = Hz.det := det_sq_eq_of_inner_map_eq fun v w ↦ by
      change ⟪L₀ (Rz v), L₀ (Rz w)⟫_ℝ = ⟪fderiv ℝ (gradient ψ) z v, w⟫_ℝ
      rw [hRz_inner v w, hG_hess z (h2η_sub_half hz_2η)]
    have hdet_mul : Tz.det * (fderiv ℝ (fun w ↦ N (z, w)) 0).det = 1 := by
      simpa [Tz, ContinuousLinearMap.det, LinearMap.det_comp] using
        (congrArg ContinuousLinearMap.det hcomp_fd).symm
    have hTz_pos : 0 < Tz.det :=
      pos_of_mul_pos_left (by linarith) (hN_det_pos z hz0_box.1 0 hz0_box.2).le
    have hTz_sqrt : Tz.det = Real.sqrt Hz.det :=
      ((Real.sqrt_eq_iff_eq_sq (hψ_det_pos z hz_2η).le hTz_pos.le).mpr hTz_sq.symm).symm
    rw [hTz_sqrt] at hdet_mul; exact eq_inv_of_mul_eq_one_right hdet_mul
  have hphase_eq (z : E2) (hz : z ∈ closedBall (0 : E2) η)
      (u : E2) (hu : u ∈ closedBall (0 : E2) (2 * ρ)) :
      ψ (z + u) - ψ z - ⟪gradient ψ z, u⟫_ℝ = ‖M (z, u)‖ ^ 2 / 2 := by
    have hz_half := h2η_sub_half (closedBall_subset_ball (by linarith) hz)
    have hzu_half : z + u ∈ ball (0 : E2) (r₀ / 2) :=
      (hball_sub_rc.trans (ball_subset_ball hr_conv_lt.le)) <| mem_ball_zero_iff.mpr <| by
        have := mem_closedBall_zero_iff.mp hz; have := mem_closedBall_zero_iff.mp hu
        linarith [norm_add_le z u]
    rw [← hG_val (z + u) hzu_half, ← hG_val z hz_half, ← hG_grad z hz_half]
    exact hM_norm_sq z u (hzu_src z hz u hu).1
  exact ⟨η, δ_z, R₁, ρ, G, M, N, ⟨hη_pos, hη_lt_r0⟩, hδ_z_pos, hR₁_pos, hρ_pos, hη_le_δz,
    hG, fun x hx ↦ hG_val x ((hball_sub_rc.trans (ball_subset_ball hr_conv_lt.le)) hx),
    hψ_inj, hψ_open, hψ_det_pos, hψ_mono, hN_smooth, hN_zero, hN_det_pos, hN_det_zero,
    hN_inj, hMN_right, hMN_left, hphase_eq⟩

/-! ### Non-stationary $O(\lambda^{-2})$ bound and definite 2D quadratic bridge -/

private lemma norm_oscillatory_le_div_sq_of_tsupport_grad_lb
    {U : Set E2} (hU : IsOpen U) {R B c_lb A : ℝ}
    (hRU : closedBall (0 : E2) R ⊆ U) (hB : 1 ≤ B) (hc : 0 < c_lb) (hA : 0 ≤ A)
    {Φ : E2 → ℝ} {u : E2 → ℂ}
    (hΦ : ContDiffOn ℝ (3 : ℕ) Φ U)
    (hΦ_jet : ∀ j, 1 ≤ j → j ≤ 3 → ∀ y ∈ U, ‖iteratedFDeriv ℝ j Φ y‖ ≤ B)
    (hu : ContDiff ℝ (2 : ℕ) u) (hu_supp : tsupport u ⊆ closedBall (0 : E2) R)
    (hu_jet : ∀ j ≤ 2, ∀ y, ‖iteratedFDeriv ℝ j u y‖ ≤ A)
    (hgrad_lb : ∀ y ∈ tsupport u, c_lb ≤ ‖gradient Φ y‖)
    {w : ℝ} (hw : w ≠ 0) :
    ‖Microlocal.oscillatoryPhaseIntegral Φ u w‖ ≤
      (Microlocal.phaseOpIterConst 2 B 2 0 * (A * (max B c_lb) ^ 2) * c_lb ^ (-4 : ℤ) *
        volume.real (closedBall (0 : E2) R)) / w ^ 2 := by
  have hfin2 : Module.finrank ℝ E2 = 2 := finrank_euclideanSpace_fin
  have hgn : ContDiffOn ℝ 0 (gradient Φ) U := fun z hz ↦
    ((hΦ.contDiffAt (hU.mem_nhds hz)).gradient_right (by norm_cast)).contDiffWithinAt
  let W : Set E2 := U ∩ (gradient Φ) ⁻¹' {0}ᶜ
  have hW_open : IsOpen W := hgn.continuousOn.isOpen_inter_preimage hU isOpen_ne
  have hsuppW : tsupport u ⊆ W := fun y hy ↦
    ⟨hRU (hu_supp hy), norm_ne_zero_iff.mp (ne_of_gt (hc.trans_le (hgrad_lb y hy)))⟩
  have hgradW : ∀ z ∈ W, gradient Φ z ≠ 0 := fun _ hz ↦ hz.2
  have hK : IsCompact (closedBall (0 : E2) R) := isCompact_closedBall 0 R
  have hcpt := HasCompactSupport.of_support_subset_isCompact hK ((subset_tsupport u).trans hu_supp)
  have hibp := Microlocal.abs_pow_mul_norm_oscillatoryPhaseIntegral_le_nat hW_open hgradW hcpt
    hsuppW 2 (hΦ.mono inter_subset_left) hu hw
  let B₁ : ℝ := max B c_lb
  have hB₁_ge1 : 1 ≤ B₁ := hB.trans (le_max_left B c_lb)
  have hiter := Microlocal.norm_iterate_nonstationaryPhaseOp_le (ρ := fun _ ↦ c_lb) hU hW_open
    inter_subset_left hgradW hsuppW (fun _ _ ↦ hc) hgrad_lb
    (by positivity : 0 ≤ A * B₁ ^ 2) 2 0 0 (by simpa using hΦ) (by simpa using hu)
    (fun j hj1 hj2 y hy ↦ hΦ_jet j hj1 (by omega) y hy) fun z _ j hj ↦ by
      have hpow : 1 ≤ B₁ ^ 2 * c_lb ^ (-(j : ℤ)) := by
        rw [zpow_neg, zpow_natCast, ← div_eq_mul_inv, one_le_div (pow_pos hc j)]
        exact (pow_le_pow_left₀ hc.le (le_max_right B c_lb) j).trans (pow_le_pow_right₀ hB₁_ge1 hj)
      simpa [mul_assoc] using (hu_jet j hj z).trans (le_mul_of_one_le_right hA hpow)
  let M_pt : ℝ := Microlocal.phaseOpIterConst 2 B 2 0 * (A * B₁ ^ 2) * c_lb ^ (-4 : ℤ)
  have hCop0 := Microlocal.phaseOpIterConst_nonneg 2 B 2 0
  have hM_pt0 : 0 ≤ M_pt := by dsimp [M_pt]; positivity
  have hL2_cont : Continuous ((Microlocal.nonstationaryPhaseOp Φ)^[2] u) :=
    (Microlocal.contDiff_iterate_nonstationaryPhaseOp_nat hW_open hgradW hsuppW 2 0
      (by simpa using hΦ.mono inter_subset_left) (by simpa using hu)).continuous
  have hL2_supp : tsupport ((Microlocal.nonstationaryPhaseOp Φ)^[2] u) ⊆ closedBall (0 : E2) R :=
    (Microlocal.tsupport_iterate_nonstationaryPhaseOp_subset Φ u 2).trans hu_supp
  have hL2_cpt := HasCompactSupport.of_support_subset_isCompact hK
    ((subset_tsupport _).trans hL2_supp)
  have hind_int : Integrable ((closedBall (0 : E2) R).indicator fun _ ↦ M_pt) :=
    (integrable_indicator_iff hK.measurableSet).mpr (integrableOn_const hK.measure_lt_top.ne)
  have hint_le : ∫ y, ‖((Microlocal.nonstationaryPhaseOp Φ)^[2] u) y‖ ≤
      M_pt * volume.real (closedBall (0 : E2) R) := by
    calc ∫ y, ‖((Microlocal.nonstationaryPhaseOp Φ)^[2] u) y‖
        ≤ ∫ y, (closedBall (0 : E2) R).indicator (fun _ ↦ M_pt) y :=
          integral_mono (hL2_cont.norm.integrable_of_hasCompactSupport hL2_cpt.norm) hind_int
            fun y ↦ by
              by_cases hy : y ∈ tsupport ((Microlocal.nonstationaryPhaseOp Φ)^[2] u)
              · rw [indicator_of_mem (hL2_supp hy)]
                have hyu := (Microlocal.tsupport_iterate_nonstationaryPhaseOp_subset Φ u 2) hy
                simpa [hfin2, norm_iteratedFDeriv_zero, M_pt] using hiter y hyu
              · rw [image_eq_zero_of_notMem_tsupport hy, norm_zero]
                exact indicator_apply_nonneg fun _ ↦ hM_pt0
      _ = M_pt * volume.real (closedBall (0 : E2) R) := by
          rw [integral_indicator hK.measurableSet, setIntegral_const, smul_eq_mul, mul_comm]
  rw [sq_abs] at hibp; rw [le_div_iff₀ (sq_pos_of_ne_zero hw), mul_comm]
  exact hibp.trans hint_le

private theorem exists_norm_definite_quadratic_integral_sub_leading_le_inv_sq
    {R₁ : ℝ} (hR₁ : 0 < R₁) :
    ∃ C > 0, ∀ {b : E2 → ℂ} {A : ℝ},
      0 ≤ A → ContDiff ℝ (5 : ℕ) b → tsupport b ⊆ closedBall (0 : E2) R₁ →
      (∀ k ≤ 5, ∀ w, ‖iteratedFDeriv ℝ k b w‖ ≤ A) →
      ∀ (σ : ℝ), (σ = 1 ∨ σ = -1) → ∀ {lam : ℝ}, 0 < lam →
        ‖(∫ w : E2, Complex.exp (Complex.I * ((σ * lam * (‖w‖ ^ 2 / 2) : ℝ) : ℂ)) * b w) -
          ((2 * Real.pi * Complex.I * (σ : ℂ)) / (lam : ℂ)) * b 0‖ ≤ C * A / lam ^ 2 := by
  obtain ⟨Cp, hCp_pos, hCp⟩ :=
    exists_norm_splitQuadraticIntegral_sub_leading_le_inv_sq E0 E2 (by simp) hR₁
  obtain ⟨Cn, _, hCn⟩ :=
    exists_norm_splitQuadraticIntegral_sub_leading_le_inv_sq E2 E0 (by simp) hR₁
  let ePos : E2 ≃ₗᵢ[ℝ] WithLp 2 (E0 × E2) :=
    { toFun := fun w ↦ WithLp.toLp 2 (0, w), invFun := fun p ↦ p.ofLp.2, left_inv := fun _ ↦ rfl
      right_inv := fun p ↦ WithLp.ofLp_injective 2 <| Prod.ext (Subsingleton.elim _ _) rfl
      map_add' := fun _ _ ↦ WithLp.ofLp_injective 2 <| Prod.ext (by simp) rfl
      map_smul' := fun _ _ ↦ WithLp.ofLp_injective 2 <| Prod.ext (by simp) rfl
      norm_map' := fun _ ↦ by
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2]; simp }
  let eNeg : E2 ≃ₗᵢ[ℝ] WithLp 2 (E2 × E0) :=
    { toFun := fun w ↦ WithLp.toLp 2 (w, 0), invFun := fun p ↦ p.ofLp.1, left_inv := fun _ ↦ rfl
      right_inv := fun p ↦ WithLp.ofLp_injective 2 <| Prod.ext rfl (Subsingleton.elim _ _)
      map_add' := fun _ _ ↦ WithLp.ofLp_injective 2 <| Prod.ext rfl (by simp)
      map_smul' := fun _ _ ↦ WithLp.ofLp_injective 2 <| Prod.ext rfl (by simp)
      norm_map' := fun _ ↦ by
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2]; simp }
  have hexp_pos : Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = Complex.I := by
    rw [mul_comm, Complex.exp_mul_I, ← ofReal_cos, ← ofReal_sin,
      Real.cos_pi_div_two, Real.sin_pi_div_two]; simp
  have hexp_neg : Complex.exp (Complex.I * (-(Real.pi / 2) : ℝ)) = -Complex.I := by
    rw [ofReal_neg, mul_neg, Complex.exp_neg, hexp_pos, inv_I]
  refine ⟨max Cp Cn, lt_max_of_lt_left hCp_pos, fun {b A} hA hb hb_supp hb_jet σ hσ {lam} hlam ↦ ?_⟩
  rcases hσ with rfl | rfl
  · let fP : WithLp 2 (E0 × E2) → ℂ := b ∘ ePos.symm
    have hfP_supp : tsupport fP ⊆ closedBall 0 R₁ := closure_minimal
      (fun p hp ↦ by simpa [mem_closedBall_zero_iff] using hb_supp (subset_tsupport b hp))
      isClosed_closedBall
    have hfP_jet (k : ℕ) (hk : k ≤ 5) (p) : ‖iteratedFDeriv ℝ k fP p‖ ≤ A := by
      rw [ePos.symm.norm_iteratedFDeriv_comp_right]; exact hb_jet k hk (ePos.symm p)
    have hint_eq : Microlocal.splitQuadraticIntegral fP lam =
        ∫ w : E2, Complex.exp (Complex.I * ((1 * lam * (‖w‖ ^ 2 / 2) : ℝ) : ℂ)) * b w := by
      rw [Microlocal.splitQuadraticIntegral_def,
        ← ePos.measurePreserving.integral_comp ePos.toHomeomorph.measurableEmbedding]
      refine integral_congr_ae (ae_of_all _ fun w ↦ ?_); dsimp only
      rw [show fP (ePos w) = b w by simp [fP], Microlocal.splitQuadraticPhase_def]; simp [ePos]
    have hdim_d : (Real.pi * ((Module.finrank ℝ E2 : ℝ) - (Module.finrank ℝ E0 : ℝ)) / 4 : ℝ) =
        Real.pi / 2 := by simp; ring
    have hbd := hCp (f := fP) hA (hb.comp ePos.symm.contDiff) hfP_supp hfP_jet hlam
    rw [hint_eq, show fP 0 = b 0 by simp [fP], hdim_d, hexp_pos,
      show ((2 * Real.pi / lam : ℝ) : ℂ) * Complex.I * b 0 =
        ((2 * Real.pi * Complex.I * ((1 : ℝ) : ℂ)) / (lam : ℂ)) * b 0 by push_cast; ring] at hbd
    exact hbd.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left Cp Cn) hA) (sq_nonneg lam))
  · let fN : WithLp 2 (E2 × E0) → ℂ := b ∘ eNeg.symm
    have hfN_supp : tsupport fN ⊆ closedBall 0 R₁ := closure_minimal
      (fun p hp ↦ by simpa [mem_closedBall_zero_iff] using hb_supp (subset_tsupport b hp))
      isClosed_closedBall
    have hfN_jet (k : ℕ) (hk : k ≤ 5) (p) : ‖iteratedFDeriv ℝ k fN p‖ ≤ A := by
      rw [eNeg.symm.norm_iteratedFDeriv_comp_right]; exact hb_jet k hk (eNeg.symm p)
    have hint_eq : Microlocal.splitQuadraticIntegral fN lam =
        ∫ w : E2, Complex.exp (Complex.I * (((-1 : ℝ) * lam * (‖w‖ ^ 2 / 2) : ℝ) : ℂ)) * b w := by
      rw [Microlocal.splitQuadraticIntegral_def,
        ← eNeg.measurePreserving.integral_comp eNeg.toHomeomorph.measurableEmbedding]
      refine integral_congr_ae (ae_of_all _ fun w ↦ ?_); dsimp only
      have hph :
          lam * Microlocal.splitQuadraticPhase (eNeg w) = (-1 : ℝ) * lam * (‖w‖ ^ 2 / 2) := by
        rw [Microlocal.splitQuadraticPhase_def]; simp [eNeg]; ring
      rw [hph, show fN (eNeg w) = b w by simp [fN]]
    have hdim_d : (Real.pi * ((Module.finrank ℝ E0 : ℝ) - (Module.finrank ℝ E2 : ℝ)) / 4 : ℝ) =
        -(Real.pi / 2) := by simp; ring
    have hbd := hCn (f := fN) hA (hb.comp eNeg.symm.contDiff) hfN_supp hfN_jet hlam
    rw [hint_eq, show fN 0 = b 0 by simp [fN], hdim_d, hexp_neg,
      show ((2 * Real.pi / lam : ℝ) : ℂ) * (-Complex.I) * b 0 =
        ((2 * Real.pi * Complex.I * ((-1 : ℝ) : ℂ)) / (lam : ℂ)) * b 0 by push_cast; ring] at hbd
    exact hbd.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right Cp Cn) hA) (sq_nonneg lam))

/-! ### Main 2D tilted convex Morse stationary-phase theorem -/

private lemma exists_pos_separation_of_compact_subset_open {K U : Set E2}
    (hK : IsCompact K) (hne : K.Nonempty) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ ε > 0, ∀ x ∈ K, ∀ y ∉ U, ε ≤ ‖x - y‖ := by
  choose r hr_pos hr_sub using fun x : K ↦ Metric.isOpen_iff.mp hU x.1 (hKU x.2)
  obtain ⟨t, ht_cov⟩ := hK.elim_finite_subcover (fun x : K ↦ ball x.1 (r x / 2))
    (fun _ ↦ isOpen_ball) (fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self (half_pos (hr_pos _))⟩)
  obtain ⟨x₀, hx₀K⟩ := hne
  obtain ⟨z₀, hz₀_mem, -⟩ := mem_iUnion₂.mp (ht_cov hx₀K)
  have ht_ne : t.Nonempty := ⟨z₀, hz₀_mem⟩
  let ε : ℝ := t.inf' ht_ne fun x ↦ r x / 2
  refine ⟨ε, (Finset.lt_inf'_iff ht_ne).mpr fun x _ ↦ half_pos (hr_pos x), fun x hx y hyU ↦ ?_⟩
  by_contra hlt; push Not at hlt
  obtain ⟨z, hz_mem, hxz⟩ := mem_iUnion₂.mp (ht_cov hx)
  have hε_le : ε ≤ r z / 2 := Finset.inf'_le (fun w ↦ r w / 2) hz_mem
  have hy_ball : y ∈ ball z.1 (r z) := by
    rw [mem_ball, dist_eq_norm] at hxz ⊢
    calc ‖y - z.1‖ = ‖(x - z.1) - (x - y)‖ := by congr 1; abel
      _ ≤ ‖x - z.1‖ + ‖x - y‖ := norm_sub_le _ _
      _ < r z / 2 + r z / 2 := add_lt_add_of_lt_of_le hxz (hlt.le.trans hε_le)
      _ = r z := add_halves _
  exact hyU (hr_sub z hy_ball)

private lemma norm_iteratedFDeriv_slice_snd_le {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {B_fn : E2 × E2 → F} {k : ℕ} (hB : ContDiff ℝ k B_fn) (z w : E2) :
    ‖iteratedFDeriv ℝ k (fun w' : E2 ↦ B_fn (z, w')) w‖ ≤ ‖iteratedFDeriv ℝ k B_fn (z, w)‖ := by
  let inrL : E2 →L[ℝ] E2 × E2 := ContinuousLinearMap.inr ℝ E2 E2
  have hinr_le : ‖inrL‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
    simp [inrL]
  have heq : (fun w' : E2 ↦ B_fn (z, w')) = (fun p : E2 × E2 ↦ B_fn ((z, 0) + p)) ∘ inrL :=
    funext fun _ ↦ by simp [inrL]
  have hshift : ContDiff ℝ k (fun p : E2 × E2 ↦ B_fn ((z, 0) + p)) :=
    hB.comp (contDiff_const.add contDiff_id)
  rw [heq]
  calc ‖iteratedFDeriv ℝ k ((fun p : E2 × E2 ↦ B_fn ((z, 0) + p)) ∘ inrL) w‖
      ≤ ‖iteratedFDeriv ℝ k (fun p : E2 × E2 ↦ B_fn ((z, 0) + p)) (inrL w)‖ * ‖inrL‖ ^ k :=
        inrL.norm_iteratedFDeriv_comp_right_le hshift w le_rfl
    _ ≤ ‖iteratedFDeriv ℝ k (fun p : E2 × E2 ↦ B_fn ((z, 0) + p)) (inrL w)‖ * 1 :=
        mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) hinr_le) (norm_nonneg _)
    _ = ‖iteratedFDeriv ℝ k B_fn (z, w)‖ := by
        rw [mul_one, iteratedFDeriv_comp_add_left k (z, (0 : E2)) (inrL w)]; simp [inrL]

/-- **Tilted strictly convex two-dimensional Morse stationary phase**: for smooth
$\psi \colon B(0, r_0) \to \mathbb{R}$ with $\langle \nabla^2\psi(0) v, v \rangle \ge c_0 \|v\|^2$,
there exists $\eta \in (0, r_0)$ such that smooth amplitudes supported in $\overline{B}_{\eta/2}(0)$
admit uniform $O(\lambda^{-2})$ stationary and non-stationary oscillatory asymptotics. -/
theorem exists_tilted_convex_phase_oscillatory_asymptotic_2d
    {r₀ c₀ : ℝ} (hr₀ : 0 < r₀) (hc₀ : 0 < c₀)
    {ψ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hψ : ContDiffOn ℝ ∞ ψ (Metric.ball 0 r₀))
    (hHess : ∀ v : EuclideanSpace ℝ (Fin 2),
      c₀ * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (gradient ψ) 0 v, v⟫_ℝ) :
    ∃ η ∈ Set.Ioo (0 : ℝ) r₀,
      Set.InjOn (gradient ψ) (Metric.ball 0 η) ∧
      (∀ z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) η,
        0 < (fderiv ℝ (gradient ψ) z).toLinearMap.det) ∧
      ∀ {a : EuclideanSpace ℝ (Fin 2) → ℂ},
        ContDiff ℝ ∞ a →
        tsupport a ⊆ Metric.closedBall 0 (η / 2) →
        ∃ C > 0, ∀ (μ : EuclideanSpace ℝ (Fin 2)) (σ : ℝ),
          (σ = 1 ∨ σ = -1) →
          ∀ ⦃lam : ℝ⦄, 1 ≤ lam →
            (∀ zStar ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) η,
              gradient ψ zStar = μ →
              ‖(∫ z : EuclideanSpace ℝ (Fin 2),
                  Complex.exp (Complex.I * ((σ * lam * (ψ z - ⟪μ, z⟫_ℝ) : ℝ) : ℂ)) * a z) -
                Complex.exp (Complex.I * ((σ * lam * (ψ zStar - ⟪μ, zStar⟫_ℝ) : ℝ) : ℂ)) *
                  ((2 * Real.pi * Complex.I * (σ : ℂ)) /
                    ((lam : ℂ) *
                      (Real.sqrt (fderiv ℝ (gradient ψ) zStar).toLinearMap.det : ℂ))) *
                  a zStar‖ ≤ C / lam ^ 2) ∧
            (μ ∉ (gradient ψ) '' Metric.ball 0 η →
              ‖∫ z : EuclideanSpace ℝ (Fin 2),
                  Complex.exp (Complex.I * ((σ * lam * (ψ z - ⟪μ, z⟫_ℝ) : ℝ) : ℂ)) * a z‖ ≤
                C / lam ^ 2) := by
  obtain ⟨η, δ_z, R₁, ρ, G, M, N, hη_Ioo, hδ_z, hR₁, hρ, hη_le_δz, hG, hG_eq_ψ,
      hψ_inj, hψ_open, hψ_det_pos, hψ_mono, hN_smooth, hN_zero, hN_det_pos, hN_det_zero,
      hN_inj, hMN_right, hMN_left, hphase_eq⟩ :=
    exists_parametric_euclid_morse_chart hr₀ hc₀ hψ hHess
  have hη_pos : 0 < η := hη_Ioo.1
  refine ⟨η, hη_Ioo, hψ_inj,
    fun z hz ↦ hψ_det_pos z (ball_subset_ball (by linarith) hz), fun {a} ha ha_supp ↦ ?_⟩
  obtain ⟨B_G0, _, hBG_jet⟩ :=
    (hG.contDiffOn (s := ball (0 : E2) (2 * η)).of_le (by simp))
      |>.exists_nonneg_bound_iteratedFDeriv_of_isOpen (n := 3) isOpen_ball
        (isCompact_closedBall (0 : E2) η) (closedBall_subset_ball (by linarith))
  let B_G : ℝ := max 1 B_G0
  have hBG_ge1 : 1 ≤ B_G := le_max_left 1 B_G0
  have hG_jet_η (j : ℕ) (hj : j ≤ 3) (y : E2) (hy : y ∈ ball (0 : E2) η) :
      ‖iteratedFDeriv ℝ j G y‖ ≤ B_G :=
    (hBG_jet j hj y (ball_subset_closedBall hy)).trans (le_max_right 1 B_G0)
  have hG_grad_le (y : E2) (hy : y ∈ closedBall (0 : E2) η) : ‖gradient G y‖ ≤ B_G := by
    rw [TauCeti.norm_gradient_eq_norm_fderiv, ← norm_iteratedFDeriv_one]
    exact (hBG_jet 1 (by omega) y hy).trans (le_max_right 1 B_G0)
  have ha_cpt : HasCompactSupport a := HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : E2) (η / 2)) ((subset_tsupport a).trans ha_supp)
  obtain ⟨M_a0, _, ha_jet⟩ :=
    ha_cpt.exists_bound_iteratedFDeriv_of_contDiff (n := 2) (ha.of_le (by simp))
  let M_a : ℝ := max 1 M_a0
  have hMa_pos : 0 < M_a := lt_max_of_lt_left one_pos
  have ha_jet_le (j : ℕ) (hj : j ≤ 2) (y : E2) : ‖iteratedFDeriv ℝ j a y‖ ≤ M_a :=
    (ha_jet j hj y).trans (le_max_right 1 M_a0)
  have hK_grad_cpt : IsCompact ((gradient ψ) '' closedBall (0 : E2) (η / 2)) :=
    (isCompact_closedBall (0 : E2) (η / 2)).image_of_continuousOn <| by
      refine (hG.continuous_gradient (by simp)).continuousOn.congr fun z hz ↦ ?_
      have hev : ψ =ᶠ[𝓝 z] G := eventually_of_mem
        (isOpen_ball.mem_nhds (closedBall_subset_ball (by linarith) hz))
        fun y hy ↦ (hG_eq_ψ y hy).symm
      rw [gradient, gradient, hev.fderiv_eq]
  obtain ⟨ε_sep, hε_sep_pos, hε_sep⟩ :=
    exists_pos_separation_of_compact_subset_open hK_grad_cpt
      ⟨gradient ψ 0, 0, mem_closedBall_self (by positivity), rfl⟩ hψ_open
      (image_mono (closedBall_subset_ball (half_lt_self hη_pos)))
  let χ : ContDiffBump (0 : E2) := ⟨ρ, 2 * ρ, hρ, by linarith⟩
  let ψZ : ContDiffBump (0 : E2) := ⟨δ_z, 3 * δ_z / 2, hδ_z, by linarith⟩
  let ψW : ContDiffBump (0 : E2) := ⟨R₁ / 2, 3 * R₁ / 4, half_pos hR₁, by linarith⟩
  obtain ⟨M_χ, hMχ_nonneg, hχ_jet⟩ :=
    χ.hasCompactSupport.exists_bound_iteratedFDeriv_of_contDiff (n := 2) (χ.contDiff (n := 2))
  let inr_clm : (E2 × E2 →L[ℝ] E2) →L[ℝ] (E2 →L[ℝ] E2) :=
    (ContinuousLinearMap.compL ℝ E2 (E2 × E2) E2).flip (ContinuousLinearMap.inr ℝ E2 E2)
  let dN : E2 × E2 → E2 →L[ℝ] E2 := fun q ↦ inr_clm (fderiv ℝ N q)
  let B_pull : E2 × E2 → ℂ := fun q ↦
    ((ψZ q.1 * ψW q.2 * (dN q).det * χ (N q) : ℝ) : ℂ) * a (q.1 + N q)
  have hU_tgt_open : IsOpen (ball (0 : E2) (2 * δ_z) ×ˢ ball (0 : E2) (2 * R₁)) :=
    isOpen_ball.prod isOpen_ball
  have hB_pull_smooth : ContDiff ℝ ∞ B_pull := by
    refine contDiff_iff_contDiffAt.mpr fun q ↦ ?_
    by_cases hq_mem : q ∈ tsupport (ψZ : E2 → ℝ) ×ˢ tsupport (ψW : E2 → ℝ)
    · have hq1_lt : q.1 ∈ ball (0 : E2) (2 * δ_z) :=
        closedBall_subset_ball (by dsimp only [ψZ]; linarith) (ψZ.tsupport_eq ▸ hq_mem.1)
      have hq2_lt : q.2 ∈ ball (0 : E2) (2 * R₁) :=
        closedBall_subset_ball (by dsimp only [ψW]; linarith) (ψW.tsupport_eq ▸ hq_mem.2)
      have hq_tgt : q ∈ ball (0 : E2) (2 * δ_z) ×ˢ ball (0 : E2) (2 * R₁) := ⟨hq1_lt, hq2_lt⟩
      have hN_at : ContDiffAt ℝ ∞ N q :=
        (hN_smooth q hq_tgt).contDiffAt (hU_tgt_open.mem_nhds hq_tgt)
      have hfdN_on := hN_smooth.fderiv_of_isOpen hU_tgt_open (by simp : (∞ : WithTop ℕ∞) + 1 ≤ ∞)
      have hdN_at : ContDiffAt ℝ ∞ (fun p ↦ (dN p).det) q :=
        (ContinuousLinearMap.contDiff_det (r := ∞)).contDiffAt.comp q
          ((inr_clm.contDiff (n := ∞)).contDiffAt.comp q
            ((hfdN_on q hq_tgt).contDiffAt (hU_tgt_open.mem_nhds hq_tgt)))
      have hcut_at : ContDiffAt ℝ ∞ (fun p : E2 × E2 ↦ (ψZ : E2 → ℝ) p.1 * (ψW : E2 → ℝ) p.2) q :=
        ((ψZ.contDiff (n := ⊤)).contDiffAt.comp q contDiffAt_fst).mul
          ((ψW.contDiff (n := ⊤)).contDiffAt.comp q contDiffAt_snd)
      have hreal_at : ContDiffAt ℝ ∞
          (fun p : E2 × E2 ↦ ((ψZ p.1 * ψW p.2 * (dN p).det * χ (N p) : ℝ) : ℂ)) q :=
        (Complex.ofRealCLM.contDiff (n := ∞)).contDiffAt.comp q
          ((hcut_at.mul hdN_at).mul ((χ.contDiff (n := ⊤)).contDiffAt.comp q hN_at))
      exact hreal_at.mul (ha.contDiffAt.comp q (contDiffAt_fst.add hN_at))
    · have hopen : IsOpen ((tsupport (ψZ : E2 → ℝ) ×ˢ tsupport (ψW : E2 → ℝ))ᶜ) :=
        ((isClosed_tsupport _).prod (isClosed_tsupport _)).isOpen_compl
      refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
        (eventually_of_mem (hopen.mem_nhds hq_mem) fun p hp ↦ ?_)
      rcases not_and_or.mp hp with hp1 | hp2 <;>
        simp [B_pull, image_eq_zero_of_notMem_tsupport, *]
  have hB_pull_cpt : HasCompactSupport B_pull :=
    HasCompactSupport.of_support_subset_isCompact
      ((isCompact_closedBall (0 : E2) (3 * δ_z / 2)).prod
        (isCompact_closedBall (0 : E2) (3 * R₁ / 4))) fun q hq ↦
        ⟨ψZ.tsupport_eq ▸ subset_tsupport _ (mem_support.mpr fun h0 ↦ hq (by simp [B_pull, h0])),
          ψW.tsupport_eq ▸ subset_tsupport _ (mem_support.mpr fun h0 ↦ hq (by simp [B_pull, h0]))⟩
  obtain ⟨A_pull, hApull_nonneg, hB_pull_jet⟩ :=
    hB_pull_cpt.exists_bound_iteratedFDeriv_of_contDiff (n := 5) (hB_pull_smooth.of_le (by simp))
  obtain ⟨C_quad, hC_quad_pos, hC_quad⟩ :=
    exists_norm_definite_quadratic_integral_sub_leading_le_inv_sq hR₁
  let vol_half : ℝ := volume.real (closedBall (0 : E2) (η / 2))
  let B_tilt1 : ℝ := B_G + 2 * B_G; let B_tilt2 : ℝ := B_G + 1
  let A_ext : ℝ := 4 * ((M_χ + 1) * M_a); let c_ext : ℝ := (c₀ / 2) * ρ
  have hBt1_ge1 : 1 ≤ B_tilt1 := by dsimp only [B_tilt1]; linarith
  have hBt2_ge1 : 1 ≤ B_tilt2 := by dsimp only [B_tilt2]; linarith
  have hAext_nonneg : 0 ≤ A_ext := by dsimp only [A_ext]; positivity
  have hc_ext_pos : 0 < c_ext := mul_pos (half_pos hc₀) hρ
  let C_nonstat_low : ℝ := Microlocal.phaseOpIterConst 2 B_tilt1 2 0 *
    (M_a * (max B_tilt1 ε_sep) ^ 2) * ε_sep ^ (-4 : ℤ) * vol_half
  let C_nonstat_high : ℝ := Microlocal.phaseOpIterConst 2 B_tilt2 2 0 *
    (M_a * (max B_tilt2 (1 / 2)) ^ 2) * ((1 / 2 : ℝ) ^ (-4 : ℤ)) * vol_half
  let C_stat_ext : ℝ := Microlocal.phaseOpIterConst 2 B_tilt1 2 0 *
    (A_ext * (max B_tilt1 c_ext) ^ 2) * c_ext ^ (-4 : ℤ) * vol_half
  have hCop1 := Microlocal.phaseOpIterConst_nonneg 2 B_tilt1 2 0
  have hCop2 := Microlocal.phaseOpIterConst_nonneg 2 B_tilt2 2 0
  have hCns_low0 : 0 ≤ C_nonstat_low := by dsimp only [C_nonstat_low, vol_half]; positivity
  have hCns_high0 : 0 ≤ C_nonstat_high := by dsimp only [C_nonstat_high, vol_half]; positivity
  have hCstat_ext0 : 0 ≤ C_stat_ext := by dsimp only [C_stat_ext, vol_half]; positivity
  let C_tot : ℝ := C_quad * A_pull + C_stat_ext + C_nonstat_low + C_nonstat_high + 1
  have hC_tot_eq : C_tot = C_quad * A_pull + C_stat_ext + C_nonstat_low + C_nonstat_high + 1 := rfl
  have hQA0 : 0 ≤ C_quad * A_pull := mul_nonneg hC_quad_pos.le hApull_nonneg
  refine ⟨C_tot, by linarith [hC_tot_eq], fun μ σ hσ lam hlam ↦ ?_⟩
  have hlam_pos : 0 < lam := zero_lt_one.trans_le hlam
  have hw_ne : σ * lam ≠ 0 := mul_ne_zero (by rcases hσ with rfl | rfl <;> norm_num) hlam_pos.ne'
  have hw_sq : (σ * lam) ^ 2 = lam ^ 2 := by rcases hσ with rfl | rfl <;> ring
  have hosc_eq_G {u : E2 → ℂ} (hu_sub : tsupport u ⊆ closedBall (0 : E2) (η / 2)) :
      (∫ z : E2, Complex.exp (Complex.I * ((σ * lam * (ψ z - ⟪μ, z⟫_ℝ) : ℝ) : ℂ)) * u z) =
        Microlocal.oscillatoryPhaseIntegral (fun z ↦ G z - ⟪μ, z⟫_ℝ) u (σ * lam) := by
    rw [Microlocal.oscillatoryPhaseIntegral_def]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_); dsimp only
    by_cases hz : z ∈ tsupport u
    · rw [hG_eq_ψ z (closedBall_subset_ball (by linarith) (hu_sub hz)), smul_eq_mul]
      congr 2; push_cast; ring
    · simp [image_eq_zero_of_notMem_tsupport hz]
  have htilt_smooth (s : ℝ) (v : E2) : ContDiff ℝ ∞ (fun z : E2 ↦ s * G z - ⟪v, z⟫_ℝ) :=
    (contDiff_const.mul hG).sub (contDiff_const.inner ℝ contDiff_id)
  have htilt_grad (s : ℝ) (v y : E2) :
      gradient (fun z : E2 ↦ s * G z - ⟪v, z⟫_ℝ) y = s • gradient G y - v := by
    have hd1 : DifferentiableAt ℝ (s • G) y := (hG.const_smul s).differentiable (by simp) y
    change gradient ((s • G) - ⇑(innerSL ℝ v)) y = s • gradient G y - v
    rw [TauCeti.gradient_sub hd1 (innerSL ℝ v).differentiableAt, TauCeti.gradient_const_smul,
      RCLike.conj_to_real]
    exact congrArg (s • gradient G y - ·) (TauCeti.gradient_inner_const_left (𝕜 := ℝ) v y)
  have htilt_jet (s : ℝ) (v : E2) (hs : |s| ≤ 1) (j : ℕ) (hj1 : 1 ≤ j) (hj3 : j ≤ 3)
      (y : E2) (hy : y ∈ ball (0 : E2) η) :
      ‖iteratedFDeriv ℝ j (fun z : E2 ↦ s * G z - ⟪v, z⟫_ℝ) y‖ ≤ B_G + ‖v‖ := by
    have hc1 : ContDiff ℝ (j : ℕ) (s • G) := (hG.const_smul s).of_le (by simp)
    have hc2 : ContDiff ℝ (j : ℕ) (⇑(innerSL ℝ v)) := (innerSL ℝ v).contDiff
    change ‖iteratedFDeriv ℝ j ((s • G) - ⇑(innerSL ℝ v)) y‖ ≤ _
    rw [iteratedFDeriv_sub hc1 hc2]; refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · let smL : ℝ →L[ℝ] ℝ := ContinuousLinearMap.lsmul ℝ ℝ s
      have hsm_le : ‖smL‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
        simpa [smL, Real.norm_eq_abs, mul_comm] using mul_le_of_le_one_left (abs_nonneg x) hs
      exact ((smL.norm_iteratedFDeriv_comp_left (hG.contDiffAt (x := y))
        (by simp : ((j : ℕ) : WithTop ℕ∞) ≤ ∞)).trans
        (mul_le_of_le_one_left (norm_nonneg _) hsm_le)).trans (hG_jet_η j hj3 y hy)
    · rcases j with _ | _ | m
      · omega
      · rw [norm_iteratedFDeriv_one, ((innerSL ℝ v).hasFDerivAt (x := y)).fderiv,
          innerSL_apply_norm]
      · have hfd : fderiv ℝ (⇑(innerSL ℝ v)) = fun _ ↦ innerSL ℝ v :=
          funext fun z ↦ ((innerSL ℝ v).hasFDerivAt (x := z)).fderiv
        have hz0 : iteratedFDeriv ℝ (m + 1 + 1) (⇑(innerSL ℝ v)) y = 0 := by
          ext u; rw [iteratedFDeriv_succ_apply_right, hfd, iteratedFDeriv_succ_const]; rfl
        rw [hz0, norm_zero]; exact norm_nonneg v
  have htilt1_jet (v : E2) (hv : ‖v‖ ≤ 2 * B_G) (j : ℕ) (hj1 : 1 ≤ j) (hj3 : j ≤ 3)
      (y : E2) (hy : y ∈ ball (0 : E2) η) :
      ‖iteratedFDeriv ℝ j (fun z : E2 ↦ G z - ⟪v, z⟫_ℝ) y‖ ≤ B_tilt1 := by
    have h1 := htilt_jet 1 v (by norm_num) j hj1 hj3 y hy
    simp only [one_mul] at h1; exact h1.trans (by dsimp only [B_tilt1]; linarith)
  constructor
  · intro zStar hzStar hμ_eq
    have hzStar_cb : zStar ∈ closedBall (0 : E2) η := ball_subset_closedBall hzStar
    have hzStar_ball : zStar ∈ ball (0 : E2) (2 * η + 2 * ρ) :=
      ball_subset_ball (by linarith) hzStar
    have hψZ_zStar : (ψZ : E2 → ℝ) zStar = 1 :=
      ψZ.one_of_mem_closedBall (closedBall_subset_closedBall hη_le_δz hzStar_cb)
    have hμ_norm : ‖μ‖ ≤ 2 * B_G := by
      have hev : G =ᶠ[𝓝 zStar] ψ := eventually_of_mem (isOpen_ball.mem_nhds hzStar_ball) hG_eq_ψ
      have heqG : μ = gradient G zStar := by rw [← hμ_eq, gradient, gradient, hev.fderiv_eq]
      rw [heqG]; linarith [hG_grad_le zStar hzStar_cb]
    let a_loc : E2 → ℂ := fun z ↦ ((χ (z - zStar) : ℝ) : ℂ) * a z
    let a_ext : E2 → ℂ := fun z ↦ ((1 - χ (z - zStar) : ℝ) : ℂ) * a z
    have hχ_shift_smooth : ContDiff ℝ ∞ (fun z : E2 ↦ (χ : E2 → ℝ) (z - zStar)) :=
      χ.contDiff.comp (contDiff_id.sub contDiff_const)
    have ha_loc_smooth : ContDiff ℝ ∞ a_loc :=
      (Complex.ofRealCLM.contDiff.comp hχ_shift_smooth).mul ha
    have ha_ext_smooth : ContDiff ℝ ∞ a_ext :=
      (Complex.ofRealCLM.contDiff.comp (contDiff_const.sub hχ_shift_smooth)).mul ha
    have ha_ext_supp : tsupport a_ext ⊆ closedBall (0 : E2) (η / 2) :=
      tsupport_mul_subset_right.trans ha_supp
    let exp_fn : E2 → ℂ := fun z ↦
      Complex.exp (Complex.I * ((σ * lam * (G z - ⟪μ, z⟫_ℝ) : ℝ) : ℂ))
    have hexp_cont : Continuous exp_fn :=
      (continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_const.mul (hG.continuous.sub
          (continuous_const.inner continuous_id))))).cexp
    have hint_split :
        (∫ z : E2, Complex.exp (Complex.I * ((σ * lam * (ψ z - ⟪μ, z⟫_ℝ) : ℝ) : ℂ)) * a z) =
          (∫ z : E2, exp_fn z * a_loc z) +
            Microlocal.oscillatoryPhaseIntegral (fun z ↦ G z - ⟪μ, z⟫_ℝ) a_ext (σ * lam) := by
      have h1 : Integrable (fun z ↦ exp_fn z * a_loc z) :=
        (hexp_cont.mul ha_loc_smooth.continuous).integrable_of_hasCompactSupport
          (ha_cpt.mono ((support_mul_subset_right exp_fn a_loc).trans
            (support_mul_subset_right _ a)))
      have h2 : Integrable (fun z ↦ exp_fn z * a_ext z) :=
        (hexp_cont.mul ha_ext_smooth.continuous).integrable_of_hasCompactSupport
          (ha_cpt.mono ((support_mul_subset_right exp_fn a_ext).trans
            (support_mul_subset_right _ a)))
      have hexp_eq (z : E2) : Complex.exp (Complex.I * (σ * lam : ℝ) * (G z - ⟪μ, z⟫_ℝ : ℝ)) =
          exp_fn z := by dsimp only [exp_fn]; congr 1; push_cast; ring
      have hext_eq : Microlocal.oscillatoryPhaseIntegral (fun z ↦ G z - ⟪μ, z⟫_ℝ) a_ext (σ * lam) =
          ∫ z : E2, exp_fn z * a_ext z := by
        rw [Microlocal.oscillatoryPhaseIntegral_def]
        exact integral_congr_ae (ae_of_all _ fun z ↦ by dsimp only; rw [hexp_eq z, smul_eq_mul])
      rw [hosc_eq_G ha_supp, Microlocal.oscillatoryPhaseIntegral_def, hext_eq, ← integral_add h1 h2]
      refine integral_congr_ae (ae_of_all _ fun z ↦ ?_); dsimp only
      simp only [a_loc, a_ext, smul_eq_mul, hexp_eq]; push_cast; ring
    have ha_ext_ball (y : E2) (hy : y ∈ tsupport a_ext) : ρ ≤ ‖y - zStar‖ := by
      by_contra hlt; push Not at hlt
      refine notMem_tsupport_iff_eventuallyEq.mpr ?_ hy
      filter_upwards [(isOpen_lt (continuous_sub_right zStar).norm
        continuous_const).mem_nhds hlt] with z hz
      have hχ1 : (χ : E2 → ℝ) (z - zStar) = 1 :=
        χ.one_of_mem_closedBall (mem_closedBall_zero_iff.mpr hz.le)
      simp [a_ext, hχ1]
    have ha_ext_grad_lb (y : E2) (hy : y ∈ tsupport a_ext) :
        c_ext ≤ ‖gradient (fun z ↦ G z - ⟪μ, z⟫_ℝ) y‖ := by
      have hy_2η : y ∈ ball (0 : E2) (2 * η) :=
        closedBall_subset_ball (by linarith) (ha_ext_supp hy)
      have hev : G =ᶠ[𝓝 y] ψ :=
        eventually_of_mem (isOpen_ball.mem_nhds (ball_subset_ball (by linarith) hy_2η)) hG_eq_ψ
      have hgradG_y : gradient G y = gradient ψ y := by rw [gradient, gradient, hev.fderiv_eq]
      have hg1 := htilt_grad 1 μ y; simp only [one_mul, one_smul] at hg1
      rw [hg1, hgradG_y, ← hμ_eq]
      exact (mul_le_mul_of_nonneg_left (ha_ext_ball y hy) (half_pos hc₀).le).trans
        (hψ_mono zStar (ball_subset_ball (by linarith) hzStar) y hy_2η)
    have ha_ext_jet (j : ℕ) (hj : j ≤ 2) (y : E2) : ‖iteratedFDeriv ℝ j a_ext y‖ ≤ A_ext := by
      let c_cut : E2 → ℂ := fun z ↦ ((1 - χ (z - zStar) : ℝ) : ℂ)
      have hc_smooth : ContDiff ℝ (2 : ℕ) c_cut :=
        (Complex.ofRealCLM.contDiff.comp (contDiff_const.sub hχ_shift_smooth)).of_le (by simp)
      have hc_jet_all (l : ℕ) (hl : l ≤ 2) (x : E2) :
          ‖iteratedFDeriv ℝ l c_cut x‖ ≤ M_χ + 1 := by
        rcases eq_or_ne l 0 with rfl | hl0
        · rw [norm_iteratedFDeriv_zero, Complex.norm_real, Real.norm_eq_abs]
          have hsub : |1 - (χ : E2 → ℝ) (x - zStar)| ≤ 1 :=
            abs_le.mpr ⟨by linarith [χ.le_one (x := x - zStar)],
              by linarith [χ.nonneg' (x - zStar)]⟩
          linarith
        · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hl0
          have h1 : ‖iteratedFDeriv ℝ (m + 1) c_cut x‖ ≤
              ‖iteratedFDeriv ℝ (m + 1) (fun z : E2 ↦ 1 - (χ : E2 → ℝ) (z - zStar)) x‖ := by
            refine (Complex.ofRealCLM.norm_iteratedFDeriv_comp_left
              ((contDiff_const.sub hχ_shift_smooth).contDiffAt (x := x))
              (by simp : ((m + 1 : ℕ) : WithTop ℕ∞) ≤ ∞)).trans ?_
            exact mul_le_of_le_one_left (norm_nonneg _)
              (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun r ↦ by simp)
          have h2 : iteratedFDeriv ℝ (m + 1) (fun z : E2 ↦ 1 - (χ : E2 → ℝ) (z - zStar)) x =
              -iteratedFDeriv ℝ (m + 1) (χ : E2 → ℝ) (x - zStar) := by
            have hneg_eq : (fun z : E2 ↦ 1 - (χ : E2 → ℝ) (z - zStar)) =
                -(fun z : E2 ↦ (χ : E2 → ℝ) (z + -zStar) - 1) := by ext z; simp [sub_eq_add_neg]
            rw [hneg_eq, iteratedFDeriv_neg_apply, iteratedFDeriv_succ_eq_comp_right,
              funext fun v ↦ fderiv_sub_const (1 : ℝ) (x := v),
              ← iteratedFDeriv_succ_eq_comp_right,
              iteratedFDeriv_comp_add_right (m + 1) (-zStar) x, ← sub_eq_add_neg]
          rw [h2, norm_neg] at h1
          exact h1.trans ((hχ_jet (m + 1) hl (x - zStar)).trans (by linarith))
      change ‖iteratedFDeriv ℝ j (c_cut * a) y‖ ≤ A_ext
      exact (hc_smooth.norm_iteratedFDeriv_mul_le_two_pow (ha.of_le (by simp))
        hc_jet_all ha_jet_le j hj y).trans_eq (by dsimp only [A_ext]; norm_num)
    have hI_ext_le :
        ‖Microlocal.oscillatoryPhaseIntegral (fun z ↦ G z - ⟪μ, z⟫_ℝ) a_ext (σ * lam)‖ ≤
          C_stat_ext / lam ^ 2 := by
      have hΦ1 : ContDiffOn ℝ (3 : ℕ) (fun z ↦ G z - ⟪μ, z⟫_ℝ) (ball (0 : E2) η) := by
        simpa only [one_mul] using (htilt_smooth 1 μ).contDiffOn.of_le (by simp)
      have h := norm_oscillatory_le_div_sq_of_tsupport_grad_lb isOpen_ball
        (closedBall_subset_ball (half_lt_self hη_pos)) hBt1_ge1 hc_ext_pos hAext_nonneg
        hΦ1 (htilt1_jet μ hμ_norm) (ha_ext_smooth.of_le (by simp)) ha_ext_supp
        ha_ext_jet ha_ext_grad_lb hw_ne
      rwa [hw_sq] at h
    let c_phase : ℂ := Complex.exp (Complex.I * ((σ * lam * (ψ zStar - ⟪μ, zStar⟫_ℝ) : ℝ) : ℂ))
    have hc_phase_norm : ‖c_phase‖ = 1 := by
      dsimp only [c_phase]; rw [mul_comm Complex.I]; exact Complex.norm_exp_ofReal_mul_I _
    let b_z : E2 → ℂ := fun w ↦ B_pull (zStar, w)
    have hb_z_smooth : ContDiff ℝ (5 : ℕ) b_z :=
      (hB_pull_smooth.comp (contDiff_const.prodMk contDiff_id)).of_le (by simp)
    have hb_z_supp : tsupport b_z ⊆ closedBall (0 : E2) R₁ := by
      refine closure_minimal (fun w hw ↦ ?_) isClosed_closedBall
      by_contra hnot
      have hw_gt : 3 * R₁ / 4 < ‖w‖ := by
        have := not_le.mp (mem_closedBall_zero_iff.not.mp hnot); linarith
      have hψW0 : (ψW : E2 → ℝ) w = 0 := image_eq_zero_of_notMem_tsupport fun hmem ↦
        (not_le.mpr hw_gt) (mem_closedBall_zero_iff.mp (ψW.tsupport_eq ▸ hmem))
      exact hw (by simp [b_z, B_pull, hψW0])
    have hb_z_jet (k : ℕ) (hk : k ≤ 5) (w : E2) : ‖iteratedFDeriv ℝ k b_z w‖ ≤ A_pull :=
      (norm_iteratedFDeriv_slice_snd_le (hB_pull_smooth.of_le (by simp)) zStar w).trans
        (hB_pull_jet k hk (zStar, w))
    let Nw : E2 → E2 := fun w ↦ N (zStar, w)
    have hdNw_all (w : E2) (hw : w ∈ ball (0 : E2) (2 * R₁)) :
        HasFDerivAt Nw (dN (zStar, w)) w := by
      have hzw : (zStar, w) ∈ ball (0 : E2) (2 * δ_z) ×ˢ ball (0 : E2) (2 * R₁) :=
        ⟨ball_subset_ball (by linarith) hzStar, hw⟩
      have hN_at := ((hN_smooth (zStar, w) hzw).contDiffAt
        (hU_tgt_open.mem_nhds hzw)).differentiableAt (by simp)
      have hinr_w : HasFDerivAt (fun w' : E2 ↦ (zStar, w'))
          (ContinuousLinearMap.inr ℝ E2 E2) w :=
        ((hasFDerivAt_const (𝕜 := ℝ) zStar w).prodMk (hasFDerivAt_id (𝕜 := ℝ) w)).congr_fderiv
          (by apply ContinuousLinearMap.ext; intro v; simp)
      exact HasFDerivAt.comp (g := N) (f := fun w' : E2 ↦ (zStar, w')) w hN_at.hasFDerivAt hinr_w
    have hI_loc_eq : (∫ z : E2, exp_fn z * a_loc z) =
        c_phase * ∫ w : E2,
          Complex.exp (Complex.I * ((σ * lam * (‖w‖ ^ 2 / 2) : ℝ) : ℂ)) * b_z w := by
      rw [← MeasureTheory.integral_add_left_eq_self (fun z : E2 ↦ exp_fn z * a_loc z) zStar]
      let g_u : E2 → ℂ := fun u ↦
        Complex.exp (Complex.I * ((σ * lam * (‖M (zStar, u)‖ ^ 2 / 2) : ℝ) : ℂ)) *
          (((χ u : ℝ) : ℂ) * a (zStar + u))
      have hshift_eq : (∫ u : E2, exp_fn (zStar + u) * a_loc (zStar + u)) =
          c_phase * ∫ u : E2, g_u u := by
        rw [← integral_const_mul]; refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
        dsimp only [exp_fn, a_loc, g_u, c_phase]; rw [add_sub_cancel_left]
        by_cases hu_mem : u ∈ closedBall (0 : E2) (2 * ρ)
        · have hzSu_ball : zStar + u ∈ ball (0 : E2) (2 * η + 2 * ρ) := by
            rw [mem_ball_zero_iff]
            have := mem_ball_zero_iff.mp hzStar; have := mem_closedBall_zero_iff.mp hu_mem
            linarith [norm_add_le zStar u]
          have hph := hphase_eq zStar hzStar_cb u hu_mem; rw [hμ_eq] at hph
          rw [hG_eq_ψ (zStar + u) hzSu_ball]
          have hlin : ψ (zStar + u) - ⟪μ, zStar + u⟫_ℝ =
              (ψ zStar - ⟪μ, zStar⟫_ℝ) + (ψ (zStar + u) - ψ zStar - ⟪μ, u⟫_ℝ) := by
            rw [inner_add_right]; ring
          have hexp_s :
              Complex.exp (Complex.I * ((σ * lam * (ψ (zStar + u) - ⟪μ, zStar + u⟫_ℝ) : ℝ) : ℂ)) =
                Complex.exp (Complex.I * ((σ * lam * (ψ zStar - ⟪μ, zStar⟫_ℝ) : ℝ) : ℂ)) *
                  Complex.exp (Complex.I * ((σ * lam * (‖M (zStar, u)‖ ^ 2 / 2) : ℝ) : ℂ)) := by
            rw [← Complex.exp_add]; congr 1; rw [hlin, hph]; push_cast; ring
          rw [hexp_s]; ring
        · simp [image_eq_zero_of_notMem_tsupport (χ.tsupport_eq ▸ hu_mem)]
      rw [hshift_eq]; congr 1
      have hNw_diff (w : E2) (hw : w ∈ ball (0 : E2) R₁) :
          HasFDerivWithinAt Nw (fderiv ℝ Nw w) (ball (0 : E2) R₁) w := by
        have hd := hdNw_all w (ball_subset_ball (by linarith) hw)
        rw [hd.fderiv]; exact hd.hasFDerivWithinAt
      have hgu_supp : support g_u ⊆ Nw '' ball (0 : E2) R₁ := fun u hu ↦ by
        have hu_cb : u ∈ closedBall (0 : E2) (2 * ρ) := χ.tsupport_eq ▸
          subset_tsupport _ (mem_support.mpr fun h0 ↦ hu (by simp [g_u, h0]))
        obtain ⟨hM_lt, hNM⟩ := hMN_left zStar hzStar_cb u hu_cb
        exact ⟨M (zStar, u), mem_ball_zero_iff.mpr (hM_lt.trans (half_lt_self hR₁)), hNM⟩
      have hset_u : (∫ u : E2, g_u u) = ∫ u in Nw '' ball (0 : E2) R₁, g_u u :=
        (setIntegral_eq_integral_of_forall_compl_eq_zero fun u hu ↦
          notMem_support.mp fun hs ↦ hu (hgu_supp hs)).symm
      rw [hset_u, MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul volume
        measurableSet_ball hNw_diff (hN_inj zStar hzStar_cb)]
      have hset_w : (∫ w : E2,
            Complex.exp (Complex.I * ((σ * lam * (‖w‖ ^ 2 / 2) : ℝ) : ℂ)) * b_z w) =
          ∫ w in ball (0 : E2) R₁,
            Complex.exp (Complex.I * ((σ * lam * (‖w‖ ^ 2 / 2) : ℝ) : ℂ)) * b_z w :=
        (setIntegral_eq_integral_of_forall_compl_eq_zero fun w hw ↦ by
          have hw_ncb : w ∉ closedBall (0 : E2) (3 * R₁ / 4) := fun hcb ↦
            hw (closedBall_subset_ball (by linarith) hcb)
          simp [b_z, B_pull, image_eq_zero_of_notMem_tsupport (ψW.tsupport_eq ▸ hw_ncb)]).symm
      rw [hset_w]; refine setIntegral_congr_fun measurableSet_ball fun w hw ↦ ?_
      have hw2 : w ∈ ball (0 : E2) (2 * R₁) := ball_subset_ball (by linarith) hw
      have hdet_pos_w := hN_det_pos zStar (ball_subset_ball (by linarith) hzStar) w hw2
      have hMN_w : M (zStar, Nw w) = w := hMN_right zStar hzStar_cb w hw
      dsimp only [g_u, b_z, B_pull]
      rw [hMN_w, Complex.real_smul, abs_of_pos hdet_pos_w, (hdNw_all w hw2).fderiv, hψZ_zStar,
        one_mul]
      by_cases hNw_cb : Nw w ∈ closedBall (0 : E2) (2 * ρ)
      · obtain ⟨hM_lt, -⟩ := hMN_left zStar hzStar_cb (Nw w) hNw_cb; rw [hMN_w] at hM_lt
        rw [ψW.one_of_mem_closedBall (mem_closedBall_zero_iff.mpr hM_lt.le), one_mul]
        push_cast; ring
      · have hχ0 : (χ : E2 → ℝ) (N (zStar, w)) = 0 :=
          image_eq_zero_of_notMem_tsupport (χ.tsupport_eq ▸ hNw_cb)
        rw [hχ0]; simp
    have hb_z0 : b_z 0 =
        (((Real.sqrt (fderiv ℝ (gradient ψ) zStar).toLinearMap.det)⁻¹ : ℝ) : ℂ) * a zStar := by
      have hdN0 := (hdNw_all 0 (mem_ball_self (by positivity))).fderiv.symm
      simp only [b_z, B_pull, hψZ_zStar,
        ψW.one_of_mem_closedBall (mem_closedBall_self (half_pos hR₁).le),
        hN_zero zStar hzStar_cb, χ.one_of_mem_closedBall (mem_closedBall_self hρ.le), add_zero,
        one_mul, mul_one, hdN0, Nw, hN_det_zero zStar hzStar_cb]
    let lead_term : ℂ := c_phase * ((2 * Real.pi * Complex.I * (σ : ℂ)) /
      ((lam : ℂ) * (Real.sqrt (fderiv ℝ (gradient ψ) zStar).toLinearMap.det : ℂ))) * a zStar
    have hlead_match :
        c_phase * (((2 * Real.pi * Complex.I * (σ : ℂ)) / (lam : ℂ)) * b_z 0) = lead_term := by
      dsimp only [lead_term]; rw [hb_z0]; push_cast; ring
    have hI_loc_err : ‖(∫ z : E2, exp_fn z * a_loc z) - lead_term‖ ≤
        (C_quad * A_pull) / lam ^ 2 := by
      rw [hI_loc_eq, ← hlead_match, ← mul_sub, norm_mul, hc_phase_norm, one_mul]
      exact hC_quad hApull_nonneg hb_z_smooth hb_z_supp hb_z_jet σ hσ hlam_pos
    rw [hint_split]
    have hsub_add : ((∫ z : E2, exp_fn z * a_loc z) +
        Microlocal.oscillatoryPhaseIntegral (fun z ↦ G z - ⟪μ, z⟫_ℝ) a_ext (σ * lam)) - lead_term =
        ((∫ z : E2, exp_fn z * a_loc z) - lead_term) +
          Microlocal.oscillatoryPhaseIntegral (fun z ↦ G z - ⟪μ, z⟫_ℝ) a_ext (σ * lam) := by ring
    rw [hsub_add]
    exact ((norm_add_le _ _).trans (add_le_add hI_loc_err hI_ext_le)).trans
      (by rw [← add_div]; exact div_le_div_of_nonneg_right (by linarith [hC_tot_eq]) (sq_nonneg _))
  · intro hμ_notMem
    by_cases hμ_le : ‖μ‖ ≤ 2 * B_G
    · rw [hosc_eq_G ha_supp]
      have hgrad_lb1 (y : E2) (hy : y ∈ tsupport a) :
          ε_sep ≤ ‖gradient (fun z ↦ G z - ⟪μ, z⟫_ℝ) y‖ := by
        have hy_cb : y ∈ closedBall (0 : E2) (η / 2) := ha_supp hy
        have hev : G =ᶠ[𝓝 y] ψ := eventually_of_mem
          (isOpen_ball.mem_nhds (closedBall_subset_ball (by linarith) hy_cb)) hG_eq_ψ
        have hg1 := htilt_grad 1 μ y; simp only [one_mul, one_smul] at hg1
        rw [hg1, show gradient G y = gradient ψ y by rw [gradient, gradient, hev.fderiv_eq]]
        exact hε_sep (gradient ψ y) ⟨y, hy_cb, rfl⟩ μ hμ_notMem
      have hΦ1 : ContDiffOn ℝ (3 : ℕ) (fun z ↦ G z - ⟪μ, z⟫_ℝ) (ball (0 : E2) η) := by
        simpa only [one_mul] using (htilt_smooth 1 μ).contDiffOn.of_le (by simp)
      have h := norm_oscillatory_le_div_sq_of_tsupport_grad_lb isOpen_ball
        (closedBall_subset_ball (half_lt_self hη_pos)) hBt1_ge1 hε_sep_pos hMa_pos.le
        hΦ1 (htilt1_jet μ hμ_le) (ha.of_le (by simp)) ha_supp ha_jet_le hgrad_lb1 hw_ne
      rw [hw_sq] at h
      exact h.trans (div_le_div_of_nonneg_right (by linarith [hC_tot_eq]) (sq_nonneg lam))
    · push Not at hμ_le
      have hμ_pos : 0 < ‖μ‖ := (by positivity : 0 < 2 * B_G).trans hμ_le
      have hμ_ge1 : 1 ≤ ‖μ‖ := (by linarith : (1 : ℝ) ≤ 2 * B_G).trans hμ_le.le
      let s : ℝ := ‖μ‖⁻¹; let v_unit : E2 := s • μ; let w' : ℝ := σ * lam * ‖μ‖
      have hs_pos : 0 < s := inv_pos.mpr hμ_pos
      have hs_le1 : |s| ≤ 1 := by rw [abs_of_pos hs_pos]; exact inv_le_one_of_one_le₀ hμ_ge1
      have hv_norm : ‖v_unit‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg hs_pos.le, inv_mul_cancel₀ hμ_pos.ne']
      have hw'_ne : w' ≠ 0 := mul_ne_zero hw_ne hμ_pos.ne'
      have hrescale :
          (∫ z : E2, Complex.exp (Complex.I * ((σ * lam * (ψ z - ⟪μ, z⟫_ℝ) : ℝ) : ℂ)) * a z) =
            Microlocal.oscillatoryPhaseIntegral (fun z ↦ s * G z - ⟪v_unit, z⟫_ℝ) a w' := by
        rw [hosc_eq_G ha_supp, Microlocal.oscillatoryPhaseIntegral_def,
          Microlocal.oscillatoryPhaseIntegral_def]
        refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
        dsimp only [w', v_unit, s]; rw [real_inner_smul_left]; push_cast
        have hμC : (‖μ‖ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hμ_pos.ne'; field_simp [hμC]
      have hgrad_lb2 (y : E2) (hy : y ∈ tsupport a) :
          (1 / 2 : ℝ) ≤ ‖gradient (fun z ↦ s * G z - ⟪v_unit, z⟫_ℝ) y‖ := by
        rw [htilt_grad s v_unit y]
        have hy_η : y ∈ closedBall (0 : E2) η :=
          closedBall_subset_closedBall (by linarith) (ha_supp hy)
        have hsG_le : ‖s • gradient G y‖ ≤ 1 / 2 := by
          rw [norm_smul, Real.norm_of_nonneg hs_pos.le]
          exact (mul_le_mul_of_nonneg_left (hG_grad_le y hy_η) hs_pos.le).trans
            ((inv_mul_le_iff₀ hμ_pos).mpr (by linarith))
        have htri : ‖v_unit‖ - ‖s • gradient G y‖ ≤ ‖s • gradient G y - v_unit‖ := by
          rw [norm_sub_rev]; exact norm_sub_norm_le v_unit (s • gradient G y)
        linarith [hv_norm]
      rw [hrescale]
      have h := norm_oscillatory_le_div_sq_of_tsupport_grad_lb isOpen_ball
        (closedBall_subset_ball (half_lt_self hη_pos)) hBt2_ge1 (by norm_num) hMa_pos.le
        ((htilt_smooth s v_unit).contDiffOn.of_le (by simp))
        (fun j hj1 hj3 y hy ↦ by
          simpa only [hv_norm] using htilt_jet s v_unit hs_le1 j hj1 hj3 y hy)
        (ha.of_le (by simp)) ha_supp ha_jet_le hgrad_lb2 hw'_ne
      have hw'_sq_ge : lam ^ 2 ≤ w' ^ 2 := by
        rw [show w' ^ 2 = lam ^ 2 * ‖μ‖ ^ 2 by dsimp [w']; rw [mul_pow, hw_sq]]
        exact le_mul_of_one_le_right (sq_nonneg lam) (one_le_pow₀ hμ_ge1)
      exact h.trans ((div_le_div_of_nonneg_left hCns_high0 (sq_pos_of_pos hlam_pos)
        hw'_sq_ge).trans (div_le_div_of_nonneg_right (by linarith [hC_tot_eq]) (sq_nonneg lam)))

end ConvexMorse2D

end PaperLib.LatticePointDiscrepancy
