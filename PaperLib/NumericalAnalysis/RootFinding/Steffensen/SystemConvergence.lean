module

public import PaperLib.NumericalAnalysis.RootFinding.Steffensen.Basic

import PaperLib.NumericalAnalysis.RootFinding.Steffensen.NormBounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff

/-!
# Multidimensional Convergence of Steffensen and Polyak–Steffensen Methods

Local Q-quadratic convergence of the coordinate-difference Newton–Steffensen system method
`PaperLib.NumericalAnalysis.steffensenSystemIter` near a nonsingular root of $f : \mathbb{R}^k \to
\mathbb{R}^k$, and quadratic residual decay with trajectory convergence for the scalar-field
Polyak–Steffensen method `PaperLib.NumericalAnalysis.polyakSteffensenIter` near a non-stationary
root of $f : \mathbb{R}^k \to \mathbb{R}$.

## Main declarations

- `PaperLib.NumericalAnalysis.exists_quadratic_convergence_steffensenSystemIter`,
  `PaperLib.NumericalAnalysis.exists_quadratic_residual_polyakSteffensenIter`.
-/

public section

namespace PaperLib.NumericalAnalysis

open Filter MeasureTheory Set Topology
open _root_.NumericalAnalysis (jacobianMatrix jacobianMatrix_apply jacobianMatrix_mulVec)
open scoped ContDiff Interval Matrix

section MultidimensionalConvergence

private lemma hasDerivAt_update {k : ℕ} (x : Fin k → ℝ) (j : Fin k) (t : ℝ) :
    HasDerivAt (Function.update x j) (Pi.single j (1 : ℝ)) t := by
  have hfun : Function.update x j =
      fun s : ℝ ↦ x + (s - x j) • (Pi.single j (1 : ℝ) : Fin k → ℝ) := by
    ext s i; by_cases hi : i = j <;> simp [hi]
  rw [hfun]
  have h1 : HasDerivAt (fun s : ℝ ↦ x + (s - x j) • (Pi.single j (1 : ℝ) : Fin k → ℝ))
      ((0 : Fin k → ℝ) + (1 : ℝ) • (Pi.single j (1 : ℝ) : Fin k → ℝ)) t :=
    (hasDerivAt_const t x).add
      (((hasDerivAt_id t).sub_const (x j)).smul_const (Pi.single j (1 : ℝ) : Fin k → ℝ))
  simpa using h1

private lemma deriv_update_eq_fderiv {k : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {φ : (Fin k → ℝ) → F} {x : Fin k → ℝ} {j : Fin k} {t : ℝ}
    (hφ : DifferentiableAt ℝ φ (Function.update x j t)) :
    deriv (fun s ↦ φ (Function.update x j s)) t =
      fderiv ℝ φ (Function.update x j t) (Pi.single j (1 : ℝ) : Fin k → ℝ) :=
  (hφ.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_update x j t)).deriv

private lemma deriv_update_self_eq_fderiv {k : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (φ : (Fin k → ℝ) → F) {x : Fin k → ℝ} (hφ : DifferentiableAt ℝ φ x) (j : Fin k) :
    deriv (fun s ↦ φ (Function.update x j s)) (x j) =
      fderiv ℝ φ x (Pi.single j (1 : ℝ) : Fin k → ℝ) := by
  have hφ' : DifferentiableAt ℝ φ (Function.update x j (x j)) := by simpa using hφ
  simpa using deriv_update_eq_fderiv hφ'

private lemma deriv_update_self_apply_eq_fderiv {k : ℕ}
    (φ : (Fin k → ℝ) → (Fin k → ℝ)) {x : Fin k → ℝ} (hφ : DifferentiableAt ℝ φ x) (i j : Fin k) :
    deriv (fun s ↦ φ (Function.update x j s) i) (x j) =
      fderiv ℝ φ x (Pi.single j (1 : ℝ) : Fin k → ℝ) i := by
  let hproj := ContinuousLinearMap.proj (R := ℝ) (ι := Fin k) (φ := fun _ ↦ ℝ) i
  have hφ' : DifferentiableAt ℝ (fun y ↦ hproj (φ y)) x := hproj.differentiableAt.comp x hφ
  have hfderiv : fderiv ℝ (fun y ↦ hproj (φ y)) x = hproj.comp (fderiv ℝ φ x) :=
    (hproj.hasFDerivAt.comp x hφ.hasFDerivAt).fderiv
  change deriv (fun s ↦ hproj (φ (Function.update x j s))) (x j) = _
  rw [deriv_update_self_eq_fderiv (fun y ↦ hproj (φ y)) hφ' j, hfderiv]; rfl

private lemma update_add_eq_add_smul {k : ℕ} (x : Fin k → ℝ) (j : Fin k) (s : ℝ) :
    Function.update x j (x j + s) = x + s • (Pi.single j (1 : ℝ) : Fin k → ℝ) := by
  ext i; by_cases hi : i = j <;> simp [hi]

private lemma norm_pi_single_one {k : ℕ} (j : Fin k) :
    ‖(Pi.single j (1 : ℝ) : Fin k → ℝ)‖ ≤ 1 := by
  rw [pi_norm_le_iff_of_nonneg zero_le_one]; intro i; by_cases hi : i = j <;> simp [hi]

private lemma dslope_update_sub_fderiv_le {k : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {φ : (Fin k → ℝ) → F} {xStar x : Fin k → ℝ} {ρ₀ L : ℝ} (hρ₀ : 0 < ρ₀) (hL : 0 ≤ L)
    (hφ : ContDiffOn ℝ 2 φ (Metric.ball xStar (2 * ρ₀)))
    (hlip : ∀ y z, y ∈ Metric.closedBall xStar ρ₀ → z ∈ Metric.closedBall xStar ρ₀ →
      ‖fderiv ℝ φ z - fderiv ℝ φ y‖ ≤ L * ‖z - y‖)
    (hx : x ∈ Metric.closedBall xStar (ρ₀ / 2)) (j : Fin k) {δ : ℝ} (hδ : |δ| ≤ ρ₀ / 2) :
    ‖dslope (fun t : ℝ ↦ φ (Function.update x j t)) (x j) (x j + δ) -
      fderiv ℝ φ x (Pi.single j (1 : ℝ) : Fin k → ℝ)‖ ≤ L * |δ| := by
  have hmaps_ball : MapsTo (Function.update x j) (Set.uIcc (x j) (x j + δ))
      (Metric.closedBall xStar ρ₀) := by
    intro s hs; have hs_diff : |s - x j| ≤ |δ| := by
      rw [Set.mem_uIcc] at hs; rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [abs_of_nonneg (sub_nonneg.mpr h1), abs_of_nonneg (by linarith)]; linarith
      · rw [abs_of_nonpos (sub_nonpos.mpr h2), abs_of_nonpos (by linarith)]; linarith
    have hupd : Function.update x j s = x + (s - x j) • (Pi.single j (1 : ℝ) : Fin k → ℝ) := by
      simpa [add_sub_cancel] using update_add_eq_add_smul x j (s - x j)
    rw [Metric.mem_closedBall, dist_eq_norm, hupd]
    have hx_norm : ‖x - xStar‖ ≤ ρ₀ / 2 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hx
    calc ‖x + (s - x j) • (Pi.single j (1 : ℝ) : Fin k → ℝ) - xStar‖
        = ‖(x - xStar) + (s - x j) • (Pi.single j (1 : ℝ) : Fin k → ℝ)‖ := by abel_nf
      _ ≤ ‖x - xStar‖ + |s - x j| * ‖(Pi.single j (1 : ℝ) : Fin k → ℝ)‖ :=
          (norm_add_le _ _).trans (by rw [norm_smul, Real.norm_eq_abs])
      _ ≤ ρ₀ / 2 + (ρ₀ / 2) * 1 :=
          add_le_add hx_norm (mul_le_mul (hs_diff.trans hδ) (norm_pi_single_one j)
            (norm_nonneg _) (by positivity))
      _ = ρ₀ := by ring
  have hmaps_seg : MapsTo (fun t : ℝ ↦ x j + t * δ)
      (Set.uIcc (0 : ℝ) 1) (Set.uIcc (x j) (x j + δ)) := by
    intro t ht; rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
    rcases le_total 0 δ with hδ0 | hδ0
    · have h0t : 0 ≤ t * δ := mul_nonneg ht.1 hδ0
      have ht1 : t * δ ≤ δ := mul_le_of_le_one_left hδ0 ht.2
      rw [Set.uIcc_of_le (by linarith)]; exact ⟨by linarith, by linarith⟩
    · have htδ : t * δ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht.1 hδ0
      have htδ1 : δ ≤ t * δ := by nlinarith [ht.2, hδ0]
      rw [Set.uIcc_of_ge (by linarith)]; exact ⟨by linarith, by linarith⟩
  have hupd_cd : ContDiff ℝ 1 (fun s : ℝ ↦ Function.update x j s) := by
    rw [contDiff_pi]; intro i
    have hfun : (fun s : ℝ ↦ Function.update x j s i) = if i = j then id else fun _ ↦ x i := by
      ext s; split_ifs with h <;> simp [h]
    rw [hfun]; split_ifs <;> [exact contDiff_id; exact contDiff_const]
  have hcomp_cd : ContDiffOn ℝ 1 (fun s : ℝ ↦ φ (Function.update x j s))
      (Set.uIcc (x j) (x j + δ)) :=
    (hφ.of_le (by norm_num)).comp hupd_cd.contDiffOn
      (hmaps_ball.mono_right (Metric.closedBall_subset_ball (by linarith)))
  have hdslope_int : dslope (fun t : ℝ ↦ φ (Function.update x j t)) (x j) (x j + δ) =
      ∫ t in (0 : ℝ)..1, deriv (fun s ↦ φ (Function.update x j s)) (x j + t * δ) := by
    rcases eq_or_ne δ 0 with hu | hu
    · simp [hu, dslope_same]
    · have hne : x j + δ ≠ x j := fun h ↦ hu (add_left_cancel (h.trans (add_zero _).symm))
      rw [dslope_of_ne _ hne, slope_def_module, add_sub_cancel_left]
      have hcomp := intervalIntegral.integral_comp_mul_add (a := (0 : ℝ)) (b := 1)
        (fun s ↦ deriv (fun y ↦ φ (Function.update x j y)) s) hu (x j)
      have hfun : (fun t : ℝ ↦ deriv (fun s ↦ φ (Function.update x j s)) (x j + t * δ)) =
          fun t : ℝ ↦ deriv (fun s ↦ φ (Function.update x j s)) (δ * t + x j) := by ext t; ring_nf
      have hftc := intervalIntegral.integral_deriv_of_contDiffOn_uIcc hcomp_cd
      have hupd0 : Function.update x j (x j) = x := by
        ext i; by_cases hi : i = j <;> simp [hi]
      rw [hupd0] at hftc ⊢
      rw [hfun, hcomp, mul_zero, zero_add, mul_one, add_comm δ (x j), hftc]
  have hx_rho₀ : x ∈ Metric.closedBall xStar ρ₀ :=
    Metric.closedBall_subset_closedBall (half_le_self hρ₀.le) hx
  have h1_int : IntervalIntegrable
      (fun t : ℝ ↦ deriv (fun s ↦ φ (Function.update x j s)) (x j + t * δ)) volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    have hfd := (hφ.of_le (by norm_num)).continuousOn_fderiv_of_isOpen Metric.isOpen_ball le_rfl
    have hcont : ContinuousOn
        (fun t : ℝ ↦ fderiv ℝ φ (Function.update x j (x j + t * δ))
          (Pi.single j (1 : ℝ) : Fin k → ℝ)) (Set.uIcc (0 : ℝ) 1) :=
      (hfd.comp (by fun_prop)
        ((hmaps_ball.comp hmaps_seg).mono_right
          (Metric.closedBall_subset_ball (by linarith)))).clm_apply continuousOn_const
    refine hcont.congr fun t ht ↦ ?_
    have hmem_t : Function.update x j (x j + t * δ) ∈ Metric.ball xStar (2 * ρ₀) :=
      Metric.closedBall_subset_ball (by linarith) ((hmaps_ball.comp hmaps_seg) ht)
    exact deriv_update_eq_fderiv ((hφ.contDiffAt
      (Metric.isOpen_ball.mem_nhds hmem_t)).differentiableAt (by norm_num))
  have hconst : ∫ _t in (0 : ℝ)..1, fderiv ℝ φ x (Pi.single j (1 : ℝ) : Fin k → ℝ) =
      fderiv ℝ φ x (Pi.single j (1 : ℝ) : Fin k → ℝ) := by simp
  rw [hdslope_int]; conv_lhs => rhs; rw [← hconst]
  rw [← intervalIntegral.integral_sub h1_int intervalIntegrable_const]
  have hle : ∀ t ∈ Ι (0 : ℝ) 1,
      ‖deriv (fun s ↦ φ (Function.update x j s)) (x j + t * δ) -
        fderiv ℝ φ x (Pi.single j (1 : ℝ) : Fin k → ℝ)‖ ≤ L * |δ| := by
    intro t ht; have hmem := (hmaps_ball.comp hmaps_seg) (Set.uIoc_subset_uIcc ht)
    rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
    have hdiff : DifferentiableAt ℝ φ (Function.update x j (x j + t * δ)) :=
      (hφ.contDiffAt (Metric.isOpen_ball.mem_nhds
        (Metric.closedBall_subset_ball (by linarith) hmem))).differentiableAt (by norm_num)
    rw [deriv_update_eq_fderiv hdiff, ← sub_apply]
    calc ‖(fderiv ℝ φ (Function.update x j (x j + t * δ)) - fderiv ℝ φ x)
          (Pi.single j (1 : ℝ) : Fin k → ℝ)‖
        ≤ ‖fderiv ℝ φ (Function.update x j (x j + t * δ)) - fderiv ℝ φ x‖ *
            ‖(Pi.single j (1 : ℝ) : Fin k → ℝ)‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (L * ‖Function.update x j (x j + t * δ) - x‖) * 1 :=
          mul_le_mul (hlip x _ hx_rho₀ hmem) (norm_pi_single_one j) (norm_nonneg _)
            (mul_nonneg hL (norm_nonneg _))
      _ ≤ L * (|t * δ| * 1) * 1 := by
          rw [update_add_eq_add_smul, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (norm_pi_single_one j) (abs_nonneg _)) hL) zero_le_one
      _ = L * (t * |δ|) := by rw [abs_mul, abs_of_nonneg ht.1.le, mul_one, mul_one]
      _ ≤ L * (1 * |δ|) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ht.2 (abs_nonneg _)) hL
      _ = L * |δ| := by ring
  exact (intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1) hle).trans_eq
    (by simp)

/-- Local Q-quadratic convergence of the coordinate-difference Newton–Steffensen system iteration
`PaperLib.NumericalAnalysis.steffensenSystemIter` near a nonsingular root $f(\bar x^*) = \bar 0$. -/
theorem exists_quadratic_convergence_steffensenSystemIter
    {k : ℕ} {f : (Fin k → ℝ) → (Fin k → ℝ)} {g : ℝ → ℝ} {xStar : Fin k → ℝ}
    (hf : ContDiffAt ℝ 2 f xStar) (hg : DifferentiableAt ℝ g 0)
    (hfx : f xStar = 0)
    (hjac : IsUnit (Matrix.of fun i j : Fin k ↦
      deriv (fun t ↦ f (Function.update xStar j t) i) (xStar j)).det)
    (hg0 : g 0 = 0) :
    ∃ r > 0, ∃ C ≥ 0, ∀ x₀ ∈ Metric.closedBall xStar r,
      (∀ n, ‖steffensenSystemIter f g x₀ (n + 1) - xStar‖ ≤
        C * ‖steffensenSystemIter f g x₀ n - xStar‖ ^ 2) ∧
      Filter.Tendsto (steffensenSystemIter f g x₀) Filter.atTop (nhds xStar) := by
  obtain ⟨ρ₀, hρ₀, L_f, hL_f, L_J, hL_J, hf_ball, hlip_f, hlip_J, hquad_f⟩ :=
    exists_closedBall_contDiff_bounds hf
  obtain ⟨r_g, hr_g, G₁, hG₁, hlip_g⟩ := exists_lip_bound_at hg
  set ρ : ℝ := ρ₀ / 2; have hρ : 0 < ρ := half_pos hρ₀
  have hf_diff_star : DifferentiableAt ℝ f xStar := hf.differentiableAt (by norm_num)
  set JStar : Matrix (Fin k) (Fin k) ℝ := jacobianMatrix f xStar
  have hJStar_eq : JStar = Matrix.of fun i j : Fin k ↦
      deriv (fun t ↦ f (Function.update xStar j t) i) (xStar j) := by
    ext i j; dsimp only [JStar]
    rw [Matrix.of_apply, jacobianMatrix_apply, deriv_update_self_apply_eq_fderiv f hf_diff_star]
  have hjac' : IsUnit JStar.det := hJStar_eq ▸ hjac
  set A : (Fin k → ℝ) →L[ℝ] (Fin k → ℝ) := fderiv ℝ f xStar
  set B₀ : (Fin k → ℝ) →L[ℝ] (Fin k → ℝ) := LinearMap.toContinuousLinearMap (Matrix.toLin' JStar⁻¹)
  have hA_eq : A = LinearMap.toContinuousLinearMap (Matrix.toLin' JStar) := by
    ext v i; simp [A, JStar, jacobianMatrix_mulVec]
  have hAB₀ : A.comp B₀ = ContinuousLinearMap.id ℝ (Fin k → ℝ) := by
    ext v i; rw [hA_eq]
    have h1 : (Matrix.toLin' JStar) ((Matrix.toLin' JStar⁻¹) v) =
        (Matrix.toLin' JStar ∘ₗ Matrix.toLin' JStar⁻¹) v := rfl
    change (Matrix.toLin' JStar) ((Matrix.toLin' JStar⁻¹) v) i = v i
    rw [h1, ← Matrix.toLin'_mul, Matrix.mul_nonsing_inv JStar hjac', Matrix.toLin'_one]; rfl
  have hB₀A : B₀.comp A = ContinuousLinearMap.id ℝ (Fin k → ℝ) := by
    ext v i; rw [hA_eq]
    have h1 : (Matrix.toLin' JStar⁻¹) ((Matrix.toLin' JStar) v) =
        (Matrix.toLin' JStar⁻¹ ∘ₗ Matrix.toLin' JStar) v := rfl
    change (Matrix.toLin' JStar⁻¹) ((Matrix.toLin' JStar) v) i = v i
    rw [h1, ← Matrix.toLin'_mul, Matrix.nonsing_inv_mul JStar hjac', Matrix.toLin'_one]; rfl
  let EStar : (Fin k → ℝ) ≃L[ℝ] (Fin k → ℝ) :=
    { toFun := A, invFun := B₀, left_inv := fun v ↦ DFunLike.congr_fun hB₀A v,
      right_inv := fun v ↦ DFunLike.congr_fun hAB₀ v,
      map_add' := A.map_add, map_smul' := A.map_smul,
      continuous_toFun := A.continuous, continuous_invFun := B₀.continuous }
  have hA_inv : A.IsInvertible := ⟨EStar, rfl⟩
  set M : ℝ := max ‖A.inverse‖ 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  set C_J : ℝ := (k : ℝ) * (L_J * G₁ * L_f); have hC_J : 0 ≤ C_J := by positivity
  set C_tot : ℝ := C_J + (k : ℝ) * L_J; have hC_tot : 0 ≤ C_tot := by positivity
  set C : ℝ := 2 * M * (C_J + 2 * L_J); have hC : 0 ≤ C := by positivity
  set r₁ : ℝ := min ρ
    (min (r_g / (L_f + 1)) (min (ρ / (G₁ * L_f + 1)) ((1 / (2 * M)) / (C_tot + 1))))
  have hr₁ : 0 < r₁ := by positivity
  have hstep : ∀ x ∈ Metric.closedBall xStar r₁,
      ‖steffensenSystemStep f g x - xStar‖ ≤ C * ‖x - xStar‖ ^ 2 := by
    intro x hx
    obtain ⟨hx_rho, hx_rho₀, hx_norm, hfx_bound⟩ :=
      closedBall_half_fx_bound hρ₀.le (min_le_left _ _) hlip_f hfx hx
    have hxStar_rho₀ : xStar ∈ Metric.closedBall xStar ρ₀ := Metric.mem_closedBall_self hρ₀.le
    have hx_diff : DifferentiableAt ℝ f x :=
      (hf_ball.contDiffAt (Metric.isOpen_ball.mem_nhds
        (Metric.closedBall_subset_ball (by linarith) hx_rho₀))).differentiableAt (by norm_num)
    have hJ_entry : ∀ i j : Fin k,
        |steffensenJacobian f g x i j - jacobianMatrix f x i j| ≤
          L_J * G₁ * L_f * ‖x - xStar‖ := by
      intro i j; rw [steffensenJacobian_apply, steffensenPartialEst_def]; set δ : ℝ := g (f x i)
      obtain ⟨hδ_bound, hδ_rho⟩ := perturbation_norm_le_of_lip hr_g hG₁ hL_f hρ.le hg0 hlip_g
        ((norm_le_pi_norm (f x) i).trans hfx_bound)
        (hx_norm.trans ((min_le_right _ _).trans (min_le_left _ _)))
        (hx_norm.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
      have hd_upd := dslope_update_sub_fderiv_le hρ₀ hL_J hf_ball hlip_J hx_rho j hδ_rho
      have hcomp_dslope : dslope (fun t ↦ f (Function.update x j t) i) (x j) (x j + δ) =
          (dslope (fun t : ℝ ↦ f (Function.update x j t)) (x j) (x j + δ)) i := by
        rcases eq_or_ne δ 0 with h0 | h0
        · simp [h0, dslope_same, deriv_update_self_eq_fderiv f hx_diff,
            deriv_update_self_apply_eq_fderiv f hx_diff]
        · have hne : x j + δ ≠ x j := fun h ↦ h0 (add_left_cancel (h.trans (add_zero _).symm))
          rw [dslope_of_ne _ hne, dslope_of_ne _ hne, slope_def_field, slope_def_module]
          simp [div_eq_inv_mul]
      rw [jacobianMatrix_apply, hcomp_dslope, ← Pi.sub_apply]
      exact (norm_le_pi_norm _ i).trans (hd_upd.trans
        ((mul_le_mul_of_nonneg_left hδ_bound hL_J).trans_eq (by ring)))
    set J := steffensenJacobian f g x
    set B : (Fin k → ℝ) →L[ℝ] (Fin k → ℝ) := LinearMap.toContinuousLinearMap (Matrix.toLin' J)
    have hBA_norm : ‖B - A‖ ≤ C_tot * ‖x - xStar‖ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hC_tot (norm_nonneg _)) fun v ↦ ?_
      rw [pi_norm_le_iff_of_nonneg (mul_nonneg (mul_nonneg hC_tot (norm_nonneg _)) (norm_nonneg _))]
      intro i
      have hvi : ((B - A) v) i = ∑ j : Fin k, (J i j - JStar i j) * v j := by
        rw [sub_apply, hA_eq]; change (Matrix.toLin' J) v i - (Matrix.toLin' JStar) v i = _
        simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
          ← Finset.sum_sub_distrib, sub_mul]
      rw [Real.norm_eq_abs, hvi]
      calc |∑ j : Fin k, (J i j - JStar i j) * v j|
          ≤ ∑ j : Fin k, |(J i j - JStar i j) * v j| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j : Fin k, (L_J * G₁ * L_f + L_J) * ‖x - xStar‖ * ‖v‖ := by
            refine Finset.sum_le_sum fun j _ ↦ ?_; rw [abs_mul]
            have h2 : |jacobianMatrix f x i j - JStar i j| ≤ L_J * ‖x - xStar‖ := by
              dsimp only [JStar]; rw [jacobianMatrix_apply, jacobianMatrix_apply]
              have hsub_eq : fderiv ℝ f x (Pi.single j (1 : ℝ) : Fin k → ℝ) i -
                  fderiv ℝ f xStar (Pi.single j (1 : ℝ) : Fin k → ℝ) i =
                  ((fderiv ℝ f x - fderiv ℝ f xStar) (Pi.single j (1 : ℝ) : Fin k → ℝ)) i := by
                simp
              rw [hsub_eq]
              exact (norm_le_pi_norm _ i).trans ((ContinuousLinearMap.le_opNorm _ _).trans
                ((mul_le_mul (hlip_J xStar x hxStar_rho₀ hx_rho₀) (norm_pi_single_one j)
                  (norm_nonneg _) (by positivity)).trans_eq (mul_one _)))
            have hij : |J i j - JStar i j| ≤ (L_J * G₁ * L_f + L_J) * ‖x - xStar‖ :=
              (abs_add_le (J i j - jacobianMatrix f x i j)
                (jacobianMatrix f x i j - JStar i j)).trans_eq' (by ring_nf) |>.trans
                ((add_le_add (hJ_entry i j) h2).trans_eq (by ring))
            exact mul_le_mul hij (norm_le_pi_norm v j) (abs_nonneg _)
              (mul_nonneg (by positivity) (norm_nonneg _))
        _ = C_tot * ‖x - xStar‖ * ‖v‖ := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              C_tot, C_J]; ring
    have hM_half : M * ‖B - A‖ ≤ 1 / 2 := by
      have hr_m : r₁ ≤ (1 / (2 * M)) / (C_tot + 1) :=
        (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
      calc M * ‖B - A‖ ≤ M * (C_tot * ‖x - xStar‖) :=
            mul_le_mul_of_nonneg_left hBA_norm hM_pos.le
        _ = C_tot * (M * ‖x - xStar‖) := by ring
        _ ≤ C_tot * (M * ((1 / (2 * M)) / (C_tot + 1))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hx_norm.trans hr_m) hM_pos.le)
              hC_tot
        _ ≤ (C_tot + 1) * (M * ((1 / (2 * M)) / (C_tot + 1))) := by gcongr; linarith
        _ = 1 / 2 := by field_simp
    have hM_lt : M * ‖B - A‖ < 1 := lt_of_le_of_lt hM_half (by norm_num)
    have hB_inv : B.IsInvertible := hA_inv.of_mul_norm_sub_lt (le_max_left _ _) hM_lt
    have hB_norm : ‖B.inverse‖ ≤ 2 * M := by
      have h1 := hA_inv.norm_inverse_le_of_mul_norm_sub_lt (le_max_left _ _) hM_lt
      have hden : 1 / 2 ≤ 1 - M * ‖B - A‖ := by linarith
      calc ‖B.inverse‖ ≤ M / (1 - M * ‖B - A‖) := h1
        _ ≤ M / (1 / 2) := div_le_div_of_nonneg_left hM_pos.le (by norm_num) hden
        _ = 2 * M := by ring
    obtain ⟨e, he⟩ := hB_inv
    have hJJ : J * LinearMap.toMatrix'
        (e.symm : (Fin k → ℝ) ≃L[ℝ] (Fin k → ℝ)).toLinearMap = 1 := by
      have hJ_mat : J = LinearMap.toMatrix' B.toLinearMap := (LinearMap.toMatrix'_toLin' J).symm
      rw [hJ_mat, ← he, ← LinearMap.toMatrix'_comp]
      have hcomp : (e : (Fin k → ℝ) →L[ℝ] (Fin k → ℝ)).toLinearMap ∘ₗ
          (e.symm : (Fin k → ℝ) ≃L[ℝ] (Fin k → ℝ)).toLinearMap = LinearMap.id := by ext v; simp
      rw [hcomp, LinearMap.toMatrix'_id]
    have hJinv_eq : ∀ w : Fin k → ℝ, J⁻¹ *ᵥ w = B.inverse w := by
      intro w; have hinv_e : B.inverse = (e.symm : (Fin k → ℝ) →L[ℝ] (Fin k → ℝ)) := by
        rw [← he, ContinuousLinearMap.inverse_equiv]
      rw [Matrix.inv_eq_right_inv hJJ, hinv_e]; exact LinearMap.toMatrix'_mulVec _ w
    have hstep_eq : steffensenSystemStep f g x - xStar =
        J⁻¹ *ᵥ ((J - jacobianMatrix f x) *ᵥ (x - xStar) +
          (fderiv ℝ f x (x - xStar) - (f x - f xStar))) := by
      rw [steffensenSystemStep_def]; change x - J⁻¹ *ᵥ f x - xStar = _
      rw [← jacobianMatrix_mulVec f x (x - xStar), hfx, sub_zero]
      have hJ_unit : IsUnit J.det := by
        have hdet : J.det *
            (LinearMap.toMatrix'
              (e.symm : (Fin k → ℝ) ≃L[ℝ] (Fin k → ℝ)).toLinearMap).det = 1 := by
          rw [← Matrix.det_mul, hJJ, Matrix.det_one]
        exact isUnit_iff_exists_inv.mpr ⟨_, hdet⟩
      have h1 : J⁻¹ *ᵥ (J *ᵥ (x - xStar)) = x - xStar := by
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul J hJ_unit, Matrix.one_mulVec]
      have h2 : (J - jacobianMatrix f x) *ᵥ (x - xStar) +
          (jacobianMatrix f x *ᵥ (x - xStar) - f x) = J *ᵥ (x - xStar) - f x := by
        rw [Matrix.sub_mulVec]; abel
      rw [h2, Matrix.mulVec_sub, h1]; abel
    have hterm1 : ‖(J - jacobianMatrix f x) *ᵥ (x - xStar)‖ ≤ C_J * ‖x - xStar‖ ^ 2 := by
      rw [pi_norm_le_iff_of_nonneg (mul_nonneg hC_J (sq_nonneg _))]
      intro i; rw [Real.norm_eq_abs, Matrix.mulVec]
      calc |∑ j : Fin k, (J - jacobianMatrix f x) i j * (x - xStar) j|
          ≤ ∑ j : Fin k, |(J - jacobianMatrix f x) i j * (x - xStar) j| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j : Fin k, (L_J * G₁ * L_f * ‖x - xStar‖) * ‖x - xStar‖ := by
            refine Finset.sum_le_sum fun j _ ↦ ?_; rw [abs_mul, Matrix.sub_apply]
            exact mul_le_mul (hJ_entry i j) (norm_le_pi_norm (x - xStar) j) (abs_nonneg _)
              (by positivity)
        _ = C_J * ‖x - xStar‖ ^ 2 := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, C_J]
            ring
    have hterm2 : ‖fderiv ℝ f x (x - xStar) - (f x - f xStar)‖ ≤ 2 * L_J * ‖x - xStar‖ ^ 2 := by
      rw [(by simp only [sub_apply]; abel : fderiv ℝ f x (x - xStar) - (f x - f xStar) =
        (fderiv ℝ f x - fderiv ℝ f xStar) (x - xStar) -
          (f x - f xStar - fderiv ℝ f xStar (x - xStar)))]
      calc ‖(fderiv ℝ f x - fderiv ℝ f xStar) (x - xStar) -
            (f x - f xStar - fderiv ℝ f xStar (x - xStar))‖
          ≤ ‖(fderiv ℝ f x - fderiv ℝ f xStar) (x - xStar)‖ +
              ‖f x - f xStar - fderiv ℝ f xStar (x - xStar)‖ := norm_sub_le _ _
        _ ≤ (L_J * ‖x - xStar‖) * ‖x - xStar‖ + L_J * ‖x - xStar‖ ^ 2 :=
            add_le_add ((ContinuousLinearMap.le_opNorm _ _).trans
              (mul_le_mul_of_nonneg_right (hlip_J xStar x hxStar_rho₀ hx_rho₀) (norm_nonneg _)))
              (hquad_f xStar x hxStar_rho₀ hx_rho₀)
        _ = 2 * L_J * ‖x - xStar‖ ^ 2 := by ring
    rw [hstep_eq, hJinv_eq]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      ((mul_le_mul hB_norm ((norm_add_le _ _).trans (add_le_add hterm1 hterm2))
        (norm_nonneg _) (by positivity)).trans_eq (by simp only [C]; ring))
  obtain ⟨r, hr, hconv⟩ := tendsto_of_quadratic_contraction hr₁ hC hstep
  refine ⟨r, hr, C, hC, fun x₀ hx₀ ↦ ?_⟩
  obtain ⟨_, hquad, htend⟩ := hconv x₀ hx₀
  have hiter_eq : steffensenSystemIter f g x₀ = fun n ↦ (steffensenSystemStep f g)^[n] x₀ :=
    funext (steffensenSystemIter_def f g x₀)
  rw [hiter_eq]; exact ⟨hquad, htend⟩

/-- Local quadratic residual decay $|f(\bar x_{n+1})| \le C |f(\bar x_n)|^2$ and trajectory
convergence to a root of $f$ for the scalar-field Polyak–Steffensen iteration
`PaperLib.NumericalAnalysis.polyakSteffensenIter`. -/
theorem exists_quadratic_residual_polyakSteffensenIter
    {k : ℕ} {f : (Fin k → ℝ) → ℝ} {g : ℝ → ℝ} {xStar : Fin k → ℝ}
    (hf : ContDiffAt ℝ 2 f xStar) (hg : DifferentiableAt ℝ g 0)
    (hfx : f xStar = 0)
    (hgrad : ∃ j : Fin k, deriv (fun t ↦ f (Function.update xStar j t)) (xStar j) ≠ 0)
    (hg0 : g 0 = 0) :
    ∃ r > 0, ∃ C ≥ 0, ∀ x₀ ∈ Metric.closedBall xStar r,
      (∀ n, |f (polyakSteffensenIter f g x₀ (n + 1))| ≤
        C * |f (polyakSteffensenIter f g x₀ n)| ^ 2) ∧
      ∃ xLim, f xLim = 0 ∧
        Filter.Tendsto (polyakSteffensenIter f g x₀) Filter.atTop (nhds xLim) := by
  obtain ⟨ρ₀, hρ₀, L_f, hL_f, L_H, hL_H, hf_ball, hlip_f, hlip_H, hquad_f⟩ :=
    exists_closedBall_contDiff_bounds hf
  obtain ⟨r_g, hr_g, G₁, hG₁, hlip_g⟩ := exists_lip_bound_at hg
  set ρ : ℝ := ρ₀ / 2; have hρ : 0 < ρ := half_pos hρ₀
  have hf_diff_star : DifferentiableAt ℝ f xStar := hf.differentiableAt (by norm_num)
  obtain ⟨j₀, hj₀⟩ := hgrad
  set gStar : Fin k → ℝ := fun j ↦ fderiv ℝ f xStar (Pi.single j (1 : ℝ) : Fin k → ℝ)
  have hj₀' : gStar j₀ ≠ 0 := by
    dsimp only [gStar]; rwa [← deriv_update_self_eq_fderiv f hf_diff_star j₀]
  set SStar : ℝ := ∑ j : Fin k, (gStar j) ^ 2
  have hSStar_pos : 0 < SStar :=
    lt_of_lt_of_le (sq_pos_of_ne_zero hj₀')
      (Finset.single_le_sum (fun j _ ↦ sq_nonneg (gStar j)) (Finset.mem_univ j₀))
  set K_grad : ℝ := L_H + L_H * G₁ * L_f; have hK_grad : 0 ≤ K_grad := by positivity
  set M_grad : ℝ := ∑ j : Fin k, (|gStar j| + 1)
  have hM_grad : 0 ≤ M_grad := Finset.sum_nonneg fun j _ ↦ by positivity
  set C_d : ℝ := (2 / SStar) * M_grad; have hC_d : 0 ≤ C_d := by positivity
  set C : ℝ := (k : ℝ) * L_H * G₁ * C_d + L_H * C_d ^ 2; have hC : 0 ≤ C := by positivity
  set ρ₁ : ℝ := min ρ
    (min (r_g / (L_f + 1)) (min (ρ / (G₁ * L_f + 1))
      (min (1 / (K_grad + 1)) (min ((SStar / 2) / (2 * K_grad * M_grad + 1))
        (ρ / (C_d * L_f + 1))))))
  have hρ₁ : 0 < ρ₁ := by positivity
  have hstep : ∀ x ∈ Metric.closedBall xStar ρ₁,
      |f (polyakSteffensenStep f g x)| ≤ C * |f x| ^ 2 ∧
      ‖polyakSteffensenStep f g x - x‖ ≤ C_d * |f x| := by
    intro x hx
    obtain ⟨hx_rho, hx_rho₀, hx_norm, hfx_bound'⟩ :=
      closedBall_half_fx_bound hρ₀.le (min_le_left _ _) hlip_f hfx hx
    have hxStar_rho₀ : xStar ∈ Metric.closedBall xStar ρ₀ := Metric.mem_closedBall_self hρ₀.le
    have hfx_bound : |f x| ≤ L_f * ‖x - xStar‖ := by simpa [Real.norm_eq_abs] using hfx_bound'
    obtain ⟨hδ_bound, hδ_rho⟩ := perturbation_norm_le_of_lip hr_g hG₁ hL_f hρ.le hg0 hlip_g
      hfx_bound (hx_norm.trans ((min_le_right _ _).trans (min_le_left _ _)))
      (hx_norm.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
    have hδ_fx : |g (f x)| ≤ G₁ * |f x| := by
      have hfx_rg : f x ∈ Metric.closedBall (0 : ℝ) r_g := by
        rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
        exact hfx_bound.trans (mul_div_add_one_le hL_f hr_g.le
          (hx_norm.trans ((min_le_right _ _).trans (min_le_left _ _))))
      simpa [hg0] using hlip_g (f x) hfx_rg
    have hgrad_err : ∀ j : Fin k,
        |steffensenGradEst f g x j - fderiv ℝ f x (Pi.single j (1 : ℝ) : Fin k → ℝ)| ≤
          L_H * G₁ * |f x| := by
      intro j; rw [steffensenGradEst_apply, ← Real.norm_eq_abs]
      exact (dslope_update_sub_fderiv_le hρ₀ hL_H hf_ball hlip_H hx_rho j hδ_rho).trans
        ((mul_le_mul_of_nonneg_left hδ_fx hL_H).trans_eq (by ring))
    have hgrad_star : ∀ j : Fin k,
        |steffensenGradEst f g x j - gStar j| ≤ K_grad * ‖x - xStar‖ := by
      intro j
      have h2 : |fderiv ℝ f x (Pi.single j (1 : ℝ) : Fin k → ℝ) - gStar j| ≤ L_H * ‖x - xStar‖ := by
        simp only [gStar, ← sub_apply]
        exact (ContinuousLinearMap.le_opNorm _ _).trans ((mul_le_mul
          (hlip_H xStar x hxStar_rho₀ hx_rho₀) (norm_pi_single_one j)
          (norm_nonneg _) (by positivity)).trans_eq (mul_one _))
      calc |steffensenGradEst f g x j - gStar j|
          = |(steffensenGradEst f g x j - fderiv ℝ f x (Pi.single j (1 : ℝ) : Fin k → ℝ)) +
              (fderiv ℝ f x (Pi.single j (1 : ℝ) : Fin k → ℝ) - gStar j)| := by ring_nf
        _ ≤ |steffensenGradEst f g x j - fderiv ℝ f x (Pi.single j (1 : ℝ) : Fin k → ℝ)| +
              |fderiv ℝ f x (Pi.single j (1 : ℝ) : Fin k → ℝ) - gStar j| := abs_add_le _ _
        _ ≤ L_H * G₁ * |f x| + L_H * ‖x - xStar‖ := add_le_add (hgrad_err j) h2
        _ ≤ L_H * G₁ * (L_f * ‖x - xStar‖) + L_H * ‖x - xStar‖ := by gcongr
        _ = K_grad * ‖x - xStar‖ := by simp only [K_grad]; ring
    have hgrad_sum_le : ∑ j : Fin k, |steffensenGradEst f g x j| ≤ M_grad := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have h1 : |steffensenGradEst f g x j - gStar j| ≤ 1 := (hgrad_star j).trans
        (mul_div_add_one_le hK_grad zero_le_one (hx_norm.trans ((min_le_right _ _).trans
          ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))))
      have htri := abs_sub_abs_le_abs_sub (steffensenGradEst f g x j) (gStar j)
      linarith
    have hgrad_norm_le : ‖steffensenGradEst f g x‖ ≤ M_grad := by
      rw [pi_norm_le_iff_of_nonneg hM_grad]; intro j
      exact (Finset.single_le_sum (fun i _ ↦ abs_nonneg (steffensenGradEst f g x i))
        (Finset.mem_univ j)).trans hgrad_sum_le
    set S : ℝ := ∑ j : Fin k, (steffensenGradEst f g x j) ^ 2
    have hS_diff : |S - SStar| ≤ SStar / 2 := by
      have hid : S - SStar = ∑ j : Fin k, (steffensenGradEst f g x j - gStar j) *
          (steffensenGradEst f g x j + gStar j) := by
        simp only [S, SStar, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hid]
      calc |∑ j : Fin k, (steffensenGradEst f g x j - gStar j) *
            (steffensenGradEst f g x j + gStar j)|
          ≤ ∑ j : Fin k, |(steffensenGradEst f g x j - gStar j) *
              (steffensenGradEst f g x j + gStar j)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j : Fin k, (K_grad * ‖x - xStar‖) *
              (|steffensenGradEst f g x j| + |gStar j|) := by
            refine Finset.sum_le_sum fun j _ ↦ ?_; rw [abs_mul]
            exact mul_le_mul (hgrad_star j) (abs_add_le _ _) (abs_nonneg _)
              (mul_nonneg hK_grad (norm_nonneg _))
        _ = (K_grad * ‖x - xStar‖) *
              (∑ j : Fin k, |steffensenGradEst f g x j| + ∑ j : Fin k, |gStar j|) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib]
        _ ≤ (K_grad * ‖x - xStar‖) * (M_grad + M_grad) := by
            gcongr; exact Finset.sum_le_sum fun j _ ↦ by linarith
        _ = 2 * K_grad * M_grad * ‖x - xStar‖ := by ring
        _ ≤ SStar / 2 := mul_div_add_one_le (by positivity) (by positivity)
            (hx_norm.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
              ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))))
    have hS_low : SStar / 2 ≤ S := by linarith [(abs_le.mp hS_diff).1]
    have hS_ne : S ≠ 0 := ne_of_gt (by linarith)
    set d : Fin k → ℝ := polyakSteffensenStep f g x - x
    have hd_eq : d = -(f x / S) • steffensenGradEst f g x := by
      dsimp only [d]; rw [polyakSteffensenStep_def]
      change x - (f x / S) • steffensenGradEst f g x - x = _
      rw [sub_eq_add_neg, sub_eq_add_neg, add_right_comm, add_neg_cancel, zero_add, neg_smul]
    have hd_norm : ‖d‖ ≤ C_d * |f x| := by
      rw [hd_eq, norm_smul, Real.norm_eq_abs, abs_neg, abs_div, abs_of_pos (by linarith : 0 < S)]
      calc (|f x| / S) * ‖steffensenGradEst f g x‖
          ≤ (|f x| / (SStar / 2)) * M_grad := mul_le_mul
            (div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hS_low)
            hgrad_norm_le (norm_nonneg _) (by positivity)
        _ = C_d * |f x| := by simp only [C_d]; ring
    have hd_rho : ‖d‖ ≤ ρ := (hd_norm.trans (mul_le_mul_of_nonneg_left hfx_bound hC_d)).trans
      ((by ring_nf : C_d * (L_f * ‖x - xStar‖) = C_d * L_f * ‖x - xStar‖).symm ▸
        mul_div_add_one_le (mul_nonneg hC_d hL_f) hρ.le
          (hx_norm.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
            ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))))))
    have hxd_rho₀ : x + d ∈ Metric.closedBall xStar ρ₀ := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      have hx_norm' : ‖x - xStar‖ ≤ ρ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hx_rho
      calc ‖x + d - xStar‖ = ‖(x - xStar) + d‖ := by abel_nf
        _ ≤ ‖x - xStar‖ + ‖d‖ := norm_add_le _ _
        _ ≤ ρ + ρ := add_le_add hx_norm' hd_rho
        _ = ρ₀ := by simp only [ρ]; ring
    have hquad_d : |f (x + d) - f x - fderiv ℝ f x d| ≤ L_H * ‖d‖ ^ 2 := by
      simpa [add_sub_cancel_left, Real.norm_eq_abs] using hquad_f x (x + d) hx_rho₀ hxd_rho₀
    have hdot_grad : ∑ j : Fin k, steffensenGradEst f g x j * d j = -f x := by
      have h1 : ∑ j : Fin k, steffensenGradEst f g x j * d j =
          -(f x / S) * ∑ j : Fin k, (steffensenGradEst f g x j) ^ 2 := by
        rw [hd_eq, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring
      rw [h1]; change -(f x / S) * S = -f x; rw [neg_mul, div_mul_cancel₀ _ hS_ne]
    have hfd_sum : fderiv ℝ f x d =
        ∑ j : Fin k, fderiv ℝ f x (Pi.single j (1 : ℝ) : Fin k → ℝ) * d j := by
      have hd_pi : d = ∑ j : Fin k, d j • (Pi.single j (1 : ℝ) : Fin k → ℝ) := by
        ext i; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
          mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      conv_lhs => rw [hd_pi, map_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]
    refine ⟨?_, hd_norm⟩
    rw [(by simp [d] : polyakSteffensenStep f g x = x + d)]
    have hsplit : f (x + d) = (f (x + d) - f x - fderiv ℝ f x d) +
        ∑ j : Fin k,
          (fderiv ℝ f x (Pi.single j (1 : ℝ) : Fin k → ℝ) - steffensenGradEst f g x j) * d j := by
      rw [hfd_sum]; simp_rw [sub_mul, Finset.sum_sub_distrib, hdot_grad]; ring
    rw [hsplit]
    have hadd1 := abs_add_le (f (x + d) - f x - fderiv ℝ f x d)
      (∑ j : Fin k,
        (fderiv ℝ f x (Pi.single j (1 : ℝ) : Fin k → ℝ) - steffensenGradEst f g x j) * d j)
    have hsum1 := Finset.abs_sum_le_sum_abs
      (fun j : Fin k ↦
        (fderiv ℝ f x (Pi.single j (1 : ℝ) : Fin k → ℝ) - steffensenGradEst f g x j) * d j)
      Finset.univ
    calc |(f (x + d) - f x - fderiv ℝ f x d) + ∑ j : Fin k,
          (fderiv ℝ f x (Pi.single j (1 : ℝ) : Fin k → ℝ) - steffensenGradEst f g x j) * d j|
        ≤ L_H * ‖d‖ ^ 2 + ∑ j : Fin k,
            |(fderiv ℝ f x (Pi.single j (1 : ℝ) : Fin k → ℝ) -
              steffensenGradEst f g x j) * d j| := by
          linarith
      _ ≤ L_H * (C_d * |f x|) ^ 2 + ∑ _j : Fin k, (L_H * G₁ * |f x|) * (C_d * |f x|) := by
          gcongr with j _; rw [abs_mul, abs_sub_comm]
          exact mul_le_mul (hgrad_err j) ((norm_le_pi_norm d j).trans hd_norm)
            (abs_nonneg _) (by positivity)
      _ = C * |f x| ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, C]; ring
  set r : ℝ := min (ρ₁ / 2)
    (min (1 / (2 * (C * L_f + 1))) ((ρ₁ / 2) / (2 * C_d * L_f + 1)))
  have hr : 0 < r := by positivity
  refine ⟨r, hr, C, hC, fun x₀ hx₀ ↦ ?_⟩
  have hx₀_rho₀ : x₀ ∈ Metric.closedBall xStar ρ₀ := Metric.closedBall_subset_closedBall
    ((min_le_left _ _).trans ((half_le_self hρ₁.le).trans
      ((min_le_left _ _).trans (half_le_self hρ₀.le)))) hx₀
  have hx₀_norm : ‖x₀ - xStar‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hx₀
  have hfx₀_bound : |f x₀| ≤ L_f * ‖x₀ - xStar‖ := by
    simpa [hfx, Real.norm_eq_abs] using hlip_f xStar x₀ (Metric.mem_closedBall_self hρ₀.le) hx₀_rho₀
  have hCLfx₀ : C * |f x₀| ≤ 1 / 2 := by
    have hr1 : r ≤ 1 / (2 * (C * L_f + 1)) := (min_le_right _ _).trans (min_le_left _ _)
    calc C * |f x₀| ≤ C * (L_f * ‖x₀ - xStar‖) := mul_le_mul_of_nonneg_left hfx₀_bound hC
      _ = C * L_f * ‖x₀ - xStar‖ := by ring
      _ ≤ C * L_f * r := mul_le_mul_of_nonneg_left hx₀_norm (mul_nonneg hC hL_f)
      _ ≤ C * L_f * (1 / (2 * (C * L_f + 1))) :=
          mul_le_mul_of_nonneg_left hr1 (mul_nonneg hC hL_f)
      _ ≤ (C * L_f + 1) * (1 / (2 * (C * L_f + 1))) := by gcongr; linarith
      _ = 1 / 2 := by field_simp
  have h2Cdx₀ : 2 * C_d * |f x₀| ≤ ρ₁ / 2 :=
    (mul_le_mul_of_nonneg_left hfx₀_bound (by positivity)).trans
      ((by ring_nf : 2 * C_d * (L_f * ‖x₀ - xStar‖) = 2 * C_d * L_f * ‖x₀ - xStar‖).symm ▸
        mul_div_add_one_le (mul_nonneg (by positivity) hL_f) (by positivity)
          (hx₀_norm.trans ((min_le_right _ _).trans (min_le_right _ _))))
  have hgeom_id : ∀ n, ∑ m ∈ Finset.range n, (1 / 2 : ℝ) ^ m + (1 / 2 : ℝ) ^ n * 2 = 2 := by
    intro n; induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, pow_succ]; linarith [ih]
  have hbound_rho₁ : ∀ n (y : Fin k → ℝ),
      ‖y - xStar‖ ≤ r + C_d * |f x₀| * ∑ m ∈ Finset.range n, (1 / 2 : ℝ) ^ m →
      y ∈ Metric.closedBall xStar ρ₁ := by
    intro n y hy; rw [Metric.mem_closedBall, dist_eq_norm]
    have hgeom : ∑ m ∈ Finset.range n, (1 / 2 : ℝ) ^ m ≤ 2 := by
      linarith [hgeom_id n, pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) n]
    have hr0 : r ≤ ρ₁ / 2 := min_le_left _ _
    calc ‖y - xStar‖ ≤ r + C_d * |f x₀| * ∑ m ∈ Finset.range n, (1 / 2 : ℝ) ^ m := hy
      _ ≤ ρ₁ / 2 + C_d * |f x₀| * 2 := by gcongr
      _ ≤ ρ₁ / 2 + ρ₁ / 2 := by linarith
      _ = ρ₁ := add_halves ρ₁
  have hinv : ∀ n,
      ‖polyakSteffensenIter f g x₀ n - xStar‖ ≤
        r + C_d * |f x₀| * ∑ m ∈ Finset.range n, (1 / 2 : ℝ) ^ m ∧
      |f (polyakSteffensenIter f g x₀ n)| ≤ (1 / 2 : ℝ) ^ n * |f x₀| := by
    intro n; induction n with
    | zero => simpa using hx₀_norm
    | succ n ih =>
      obtain ⟨hf_quad, hd_step⟩ := hstep _ (hbound_rho₁ n _ ih.1)
      rw [polyakSteffensenIter_succ]
      refine ⟨?_, ?_⟩
      · rw [Finset.sum_range_succ, mul_add]
        calc ‖polyakSteffensenStep f g (polyakSteffensenIter f g x₀ n) - xStar‖
            = ‖(polyakSteffensenIter f g x₀ n - xStar) +
                (polyakSteffensenStep f g (polyakSteffensenIter f g x₀ n) -
                  polyakSteffensenIter f g x₀ n)‖ := by abel_nf
          _ ≤ ‖polyakSteffensenIter f g x₀ n - xStar‖ +
                ‖polyakSteffensenStep f g (polyakSteffensenIter f g x₀ n) -
                  polyakSteffensenIter f g x₀ n‖ := norm_add_le _ _
          _ ≤ (r + C_d * |f x₀| * ∑ m ∈ Finset.range n, (1 / 2 : ℝ) ^ m) +
                C_d * ((1 / 2 : ℝ) ^ n * |f x₀|) :=
              add_le_add ih.1 (hd_step.trans (mul_le_mul_of_nonneg_left ih.2 hC_d))
          _ = r + (C_d * |f x₀| * ∑ m ∈ Finset.range n, (1 / 2 : ℝ) ^ m +
                C_d * |f x₀| * (1 / 2 : ℝ) ^ n) := by ring
      · calc |f (polyakSteffensenStep f g (polyakSteffensenIter f g x₀ n))|
            ≤ C * ((1 / 2 : ℝ) ^ n * |f x₀|) ^ 2 :=
              hf_quad.trans (mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (abs_nonneg _) ih.2 2) hC)
          _ = (C * |f x₀|) * ((1 / 2 : ℝ) ^ n * ((1 / 2 : ℝ) ^ n * |f x₀|)) := by ring
          _ ≤ (1 / 2 : ℝ) * (1 * ((1 / 2 : ℝ) ^ n * |f x₀|)) := by
              gcongr; exact pow_le_one₀ (by norm_num) (by norm_num)
          _ = (1 / 2 : ℝ) ^ (n + 1) * |f x₀| := by ring
  refine ⟨fun n ↦ ?_, ?_⟩
  · rw [polyakSteffensenIter_succ]; exact (hstep _ (hbound_rho₁ n _ (hinv n).1)).1
  · have hcauchy : CauchySeq (polyakSteffensenIter f g x₀) := by
      refine cauchySeq_of_le_geometric (1 / 2) (C_d * |f x₀|) (by norm_num) fun n ↦ ?_
      rw [dist_comm, dist_eq_norm, polyakSteffensenIter_succ]
      exact ((hstep _ (hbound_rho₁ n _ (hinv n).1)).2.trans
        (mul_le_mul_of_nonneg_left (hinv n).2 hC_d)).trans_eq (by ring)
    obtain ⟨xLim, hxLim⟩ := cauchySeq_tendsto_of_complete hcauchy
    have hxLim_mem : xLim ∈ Metric.closedBall xStar ρ₁ :=
      Metric.isClosed_closedBall.mem_of_tendsto hxLim
        (Eventually.of_forall fun n ↦ hbound_rho₁ n _ (hinv n).1)
    have hρ₁_le : ρ₁ ≤ ρ := min_le_left _ _
    have hρ_lt : ρ < 2 * ρ₀ := by dsimp only [ρ]; linarith
    have hf_cont : ContinuousAt f xLim :=
      (hf_ball.contDiffAt (Metric.isOpen_ball.mem_nhds
        (Metric.closedBall_subset_ball (lt_of_le_of_lt hρ₁_le hρ_lt) hxLim_mem))).continuousAt
    have hf_tend2 : Tendsto (fun n ↦ f (polyakSteffensenIter f g x₀ n)) atTop (nhds 0) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
        (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
          (by norm_num) (by norm_num)).mul_const |f x₀|)
      simpa [Real.norm_eq_abs] using (hinv n).2
    exact ⟨xLim, tendsto_nhds_unique (hf_cont.tendsto.comp hxLim) hf_tend2, hxLim⟩

end MultidimensionalConvergence

end PaperLib.NumericalAnalysis
