module

public import PaperLib.Geometry.MeanCurvatureBernstein.DeGiorgiRegularity
public import PaperLib.Geometry.MeanCurvatureBernstein.GraphicalHypersurface
import PaperLib.Geometry.MeanCurvatureBernstein.SchauderBootstrap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Topology.MetricSpace.Holder

/-!
# Schauder Elliptic Bootstrap for Weak `C^{1,α}` Minimal Graphs

Upgrades any weak `C^{1,α}` minimal graph `u : ℝⁿ → ℝ` (`n ≥ 1`, `‖∇u‖ ≤ 1/3`)
on `ball 0 (1/2)` to a classical `C⁴` minimal graph on `ball 0 (1/8)`.
-/

public section

open Filter InnerProductSpace MeasureTheory Metric Module Set Topology TopologicalSpace
open TauCeti.PDE
open scoped ContDiff ENNReal Gradient Matrix NNReal RealInnerProductSpace symmDiff

namespace TauCeti

open PaperLib.Geometry.MeanCurvatureBernstein

section MinimalSurfaceMatrix

/-- The minimal surface flux vector `A(p) = (√(1 + ‖p‖²))⁻¹ • p`. -/
private noncomputable def minSurfFlux {m : ℕ}
    (p : EuclideanSpace ℝ (Fin (m + 1))) : EuclideanSpace ℝ (Fin (m + 1)) :=
  (Real.sqrt (1 + ‖p‖ ^ 2))⁻¹ • p

/-- Jacobian matrix `DA(p)` of `A(p) = (√(1 + ‖p‖²))⁻¹ • p`. -/
private noncomputable def minSurfMatrix {m : ℕ}
    (p : EuclideanSpace ℝ (Fin (m + 1))) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  Matrix.of fun i j ↦
    (Real.sqrt (1 + ‖p‖ ^ 2))⁻¹ * (if i = j then 1 else 0) -
      (Real.sqrt (1 + ‖p‖ ^ 2))⁻¹ ^ 3 * (p i * p j)

private lemma minSurfMatrix_mulVec {m : ℕ} (p ξ : EuclideanSpace ℝ (Fin (m + 1))) :
    WithLp.toLp 2 (minSurfMatrix p *ᵥ ξ) =
      (Real.sqrt (1 + ‖p‖ ^ 2))⁻¹ • ξ -
        ((Real.sqrt (1 + ‖p‖ ^ 2))⁻¹ ^ 3 * ⟪p, ξ⟫) • p := by
  ext i
  simp only [minSurfMatrix, Matrix.mulVec, dotProduct, Matrix.of_apply, PiLp.sub_apply,
    PiLp.smul_apply, smul_eq_mul, sub_mul, Finset.sum_sub_distrib,
    PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  have h1 : (∑ j : Fin (m + 1),
      (Real.sqrt (1 + ‖p‖ ^ 2))⁻¹ * (if i = j then 1 else 0) * ξ j) =
      (Real.sqrt (1 + ‖p‖ ^ 2))⁻¹ * ξ i := by
    rw [Finset.sum_eq_single i] <;> simp +contextual [eq_comm]
  have h2 : (∑ j : Fin (m + 1),
      (Real.sqrt (1 + ‖p‖ ^ 2))⁻¹ ^ 3 * (p i * p j) * ξ j) =
      (Real.sqrt (1 + ‖p‖ ^ 2))⁻¹ ^ 3 * (∑ j : Fin (m + 1), ξ j * p j) * p i := by
    rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [h1, h2]

private lemma matrixBilinearForm_minSurfMatrix {m : ℕ}
    (p η ξ : EuclideanSpace ℝ (Fin (m + 1))) :
    matrixBilinearForm (minSurfMatrix p) η ξ =
      (Real.sqrt (1 + ‖p‖ ^ 2))⁻¹ * ⟪η, ξ⟫ -
        (Real.sqrt (1 + ‖p‖ ^ 2))⁻¹ ^ 3 * ⟪p, ξ⟫ * ⟪η, p⟫ := by
  rw [matrixBilinearForm_apply]
  have hdot : η ⬝ᵥ (minSurfMatrix p *ᵥ ξ) =
      ⟪η, WithLp.toLp 2 (minSurfMatrix p *ᵥ ξ)⟫ := by
    rw [PiLp.inner_apply, dotProduct]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [mul_comm]
  rw [hdot, minSurfMatrix_mulVec, inner_sub_right, real_inner_smul_right, real_inner_smul_right]

private lemma minSurfMatrix_elliptic {m : ℕ} {p : EuclideanSpace ℝ (Fin (m + 1))}
    (hp : ‖p‖ ≤ 1 / 3) :
    (∀ ξ : EuclideanSpace ℝ (Fin (m + 1)),
      (1 / 2 : ℝ) * ‖ξ‖ ^ 2 ≤ (minSurfMatrix p).toQuadraticForm' ξ) ∧
    (∀ η ξ : EuclideanSpace ℝ (Fin (m + 1)),
      |η ⬝ᵥ (minSurfMatrix p *ᵥ ξ)| ≤ 2 * ‖η‖ * ‖ξ‖) := by
  let d : ℝ := Real.sqrt (1 + ‖p‖ ^ 2)
  have hd_ge1 : 1 ≤ d := Real.one_le_sqrt.mpr (by nlinarith [sq_nonneg ‖p‖])
  have hd_pos : 0 < d := by linarith
  have hd_sq : d ^ 2 = 1 + ‖p‖ ^ 2 := Real.sq_sqrt (by positivity)
  have hp_sq : ‖p‖ ^ 2 ≤ 1 / 9 := by
    have := pow_le_pow_left₀ (norm_nonneg p) hp 2; norm_num at this; exact this
  have hd_le : d ≤ 10 / 9 := by
    rw [Real.sqrt_le_left (by norm_num)]; nlinarith
  have hd3_le : d ^ 3 ≤ 2 := by
    have : d ^ 3 = d ^ 2 * d := by ring
    rw [this, hd_sq]; nlinarith
  have hd3_inv_ge : (1 / 2 : ℝ) ≤ d⁻¹ ^ 3 := by
    rw [inv_pow, one_div]; exact inv_anti₀ (by positivity) hd3_le
  have hd_inv_le1 : d⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hd_ge1
  constructor
  · intro ξ
    rw [← matrixBilinearForm_self, matrixBilinearForm_minSurfMatrix, real_inner_self_eq_norm_sq,
      real_inner_comm (x := p) (y := ξ)]
    have hcs : ⟪p, ξ⟫ ^ 2 ≤ ‖p‖ ^ 2 * ‖ξ‖ ^ 2 := by
      have h2 := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm p ξ) 2
      rwa [sq_abs, mul_pow] at h2
    have hrewrite : d⁻¹ * ‖ξ‖ ^ 2 - d⁻¹ ^ 3 * ⟪p, ξ⟫ * ⟪p, ξ⟫ =
        d⁻¹ ^ 3 * ((1 + ‖p‖ ^ 2) * ‖ξ‖ ^ 2 - ⟪p, ξ⟫ ^ 2) := by
      have h1 : d⁻¹ = d⁻¹ ^ 3 * (1 + ‖p‖ ^ 2) := by
        rw [← hd_sq]; field_simp [hd_pos.ne']
      nth_rw 1 [h1]; ring
    change (1 / 2 : ℝ) * ‖ξ‖ ^ 2 ≤
      d⁻¹ * ‖ξ‖ ^ 2 - d⁻¹ ^ 3 * ⟪p, ξ⟫ * ⟪p, ξ⟫
    rw [hrewrite]
    have hge1 : ‖ξ‖ ^ 2 ≤ (1 + ‖p‖ ^ 2) * ‖ξ‖ ^ 2 - ⟪p, ξ⟫ ^ 2 := by nlinarith
    calc (1 / 2 : ℝ) * ‖ξ‖ ^ 2 ≤ d⁻¹ ^ 3 * ‖ξ‖ ^ 2 := by gcongr
      _ ≤ d⁻¹ ^ 3 * ((1 + ‖p‖ ^ 2) * ‖ξ‖ ^ 2 - ⟪p, ξ⟫ ^ 2) := by gcongr
  · intro η ξ
    rw [← matrixBilinearForm_apply, matrixBilinearForm_minSurfMatrix]
    change |d⁻¹ * ⟪η, ξ⟫ - d⁻¹ ^ 3 * ⟪p, ξ⟫ * ⟪η, p⟫| ≤
      2 * ‖η‖ * ‖ξ‖
    have h1 : |d⁻¹ * ⟪η, ξ⟫| ≤ ‖η‖ * ‖ξ‖ := by
      rw [abs_mul, abs_of_pos (inv_pos.mpr hd_pos)]
      calc d⁻¹ * |⟪η, ξ⟫| ≤ 1 * (‖η‖ * ‖ξ‖) :=
            mul_le_mul hd_inv_le1 (abs_real_inner_le_norm η ξ) (abs_nonneg _) zero_le_one
        _ = ‖η‖ * ‖ξ‖ := one_mul _
    have h2 : |d⁻¹ ^ 3 * ⟪p, ξ⟫ * ⟪η, p⟫| ≤ ‖η‖ * ‖ξ‖ := by
      rw [abs_mul, abs_mul, abs_of_pos (pow_pos (inv_pos.mpr hd_pos) 3)]
      have hd3_le1 : d⁻¹ ^ 3 ≤ 1 := pow_le_one₀ (inv_nonneg.mpr hd_pos.le) hd_inv_le1
      have h5 : |⟪p, ξ⟫| * |⟪η, p⟫| ≤ ‖p‖ ^ 2 * (‖η‖ * ‖ξ‖) := by
        calc |⟪p, ξ⟫| * |⟪η, p⟫| ≤ (‖p‖ * ‖ξ‖) * (‖η‖ * ‖p‖) :=
              mul_le_mul (abs_real_inner_le_norm p ξ) (abs_real_inner_le_norm η p) (abs_nonneg _)
                (by positivity)
          _ = ‖p‖ ^ 2 * (‖η‖ * ‖ξ‖) := by ring
      calc d⁻¹ ^ 3 * |⟪p, ξ⟫| * |⟪η, p⟫|
          = d⁻¹ ^ 3 * (|⟪p, ξ⟫| * |⟪η, p⟫|) := by ring
        _ ≤ 1 * (1 * (‖η‖ * ‖ξ‖)) := by
            refine mul_le_mul hd3_le1 (h5.trans ?_) (by positivity) zero_le_one
            exact mul_le_mul_of_nonneg_right (by linarith)
              (mul_nonneg (norm_nonneg η) (norm_nonneg ξ))
        _ = ‖η‖ * ‖ξ‖ := by ring
    calc |d⁻¹ * ⟪η, ξ⟫ - d⁻¹ ^ 3 * ⟪p, ξ⟫ * ⟪η, p⟫|
        ≤ |d⁻¹ * ⟪η, ξ⟫| + |d⁻¹ ^ 3 * ⟪p, ξ⟫ * ⟪η, p⟫| := abs_sub _ _
      _ ≤ ‖η‖ * ‖ξ‖ + ‖η‖ * ‖ξ‖ := add_le_add h1 h2
      _ = 2 * ‖η‖ * ‖ξ‖ := by ring

private lemma contDiff_minSurfMatrix_entry {m : ℕ} (i j : Fin (m + 1)) :
    ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin (m + 1)) ↦ minSurfMatrix p i j) := by
  have h1 : ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin (m + 1)) ↦ 1 + ‖p‖ ^ 2) :=
    contDiff_const.add (contDiff_norm_sq ℝ)
  have hsq : ContDiff ℝ ∞
      (fun p : EuclideanSpace ℝ (Fin (m + 1)) ↦ Real.sqrt (1 + ‖p‖ ^ 2)) :=
    h1.sqrt fun p ↦ by positivity
  have hinv : ContDiff ℝ ∞
      (fun p : EuclideanSpace ℝ (Fin (m + 1)) ↦ (Real.sqrt (1 + ‖p‖ ^ 2))⁻¹) :=
    hsq.inv fun p ↦ (Real.sqrt_pos.mpr (by positivity)).ne'
  have hpi : ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin (m + 1)) ↦ p i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  have hpj : ContDiff ℝ ∞ (fun p : EuclideanSpace ℝ (Fin (m + 1)) ↦ p j) :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff
  exact (hinv.mul (contDiff_const (c := if i = j then (1 : ℝ) else 0))).sub
    ((hinv.pow 3).mul (hpi.mul hpj))

private lemma contDiff_matrixBilinearForm_minSurfMatrix (m : ℕ) :
    ContDiff ℝ ∞
      (fun p : EuclideanSpace ℝ (Fin (m + 1)) ↦ matrixBilinearForm (minSurfMatrix p)) := by
  let E := EuclideanSpace ℝ (Fin (m + 1))
  let ι : E →L[ℝ] (E →L[ℝ] ℝ) := (InnerProductSpace.toDual ℝ E).toContinuousLinearMap
  have h1 : ContDiff ℝ ∞ (fun p : E ↦ 1 + ‖p‖ ^ 2) :=
    contDiff_const.add (contDiff_norm_sq ℝ)
  have hinv : ContDiff ℝ ∞ (fun p : E ↦ (Real.sqrt (1 + ‖p‖ ^ 2))⁻¹) :=
    (h1.sqrt fun p ↦ by positivity).inv fun p ↦ (Real.sqrt_pos.mpr (by positivity)).ne'
  have hbil : ContDiff ℝ ∞ (fun p : E ↦
      (Real.sqrt (1 + ‖p‖ ^ 2))⁻¹ • ι -
        (Real.sqrt (1 + ‖p‖ ^ 2))⁻¹ ^ 3 • (ι p).smulRight (ι p)) := by
    have hsm : ContDiff ℝ ∞ (fun p : E ↦ (ι p).smulRight (ι p)) :=
      ((ContinuousLinearMap.smulRightL ℝ E (E →L[ℝ] ℝ)).contDiff.comp ι.contDiff).clm_apply
        ι.contDiff
    exact (hinv.smul contDiff_const).sub ((hinv.pow 3).smul hsm)
  have heq : (fun p : E ↦ matrixBilinearForm (minSurfMatrix p)) =
      fun p : E ↦ (Real.sqrt (1 + ‖p‖ ^ 2))⁻¹ • ι -
        (Real.sqrt (1 + ‖p‖ ^ 2))⁻¹ ^ 3 • (ι p).smulRight (ι p) := by
    have hι (v w : E) : ι v w = ⟪v, w⟫ := InnerProductSpace.toDual_apply_apply
    ext p η ξ
    rw [matrixBilinearForm_minSurfMatrix]
    simp only [sub_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul, hι]
    rw [real_inner_comm p η]; ring
  rw [heq]; exact hbil

private lemma exists_lipschitzOnWith_matrixBilinearForm_minSurfMatrix (m : ℕ) :
    ∃ L : ℝ≥0, LipschitzOnWith L
      (fun p : EuclideanSpace ℝ (Fin (m + 1)) ↦ matrixBilinearForm (minSurfMatrix p))
      (closedBall 0 (1 / 3)) := by
  have hcd := contDiff_matrixBilinearForm_minSurfMatrix m
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (m + 1)))
    (1 / 3)).exists_bound_of_continuousOn (hcd.continuous_fderiv (by simp)).continuousOn
  refine ⟨M.toNNReal, LipschitzOnWith.of_dist_le_mul fun p hp q hq ↦ ?_⟩
  rw [dist_eq_norm, dist_eq_norm]
  have hmv := (convex_closedBall (0 : EuclideanSpace ℝ (Fin (m + 1)))
    (1 / 3)).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun z _ ↦ (hcd.differentiable (by simp) z).hasFDerivAt.hasFDerivWithinAt)
    (fun z hz ↦ (hM z hz).trans (Real.le_coe_toNNReal M)) hq hp
  simpa [norm_sub_rev] using hmv

private lemma matrixBilinearForm_integral_eq {m : ℕ}
    {M : ℝ → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hM : Continuous M)
    (η ξ : EuclideanSpace ℝ (Fin (m + 1))) :
    matrixBilinearForm (Matrix.of fun i j ↦ ∫ s in (0 : ℝ)..1, M s i j) η ξ =
      ∫ s in (0 : ℝ)..1, matrixBilinearForm (M s) η ξ := by
  have hcont (i j : Fin (m + 1)) : Continuous (fun s ↦ η i * (M s i j * ξ j)) :=
    continuous_const.mul
      ((((continuous_apply j).comp ((continuous_apply i).comp hM))).mul continuous_const)
  have hint (i j : Fin (m + 1)) :
      IntervalIntegrable (fun s ↦ η i * (M s i j * ξ j)) volume 0 1 :=
    (hcont i j).intervalIntegrable 0 1
  have hint_sum (i : Fin (m + 1)) :
      IntervalIntegrable (fun s ↦ ∑ j : Fin (m + 1), η i * (M s i j * ξ j)) volume 0 1 :=
    (continuous_finsetSum _ fun j _ ↦ hcont i j).intervalIntegrable 0 1
  simp only [matrixBilinearForm_apply, dotProduct, Matrix.mulVec, Matrix.of_apply, Finset.mul_sum]
  rw [intervalIntegral.integral_finsetSum (f := fun i s ↦ ∑ j, η i * (M s i j * ξ j))
    fun i _ ↦ hint_sum i]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [intervalIntegral.integral_finsetSum (f := fun j s ↦ η i * (M s i j * ξ j))
    fun j _ ↦ hint i j]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const]

private lemma inner_minSurfFlux_sub_eq_matrixBilinearForm {m : ℕ}
    (p q η : EuclideanSpace ℝ (Fin (m + 1))) :
    ⟪minSurfFlux q - minSurfFlux p, η⟫ =
      matrixBilinearForm
        (Matrix.of fun i j ↦ ∫ s in (0 : ℝ)..1, minSurfMatrix ((1 - s) • p + s • q) i j)
        η (q - p) := by
  let γ : ℝ → EuclideanSpace ℝ (Fin (m + 1)) := fun s ↦ (1 - s) • p + s • q
  have hγc : Continuous γ :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  have hγ (s : ℝ) : HasDerivAt γ (q - p) s := by
    have h1 : HasDerivAt (fun t : ℝ ↦ (1 - t) • p) ((-1 : ℝ) • p) s :=
      (((hasDerivAt_const s (1 : ℝ)).fun_sub (hasDerivAt_id s)).smul_const p).congr_deriv
        (by simp)
    have h2 : HasDerivAt (fun t : ℝ ↦ t • q) ((1 : ℝ) • q) s :=
      (hasDerivAt_id s).smul_const q
    exact (h1.fun_add h2).congr_deriv (by rw [neg_one_smul, one_smul, neg_add_eq_sub])
  have hd (s : ℝ) : HasDerivAt (fun t : ℝ ↦ minSurfFlux (γ t))
      (WithLp.toLp 2 (minSurfMatrix (γ s) *ᵥ (q - p))) s := by
    have hns : HasDerivAt (fun t : ℝ ↦ 1 + ‖γ t‖ ^ 2) (2 * ⟪γ s, q - p⟫) s := by
      rw [show (fun t : ℝ ↦ 1 + ‖γ t‖ ^ 2) = fun t ↦ 1 + ⟪γ t, γ t⟫ by
        ext t; rw [real_inner_self_eq_norm_sq]]
      refine ((hasDerivAt_const s (1 : ℝ)).fun_add ((hγ s).inner ℝ (hγ s))).congr_deriv ?_
      rw [zero_add, real_inner_comm (q - p) (γ s)]; ring
    have hsq : HasDerivAt (fun t : ℝ ↦ Real.sqrt (1 + ‖γ t‖ ^ 2))
        (⟪γ s, q - p⟫ / Real.sqrt (1 + ‖γ s‖ ^ 2)) s := by
      have h1 := (Real.hasDerivAt_sqrt (by positivity : 1 + ‖γ s‖ ^ 2 ≠ 0)).comp s hns
      refine h1.congr_deriv ?_
      have hpos : Real.sqrt (1 + ‖γ s‖ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      field_simp [hpos]
    have hinv : HasDerivAt (fun t : ℝ ↦ (Real.sqrt (1 + ‖γ t‖ ^ 2))⁻¹)
        (-((Real.sqrt (1 + ‖γ s‖ ^ 2))⁻¹ ^ 3 * ⟪γ s, q - p⟫)) s := by
      have hpos : Real.sqrt (1 + ‖γ s‖ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      refine (hsq.inv hpos).congr_deriv ?_
      field_simp [hpos]
    refine (hinv.smul (hγ s)).congr_deriv ?_
    have hmul := minSurfMatrix_mulVec (γ s) (q - p)
    rw [show WithLp.toLp 2 (minSurfMatrix (γ s) *ᵥ (q.ofLp - p.ofLp)) =
        WithLp.toLp 2 (minSurfMatrix (γ s) *ᵥ (q - p).ofLp) from rfl, hmul, neg_smul]
    abel
  have hmatc : Continuous (fun s ↦ minSurfMatrix (γ s)) :=
    continuous_pi fun i ↦ continuous_pi fun j ↦
      (contDiff_minSurfMatrix_entry i j).continuous.comp hγc
  have hcont : Continuous fun s : ℝ ↦ WithLp.toLp 2 (minSurfMatrix (γ s) *ᵥ (q - p)) := by
    refine (EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm.continuous.comp
      (continuous_pi fun i ↦ ?_)
    simp only [Matrix.mulVec, dotProduct]
    exact continuous_finsetSum _ fun j _ ↦
      ((continuous_apply j).comp ((continuous_apply i).comp hmatc)).mul continuous_const
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1)
    (fun s _ ↦ hd s) (hcont.intervalIntegrable (μ := volume) 0 1)
  have hγ0 : γ 0 = p := by simp [γ]
  have hγ1 : γ 1 = q := by simp [γ]
  rw [hγ1, hγ0] at hftc
  have hlin := (innerSL ℝ η).intervalIntegral_comp_comm
    (hcont.intervalIntegrable (μ := volume) 0 1)
  rw [hftc] at hlin
  rw [real_inner_comm, ← innerSL_apply_apply ℝ η, ← hlin,
    matrixBilinearForm_integral_eq hmatc]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  rw [innerSL_apply_apply, matrixBilinearForm_apply, PiLp.inner_apply, dotProduct]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [mul_comm]

end MinimalSurfaceMatrix

section StepZero

/-- Continuity of the averaged minimal-surface matrix bilinear form on `ball 0 (3 / 8)`. -/
private lemma continuousOn_avgMinSurfMatrix {m : ℕ}
    {g : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))}
    (hg_c : ContinuousOn g (ball 0 (1 / 2)))
    (hg_bd : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (1 / 2), ‖g x‖ ≤ 1 / 3)
    {e : EuclideanSpace ℝ (Fin (m + 1))} {h : ℝ}
    (hshift : MapsTo (fun x ↦ x + h • e) (ball 0 (3 / 8)) (ball 0 (1 / 2))) :
    ContinuousOn
      (fun x ↦ matrixBilinearForm (Matrix.of fun i j ↦
        ∫ s in (0 : ℝ)..1, minSurfMatrix ((1 - s) • g x + s • g (x + h • e)) i j))
      (ball 0 (3 / 8)) := by
  have hg1_c : ContinuousOn g (ball 0 (3 / 8)) := hg_c.mono (ball_subset_ball (by norm_num))
  have hg2_c : ContinuousOn (fun y ↦ g (y + h • e)) (ball 0 (3 / 8)) :=
    hg_c.comp (continuousOn_id.add continuousOn_const) hshift
  have hseg {x : EuclideanSpace ℝ (Fin (m + 1))} (hx : x ∈ ball 0 (3 / 8))
      {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
      ‖(1 - s) • g x + s • g (x + h • e)‖ ≤ 1 / 3 := by
    have h1 := hg_bd x (ball_subset_ball (by norm_num) hx)
    have h2 := hg_bd _ (hshift hx)
    calc ‖(1 - s) • g x + s • g (x + h • e)‖
        ≤ ‖(1 - s) • g x‖ + ‖s • g (x + h • e)‖ := norm_add_le _ _
      _ = (1 - s) * ‖g x‖ + s * ‖g (x + h • e)‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith [hs.2]),
            Real.norm_of_nonneg hs.1]
      _ ≤ (1 - s) * (1 / 3) + s * (1 / 3) := by
          gcongr
          · linarith [hs.2]
          · exact hs.1
      _ = 1 / 3 := by ring
  have hcont_entry (i j : Fin (m + 1)) :
      ContinuousOn (fun x ↦ ∫ s in (0 : ℝ)..1,
        minSurfMatrix ((1 - s) • g x + s • g (x + h • e)) i j) (ball 0 (3 / 8)) := by
    refine ContinuousOn.congr
      (f := fun x ↦ ∫ s in Ioc (0 : ℝ) 1,
        minSurfMatrix ((1 - s) • g x + s • g (x + h • e)) i j) ?_
      fun x _ ↦ by rw [intervalIntegral.integral_of_le zero_le_one]
    intro x hx
    refine continuousWithinAt_of_dominated
      (bound := fun _ : ℝ ↦ (2 : ℝ))
      (F := fun y s ↦ minSurfMatrix ((1 - s) • g y + s • g (y + h • e)) i j) ?_ ?_ ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with y _
      exact ((contDiff_minSurfMatrix_entry i j).continuous.comp
        (((continuous_const.sub continuous_id).smul continuous_const).add
          (continuous_id.smul continuous_const))).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with y hy
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      have h2 := (minSurfMatrix_elliptic (hseg hy ⟨hs.1.le, hs.2⟩)).2
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
      have heq : dotProduct (EuclideanSpace.single i (1 : ℝ))
          (minSurfMatrix ((1 - s) • g y + s • g (y + h • e)) *ᵥ
            EuclideanSpace.single j (1 : ℝ)) =
          minSurfMatrix ((1 - s) • g y + s • g (y + h • e)) i j := by
        simp [Matrix.mulVec, dotProduct, EuclideanSpace.single]
      rw [heq] at h2
      have hni : ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by simp
      have hnj : ‖EuclideanSpace.single j (1 : ℝ)‖ = 1 := by simp
      rw [hni, hnj, mul_one, mul_one] at h2
      simpa [Real.norm_eq_abs] using h2
    · exact integrableOn_const (by simp)
    · filter_upwards with s
      have hlin : ContinuousWithinAt
          (fun y ↦ (1 - s) • g y + s • g (y + h • e)) (ball 0 (3 / 8)) x :=
        ((hg1_c x hx).const_smul (1 - s)).add ((hg2_c x hx).const_smul s)
      exact (contDiff_minSurfMatrix_entry i j).continuous.continuousAt.comp_continuousWithinAt hlin
  exact continuous_matrixBilinearForm.comp_continuousOn
    (continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦ hcont_entry i j)

/-- Pointwise convergence of the averaged minimal-surface matrix bilinear form as `h → 0`. -/
private lemma tendsto_avgMinSurfMatrix_zero {m : ℕ} {L : ℝ≥0}
    {g : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))}
    (hg_c : ContinuousOn g (ball 0 (1 / 2)))
    (hg_bd : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (1 / 2), ‖g x‖ ≤ 1 / 3)
    (hL : LipschitzOnWith L (fun p ↦ matrixBilinearForm (minSurfMatrix p))
      (closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) (1 / 3)))
    {e : EuclideanSpace ℝ (Fin (m + 1))} {δ : ℝ} (hδ : 0 < δ)
    (hshift : ∀ {h : ℝ}, |h| < δ →
      MapsTo (fun x ↦ x + h • e) (ball 0 (3 / 8)) (ball 0 (1 / 2)))
    {x : EuclideanSpace ℝ (Fin (m + 1))} (hx : x ∈ ball 0 (3 / 8)) :
    Tendsto
      (fun h : ℝ ↦ matrixBilinearForm (Matrix.of fun i j ↦
        ∫ s in (0 : ℝ)..1, minSurfMatrix ((1 - s) • g x + s • g (x + h • e)) i j))
      (𝓝[≠] (0 : ℝ))
      (𝓝 (matrixBilinearForm (minSurfMatrix (g x)))) := by
  have hsmall : ∀ᶠ h in 𝓝[≠] (0 : ℝ), |h| < δ :=
    ((continuous_abs.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds).eventually
      (Iio_mem_nhds (by simpa using hδ))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (g := fun h : ℝ ↦ (L : ℝ) * ‖g (x + h • e) - g x‖)
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ ?_
  · filter_upwards [hsmall] with h hh
    refine ContinuousLinearMap.opNorm_le_bound₂ _ (by positivity) fun η ξ ↦ ?_
    have hmat_c : Continuous (fun s : ℝ ↦
        minSurfMatrix ((1 - s) • g x + s • g (x + h • e))) :=
      continuous_pi fun i ↦ continuous_pi fun j ↦
        (contDiff_minSurfMatrix_entry i j).continuous.comp
          (((continuous_const.sub continuous_id).smul continuous_const).add
            (continuous_id.smul continuous_const))
    have hint : IntervalIntegrable
        (fun s ↦ matrixBilinearForm
          (minSurfMatrix ((1 - s) • g x + s • g (x + h • e))) η ξ) volume 0 1 :=
      (((continuous_matrixBilinearForm.comp hmat_c).clm_apply
        continuous_const).clm_apply continuous_const).intervalIntegrable 0 1
    rw [FunLike.coe_sub, Pi.sub_apply, FunLike.coe_sub, Pi.sub_apply,
      matrixBilinearForm_integral_eq hmat_c,
      show matrixBilinearForm (minSurfMatrix (g x)) η ξ =
        ∫ _ in (0 : ℝ)..1, matrixBilinearForm (minSurfMatrix (g x)) η ξ by simp,
      ← intervalIntegral.integral_sub hint intervalIntegrable_const]
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun s ↦ matrixBilinearForm
        (minSurfMatrix ((1 - s) • g x + s • g (x + h • e))) η ξ -
        matrixBilinearForm (minSurfMatrix (g x)) η ξ)
      (C := (L : ℝ) * ‖g (x + h • e) - g x‖ * ‖η‖ * ‖ξ‖) fun s hs ↦ by
        rw [uIoc_of_le zero_le_one] at hs
        let ps := (1 - s) • g x + s • g (x + h • e)
        have hps : ps ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) (1 / 3) := by
          rw [mem_closedBall_zero_iff]
          have h1 := hg_bd x (ball_subset_ball (by norm_num) hx)
          have h2 := hg_bd _ (hshift hh hx)
          calc ‖ps‖ ≤ ‖(1 - s) • g x‖ + ‖s • g (x + h • e)‖ := norm_add_le _ _
            _ = (1 - s) * ‖g x‖ + s * ‖g (x + h • e)‖ := by
                rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith [hs.2]),
                  Real.norm_of_nonneg hs.1.le]
            _ ≤ (1 - s) * (1 / 3) + s * (1 / 3) := by
                gcongr
                · linarith [hs.2]
                · exact hs.1.le
            _ = 1 / 3 := by ring
        have hp0 : g x ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) (1 / 3) := by
          rw [mem_closedBall_zero_iff]; exact hg_bd x (ball_subset_ball (by norm_num) hx)
        have hlip := hL.dist_le_mul ps hps (g x) hp0
        rw [dist_eq_norm, dist_eq_norm] at hlip
        have hdiff_p : ‖ps - g x‖ ≤ ‖g (x + h • e) - g x‖ := by
          have hre : ps - g x = s • (g (x + h • e) - g x) := by dsimp only [ps]; module
          rw [hre, norm_smul, Real.norm_of_nonneg hs.1.le]
          exact mul_le_of_le_one_left (norm_nonneg _) hs.2
        have hop : ‖matrixBilinearForm (minSurfMatrix ps) -
            matrixBilinearForm (minSurfMatrix (g x))‖ ≤
            (L : ℝ) * ‖g (x + h • e) - g x‖ :=
          hlip.trans (mul_le_mul_of_nonneg_left hdiff_p L.coe_nonneg)
        calc ‖matrixBilinearForm (minSurfMatrix ps) η ξ -
              matrixBilinearForm (minSurfMatrix (g x)) η ξ‖
            = ‖(matrixBilinearForm (minSurfMatrix ps) -
                matrixBilinearForm (minSurfMatrix (g x))) η ξ‖ := by simp
          _ ≤ ‖matrixBilinearForm (minSurfMatrix ps) -
                matrixBilinearForm (minSurfMatrix (g x))‖ * ‖η‖ * ‖ξ‖ :=
              ContinuousLinearMap.le_opNorm₂ _ η ξ
          _ ≤ ((L : ℝ) * ‖g (x + h • e) - g x‖) * ‖η‖ * ‖ξ‖ :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hop (norm_nonneg η)) (norm_nonneg ξ)
    simpa using h1
  · have hg_lim : Tendsto (fun h : ℝ ↦ g (x + h • e)) (𝓝[≠] (0 : ℝ)) (𝓝 (g x)) :=
      (hg_c.continuousAt
        (isOpen_ball.mem_nhds (ball_subset_ball (by norm_num) hx))).tendsto.comp <| by
          simpa using (tendsto_const_nhds (x := x)).add
            (((continuous_id.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds).smul_const e)
    simpa using (hg_lim.sub (tendsto_const_nhds (x := g x))).norm.const_mul (L : ℝ)

/-- Pointwise/DCT passage `h → 0` in the difference-quotient PDE to obtain the homogeneous
linear divergence-form PDE for every first partial `∂_l u`. -/
private lemma c2_alpha_pde_limit {m : ℕ} {L : ℝ≥0}
    {u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hu_cd : ContDiffOn ℝ 1 u (ball 0 (1 / 2)))
    (hu_grad : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (1 / 2),
      ‖∇ u x‖ ≤ 1 / 3)
    (hgrad_u_c : ContinuousOn (∇ u) (ball 0 (1 / 2)))
    (hu_cd2 : ContDiffOn ℝ 2 u (ball 0 (3 / 8)))
    (hgrad_u_cd1 : ContDiffOn ℝ 1 (∇ u) (ball 0 (3 / 8)))
    (hL : LipschitzOnWith L (fun p ↦ matrixBilinearForm (minSurfMatrix p))
      (closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) (1 / 3)))
    (l : Fin (m + 1))
    (hweak_h : ∀ h : ℝ, h ≠ 0 → |h| < 1 / 16 →
      ∀ {φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ},
        ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ ball 0 (7 / 16) →
      ∫ x in ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (7 / 16),
        matrixBilinearForm
          (Matrix.of fun i j ↦ ∫ s in (0 : ℝ)..1,
            minSurfMatrix ((1 - s) • ∇ u x +
              s • ∇ u (x + h • EuclideanSpace.single l 1)) i j)
          (∇ φ x)
          (∇ (fun y ↦ h⁻¹ * (u (y + h • EuclideanSpace.single l 1) - u y)) x) = 0)
    {φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} (hφ_cd : ContDiff ℝ 1 φ)
    (hφ_hc : HasCompactSupport φ) (hφ_supp : tsupport φ ⊆ ball 0 (3 / 8)) :
    ∫ x in ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (3 / 8),
      matrixBilinearForm (minSurfMatrix (∇ u x)) (∇ φ x)
        (∇ (fun y ↦ fderiv ℝ u y (EuclideanSpace.single l 1)) x) = 0 := by
  let e : EuclideanSpace ℝ (Fin (m + 1)) := EuclideanSpace.single l 1
  have he : ‖e‖ = 1 := by simp [e]
  obtain ⟨r_φ, hr_φ_lt, hr_φ_sub⟩ :
      ∃ r_φ : ℝ, r_φ < 3 / 8 ∧ tsupport φ ⊆ ball 0 r_φ := by
    by_cases hne : (tsupport φ).Nonempty
    · obtain ⟨xm, hxm_mem, hxm_max⟩ :=
        hφ_hc.isCompact.exists_isMaxOn hne continuous_norm.continuousOn
      have hxm_lt : ‖xm‖ < 3 / 8 := mem_ball_zero_iff.mp (hφ_supp hxm_mem)
      refine ⟨(‖xm‖ + 3 / 8) / 2, by linarith, fun x hx ↦ ?_⟩
      rw [mem_ball_zero_iff]; have hle : ‖x‖ ≤ ‖xm‖ := hxm_max hx; linarith
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      exact ⟨3 / 16, by norm_num, by simp [hne]⟩
  let δ : ℝ := min ((3 / 8 - r_φ) / 2) (1 / 32)
  have hδ_pos : 0 < δ := lt_min (by linarith) (by norm_num)
  let r_φ' : ℝ := (r_φ + 3 / 8) / 2
  have hr_φ'_lt : r_φ' < 3 / 8 := by dsimp only [r_φ']; linarith
  have hgrad_φ_c : Continuous (∇ φ) :=
    (InnerProductSpace.toDual ℝ _).symm.continuous.comp (hφ_cd.continuous_fderiv one_ne_zero)
  obtain ⟨Mφ0, hMφ0⟩ := hφ_hc.isCompact.exists_bound_of_continuousOn hgrad_φ_c.continuousOn
  let Mφ : ℝ := max Mφ0 0
  have hMφ_bd (x : EuclideanSpace ℝ (Fin (m + 1))) : ‖∇ φ x‖ ≤ Mφ := by
    by_cases hx : x ∈ tsupport φ
    · exact (hMφ0 x hx).trans (le_max_left _ _)
    · rw [gradient_of_notMem_tsupport hx, norm_zero]; exact le_max_right _ _
  obtain ⟨_, ⟨MD2u, hMD2u_nn, hMD2u⟩, _⟩ :=
    holderOnWith_of_contDiffOn_ball (α := (1 : ℝ≥0)) hr_φ'_lt le_rfl hgrad_u_cd1
  have hshift_φ' {h : ℝ} (hh : |h| < δ) :
      MapsTo (fun x ↦ x + h • e) (ball 0 r_φ) (ball 0 r_φ') := by
    intro x hx; rw [mem_ball_zero_iff] at hx ⊢
    have hh1 : |h| < (3 / 8 - r_φ) / 2 := hh.trans_le (min_le_left _ _)
    calc ‖x + h • e‖ ≤ ‖x‖ + ‖h • e‖ := norm_add_le _ _
      _ = ‖x‖ + |h| := by rw [norm_smul, Real.norm_eq_abs, he, mul_one]
      _ < r_φ' := by dsimp only [r_φ']; linarith
  have hshift_half {h : ℝ} (hh : |h| < δ) :
      MapsTo (fun x ↦ x + h • e) (ball 0 (3 / 8)) (ball 0 (1 / 2)) := by
    intro x hx; rw [mem_ball_zero_iff] at hx ⊢
    have hh2 : |h| < 1 / 32 := hh.trans_le (min_le_right _ _)
    calc ‖x + h • e‖ ≤ ‖x‖ + ‖h • e‖ := norm_add_le _ _
      _ = ‖x‖ + |h| := by rw [norm_smul, Real.norm_eq_abs, he, mul_one]
      _ < 1 / 2 := by linarith
  let ah : ℝ → EuclideanSpace ℝ (Fin (m + 1)) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
    fun h x ↦ Matrix.of fun i j ↦
      ∫ s in (0 : ℝ)..1, minSurfMatrix ((1 - s) • ∇ u x + s • ∇ u (x + h • e)) i j
  let lhs_h : ℝ → EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun h x ↦
    matrixBilinearForm (ah h x) (∇ φ x) (∇ (fun y ↦ h⁻¹ * (u (y + h • e) - u y)) x)
  have hsmall_δ : ∀ᶠ h in 𝓝[≠] (0 : ℝ), |h| < δ :=
    ((continuous_abs.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds).eventually
      (Iio_mem_nhds (by simpa using hδ_pos))
  have hzero_ev : ∀ᶠ h in 𝓝[≠] (0 : ℝ),
      ∫ x in ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (3 / 8), lhs_h h x = 0 := by
    filter_upwards [hsmall_δ, self_mem_nhdsWithin] with h hh (hh0 : h ≠ 0)
    have hh16 : |h| < 1 / 16 := (hh.trans_le (min_le_right _ _)).trans (by norm_num)
    have h1 := hweak_h h hh0 hh16 hφ_cd hφ_hc
      (hφ_supp.trans (ball_subset_ball (by norm_num : (3 / 8 : ℝ) ≤ 7 / 16)))
    rw [← h1]
    exact (setIntegral_eq_of_subset_compl_eq_zero (μ := volume) (f := lhs_h h)
      (ball_subset_ball (by norm_num : (3 / 8 : ℝ) ≤ 7 / 16)) fun x hx ↦ by
        simp [lhs_h, gradient_of_notMem_tsupport fun hm ↦ hx (hφ_supp hm)]).symm
  have hgrad_dq {h : ℝ} (hh : |h| < δ) {x : EuclideanSpace ℝ (Fin (m + 1))}
      (hx : x ∈ ball 0 (3 / 8)) :
      ∇ (fun y ↦ h⁻¹ * (u (y + h • e) - u y)) x =
        h⁻¹ • (∇ u (x + h • e) - ∇ u x) :=
    gradient_diffQuot_eq
      ((hu_cd.differentiableOn one_ne_zero).differentiableAt
        (isOpen_ball.mem_nhds (ball_subset_ball (by norm_num) hx)))
      ((hu_cd.differentiableOn one_ne_zero).differentiableAt
        (isOpen_ball.mem_nhds (hshift_half hh hx)))
  have htend_L : Tendsto (fun h ↦ ∫ x in ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (3 / 8),
      lhs_h h x) (𝓝[≠] (0 : ℝ))
      (𝓝 (∫ x in ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (3 / 8),
        matrixBilinearForm (minSurfMatrix (∇ u x)) (∇ φ x)
          (∇ (fun y ↦ fderiv ℝ u y e) x))) := by
    let boundL : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun _ ↦ 2 * Mφ * MD2u
    refine tendsto_integral_filter_of_dominated_convergence boundL ?_ ?_
      (integrableOn_const (measure_ball_lt_top (x := 0) (r := (3 / 8 : ℝ))).ne) ?_
    · filter_upwards [hsmall_δ] with h hh
      have hah_cont : ContinuousOn (fun x ↦ matrixBilinearForm (ah h x)) (ball 0 (3 / 8)) :=
        continuousOn_avgMinSurfMatrix hgrad_u_c hu_grad (hshift_half hh)
      have hcont : ContinuousOn (lhs_h h) (ball 0 (3 / 8)) := by
        refine ((hah_cont.clm_apply hgrad_φ_c.continuousOn).clm_apply
          (((hgrad_u_c.comp (continuous_id.add continuous_const).continuousOn
            (hshift_half hh)).sub (hgrad_u_c.mono (ball_subset_ball (by norm_num)))).const_smul
              h⁻¹)).congr
          fun x hx ↦ by dsimp only [lhs_h]; rw [hgrad_dq hh hx]; rfl
      exact hcont.aestronglyMeasurable measurableSet_ball
    · filter_upwards [hsmall_δ, self_mem_nhdsWithin] with h hh (hh0 : h ≠ 0)
      filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
      by_cases hxφ : x ∈ tsupport φ
      · have hxh_φ' := hshift_φ' hh (hr_φ_sub hxφ)
        have hmv := (convex_ball (0 : EuclideanSpace ℝ (Fin (m + 1)))
          r_φ').norm_image_sub_le_of_norm_fderivWithin_le
          (fun z hz ↦ (hgrad_u_cd1.differentiableOn one_ne_zero z
            (ball_subset_ball hr_φ'_lt.le hz)).mono (ball_subset_ball hr_φ'_lt.le))
          (fun z hz ↦ by rw [fderivWithin_of_isOpen isOpen_ball hz]; exact hMD2u z hz)
          (ball_subset_ball (by dsimp only [r_φ']; linarith) (hr_φ_sub hxφ)) hxh_φ'
        rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, he, mul_one] at hmv
        have hbd_dq : ‖h⁻¹ • (∇ u (x + h • e) - ∇ u x)‖ ≤ MD2u := by
          rw [norm_smul, Real.norm_eq_abs, abs_inv]
          calc |h|⁻¹ * ‖∇ u (x + h • e) - ∇ u x‖ ≤ |h|⁻¹ * (MD2u * |h|) :=
                mul_le_mul_of_nonneg_left hmv (inv_nonneg.mpr (abs_nonneg _))
            _ = MD2u := by field_simp [abs_ne_zero.mpr hh0]
        have hmat_c : Continuous (fun s : ℝ ↦
            minSurfMatrix ((1 - s) • ∇ u x + s • ∇ u (x + h • e))) :=
          continuous_pi fun i ↦ continuous_pi fun j ↦
            (contDiff_minSurfMatrix_entry i j).continuous.comp
              (((continuous_const.sub continuous_id).smul continuous_const).add
                (continuous_id.smul continuous_const))
        dsimp only [lhs_h, boundL]
        rw [hgrad_dq hh hx, matrixBilinearForm_integral_eq hmat_c]
        have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (C := 2 * Mφ * MD2u)
          (f := fun s ↦ matrixBilinearForm
            (minSurfMatrix ((1 - s) • ∇ u x + s • ∇ u (x + h • e))) (∇ φ x)
            (h⁻¹ • (∇ u (x + h • e) - ∇ u x)))
          fun s hs ↦ by
            rw [uIoc_of_le zero_le_one] at hs
            rw [Real.norm_eq_abs, matrixBilinearForm_apply]
            have hseg : ‖(1 - s) • ∇ u x + s • ∇ u (x + h • e)‖ ≤ 1 / 3 := by
              have h1 := hu_grad x (ball_subset_ball (by norm_num) hx)
              have h2 := hu_grad _ (hshift_half hh hx)
              calc ‖(1 - s) • ∇ u x + s • ∇ u (x + h • e)‖
                  ≤ ‖(1 - s) • ∇ u x‖ + ‖s • ∇ u (x + h • e)‖ := norm_add_le _ _
                _ = (1 - s) * ‖∇ u x‖ + s * ‖∇ u (x + h • e)‖ := by
                    rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith [hs.2]),
                      Real.norm_of_nonneg hs.1.le]
                _ ≤ (1 - s) * (1 / 3) + s * (1 / 3) := by
                    gcongr
                    · linarith [hs.2]
                    · exact hs.1.le
                _ = 1 / 3 := by ring
            have h2 := (minSurfMatrix_elliptic hseg).2
              (∇ φ x) (h⁻¹ • (∇ u (x + h • e) - ∇ u x))
            have hMφ_nn : 0 ≤ Mφ := le_max_right _ _
            have hmul : 2 * ‖∇ φ x‖ * ‖h⁻¹ • (∇ u (x + h • e) - ∇ u x)‖ ≤
                2 * Mφ * MD2u :=
              mul_le_mul (mul_le_mul_of_nonneg_left (hMφ_bd x) (by norm_num))
                hbd_dq (norm_nonneg _) (by positivity)
            exact h2.trans hmul
        simpa using h1
      · dsimp only [lhs_h, boundL]
        rw [gradient_of_notMem_tsupport hxφ, map_zero, zero_apply, norm_zero]
        have : 0 ≤ Mφ := le_max_right _ _; positivity
    · filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
      by_cases hxφ : x ∈ tsupport φ
      · have ha_lim : Tendsto (fun h : ℝ ↦ matrixBilinearForm (ah h x)) (𝓝[≠] (0 : ℝ))
            (𝓝 (matrixBilinearForm (minSurfMatrix (∇ u x)))) :=
          tendsto_avgMinSurfMatrix_zero hgrad_u_c hu_grad hL hδ_pos (fun hh ↦ hshift_half hh) hx
        have h2 : Tendsto (fun h : ℝ ↦ h⁻¹ • (∇ u (x + h • e) - ∇ u x))
            (𝓝[≠] (0 : ℝ)) (𝓝 (∇ (fun y ↦ fderiv ℝ u y e) x)) := by
          rw [← fderiv_gradient_eq_gradient_fderiv isOpen_ball hu_cd2 hx e]
          exact tendsto_diffQuot_of_differentiableAt
            ((hgrad_u_cd1.differentiableOn one_ne_zero).differentiableAt (isOpen_ball.mem_nhds hx))
        have h1_lim : Tendsto (fun h : ℝ ↦ matrixBilinearForm (ah h x) (∇ φ x))
            (𝓝[≠] (0 : ℝ))
            (𝓝 (matrixBilinearForm (minSurfMatrix (∇ u x)) (∇ φ x))) :=
          (isBoundedBilinearMap_apply.continuous.tendsto _).comp
            (ha_lim.prodMk_nhds tendsto_const_nhds)
        have hprod := (isBoundedBilinearMap_apply.continuous.tendsto _).comp
          (h1_lim.prodMk_nhds h2)
        refine hprod.congr' ?_
        filter_upwards [hsmall_δ] with h hh
        dsimp only [lhs_h, Function.comp_def]; rw [hgrad_dq hh hx]
      · simp [lhs_h, gradient_of_notMem_tsupport hxφ]
  exact tendsto_nhds_unique (htend_L.congr' hzero_ev) tendsto_const_nhds

/-- Step 0: upgrades a weak `C^{1,α}` minimal graph to `C^{2,α}` with `graphMeanCurvature u = 0`
and homogeneous linear divergence-form weak PDE for every partial `∂_l u`. -/
private lemma c2_alpha_and_pde_of_weak_minimal {m : ℕ} {α Ku : ℝ≥0} (hα : 0 < α)
    (hα1 : α < 1) {u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hu_cd : ContDiffOn ℝ 1 u (ball 0 (1 / 2)))
    (hu_grad : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (1 / 2),
      ‖∇ u x‖ ≤ 1 / 3)
    (hu_hold : HolderOnWith Ku α (∇ u) (ball 0 (1 / 2)))
    (hweak : ∀ {φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ},
      ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ ball 0 (1 / 2) →
      ∫ x in ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (1 / 2),
        ⟪minSurfFlux (∇ u x), ∇ φ x⟫ = 0) :
    ContDiffOn ℝ 2 u (ball 0 (3 / 8)) ∧
    (∃ K₂ : ℝ≥0, HolderOnWith K₂ α (fderiv ℝ (fderiv ℝ u)) (ball 0 (3 / 8))) ∧
    (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (3 / 8), graphMeanCurvature u x = 0) ∧
    (∀ l : Fin (m + 1), ∀ {φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ},
      ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ ball 0 (3 / 8) →
      ∫ x in ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (3 / 8),
        matrixBilinearForm (minSurfMatrix (∇ u x)) (∇ φ x)
          (∇ (fun y ↦ fderiv ℝ u y (EuclideanSpace.single l 1)) x) = 0) := by
  obtain ⟨L, hL⟩ := exists_lipschitzOnWith_matrixBilinearForm_minSurfMatrix m
  have hu_fderiv_bd (x : EuclideanSpace ℝ (Fin (m + 1))) (hx : x ∈ ball 0 (1 / 2)) :
      ‖fderiv ℝ u x‖ ≤ 1 / 3 := by
    have heq : ‖fderiv ℝ u x‖ = ‖∇ u x‖ := by
      change ‖fderiv ℝ u x‖ = ‖(InnerProductSpace.toDual ℝ _).symm (fderiv ℝ u x)‖
      rw [LinearIsometryEquiv.norm_map]
    rw [heq]; exact hu_grad x hx
  have hu_fderiv_hold : HolderOnWith Ku α (fderiv ℝ u) (ball 0 (1 / 2)) := by
    have heq : fderiv ℝ u = (InnerProductSpace.toDual ℝ _) ∘ ∇ u := by
      ext x v; simp [gradient]
    rw [heq]; exact (InnerProductSpace.toDual ℝ _).isometry.comp_holderOnWith hu_hold
  have hgrad_u_c : ContinuousOn (∇ u) (ball 0 (1 / 2)) :=
    (InnerProductSpace.toDual ℝ _).symm.continuous.comp_continuousOn
      (hu_cd.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl)
  have hstep (l : Fin (m + 1)) :
      let e : EuclideanSpace ℝ (Fin (m + 1)) := EuclideanSpace.single l 1
      let uh : ℝ → EuclideanSpace ℝ (Fin (m + 1)) → ℝ :=
        fun h x ↦ h⁻¹ * (u (x + h • e) - u x)
      let ah : ℝ → EuclideanSpace ℝ (Fin (m + 1)) →
          Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
        fun h x ↦ Matrix.of fun i j ↦
          ∫ s in (0 : ℝ)..1, minSurfMatrix ((1 - s) • ∇ u x + s • ∇ u (x + h • e)) i j
      ContDiffOn ℝ 1 (fun x ↦ fderiv ℝ u x e) (ball 0 (3 / 8)) ∧
      (∃ K : ℝ≥0, HolderOnWith K α
        (fderiv ℝ (fun x ↦ fderiv ℝ u x e)) (ball 0 (3 / 8))) ∧
      (∀ h : ℝ, h ≠ 0 → |h| < 1 / 16 →
        ∀ {φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ},
          ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ ball 0 (7 / 16) →
          ∫ x in ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (7 / 16),
            matrixBilinearForm (ah h x) (∇ φ x) (∇ (uh h) x) = 0) := by
    intro e uh ah
    have he : ‖e‖ = 1 := by simp [e]
    have hweak_h (h : ℝ) (hh0 : h ≠ 0) (hh : |h| < 1 / 16)
        {φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} (hφ_cd : ContDiff ℝ 1 φ)
        (hφ_hc : HasCompactSupport φ) (hφ_supp : tsupport φ ⊆ ball 0 (7 / 16)) :
        ∫ x in ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (7 / 16),
          matrixBilinearForm (ah h x) (∇ φ x) (∇ (uh h) x) = 0 := by
      let φs : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun y ↦ φ (y - h • e)
      have hφs_cd : ContDiff ℝ 1 φs := hφ_cd.comp (contDiff_id.sub contDiff_const)
      have hφs_supp_eq : tsupport φs ⊆ (· + h • e) '' tsupport φ := by
        have hcl : IsClosed ((· + h • e) '' tsupport φ) :=
          (hφ_hc.isCompact.image (continuous_id.add continuous_const)).isClosed
        exact closure_minimal
          (fun y hy ↦ ⟨y - h • e, subset_tsupport φ hy, sub_add_cancel _ _⟩) hcl
      have hφs_hc : HasCompactSupport φs :=
        (hφ_hc.isCompact.image (continuous_id.add continuous_const)).of_isClosed_subset
          (isClosed_tsupport φs) hφs_supp_eq
      have hφs_ball : tsupport φs ⊆ ball 0 (1 / 2) := by
        intro y hy
        obtain ⟨z, hz, rfl⟩ := hφs_supp_eq hy
        have hz_m : ‖z‖ < 7 / 16 := mem_ball_zero_iff.mp (hφ_supp hz)
        rw [mem_ball_zero_iff]
        calc ‖z + h • e‖ ≤ ‖z‖ + ‖h • e‖ := norm_add_le _ _
          _ = ‖z‖ + |h| := by rw [norm_smul, Real.norm_eq_abs, he, mul_one]
          _ < 1 / 2 := by linarith
      have hgrad_φs (x : EuclideanSpace ℝ (Fin (m + 1))) : ∇ φs (x + h • e) = ∇ φ x := by
        have h1 : HasFDerivAt (fun y ↦ y - h • e)
            (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (m + 1)))) (x + h • e) :=
          (hasFDerivAt_id _).sub_const _
        have h2 : HasFDerivAt φ (fderiv ℝ φ x) ((x + h • e) - h • e) := by
          rw [add_sub_cancel_right]; exact (hφ_cd.differentiable one_ne_zero x).hasFDerivAt
        have h3 : HasFDerivAt φs (fderiv ℝ φ x) (x + h • e) := by
          simpa [φs, Function.comp_def] using h2.comp (x + h • e) h1
        change (InnerProductSpace.toDual ℝ _).symm (fderiv ℝ φs (x + h • e)) =
          (InnerProductSpace.toDual ℝ _).symm (fderiv ℝ φ x)
        rw [h3.fderiv]
      have hshift_sub : MapsTo (fun x ↦ x + h • e) (ball 0 (7 / 16)) (ball 0 (1 / 2)) := by
        intro x hx; rw [mem_ball_zero_iff] at hx ⊢
        calc ‖x + h • e‖ ≤ ‖x‖ + ‖h • e‖ := norm_add_le _ _
          _ = ‖x‖ + |h| := by rw [norm_smul, Real.norm_eq_abs, he, mul_one]
          _ < 1 / 2 := by linarith
      have heq1 : ∫ x in ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (7 / 16),
            ⟪minSurfFlux (∇ u (x + h • e)), ∇ φ x⟫ = 0 := by
        rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx ↦ by
              simp [gradient_of_notMem_tsupport fun hm ↦ hx (hφ_supp hm)]),
            ← hweak hφs_cd hφs_hc hφs_ball,
            setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy ↦ by
              simp [gradient_of_notMem_tsupport fun hm ↦ hy (hφs_ball hm)]),
            ← integral_add_right_eq_self
              (fun y ↦ ⟪minSurfFlux (∇ u y), ∇ φs y⟫) (h • e)]
        congr 1; ext x; rw [hgrad_φs x]
      have heq0 : ∫ x in ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (7 / 16),
            ⟪minSurfFlux (∇ u x), ∇ φ x⟫ = 0 := by
        rw [← setIntegral_eq_of_subset_compl_eq_zero
              (ball_subset_ball (by norm_num : (7 / 16 : ℝ) ≤ 1 / 2))
              fun y hy ↦ by simp [gradient_of_notMem_tsupport fun hm ↦ hy (hφ_supp hm)],
            hweak hφ_cd hφ_hc (hφ_supp.trans (ball_subset_ball (by norm_num)))]
      have hflux_c : Continuous (minSurfFlux (m := m)) := by
        have h1 : Continuous (fun p : EuclideanSpace ℝ (Fin (m + 1)) ↦
            (Real.sqrt (1 + ‖p‖ ^ 2))⁻¹) :=
          ((continuous_const.add (continuous_norm.pow 2)).sqrt).inv₀ fun p ↦
            (Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg _))).ne'
        exact h1.smul continuous_id
      have hgrad_φ_c : Continuous (∇ φ) :=
        (InnerProductSpace.toDual ℝ _).symm.continuous.comp (hφ_cd.continuous_fderiv one_ne_zero)
      have hint1 : IntegrableOn (fun x ↦ ⟪minSurfFlux (∇ u (x + h • e)), ∇ φ x⟫)
          (ball 0 (7 / 16)) volume :=
        integrableOn_of_continuousOn_support_subset hφ_hc.isCompact hφ_supp
          ((hflux_c.comp_continuousOn
            (hgrad_u_c.comp (continuous_id.add continuous_const).continuousOn
              hshift_sub)).inner hgrad_φ_c.continuousOn)
          fun x hx ↦ by simp [gradient_of_notMem_tsupport hx]
      have hint0 : IntegrableOn (fun x ↦ ⟪minSurfFlux (∇ u x), ∇ φ x⟫)
          (ball 0 (7 / 16)) volume :=
        integrableOn_of_continuousOn_support_subset hφ_hc.isCompact hφ_supp
          ((hflux_c.comp_continuousOn (hgrad_u_c.mono (ball_subset_ball (by norm_num)))).inner
            hgrad_φ_c.continuousOn)
          fun x hx ↦ by simp [gradient_of_notMem_tsupport hx]
      have hcomb : ∫ x in ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (7 / 16),
            h⁻¹ * ⟪minSurfFlux (∇ u (x + h • e)) -
              minSurfFlux (∇ u x), ∇ φ x⟫ = 0 := by
        have hsub : EqOn
            (fun x ↦ h⁻¹ * ⟪minSurfFlux (∇ u (x + h • e)) -
              minSurfFlux (∇ u x), ∇ φ x⟫)
            (fun x ↦ h⁻¹ * (⟪minSurfFlux (∇ u (x + h • e)), ∇ φ x⟫ -
              ⟪minSurfFlux (∇ u x), ∇ φ x⟫)) (ball 0 (7 / 16)) :=
          fun x _ ↦ by dsimp only; rw [inner_sub_left]
        rw [setIntegral_congr_fun measurableSet_ball hsub, integral_const_mul,
          integral_sub hint1 hint0, heq1, heq0, sub_self, mul_zero]
      rw [← hcomb]
      refine setIntegral_congr_fun measurableSet_ball fun x hx ↦ ?_
      rw [inner_minSurfFlux_sub_eq_matrixBilinearForm, ← smul_eq_mul, ← map_smul]
      dsimp only [ah, uh]
      rw [gradient_diffQuot_eq
        ((hu_cd.differentiableOn one_ne_zero).differentiableAt
          (isOpen_ball.mem_nhds (ball_subset_ball (by norm_num) hx)))
        ((hu_cd.differentiableOn one_ne_zero).differentiableAt
          (isOpen_ball.mem_nhds (hshift_sub hx)))]
    have hconv_u : TendstoLocallyUniformlyOn uh (fun x ↦ fderiv ℝ u x e)
        (𝓝[≠] (0 : ℝ)) (ball 0 (3 / 8)) :=
      tendstoLocallyUniformlyOn_diffQuot (by norm_num : (3 / 8 : ℝ) < 1 / 2) hα hu_cd
        hu_fderiv_hold e he
    have hev : ∀ᶠ h in 𝓝[≠] (0 : ℝ),
        UniformlyEllipticOn (ball 0 (7 / 16)) (ah h) (1 / 2) 2 ∧
        HolderOnWith (L * Ku) α (fun x ↦ matrixBilinearForm (ah h x)) (ball 0 (7 / 16)) ∧
        HolderOnWith 0 α (fun _ : EuclideanSpace ℝ (Fin (m + 1)) ↦
          (0 : EuclideanSpace ℝ (Fin (m + 1)))) (ball 0 (7 / 16)) ∧
        ContDiffOn ℝ 1 (uh h) (ball 0 (7 / 16)) ∧
        (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (7 / 16), |uh h x| ≤ 1 / 3) ∧
        (∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (7 / 16),
          ‖(0 : EuclideanSpace ℝ (Fin (m + 1)))‖ ≤ (0 : ℝ)) ∧
        (∀ {φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ},
          ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ ball 0 (7 / 16) →
          ∫ x in ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (7 / 16),
            matrixBilinearForm (ah h x) (∇ φ x) (∇ (uh h) x) =
          ∫ x in ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (7 / 16), ⟪0, ∇ φ x⟫) := by
      have hsmall : ∀ᶠ h in 𝓝[≠] (0 : ℝ), |h| < 1 / 16 :=
        ((continuous_abs.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds).eventually
          (Iio_mem_nhds (by norm_num))
      filter_upwards [hsmall, self_mem_nhdsWithin] with h hh (hh0 : h ≠ 0)
      have hshift_sub : MapsTo (fun x ↦ x + h • e) (ball 0 (7 / 16)) (ball 0 (1 / 2)) := by
        intro x hx; rw [mem_ball_zero_iff] at hx ⊢
        calc ‖x + h • e‖ ≤ ‖x‖ + ‖h • e‖ := norm_add_le _ _
          _ = ‖x‖ + |h| := by rw [norm_smul, Real.norm_eq_abs, he, mul_one]
          _ < 1 / 2 := by linarith
      have hseg_bd (x : EuclideanSpace ℝ (Fin (m + 1))) (hx : x ∈ ball 0 (7 / 16))
          (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
          ‖(1 - s) • ∇ u x + s • ∇ u (x + h • e)‖ ≤ 1 / 3 := by
        calc ‖(1 - s) • ∇ u x + s • ∇ u (x + h • e)‖
            ≤ ‖(1 - s) • ∇ u x‖ + ‖s • ∇ u (x + h • e)‖ := norm_add_le _ _
          _ = (1 - s) * ‖∇ u x‖ + s * ‖∇ u (x + h • e)‖ := by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith [hs.2]),
                Real.norm_of_nonneg hs.1]
          _ ≤ (1 - s) * (1 / 3) + s * (1 / 3) :=
              add_le_add (mul_le_mul_of_nonneg_left
                (hu_grad x (ball_subset_ball (by norm_num) hx)) (by linarith [hs.2]))
                (mul_le_mul_of_nonneg_left (hu_grad _ (hshift_sub hx)) hs.1)
          _ = 1 / 3 := by ring
      have hmat_cont (x : EuclideanSpace ℝ (Fin (m + 1))) :
          Continuous (fun s : ℝ ↦
            minSurfMatrix ((1 - s) • ∇ u x + s • ∇ u (x + h • e))) :=
        continuous_pi fun i ↦ continuous_pi fun j ↦
          (contDiff_minSurfMatrix_entry i j).continuous.comp
            (((continuous_const.sub continuous_id).smul continuous_const).add
              (continuous_id.smul continuous_const))
      have hdu_dq := diffQuot_holder_and_bound (by norm_num : (7 / 16 : ℝ) < 1 / 2) hu_cd
        (by simpa [Real.toNNReal_coe] using hu_fderiv_hold) Ku.coe_nonneg hu_fderiv_bd e he hh0
        (by linarith)
      refine ⟨?_, ?_, ?_, ?_, ?_, fun _ _ ↦ by simp, fun h1 h2 h3 ↦ by
        simp only [inner_zero_left, integral_zero]; exact hweak_h h hh0 hh h1 h2 h3⟩
      · refine uniformlyEllipticOn_iff.mpr
          ⟨by norm_num, by norm_num, fun x hx ↦ ⟨fun ξ ↦ ?_, fun η ξ ↦ ?_⟩⟩
        · rw [← matrixBilinearForm_self, matrixBilinearForm_integral_eq (hmat_cont x)]
          have h1 : ∫ _ in (0 : ℝ)..1, (1 / 2 : ℝ) * ‖ξ‖ ^ 2 ≤
              ∫ s in (0 : ℝ)..1, matrixBilinearForm
                (minSurfMatrix ((1 - s) • ∇ u x + s • ∇ u (x + h • e))) ξ ξ :=
            intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const
              ((((continuous_matrixBilinearForm.comp (hmat_cont x)).clm_apply
                continuous_const).clm_apply continuous_const).intervalIntegrable 0 1)
              fun s hs ↦ by
                rw [matrixBilinearForm_self]
                exact (minSurfMatrix_elliptic (hseg_bd x hx s hs)).1 ξ
          simpa using h1
        · rw [← matrixBilinearForm_apply, matrixBilinearForm_integral_eq (hmat_cont x)]
          have h1 := intervalIntegral.norm_integral_le_of_norm_le_const
            (C := 2 * ‖η‖ * ‖ξ‖)
            (f := fun s ↦ matrixBilinearForm
              (minSurfMatrix ((1 - s) • ∇ u x + s • ∇ u (x + h • e))) η ξ)
            fun s hs ↦ by
              rw [uIoc_of_le zero_le_one] at hs
              rw [Real.norm_eq_abs, matrixBilinearForm_apply]
              exact (minSurfMatrix_elliptic (hseg_bd x hx s ⟨hs.1.le, hs.2⟩)).2 η ξ
          simpa [Real.norm_eq_abs] using h1
      · refine HolderOnWith.of_dist_le fun x hx y hy ↦ ?_
        rw [dist_eq_norm]
        refine ContinuousLinearMap.opNorm_le_bound₂ _ (by positivity) fun η ξ ↦ ?_
        have hintx : IntervalIntegrable
            (fun s ↦ matrixBilinearForm
              (minSurfMatrix ((1 - s) • ∇ u x + s • ∇ u (x + h • e))) η ξ) volume 0 1 :=
          (((continuous_matrixBilinearForm.comp (hmat_cont x)).clm_apply
            continuous_const).clm_apply continuous_const).intervalIntegrable 0 1
        have hinty : IntervalIntegrable
            (fun s ↦ matrixBilinearForm
              (minSurfMatrix ((1 - s) • ∇ u y + s • ∇ u (y + h • e))) η ξ) volume 0 1 :=
          (((continuous_matrixBilinearForm.comp (hmat_cont y)).clm_apply
            continuous_const).clm_apply continuous_const).intervalIntegrable 0 1
        rw [FunLike.coe_sub, Pi.sub_apply, FunLike.coe_sub, Pi.sub_apply,
          matrixBilinearForm_integral_eq (hmat_cont x),
          matrixBilinearForm_integral_eq (hmat_cont y),
          ← intervalIntegral.integral_sub hintx hinty]
        have h1 := intervalIntegral.norm_integral_le_of_norm_le_const
          (f := fun s ↦
            matrixBilinearForm
              (minSurfMatrix ((1 - s) • ∇ u x + s • ∇ u (x + h • e))) η ξ -
            matrixBilinearForm
              (minSurfMatrix ((1 - s) • ∇ u y + s • ∇ u (y + h • e))) η ξ)
          (C := ((L * Ku : ℝ≥0) : ℝ) * dist x y ^ (α : ℝ) * ‖η‖ * ‖ξ‖)
          fun s hs ↦ by
            rw [uIoc_of_le zero_le_one] at hs
            have hs' : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2⟩
            let px := (1 - s) • ∇ u x + s • ∇ u (x + h • e)
            let py := (1 - s) • ∇ u y + s • ∇ u (y + h • e)
            have hpx : px ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) (1 / 3) := by
              rw [mem_closedBall_zero_iff]; exact hseg_bd x hx s hs'
            have hpy : py ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) (1 / 3) := by
              rw [mem_closedBall_zero_iff]; exact hseg_bd y hy s hs'
            have hlip := hL.dist_le_mul px hpx py hpy
            rw [dist_eq_norm, dist_eq_norm] at hlip
            have hpxy : ‖px - py‖ ≤ (Ku : ℝ) * dist x y ^ (α : ℝ) := by
              have hre : px - py = (1 - s) • (∇ u x - ∇ u y) +
                  s • (∇ u (x + h • e) - ∇ u (y + h • e)) := by
                dsimp only [px, py]; module
              rw [hre]
              have hd1 : ‖∇ u x - ∇ u y‖ ≤ (Ku : ℝ) * dist x y ^ (α : ℝ) := by
                simpa [dist_eq_norm] using
                  hu_hold.dist_le (ball_subset_ball (by norm_num) hx)
                    (ball_subset_ball (by norm_num) hy)
              have hd2 : ‖∇ u (x + h • e) - ∇ u (y + h • e)‖ ≤
                  (Ku : ℝ) * dist x y ^ (α : ℝ) := by
                have hdist : dist (x + h • e) (y + h • e) = dist x y := by simp [dist_eq_norm]
                simpa [dist_eq_norm, hdist] using hu_hold.dist_le (hshift_sub hx) (hshift_sub hy)
              calc ‖(1 - s) • (∇ u x - ∇ u y) +
                    s • (∇ u (x + h • e) - ∇ u (y + h • e))‖
                  ≤ ‖(1 - s) • (∇ u x - ∇ u y)‖ +
                      ‖s • (∇ u (x + h • e) - ∇ u (y + h • e))‖ := norm_add_le _ _
                _ = (1 - s) * ‖∇ u x - ∇ u y‖ +
                      s * ‖∇ u (x + h • e) - ∇ u (y + h • e)‖ := by
                    rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith [hs'.2]),
                      Real.norm_of_nonneg hs'.1]
                _ ≤ (1 - s) * ((Ku : ℝ) * dist x y ^ (α : ℝ)) +
                    s * ((Ku : ℝ) * dist x y ^ (α : ℝ)) :=
                    add_le_add (mul_le_mul_of_nonneg_left hd1 (by linarith [hs'.2]))
                      (mul_le_mul_of_nonneg_left hd2 hs'.1)
                _ = (Ku : ℝ) * dist x y ^ (α : ℝ) := by ring
            have hdiff_op : ‖matrixBilinearForm (minSurfMatrix px) -
                matrixBilinearForm (minSurfMatrix py)‖ ≤
                  ((L * Ku : ℝ≥0) : ℝ) * dist x y ^ (α : ℝ) := by
              calc ‖matrixBilinearForm (minSurfMatrix px) -
                    matrixBilinearForm (minSurfMatrix py)‖
                  ≤ (L : ℝ) * ‖px - py‖ := hlip
                _ ≤ (L : ℝ) * ((Ku : ℝ) * dist x y ^ (α : ℝ)) :=
                    mul_le_mul_of_nonneg_left hpxy L.coe_nonneg
                _ = ((L * Ku : ℝ≥0) : ℝ) * dist x y ^ (α : ℝ) := by push_cast; ring
            calc ‖matrixBilinearForm (minSurfMatrix px) η ξ -
                  matrixBilinearForm (minSurfMatrix py) η ξ‖
                = ‖(matrixBilinearForm (minSurfMatrix px) -
                    matrixBilinearForm (minSurfMatrix py)) η ξ‖ := by simp
              _ ≤ ‖matrixBilinearForm (minSurfMatrix px) -
                    matrixBilinearForm (minSurfMatrix py)‖ * ‖η‖ * ‖ξ‖ :=
                  ContinuousLinearMap.le_opNorm₂ _ η ξ
              _ ≤ ((L * Ku : ℝ≥0) : ℝ) * dist x y ^ (α : ℝ) * ‖η‖ * ‖ξ‖ :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_right hdiff_op (norm_nonneg η)) (norm_nonneg ξ)
        simpa using h1
      · exact HolderOnWith.of_dist_le fun _ _ _ _ ↦ by simp
      · exact contDiffOn_const.mul ((hu_cd.comp (contDiff_id.add contDiff_const).contDiffOn
          hshift_sub).sub (hu_cd.mono (ball_subset_ball (by norm_num))))
      · intro x hx; simpa [uh, Real.norm_eq_abs, smul_eq_mul] using hdu_dq.1 x hx
    obtain ⟨hcd1, K, hK⟩ := core_schauder_diffQuot (by norm_num : (3 / 8 : ℝ) < 7 / 16)
      hα hα1 (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 3)
      le_rfl hconv_u hev
    exact ⟨hcd1, ⟨K, hK⟩, hweak_h⟩
  have hu_cd2 : ContDiffOn ℝ 2 u (ball 0 (3 / 8)) :=
    contDiffOn_succ_of_forall_partial (k := 1) isOpen_ball
      ((hu_cd.differentiableOn one_ne_zero).mono (ball_subset_ball (by norm_num)))
      fun l ↦ (hstep l).1
  have hu_h2 :
      ∃ K₂ : ℝ≥0, HolderOnWith K₂ α (fderiv ℝ (fderiv ℝ u)) (ball 0 (3 / 8)) :=
    exists_holderOnWith_fderiv_fderiv_of_forall_partial isOpen_ball
      fun l ↦ ⟨(hstep l).1.differentiableOn one_ne_zero, (hstep l).2.1⟩
  have hgrad_u_cd1 : ContDiffOn ℝ 1 (∇ u) (ball 0 (3 / 8)) :=
    (InnerProductSpace.toDual ℝ _).symm.contDiff.comp_contDiffOn
      ((contDiffOn_succ_iff_fderiv_of_isOpen (n := 1) isOpen_ball).mp hu_cd2).2.2
  -- Classical `graphMeanCurvature u = 0` on `ball 0 (3 / 8)` via integration by parts.
  have hH_zero : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (3 / 8),
      graphMeanCurvature u x = 0 := by
    have hF_cd (i : Fin (m + 1)) :
        ContDiffOn ℝ 1 (fun y ↦ (∇ u y) i / graphAreaElement u y) (ball 0 (3 / 8)) := by
      have hnum : ContDiffOn ℝ 1 (fun y ↦ (∇ u y) i) (ball 0 (3 / 8)) :=
        (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp_contDiffOn hgrad_u_cd1
      have hden : ContDiffOn ℝ 1 (graphAreaElement u) (ball 0 (3 / 8)) := by
        have h1 : ContDiffOn ℝ 1 (fun y ↦ 1 + ‖∇ u y‖ ^ 2) (ball 0 (3 / 8)) :=
          contDiffOn_const.add ((contDiff_norm_sq ℝ).comp_contDiffOn hgrad_u_cd1)
        have hsq := h1.sqrt fun y _ ↦
          (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg _)).ne'
        exact hsq.congr fun y _ ↦ by rw [graphAreaElement_apply]
      exact hnum.div hden fun y _ ↦ graphAreaElement_ne_zero u y
    have hH_cont : ContinuousOn (graphMeanCurvature u) (ball 0 (3 / 8)) := by
      refine (continuousOn_finsetSum _ fun i _ ↦ ?_).congr fun x hx ↦
        graphMeanCurvature_eq_sum_fderiv_div_graphAreaElement
          (hu_cd2.contDiffAt (isOpen_ball.mem_nhds hx))
      exact ((hF_cd i).continuousOn_fderiv_of_isOpen isOpen_ball le_rfl).clm_apply
        continuousOn_const
    refine eq_zero_of_setIntegral_mul_eq_zero hH_cont fun {φ} hφ_cd hφ_hc hφ_supp ↦ ?_
    have hweak_38 : ∫ x in ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (3 / 8),
        ⟪minSurfFlux (∇ u x), ∇ φ x⟫ = 0 := by
      rw [← setIntegral_eq_of_subset_compl_eq_zero
            (ball_subset_ball (by norm_num : (3 / 8 : ℝ) ≤ 1 / 2)) fun y hy ↦ by
              simp [gradient_of_notMem_tsupport fun hm ↦ hy (hφ_supp hm)],
          hweak hφ_cd hφ_hc (hφ_supp.trans (ball_subset_ball (by norm_num)))]
    have hgrad_φ_c : Continuous (∇ φ) :=
      (InnerProductSpace.toDual ℝ _).symm.continuous.comp (hφ_cd.continuous_fderiv one_ne_zero)
    have hibp (i : Fin (m + 1)) :
        ∫ x in ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (3 / 8),
          (fderiv ℝ φ x (EuclideanSpace.single i 1) * ((∇ u x) i / graphAreaElement u x) +
           φ x * fderiv ℝ (fun y ↦ (∇ u y) i / graphAreaElement u y) x
             (EuclideanSpace.single i 1)) = 0 := by
      let g : EuclideanSpace ℝ (Fin (m + 1)) → ℝ :=
        fun y ↦ φ y * ((∇ u y) i / graphAreaElement u y)
      have hg_cd : ContDiff ℝ 1 g :=
        (hF_cd i).contDiff_smul_of_tsupport_subset isOpen_ball hφ_cd.contDiffOn hφ_supp
      have hg_supp : tsupport g ⊆ tsupport φ :=
        closure_minimal (fun x hx ↦ subset_tsupport φ fun h0 ↦ hx (by simp [g, h0]))
          (isClosed_tsupport φ)
      have hg_hc : HasCompactSupport g :=
        hφ_hc.of_isClosed_subset (isClosed_tsupport g) hg_supp
      have h0 :=
        integral_fderiv_eq_zero_of_compact_contDiff hg_cd hg_hc (EuclideanSpace.single i 1)
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := ball 0 (3 / 8)) fun x hx ↦ by
        have hev : g =ᶠ[𝓝 x] 0 := by
          filter_upwards [((isClosed_tsupport g).isOpen_compl).mem_nhds
            (fun hm ↦ hx (hφ_supp (hg_supp hm)))] with y hy
          by_contra hne; exact hy (subset_tsupport g hne)
        simp [hev.fderiv_eq]] at h0
      rw [← h0]
      refine setIntegral_congr_fun measurableSet_ball fun x hx ↦ ?_
      have hdφ := (hφ_cd.differentiable one_ne_zero x).hasFDerivAt
      have hdF := (((hF_cd i).differentiableOn one_ne_zero).differentiableAt
        (isOpen_ball.mem_nhds hx)).hasFDerivAt
      have hdg : HasFDerivAt g
          (φ x • fderiv ℝ (fun y ↦ (∇ u y) i / graphAreaElement u y) x +
            ((∇ u x) i / graphAreaElement u x) • fderiv ℝ φ x) x := hdφ.fun_mul hdF
      rw [hdg.fderiv]; simp [smul_eq_mul]; ring
    have hint1 (i : Fin (m + 1)) :
        IntegrableOn (fun x ↦ fderiv ℝ φ x (EuclideanSpace.single i 1) *
          ((∇ u x) i / graphAreaElement u x)) (ball 0 (3 / 8)) volume :=
      integrableOn_of_continuousOn_support_subset hφ_hc.isCompact hφ_supp
        (((hφ_cd.continuous_fderiv one_ne_zero).continuousOn.clm_apply continuousOn_const).mul
          (hF_cd i).continuousOn)
        fun x hx ↦ by
          have : ∇ φ x = 0 := gradient_of_notMem_tsupport hx
          have hf0 : fderiv ℝ φ x = 0 := by
            have h1 := congrArg (InnerProductSpace.toDual ℝ _) this
            simpa [gradient] using h1
          simp [hf0]
    have hint2 (i : Fin (m + 1)) :
        IntegrableOn (fun x ↦ φ x * fderiv ℝ (fun y ↦ (∇ u y) i / graphAreaElement u y) x
          (EuclideanSpace.single i 1)) (ball 0 (3 / 8)) volume :=
      integrableOn_of_continuousOn_support_subset hφ_hc.isCompact hφ_supp
        (hφ_cd.continuous.continuousOn.mul
          (((hF_cd i).continuousOn_fderiv_of_isOpen isOpen_ball le_rfl).clm_apply
            continuousOn_const))
        fun x hx ↦ by
          have : φ x = 0 := by by_contra hne; exact hx (subset_tsupport φ hne)
          simp [this]
    have hsum_zero :
        (∑ i : Fin (m + 1), ∫ x in ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (3 / 8),
          fderiv ℝ φ x (EuclideanSpace.single i 1) * ((∇ u x) i / graphAreaElement u x)) +
        (∑ i : Fin (m + 1), ∫ x in ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (3 / 8),
          φ x * fderiv ℝ (fun y ↦ (∇ u y) i / graphAreaElement u y) x
            (EuclideanSpace.single i 1)) = 0 := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_eq_zero fun i _ ↦ by rw [← integral_add (hint1 i) (hint2 i), hibp i]
    have hterm1 :
        (∑ i : Fin (m + 1), ∫ x in ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (3 / 8),
          fderiv ℝ φ x (EuclideanSpace.single i 1) * ((∇ u x) i / graphAreaElement u x)) =
        ∫ x in ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (3 / 8),
          ⟪minSurfFlux (∇ u x), ∇ φ x⟫ := by
      rw [← integral_finsetSum _ fun i _ ↦ hint1 i]
      refine setIntegral_congr_fun measurableSet_ball fun x _ ↦ ?_
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [RCLike.inner_apply, conj_trivial, ← gradient_euclidean_apply, minSurfFlux,
        PiLp.smul_apply, smul_eq_mul, graphAreaElement_apply, div_eq_mul_inv]
      ring
    have hterm2 :
        (∑ i : Fin (m + 1), ∫ x in ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (3 / 8),
          φ x * fderiv ℝ (fun y ↦ (∇ u y) i / graphAreaElement u y) x
            (EuclideanSpace.single i 1)) =
        ∫ x in ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (3 / 8),
          graphMeanCurvature u x * φ x := by
      rw [← integral_finsetSum _ fun i _ ↦ hint2 i]
      refine setIntegral_congr_fun measurableSet_ball fun x hx ↦ ?_
      rw [graphMeanCurvature_eq_sum_fderiv_div_graphAreaElement
        (hu_cd2.contDiffAt (isOpen_ball.mem_nhds hx)), Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    rw [hterm1, hterm2, hweak_38, zero_add] at hsum_zero
    exact hsum_zero
  exact ⟨hu_cd2, hu_h2, hH_zero, fun l _ hφ_cd hφ_hc hφ_supp ↦
    c2_alpha_pde_limit hu_cd hu_grad hgrad_u_c hu_cd2 hgrad_u_cd1 hL l (hstep l).2.2
      hφ_cd hφ_hc hφ_supp⟩

end StepZero

section HigherBootstrap

/-- Step 2 helper: upgrades a second coordinate partial `∂_k wl` to `C²` on `ball 0 (1 / 8)`. -/
private lemma contDiffOn_two_second_partial {m : ℕ} {α Ka1 KDF Kl Kgwk Kgwl : ℝ≥0}
    (hα : 0 < α) (hα1 : α < 1)
    {u wl : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    {a : EuclideanSpace ℝ (Fin (m + 1)) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    {Φ : EuclideanSpace ℝ (Fin (m + 1)) →
      EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ}
    (ha_eq : ∀ y, a y = minSurfMatrix (∇ u y))
    (hΦ_eq : ∀ p, Φ p = matrixBilinearForm (minSurfMatrix p))
    (hΦ_sm : ContDiff ℝ ∞ Φ)
    (hu_cd2 : ContDiffOn ℝ 2 u (ball 0 (3 / 8)))
    (hgrad_u_cd1 : ContDiffOn ℝ 1 (∇ u) (ball 0 (3 / 8)))
    (ha_ell_38 : UniformlyEllipticOn (ball 0 (3 / 8)) a (1 / 2) 2)
    (ha_cd_11 : ContDiffOn ℝ 1 (fun y ↦ matrixBilinearForm (a y)) (ball 0 (11 / 32)))
    (ha_h_11 : HolderOnWith Ka1 α (fderiv ℝ (fun y ↦ matrixBilinearForm (a y)))
      (ball 0 (11 / 32)))
    (hDF_cd_7 : ContDiffOn ℝ 1 (fun x ↦ fderiv ℝ Φ (∇ u x)) (ball 0 (7 / 32)))
    (hDF_h_7 : HolderOnWith KDF α
      (fderiv ℝ (fun x ↦ fderiv ℝ Φ (∇ u x))) (ball 0 (7 / 32)))
    (k : Fin (m + 1))
    (hwl_cd2 : ContDiffOn ℝ 2 wl (ball 0 (1 / 4)))
    (hwl_h2 : HolderOnWith Kl α (fderiv ℝ (fderiv ℝ wl)) (ball 0 (1 / 4)))
    (hgwk_cd : ContDiffOn ℝ 1 (∇ (fun y ↦ fderiv ℝ u y (EuclideanSpace.single k 1)))
      (ball 0 (1 / 4)))
    (hgwk_h : HolderOnWith Kgwk α
      (fderiv ℝ (∇ (fun y ↦ fderiv ℝ u y (EuclideanSpace.single k 1)))) (ball 0 (1 / 4)))
    (hgwl_cd : ContDiffOn ℝ 1 (∇ wl) (ball 0 (1 / 4)))
    (hgwl_h : HolderOnWith Kgwl α (fderiv ℝ (∇ wl)) (ball 0 (1 / 4)))
    (hpde_kl : ∀ {φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ},
      ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ ball 0 (1 / 4) →
      ∫ x in ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (1 / 4),
        matrixBilinearForm (a x) (∇ φ x)
          (∇ (fun y ↦ fderiv ℝ wl y (EuclideanSpace.single k 1)) x) =
      ∫ x in ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (1 / 4),
        ⟪-bilinDualCLM (fderiv ℝ (fun y ↦ matrixBilinearForm (a y)) x
          (EuclideanSpace.single k 1)) (∇ wl x), ∇ φ x⟫) :
    ContDiffOn ℝ 2 (fun x ↦ fderiv ℝ wl x (EuclideanSpace.single k 1)) (ball 0 (1 / 8)) := by
  have hα1_le : (α : ℝ) ≤ 1 := by exact_mod_cast hα1.le
  let wkl : EuclideanSpace ℝ (Fin (m + 1)) → ℝ :=
    fun x ↦ fderiv ℝ wl x (EuclideanSpace.single k 1)
  have hfd_wl_cd1 : ContDiffOn ℝ 1 (fderiv ℝ wl) (ball 0 (1 / 4)) :=
    ((contDiffOn_succ_iff_fderiv_of_isOpen (n := 1) isOpen_ball).mp hwl_cd2).2.2
  let evBilin :
      (EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ]
        EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ]
          EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ) →L[ℝ]
      EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ]
      EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ :=
    ContinuousLinearMap.id ℝ _
  obtain ⟨hAk_cd, ⟨KAk, hAk_h⟩⟩ := contDiffOn_one_holderOnWith_bilin_apply
    (by norm_num : (3 / 16 : ℝ) < 7 / 32) hα1_le evBilin hDF_cd_7
    (hgwk_cd.mono (ball_subset_ball (by norm_num))) hDF_h_7
    (hgwk_h.mono (ball_subset_ball (by norm_num)))
  obtain ⟨hG_cd, ⟨KG, hG_h⟩⟩ := contDiffOn_one_holderOnWith_bilin_apply
    (by norm_num : (5 / 32 : ℝ) < 3 / 16) hα1_le
    (-bilinDualCLM (E := EuclideanSpace ℝ (Fin (m + 1)))) hAk_cd
    (hgwl_cd.mono (ball_subset_ball (by norm_num))) hAk_h
    (hgwl_h.mono (ball_subset_ball (by norm_num)))
  have hAk_eq (x : EuclideanSpace ℝ (Fin (m + 1))) (hx : x ∈ ball 0 (5 / 32)) :
      fderiv ℝ (fun y ↦ matrixBilinearForm (a y)) x (EuclideanSpace.single k 1) =
        evBilin (fderiv ℝ Φ (∇ u x))
          (∇ (fun y ↦ fderiv ℝ u y (EuclideanSpace.single k 1)) x) := by
    have hx38 : x ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (3 / 8) :=
      ball_subset_ball (by norm_num) hx
    have hgu_d := ((hgrad_u_cd1.differentiableOn one_ne_zero).differentiableAt
      (isOpen_ball.mem_nhds hx38)).hasFDerivAt
    have hΦ_d := (hΦ_sm.differentiable (by simp) (∇ u x)).hasFDerivAt
    have hfun : (fun y ↦ matrixBilinearForm (a y)) = fun y ↦ Φ (∇ u y) := by
      ext y; rw [ha_eq, hΦ_eq]
    have hcomp : HasFDerivAt (fun y ↦ matrixBilinearForm (a y))
        ((fderiv ℝ Φ (∇ u x)).comp (fderiv ℝ (∇ u) x)) x := by
      rw [hfun]; exact hΦ_d.comp x hgu_d
    rw [hcomp.fderiv, ContinuousLinearMap.comp_apply,
      fderiv_gradient_eq_gradient_fderiv isOpen_ball hu_cd2 hx38 (EuclideanSpace.single k 1)]
    rfl
  have hwkl_cd1 : ContDiffOn ℝ 1 wkl (ball 0 (5 / 32)) := by
    have h1 : ContDiffOn ℝ 1 wkl (ball 0 (1 / 4)) := by
      change ContDiffOn ℝ 1
        ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single k 1)) ∘ fderiv ℝ wl)
        (ball 0 (1 / 4))
      exact (ContinuousLinearMap.apply ℝ ℝ
        (EuclideanSpace.single k 1)).contDiff.comp_contDiffOn hfd_wl_cd1
    exact h1.mono (ball_subset_ball (by norm_num : (5 / 32 : ℝ) ≤ 1 / 4))
  have hwkl_h1 : HolderOnWith Kl α (fderiv ℝ wkl) (ball 0 (5 / 32)) := by
    have hfd_eq : EqOn (fderiv ℝ wkl)
        (fun x ↦ (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single k 1)).comp
          (fderiv ℝ (fderiv ℝ wl) x)) (ball 0 (5 / 32)) := by
      intro x hx
      have hfd := (hfd_wl_cd1.differentiableOn one_ne_zero).differentiableAt
        (isOpen_ball.mem_nhds (ball_subset_ball (by norm_num : (5 / 32 : ℝ) ≤ 1 / 4) hx))
      exact ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single k 1)).hasFDerivAt.comp x
        hfd.hasFDerivAt).fderiv
    refine HolderOnWith.of_dist_le fun x hx y hy ↦ ?_
    rw [dist_eq_norm, hfd_eq hx, hfd_eq hy, ← ContinuousLinearMap.comp_sub]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
    have h1 := ContinuousLinearMap.le_opNorm
      ((fderiv ℝ (fderiv ℝ wl) x - fderiv ℝ (fderiv ℝ wl) y) v)
      (EuclideanSpace.single k 1)
    have h2 := ContinuousLinearMap.le_opNorm
      (fderiv ℝ (fderiv ℝ wl) x - fderiv ℝ (fderiv ℝ wl) y) v
    have h3 : ‖EuclideanSpace.single k (1 : ℝ)‖ = 1 := by simp
    rw [h3, mul_one] at h1
    have hdist : ‖fderiv ℝ (fderiv ℝ wl) x - fderiv ℝ (fderiv ℝ wl) y‖ ≤
        (Kl : ℝ) * dist x y ^ (α : ℝ) := by
      simpa [dist_eq_norm] using hwl_h2.dist_le
        (ball_subset_ball (by norm_num : (5 / 32 : ℝ) ≤ 1 / 4) hx)
        (ball_subset_ball (by norm_num : (5 / 32 : ℝ) ≤ 1 / 4) hy)
    exact (h1.trans h2).trans (mul_le_mul_of_nonneg_right hdist (norm_nonneg v))
  have ha_ell_5 : UniformlyEllipticOn (ball 0 (5 / 32)) a (1 / 2) 2 :=
    uniformlyEllipticOn_iff.mpr ⟨by norm_num, by norm_num, fun x hx ↦
      (uniformlyEllipticOn_iff.mp ha_ell_38).2.2 (ball_subset_ball (by norm_num) hx)⟩
  have hweak_5 : ∀ {φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}, ContDiff ℝ 1 φ →
      HasCompactSupport φ → tsupport φ ⊆ ball 0 (5 / 32) →
      ∫ x in ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (5 / 32),
        matrixBilinearForm (a x) (∇ φ x) (∇ wkl x) =
      ∫ x in ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (5 / 32),
        ⟪(-bilinDualCLM) (evBilin (fderiv ℝ Φ (∇ u x))
          (∇ (fun y ↦ fderiv ℝ u y (EuclideanSpace.single k 1)) x)) (∇ wl x),
          ∇ φ x⟫ := by
    intro φ h1 h2 h3
    have hsub : ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (5 / 32) ⊆ ball 0 (1 / 4) :=
      ball_subset_ball (by norm_num)
    have hL : ∫ x in ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (5 / 32),
          matrixBilinearForm (a x) (∇ φ x) (∇ wkl x) =
        ∫ x in ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (1 / 4),
          matrixBilinearForm (a x) (∇ φ x) (∇ wkl x) :=
      (setIntegral_eq_of_subset_compl_eq_zero (μ := volume) hsub fun x hx ↦ by
        simp [gradient_of_notMem_tsupport fun hm ↦ hx (h3 hm)]).symm
    have hR : ∫ x in ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (1 / 4),
          ⟪-bilinDualCLM (fderiv ℝ (fun y ↦ matrixBilinearForm (a y)) x
            (EuclideanSpace.single k 1)) (∇ wl x), ∇ φ x⟫ =
        ∫ x in ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (5 / 32),
          ⟪-bilinDualCLM (fderiv ℝ (fun y ↦ matrixBilinearForm (a y)) x
            (EuclideanSpace.single k 1)) (∇ wl x), ∇ φ x⟫ :=
      setIntegral_eq_of_subset_compl_eq_zero (μ := volume) hsub fun x hx ↦ by
        simp [gradient_of_notMem_tsupport fun hm ↦ hx (h3 hm)]
    rw [hL, hpde_kl h1 h2 (h3.trans hsub), hR]
    refine setIntegral_congr_fun measurableSet_ball fun x hx ↦ ?_
    rw [hAk_eq x hx]
    simp
  exact (linear_div_bootstrap (by norm_num : (0 : ℝ) < 1 / 8)
    (by norm_num : (1 / 8 : ℝ) < 5 / 32) hα hα1 ha_ell_5
    (ha_cd_11.mono (ball_subset_ball (by norm_num)))
    (ha_h_11.mono (ball_subset_ball (by norm_num)))
    hG_cd hG_h hwkl_cd1 hwkl_h1 hweak_5).1

/-- `C⁴` bootstrap for weak `C^{1,α}` minimal graphs on `ℝ^{m+1}`. -/
private lemma contDiffOn_four_of_weak_minimal_succ {m : ℕ} {α Ku : ℝ≥0}
    (hα : 0 < α) (hα1 : α < 1)
    {u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hu_cd : ContDiffOn ℝ 1 u (ball 0 (1 / 2)))
    (hu_grad : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (1 / 2),
      ‖∇ u x‖ ≤ 1 / 3)
    (hu_hold : HolderOnWith Ku α (∇ u) (ball 0 (1 / 2)))
    (hweak : ∀ {φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ},
      ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ ball 0 (1 / 2) →
      ∫ x in ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (1 / 2),
        ⟪minSurfFlux (∇ u x), ∇ φ x⟫ = 0) :
    ContDiffOn ℝ 4 u (ball 0 (1 / 8)) ∧
    ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (1 / 8), graphMeanCurvature u x = 0 := by
  have hα1_le : (α : ℝ) ≤ 1 := by exact_mod_cast hα1.le
  obtain ⟨hu_cd2, ⟨K₂, hu_h2⟩, hH_38, hpde_1⟩ :=
    c2_alpha_and_pde_of_weak_minimal hα hα1 hu_cd hu_grad hu_hold hweak
  let a : EuclideanSpace ℝ (Fin (m + 1)) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
    fun x ↦ minSurfMatrix (∇ u x)
  let Φ : EuclideanSpace ℝ (Fin (m + 1)) →
      EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ :=
    fun p ↦ matrixBilinearForm (minSurfMatrix p)
  have hΦ_sm : ContDiff ℝ ∞ Φ := contDiff_matrixBilinearForm_minSurfMatrix m
  have ha_ell_38 : UniformlyEllipticOn (ball 0 (3 / 8)) a (1 / 2) 2 :=
    uniformlyEllipticOn_iff.mpr ⟨by norm_num, by norm_num, fun x hx ↦
      minSurfMatrix_elliptic (hu_grad x (ball_subset_ball (by norm_num) hx))⟩
  have hfd_u_cd1 : ContDiffOn ℝ 1 (fderiv ℝ u) (ball 0 (3 / 8)) :=
    ((contDiffOn_succ_iff_fderiv_of_isOpen (n := 1) isOpen_ball).mp hu_cd2).2.2
  have hgrad_u_cd1 : ContDiffOn ℝ 1 (∇ u) (ball 0 (3 / 8)) :=
    (InnerProductSpace.toDual ℝ _).symm.contDiff.comp_contDiffOn hfd_u_cd1
  have hgrad_u_h1 : HolderOnWith K₂ α (fderiv ℝ (∇ u)) (ball 0 (3 / 8)) := by
    have hfd_eq : EqOn (fderiv ℝ (∇ u))
        (fun x ↦ (InnerProductSpace.toDual ℝ _).symm.toContinuousLinearMap.comp
          (fderiv ℝ (fderiv ℝ u) x)) (ball 0 (3 / 8)) := by
      intro x hx
      have hfd := (hfd_u_cd1.differentiableOn one_ne_zero).differentiableAt
        (isOpen_ball.mem_nhds hx)
      exact ((InnerProductSpace.toDual ℝ _).symm.hasFDerivAt.comp x hfd.hasFDerivAt).fderiv
    refine HolderOnWith.of_dist_le fun x hx y hy ↦ ?_
    rw [dist_eq_norm, hfd_eq hx, hfd_eq hy, ← ContinuousLinearMap.comp_sub]
    refine (ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_)
    rw [ContinuousLinearMap.comp_apply]
    change ‖(InnerProductSpace.toDual ℝ _).symm ((fderiv ℝ (fderiv ℝ u) x -
      fderiv ℝ (fderiv ℝ u) y) v)‖ ≤ _
    rw [LinearIsometryEquiv.norm_map]
    exact (ContinuousLinearMap.le_opNorm _ v).trans
      (mul_le_mul_of_nonneg_right (by simpa [dist_eq_norm] using hu_h2.dist_le hx hy)
        (norm_nonneg v))
  obtain ⟨ha_cd_11, ⟨Ka1, ha_h_11⟩⟩ := contDiffOn_one_holderOnWith_comp_smooth
    (by norm_num : (11 / 32 : ℝ) < 3 / 8) hα1_le hΦ_sm hgrad_u_cd1 hgrad_u_h1
  have hstep1 (l : Fin (m + 1)) :
      let wl : EuclideanSpace ℝ (Fin (m + 1)) → ℝ :=
        fun x ↦ fderiv ℝ u x (EuclideanSpace.single l 1)
      ContDiffOn ℝ 2 wl (ball 0 (1 / 4)) ∧
      (∃ Kl : ℝ≥0, HolderOnWith Kl α (fderiv ℝ (fderiv ℝ wl)) (ball 0 (1 / 4))) ∧
      (∀ k : Fin (m + 1), ∀ {φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ},
        ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ ball 0 (1 / 4) →
        ∫ x in ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (1 / 4),
          matrixBilinearForm (a x) (∇ φ x)
            (∇ (fun y ↦ fderiv ℝ wl y (EuclideanSpace.single k 1)) x) =
        ∫ x in ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (1 / 4),
          ⟪-bilinDualCLM (fderiv ℝ (fun y ↦ matrixBilinearForm (a y)) x
            (EuclideanSpace.single k 1)) (∇ wl x), ∇ φ x⟫) := by
    intro wl
    have hwl_cd1 : ContDiffOn ℝ 1 wl (ball 0 (11 / 32)) := by
      have h1 : ContDiffOn ℝ 1 wl (ball 0 (3 / 8)) := by
        change ContDiffOn ℝ 1
          ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single l 1)) ∘ fderiv ℝ u)
          (ball 0 (3 / 8))
        exact (ContinuousLinearMap.apply ℝ ℝ
          (EuclideanSpace.single l 1)).contDiff.comp_contDiffOn hfd_u_cd1
      exact h1.mono (ball_subset_ball (by norm_num : (11 / 32 : ℝ) ≤ 3 / 8))
    have hwl_h1 : HolderOnWith K₂ α (fderiv ℝ wl) (ball 0 (11 / 32)) := by
      have hfd_eq : EqOn (fderiv ℝ wl)
          (fun x ↦ (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single l 1)).comp
            (fderiv ℝ (fderiv ℝ u) x)) (ball 0 (11 / 32)) := by
        intro x hx
        have hfd := (hfd_u_cd1.differentiableOn one_ne_zero).differentiableAt
          (isOpen_ball.mem_nhds (ball_subset_ball (by norm_num : (11 / 32 : ℝ) ≤ 3 / 8) hx))
        exact ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single l 1)).hasFDerivAt.comp x
          hfd.hasFDerivAt).fderiv
      refine HolderOnWith.of_dist_le fun x hx y hy ↦ ?_
      rw [dist_eq_norm, hfd_eq hx, hfd_eq hy, ← ContinuousLinearMap.comp_sub]
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
      have h1 := ContinuousLinearMap.le_opNorm
        ((fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y) v) (EuclideanSpace.single l 1)
      have h2 := ContinuousLinearMap.le_opNorm
        (fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y) v
      have h3 : ‖EuclideanSpace.single l (1 : ℝ)‖ = 1 := by simp
      rw [h3, mul_one] at h1
      have hdist : ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ ≤
          (K₂ : ℝ) * dist x y ^ (α : ℝ) := by
        simpa [dist_eq_norm] using hu_h2.dist_le
          (ball_subset_ball (by norm_num : (11 / 32 : ℝ) ≤ 3 / 8) hx)
          (ball_subset_ball (by norm_num : (11 / 32 : ℝ) ≤ 3 / 8) hy)
      exact (h1.trans h2).trans (mul_le_mul_of_nonneg_right hdist (norm_nonneg v))
    have ha_ell_11 : UniformlyEllipticOn (ball 0 (11 / 32)) a (1 / 2) 2 :=
      uniformlyEllipticOn_iff.mpr ⟨by norm_num, by norm_num, fun x hx ↦
        (uniformlyEllipticOn_iff.mp ha_ell_38).2.2 (ball_subset_ball (by norm_num) hx)⟩
    have hweak_11 : ∀ {φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}, ContDiff ℝ 1 φ →
        HasCompactSupport φ → tsupport φ ⊆ ball 0 (11 / 32) →
        ∫ x in ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (11 / 32),
          matrixBilinearForm (a x) (∇ φ x) (∇ wl x) =
        ∫ x in ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (11 / 32), ⟪0, ∇ φ x⟫ := by
      intro φ h1 h2 h3
      simp only [inner_zero_left, integral_zero]
      rw [← setIntegral_eq_of_subset_compl_eq_zero
            (ball_subset_ball (by norm_num : (11 / 32 : ℝ) ≤ 3 / 8)) fun y hy ↦ by
              simp [gradient_of_notMem_tsupport fun hm ↦ hy (h3 hm)]]
      exact hpde_1 l h1 h2 (h3.trans (ball_subset_ball (by norm_num)))
    obtain ⟨hcd2, hhold2, hpde2⟩ := linear_div_bootstrap (by norm_num : (0 : ℝ) < 1 / 4)
      (by norm_num : (1 / 4 : ℝ) < 11 / 32) hα hα1 ha_ell_11 ha_cd_11 ha_h_11
      contDiffOn_const (HolderOnWith.of_dist_le (C := 0) fun _ _ _ _ ↦ by simp [dist_self])
      hwl_cd1 hwl_h1 hweak_11
    refine ⟨hcd2, hhold2, fun k φ h1 h2 h3 ↦ ?_⟩
    simpa [fderiv_const] using hpde2 k h1 h2 h3
  obtain ⟨hDF_cd_7, ⟨KDF, hDF_h_7⟩⟩ := contDiffOn_one_holderOnWith_comp_smooth
    (by norm_num : (7 / 32 : ℝ) < 1 / 4) hα1_le (hΦ_sm.fderiv_right (by simp))
    (hgrad_u_cd1.mono (ball_subset_ball (by norm_num)))
    (hgrad_u_h1.mono (ball_subset_ball (by norm_num)))
  have hgrad_wl_c1a (l : Fin (m + 1)) :
      let wl : EuclideanSpace ℝ (Fin (m + 1)) → ℝ :=
        fun x ↦ fderiv ℝ u x (EuclideanSpace.single l 1)
      ContDiffOn ℝ 1 (∇ wl) (ball 0 (1 / 4)) ∧
      ∃ K : ℝ≥0, HolderOnWith K α (fderiv ℝ (∇ wl)) (ball 0 (1 / 4)) := by
    intro wl
    obtain ⟨hcd2, ⟨Kl, hKl⟩, _⟩ := hstep1 l
    have hfd_wl_cd1 : ContDiffOn ℝ 1 (fderiv ℝ wl) (ball 0 (1 / 4)) :=
      ((contDiffOn_succ_iff_fderiv_of_isOpen (n := 1) isOpen_ball).mp hcd2).2.2
    refine ⟨(InnerProductSpace.toDual ℝ _).symm.contDiff.comp_contDiffOn hfd_wl_cd1, Kl, ?_⟩
    have hfd_eq : EqOn (fderiv ℝ (∇ wl))
        (fun x ↦ (InnerProductSpace.toDual ℝ _).symm.toContinuousLinearMap.comp
          (fderiv ℝ (fderiv ℝ wl) x)) (ball 0 (1 / 4)) := by
      intro x hx
      have hfd := (hfd_wl_cd1.differentiableOn one_ne_zero).differentiableAt
        (isOpen_ball.mem_nhds hx)
      exact ((InnerProductSpace.toDual ℝ _).symm.hasFDerivAt.comp x hfd.hasFDerivAt).fderiv
    refine HolderOnWith.of_dist_le fun x hx y hy ↦ ?_
    rw [dist_eq_norm, hfd_eq hx, hfd_eq hy, ← ContinuousLinearMap.comp_sub]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    rw [ContinuousLinearMap.comp_apply]
    change ‖(InnerProductSpace.toDual ℝ _).symm ((fderiv ℝ (fderiv ℝ wl) x -
      fderiv ℝ (fderiv ℝ wl) y) v)‖ ≤ _
    rw [LinearIsometryEquiv.norm_map]
    exact (ContinuousLinearMap.le_opNorm _ v).trans
      (mul_le_mul_of_nonneg_right (by simpa [dist_eq_norm] using hKl.dist_le hx hy)
        (norm_nonneg v))
  have hstep2 (l k : Fin (m + 1)) :
      ContDiffOn ℝ 2
        (fun x ↦ fderiv ℝ (fun y ↦ fderiv ℝ u y (EuclideanSpace.single l 1)) x
          (EuclideanSpace.single k 1)) (ball 0 (1 / 8)) := by
    obtain ⟨hwl_cd2, ⟨Kl, hwl_h2⟩, hpde_kl⟩ := hstep1 l
    obtain ⟨hgwk_cd, ⟨Kgwk, hgwk_h⟩⟩ := hgrad_wl_c1a k
    obtain ⟨hgwl_cd, ⟨Kgwl, hgwl_h⟩⟩ := hgrad_wl_c1a l
    exact contDiffOn_two_second_partial hα hα1 (fun _ ↦ rfl) (fun _ ↦ rfl) hΦ_sm hu_cd2
      hgrad_u_cd1 ha_ell_38 ha_cd_11 ha_h_11 hDF_cd_7 hDF_h_7 k hwl_cd2 hwl_h2 hgwk_cd hgwk_h
      hgwl_cd hgwl_h (hpde_kl k)
  have hu_cd3_part (l : Fin (m + 1)) :
      ContDiffOn ℝ 3 (fun x ↦ fderiv ℝ u x (EuclideanSpace.single l 1)) (ball 0 (1 / 8)) :=
    contDiffOn_succ_of_forall_partial (k := 2) isOpen_ball
      (((hstep1 l).1.differentiableOn two_ne_zero).mono (ball_subset_ball (by norm_num)))
      (hstep2 l)
  have hu_cd4 : ContDiffOn ℝ 4 u (ball 0 (1 / 8)) :=
    contDiffOn_succ_of_forall_partial (k := 3) isOpen_ball
      ((hu_cd.differentiableOn one_ne_zero).mono (ball_subset_ball (by norm_num)))
      hu_cd3_part
  exact ⟨hu_cd4, fun x hx ↦ hH_38 x (ball_subset_ball (by norm_num) hx)⟩

/-- **Elliptic `C⁴` bootstrap for weak `C^{1,α}` minimal graphs**: any `C^{1,α}` (`0 < α < 1`)
weak minimal graph `u : ℝⁿ → ℝ` (`n ≥ 1`, `‖∇u‖ ≤ 1 / 3`) on `ball 0 (1 / 2)` is `C⁴`
on `ball 0 (1 / 8)` with `graphMeanCurvature u = 0` pointwise on `ball 0 (1 / 8)`. -/
theorem contDiffOn_four_and_graphMeanCurvature_eq_zero_of_weak_minimal {n : ℕ} (hn : 1 ≤ n)
    {α Ku : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_cd : ContDiffOn ℝ 1 u (ball 0 (1 / 2)))
    (hu_grad : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2), ‖∇ u x‖ ≤ 1 / 3)
    (hu_hold : HolderOnWith Ku α (∇ u) (ball 0 (1 / 2)))
    (hweak : ∀ {φ : EuclideanSpace ℝ (Fin n) → ℝ},
      ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ ball 0 (1 / 2) →
      ∫ x in ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 2),
        ⟪(Real.sqrt (1 + ‖∇ u x‖ ^ 2))⁻¹ • ∇ u x, ∇ φ x⟫ = 0) :
    ContDiffOn ℝ 4 u (ball 0 (1 / 8)) ∧
    ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 8), graphMeanCurvature u x = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  exact contDiffOn_four_of_weak_minimal_succ hα hα1 hu_cd hu_grad hu_hold hweak

private lemma mem_openCylinder_iff_coords {n : ℕ} {r h : ℝ}
    {z : EuclideanSpace ℝ (Fin (n + 1))} :
    z ∈ openCylinder r h ↔
      ‖projInit n z‖ < r ∧ -h < z (Fin.last n) ∧ z (Fin.last n) < h := by
  have h1 := graphSplitCLE_mem_openCylinder_iff (n := n) (r := r) (h := h)
    (x := projInit n z) (t := z (Fin.last n))
  rwa [graphSplitCLE_projInit_last, mem_ball_zero_iff, mem_Ioo] at h1

/-- **Local `C⁴` classical minimal graph at any half-space tangent cone point**: combines
De Giorgi's `C^{1,α}` regularity theorem with the `C⁴` Schauder bootstrap. -/
theorem exists_contDiff_four_minimal_graph_of_halfSpace_tangentCone {n : ℕ} (hn : 1 ≤ n)
    {s : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hs : IsPerimeterMinimizerOn (⊤ : Opens _) s)
    {x₀ ν₀ : EuclideanSpace ℝ (Fin (n + 1))}
    (hx₀ : x₀ ∈ perimeterSupport (⊤ : Opens _) s) (hν₀ : ‖ν₀‖ = 1)
    {rseq : ℕ → ℝ} (hr_pos : ∀ k, 0 < rseq k) (hr_lim : Tendsto rseq atTop (𝓝 0))
    (hconv : ∀ R > 0, Tendsto (fun k ↦ volume
        ((((rseq k • ·) ⁻¹' ((· + x₀) ⁻¹' s)) ∆
          {z | ⟪z, ν₀⟫ < 0}) ∩ ball 0 R))
      atTop (𝓝 0)) :
    ∃ (r : ℝ) (_ : 0 < r)
      (Q : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1))),
      Q (eLast n) = ν₀ ∧
      ∃ (u : EuclideanSpace ℝ (Fin n) → ℝ),
        let s' : Set (EuclideanSpace ℝ (Fin (n + 1))) :=
          Q ⁻¹' ((r • ·) ⁻¹' ((· + x₀) ⁻¹' s))
        u 0 = 0 ∧
        gradient u 0 = 0 ∧
        LipschitzWith (1 / 3 : ℝ≥0) u ∧
        (∀ x', |u x'| ≤ 1 / 48) ∧
        ContDiffOn ℝ 4 u (ball 0 (1 / 8)) ∧
        (∀ x' ∈ ball 0 (1 / 8), ‖gradient u x'‖ ≤ 1 / 3) ∧
        (∀ x' ∈ ball 0 (1 / 8), graphMeanCurvature u x' = 0) ∧
        perimeterSupport (⊤ : Opens _) s' ∩ openCylinder (1 / 8) (1 / 2) =
          (fun x' ↦ graphSplitCLE n (x', u x')) '' ball 0 (1 / 8) ∧
        volume ((s' ∆ graphSubgraph u) ∩ openCylinder (1 / 8) (1 / 2)) = 0 := by
  obtain ⟨r, hr, Q, hQ, α, hα_pos, hα_le, K, u, hu0, hgrad0, hu_lip, hu_bd, hu_cd1, hgrad_bd,
    hgrad_hold, hgraph_eq, hsymm_zero, hweak⟩ :=
    exists_c1_holder_minimal_graph_of_halfSpace_tangentCone hn hs hx₀ hν₀ hr_pos hr_lim hconv
  have hα1 : α < 1 := by
    have : (α : ℝ) < 1 := by linarith
    exact_mod_cast this
  obtain ⟨hu_cd4, hH_zero⟩ :=
    contDiffOn_four_and_graphMeanCurvature_eq_zero_of_weak_minimal hn hα_pos hα1
      hu_cd1 hgrad_bd hgrad_hold hweak
  refine ⟨r, hr, Q, hQ, u, hu0, hgrad0, hu_lip, hu_bd, hu_cd4,
    fun x' hx' ↦ hgrad_bd x' (ball_subset_ball (by norm_num) hx'), hH_zero, ?_, ?_⟩
  · ext z
    constructor
    · rintro ⟨hz_s, hz_cyl⟩
      have hz_cyl2 : z ∈ openCylinder (1 / 2) (1 / 2) := by
        rw [mem_openCylinder_iff_coords] at hz_cyl ⊢
        exact ⟨by linarith [hz_cyl.1], hz_cyl.2.1, hz_cyl.2.2⟩
      have hmem : z ∈ (fun x' ↦ graphSplitCLE n (x', u x')) '' ball 0 (1 / 2) :=
        hgraph_eq ▸ ⟨hz_s, hz_cyl2⟩
      obtain ⟨x', _, rfl⟩ := hmem
      refine ⟨x', ?_, rfl⟩
      rw [mem_openCylinder_iff_coords, projInit_graphSplitCLE] at hz_cyl
      exact mem_ball_zero_iff.mpr hz_cyl.1
    · rintro ⟨x', hx', rfl⟩
      have hmem : graphSplitCLE n (x', u x') ∈
          perimeterSupport (⊤ : Opens _) (Q ⁻¹' ((r • ·) ⁻¹' ((· + x₀) ⁻¹' s))) ∩
            openCylinder (1 / 2) (1 / 2) :=
        hgraph_eq.symm ▸ ⟨x', ball_subset_ball (by norm_num) hx', rfl⟩
      refine ⟨hmem.1, mem_openCylinder_iff_coords.mpr ⟨?_, ?_, ?_⟩⟩
      · rw [projInit_graphSplitCLE]; exact mem_ball_zero_iff.mp hx'
      · rw [graphSplitCLE_last]; linarith [(abs_le.mp (hu_bd x')).1]
      · rw [graphSplitCLE_last]; linarith [(abs_le.mp (hu_bd x')).2]
  · refine measure_mono_null (inter_subset_inter_right _ fun z hz ↦ ?_) hsymm_zero
    rw [mem_openCylinder_iff_coords] at hz ⊢
    exact ⟨by linarith [hz.1], hz.2.1, hz.2.2⟩

end HigherBootstrap

end TauCeti
