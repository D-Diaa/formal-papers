/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.CurvatureDecomposition
public import PaperLib.Geometry.Riemannian.HarmonicCurvature

import PaperLib.Geometry.GeometricFlowsMinMax.PinchingImprovement
import PaperLib.Geometry.Riemannian.BusemannFunction
import TauCeti.Analysis.Calculus.DerivativeTest
import TauCeti.Geometry.Manifold.Riemannian.ArcLength

/-!
# Three-Dimensional Complete Positive-Ricci Harmonic-Curvature Rigidity

This module establishes global rigidity for complete, connected, boundaryless, smooth
$3$-dimensional Riemannian manifolds with harmonic curvature (equivalently Codazzi Ricci tensor),
positive-definite Ricci tensor, and nonnegative sectional curvature: every such manifold is
Einstein and hence of constant positive sectional curvature.

The proof combines the $3$-dimensional Lichnerowicz--Bochner algebraic gap
$3 u Z \le R_0 (-\Delta u)$ for $Z := |\mathrm{Ric}|^2 - R_0^2 / 3 \ge 0$ and
$u := R_0^2 / 6 - Z > 0$ with an elementary geodesic-ball cutoff maximum principle on
$\overline{B}(p, R)$ using the index form of radial and normal variations along minimizing
geodesics.

## Main declarations

- `TauCeti.Manifold.isEinstein_of_finrank_three_hasHarmonicCurvature_of_ricciTensor_pos`:
  every complete, preconnected, boundaryless, smooth $3$-dimensional Riemannian manifold with
  harmonic curvature, positive-definite Ricci tensor, and nonnegative sectional curvature is
  Einstein.
- `TauCeti.Manifold.isEinstein_of_finrank_three_hasCodazziRicci_of_ricciTensor_pos`:
  Codazzi Ricci tensor formulation of the $3$-dimensional rigidity theorem.
- `TauCeti.Manifold.hasConstantSectionalCurvature_of_finrank_three_hasHarmonicCurvature_pos`:
  constant positive sectional curvature $c = \mathrm{Scal}(x_0) / 6 > 0$ consequence in dimension
  $3$.
-/

public noncomputable section

open Bundle CovariantDerivative FiberBundle Filter Function Manifold MeasureTheory Metric Module
  Set Topology
open scoped ContDiff InnerProductSpace Manifold RealInnerProductSpace TauCeti Topology

namespace TauCeti.Manifold

/-! ### 1. Algebraic Gap and Cutoff Second-Derivative Estimate -/

section DimThreeRigidity

private theorem three_dim_ricci_reaction_algebra (k₁ k₂ k₃ : ℝ) :
    let l₁ := k₂ + k₃; let l₂ := k₁ + k₃; let l₃ := k₁ + k₂
    let R := l₁ + l₂ + l₃; let Z := l₁ ^ 2 + l₂ ^ 2 + l₃ ^ 2 - R ^ 2 / 3
    let u := R ^ 2 / 6 - Z
    let Q := l₁ * (l₁ ^ 2 - l₂ * k₃ - l₃ * k₂) +
      l₂ * (l₂ ^ 2 - l₁ * k₃ - l₃ * k₁) + l₃ * (l₃ ^ 2 - l₁ * k₂ - l₂ * k₁)
    u = 2 * (k₁ * k₂ + k₂ * k₃ + k₃ * k₁) ∧
      Z = (1 / 3 : ℝ) * ((k₁ - k₂) ^ 2 + (k₂ - k₃) ^ 2 + (k₃ - k₁) ^ 2) ∧
      2 * R * Q - 3 * u * Z =
        6 * ((k₁ - k₂) ^ 2 * k₃ ^ 2 + (k₂ - k₃) ^ 2 * k₁ ^ 2 + (k₃ - k₁) ^ 2 * k₂ ^ 2) := by
  dsimp only; exact ⟨by ring, by ring, by ring⟩

private theorem one_dim_cutoff_second_deriv_bound {U G : ℝ → ℝ} {u₁ u₂ r₀ g₁ g₂ R : ℝ}
    (hU₁ : HasDerivAt U u₁ 0) (hU₂ : HasDerivAt (deriv U) u₂ 0)
    (hG₀ : G 0 = r₀) (hG₁ : HasDerivAt G g₁ 0) (hG₂ : HasDerivAt (deriv G) g₂ 0)
    (hU_diff : ∀ᶠ s in 𝓝 (0 : ℝ), DifferentiableAt ℝ U s)
    (hG_diff : ∀ᶠ s in 𝓝 (0 : ℝ), DifferentiableAt ℝ G s)
    (hmin : ∀ᶠ s in 𝓝 (0 : ℝ),
      U 0 * (R ^ 2 - G s ^ 2) ^ 2 ≤ U s * (R ^ 2 - r₀ ^ 2) ^ 2) :
    -u₂ * (R ^ 2 - r₀ ^ 2) ^ 2 + 8 * U 0 * r₀ ^ 2 * g₁ ^ 2 ≤
      4 * U 0 * (R ^ 2 - r₀ ^ 2) * (g₁ ^ 2 + r₀ * g₂) := by
  let s₀ := R ^ 2 - r₀ ^ 2; let u₀ := U 0
  let K : ℝ → ℝ := fun s ↦ U s * s₀ ^ 2 - u₀ * (R ^ 2 - G s ^ 2) ^ 2
  have hK_min : IsLocalMin K 0 := by
    filter_upwards [hmin] with s hs; simp only [K, s₀, u₀, hG₀] at hs ⊢; linarith
  have hK_cont : ContinuousAt K 0 := by
    have := hU₁.continuousAt; have := hG₁.continuousAt; fun_prop
  have hdK_ev : deriv K =ᶠ[𝓝 (0 : ℝ)]
      fun s ↦ deriv U s * s₀ ^ 2 + 4 * u₀ * (R ^ 2 - G s ^ 2) * G s * deriv G s := by
    filter_upwards [hU_diff, hG_diff] with s hsU hsG
    have hdG2 : HasDerivAt (fun t ↦ R ^ 2 - G t ^ 2) (-(2 * G s * deriv G s)) s := by
      simpa only [zero_sub, Nat.add_one_sub_one, pow_one, Nat.cast_ofNat] using
        (hasDerivAt_const s (R ^ 2)).fun_sub (hsG.hasDerivAt.fun_pow 2)
    have hdV2 : HasDerivAt (fun t ↦ u₀ * (R ^ 2 - G t ^ 2) ^ 2)
        (u₀ * (2 * (R ^ 2 - G s ^ 2) * -(2 * G s * deriv G s))) s := by
      simpa only [Nat.add_one_sub_one, pow_one, Nat.cast_ofNat] using (hdG2.fun_pow 2).const_mul u₀
    have hdK := ((hsU.hasDerivAt.mul_const (s₀ ^ 2)).fun_sub hdV2).deriv; dsimp only [K]; linarith
  have hd2_rhs : HasDerivAt
      (fun s ↦ deriv U s * s₀ ^ 2 + 4 * u₀ * (R ^ 2 - G s ^ 2) * G s * deriv G s)
      (u₂ * s₀ ^ 2 + 4 * u₀ * (-2 * r₀ * g₁) * r₀ * g₁ +
        4 * u₀ * s₀ * g₁ * g₁ + 4 * u₀ * s₀ * r₀ * g₂) 0 := by
    have hG_sq : HasDerivAt (fun s ↦ R ^ 2 - G s ^ 2) (-2 * r₀ * g₁) 0 :=
      ((hasDerivAt_const (0 : ℝ) (R ^ 2)).fun_sub (hG₁.fun_pow 2)).congr_deriv (by rw [hG₀]; ring)
    have h2b : HasDerivAt (fun s ↦ 4 * u₀ * (R ^ 2 - G s ^ 2) * G s)
        (4 * u₀ * (-2 * r₀ * g₁) * r₀ + 4 * u₀ * s₀ * g₁) 0 := by
      simpa only [hG₀, s₀] using (hG_sq.const_mul (4 * u₀)).fun_mul hG₁
    exact ((hU₂.mul_const (s₀ ^ 2)).fun_add
      ((h2b.fun_mul hG₂).congr_deriv (by rw [hG₁.deriv, hG₀]))).congr_deriv (by ring)
  have hd2K : deriv (deriv K) 0 =
      u₂ * s₀ ^ 2 - 8 * u₀ * r₀ ^ 2 * g₁ ^ 2 + 4 * u₀ * s₀ * (g₁ ^ 2 + r₀ * g₂) := by
    rw [(hd2_rhs.congr_of_eventuallyEq hdK_ev).deriv]; ring
  have hnn : 0 ≤ deriv (deriv K) 0 := TauCeti.deriv_deriv_nonneg_of_isLocalMin hK_cont hK_min
  dsimp only [s₀, u₀] at hd2K; linarith

/-! ### 2. Three-Dimensional Bochner Gap Inequality -/

section DimThreeBochner

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

local notation "∇" => leviCivitaConnection I M

private theorem three_dim_bochner_gap_ineq
    (hdim : Module.finrank ℝ E = 3) (hharm : HasHarmonicCurvature I M)
    {R₀ : ℝ} (hscal : ∀ y : M, ∇.scalarCurvature y = R₀) (x : M)
    (hRic_pos : ∀ v : TangentSpace I x, v ≠ 0 → 0 < ∇.ricciTensor x v v)
    (hK_nn : ∀ v w : TangentSpace I x,
      0 ≤ ∇.sectionalCurvature (isMetricCompatible_leviCivitaConnection I) x v w) :
    let Z : M → ℝ := fun y ↦ bilinTensorNormSq I M (ricciTensorCLM I M y) - R₀ ^ 2 / 3
    let u : M → ℝ := fun y ↦ R₀ ^ 2 / 6 - Z y
    0 < R₀ ∧ 0 ≤ Z x ∧ 0 < u x ∧ 3 * u x * Z x ≤ R₀ * (-laplaceBeltrami I u x) := by
  dsimp only; classical
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsContMDiffRiemannianBundle I 1 E (fun y : M ↦ TangentSpace I y) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have hmc := isMetricCompatible_leviCivitaConnection (I := I) (M := M)
  have ht := torsion_leviCivitaConnection_eq_zero (I := I) (M := M)
  have hfin3 : Module.finrank ℝ (TangentSpace I x) = 3 := by rw [TauCeti.finrank_tangentSpace, hdim]
  let A : TangentSpace I x →ₗ[ℝ] TangentSpace I x :=
    { toFun := fun w ↦ (InnerProductSpace.toDual ℝ (TangentSpace I x)).symm (ricciTensorCLM I M x w)
      map_add' := fun _ _ ↦ by simp
      map_smul' := fun _ _ ↦ by simp }
  have hA_inner (a c : TangentSpace I x) : inner ℝ (A a) c = ∇.ricciTensor x a c := by
    change inner ℝ ((InnerProductSpace.toDual ℝ (TangentSpace I x)).symm
      (ricciTensorCLM I M x a)) c = _
    rw [InnerProductSpace.toDual_symm_apply, ricciTensorCLM_apply]
  have hA_symm : A.IsSymmetric := fun a c ↦ by
    rw [hA_inner, real_inner_comm, hA_inner]
    exact IsMetricCompatible.ricciTensor_comm ∇ hmc ht x a c
  let e := hA_symm.eigenvectorBasis hfin3; let lam : Fin 3 → ℝ := hA_symm.eigenvalues hfin3
  have heig (i j : Fin 3) : ∇.ricciTensor x (e i) (e j) = if i = j then lam i else 0 := by
    rw [← hA_inner, hA_symm.apply_eigenvectorBasis hfin3 i, real_inner_smul_left,
      orthonormal_iff_ite.mp e.orthonormal i j]
    change lam i * (if i = j then (1 : ℝ) else 0) = _; split_ifs <;> ring
  have hlam_pos (i : Fin 3) : 0 < lam i := by
    have h := hRic_pos (e i) (e.orthonormal.ne_zero i); rwa [heig i i, ite_eq_left rfl] at h
  have hR₀_eq : R₀ = lam 0 + lam 1 + lam 2 := by
    rw [← hscal x, ∇.scalarCurvature_eq_sum x e, Fin.sum_univ_three]; simp only [heig, ↓reduceIte]
  have hR₀_pos : 0 < R₀ := by linarith [hlam_pos 0, hlam_pos 1, hlam_pos 2]
  have hS2_eq : bilinTensorNormSq I M (ricciTensorCLM I M x) =
      lam 0 ^ 2 + lam 1 ^ 2 + lam 2 ^ 2 := by
    rw [bilinTensorNormSq_def, bilinTensorInner_eq_sum I M e]
    simp only [ricciTensorCLM_apply, Fin.sum_univ_three, heig, Fin.isValue, Fin.reduceEq,
      ↓reduceIte]; ring
  have hK_eq {i j : Fin 3} (hij : i ≠ j) :
      ⟪∇.curvatureTensor x (e i) (e j) (e j), e i⟫_ℝ = ∇.sectionalCurvature hmc x (e i) (e j) := by
    refine (∇.sectionalCurvature_eq_of_orthonormal hmc x (e i) (e j)
      (orthonormal_iff_ite.mpr fun a c ↦ ?_)).symm
    have h := orthonormal_iff_ite.mp e.orthonormal
    fin_cases a <;> fin_cases c <;> simp [h, hij, hij.symm]
  let k₁ := ∇.sectionalCurvature hmc x (e 1) (e 2)
  let k₂ := ∇.sectionalCurvature hmc x (e 0) (e 2)
  let k₃ := ∇.sectionalCurvature hmc x (e 0) (e 1)
  have hself (i : Fin 3) : ⟪∇.curvatureTensor x (e i) (e i) (e i), e i⟫_ℝ = 0 := by
    rw [∇.curvatureTensor_self]; simp
  have hlam_sum (i : Fin 3) :
      lam i = ∑ k : Fin 3, ⟪∇.curvatureTensor x (e i) (e k) (e k), e i⟫_ℝ := by
    have h := ∇.ricciTensor_eq_sum_inner x e (e i) (e i); rw [heig i i, ite_eq_left rfl] at h
    refine h.trans (Finset.sum_congr rfl fun k _ ↦ ?_)
    rw [real_inner_comm, ∇.curvatureTensor_antisymm x (e k) (e i), LinearMap.neg_apply,
      inner_neg_left, hmc.inner_curvatureTensor_eq_neg, neg_neg, real_inner_comm]
  have hlam0 : lam 0 = k₂ + k₃ := by
    have h := hlam_sum 0; rw [Fin.sum_univ_three] at h; simp only [hself] at h
    rw [hK_eq (by decide : (0 : Fin 3) ≠ 1), hK_eq (by decide : (0 : Fin 3) ≠ 2)] at h; linarith
  have hlam1 : lam 1 = k₁ + k₃ := by
    have h := hlam_sum 1; rw [Fin.sum_univ_three] at h; simp only [hself] at h
    rw [hK_eq (by decide : (1 : Fin 3) ≠ 0), hmc.sectionalCurvature_comm x (e 1) (e 0),
      hK_eq (by decide : (1 : Fin 3) ≠ 2)] at h; linarith
  have hlam2 : lam 2 = k₁ + k₂ := by
    have h := hlam_sum 2; rw [Fin.sum_univ_three] at h; simp only [hself] at h
    rw [hK_eq (by decide : (2 : Fin 3) ≠ 0), hmc.sectionalCurvature_comm x (e 2) (e 0),
      hK_eq (by decide : (2 : Fin 3) ≠ 1), hmc.sectionalCurvature_comm x (e 2) (e 1)] at h; linarith
  obtain ⟨hu_alg, hZ_alg, hQ_alg⟩ := three_dim_ricci_reaction_algebra k₁ k₂ k₃
  rw [← hlam0, ← hlam1, ← hlam2, ← hR₀_eq, ← hS2_eq] at hu_alg hZ_alg hQ_alg
  have hu_pos : 0 < R₀ ^ 2 / 6 - (bilinTensorNormSq I M (ricciTensorCLM I M x) - R₀ ^ 2 / 3) := by
    rw [hu_alg]; by_contra hle
    have := mul_nonneg (hK_nn (e 1) (e 2)) (hK_nn (e 0) (e 2))
    have := mul_nonneg (hK_nn (e 0) (e 2)) (hK_nn (e 0) (e 1))
    have := mul_nonneg (hK_nn (e 0) (e 1)) (hK_nn (e 1) (e 2))
    rcases mul_eq_zero.mp (show k₁ * k₂ = 0 by linarith) with _ | _
    · rcases mul_eq_zero.mp (show k₂ * k₃ = 0 by linarith) with _ | _ <;>
        linarith [hlam_pos 1, hlam_pos 2, hlam1, hlam2]
    · rcases mul_eq_zero.mp (show k₃ * k₁ = 0 by linarith) with _ | _ <;>
        linarith [hlam_pos 0, hlam_pos 2, hlam0, hlam2]
  have hdRic_diag (i : Fin 3) : bilinTensorLaplacian I M (ricciTensorCLM I M) x (e i) (e i) =
      lam i ^ 2 - ∑ k : Fin 3, lam k * ⟪∇.curvatureTensor x (e k) (e i) (e i), e k⟫_ℝ := by
    rw [bilinTensorLaplacian_ricciTensorCLM_of_hasHarmonicCurvature hharm x e (e i) (e i)]; congr 1
    · simp only [Fin.sum_univ_three, heig]; fin_cases i <;> simp [sq]
    · exact Finset.sum_congr rfl fun k _ ↦ by
        simp only [Fin.sum_univ_three, heig]; fin_cases k <;> simp
  have hQ_eq : bilinTensorInner I M (bilinTensorLaplacian I M (ricciTensorCLM I M) x)
        (ricciTensorCLM I M x) =
      lam 0 * (lam 0 ^ 2 - lam 1 * k₃ - lam 2 * k₂) +
        lam 1 * (lam 1 ^ 2 - lam 0 * k₃ - lam 2 * k₁) +
        lam 2 * (lam 2 ^ 2 - lam 0 * k₂ - lam 1 * k₁) := by
    rw [bilinTensorInner_eq_sum I M e]
    simp only [ricciTensorCLM_apply, Fin.sum_univ_three, heig, Fin.isValue, Fin.reduceEq,
      ↓reduceIte, mul_zero, add_zero, zero_add, hdRic_diag, hself]
    rw [hK_eq (by decide : (1 : Fin 3) ≠ 0), hmc.sectionalCurvature_comm x (e 1) (e 0),
      hK_eq (by decide : (2 : Fin 3) ≠ 0), hmc.sectionalCurvature_comm x (e 2) (e 0),
      hK_eq (by decide : (0 : Fin 3) ≠ 1), hK_eq (by decide : (2 : Fin 3) ≠ 1),
      hmc.sectionalCurvature_comm x (e 2) (e 1), hK_eq (by decide : (0 : Fin 3) ≠ 2),
      hK_eq (by decide : (1 : Fin 3) ≠ 2)]; dsimp only [k₁, k₂, k₃]; ring
  have hS_sm : ContMDiff I 𝓘(ℝ) 2 (fun y ↦ bilinTensorNormSq I M (ricciTensorCLM I M y)) :=
    (contMDiff_bilinTensorNormSq (contMDiff_ricciTensorCLM I M)).of_le (m := 2) (by simp)
  have hlap_u : -laplaceBeltrami I (fun y ↦ R₀ ^ 2 / 6 -
      (bilinTensorNormSq I M (ricciTensorCLM I M y) - R₀ ^ 2 / 3)) x =
      laplaceBeltrami I (fun y ↦ bilinTensorNormSq I M (ricciTensorCLM I M y)) x := by
    have h1 := laplaceBeltrami_sub I (f := fun _ : M ↦ R₀ ^ 2 / 6) contMDiff_const
      (hS_sm.sub (contMDiff_const (c := R₀ ^ 2 / 3))) x
    have h2 := laplaceBeltrami_sub I hS_sm (g := fun _ : M ↦ R₀ ^ 2 / 3) contMDiff_const x
    rw [Pi.sub_def] at h1 h2; rw [h1, h2, laplaceBeltrami_const I, laplaceBeltrami_const I]; ring
  have hboch := laplaceBeltrami_bilinTensorNormSq (contMDiff_ricciTensorCLM I M) x e
  have hRG : 0 ≤ R₀ * ∑ k : Fin 3,
      bilinTensorNormSq I M (bilinTensorConn I M (ricciTensorCLM I M) x (e k)) :=
    mul_nonneg hR₀_pos.le (Finset.sum_nonneg fun k _ ↦ bilinTensorNormSq_nonneg I M _)
  have h6_nn : 0 ≤ 6 * ((k₁ - k₂) ^ 2 * k₃ ^ 2 + (k₂ - k₃) ^ 2 * k₁ ^ 2 +
      (k₃ - k₁) ^ 2 * k₂ ^ 2) := by positivity
  refine ⟨hR₀_pos, by rw [hZ_alg]; positivity, hu_pos, ?_⟩
  rw [hlap_u, hboch, mul_add, hQ_eq]
  linarith [show R₀ * (2 * (lam 0 * (lam 0 ^ 2 - lam 1 * k₃ - lam 2 * k₂) +
      lam 1 * (lam 1 ^ 2 - lam 0 * k₃ - lam 2 * k₁) +
      lam 2 * (lam 2 ^ 2 - lam 0 * k₂ - lam 1 * k₁))) =
    2 * R₀ * (lam 0 * (lam 0 ^ 2 - lam 1 * k₃ - lam 2 * k₂) +
      lam 1 * (lam 1 ^ 2 - lam 0 * k₃ - lam 2 * k₁) +
      lam 2 * (lam 2 ^ 2 - lam 0 * k₂ - lam 1 * k₁)) by ring,
    show R₀ * (2 * ∑ k : Fin 3,
        bilinTensorNormSq I M (bilinTensorConn I M (ricciTensorCLM I M) x (e k))) =
      2 * (R₀ * ∑ k : Fin 3,
        bilinTensorNormSq I M (bilinTensorConn I M (ricciTensorCLM I M) x (e k))) by ring]

end DimThreeBochner

/-! ### 3. Geodesic-Ball Cutoff Maximum Principle and Global Rigidity -/

section DimThreeComplete

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]

local notation "∇" => leviCivitaConnection I M

omit [IsRiemannianManifold I M] [CompleteSpace M] in
private theorem isGeodesicCurve_exp_smul_of_eq_univ
    {q : M} (hdom : expDomain I M q = univ) (w : TangentSpace I q) :
    IsGeodesicCurve I (fun s : ℝ ↦ riemannianExp I M q (s • w)) := by
  have hJ : geodesicInterval I M q w = univ := by
    rw [geodesicInterval_eq_preimage_expDomain, hdom, preimage_univ]
  rw [show (fun s : ℝ ↦ riemannianExp I M q (s • w)) = maximalGeodesic I M q w from
    funext fun s ↦ riemannianExp_smul q w s, ← isGeodesicCurveOn_univ, ← hJ]
  exact (isGeodesicCurveOnFrom_maximalGeodesic q w).isGeodesicCurveOn

omit [IsRiemannianManifold I M] [CompleteSpace M] in
private theorem geodesicIndexForm_linear_parallel_le
    (hK_nn : ∀ (x : M) (v w : TangentSpace I x),
      0 ≤ ∇.sectionalCurvature (isMetricCompatible_leviCivitaConnection I) x v w)
    {r₀ : ℝ} (hr₀ : 0 < r₀) {σ : ℝ → M} (hσ_geo : IsGeodesicCurve I σ)
    (hσ_speed : ∀ t : ℝ, ‖curveVelocity I σ t‖ = 1)
    {W : ∀ t : ℝ, TangentSpace I (σ t)}
    (hW_sm : ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞ (fun t ↦ TotalSpace.mk' E (σ t) (W t)))
    (hW_par : ∀ t : ℝ, ∇.alongCurve σ W t = 0) (hW_norm : ∀ t : ℝ, ‖W t‖ = 1) :
    geodesicIndexForm I σ (fun t ↦ (1 - t / r₀) • W t) (fun t ↦ (1 - t / r₀) • W t) 0 r₀ ≤
      1 / r₀ := by
  have hmc := isMetricCompatible_leviCivitaConnection (I := I) (M := M)
  let χ : ℝ → ℝ := fun t ↦ 1 - t / r₀; let V : ∀ t, TangentSpace I (σ t) := fun t ↦ χ t • W t
  have hV_sm : ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞ (fun t ↦ TotalSpace.mk' E (σ t) (V t)) :=
    (contMDiff_iff_contDiff.mpr (contDiff_const.sub (contDiff_id.div_const r₀))).smul_totalSpace
      hW_sm
  rw [geodesicIndexForm_eq_integral_alongCurve isOpen_univ (subset_univ _)
    (hV_sm.of_le (by simp)).contMDiffOn (hV_sm.of_le (by simp)).contMDiffOn]
  have hpt (t : ℝ) : ⟪∇.alongCurve σ V t, ∇.alongCurve σ V t⟫_ℝ -
      ⟪∇.curvatureTensor (σ t) (V t) (curveVelocity I σ t) (curveVelocity I σ t), V t⟫_ℝ =
      (1 / r₀) ^ 2 - (1 - t / r₀) ^ 2 *
        ⟪∇.curvatureTensor (σ t) (W t) (curveVelocity I σ t) (curveVelocity I σ t), W t⟫_ℝ := by
    have hχ_d : HasDerivAt χ (-(1 / r₀)) t := by
      simpa only [zero_sub] using
        (hasDerivAt_const t (1 : ℝ)).fun_sub ((hasDerivAt_id' t).div_const r₀)
    have hW_coord := differentiableAt_sectionCoord σ W ((hW_sm t).mdifferentiableAt (by simp))
      (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) _)
    have hDtV : ∇.alongCurve σ V t = (-(1 / r₀)) • W t := by
      simpa only [alongCurveWithin_univ, derivWithin_univ, hχ_d.deriv, hW_par t, smul_zero,
        add_zero] using alongCurveWithin_smul ∇ σ W χ univ
        hχ_d.differentiableAt.differentiableWithinAt hW_coord.differentiableWithinAt (t := t)
    rw [hDtV, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, hW_norm t]
    dsimp only [V, χ]
    simp only [map_smul, LinearMap.smul_apply, real_inner_smul_left, real_inner_smul_right]; ring
  have hcurv_nn (t : ℝ) :
      0 ≤ ⟪∇.curvatureTensor (σ t) (W t) (curveVelocity I σ t) (curveVelocity I σ t), W t⟫_ℝ := by
    set uσ := curveVelocity I σ t; have huσ : ‖uσ‖ = 1 := hσ_speed t
    set z := W t - ⟪W t, uσ⟫_ℝ • uσ
    have hz_orth : ⟪z, uσ⟫_ℝ = 0 := by
      rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, huσ]; ring
    have hz_eq : ⟪∇.curvatureTensor (σ t) (W t) uσ uσ, W t⟫_ℝ =
        ⟪∇.curvatureTensor (σ t) z uσ uσ, z⟫_ℝ := by
      have hRu : ∇.curvatureTensor (σ t) uσ uσ uσ = 0 := by rw [∇.curvatureTensor_self]; rfl
      have horth_c : ⟪∇.curvatureTensor (σ t) z uσ uσ, uσ⟫_ℝ = 0 :=
        CharZero.eq_neg_self_iff.mp <| by
          simpa [real_inner_comm] using hmc.inner_curvatureTensor_eq_neg (σ t) z uσ uσ uσ
      conv_lhs => rw [show W t = z + ⟪W t, uσ⟫_ℝ • uσ by simp [z]]
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hRu, smul_zero,
        add_zero, inner_add_right, real_inner_smul_right, horth_c, mul_zero]
    rw [hz_eq]; by_cases hz0 : z = 0
    · simp [hz0]
    · have hdet_pos : 0 < (Matrix.gram ℝ ![z, uσ]).det := by
        rw [Matrix.real_det_gram_fin_two, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
          huσ, hz_orth, one_pow, mul_one, zero_pow two_ne_zero, sub_zero]
        exact sq_pos_of_pos (norm_pos_iff.mpr hz0)
      have hk := hK_nn (σ t) z uσ
      rw [∇.sectionalCurvature_apply, le_div_iff₀ hdet_pos, zero_mul] at hk; exact hk
  have hint_lhs : IntervalIntegrable (fun t : ℝ ↦ (1 / r₀) ^ 2 - (1 - t / r₀) ^ 2 *
      ⟪∇.curvatureTensor (σ t) (W t) (curveVelocity I σ t) (curveVelocity I σ t), W t⟫_ℝ)
      volume 0 r₀ := by
    have hvel_on : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent (⊤ : ℕ∞)
        (fun t ↦ TotalSpace.mk' E (σ t) (curveVelocity I σ t)) (Icc 0 r₀) :=
      (((isGeodesicCurveOn_univ.mpr hσ_geo).contMDiffOn_curveVelocityLiftWithin_infty.of_le
        (by simp)).mono (subset_univ _)).congr fun t _ ↦ by
        rw [curveVelocityLiftWithin_apply, curveVelocityWithin_univ]
    have hW_on := (hW_sm.of_le (m := (⊤ : ℕ∞)) (by simp)).contMDiffOn (s := Icc 0 r₀)
    have hc := continuousOn_inner_sectionAlong
      (contMDiffOn_curvatureTensor_sectionAlong ∇ hW_on hvel_on hvel_on).continuousOn
      hW_on.continuousOn
    exact (continuousOn_const.sub ((by fun_prop : ContinuousOn (fun t : ℝ ↦ (1 - t / r₀) ^ 2)
      (Icc 0 r₀)).mul hc)).intervalIntegrable_of_Icc hr₀.le
  rw [intervalIntegral.integral_congr fun t _ ↦ hpt t]
  calc ∫ t in (0 : ℝ)..r₀, ((1 / r₀) ^ 2 - (1 - t / r₀) ^ 2 *
        ⟪∇.curvatureTensor (σ t) (W t) (curveVelocity I σ t) (curveVelocity I σ t), W t⟫_ℝ)
      ≤ ∫ _ in (0 : ℝ)..r₀, (1 / r₀) ^ 2 :=
        intervalIntegral.integral_mono_on hr₀.le hint_lhs intervalIntegrable_const fun t _ ↦ by
          nlinarith [mul_nonneg (sq_nonneg (1 - t / r₀)) (hcurv_nn t)]
    _ = 1 / r₀ := by
        rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]; field_simp [hr₀.ne']

private theorem exists_perp_geodesic_dist_upper_curve
    (hK_nn : ∀ (x : M) (v w : TangentSpace I x),
      0 ≤ ∇.sectionalCurvature (isMetricCompatible_leviCivitaConnection I) x v w)
    {p q : M} {r₀ : ℝ} (hr₀ : 0 < r₀)
    {γ : ℝ → M} (hγ_geo : IsGeodesicCurve I γ) (hγ0 : γ 0 = p) (hγr : γ r₀ = q)
    (hγ_speed : ∀ t : ℝ, ‖curveVelocity I γ t‖ = 1)
    {w : TangentSpace I q} (hw_norm : ‖w‖ = 1)
    (hw_orth : ⟪w, hγr ▸ curveVelocity I γ r₀⟫_ℝ = 0) :
    ∃ G : ℝ → ℝ, G 0 = r₀ ∧ HasDerivAt G 0 0 ∧
      (∃ g₂ : ℝ, HasDerivAt (deriv G) g₂ 0 ∧ g₂ ≤ 1 / r₀) ∧
      (∀ᶠ s in 𝓝 (0 : ℝ), DifferentiableAt ℝ G s) ∧
      ∀ s : ℝ, dist p (riemannianExp I M q (s • w)) ≤ G s := by
  have hmc := isMetricCompatible_leviCivitaConnection (I := I) (M := M)
  let σ : ℝ → M := γ ∘ fun t : ℝ ↦ (-1 : ℝ) * t + r₀
  have hσ_geo : IsGeodesicCurve I σ := hγ_geo.comp_affine (-1) r₀
  have hσ0 : σ 0 = q := by dsimp only [σ, Function.comp_apply]; rw [mul_zero, zero_add, hγr]
  have hσr : σ r₀ = p := by
    dsimp only [σ, Function.comp_apply]; rw [show (-1 : ℝ) * r₀ + r₀ = 0 by ring, hγ0]
  have hσ_vel (t : ℝ) : curveVelocity I σ t = -curveVelocity I γ ((-1 : ℝ) * t + r₀) := by
    have haff : HasDerivAt (fun s : ℝ ↦ (-1 : ℝ) * s + r₀) (-1 : ℝ) t := by
      simpa only [mul_one] using ((hasDerivAt_id' t).const_mul (-1 : ℝ)).add_const r₀
    simpa only [neg_one_smul] using
      curveVelocity_comp haff ((hγ_geo.contMDiff_infty _).mdifferentiableAt (by simp))
  have hσ_speed (t : ℝ) : ‖curveVelocity I σ t‖ = 1 := by rw [hσ_vel, norm_neg, hγ_speed]
  obtain ⟨W, hW0, hW_sm, hW_par, -⟩ :=
    hσ_geo.exists_parallelSection_univ 0 (hσ0.symm ▸ w : TangentSpace I (σ 0))
  have hW_norm (t : ℝ) : ‖W t‖ = 1 := by
    have hdw (s : ℝ) := (differentiableAt_sectionCoord σ W ((hW_sm s).mdifferentiableAt (by simp))
      (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) _)).differentiableWithinAt
      (s := univ)
    have hconst := hmc.inner_eq_of_alongCurveWithin_eq_zero (s := univ) isPreconnected_univ
      (fun s _ ↦ ((hσ_geo.contMDiff_infty s).mdifferentiableAt (by simp)).mdifferentiableWithinAt)
      (fun s _ ↦ hdw s) (fun s _ ↦ hdw s)
      (fun s _ ↦ by rw [alongCurveWithin_univ]; exact hW_par s)
      (fun s _ ↦ by rw [alongCurveWithin_univ]; exact hW_par s) (mem_univ t) (mem_univ 0)
    have hcast : ∀ (q' : M) (hq' : q' = q) (v : TangentSpace I q),
        ⟪(hq'.symm ▸ v : TangentSpace I q'), (hq'.symm ▸ v : TangentSpace I q')⟫_ℝ = ⟪v, v⟫_ℝ :=
      fun q' hq' v ↦ by subst hq'; rfl
    rw [real_inner_self_eq_norm_sq, hW0, hcast (σ 0) hσ0 w, real_inner_self_eq_norm_sq,
      hw_norm, one_pow] at hconst; nlinarith [norm_nonneg (W t)]
  have hW0_orth : ⟪W 0, curveVelocity I σ 0⟫_ℝ = 0 := by
    rw [hW0, hσ_vel 0]
    have hgen : ∀ (r' : ℝ) (hr' : r' = r₀) (hq' : γ r' = q),
        ⟪(hq'.symm ▸ w : TangentSpace I (γ r')), -curveVelocity I γ r'⟫_ℝ =
          -⟪w, hγr ▸ curveVelocity I γ r₀⟫_ℝ := fun r' hr' hq' ↦ by subst hr'; subst hq'; simp
    rw [hgen ((-1 : ℝ) * 0 + r₀) (by ring) hσ0, hw_orth, neg_zero]
  let V : ∀ t, TangentSpace I (σ t) := fun t ↦ (1 - t / r₀) • W t
  have hV_sm : ContMDiff 𝓘(ℝ, ℝ) I.tangent ∞ (fun t ↦ TotalSpace.mk' E (σ t) (V t)) :=
    (contMDiff_iff_contDiff.mpr (contDiff_const.sub (contDiff_id.div_const r₀))).smul_totalSpace
      hW_sm
  let F : ℝ → ℝ → M := exponentialVariation I σ V
  let G : ℝ → ℝ := fun s ↦ r₀ / 2 + energy I (F s) 0 r₀
  have hF_c2 : ∀ t ∈ uIcc (0 : ℝ) r₀,
      ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I 2 (fun z : ℝ × ℝ ↦ F z.1 z.2) (0, t) :=
    fun t _ ↦ contMDiffAt_exponentialVariation_zero σ V ((hV_sm t).of_le (by simp))
  have hG0 : G 0 = r₀ := by
    dsimp only [G, F]; rw [exponentialVariation_zero, energy_def]
    simp_rw [hσ_speed, one_pow, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
    ring
  have hG1 : HasDerivAt G 0 0 := by
    have hdE := TauCeti.Manifold.hasDerivAt_energy hF_c2
    have hF0 : F 0 = σ := exponentialVariation_zero σ V
    have hVr : variationField I F r₀ = 0 := by
      dsimp only [F, V]; rw [variationField_exponentialVariation, div_self hr₀.ne', sub_self,
        zero_smul]; rfl
    have hV0 : ⟪variationField I F 0, curveVelocity I (F 0) 0⟫_ℝ = 0 := by
      have hgen : ∀ (γ₀ : ℝ → M) (hγ₀ : γ₀ = σ) (v₀ : TangentSpace I (γ₀ 0)),
          HEq v₀ (W 0) → ⟪v₀, curveVelocity I γ₀ 0⟫_ℝ = ⟪W 0, curveVelocity I σ 0⟫_ℝ := by
        intro γ₀ hγ₀ v₀ hv₀; subst hγ₀; cases eq_of_heq hv₀; rfl
      have hv0 : variationField I F 0 = W 0 := by
        dsimp only [F, V]; rw [variationField_exponentialVariation, zero_div, sub_zero, one_smul]
      rw [hgen (F 0) hF0 (variationField I F 0) (heq_of_eq hv0), hW0_orth]
    have hint0 : (∫ t in (0 : ℝ)..r₀, ⟪variationField I F t, ∇.acceleration (F 0) t⟫_ℝ) = 0 := by
      simp_rw [show ∀ t, ⟪variationField I F t, ∇.acceleration (F 0) t⟫_ℝ = 0 from fun t ↦ by
        rw [show ∇.acceleration (F 0) t = 0 from by
          rw [hF0]; exact (isGeodesicCurve_iff.mp hσ_geo).2 t, inner_zero_right]]
      exact intervalIntegral.integral_zero
    have hdE0 : HasDerivAt (fun s ↦ energy I (F s) 0 r₀) 0 0 :=
      hdE.congr_deriv (by rw [hVr, inner_zero_left, hV0, hint0]; ring)
    simpa only [add_zero] using (hasDerivAt_const (0 : ℝ) (r₀ / 2)).fun_add hdE0
  have hG_diff : ∀ᶠ s in 𝓝 (0 : ℝ), DifferentiableAt ℝ G s :=
    (eventually_differentiableAt_energy hF_c2).mono fun _ hs ↦
      (differentiableAt_const (r₀ / 2)).add hs
  have hG2 : ∃ g₂ : ℝ, HasDerivAt (deriv G) g₂ 0 ∧ g₂ ≤ 1 / r₀ := by
    have hσ_uIoo : IsGeodesicCurveOn I σ (uIoo 0 r₀) := by
      rw [uIoo_of_le hr₀.le]
      exact (isGeodesicCurveOn_univ.mpr hσ_geo).mono isOpen_Ioo.uniqueDiffOn (subset_univ _)
    exact ⟨geodesicIndexForm I σ V V 0 r₀,
      (hasDerivAt_deriv_energy_exponentialVariation hσ_uIoo
        (fun t _ ↦ (hV_sm t).of_le (by simp))).congr_of_eventuallyEq
        (Eventually.of_forall fun s ↦ by dsimp only [G, F]; rw [deriv_const_add]),
      geodesicIndexForm_linear_parallel_le hK_nn hr₀ hσ_geo hσ_speed hW_sm hW_par hW_norm⟩
  refine ⟨G, hG0, hG1, hG2, hG_diff, fun s ↦ ?_⟩
  have hFs_sm : ContMDiff 𝓘(ℝ, ℝ) I ∞ (F s) := by
    have hexp_all : ContMDiff I.tangent I ∞
        (fun z : TangentBundle I M ↦ riemannianExp I M z.proj z.2) := by
      have huniv : {z : TangentBundle I M | z.2 ∈ expDomain I M z.proj} = univ := by
        ext z; simp only [mem_ofPred_eq, mem_univ, iff_true]
        exact (expDomain_eq_univ_of_completeSpace (I := I) z.proj) ▸ mem_univ z.2
      simpa only [huniv, contMDiffOn_univ] using
        contMDiffOn_riemannianExp_tangentBundle (I := I) (M := M)
    exact contMDiffOn_univ.mp <|
      (hexp_all.comp ((contMDiff_const (c := s)).smul_totalSpace hV_sm)).contMDiffOn.congr
        fun t _ ↦ by dsimp only [F, Function.comp_apply]; exact exponentialVariation_apply σ V s t
  have hFs_0 : F s 0 = riemannianExp I M q (s • w) := by
    dsimp only [F, V]; rw [exponentialVariation_apply, zero_div, sub_zero, one_smul, hW0]
    have hcast : ∀ (q' : M) (hq' : q' = q) (u : TangentSpace I q),
        riemannianExp I M q' (s • (hq'.symm ▸ u : TangentSpace I q')) =
          riemannianExp I M q (s • u) := fun q' hq' u ↦ by subst hq'; rfl
    exact hcast (σ 0) hσ0 w
  have hFs_r : F s r₀ = p := by
    dsimp only [F, V]
    rw [exponentialVariation_apply, div_self hr₀.ne', sub_self, zero_smul, smul_zero,
      riemannianExp_zero, hσr]
  have hvel_int : IntervalIntegrable (fun t ↦ ‖curveVelocity I (F s) t‖ ^ 2) volume 0 r₀ := by
    let _ : IsManifold I ((⊤ : ℕ∞) + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
    have hvel_on : ContMDiffOn 𝓘(ℝ, ℝ) I.tangent (⊤ : ℕ∞)
        (fun t ↦ TotalSpace.mk' E (F s t) (curveVelocity I (F s) t)) (Icc 0 r₀) :=
      ((((hFs_sm.of_le (m := (⊤ : ℕ∞) + 1) (by simp)).contMDiffOn
        (s := univ)).contMDiffOn_curveVelocityLiftWithin le_rfl isOpen_univ.uniqueMDiffOn).mono
        (subset_univ _)).congr fun t _ ↦ by
        rw [curveVelocityLiftWithin_apply, curveVelocityWithin_univ]
    exact ((continuousOn_inner_sectionAlong hvel_on.continuousOn hvel_on.continuousOn).congr
      fun t _ ↦ (real_inner_self_eq_norm_sq _).symm).intervalIntegrable_of_Icc hr₀.le
  have hdist_le : dist p (riemannianExp I M q (s • w)) ≤ √(2 * r₀ * energy I (F s) 0 r₀) := by
    rw [dist_comm]
    have hed : edist (riemannianExp I M q (s • w)) p ≤
        ENNReal.ofReal √(2 * (r₀ - 0) * energy I (F s) 0 r₀) :=
      calc edist (riemannianExp I M q (s • w)) p = edist (F s 0) (F s r₀) := by rw [hFs_0, hFs_r]
        _ ≤ pathELength I (F s) 0 r₀ :=
            IsRiemannianManifold.edist_le_pathELength (hFs_sm.of_le (by simp)).contMDiffOn hr₀.le
        _ ≤ ENNReal.ofReal √(2 * (r₀ - 0) * energy I (F s) 0 r₀) :=
            pathELength_le_ofReal_sqrt_energy_of_intervalIntegrable hr₀.le hvel_int
    rw [sub_zero, edist_dist] at hed
    exact (ENNReal.ofReal_le_ofReal_iff (Real.sqrt_nonneg _)).mp hed
  have hE_nn : 0 ≤ energy I (F s) 0 r₀ := energy_nonneg _ hr₀.le
  have hsq : √(2 * r₀ * energy I (F s) 0 r₀) ^ 2 ≤ (r₀ / 2 + energy I (F s) 0 r₀) ^ 2 := by
    rw [Real.sq_sqrt (by positivity)]; nlinarith [sq_nonneg (r₀ / 2 - energy I (F s) 0 r₀)]
  dsimp only [G]
  exact hdist_le.trans (by nlinarith [Real.sqrt_nonneg (2 * r₀ * energy I (F s) 0 r₀)])

private theorem cutoff_hessian_dir_bound
    {u : M → ℝ} (hu_sm : ContMDiff I 𝓘(ℝ) 2 u) (hu_pos : ∀ x : M, 0 < u x)
    {p q : M} {R : ℝ} (hr_lt : dist p q < R)
    (hq_max : IsMaxOn (fun x ↦ (R ^ 2 - dist p x ^ 2) ^ 2 / u x) (closedBall p R) q)
    (w : TangentSpace I q) {G : ℝ → ℝ} {g₁ g₂ : ℝ}
    (hG₀ : G 0 = dist p q) (hG₁ : HasDerivAt G g₁ 0) (hG₂ : HasDerivAt (deriv G) g₂ 0)
    (hG_diff : ∀ᶠ s in 𝓝 (0 : ℝ), DifferentiableAt ℝ G s)
    (hG_dist : ∀ᶠ s in 𝓝 (0 : ℝ), dist p (riemannianExp I M q (s • w)) ^ 2 ≤ G s ^ 2) :
    -hessian I u q w w * (R ^ 2 - dist p q ^ 2) ^ 2 +
        8 * u q * dist p q ^ 2 * g₁ ^ 2 ≤
      4 * u q * (R ^ 2 - dist p q ^ 2) * (g₁ ^ 2 + dist p q * g₂) := by
  let η : ℝ → M := fun s ↦ riemannianExp I M q (s • w)
  have hη_geo : IsGeodesicCurve I η :=
    isGeodesicCurve_exp_smul_of_eq_univ (expDomain_eq_univ_of_completeSpace (I := I) q) w
  have hη0 : η 0 = q := by simp [η]
  have hη_vel0 : (hη0 ▸ curveVelocity I η 0 : TangentSpace I q) = w := by
    have hcast : ∀ (q' : M) (hq' : q' = q) (u' : TangentSpace I q') (w' : TangentSpace I q),
        HEq u' w' → (hq' ▸ u' : TangentSpace I q) = w' :=
      fun q' hq' u' w' h ↦ by subst hq'; exact eq_of_heq h
    exact hcast (η 0) hη0 (curveVelocity I η 0) w
      (heq_of_eq (curveVelocity_riemannianExp_smul_zero (I := I) (M := M) q w))
  have hdiff : Differentiable ℝ (u ∘ η) :=
    (contMDiff_iff_contDiff.mp (hu_sm.comp (hη_geo.contMDiff_infty.of_le (by simp)))).differentiable
      (by decide)
  have hU₂ := hasDerivAt_deriv_comp_geodesic_eq_hessian (hu_sm q) hη_geo hη0; rw [hη_vel0] at hU₂
  have hη_ball : ∀ᶠ s in 𝓝 (0 : ℝ), η s ∈ closedBall p R :=
    Filter.Eventually.mono (hη_geo.contMDiff_infty.continuous.continuousAt.preimage_mem_nhds
      (by rw [hη0]; exact isOpen_ball.mem_nhds (by simpa only [mem_ball, dist_comm] using hr_lt)))
      fun _ hs ↦ ball_subset_closedBall hs
  have hG_lt : ∀ᶠ s in 𝓝 (0 : ℝ), G s ^ 2 ≤ R ^ 2 :=
    ((hG₁.continuousAt.pow 2).eventually
      (gt_mem_nhds (show G 0 ^ 2 < R ^ 2 by rw [hG₀]; nlinarith [@dist_nonneg _ _ p q]))).mono
      fun _ hs ↦ hs.le
  have hmin : ∀ᶠ s in 𝓝 (0 : ℝ),
      (u ∘ η) 0 * (R ^ 2 - G s ^ 2) ^ 2 ≤ (u ∘ η) s * (R ^ 2 - dist p q ^ 2) ^ 2 := by
    filter_upwards [hη_ball, hG_lt, hG_dist] with s hs_ball hs_lt hs_dist
    have hle_F : (R ^ 2 - dist p (η s) ^ 2) ^ 2 / u (η s) ≤ (R ^ 2 - dist p q ^ 2) ^ 2 / u q :=
      hq_max hs_ball
    rw [div_le_div_iff₀ (hu_pos (η s)) (hu_pos q)] at hle_F
    have hsq_le : (R ^ 2 - G s ^ 2) ^ 2 ≤ (R ^ 2 - dist p (η s) ^ 2) ^ 2 := by nlinarith
    rw [show (u ∘ η) 0 = u q by simp [η]]
    change u q * (R ^ 2 - G s ^ 2) ^ 2 ≤ u (η s) * (R ^ 2 - dist p q ^ 2) ^ 2
    nlinarith [hu_pos q]
  simpa only [Function.comp_apply, hη0] using
    one_dim_cutoff_second_deriv_bound (hdiff 0).hasDerivAt hU₂ hG₀ hG₁ hG₂
      (Eventually.of_forall hdiff) hG_diff hmin

private theorem cutoff_laplacian_upper_bound_dim_three
    (hdim : Module.finrank ℝ E = 3)
    (hK_nn : ∀ (x : M) (v w : TangentSpace I x),
      0 ≤ ∇.sectionalCurvature (isMetricCompatible_leviCivitaConnection I) x v w)
    {u : M → ℝ} (hu_sm : ContMDiff I 𝓘(ℝ) 2 u) (hu_pos : ∀ x : M, 0 < u x)
    {p q : M} {R : ℝ} (hr_lt : dist p q < R)
    (hq_max : IsMaxOn (fun x ↦ (R ^ 2 - dist p x ^ 2) ^ 2 / u x) (closedBall p R) q) :
    -laplaceBeltrami I u q * (R ^ 2 - dist p q ^ 2) ^ 2 + 8 * u q * dist p q ^ 2 ≤
      12 * u q * (R ^ 2 - dist p q ^ 2) := by
  let r₀ := dist p q; let s₀ := R ^ 2 - r₀ ^ 2
  have hs₀_nn : 0 ≤ s₀ := by dsimp only [s₀, r₀]; nlinarith [@dist_nonneg _ _ p q]
  have hfin3 : Module.finrank ℝ (TangentSpace I q) = 3 := by rw [TauCeti.finrank_tangentSpace, hdim]
  by_cases hqp : q = p
  · have hr₀0 : r₀ = 0 := by dsimp only [r₀]; rw [hqp, dist_self]
    let b : OrthonormalBasis (Fin 3) ℝ (TangentSpace I q) :=
      (stdOrthonormalBasis ℝ (TangentSpace I q)).reindex (Fintype.equivOfCardEq (by simp [hfin3]))
    have hb_i (i : Fin 3) : -hessian I u q (b i) (b i) * s₀ ^ 2 ≤ 4 * u q * s₀ := by
      have hd2 : HasDerivAt (deriv (fun s : ℝ ↦ s)) 0 0 := by
        rw [show deriv (fun s : ℝ ↦ s) = fun _ ↦ (1 : ℝ) from funext deriv_id]
        exact hasDerivAt_const 0 1
      have hdist : ∀ᶠ s in 𝓝 (0 : ℝ), dist p (riemannianExp I M q (s • b i)) ^ 2 ≤ s ^ 2 :=
        Eventually.of_forall fun s ↦ by
          have hd : dist p (riemannianExp I M q (s • b i)) ≤ |s| := by
            rw [← hqp]; simpa only [norm_smul, b.orthonormal.1 i, mul_one, Real.norm_eq_abs] using
              dist_riemannianExp_le q (s • b i)
          nlinarith [@dist_nonneg _ _ p (riemannianExp I M q (s • b i)), sq_abs s]
      have h1 := cutoff_hessian_dir_bound hu_sm hu_pos hr_lt hq_max (b i) hr₀0.symm
        (hasDerivAt_id' 0) hd2 (Eventually.of_forall fun _ ↦ differentiableAt_id) hdist
      change -hessian I u q (b i) (b i) * s₀ ^ 2 + 8 * u q * r₀ ^ 2 * 1 ^ 2 ≤
        4 * u q * s₀ * (1 ^ 2 + r₀ * 0) at h1; rw [hr₀0] at h1; linarith
    have hlap := laplaceBeltrami_eq_sum_hessian I u q b; rw [Fin.sum_univ_three] at hlap
    change -laplaceBeltrami I u q * s₀ ^ 2 + 8 * u q * r₀ ^ 2 ≤ 12 * u q * s₀
    rw [hlap, hr₀0]; linarith [hb_i 0, hb_i 1, hb_i 2]
  · have hr₀_pos : 0 < r₀ := dist_pos.mpr (Ne.symm hqp)
    have hexp_p : expDomain I M p = univ := expDomain_eq_univ_of_completeSpace (I := I) p
    obtain ⟨v₀, hv₀_exp, hv₀_norm⟩ := exists_riemannianExp_eq_and_norm_eq_dist (I := I) hexp_p q
    have hv₀_ne : v₀ ≠ 0 := norm_ne_zero_iff.mp (hv₀_norm.trans_ne hr₀_pos.ne')
    let u_dir : TangentSpace I p := ‖v₀‖⁻¹ • v₀
    have hu_norm : ‖u_dir‖ = 1 := norm_smul_inv_norm hv₀_ne
    let γ : ℝ → M := fun t ↦ riemannianExp I M p (t • u_dir)
    have hγ_max : γ = maximalGeodesic I M p u_dir := funext fun t ↦ riemannianExp_smul p u_dir t
    have hJ : geodesicInterval I M p u_dir = univ := by
      rw [geodesicInterval_eq_preimage_expDomain, hexp_p, preimage_univ]
    have hγ_geo : IsGeodesicCurve I γ := isGeodesicCurve_exp_smul_of_eq_univ hexp_p u_dir
    have hγ0 : γ 0 = p := by simp [γ]
    have hγr : γ r₀ = q := by
      dsimp only [γ, r₀]; rw [← hv₀_norm, smul_inv_smul₀ (norm_ne_zero_iff.mpr hv₀_ne), hv₀_exp]
    have hγ_speed (t : ℝ) : ‖curveVelocity I γ t‖ = 1 := by
      have h1 := norm_curveVelocityWithin_maximalGeodesic (I := I) (M := M) (p := p) (v := u_dir)
        (hJ ▸ mem_univ t)
      rwa [hJ, curveVelocityWithin_univ, ← hγ_max, hu_norm] at h1
    let v_rad : TangentSpace I q := hγr ▸ curveVelocity I γ r₀
    have hv_rad_norm : ‖v_rad‖ = 1 := by
      have hcast : ∀ (q' : M) (hq' : q' = q) (v : TangentSpace I q'),
          ‖(hq' ▸ v : TangentSpace I q)‖ = ‖v‖ := fun q' hq' v ↦ by subst hq'; rfl
      rw [hcast (γ r₀) hγr (curveVelocity I γ r₀), hγ_speed r₀]
    have horth_0 :
        Orthonormal ℝ (({0} : Set (Fin 3)).domRestrict (![v_rad, 0, 0] : Fin 3 → _)) := by
      rw [orthonormal_iff_ite]; rintro ⟨i, hi⟩ ⟨j, hj⟩
      rw [mem_singleton_iff] at hi hj; subst hi; subst hj; simp [hv_rad_norm]
    obtain ⟨b, hb_ext⟩ := horth_0.exists_orthonormalBasis_extension_of_card_eq (by simp [hfin3])
    have hb0 : b 0 = v_rad := hb_ext 0 (mem_singleton 0)
    have hb_0_ineq : -hessian I u q (b 0) (b 0) * s₀ ^ 2 + 8 * u q * r₀ ^ 2 ≤ 4 * u q * s₀ := by
      have hrad_exp (s : ℝ) : riemannianExp I M q (s • b 0) = γ (r₀ + s) := by
        rw [hb0]; dsimp only [v_rad]
        have hflow := maximalGeodesic_add (I := I) (M := M) (p := p) (v := u_dir) (t := r₀)
          (s := s) (hJ ▸ mem_univ r₀) (hJ ▸ mem_univ (r₀ + s))
        rw [hJ, curveVelocityWithin_univ, ← hγ_max] at hflow
        have hcast : ∀ (q' : M) (hq' : q' = q) (v : TangentSpace I q'),
            riemannianExp I M q (s • (hq' ▸ v : TangentSpace I q)) = maximalGeodesic I M q' v s :=
          fun q' hq' v ↦ by subst hq'; exact riemannianExp_smul q' v s
        rw [hcast (γ r₀) hγr (curveVelocity I γ r₀), ← hflow]
      have hG0_1 : HasDerivAt (fun s : ℝ ↦ r₀ + s) 1 0 := by
        simpa only [zero_add] using (hasDerivAt_const (0 : ℝ) r₀).fun_add (hasDerivAt_id' 0)
      have hG0_2 : HasDerivAt (deriv fun s : ℝ ↦ r₀ + s) 0 0 := by
        rw [show deriv (fun s : ℝ ↦ r₀ + s) = fun _ ↦ (1 : ℝ) from funext fun s ↦
          ((hasDerivAt_const s r₀).fun_add (hasDerivAt_id' s)).deriv.trans (zero_add 1)]
        exact hasDerivAt_const 0 1
      have hpos_ev : ∀ᶠ s in 𝓝 (0 : ℝ), 0 ≤ r₀ + s :=
        ((by fun_prop : ContinuousAt (fun s : ℝ ↦ r₀ + s) 0).eventually
          (lt_mem_nhds (show (0 : ℝ) < r₀ + 0 by linarith))).mono fun _ hs ↦ hs.le
      have hG0_dist : ∀ᶠ s in 𝓝 (0 : ℝ),
          dist p (riemannianExp I M q (s • b 0)) ^ 2 ≤ (r₀ + s) ^ 2 := by
        filter_upwards [hpos_ev] with s hs_nn; rw [hrad_exp s]
        have hd : dist p (γ (r₀ + s)) ≤ r₀ + s := by
          simpa only [γ, norm_smul, hu_norm, mul_one, Real.norm_of_nonneg hs_nn] using
            dist_riemannianExp_le p ((r₀ + s) • u_dir)
        nlinarith [@dist_nonneg _ _ p (γ (r₀ + s))]
      have h1 := cutoff_hessian_dir_bound hu_sm hu_pos hr_lt hq_max (b 0) (add_zero r₀) hG0_1 hG0_2
        (Eventually.of_forall fun _ ↦ (differentiableAt_const r₀).add differentiableAt_id) hG0_dist
      change -hessian I u q (b 0) (b 0) * s₀ ^ 2 + 8 * u q * r₀ ^ 2 * 1 ^ 2 ≤
        4 * u q * s₀ * (1 ^ 2 + r₀ * 0) at h1; linarith
    have hperp_ineq {i : Fin 3} (hi : i ≠ 0) :
        -hessian I u q (b i) (b i) * s₀ ^ 2 ≤ 4 * u q * s₀ := by
      have hbi_orth : ⟪b i, hγr ▸ curveVelocity I γ r₀⟫_ℝ = 0 := by
        change ⟪b i, v_rad⟫_ℝ = 0; rw [← hb0]
        simpa only [hi, ↓reduceIte] using orthonormal_iff_ite.mp b.orthonormal i 0
      obtain ⟨Gi, hGi0, hGi1, ⟨g₂, hGi2, hg₂_le⟩, hGi_diff, hGi_dist⟩ :=
        exists_perp_geodesic_dist_upper_curve hK_nn hr₀_pos hγ_geo hγ0 hγr hγ_speed
          (b.orthonormal.1 i) hbi_orth
      have h1 := cutoff_hessian_dir_bound hu_sm hu_pos hr_lt hq_max (b i) hGi0 hGi1 hGi2 hGi_diff
        (Eventually.of_forall fun s ↦ by
          nlinarith [hGi_dist s, @dist_nonneg _ _ p (riemannianExp I M q (s • b i))])
      change -hessian I u q (b i) (b i) * s₀ ^ 2 + 8 * u q * r₀ ^ 2 * 0 ^ 2 ≤
        4 * u q * s₀ * (0 ^ 2 + r₀ * g₂) at h1
      have hrg₂ : r₀ * g₂ ≤ 1 := by
        have := mul_le_mul_of_nonneg_left hg₂_le hr₀_pos.le
        rwa [mul_one_div_cancel hr₀_pos.ne'] at this
      have h4_nn : 0 ≤ 4 * u q * s₀ := mul_nonneg (mul_nonneg (by norm_num) (hu_pos q).le) hs₀_nn
      nlinarith
    have hlap := laplaceBeltrami_eq_sum_hessian I u q b; rw [Fin.sum_univ_three] at hlap
    change -laplaceBeltrami I u q * s₀ ^ 2 + 8 * u q * r₀ ^ 2 ≤ 12 * u q * s₀
    rw [hlap]
    linarith [hb_0_ineq, hperp_ineq (by decide : (1 : Fin 3) ≠ 0),
      hperp_ineq (by decide : (2 : Fin 3) ≠ 0)]

/-- **Three-dimensional complete positive-Ricci harmonic-curvature rigidity (Einstein form)**:
every complete, preconnected, boundaryless, smooth 3-dimensional Riemannian manifold with harmonic
curvature, positive-definite Ricci tensor, and nonnegative sectional curvature is Einstein. -/
theorem isEinstein_of_finrank_three_hasHarmonicCurvature_of_ricciTensor_pos [PreconnectedSpace M]
    (hdim : Module.finrank ℝ E = 3) (hharm : HasHarmonicCurvature I M)
    (hRic_pos : ∀ (x : M) (v : TangentSpace I x),
      v ≠ 0 → 0 < (leviCivitaConnection I M).ricciTensor x v v)
    (hK_nn : ∀ (x : M) (v w : TangentSpace I x),
      0 ≤ (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x v w) :
    (leviCivitaConnection I M).IsEinstein := by
  have _ : ProperSpace M := properSpace_of_completeSpace (I := I)
  rw [∇.isEinstein_iff]; intro p
  let R₀ := ∇.scalarCurvature p
  have hscal : ∀ y : M, ∇.scalarCurvature y = R₀ :=
    fun y ↦ scalarCurvature_const_of_hasHarmonicCurvature hharm y p
  let Z : M → ℝ := fun y ↦ bilinTensorNormSq I M (ricciTensorCLM I M y) - R₀ ^ 2 / 3
  let u : M → ℝ := fun y ↦ R₀ ^ 2 / 6 - Z y
  have hpt : ∀ y : M, 0 < R₀ ∧ 0 ≤ Z y ∧ 0 < u y ∧
      3 * u y * Z y ≤ R₀ * (-laplaceBeltrami I u y) :=
    fun y ↦ three_dim_bochner_gap_ineq hdim hharm hscal y (hRic_pos y) (hK_nn y)
  have hR₀_pos : 0 < R₀ := (hpt p).1
  have hu_sm : ContMDiff I 𝓘(ℝ) 2 u :=
    contMDiff_const.sub (((contMDiff_bilinTensorNormSq (contMDiff_ricciTensorCLM I M)).of_le
      (m := 2) (by simp)).sub contMDiff_const)
  have hZp_zero : Z p = 0 := by
    refine le_antisymm ?_ (hpt p).2.1; by_contra! hZp_pos
    have hrad_pos : 0 < 10 * R₀ / Z p + 1 := add_pos (div_pos (by positivity) hZp_pos) one_pos
    let R : ℝ := √(10 * R₀ / Z p + 1)
    have hR_sq : R ^ 2 = 10 * R₀ / Z p + 1 := Real.sq_sqrt hrad_pos.le
    have hR_pos : 0 < R := Real.sqrt_pos.mpr hrad_pos
    let Fcut : M → ℝ := fun x ↦ (R ^ 2 - dist p x ^ 2) ^ 2 / u x
    have hFcut_cont : Continuous Fcut :=
      (by fun_prop : Continuous (fun x : M ↦ (R ^ 2 - dist p x ^ 2) ^ 2)).div hu_sm.continuous
        fun x ↦ (hpt x).2.2.1.ne'
    obtain ⟨q, hq_mem, hq_max⟩ := (isCompact_closedBall p R).exists_isMaxOn
      ⟨p, mem_closedBall_self hR_pos.le⟩ hFcut_cont.continuousOn
    have hFp_pos : 0 < Fcut p := by
      simp only [Fcut, dist_self, zero_pow two_ne_zero, sub_zero]
      exact div_pos (by positivity) (hpt p).2.2.1
    have hFq_ge_p : Fcut p ≤ Fcut q := hq_max (mem_closedBall_self hR_pos.le)
    let r₀ := dist p q; let s₀ := R ^ 2 - r₀ ^ 2
    have hr₀_lt : r₀ < R := lt_of_le_of_ne
      (by simpa only [r₀, dist_comm, mem_closedBall] using hq_mem) fun heq ↦ by
        have hFq0 : Fcut q = 0 := by
          dsimp only [Fcut]; change (R ^ 2 - r₀ ^ 2) ^ 2 / u q = 0; rw [heq]; simp
        linarith
    have hs₀_pos : 0 < s₀ := by dsimp only [s₀]; nlinarith [@dist_nonneg _ _ p q]
    have huq_pos : 0 < u q := (hpt q).2.2.1; have hup_pos : 0 < u p := (hpt p).2.2.1
    have huq_le_up : u q ≤ u p := by
      have h1 : (R ^ 2) ^ 2 / u p ≤ s₀ ^ 2 / u q := by
        simpa only [Fcut, dist_self, zero_pow two_ne_zero, sub_zero, r₀, s₀] using hFq_ge_p
      rw [div_le_div_iff₀ hup_pos huq_pos] at h1
      have hs₀_le : s₀ ^ 2 ≤ (R ^ 2) ^ 2 := by dsimp only [s₀]; nlinarith [sq_nonneg r₀]
      have hR4 : 0 < (R ^ 2) ^ 2 := by positivity
      nlinarith [mul_le_mul_of_nonneg_right hs₀_le hup_pos.le]
    have hZq_ge_Zp : Z p ≤ Z q := by dsimp only [u] at huq_le_up; linarith
    have hsum := cutoff_laplacian_upper_bound_dim_three hdim hK_nn hu_sm
      (fun x ↦ (hpt x).2.2.1) hr₀_lt hq_max
    change -laplaceBeltrami I u q * s₀ ^ 2 + 8 * u q * r₀ ^ 2 ≤ 12 * u q * s₀ at hsum
    have hmul := mul_le_mul_of_nonneg_left hsum hR₀_pos.le
    have hboch_s := mul_le_mul_of_nonneg_right (hpt q).2.2.2 (sq_nonneg s₀)
    have hineq2 : 3 * Z p * s₀ ^ 2 + 8 * R₀ * r₀ ^ 2 ≤ 12 * R₀ * s₀ := le_of_mul_le_mul_left
      (by have := mul_le_mul_of_nonneg_right hZq_ge_Zp (show 0 ≤ u q * s₀ ^ 2 by positivity)
          linarith) huq_pos
    have hs₀_le : s₀ ≤ 4 * R₀ / Z p := by
      rw [le_div_iff₀ hZp_pos]
      linarith [le_of_mul_le_mul_left (show s₀ * (3 * Z p * s₀) ≤ s₀ * (12 * R₀) by
        nlinarith [sq_nonneg r₀]) hs₀_pos]
    have hr₀_sq_le : r₀ ^ 2 ≤ 6 * R₀ / Z p := by
      have h2 : r₀ ^ 2 ≤ (3 / 2 : ℝ) * s₀ := by
        linarith [le_of_mul_le_mul_left (show R₀ * (8 * r₀ ^ 2) ≤ R₀ * (12 * s₀) by
          nlinarith [mul_nonneg hZp_pos.le (sq_nonneg s₀)]) hR₀_pos]
      calc r₀ ^ 2 ≤ (3 / 2 : ℝ) * s₀ := h2
        _ ≤ (3 / 2 : ℝ) * (4 * R₀ / Z p) := by linarith
        _ = 6 * R₀ / Z p := by ring
    have h10 : 4 * R₀ / Z p + 6 * R₀ / Z p = 10 * R₀ / Z p := by ring
    have hR_split : R ^ 2 = s₀ + r₀ ^ 2 := by dsimp only [s₀]; ring
    linarith [hR_sq]
  have hfin3 : Module.finrank ℝ (TangentSpace I p) = 3 := by rw [TauCeti.finrank_tangentSpace, hdim]
  have hnorm_eq : bilinTensorNormSq I M (ricciTensorCLM I M p) =
      LinearMap.BilinForm.hilbertSchmidtNormSq (∇.ricciTensor p) := by
    rw [bilinTensorNormSq_def,
      bilinTensorInner_eq_sum I M (stdOrthonormalBasis ℝ (TangentSpace I p)),
      LinearMap.BilinForm.hilbertSchmidtNormSq_eq_sum _ (stdOrthonormalBasis ℝ (TangentSpace I p))]
    simp [ricciTensorCLM_apply, sq]
  rw [← ∇.scalarCurvature_sq_div_finrank_eq_ricciTensor_hilbertSchmidtNormSq_iff p (by omega),
    hfin3]
  dsimp only [Z, R₀] at hZp_zero; rw [hnorm_eq] at hZp_zero; norm_num; linarith

/-- **Three-dimensional complete positive-Ricci Codazzi-Ricci rigidity (Einstein form)**:
every complete, preconnected, boundaryless, smooth 3-dimensional Riemannian manifold with Codazzi
Ricci tensor, positive-definite Ricci tensor, and nonnegative sectional curvature is Einstein. -/
theorem isEinstein_of_finrank_three_hasCodazziRicci_of_ricciTensor_pos [PreconnectedSpace M]
    (hdim : Module.finrank ℝ E = 3) (hcod : HasCodazziRicci I M)
    (hRic_pos : ∀ (x : M) (v : TangentSpace I x),
      v ≠ 0 → 0 < (leviCivitaConnection I M).ricciTensor x v v)
    (hK_nn : ∀ (x : M) (v w : TangentSpace I x),
      0 ≤ (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x v w) :
    (leviCivitaConnection I M).IsEinstein :=
  isEinstein_of_finrank_three_hasHarmonicCurvature_of_ricciTensor_pos hdim
    (hasHarmonicCurvature_iff_hasCodazziRicci.mpr hcod) hRic_pos hK_nn

/-- **Three-dimensional complete positive-Ricci harmonic-curvature rigidity (constant sectional
curvature form)**: on a complete, preconnected, boundaryless, smooth 3-dimensional Riemannian
manifold with harmonic curvature, positive-definite Ricci tensor, and nonnegative sectional
curvature, $(M, g)$ has constant positive sectional curvature $c = \mathrm{Scal}(x_0) / 6 > 0$. -/
theorem hasConstantSectionalCurvature_of_finrank_three_hasHarmonicCurvature_pos
    [PreconnectedSpace M] (hdim : Module.finrank ℝ E = 3) (hharm : HasHarmonicCurvature I M)
    (hRic_pos : ∀ (x : M) (v : TangentSpace I x),
      v ≠ 0 → 0 < (leviCivitaConnection I M).ricciTensor x v v)
    (hK_nn : ∀ (x : M) (v w : TangentSpace I x),
      0 ≤ (leviCivitaConnection I M).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection I) x v w)
    (x₀ : M) :
    (leviCivitaConnection I M).HasConstantSectionalCurvature
        (isMetricCompatible_leviCivitaConnection I)
        ((leviCivitaConnection I M).scalarCurvature x₀ / 6) ∧
      0 < (leviCivitaConnection I M).scalarCurvature x₀ / 6 := by
  have heinst := isEinstein_of_finrank_three_hasHarmonicCurvature_of_ricciTensor_pos
    hdim hharm hRic_pos hK_nn
  have hmc := isMetricCompatible_leviCivitaConnection (I := I) (M := M)
  have ht := torsion_leviCivitaConnection_eq_zero (I := I) (M := M)
  have hscal : ∀ y : M, ∇.scalarCurvature y = ∇.scalarCurvature x₀ :=
    fun y ↦ scalarCurvature_const_of_hasHarmonicCurvature hharm y x₀
  have hR₀_pos : 0 < ∇.scalarCurvature x₀ :=
    (three_dim_bochner_gap_ineq hdim hharm hscal x₀ (hRic_pos x₀) (hK_nn x₀)).1
  rw [∇.hasConstantSectionalCurvature_iff]; refine ⟨fun x ↦ ?_, by positivity⟩
  have hfin3 : Module.finrank ℝ (TangentSpace I x) = 3 := by rw [TauCeti.finrank_tangentSpace, hdim]
  have hsec := (∇.hasSectionalCurvatureAt_iff_weylTensor_eq_zero_and_isEinsteinAt hmc ht x
    (by omega)).mpr ⟨IsMetricCompatible.weylTensor_eq_zero_of_finrank_eq_three ∇ hmc x hfin3,
    ∇.isEinstein_iff.mp heinst x⟩
  have hval : ∇.scalarCurvature x /
      ((Module.finrank ℝ (TangentSpace I x) : ℝ) *
        ((Module.finrank ℝ (TangentSpace I x) : ℝ) - 1)) =
      ∇.scalarCurvature x₀ / 6 := by rw [hfin3, hscal x]; norm_num
  rwa [hval] at hsec

end DimThreeComplete

end DimThreeRigidity

end TauCeti.Manifold
