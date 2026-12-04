/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.HalfBallReflection
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import TauCeti.Analysis.InnerProductSpace.Harmonic.Weyl
public import TauCeti.Analysis.PDE.EnergyForm.Basic
public import TauCeti.Analysis.PDE.EnergyForm.ChangeOfVariables

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.InnerProductSpace.Adjoint
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.LaxMilgram
import TauCeti.Analysis.PDE.DirichletProblem
import TauCeti.Analysis.PDE.EnergyForm.Restriction
import TauCeti.Analysis.PDE.Regularity.DivergenceFormSchauder
import TauCeti.Analysis.PDE.Regularity.Smooth
import TauCeti.Analysis.Sobolev.W1p.Localization
import TauCeti.Analysis.Sobolev.W1p.Multiplication
import TauCeti.Analysis.Sobolev.W1p.PreciseRepresentative
import TauCeti.Analysis.Sobolev.W1p.Restriction
import TauCeti.Analysis.Sobolev.WeakDeriv.ContinuousRepresentative
import TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian
import TauCeti.MeasureTheory.Function.LocalRepresentative

/-!
# $C^1(\overline{\Omega})$ Boundary Regularity for Harmonic Dirichlet Problems on $C^2$ Domains

This module develops dimension-independent divergence-form pullback, cutoff localization,
odd-reflection interior Schauder $C^1$ regularity, and global boundary continuity assembly for the
harmonic Dirichlet problem on bounded open domains $\Omega \subseteq \mathbb{R}^{m+1}$ admitting
local $C^2$ orthogonal boundary-flattening charts.

All results are proved under standard Lean axioms.

## References

* D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Classics in Mathematics, Springer, 2001. ISBN 978-3-540-41160-4,
  `doi:10.1007/978-3-642-61798-0`.
* D. H. Armitage and S. J. Gardiner, *Classical Potential Theory*,
  Springer Monographs in Mathematics, Springer, 2001. ISBN 978-1-85233-618-9,
  `doi:10.1007/978-1-4471-0233-5`.
* E. B. Fabes, M. Jodeit Jr., and N. M. Rivière, *Potential techniques for boundary value problems
  on $C^1$-domains*, Acta Math. **141** (1978), 165–186,
  `doi:10.1007/bf02545747`.
-/

public section

noncomputable section

namespace PaperLib.Analysis.PDE

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set TopologicalSpace Topology
open TauCeti TauCeti.MeasureTheory TauCeti.PDE
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace Laplacian Matrix NNReal

/-- Canonical `C²` orthogonal boundary-flattening chart for `Ω` at `x₀`. -/
structure C2BoundaryChart (m : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin (m + 1))))
    (x₀ : EuclideanSpace ℝ (Fin (m + 1))) where
  /-- Chart radius scale $\delta > 0$. -/
  δ : ℝ
  hδ_pos : 0 < δ
  /-- Forward boundary-flattening $C^2$ diffeomorphism $\Phi : B(0, 4\delta) \to U$. -/
  Φ : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))
  /-- Inverse chart map $\Psi : U \to B(0, 4\delta)$. -/
  Ψ : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))
  /-- Open neighborhood $U \ni x_0$ in $\mathbb{R}^{m+1}$. -/
  U : Opens (EuclideanSpace ℝ (Fin (m + 1)))
  hΦ_cd : ContDiffOn ℝ 2 Φ (Metric.ball 0 (4 * δ))
  hΦ0 : Φ 0 = x₀
  hx₀_U : x₀ ∈ (U : Set (EuclideanSpace ℝ (Fin (m + 1))))
  hmaps_Φ : Set.MapsTo Φ (Metric.ball 0 (4 * δ)) U
  hmaps_Ψ : Set.MapsTo Ψ U (Metric.ball 0 (4 * δ))
  hleft : Set.LeftInvOn Ψ Φ (Metric.ball 0 (4 * δ))
  hright : Set.RightInvOn Ψ Φ U
  hΨ_cd : ContDiffOn ℝ 2 Ψ U
  /-- Upper derivative norm bound for $\Phi$ on $B(0, 4\delta)$. -/
  LΦ : ℝ
  /-- Upper derivative norm bound for $\Psi$ on $U$. -/
  LΨ : ℝ
  /-- Lower Jacobian determinant bound for $\Phi$ on $B(0, 4\delta)$. -/
  cΦ : ℝ
  /-- Lower Jacobian determinant bound for $\Psi$ on $U$. -/
  cΨ : ℝ
  hcΦ_pos : 0 < cΦ
  hcΨ_pos : 0 < cΨ
  hLΦ : ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (4 * δ), ‖fderiv ℝ Φ y‖ ≤ LΦ
  hLΨ : ∀ x ∈ (U : Set (EuclideanSpace ℝ (Fin (m + 1)))), ‖fderiv ℝ Ψ x‖ ≤ LΨ
  hdetΦ : ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (4 * δ), cΦ ≤ |(fderiv ℝ Φ y).det|
  hdetΨ : ∀ x ∈ (U : Set (EuclideanSpace ℝ (Fin (m + 1)))), cΨ ≤ |(fderiv ℝ Ψ x).det|
  hopen_iff : ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (4 * δ), Φ y ∈ Ω ↔ 0 < y 0
  hbdry_iff : ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (4 * δ),
    Φ y ∈ frontier Ω ↔ y 0 = 0
  hblk : ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (4 * δ), y 0 = 0 →
    coordZeroReflectMatrix m * TauCeti.PDE.pullbackPrincipal Φ (fun _ ↦ 1) y *
      coordZeroReflectMatrix m =
      TauCeti.PDE.pullbackPrincipal Φ (fun _ ↦ 1) y

private lemma C2BoundaryChart.fderiv_psi_comp_phi {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} {x₀ : EuclideanSpace ℝ (Fin (m + 1))}
    (C : C2BoundaryChart m Ω x₀) {y : EuclideanSpace ℝ (Fin (m + 1))}
    (hy : y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (4 * C.δ)) :
    (fderiv ℝ C.Ψ (C.Φ y)).comp (fderiv ℝ C.Φ y) = ContinuousLinearMap.id ℝ _ :=
  ((((C.hΨ_cd.differentiableOn (by norm_num)).differentiableAt
    (C.U.isOpen.mem_nhds (C.hmaps_Φ hy))).hasFDerivAt.comp y
    ((C.hΦ_cd.differentiableOn (by norm_num)).differentiableAt
      (Metric.isOpen_ball.mem_nhds hy)).hasFDerivAt).congr_of_eventuallyEq
    (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hy)
      fun _ hz ↦ (C.hleft hz).symm)).unique (hasFDerivAt_id y)

private lemma C2BoundaryChart.contDiffOn_abs_det_fderiv {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} {x₀ : EuclideanSpace ℝ (Fin (m + 1))}
    (C : C2BoundaryChart m Ω x₀) :
    ContDiffOn ℝ 1 (fun y ↦ |(fderiv ℝ C.Φ y).det|) (Metric.ball 0 (4 * C.δ)) := by
  have hdet_cd : ContDiffOn ℝ 1 (fun y ↦ (fderiv ℝ C.Φ y).det) (Metric.ball 0 (4 * C.δ)) :=
    ContinuousLinearMap.contDiff_det.comp_contDiffOn
      (C.hΦ_cd.fderiv_of_isOpen Metric.isOpen_ball (by norm_num))
  have hdet_ne : ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (4 * C.δ),
      (fderiv ℝ C.Φ y).det ≠ 0 := fun y hy h0 ↦ by
    have h := C.hdetΦ y hy; rw [h0, abs_zero] at h; linarith [C.hcΦ_pos]
  have hseg : ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (4 * C.δ),
      Set.MapsTo (fun t : ℝ ↦ t • y) (Set.Icc 0 1) (Metric.ball 0 (4 * C.δ)) := fun y hy t ht ↦ by
    rw [Metric.mem_ball, dist_zero_right] at hy ⊢; rw [norm_smul, Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg y) ht.2).trans_lt hy
  by_cases h0 : 0 < (fderiv ℝ C.Φ 0).det
  · refine hdet_cd.congr fun y hy ↦ abs_of_pos ?_; by_contra hle
    obtain ⟨t, ht, htz⟩ := intermediate_value_Icc' zero_le_one
      (hdet_cd.continuousOn.comp (continuous_id.smul continuous_const).continuousOn (hseg y hy))
      ⟨by simpa using (not_lt.mp hle), by simpa using h0.le⟩
    exact hdet_ne (t • y) (hseg y hy ht) htz
  · have h0_neg : (fderiv ℝ C.Φ 0).det < 0 :=
      lt_of_le_of_ne (not_lt.mp h0) (hdet_ne 0 (Metric.mem_ball_self (by linarith [C.hδ_pos])))
    refine hdet_cd.neg.congr fun y hy ↦ abs_of_neg ?_; by_contra hge
    obtain ⟨t, ht, htz⟩ := intermediate_value_Icc zero_le_one
      (hdet_cd.continuousOn.comp (continuous_id.smul continuous_const).continuousOn (hseg y hy))
      ⟨by simpa using h0_neg.le, by simpa using (not_lt.mp hge)⟩
    exact hdet_ne (t • y) (hseg y hy ht) htz

/-- The pulled-back principal matrix `pullbackPrincipal C.Φ (fun _ ↦ 1)` is uniformly elliptic
on `Metric.ball 0 (4 * C.δ)`. -/
theorem C2BoundaryChart.uniformlyEllipticOn_pullbackPrincipal {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} {x₀ : EuclideanSpace ℝ (Fin (m + 1))}
    (C : C2BoundaryChart m Ω x₀) :
    TauCeti.PDE.UniformlyEllipticOn (Metric.ball 0 (4 * C.δ))
      (TauCeti.PDE.pullbackPrincipal C.Φ (fun _ ↦ 1))
      (C.cΦ * 1 / C.LΦ ^ 2) (C.LΦ ^ Fintype.card (Fin (m + 1)) * C.LΨ ^ 2 * 1) :=
  (uniformlyEllipticOn_const_one_one _).pullbackPrincipal C.hmaps_Φ
    ⟨0, Metric.mem_ball_self (by linarith [C.hδ_pos])⟩ C.hLΦ (fun y hy v ↦ by
      have hv_eq : v = fderiv ℝ C.Ψ (C.Φ y) (fderiv ℝ C.Φ y v) := by
        simpa [ContinuousLinearMap.comp_apply] using congrArg
          (fun T : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] _ ↦ T v) (C.fderiv_psi_comp_phi hy).symm
      calc ‖v‖ = ‖fderiv ℝ C.Ψ (C.Φ y) (fderiv ℝ C.Φ y v)‖ := congrArg norm hv_eq
        _ ≤ ‖fderiv ℝ C.Ψ (C.Φ y)‖ * ‖fderiv ℝ C.Φ y v‖ := (fderiv ℝ C.Ψ (C.Φ y)).le_opNorm _
        _ ≤ C.LΨ * ‖fderiv ℝ C.Φ y v‖ :=
          mul_le_mul_of_nonneg_right (C.hLΨ (C.Φ y) (C.hmaps_Φ hy)) (norm_nonneg _))
    C.hcΦ_pos C.hdetΦ

/-- The bilinear form associated to `pullbackPrincipal C.Φ (fun _ ↦ 1)` is Lipschitz on
`Metric.ball 0 (2 * C.δ)`. -/
theorem C2BoundaryChart.lipschitzOnWith_matrixBilinearForm_pullbackPrincipal {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} {x₀ : EuclideanSpace ℝ (Fin (m + 1))}
    (C : C2BoundaryChart m Ω x₀) :
    ∃ Ka : ℝ≥0, LipschitzOnWith Ka
      (fun y ↦ TauCeti.PDE.matrixBilinearForm (TauCeti.PDE.pullbackPrincipal C.Φ (fun _ ↦ 1) y))
      (Metric.ball 0 (2 * C.δ)) := by
  let E := EuclideanSpace ℝ (Fin (m + 1))
  let j : E → ℝ := fun y ↦ |(fderiv ℝ C.Φ y).det|
  let M : E → (E →L[ℝ] E) := fun y ↦ (fderiv ℝ C.Ψ (C.Φ y)).adjoint
  have hcb_sub : Metric.closedBall (0 : E) (2 * C.δ) ⊆ Metric.ball 0 (4 * C.δ) :=
    Metric.closedBall_subset_ball (by linarith [C.hδ_pos])
  have lip_of_cd1 : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {h : E → F},
      ContDiffOn ℝ 1 h (Metric.ball 0 (4 * C.δ)) →
      ∃ K : ℝ, 0 ≤ K ∧ LipschitzOnWith K.toNNReal h (Metric.closedBall 0 (2 * C.δ)) :=
    fun {F} _ _ {h} hh ↦ by
      obtain ⟨K, hK⟩ := (isCompact_closedBall (0 : E) (2 * C.δ)).exists_bound_of_continuousOn
        ((hh.continuousOn_fderiv_of_isOpen Metric.isOpen_ball le_rfl).mono hcb_sub)
      have hK_nn : 0 ≤ K :=
        (norm_nonneg _).trans (hK 0 (Metric.mem_closedBall_self (by linarith [C.hδ_pos])))
      exact ⟨K, hK_nn, (convex_closedBall 0 (2 * C.δ)).lipschitzOnWith_of_nnNorm_fderiv_le
        (fun y hy ↦ (hh.differentiableOn one_ne_zero).differentiableAt
          (Metric.isOpen_ball.mem_nhds (hcb_sub hy)))
        (fun y hy ↦ by
          rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ hK_nn]; exact hK y hy)⟩
  obtain ⟨Kj, hKj_nn, hj_lip⟩ := lip_of_cd1 C.contDiffOn_abs_det_fderiv
  obtain ⟨Mj, hMj⟩ := (isCompact_closedBall (0 : E) (2 * C.δ)).exists_bound_of_continuousOn
    (C.contDiffOn_abs_det_fderiv.continuousOn.mono hcb_sub)
  have hMj_nn : 0 ≤ Mj :=
    (norm_nonneg _).trans (hMj 0 (Metric.mem_closedBall_self (by linarith [C.hδ_pos])))
  obtain ⟨Km, hKm_nn, hΨΦ_lip⟩ := lip_of_cd1 ((C.hΨ_cd.fderiv_of_isOpen C.U.isOpen
    (by norm_num)).comp (C.hΦ_cd.of_le (by norm_num)) C.hmaps_Φ)
  have hM_lip : LipschitzOnWith Km.toNNReal M (Metric.closedBall 0 (2 * C.δ)) :=
    LipschitzOnWith.of_dist_le' fun y₁ hy₁ y₂ hy₂ ↦ by
      have hd := hΨΦ_lip.dist_le_mul y₁ hy₁ y₂ hy₂
      rw [Real.coe_toNNReal _ hKm_nn, dist_eq_norm] at hd; rw [dist_eq_norm, ← map_sub]
      change ‖(fderiv ℝ C.Ψ (C.Φ y₁) - fderiv ℝ C.Ψ (C.Φ y₂)).adjoint‖ ≤ Km * dist y₁ y₂
      rwa [LinearIsometryEquiv.norm_map]
  have hM_bd : ∀ y ∈ Metric.closedBall (0 : E) (2 * C.δ), ‖M y‖ ≤ C.LΨ := fun y hy ↦ by
    change ‖(fderiv ℝ C.Ψ (C.Φ y)).adjoint‖ ≤ C.LΨ
    rw [LinearIsometryEquiv.norm_map]; exact C.hLΨ (C.Φ y) (C.hmaps_Φ (hcb_sub hy))
  have hLΨ_nn : 0 ≤ C.LΨ :=
    (norm_nonneg _).trans (hM_bd 0 (Metric.mem_closedBall_self (by linarith [C.hδ_pos])))
  have hbil_eq : ∀ y ∈ Metric.ball (0 : E) (4 * C.δ), ∀ η ξ : E,
      matrixBilinearForm (pullbackPrincipal C.Φ (fun _ ↦ 1) y) η ξ = j y * ⟪M y η, M y ξ⟫_ℝ := by
    intro y hy η ξ
    have hdet_ne : (fderiv ℝ C.Φ y).det ≠ 0 := fun h0 ↦ by
      have h := C.hdetΦ y hy; rw [h0, abs_zero] at h; linarith [C.hcΦ_pos]
    have hadj : (fderiv ℝ C.Φ y).adjoint.comp (M y) = ContinuousLinearMap.id ℝ E := by
      have h1 := congrArg ContinuousLinearMap.adjoint (C.fderiv_psi_comp_phi hy)
      rwa [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_id] at h1
    have hη : (fderiv ℝ C.Φ y).adjoint (M y η) = η := by
      simpa [ContinuousLinearMap.comp_apply] using congrArg (fun T : E →L[ℝ] E ↦ T η) hadj
    have hξ : (fderiv ℝ C.Φ y).adjoint (M y ξ) = ξ := by
      simpa [ContinuousLinearMap.comp_apply] using congrArg (fun T : E →L[ℝ] E ↦ T ξ) hadj
    have hbil := matrixBilinearForm_pullbackPrincipal (Φ := C.Φ)
      (fun _ ↦ (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)) hdet_ne (M y η) (M y ξ)
    rw [hη, hξ] at hbil; simp only [matrixBilinearForm_apply, Matrix.one_mulVec] at hbil
    rw [matrixBilinearForm_apply, hbil]
    change |(fderiv ℝ C.Φ y).det| * ((M y η).ofLp ⬝ᵥ (M y ξ).ofLp) = j y * ⟪M y η, M y ξ⟫_ℝ
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  let K : ℝ := Kj * C.LΨ ^ 2 + Mj * (2 * C.LΨ * Km)
  refine ⟨K.toNNReal, LipschitzOnWith.of_dist_le' fun y₁ hy₁ y₂ hy₂ ↦ ?_⟩
  have hy₁c := Metric.ball_subset_closedBall hy₁
  have hy₂c := Metric.ball_subset_closedBall hy₂
  rw [dist_eq_norm]
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (by dsimp only [K]; positivity)
    dist_nonneg) fun η ↦ ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun ξ ↦ ?_
  change |matrixBilinearForm (pullbackPrincipal C.Φ (fun _ ↦ 1) y₁) η ξ -
    matrixBilinearForm (pullbackPrincipal C.Φ (fun _ ↦ 1) y₂) η ξ| ≤ _
  rw [hbil_eq y₁ (hcb_sub hy₁c) η ξ, hbil_eq y₂ (hcb_sub hy₂c) η ξ]
  have hj_diff : |j y₁ - j y₂| ≤ Kj * dist y₁ y₂ := by
    have h := hj_lip.dist_le_mul y₁ hy₁c y₂ hy₂c
    rwa [Real.coe_toNNReal _ hKj_nn, Real.dist_eq] at h
  have hM_diff : ‖M y₁ - M y₂‖ ≤ Km * dist y₁ y₂ := by
    have h := hM_lip.dist_le_mul y₁ hy₁c y₂ hy₂c
    rwa [Real.coe_toNNReal _ hKm_nn, dist_eq_norm] at h
  have hM1 : ‖M y₁‖ ≤ C.LΨ := hM_bd y₁ hy₁c
  have hM2 : ‖M y₂‖ ≤ C.LΨ := hM_bd y₂ hy₂c
  have hj2 : |j y₂| ≤ Mj := hMj y₂ hy₂c
  have hsplit : j y₁ * ⟪M y₁ η, M y₁ ξ⟫_ℝ - j y₂ * ⟪M y₂ η, M y₂ ξ⟫_ℝ =
      (j y₁ - j y₂) * ⟪M y₁ η, M y₁ ξ⟫_ℝ +
        j y₂ * (⟪(M y₁ - M y₂) η, M y₁ ξ⟫_ℝ + ⟪M y₂ η, (M y₁ - M y₂) ξ⟫_ℝ) := by
    simp only [sub_apply, inner_sub_left, inner_sub_right]; ring
  have hinner_bd : ∀ {A B : E →L[ℝ] E} {cA cB : ℝ},
      0 ≤ cA → 0 ≤ cB → ‖A‖ ≤ cA → ‖B‖ ≤ cB →
      |⟪A η, B ξ⟫_ℝ| ≤ cA * cB * (‖η‖ * ‖ξ‖) := fun {A B cA cB} hcA hcB hA hB ↦
    (abs_real_inner_le_norm _ _).trans <|
      (mul_le_mul (ContinuousLinearMap.le_opNorm A η)
        (ContinuousLinearMap.le_opNorm B ξ) (norm_nonneg _) (by positivity)).trans <|
      (mul_le_mul (mul_le_mul_of_nonneg_right hA (norm_nonneg η))
        (mul_le_mul_of_nonneg_right hB (norm_nonneg ξ)) (by positivity) (by positivity)).trans_eq
        (by ring)
  have hterm1 : |(j y₁ - j y₂) * ⟪M y₁ η, M y₁ ξ⟫_ℝ| ≤ Kj * C.LΨ ^ 2 * dist y₁ y₂ * ‖η‖ * ‖ξ‖ := by
    rw [abs_mul]
    exact (mul_le_mul hj_diff (hinner_bd hLΨ_nn hLΨ_nn hM1 hM1) (abs_nonneg _)
      (mul_nonneg hKj_nn dist_nonneg)).trans_eq (by ring)
  have hterm2 : |j y₂ * (⟪(M y₁ - M y₂) η, M y₁ ξ⟫_ℝ + ⟪M y₂ η, (M y₁ - M y₂) ξ⟫_ℝ)| ≤
      Mj * (2 * C.LΨ * Km) * dist y₁ y₂ * ‖η‖ * ‖ξ‖ := by
    have hsum : |⟪(M y₁ - M y₂) η, M y₁ ξ⟫_ℝ + ⟪M y₂ η, (M y₁ - M y₂) ξ⟫_ℝ| ≤
        2 * C.LΨ * Km * dist y₁ y₂ * (‖η‖ * ‖ξ‖) :=
      (abs_add_le _ _).trans ((add_le_add
        (hinner_bd (mul_nonneg hKm_nn dist_nonneg) hLΨ_nn hM_diff hM1)
        (hinner_bd hLΨ_nn (mul_nonneg hKm_nn dist_nonneg) hM2 hM_diff)).trans_eq (by ring))
    rw [abs_mul]; exact (mul_le_mul hj2 hsum (abs_nonneg _) hMj_nn).trans_eq (by ring)
  rw [hsplit]
  exact (abs_add_le _ _).trans ((add_le_add hterm1 hterm2).trans_eq (by dsimp only [K]; ring))

/-- Existence of a smooth cutoff `ζ ∈ C^∞_c(C.U)` equal to `1` on `C.Φ '' Metric.ball 0 C.δ`. -/
theorem C2BoundaryChart.exists_smooth_cutoff {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} {x₀ : EuclideanSpace ℝ (Fin (m + 1))}
    (C : C2BoundaryChart m Ω x₀) :
    ∃ (ζ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) (M : ℝ),
      ContDiff ℝ ∞ ζ ∧ 0 ≤ M ∧ (∀ x, |ζ x| ≤ M) ∧ (∀ x, ‖∇ ζ x‖ ≤ M) ∧
        tsupport ζ ⊆ (C.U : Set _) ∧ (∀ y ∈ Metric.ball 0 C.δ, ζ (C.Φ y) = 1) := by
  let K : Set (EuclideanSpace ℝ (Fin (m + 1))) := C.Φ '' Metric.closedBall 0 (2 * C.δ)
  have hcb : Metric.closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) (2 * C.δ) ⊆
      Metric.ball 0 (4 * C.δ) := Metric.closedBall_subset_ball (by linarith [C.hδ_pos])
  obtain ⟨ζ, M, hζ_cd, _, hζ_one, _, hζ_ts, hM_nn, hζ_bd, hζ_gbd⟩ :=
    ((isCompact_closedBall 0 (2 * C.δ)).image_of_continuousOn
      (C.hΦ_cd.continuousOn.mono hcb)).exists_contDiff_cutoff_with_bounds
      C.U.isOpen (C.hmaps_Φ.mono_left hcb).image_subset
  refine ⟨ζ, M, hζ_cd, hM_nn, hζ_bd, hζ_gbd, hζ_ts, fun y hy ↦ interior_subset (hζ_one ⟨y,
    Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith [C.hδ_pos]) hy), rfl⟩)⟩

private lemma C2BoundaryChart.pullback_halfBall_mapsTo {m : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin (m + 1)))} {x₀ : EuclideanSpace ℝ (Fin (m + 1))}
    (C : C2BoundaryChart m (Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))) x₀) :
    ((originBallOpen m (4 * C.δ) ⊓ halfSpaceOpen m : Opens _) :
      Set (EuclideanSpace ℝ (Fin (m + 1)))) ⊆ Metric.ball 0 (4 * C.δ) ∧
    Set.MapsTo C.Φ (originBallOpen m (4 * C.δ) ⊓ halfSpaceOpen m) (Ω ⊓ C.U) ∧
    Set.MapsTo C.Ψ (Ω ⊓ C.U) (originBallOpen m (4 * C.δ) ⊓ halfSpaceOpen m) := by
  refine ⟨fun y hy ↦ ?_, fun y hy ↦ ?_, fun x hx ↦ ?_⟩
  · rw [SetLike.mem_coe, Opens.mem_inf, mem_originBallOpen] at hy; exact hy.1
  · simp only [SetLike.mem_coe, Set.mem_inter_iff, mem_originBallOpen, mem_halfSpaceOpen] at hy
    exact ⟨(C.hopen_iff y hy.1).mpr hy.2, C.hmaps_Φ hy.1⟩
  · simp only [SetLike.mem_coe, Set.mem_inter_iff, mem_originBallOpen, mem_halfSpaceOpen] at hx ⊢
    refine ⟨C.hmaps_Ψ hx.2, ?_⟩
    rw [← C.hopen_iff (C.Ψ x) (C.hmaps_Ψ hx.2), C.hright hx.2]; exact hx.1

private lemma C2BoundaryChart.pullback_energy_eq {m : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin (m + 1)))} {x₀ : EuclideanSpace ℝ (Fin (m + 1))}
    (C : C2BoundaryChart m (Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))) x₀)
    {f : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} {v : TauCeti.W1p0 volume Ω 2}
    (hv : ∀ w : TauCeti.W1p0 volume Ω 2,
      TauCeti.PDE.energyFormH1 (fun _ ↦ 1) 0 0
        (v : TauCeti.W1p volume Ω 2) (w : TauCeti.W1p volume Ω 2) =
        ∫ x in (Ω : Set _), f x * TauCeti.W1p.value (w : TauCeti.W1p volume Ω 2) x)
    {hB4p_sub : ((originBallOpen m (4 * C.δ) ⊓ halfSpaceOpen m : Opens _) :
      Set (EuclideanSpace ℝ (Fin (m + 1)))) ⊆ Metric.ball 0 (4 * C.δ)}
    {hΦ_diff : DifferentiableOn ℝ C.Φ (originBallOpen m (4 * C.δ) ⊓ halfSpaceOpen m)}
    {hΦ_inj : Set.InjOn C.Φ (originBallOpen m (4 * C.δ) ⊓ halfSpaceOpen m)}
    {hΦ_maps : Set.MapsTo C.Φ (originBallOpen m (4 * C.δ) ⊓ halfSpaceOpen m) (Ω ⊓ C.U)}
    {hΦ_L : ∀ y ∈ ((originBallOpen m (4 * C.δ) ⊓ halfSpaceOpen m : Opens _) : Set _),
      ‖fderiv ℝ C.Φ y‖ ≤ C.LΦ}
    {hΦ_det : ∀ y ∈ ((originBallOpen m (4 * C.δ) ⊓ halfSpaceOpen m : Opens _) : Set _),
      C.cΦ ≤ |(fderiv ℝ C.Φ y).det|}
    (w : TauCeti.W1p0 volume (originBallOpen m (4 * C.δ) ⊓ halfSpaceOpen m) 2) :
    TauCeti.PDE.energyFormH1 (TauCeti.PDE.pullbackPrincipal C.Φ (fun _ ↦ 1)) 0 0
      (W1p.compL C.Φ ENNReal.ofNat_ne_top hΦ_diff hΦ_inj hΦ_maps hΦ_L C.hcΦ_pos hΦ_det
        (W1p.restrictL (inf_le_left : Ω ⊓ C.U ≤ Ω) (v : W1p volume Ω 2)))
      (w : TauCeti.W1p volume (originBallOpen m (4 * C.δ) ⊓ halfSpaceOpen m) 2) =
      ∫ y in (originBallOpen m (4 * C.δ) ⊓ halfSpaceOpen m : Opens _),
        (|(fderiv ℝ C.Φ y).det| * f (C.Φ y)) * TauCeti.W1p.value
          (w : TauCeti.W1p volume (originBallOpen m (4 * C.δ) ⊓ halfSpaceOpen m) 2) y := by
  have hΨ_maps := (C.pullback_halfBall_mapsTo (Ω := Ω)).2.2
  have hvΩU : ∀ u : W1p0 volume (Ω ⊓ C.U) 2,
      energyFormH1 (fun _ ↦ 1) 0 0
        (W1p.restrictL (inf_le_left : Ω ⊓ C.U ≤ Ω) (v : W1p volume Ω 2))
        (u : W1p volume (Ω ⊓ C.U) 2) =
        ∫ x in ((Ω ⊓ C.U : Opens _) : Set _), f x * W1p.value (u : W1p volume (Ω ⊓ C.U) 2) x :=
    fun u ↦ energyFormH1_restrictL_eq_setIntegral (inf_le_left : Ω ⊓ C.U ≤ Ω) hv u
  have hΨ_diff : DifferentiableOn ℝ C.Ψ ((Ω ⊓ C.U : Opens _) : Set _) :=
    (C.hΨ_cd.differentiableOn (by norm_num)).mono
      (SetLike.coe_subset_coe.mpr (inf_le_right : Ω ⊓ C.U ≤ C.U))
  have hLΨ' : ∀ x ∈ ((Ω ⊓ C.U : Opens _) : Set _), ‖fderiv ℝ C.Ψ x‖ ≤ C.LΨ :=
    fun x hx ↦ C.hLΨ x hx.2
  have hdetΨ' : ∀ x ∈ ((Ω ⊓ C.U : Opens _) : Set _), C.cΨ ≤ |(fderiv ℝ C.Ψ x).det| :=
    fun x hx ↦ C.hdetΨ x hx.2
  have h := energyFormH1_compL_eq_setIntegral hΦ_diff hΦ_inj hΦ_maps hΦ_L C.hcΦ_pos hΦ_det
    hΨ_diff hΨ_maps hLΨ' C.hcΨ_pos hdetΨ'
    (C.hleft.mono hB4p_sub)
    (C.hright.mono (SetLike.coe_subset_coe.mpr (inf_le_right : Ω ⊓ C.U ≤ C.U))) hvΩU w
  have hb0 : pullbackDrift C.Φ (0 : EuclideanSpace ℝ (Fin (m + 1)) → _) = 0 := by
    ext y i; simp [pullbackDrift_apply]
  have hc0 : pullbackDensity C.Φ (0 : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) = 0 := by
    ext y; simp [pullbackDensity_apply]
  simpa only [hb0, hc0, pullbackDensity_apply] using h

private lemma C2BoundaryChart.localized_uPlus_cutoff {m : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin (m + 1)))} {x₀ : EuclideanSpace ℝ (Fin (m + 1))}
    (C : C2BoundaryChart m (Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))) x₀)
    (v : TauCeti.W1p0 volume Ω 2) :
    ∃ (ζ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) (vζ_dom : TauCeti.W1p volume (Ω ⊓ C.U) 2),
      vζ_dom ∈ w1p0Submodule volume (Ω ⊓ C.U) 2 ∧
      (⇑(W1p.value vζ_dom) =ᵐ[volume.restrict ((Ω ⊓ C.U : Opens _) : Set _)]
        fun x ↦ ζ x • W1p.value (v : W1p volume Ω 2) x) ∧
      (⇑(W1p.gradient vζ_dom) =ᵐ[volume.restrict ((Ω ⊓ C.U : Opens _) : Set _)]
        fun x ↦ ζ x • W1p.gradient (v : W1p volume Ω 2) x +
          W1p.value (v : W1p volume Ω 2) x • ∇ ζ x) ∧
      (∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (m + 1))) C.δ,
        ζ =ᶠ[𝓝 (C.Φ y)] fun _ ↦ (1 : ℝ)) := by
  have hcb : Metric.closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) (2 * C.δ) ⊆
      Metric.ball 0 (4 * C.δ) := Metric.closedBall_subset_ball (by linarith [C.hδ_pos])
  obtain ⟨ζ, M, hζ_cd, _, hζ_one, hζ_cpt, hζ_ts, hM_nn, hζ_bd, hζ_gbd⟩ :=
    ((isCompact_closedBall 0 (2 * C.δ)).image_of_continuousOn
      (C.hΦ_cd.continuousOn.mono hcb)).exists_contDiff_cutoff_with_bounds
      C.U.isOpen (C.hmaps_Φ.mono_left hcb).image_subset
  let vζ : W1p volume Ω 2 :=
    W1p.contDiffSMul ζ hζ_cd hM_nn (fun x _ ↦ hζ_bd x) (fun x _ ↦ hζ_gbd x) (v : W1p volume Ω 2)
  let vζ_dom : W1p volume (Ω ⊓ C.U) 2 := W1p.restrictL (inf_le_left : Ω ⊓ C.U ≤ Ω) vζ
  have hvζ_val := W1p.value_contDiffSMul_ae hζ_cd hM_nn (fun x _ ↦ hζ_bd x) (fun x _ ↦ hζ_gbd x)
    (v : W1p volume Ω 2)
  have hvζ_dom0 : vζ_dom ∈ w1p0Submodule volume (Ω ⊓ C.U) 2 :=
    W1p.restrictL_mem_w1p0Submodule_of_isCompact hζ_cpt.isCompact hζ_ts
      (W1p.contDiffSMul_mem_w1p0Submodule hζ_cd hM_nn (fun x _ ↦ hζ_bd x) (fun x _ ↦ hζ_gbd x)
        v.2) (by
      filter_upwards [hvζ_val] with x hx hxK
      rw [hx, image_eq_zero_of_notMem_tsupport hxK, zero_smul])
  have hv_dom_val : ⇑(W1p.value vζ_dom) =ᵐ[volume.restrict ((Ω ⊓ C.U : Opens _) : Set _)]
      fun x ↦ ζ x • W1p.value (v : W1p volume Ω 2) x := by
    filter_upwards [W1p.value_restrictL_ae (inf_le_left : Ω ⊓ C.U ≤ Ω) vζ,
      ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.mpr (inf_le_left :
        Ω ⊓ C.U ≤ Ω)) hvζ_val] with x h1 h2; exact h1.trans h2
  have hv_dom_grad : ⇑(W1p.gradient vζ_dom) =ᵐ[volume.restrict ((Ω ⊓ C.U : Opens _) : Set _)]
      fun x ↦ ζ x • W1p.gradient (v : W1p volume Ω 2) x +
        W1p.value (v : W1p volume Ω 2) x • ∇ ζ x := by
    filter_upwards [W1p.gradient_restrictL_ae (inf_le_left : Ω ⊓ C.U ≤ Ω) vζ,
      ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.mpr (inf_le_left :
        Ω ⊓ C.U ≤ Ω)) (W1p.gradient_contDiffSMul_ae hζ_cd hM_nn (fun x _ ↦ hζ_bd x)
        (fun x _ ↦ hζ_gbd x) (v : W1p volume Ω 2))] with x h1 h2; exact h1.trans h2
  refine ⟨ζ, vζ_dom, hvζ_dom0, hv_dom_val, hv_dom_grad, fun y hy ↦ ?_⟩
  exact Filter.eventually_of_mem (isOpen_interior.mem_nhds (hζ_one ⟨y, Metric.ball_subset_closedBall
    (Metric.ball_subset_ball (by linarith [C.hδ_pos]) hy), rfl⟩)) fun _ hz ↦ interior_subset hz

private lemma C2BoundaryChart.pullback_vt {m : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin (m + 1)))} {x₀ : EuclideanSpace ℝ (Fin (m + 1))}
    (C : C2BoundaryChart m (Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))) x₀)
    {f : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} {v : TauCeti.W1p0 volume Ω 2}
    (hv : ∀ w : TauCeti.W1p0 volume Ω 2,
      TauCeti.PDE.energyFormH1 (fun _ ↦ 1) 0 0
        (v : TauCeti.W1p volume Ω 2) (w : TauCeti.W1p volume Ω 2) =
        ∫ x in (Ω : Set _), f x * TauCeti.W1p.value (w : TauCeti.W1p volume Ω 2) x) :
    ∃ vt : TauCeti.W1p volume (originBallOpen m (4 * C.δ) ⊓ halfSpaceOpen m) 2,
      (∀ w : TauCeti.W1p0 volume (originBallOpen m (4 * C.δ) ⊓ halfSpaceOpen m) 2,
        TauCeti.PDE.energyFormH1 (TauCeti.PDE.pullbackPrincipal C.Φ (fun _ ↦ 1)) 0 0
          vt (w : TauCeti.W1p volume (originBallOpen m (4 * C.δ) ⊓ halfSpaceOpen m) 2) =
          ∫ y in (originBallOpen m (4 * C.δ) ⊓ halfSpaceOpen m : Opens _),
            (|(fderiv ℝ C.Φ y).det| * f (C.Φ y)) * TauCeti.W1p.value
              (w : TauCeti.W1p volume (originBallOpen m (4 * C.δ) ⊓ halfSpaceOpen m) 2) y) ∧
      (⇑(TauCeti.W1p.value vt) =ᵐ[volume.restrict
        (originBallOpen m (4 * C.δ) ⊓ halfSpaceOpen m : Opens _)]
        fun y ↦ TauCeti.W1p.value (v : TauCeti.W1p volume Ω 2) (C.Φ y)) ∧
      (⇑(TauCeti.W1p.gradient vt) =ᵐ[volume.restrict
        (originBallOpen m (4 * C.δ) ⊓ halfSpaceOpen m : Opens _)]
        fun y ↦ (fderiv ℝ C.Φ y).adjoint
          (TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2) (C.Φ y))) := by
  have hmaps := C.pullback_halfBall_mapsTo (Ω := Ω)
  have hB4p_sub := hmaps.1
  have hΦ_maps := hmaps.2.1
  have hΦ_diff := (C.hΦ_cd.differentiableOn (by norm_num)).mono hB4p_sub
  have hΦ_inj := C.hleft.injOn.mono hB4p_sub
  have hΦ_L : ∀ y ∈ ((originBallOpen m (4 * C.δ) ⊓ halfSpaceOpen m : Opens _) : Set _),
      ‖fderiv ℝ C.Φ y‖ ≤ C.LΦ := fun y hy ↦ C.hLΦ y (hB4p_sub hy)
  have hΦ_det : ∀ y ∈ ((originBallOpen m (4 * C.δ) ⊓ halfSpaceOpen m : Opens _) : Set _),
      C.cΦ ≤ |(fderiv ℝ C.Φ y).det| := fun y hy ↦ C.hdetΦ y (hB4p_sub hy)
  have hqmp_Φ := quasiMeasurePreserving_of_abs_det_fderiv_ge
    (W := originBallOpen m (4 * C.δ) ⊓ halfSpaceOpen m) (T := Ω ⊓ C.U)
    hΦ_diff hΦ_inj hΦ_maps C.hcΦ_pos hΦ_det
  let v_dom : W1p volume (Ω ⊓ C.U) 2 :=
    W1p.restrictL (inf_le_left : Ω ⊓ C.U ≤ Ω) (v : W1p volume Ω 2)
  let vt : W1p volume (originBallOpen m (4 * C.δ) ⊓ halfSpaceOpen m) 2 :=
    W1p.compL C.Φ ENNReal.ofNat_ne_top hΦ_diff hΦ_inj hΦ_maps hΦ_L C.hcΦ_pos hΦ_det v_dom
  have hvt_v : ⇑(W1p.value vt) =ᵐ[volume.restrict
      (originBallOpen m (4 * C.δ) ⊓ halfSpaceOpen m : Opens _)]
      fun y ↦ W1p.value (v : W1p volume Ω 2) (C.Φ y) := by
    filter_upwards [W1p.value_compL_ae C.Φ ENNReal.ofNat_ne_top hΦ_diff hΦ_inj hΦ_maps hΦ_L
      C.hcΦ_pos hΦ_det v_dom,
      hqmp_Φ.ae (W1p.value_restrictL_ae (inf_le_left : Ω ⊓ C.U ≤ Ω) (v : W1p volume Ω 2))] with
      y h1 h2
    exact h1.trans h2
  have hvt_g : ⇑(W1p.gradient vt) =ᵐ[volume.restrict
      (originBallOpen m (4 * C.δ) ⊓ halfSpaceOpen m : Opens _)]
      fun y ↦ (fderiv ℝ C.Φ y).adjoint (W1p.gradient (v : W1p volume Ω 2) (C.Φ y)) := by
    filter_upwards [W1p.gradient_compL_ae C.Φ ENNReal.ofNat_ne_top hΦ_diff hΦ_inj hΦ_maps hΦ_L
      C.hcΦ_pos hΦ_det v_dom,
      hqmp_Φ.ae (W1p.gradient_restrictL_ae (inf_le_left : Ω ⊓ C.U ≤ Ω) (v : W1p volume Ω 2))] with
      y h1 h2
    exact h1.trans (congrArg (fderiv ℝ C.Φ y).adjoint h2)
  have hpde : ∀ w : W1p0 volume (originBallOpen m (4 * C.δ) ⊓ halfSpaceOpen m) 2,
      energyFormH1 (pullbackPrincipal C.Φ (fun _ ↦ 1)) 0 0
        vt (w : W1p volume (originBallOpen m (4 * C.δ) ⊓ halfSpaceOpen m) 2) =
        ∫ y in (originBallOpen m (4 * C.δ) ⊓ halfSpaceOpen m : Opens _),
          (|(fderiv ℝ C.Φ y).det| * f (C.Φ y)) *
            W1p.value (w : W1p volume (originBallOpen m (4 * C.δ) ⊓ halfSpaceOpen m) 2) y :=
    fun w ↦ C.pullback_energy_eq (Ω := Ω) hv (hB4p_sub := hB4p_sub)
      (hΦ_diff := hΦ_diff) (hΦ_inj := hΦ_inj) (hΦ_maps := hΦ_maps)
      (hΦ_L := hΦ_L) (hΦ_det := hΦ_det) w
  exact ⟨vt, hpde, hvt_v, hvt_g⟩

private lemma localized_uPlus_val {m : ℕ}
    {ΩU Ω : Opens (EuclideanSpace ℝ (Fin (m + 1)))}
    {Φ : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))} {δ : ℝ}
    (hs : ((originBallOpen m δ ⊓ halfSpaceOpen m : Opens _) :
      Set (EuclideanSpace ℝ (Fin (m + 1)))) ⊆
      ((originBallOpen m (4 * δ) ⊓ halfSpaceOpen m : Opens _) :
      Set (EuclideanSpace ℝ (Fin (m + 1)))))
    (hqmp : QuasiMeasurePreserving Φ
      (volume.restrict (originBallOpen m (4 * δ) ⊓ halfSpaceOpen m : Opens _))
      (volume.restrict (ΩU : Set _)))
    {ζ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hζ_ev : ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (m + 1))) δ,
      ζ =ᶠ[𝓝 (Φ y)] fun _ ↦ (1 : ℝ))
    {uPlus_raw : TauCeti.W1p volume (originBallOpen m (4 * δ) ⊓ halfSpaceOpen m) 2}
    {vζ_dom : TauCeti.W1p volume ΩU 2} {v : TauCeti.W1p volume Ω 2}
    (h1 : ⇑(W1p.value uPlus_raw) =ᵐ[volume.restrict
      (originBallOpen m (4 * δ) ⊓ halfSpaceOpen m : Opens _)] fun y ↦ W1p.value vζ_dom (Φ y))
    (h2 : ⇑(W1p.value vζ_dom) =ᵐ[volume.restrict (ΩU : Set _)] fun x ↦ ζ x • W1p.value v x) :
    ⇑(W1p.value uPlus_raw) =ᵐ[volume.restrict
      (originBallOpen m δ ⊓ halfSpaceOpen m : Opens _)] fun y ↦ W1p.value v (Φ y) := by
  have hv1 := ae_restrict_of_ae_restrict_of_subset hs h1
  have hv2 := ae_restrict_of_ae_restrict_of_subset hs (hqmp.ae h2)
  filter_upwards [hv1, hv2,
    ae_restrict_mem (originBallOpen m δ ⊓ halfSpaceOpen m).isOpen.measurableSet] with y a1 a2 hy
  rw [SetLike.mem_coe, Opens.mem_inf, mem_originBallOpen] at hy
  have h3 : ζ (Φ y) • W1p.value v (Φ y) = W1p.value v (Φ y) := by
    rw [(hζ_ev y hy.1).eq_of_nhds, one_smul]
  exact a1.trans (a2.trans h3)

private lemma localized_uPlus_grad {m : ℕ}
    {ΩU Ω : Opens (EuclideanSpace ℝ (Fin (m + 1)))}
    {Φ : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))} {δ : ℝ}
    (hs : ((originBallOpen m δ ⊓ halfSpaceOpen m : Opens _) :
      Set (EuclideanSpace ℝ (Fin (m + 1)))) ⊆
      ((originBallOpen m (4 * δ) ⊓ halfSpaceOpen m : Opens _) :
      Set (EuclideanSpace ℝ (Fin (m + 1)))))
    (hqmp : QuasiMeasurePreserving Φ
      (volume.restrict (originBallOpen m (4 * δ) ⊓ halfSpaceOpen m : Opens _))
      (volume.restrict (ΩU : Set _)))
    {ζ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hζ_ev : ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (m + 1))) δ,
      ζ =ᶠ[𝓝 (Φ y)] fun _ ↦ (1 : ℝ))
    {uPlus_raw : TauCeti.W1p volume (originBallOpen m (4 * δ) ⊓ halfSpaceOpen m) 2}
    {vζ_dom : TauCeti.W1p volume ΩU 2} {v : TauCeti.W1p volume Ω 2}
    (h1 : ⇑(W1p.gradient uPlus_raw) =ᵐ[volume.restrict
      (originBallOpen m (4 * δ) ⊓ halfSpaceOpen m : Opens _)]
      fun y ↦ (fderiv ℝ Φ y).adjoint (W1p.gradient vζ_dom (Φ y)))
    (h2 : ⇑(W1p.gradient vζ_dom) =ᵐ[volume.restrict (ΩU : Set _)]
      fun x ↦ ζ x • W1p.gradient v x + W1p.value v x • ∇ ζ x) :
    ⇑(W1p.gradient uPlus_raw) =ᵐ[volume.restrict
      (originBallOpen m δ ⊓ halfSpaceOpen m : Opens _)]
      fun y ↦ (fderiv ℝ Φ y).adjoint (W1p.gradient v (Φ y)) := by
  have hg1 := ae_restrict_of_ae_restrict_of_subset hs h1
  have hg2 := ae_restrict_of_ae_restrict_of_subset hs (hqmp.ae h2)
  filter_upwards [hg1, ae_restrict_mem (originBallOpen m δ ⊓ halfSpaceOpen m).isOpen.measurableSet,
    hg2] with y a1 hy a2
  rw [SetLike.mem_coe, Opens.mem_inf, mem_originBallOpen] at hy
  have hnhds := hζ_ev y hy.1
  have h3 : ζ (Φ y) • W1p.gradient v (Φ y) + W1p.value v (Φ y) • ∇ ζ (Φ y) =
      W1p.gradient v (Φ y) := by
    rw [hnhds.eq_of_nhds, show ∇ ζ (Φ y) = 0 by simp [gradient, hnhds.fderiv_eq],
      one_smul, smul_zero, add_zero]
  exact a1.trans (congrArg (fderiv ℝ Φ y).adjoint (a2.trans h3))

private lemma C2BoundaryChart.localized_uPlus {m : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin (m + 1)))} {x₀ : EuclideanSpace ℝ (Fin (m + 1))}
    (C : C2BoundaryChart m (Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))) x₀)
    (v : TauCeti.W1p0 volume Ω 2) :
    ∃ uPlus : TauCeti.W1p0 volume (originBallOpen m (4 * C.δ) ⊓ halfSpaceOpen m) 2,
      (⇑(TauCeti.W1p.value (uPlus : TauCeti.W1p volume
        (originBallOpen m (4 * C.δ) ⊓ halfSpaceOpen m) 2)) =ᵐ[volume.restrict
        (originBallOpen m C.δ ⊓ halfSpaceOpen m : Opens _)]
        fun y ↦ TauCeti.W1p.value (v : TauCeti.W1p volume Ω 2) (C.Φ y)) ∧
      (⇑(TauCeti.W1p.gradient (uPlus : TauCeti.W1p volume
        (originBallOpen m (4 * C.δ) ⊓ halfSpaceOpen m) 2)) =ᵐ[volume.restrict
        (originBallOpen m C.δ ⊓ halfSpaceOpen m : Opens _)]
        fun y ↦ (fderiv ℝ C.Φ y).adjoint
          (TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω 2) (C.Φ y))) := by
  have hmaps := C.pullback_halfBall_mapsTo (Ω := Ω)
  have hB4p_sub := hmaps.1
  have hΦ_maps := hmaps.2.1
  have hΨ_maps := hmaps.2.2
  have hΦ_diff := (C.hΦ_cd.differentiableOn (by norm_num)).mono hB4p_sub
  have hΦ_inj := C.hleft.injOn.mono hB4p_sub
  have hΦ_L : ∀ y ∈ ((originBallOpen m (4 * C.δ) ⊓ halfSpaceOpen m : Opens _) : Set _),
      ‖fderiv ℝ C.Φ y‖ ≤ C.LΦ := fun y hy ↦ C.hLΦ y (hB4p_sub hy)
  have hΦ_det : ∀ y ∈ ((originBallOpen m (4 * C.δ) ⊓ halfSpaceOpen m : Opens _) : Set _),
      C.cΦ ≤ |(fderiv ℝ C.Φ y).det| := fun y hy ↦ C.hdetΦ y (hB4p_sub hy)
  have hqmp_Φ := quasiMeasurePreserving_of_abs_det_fderiv_ge
    (W := originBallOpen m (4 * C.δ) ⊓ halfSpaceOpen m) (T := Ω ⊓ C.U)
    hΦ_diff hΦ_inj hΦ_maps C.hcΦ_pos hΦ_det
  have hs : ((originBallOpen m C.δ ⊓ halfSpaceOpen m : Opens _) :
      Set (EuclideanSpace ℝ (Fin (m + 1)))) ⊆
      ((originBallOpen m (4 * C.δ) ⊓ halfSpaceOpen m : Opens _) :
      Set (EuclideanSpace ℝ (Fin (m + 1)))) := fun _ hy ↦
    ⟨mem_originBallOpen.mpr (Metric.ball_subset_ball (by linarith [C.hδ_pos])
      (mem_originBallOpen.mp hy.1)), hy.2⟩
  obtain ⟨ζ, vζ_dom, hvζ_dom0, hvζ_val, hvζ_grad, hζ_ev⟩ := C.localized_uPlus_cutoff (Ω := Ω) v
  let uPlus_raw : W1p volume (originBallOpen m (4 * C.δ) ⊓ halfSpaceOpen m) 2 :=
    W1p.compL C.Φ ENNReal.ofNat_ne_top hΦ_diff hΦ_inj hΦ_maps hΦ_L C.hcΦ_pos hΦ_det vζ_dom
  have huPlus0 : uPlus_raw ∈
      w1p0Submodule volume (originBallOpen m (4 * C.δ) ⊓ halfSpaceOpen m) 2 :=
    W1p.compL_mem_w1p0Submodule_of_leftInvOn C.Φ ENNReal.ofNat_ne_top hΦ_diff hΦ_inj hΦ_maps
      hΦ_L C.hcΦ_pos hΦ_det
      (C.hΨ_cd.continuousOn.mono (SetLike.coe_subset_coe.mpr (inf_le_right : Ω ⊓ C.U ≤ C.U)))
      hΨ_maps (C.hleft.mono hB4p_sub) hvζ_dom0
  have huPlus_v := localized_uPlus_val hs hqmp_Φ hζ_ev
    (W1p.value_compL_ae C.Φ ENNReal.ofNat_ne_top hΦ_diff hΦ_inj hΦ_maps hΦ_L
      C.hcΦ_pos hΦ_det vζ_dom) hvζ_val
  have huPlus_g := localized_uPlus_grad hs hqmp_Φ hζ_ev
    (W1p.gradient_compL_ae C.Φ ENNReal.ofNat_ne_top hΦ_diff hΦ_inj hΦ_maps hΦ_L
      C.hcΦ_pos hΦ_det vζ_dom) hvζ_grad
  exact ⟨⟨uPlus_raw, huPlus0⟩, huPlus_v, huPlus_g⟩

/-- Local pullback and smooth-cutoff localization of a weak `W^{1,2}_0(Ω)` Dirichlet solution
along `C.Φ`. -/
theorem C2BoundaryChart.exists_localized_pullback {m : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin (m + 1)))} {x₀ : EuclideanSpace ℝ (Fin (m + 1))}
    (C : C2BoundaryChart m (Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))) x₀)
    {f : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} (_hf : Continuous f)
    {v : TauCeti.W1p0 volume Ω 2}
    (hv : ∀ w : TauCeti.W1p0 volume Ω 2,
      TauCeti.PDE.energyFormH1 (fun _ ↦ 1) 0 0
        (v : TauCeti.W1p volume Ω 2) (w : TauCeti.W1p volume Ω 2) =
        ∫ x in (Ω : Set _), f x * TauCeti.W1p.value (w : TauCeti.W1p volume Ω 2) x) :
    ∃ (vt : TauCeti.W1p volume (originBallOpen m (4 * C.δ) ⊓ halfSpaceOpen m) 2)
      (uPlus : TauCeti.W1p0 volume (originBallOpen m (4 * C.δ) ⊓ halfSpaceOpen m) 2),
      (∀ w : TauCeti.W1p0 volume (originBallOpen m (4 * C.δ) ⊓ halfSpaceOpen m) 2,
        TauCeti.PDE.energyFormH1 (TauCeti.PDE.pullbackPrincipal C.Φ (fun _ ↦ 1)) 0 0
          vt (w : TauCeti.W1p volume (originBallOpen m (4 * C.δ) ⊓ halfSpaceOpen m) 2) =
          ∫ y in (originBallOpen m (4 * C.δ) ⊓ halfSpaceOpen m : Opens _),
            (|(fderiv ℝ C.Φ y).det| * f (C.Φ y)) * TauCeti.W1p.value
              (w : TauCeti.W1p volume (originBallOpen m (4 * C.δ) ⊓ halfSpaceOpen m) 2) y) ∧
      (⇑(TauCeti.W1p.value (uPlus : TauCeti.W1p volume
        (originBallOpen m (4 * C.δ) ⊓ halfSpaceOpen m) 2)) =ᵐ[volume.restrict
        (originBallOpen m C.δ ⊓ halfSpaceOpen m : Opens _)] ⇑(TauCeti.W1p.value vt)) ∧
      (⇑(TauCeti.W1p.gradient (uPlus : TauCeti.W1p volume
        (originBallOpen m (4 * C.δ) ⊓ halfSpaceOpen m) 2)) =ᵐ[volume.restrict
        (originBallOpen m C.δ ⊓ halfSpaceOpen m : Opens _)] ⇑(TauCeti.W1p.gradient vt)) ∧
      (⇑(TauCeti.W1p.value vt) =ᵐ[volume.restrict
        (originBallOpen m (4 * C.δ) ⊓ halfSpaceOpen m : Opens _)]
        fun y ↦ TauCeti.W1p.value (v : TauCeti.W1p volume Ω 2) (C.Φ y)) := by
  have hvt_ex := C.pullback_vt (Ω := Ω) (f := f) (v := v) hv
  have hu_ex := C.localized_uPlus (Ω := Ω) v
  rcases hvt_ex with ⟨vt, hpde, hvt_v, hvt_g⟩
  rcases hu_ex with ⟨uPlus, huPlus_v, huPlus_g⟩
  have hs : ((originBallOpen m C.δ ⊓ halfSpaceOpen m : Opens _) :
      Set (EuclideanSpace ℝ (Fin (m + 1)))) ⊆
      ((originBallOpen m (4 * C.δ) ⊓ halfSpaceOpen m : Opens _) :
      Set (EuclideanSpace ℝ (Fin (m + 1)))) := fun _ hy ↦
    ⟨mem_originBallOpen.mpr (Metric.ball_subset_ball (by linarith [C.hδ_pos])
      (mem_originBallOpen.mp hy.1)), hy.2⟩
  have h_val : ⇑(W1p.value (uPlus : W1p volume
      (originBallOpen m (4 * C.δ) ⊓ halfSpaceOpen m) 2)) =ᵐ[volume.restrict
      (originBallOpen m C.δ ⊓ halfSpaceOpen m : Opens _)] ⇑(W1p.value vt) := by
    filter_upwards [huPlus_v, ae_restrict_of_ae_restrict_of_subset hs hvt_v] with y h1 h2
    exact h1.trans h2.symm
  have h_grad : ⇑(W1p.gradient (uPlus : W1p volume
      (originBallOpen m (4 * C.δ) ⊓ halfSpaceOpen m) 2)) =ᵐ[volume.restrict
      (originBallOpen m C.δ ⊓ halfSpaceOpen m : Opens _)] ⇑(W1p.gradient vt) := by
    filter_upwards [huPlus_g, ae_restrict_of_ae_restrict_of_subset hs hvt_g] with y h1 h2
    exact h1.trans h2.symm
  exact ⟨vt, uPlus, hpde, h_val, h_grad, hvt_v⟩

private lemma integrableOn_reflect_bilin {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} {x₀ : EuclideanSpace ℝ (Fin (m + 1))}
    (C : C2BoundaryChart m Ω x₀) (W : TauCeti.W1p volume (originBallOpen m C.δ) 2)
    (φ : 𝓓(originBallOpen m C.δ, ℝ)) :
    IntegrableOn (fun y ↦ matrixBilinearForm
        (reflectMatrixCoeff (pullbackPrincipal C.Φ (fun _ ↦ 1)) y)
        (W1p.gradient (W1p.ofTestFunctionₗ volume (originBallOpen m C.δ) 2 φ) y)
        (W1p.gradient W y))
      (originBallOpen m C.δ : Opens (EuclideanSpace ℝ (Fin (m + 1)))) volume := by
  let E := EuclideanSpace ℝ (Fin (m + 1))
  let a' := pullbackPrincipal C.Φ (fun _ ↦ 1)
  have hEll_refl := uniformlyEllipticOn_reflectMatrixCoeff (m := m)
    (S := Metric.ball (0 : E) (4 * C.δ))
    (fun y hy ↦ by simpa [Metric.mem_ball, dist_zero_right] using hy)
    C.uniformlyEllipticOn_pullbackPrincipal
  obtain ⟨Ka, hKa⟩ := C.lipschitzOnWith_matrixBilinearForm_pullbackPrincipal
  have hB_sub_2 : ((originBallOpen m C.δ : Opens E) : Set E) ⊆ Metric.ball 0 (2 * C.δ) :=
    fun _ hy ↦ Metric.ball_subset_ball (by linarith [C.hδ_pos])
      (by rw [SetLike.mem_coe, mem_originBallOpen] at hy; exact hy)
  have hA_cont : ContinuousOn (fun y ↦ matrixBilinearForm (reflectMatrixCoeff a' y))
      (originBallOpen m C.δ : Opens _) := (lipschitzOnWith_reflectMatrixCoeff hKa (fun y hy hy0 ↦
    C.hblk y (Metric.ball_subset_ball (by linarith [C.hδ_pos]) hy) hy0)).continuousOn.mono hB_sub_2
  let gPhi0 := W1p.gradient (W1p.ofTestFunctionₗ volume (originBallOpen m C.δ) 2 φ)
  let gW := W1p.gradient W
  have h_asm : AEStronglyMeasurable
      (fun y ↦ matrixBilinearForm (reflectMatrixCoeff a' y) (gPhi0 y) (gW y))
      (volume.restrict (originBallOpen m C.δ : Opens _)) :=
    isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
      ((isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
        ((hA_cont.aestronglyMeasurable (originBallOpen m C.δ).isOpen.measurableSet).prodMk
          (Lp.aestronglyMeasurable gPhi0))).prodMk (Lp.aestronglyMeasurable gW))
  let Lam := C.LΦ ^ Fintype.card (Fin (m + 1)) * C.LΨ ^ 2 * 1
  refine ((((Lp.memLp gPhi0).norm).const_mul Lam).integrable_mul
    ((Lp.memLp gW).norm)).mono' h_asm ?_
  filter_upwards [ae_restrict_mem (originBallOpen m C.δ).isOpen.measurableSet] with y hy
  rw [Real.norm_eq_abs, matrixBilinearForm_apply]
  exact (hEll_refl.upper_bound
    (hB_sub_2.trans (Metric.ball_subset_ball (by linarith [C.hδ_pos])) hy)
    (gPhi0 y) (gW y)).trans_eq (by dsimp only [Lam, gPhi0, gW]; rfl)

private lemma odd_reflection_lhs_rhs_fold {m : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin (m + 1)))} {x₀ : EuclideanSpace ℝ (Fin (m + 1))}
    (C : C2BoundaryChart m (Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))) x₀)
    {f' : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    {vt : TauCeti.W1p volume (originBallOpen m (4 * C.δ) ⊓ halfSpaceOpen m) 2}
    (hvt_pde : ∀ w : TauCeti.W1p0 volume (originBallOpen m (4 * C.δ) ⊓ halfSpaceOpen m) 2,
      TauCeti.PDE.energyFormH1 (TauCeti.PDE.pullbackPrincipal C.Φ (fun _ ↦ 1)) 0 0
        vt (w : TauCeti.W1p volume (originBallOpen m (4 * C.δ) ⊓ halfSpaceOpen m) 2) =
        ∫ y in (originBallOpen m (4 * C.δ) ⊓ halfSpaceOpen m : Opens _),
          f' y * TauCeti.W1p.value (w : TauCeti.W1p volume
            (originBallOpen m (4 * C.δ) ⊓ halfSpaceOpen m) 2) y)
    (φ : 𝓓(originBallOpen m C.δ, ℝ))
    (ψ0 : TauCeti.W1p0 volume (originBallOpen m C.δ ⊓ halfSpaceOpen m) 2)
    (hψ0_val : ⇑(W1p.value (ψ0 : W1p volume (originBallOpen m C.δ ⊓ halfSpaceOpen m) 2))
      =ᵐ[volume.restrict (originBallOpen m C.δ ⊓ halfSpaceOpen m : Opens _)]
      fun y ↦ φ y - φ (coordZeroReflect m y))
    (hψ0_grad : ⇑(W1p.gradient (ψ0 : W1p volume (originBallOpen m C.δ ⊓ halfSpaceOpen m) 2))
      =ᵐ[volume.restrict (originBallOpen m C.δ ⊓ halfSpaceOpen m : Opens _)]
      fun y ↦ ∇ (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) y -
        coordZeroReflect m (∇ (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)
          (coordZeroReflect m y))) :
    ∫ y in (originBallOpen m C.δ ⊓ halfSpaceOpen m : Opens _),
        matrixBilinearForm (pullbackPrincipal C.Φ (fun _ ↦ 1) y)
          (∇ (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) y -
            coordZeroReflect m (∇ (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)
              (coordZeroReflect m y)))
          (W1p.gradient vt y) =
      ∫ y in (originBallOpen m C.δ ⊓ halfSpaceOpen m : Opens _),
        f' y * (φ y - φ (coordZeroReflect m y)) := by
  have hB1p_le : (originBallOpen m C.δ ⊓ halfSpaceOpen m) ≤
      (originBallOpen m (4 * C.δ) ⊓ halfSpaceOpen m) := fun y hy ↦ by
    rw [Opens.mem_inf, mem_originBallOpen, mem_halfSpaceOpen] at hy ⊢
    exact ⟨Metric.ball_subset_ball (by linarith [C.hδ_pos]) hy.1, hy.2⟩
  let ψ4 : W1p0 volume (originBallOpen m (4 * C.δ) ⊓ halfSpaceOpen m) 2 :=
    W1p0.extendByZeroL hB1p_le ψ0
  have hψ4_val : ⇑(W1p.value (ψ4 : W1p volume
        (originBallOpen m (4 * C.δ) ⊓ halfSpaceOpen m) 2)) =ᵐ[volume.restrict
      (originBallOpen m (4 * C.δ) ⊓ halfSpaceOpen m : Opens _)]
      ((originBallOpen m C.δ ⊓ halfSpaceOpen m : Opens _) : Set _).indicator
        ⇑(W1p.value (ψ0 : W1p volume (originBallOpen m C.δ ⊓ halfSpaceOpen m) 2)) := by
    rw [W1p0.value_extendByZeroL]
    exact coeFn_extendByZeroLpₗᵢ ℝ (originBallOpen m C.δ ⊓ halfSpaceOpen m).isOpen.nullMeasurableSet
      (SetLike.coe_subset_coe.mpr hB1p_le) _
  have hψ4_grad : ⇑(W1p.gradient (ψ4 : W1p volume
        (originBallOpen m (4 * C.δ) ⊓ halfSpaceOpen m) 2)) =ᵐ[volume.restrict
      (originBallOpen m (4 * C.δ) ⊓ halfSpaceOpen m : Opens _)]
      ((originBallOpen m C.δ ⊓ halfSpaceOpen m : Opens _) : Set _).indicator
        ⇑(W1p.gradient (ψ0 : W1p volume (originBallOpen m C.δ ⊓ halfSpaceOpen m) 2)) := by
    rw [W1p0.gradient_extendByZeroL]
    exact coeFn_extendByZeroLpₗᵢ ℝ (originBallOpen m C.δ ⊓ halfSpaceOpen m).isOpen.nullMeasurableSet
      (SetLike.coe_subset_coe.mpr hB1p_le) _
  have hfold_int : ∀ (F : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)
      (G₁ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ),
      (∀ᵐ y ∂volume.restrict (originBallOpen m (4 * C.δ) ⊓ halfSpaceOpen m : Opens _),
        F y = ((originBallOpen m C.δ ⊓ halfSpaceOpen m : Opens _) : Set _).indicator G₁ y) →
      ∫ y in (originBallOpen m (4 * C.δ) ⊓ halfSpaceOpen m : Opens _), F y =
        ∫ y in (originBallOpen m C.δ ⊓ halfSpaceOpen m : Opens _), G₁ y := fun F G₁ hFG ↦ by
    rw [integral_congr_ae hFG,
      setIntegral_indicator (originBallOpen m C.δ ⊓ halfSpaceOpen m).isOpen.measurableSet,
      inter_eq_self_of_subset_right (SetLike.coe_subset_coe.mpr hB1p_le)]
  have hlhs_eq : energyFormH1 (pullbackPrincipal C.Φ (fun _ ↦ 1)) 0 0
      vt (ψ4 : W1p volume (originBallOpen m (4 * C.δ) ⊓ halfSpaceOpen m) 2) =
      ∫ y in (originBallOpen m C.δ ⊓ halfSpaceOpen m : Opens _),
        matrixBilinearForm (pullbackPrincipal C.Φ (fun _ ↦ 1) y)
          (∇ (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) y -
            coordZeroReflect m (∇ (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)
              (coordZeroReflect m y))) (W1p.gradient vt y) := by
    rw [energyFormH1_zero_zero_eq_setIntegral,
      hfold_int _ (fun y ↦ matrixBilinearForm (pullbackPrincipal C.Φ (fun _ ↦ 1) y)
        (W1p.gradient (ψ0 : W1p volume (originBallOpen m C.δ ⊓ halfSpaceOpen m) 2) y)
        (W1p.gradient vt y)) (hψ4_grad.mono fun y hy ↦ by
          rw [hy]
          by_cases hy1 : y ∈ ((originBallOpen m C.δ ⊓ halfSpaceOpen m : Opens _) : Set _)
          · simp only [Set.indicator_of_mem hy1]
          · simp only [Set.indicator_of_notMem hy1, map_zero, zero_apply])]
    exact integral_congr_ae (hψ0_grad.mono fun y hy ↦ congrArg (fun ξ ↦
      matrixBilinearForm (pullbackPrincipal C.Φ (fun _ ↦ 1) y) ξ (W1p.gradient vt y)) hy)
  have hrhs_eq : ∫ y in (originBallOpen m (4 * C.δ) ⊓ halfSpaceOpen m : Opens _),
        f' y * W1p.value (ψ4 : W1p volume
          (originBallOpen m (4 * C.δ) ⊓ halfSpaceOpen m) 2) y =
      ∫ y in (originBallOpen m C.δ ⊓ halfSpaceOpen m : Opens _),
        f' y * (φ y - φ (coordZeroReflect m y)) := by
    rw [hfold_int _ (fun y ↦ f' y * W1p.value (ψ0 : W1p volume
        (originBallOpen m C.δ ⊓ halfSpaceOpen m) 2) y) (hψ4_val.mono fun y hy ↦ by
      rw [hy]
      by_cases hy1 : y ∈ ((originBallOpen m C.δ ⊓ halfSpaceOpen m : Opens _) : Set _)
      · simp only [Set.indicator_of_mem hy1]
      · simp only [Set.indicator_of_notMem hy1, mul_zero])]
    exact integral_congr_ae (hψ0_val.mono fun y hy ↦ congrArg (fun t ↦ f' y * t) hy)
  exact hlhs_eq.symm.trans ((hvt_pde ψ4).trans hrhs_eq)

/-- Odd reflection of the localized pullback solution across `{y 0 = 0}` yields `W ∈ W^{1,2}(B_δ)`
solving a reflected divergence-form PDE with Lipschitz potential `G` on `B_δ`. -/
theorem C2BoundaryChart.exists_odd_reflection_weak_pde {m : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin (m + 1)))} {x₀ : EuclideanSpace ℝ (Fin (m + 1))}
    (C : C2BoundaryChart m (Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))) x₀)
    {f : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} (hf : ContDiff ℝ 1 f)
    {vt : TauCeti.W1p volume (originBallOpen m (4 * C.δ) ⊓ halfSpaceOpen m) 2}
    {uPlus : TauCeti.W1p0 volume (originBallOpen m (4 * C.δ) ⊓ halfSpaceOpen m) 2}
    (hvt_pde : ∀ w : TauCeti.W1p0 volume (originBallOpen m (4 * C.δ) ⊓ halfSpaceOpen m) 2,
      TauCeti.PDE.energyFormH1 (TauCeti.PDE.pullbackPrincipal C.Φ (fun _ ↦ 1)) 0 0
        vt (w : TauCeti.W1p volume (originBallOpen m (4 * C.δ) ⊓ halfSpaceOpen m) 2) =
        ∫ y in (originBallOpen m (4 * C.δ) ⊓ halfSpaceOpen m : Opens _),
          (|(fderiv ℝ C.Φ y).det| * f (C.Φ y)) * TauCeti.W1p.value
            (w : TauCeti.W1p volume (originBallOpen m (4 * C.δ) ⊓ halfSpaceOpen m) 2) y)
    (huPlus_val : ⇑(TauCeti.W1p.value (uPlus : TauCeti.W1p volume
        (originBallOpen m (4 * C.δ) ⊓ halfSpaceOpen m) 2)) =ᵐ[volume.restrict
      (originBallOpen m C.δ ⊓ halfSpaceOpen m : Opens _)] ⇑(TauCeti.W1p.value vt))
    (huPlus_grad : ⇑(TauCeti.W1p.gradient (uPlus : TauCeti.W1p volume
        (originBallOpen m (4 * C.δ) ⊓ halfSpaceOpen m) 2)) =ᵐ[volume.restrict
      (originBallOpen m C.δ ⊓ halfSpaceOpen m : Opens _)] ⇑(TauCeti.W1p.gradient vt)) :
    ∃ (W : TauCeti.W1p volume (originBallOpen m C.δ) 2)
      (G : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))) (KG : ℝ≥0),
      LipschitzOnWith KG G (Metric.ball 0 C.δ) ∧
      (∀ᵐ y ∂volume.restrict (originBallOpen m C.δ : Opens _),
        TauCeti.W1p.value W (coordZeroReflect m y) = -TauCeti.W1p.value W y) ∧
      (⇑(TauCeti.W1p.value W) =ᵐ[volume.restrict
        (originBallOpen m C.δ ⊓ halfSpaceOpen m : Opens _)] ⇑(TauCeti.W1p.value vt)) ∧
      (∀ φ : 𝓓(originBallOpen m C.δ, ℝ),
        TauCeti.PDE.energyFormH1
          (reflectMatrixCoeff (TauCeti.PDE.pullbackPrincipal C.Φ (fun _ ↦ 1))) 0 0
          W (TauCeti.W1p.ofTestFunctionₗ volume (originBallOpen m C.δ) 2 φ) =
          ∫ y in (originBallOpen m C.δ : Opens _),
            ⟪G y, ∇ (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) y⟫_ℝ) := by
  let a' := pullbackPrincipal C.Φ (fun _ ↦ 1)
  let f' : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun y ↦ |(fderiv ℝ C.Φ y).det| * f (C.Φ y)
  have hf'_cd : ContDiffOn ℝ 1 f' (Metric.ball 0 (2 * C.δ)) :=
    (C.contDiffOn_abs_det_fderiv.mono (Metric.ball_subset_ball (by linarith [C.hδ_pos]))).mul
      ((hf.contDiffOn (s := C.U)).comp (C.hΦ_cd.of_le (by norm_num) |>.mono
        (Metric.ball_subset_ball (by linarith [C.hδ_pos])))
        (C.hmaps_Φ.mono_left (Metric.ball_subset_ball (by linarith [C.hδ_pos]))))
  obtain ⟨W, hW_grad, hW_odd, hW_vt⟩ := exists_odd_reflection_w1p C.hδ_pos vt uPlus huPlus_val
  obtain ⟨KG, hG_lip, hG_div⟩ := exists_lipschitzOnWith_oddReflectPotential C.hδ_pos hf'_cd
  refine ⟨W, oddReflectPotential f', KG, hG_lip, hW_odd, hW_vt, fun φ ↦ ?_⟩
  obtain ⟨ψ0, hψ0_val, hψ0_grad⟩ := exists_odd_test_w1p0 φ
  have hgPhi0 : ⇑(W1p.gradient (W1p.ofTestFunctionₗ volume (originBallOpen m C.δ) 2 φ))
      =ᵐ[volume.restrict (originBallOpen m C.δ : Opens _)]
      ∇ (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) := by
    rw [W1p.gradient_ofTestFunctionₗ]; exact gradientTestFunctionLp_apply_ae (mu := volume) 2 φ
  have hsplit_lhs := odd_reflection_bilin_split C.hδ_pos a' hW_grad hgPhi0 huPlus_grad
    (integrableOn_reflect_bilin C W φ)
  have hfold := odd_reflection_lhs_rhs_fold C hvt_pde φ ψ0 hψ0_val hψ0_grad
  have hdiv := hG_div φ
  have hball_eq : ((originBallOpen m C.δ : Opens (EuclideanSpace ℝ (Fin (m + 1)))) :
      Set (EuclideanSpace ℝ (Fin (m + 1)))) = Metric.ball 0 C.δ :=
    Set.ext fun _ ↦ mem_originBallOpen
  rw [energyFormH1_zero_zero_eq_setIntegral, hsplit_lhs, hfold,
    ← oddReflectScalar_integral_split C.hδ_pos hf'_cd φ, hball_eq]
  exact hdiv.symm

private lemma holderOnWith_half_of_lipschitzOnWith {E F : Type*} [PseudoMetricSpace E]
    [PseudoMetricSpace F] {K : ℝ≥0} {f : E → F} {s : Set E} {D : ℝ} (_hD : 0 ≤ D)
    (hdiam : ∀ x ∈ s, ∀ y ∈ s, dist x y ≤ D) (hlip : LipschitzOnWith K f s) :
    HolderOnWith (K * (Real.sqrt D).toNNReal) (1 / 2 : ℝ≥0) f s := by
  intro x hx y hy
  have hle_sqrt : edist x y ^ ((1 / 2 : ℝ≥0) : ℝ) ≤ ((Real.sqrt D).toNNReal : ℝ≥0∞) := by
    rw [edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg (by positivity),
      show ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
    exact ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt (hdiam x hx y hy)) |>.trans (by simp)
  have hpow : edist x y =
      edist x y ^ ((1 / 2 : ℝ≥0) : ℝ) * edist x y ^ ((1 / 2 : ℝ≥0) : ℝ) := by
    rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num),
      show ((1 / 2 : ℝ≥0) : ℝ) + ((1 / 2 : ℝ≥0) : ℝ) = 1 by norm_num, ENNReal.rpow_one]
  calc edist (f x) (f y) ≤ (K : ℝ≥0∞) * edist x y := hlip hx hy
    _ = (K : ℝ≥0∞) * edist x y ^ ((1 / 2 : ℝ≥0) : ℝ) * edist x y ^ ((1 / 2 : ℝ≥0) : ℝ) := by
      conv_lhs => rw [hpow]
      rw [mul_assoc]
    _ ≤ (K : ℝ≥0∞) * ((Real.sqrt D).toNNReal : ℝ≥0∞) * edist x y ^ ((1 / 2 : ℝ≥0) : ℝ) := by
      gcongr
    _ = ((K * (Real.sqrt D).toNNReal : ℝ≥0) : ℝ≥0∞) * edist x y ^ ((1 / 2 : ℝ≥0) : ℝ) := by
      push_cast; ring

private lemma hasWeakFDerivOn_congr_deriv_ae {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] {μ : Measure E} {Ω : Opens E} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {u : E → F} {U U' : E → E →L[ℝ] F}
    (h : TauCeti.HasWeakFDerivOn μ Ω u U) (hU' : LocallyIntegrableOn U' (Ω : Set E) μ)
    (hae : U =ᵐ[μ.restrict (Ω : Set E)] U') : TauCeti.HasWeakFDerivOn μ Ω u U' := by
  rw [TauCeti.hasWeakFDerivOn_iff] at h ⊢; intro v; have hv := h v
  have hv' : LocallyIntegrableOn (fun x ↦ U' x v) (Ω : Set E) μ := fun x hx ↦
    let ⟨t, ht, hint⟩ := hU' x hx; ⟨t, ht, (ContinuousLinearMap.apply ℝ F v).integrable_comp hint⟩
  rw [TauCeti.hasWeakLineDerivOn_iff hv.locallyIntegrableOn hv']; intro φ hφ_cd hφ_cpt hφ_ts
  have h1 := (TauCeti.hasWeakLineDerivOn_iff hv.locallyIntegrableOn
    hv.locallyIntegrableOn_deriv).mp hv φ hφ_cd hφ_cpt hφ_ts
  have hint_eq : ∀ W : E → E →L[ℝ] F, ∫ x, φ x • W x v ∂μ = ∫ x in (Ω : Set E), φ x • W x v ∂μ :=
    fun W ↦ (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      rw [image_eq_zero_of_notMem_tsupport (fun hmx ↦ hx (hφ_ts hmx)), zero_smul]).symm
  rw [h1, hint_eq U, hint_eq U']
  exact congrArg Neg.neg (MeasureTheory.integral_congr_ae
    (hae.mono fun x hx ↦ by dsimp only; rw [hx]))

/-- Divergence-form interior Schauder regularity gives a `C^1` representative `wRep` of `W` on
`Metric.ball 0 (C.δ / 2)` vanishing on `{y 0 = 0}` with gradient represented by continuous `P`. -/
theorem C2BoundaryChart.exists_c1_odd_extension_on_ball {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} {x₀ : EuclideanSpace ℝ (Fin (m + 1))}
    (C : C2BoundaryChart m Ω x₀) {W : TauCeti.W1p volume (originBallOpen m C.δ) 2}
    {G : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))} {KG : ℝ≥0}
    (hG_lip : LipschitzOnWith KG G (Metric.ball 0 C.δ))
    (hW_odd : ∀ᵐ y ∂volume.restrict (originBallOpen m C.δ : Opens _),
      TauCeti.W1p.value W (coordZeroReflect m y) = -TauCeti.W1p.value W y)
    (hW_pde : ∀ φ : 𝓓(originBallOpen m C.δ, ℝ),
      TauCeti.PDE.energyFormH1
        (reflectMatrixCoeff (TauCeti.PDE.pullbackPrincipal C.Φ (fun _ ↦ 1))) 0 0
        W (TauCeti.W1p.ofTestFunctionₗ volume (originBallOpen m C.δ) 2 φ) =
        ∫ y in (originBallOpen m C.δ : Opens _),
          ⟪G y, ∇ (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) y⟫_ℝ) :
    ∃ (wRep : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)
      (P : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))),
      ContDiffOn ℝ 1 wRep (Metric.ball 0 (C.δ / 2)) ∧
      (⇑(TauCeti.W1p.value W) =ᵐ[volume.restrict (Metric.ball 0 (C.δ / 2))] wRep) ∧
      (∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (C.δ / 2),
        HasFDerivAt wRep (innerSL ℝ (P y)) y) ∧
      ContinuousOn P (Metric.ball 0 (C.δ / 2)) ∧
      (∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (C.δ / 2),
        y 0 = 0 → wRep y = 0) := by
  let E := EuclideanSpace ℝ (Fin (m + 1))
  let a' := pullbackPrincipal C.Φ (fun _ ↦ 1)
  let S : Set E := Metric.ball 0 (C.δ / 2)
  let R : ℝ := C.δ / 4
  have hR_pos : 0 < R := by dsimp only [R]; linarith [C.hδ_pos]
  have hthick_sub_ball : Metric.thickening R S ⊆ Metric.ball 0 C.δ := fun y hy ↦ by
    rw [Metric.mem_thickening_iff] at hy; obtain ⟨z, hz, hyz⟩ := hy
    rw [Metric.mem_ball, dist_zero_right] at hz ⊢
    calc ‖y‖ = ‖(y - z) + z‖ := by abel_nf
      _ ≤ ‖y - z‖ + ‖z‖ := norm_add_le _ _
      _ < R + C.δ / 2 := add_lt_add (by simpa [dist_eq_norm] using hyz) hz
      _ < C.δ := by dsimp only [R]; linarith [C.hδ_pos]
  have hthick_sub : Metric.thickening R S ⊆ ((originBallOpen m C.δ : Opens E) : Set E) :=
    fun _ hy ↦ by rw [SetLike.mem_coe, mem_originBallOpen]; exact hthick_sub_ball hy
  have hEll := uniformlyEllipticOn_reflectMatrixCoeff (m := m) (S := Metric.ball (0 : E) (4 * C.δ))
    (fun y hy ↦ by simpa [Metric.mem_ball, dist_zero_right] using hy)
    C.uniformlyEllipticOn_pullbackPrincipal
  have hEll_S : UniformlyEllipticOn S (reflectMatrixCoeff a')
      (C.cΦ * 1 / C.LΦ ^ 2) (C.LΦ ^ Fintype.card (Fin (m + 1)) * C.LΨ ^ 2 * 1) :=
    UniformlyEllipticOn.of_bounds hEll.pos hEll.le
      (fun y hy ξ ↦ hEll.lower_bound (Metric.ball_subset_ball (by linarith [C.hδ_pos]) hy) ξ)
      (fun y hy η ξ ↦ hEll.upper_bound (Metric.ball_subset_ball (by linarith [C.hδ_pos]) hy) η ξ)
  obtain ⟨Ka, hKa_lip⟩ := C.lipschitzOnWith_matrixBilinearForm_pullbackPrincipal
  have hKa_refl : LipschitzOnWith Ka (fun y ↦ matrixBilinearForm (reflectMatrixCoeff a' y))
      (Metric.ball 0 (2 * C.δ)) :=
    lipschitzOnWith_reflectMatrixCoeff hKa_lip
      (fun y hy hy0 ↦ C.hblk y (Metric.ball_subset_ball (by linarith [C.hδ_pos]) hy) hy0)
  have hdiam : ∀ x ∈ Metric.thickening R S, ∀ y ∈ Metric.thickening R S, dist x y ≤ 2 * C.δ :=
    fun x hx y hy ↦ by
      have hx' : ‖x‖ < C.δ := by
        simpa [Metric.mem_ball, dist_zero_right] using hthick_sub_ball hx
      have hy' : ‖y‖ < C.δ := by
        simpa [Metric.mem_ball, dist_zero_right] using hthick_sub_ball hy
      calc dist x y ≤ dist x 0 + dist 0 y := dist_triangle x 0 y
        _ = ‖x‖ + ‖y‖ := by simp [dist_zero_right, dist_zero_left]
        _ ≤ 2 * C.δ := by linarith
  have hA_hol := holderOnWith_half_of_lipschitzOnWith (by linarith [C.hδ_pos]) hdiam
    (hKa_refl.mono (hthick_sub_ball.trans (Metric.ball_subset_ball (by linarith [C.hδ_pos]))))
  have hG_hol := holderOnWith_half_of_lipschitzOnWith (by linarith [C.hδ_pos]) hdiam
    (hG_lip.mono hthick_sub_ball)
  let M : ℝ := ↑(Ka * (Real.sqrt (2 * C.δ)).toNNReal) * R ^ ((1 / 2 : ℝ≥0) : ℝ)
  obtain ⟨_, _, hSchauder⟩ :=
    exists_holderOnWith_preciseRepresentative_gradient_of_holderOnWith_matrixBilinearForm
      (n := m) (α := 1 / 2) (by norm_num) (by norm_num) (lam := C.cΦ * 1 / C.LΦ ^ 2)
      (Lam := C.LΦ ^ Fintype.card (Fin (m + 1)) * C.LΨ ^ 2 * 1) (M := M)
  have hP_hol := hSchauder hEll_S hA_hol hG_hol le_rfl hW_pde hR_pos hthick_sub
  let P := TauCeti.MeasureTheory.preciseRepresentative volume (⇑(W1p.gradient W))
  have hP_cont : ContinuousOn P S := hP_hol.continuousOn (by norm_num)
  let Bhalf : Opens E := originBallOpen m (C.δ / 2)
  have hBhalf_eq : (Bhalf : Set E) = S := Set.ext fun _ ↦ mem_originBallOpen
  have hBhalf_le : Bhalf ≤ originBallOpen m C.δ := fun y hy ↦ by
    have hy' : y ∈ Metric.ball 0 (C.δ / 2) := by
      dsimp only [Bhalf] at hy; rwa [mem_originBallOpen] at hy
    change y ∈ originBallOpen m C.δ; rw [mem_originBallOpen]
    exact Metric.ball_subset_ball (by linarith [C.hδ_pos]) hy'
  have hvol : volume ((originBallOpen m C.δ : Opens E) : Set E) < ⊤ := by
    rw [show ((originBallOpen m C.δ : Opens E) : Set E) = Metric.ball 0 C.δ from
      Set.ext fun _ ↦ mem_originBallOpen]
    exact MeasureTheory.measure_ball_lt_top
  have : IsFiniteMeasure (volume.restrict (originBallOpen m C.δ : Opens E)) :=
    ⟨by simpa using hvol⟩
  have hgrad_loc : LocallyIntegrableOn (⇑(W1p.gradient W)) S volume := fun _ _ ↦
    ⟨S, self_mem_nhdsWithin, IntegrableOn.mono_set
      ((Lp.memLp (W1p.gradient W)).integrable one_le_two)
      (by rw [← hBhalf_eq]; exact SetLike.coe_subset_coe.mpr hBhalf_le)⟩
  have hP_ae :=
    TauCeti.MeasureTheory.ae_eq_restrict_preciseRepresentative Metric.isOpen_ball hgrad_loc
  have hP_clm_cont : ContinuousOn (fun y ↦ innerSL ℝ (P y)) (Bhalf : Opens _) :=
    (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).continuous.comp_continuousOn
      (by rw [hBhalf_eq]; exact hP_cont)
  have hwk := hasWeakFDerivOn_congr_deriv_ae ((W1p.hasWeakFDerivOn W).mono hBhalf_le)
    (hP_clm_cont.locallyIntegrableOn Bhalf.isOpen.measurableSet)
    (by rw [hBhalf_eq]; exact hP_ae.mono fun y hy ↦ by dsimp only; rw [hy])
  obtain ⟨wRep, hwRep_cd, hwRep_ae, hwRep_fd⟩ := hwk.exists_contDiffOn_one_ae_eq hP_clm_cont
  rw [hBhalf_eq] at hwRep_cd hwRep_ae
  have hS_refl_qmp : QuasiMeasurePreserving (coordZeroReflect m) (volume.restrict S)
      (volume.restrict S) := by
    have hq := quasiMeasurePreserving_linearIsometryEquiv_opens (coordZeroReflect m)
      (W := Bhalf) (T := Bhalf) fun y hy ↦ by
        dsimp only [Bhalf] at hy ⊢; rw [SetLike.mem_coe, mem_originBallOpen] at hy ⊢
        simpa [Metric.mem_ball, dist_zero_right, LinearIsometryEquiv.norm_map] using hy
    rwa [hBhalf_eq] at hq
  have hwRep_odd_ae : (fun y ↦ wRep (coordZeroReflect m y)) =ᵐ[volume.restrict S]
      (fun y ↦ -wRep y) := by
    filter_upwards [hwRep_ae, hS_refl_qmp.ae hwRep_ae, ae_restrict_of_ae_restrict_of_subset
      (by rw [← hBhalf_eq]; exact SetLike.coe_subset_coe.mpr hBhalf_le) hW_odd] with y h1 h2 h3
    rw [← h2, h3, h1]
  have hwRep_odd : ∀ y ∈ S, wRep (coordZeroReflect m y) = -wRep y := fun y hy ↦ by
    by_contra hne
    have hU_pos := (((hwRep_cd.continuousOn.comp (coordZeroReflect m).continuous.continuousOn
      fun z hz ↦ by simpa [S, Metric.mem_ball, dist_zero_right] using hz).add
      hwRep_cd.continuousOn).isOpen_inter_preimage Metric.isOpen_ball
      (isOpen_ne (x := (0 : ℝ)))).measure_pos volume
      ⟨y, hy, fun h ↦ hne (eq_neg_of_add_eq_zero_left h)⟩
    have hae_sum : ∀ᵐ z ∂volume.restrict S, wRep (coordZeroReflect m z) + wRep z = 0 :=
      hwRep_odd_ae.mono fun z hz ↦ by linarith
    rw [ae_restrict_iff' Metric.isOpen_ball.measurableSet] at hae_sum
    exact hU_pos.ne' (measure_mono_null (fun z hz ↦ by
      simp only [Set.mem_ofPred_eq, not_imp]; exact hz) (ae_iff.mp hae_sum))
  refine ⟨wRep, P, hwRep_cd, hwRep_ae,
    fun y hy ↦ hwRep_fd y (by dsimp only [Bhalf]; rwa [mem_originBallOpen]),
    hP_cont, fun y hy hy0 ↦ ?_⟩
  have hneg := hwRep_odd y hy
  rw [show coordZeroReflect m y = y by
    ext i; exact Fin.cases (by simp [hy0]) (fun j ↦ by simp) i] at hneg
  linarith

private lemma eqOn_of_continuousOn_of_ae_eq {m : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hU : IsOpen U)
    {f g : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} (hf : ContinuousOn f U) (hg : ContinuousOn g U)
    (hae : f =ᵐ[volume.restrict U] g) : Set.EqOn f g U := fun y hy ↦ by
  by_contra hne
  have hV_pos := ((hf.sub hg).isOpen_inter_preimage hU isOpen_ne).measure_pos volume
    ⟨y, hy, sub_ne_zero.mpr hne⟩
  have hae_sub : ∀ᵐ z ∂volume.restrict U, f z - g z = 0 := hae.mono fun z hz ↦ sub_eq_zero.mpr hz
  rw [ae_restrict_iff' hU.measurableSet] at hae_sub
  exact hV_pos.ne' (measure_mono_null (fun z hz ↦ by
    simp only [Set.mem_ofPred_eq, not_imp]; exact hz) (ae_iff.mp hae_sub))

/-- Local continuous extension of a `C¹` representative `vh` of a weak `W^{1,2}_0(Ω)` solution
`v` and its gradient `∇ vh` across a frontier point `x₀ ∈ frontier Ω` covered by `C`. -/
theorem C2BoundaryChart.exists_local_continuous_extension_at_frontier {m : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin (m + 1)))} {x₀ : EuclideanSpace ℝ (Fin (m + 1))}
    (C : C2BoundaryChart m (Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))) x₀)
    {f : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} (hf : ContDiff ℝ 1 f)
    {v : TauCeti.W1p0 volume Ω 2}
    (hv : ∀ w : TauCeti.W1p0 volume Ω 2,
      TauCeti.PDE.energyFormH1 (fun _ ↦ 1) 0 0
        (v : TauCeti.W1p volume Ω 2) (w : TauCeti.W1p volume Ω 2) =
        ∫ x in (Ω : Set _), f x * TauCeti.W1p.value (w : TauCeti.W1p volume Ω 2) x)
    {vh : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} (hvh_cd : ContDiffOn ℝ 1 vh (Ω : Set _))
    (hvh_ae : ⇑(TauCeti.W1p.value (v : TauCeti.W1p volume Ω 2)) =ᵐ[volume.restrict (Ω : Set _)]
      vh) :
    ∃ (V : Opens (EuclideanSpace ℝ (Fin (m + 1))))
      (v_ext : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)
      (W_ext : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))),
      x₀ ∈ (V : Set _) ∧ ContinuousOn v_ext V ∧ ContinuousOn W_ext V ∧
      Set.EqOn vh v_ext ((Ω : Set _) ∩ V) ∧ Set.EqOn (∇ vh) W_ext ((Ω : Set _) ∩ V) ∧
      ∀ x ∈ frontier (Ω : Set _) ∩ V, v_ext x = 0 := by
  obtain ⟨vt, uPlus, hvt_pde, hu_val, hu_grad, hvt_ae⟩ :=
    C.exists_localized_pullback hf.continuous hv
  obtain ⟨W, G, KG, hG_lip, hW_odd, hW_vt, hW_pde⟩ :=
    C.exists_odd_reflection_weak_pde hf hvt_pde hu_val hu_grad
  obtain ⟨wRep, P, hwRep_cd, hwRep_ae, hwRep_fd, hP_cont, hwRep_zero⟩ :=
    C.exists_c1_odd_extension_on_ball hG_lip hW_odd hW_pde
  let V : Opens (EuclideanSpace ℝ (Fin (m + 1))) :=
    ⟨(C.U : Set _) ∩ C.Ψ ⁻¹' Metric.ball 0 (C.δ / 2),
      C.hΨ_cd.continuousOn.isOpen_inter_preimage C.U.isOpen Metric.isOpen_ball⟩
  let v_ext : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun x ↦ wRep (C.Ψ x)
  let W_ext : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)) :=
    fun x ↦ (fderiv ℝ C.Ψ x).adjoint (P (C.Ψ x))
  have hx₀V : x₀ ∈ (V : Set _) := ⟨C.hx₀_U, by
    rw [Set.mem_preimage, show C.Ψ x₀ = 0 by
      simpa [C.hΦ0] using C.hleft (Metric.mem_ball_self (by linarith [C.hδ_pos]))]
    exact Metric.mem_ball_self (by linarith [C.hδ_pos])⟩
  have hv_ext_cont : ContinuousOn v_ext V :=
    hwRep_cd.continuousOn.comp (C.hΨ_cd.continuousOn.mono Set.inter_subset_left) (fun _ hx ↦ hx.2)
  have hW_ext_cont : ContinuousOn W_ext V :=
    (ContinuousLinearMap.adjoint.continuous.comp_continuousOn
      ((C.hΨ_cd.continuousOn_fderiv_of_isOpen C.U.isOpen (by norm_num)).mono
        Set.inter_subset_left)).clm_apply
      (hP_cont.comp (C.hΨ_cd.continuousOn.mono Set.inter_subset_left) (fun _ hx ↦ hx.2))
  let Bhalfp : Opens (EuclideanSpace ℝ (Fin (m + 1))) :=
    originBallOpen m (C.δ / 2) ⊓ halfSpaceOpen m
  have hBhalfp_sub_ball : (Bhalfp : Set (EuclideanSpace ℝ (Fin (m + 1)))) ⊆
      Metric.ball 0 (C.δ / 2) := fun y hy ↦ by
    rw [SetLike.mem_coe, Opens.mem_inf, mem_originBallOpen] at hy; exact hy.1
  have hBhalfp_sub_B4p : Bhalfp ≤ (originBallOpen m (4 * C.δ) ⊓ halfSpaceOpen m) := fun y hy ↦ by
    rw [Opens.mem_inf, mem_originBallOpen, mem_halfSpaceOpen] at hy ⊢
    exact ⟨Metric.ball_subset_ball (by linarith [C.hδ_pos]) hy.1, hy.2⟩
  have hBhalfp_sub_B1p : Bhalfp ≤ (originBallOpen m C.δ ⊓ halfSpaceOpen m) := fun _ hy ↦ by
    rw [Opens.mem_inf, mem_originBallOpen, mem_halfSpaceOpen] at hy ⊢
    exact ⟨Metric.ball_subset_ball (by linarith [C.hδ_pos]) hy.1, hy.2⟩
  obtain ⟨hB4p_sub, hΦ_maps, _⟩ := C.pullback_halfBall_mapsTo (Ω := Ω)
  have hqmp_Φ := quasiMeasurePreserving_of_abs_det_fderiv_ge
    (W := originBallOpen m (4 * C.δ) ⊓ halfSpaceOpen m) (T := Ω ⊓ C.U)
    ((C.hΦ_cd.differentiableOn (by norm_num)).mono hB4p_sub) (C.hleft.injOn.mono hB4p_sub)
    hΦ_maps C.hcΦ_pos (fun y hy ↦ C.hdetΦ y (hB4p_sub hy))
  have hvh_vt_ae : (fun y ↦ vh (C.Φ y)) =ᵐ[volume.restrict (Bhalfp : Opens _)] wRep := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hBhalfp_sub_B4p (hqmp_Φ.ae
      (ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.mpr (inf_le_left :
        Ω ⊓ C.U ≤ Ω)) hvh_ae)), ae_restrict_of_ae_restrict_of_subset hBhalfp_sub_B4p hvt_ae,
      ae_restrict_of_ae_restrict_of_subset hBhalfp_sub_B1p hW_vt,
      ae_restrict_of_ae_restrict_of_subset hBhalfp_sub_ball hwRep_ae] with y a1 a2 a3 a4
    exact a1.symm.trans (a2.symm.trans (a3.symm.trans a4))
  have heq_half := eqOn_of_continuousOn_of_ae_eq Bhalfp.isOpen (hvh_cd.continuousOn.comp
    (C.hΦ_cd.continuousOn.mono (hBhalfp_sub_ball.trans (Metric.ball_subset_ball
      (by linarith [C.hδ_pos])))) (fun y hy ↦ (hΦ_maps (hBhalfp_sub_B4p hy)).1))
    (hwRep_cd.continuousOn.mono hBhalfp_sub_ball) hvh_vt_ae
  have heq_val : Set.EqOn vh v_ext ((Ω : Set _) ∩ V) := fun x ⟨hxΩ, hxU, hxΨ⟩ ↦ by
    have h1 := heq_half (show C.Ψ x ∈ (Bhalfp : Opens _) by
      dsimp only [Bhalfp]; rw [Opens.mem_inf, mem_originBallOpen, mem_halfSpaceOpen]
      refine ⟨hxΨ, ?_⟩
      rw [← C.hopen_iff (C.Ψ x) (Metric.ball_subset_ball (by linarith [C.hδ_pos]) hxΨ),
        C.hright hxU]; exact hxΩ)
    dsimp only [Function.comp_def] at h1; dsimp only [v_ext] at *; rwa [C.hright hxU] at h1
  refine ⟨V, v_ext, W_ext, hx₀V, hv_ext_cont, hW_ext_cont, heq_val, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have hvh_fd : HasFDerivAt vh (innerSL ℝ (∇ vh x)) x := by
      have hfd := ((hvh_cd.differentiableOn one_ne_zero).differentiableAt
        (Ω.isOpen.mem_nhds hx.1)).hasFDerivAt
      rwa [show fderiv ℝ vh x = innerSL ℝ (∇ vh x) from by ext ξ; simp [gradient]] at hfd
    have hclm_eq := (hvh_fd.congr_of_eventuallyEq (Filter.eventually_of_mem
      ((Ω.isOpen.inter V.isOpen).mem_nhds hx) fun z hz ↦ (heq_val hz).symm)).unique
      ((hwRep_fd (C.Ψ x) hx.2.2).comp x ((C.hΨ_cd.differentiableOn (by norm_num)).differentiableAt
        (C.U.isOpen.mem_nhds hx.2.1)).hasFDerivAt)
    apply ext_inner_right ℝ; intro ξ
    simpa [W_ext, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left] using
      congrArg (fun L : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ ↦ L ξ) hclm_eq
  · exact hwRep_zero (C.Ψ x) hx.2.2 (by
      rw [← C.hbdry_iff (C.Ψ x) (Metric.ball_subset_ball (by linarith [C.hδ_pos]) hx.2.2),
        C.hright hx.2.1]; exact hx.1)

/-- Global continuous extension on `closure Ω` obtained by `limUnder (𝓝[Ω] x) f` from local
continuous extensions at every frontier point. -/
theorem continuousOn_limUnder_of_local_extensions {X E : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E] {Ω : Set X} (hΩ : IsOpen Ω) {f : X → E} (hf_cont : ContinuousOn f Ω)
    (hloc : ∀ x₀ ∈ frontier Ω, ∃ (V : Opens X) (g : X → E),
      x₀ ∈ (V : Set X) ∧ ContinuousOn g V ∧ Set.EqOn f g (Ω ∩ V)) :
    let F : X → E := fun x ↦ limUnder (𝓝[Ω] x) f
    ContinuousOn F (closure Ω) ∧ Set.EqOn F f Ω ∧
      ∀ {x₀ : X} {V : Opens X} {g : X → E},
        x₀ ∈ frontier Ω → x₀ ∈ (V : Set X) → ContinuousOn g V → Set.EqOn f g (Ω ∩ V) →
          F x₀ = g x₀ := by
  intro F
  have hF_eq_f : Set.EqOn F f Ω := fun x hx ↦ by
    dsimp only [F]; rw [hΩ.nhdsWithin_eq hx]
    exact (hf_cont.continuousAt (hΩ.mem_nhds hx)).tendsto.limUnder_eq
  have hF_local : ∀ {x₀ : X} {V : Opens X} {g : X → E},
      x₀ ∈ frontier Ω → x₀ ∈ (V : Set X) → ContinuousOn g V → Set.EqOn f g (Ω ∩ V) →
        Set.EqOn F g (closure Ω ∩ V) := by
    intro x₀ V g _ _ hg_cont hfg x ⟨hx_cl, hxV⟩
    have : (𝓝[Ω] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hx_cl
    have hfg_ev : f =ᶠ[𝓝[Ω] x] g := by
      change ∀ᶠ z in 𝓝[Ω] x, f z = g z; rw [eventually_nhdsWithin_iff]
      filter_upwards [V.isOpen.mem_nhds hxV] with z hzV hzΩ; exact hfg ⟨hzΩ, hzV⟩
    exact (((hg_cont.continuousAt (V.isOpen.mem_nhds hxV)).tendsto.mono_left
      nhdsWithin_le_nhds).congr' hfg_ev.symm).limUnder_eq
  refine ⟨fun x hx ↦ ?_, hF_eq_f, fun hx₀ hxV hg hfg ↦ ?_⟩
  · by_cases hxΩ : x ∈ Ω
    · refine ((hf_cont.continuousAt (hΩ.mem_nhds hxΩ)).continuousWithinAt).congr_of_eventuallyEq
        ?_ (hF_eq_f hxΩ)
      filter_upwards [nhdsWithin_le_nhds (hΩ.mem_nhds hxΩ)] with z hz; exact hF_eq_f hz
    · have hx_fr : x ∈ frontier Ω := ⟨hx, by rwa [hΩ.interior_eq]⟩
      obtain ⟨V, g, hxV, hg_cont, hfg⟩ := hloc x hx_fr
      have hFg := hF_local hx_fr hxV hg_cont hfg
      refine ((hg_cont.continuousAt
        (V.isOpen.mem_nhds hxV)).continuousWithinAt).congr_of_eventuallyEq ?_ (hFg ⟨hx, hxV⟩)
      change ∀ᶠ z in 𝓝[closure Ω] x, F z = g z; rw [eventually_nhdsWithin_iff]
      filter_upwards [V.isOpen.mem_nhds hxV] with z hzV hz_cl; exact hFg ⟨hz_cl, hzV⟩
  · exact hF_local hx₀ hxV hg hfg ⟨frontier_subset_closure hx₀, hxV⟩

private lemma testFun_eq_zero_of_notMem {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Opens E} (φ : 𝓓(Ω, ℝ)) {x : E} (hx : x ∉ tsupport (φ : E → ℝ)) :
    (φ : E → ℝ) =ᶠ[𝓝 x] 0 :=
  Filter.eventuallyEq_of_mem ((isClosed_tsupport _).isOpen_compl.mem_nhds hx)
    fun _ hy ↦ image_eq_zero_of_notMem_tsupport hy

private lemma integral_laplacian_mul_coord {m : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin (m + 1)))}
    {g : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} (hg : ContDiff ℝ 2 g) (φ : 𝓓(Ω, ℝ))
    (i : Fin (m + 1)) :
    let b := EuclideanSpace.basisFun (Fin (m + 1)) ℝ
    ∫ x, fderiv ℝ (fun y ↦ fderiv ℝ (φ : _ → ℝ) y (b i)) x (b i) * g x =
      ∫ x in (Ω : Set _), fderiv ℝ (fun y ↦ fderiv ℝ g y (b i)) x (b i) * (φ : _ → ℝ) x := by
  intro b
  let φi : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun y ↦ lineDeriv ℝ (φ : _ → ℝ) y (b i)
  have hφi_eq : φi = fun y ↦ fderiv ℝ (φ : _ → ℝ) y (b i) :=
    funext fun y ↦ (φ.contDiff.differentiable (by simp) y).lineDeriv_eq_fderiv
  have hφi_cd : ContDiff ℝ ∞ φi := by
    rw [hφi_eq]; exact (φ.contDiff.fderiv_right (by simp)).clm_apply contDiff_const
  have hφi_zero : ∀ x ∉ tsupport (φ : _ → ℝ), φi =ᶠ[𝓝 x] 0 := fun x hx ↦
    ((testFun_eq_zero_of_notMem φ hx).fderiv (𝕜 := ℝ)).mono fun y hy ↦ by
      dsimp only [φi]; rw [(φ.contDiff.differentiable (by simp) y).lineDeriv_eq_fderiv, hy]; simp
  have hφi_ts : tsupport φi ⊆ (Ω : Set _) := (closure_minimal (fun x hx ↦ by
    by_contra hxn; exact hx ((hφi_zero x hxn).eq_of_nhds)) (isClosed_tsupport _)).trans
    φ.tsupport_subset
  have hφi_cpt : HasCompactSupport φi :=
    HasCompactSupport.of_support_subset_isCompact φ.hasCompactSupport fun x hx ↦ by
      by_contra hxn; exact hx ((hφi_zero x hxn).eq_of_nhds)
  have hwl1 := (TauCeti.hasWeakFDerivOn_iff.mp (TauCeti.hasWeakFDerivOn_gradient_of_contDiffOn
    (μ := volume) (Ω := Ω) (hg.of_le one_le_two).contDiffOn)) (b i)
  have hwl1_eq := (TauCeti.hasWeakLineDerivOn_iff hwl1.locallyIntegrableOn
    hwl1.locallyIntegrableOn_deriv).mp hwl1 φi hφi_cd hφi_cpt hφi_ts
  have hgi_cd : ContDiff ℝ 1 (fun y ↦ fderiv ℝ g y (b i)) :=
    (hg.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).clm_apply contDiff_const
  have hwl2 := (TauCeti.hasWeakFDerivOn_iff.mp (TauCeti.hasWeakFDerivOn_gradient_of_contDiffOn
    (μ := volume) (Ω := Ω) hgi_cd.contDiffOn)) (b i)
  have hwl2_eq := (TauCeti.hasWeakLineDerivOn_iff hwl2.locallyIntegrableOn
    hwl2.locallyIntegrableOn_deriv).mp hwl2 (φ : _ → ℝ) φ.contDiff φ.hasCompactSupport
    φ.tsupport_subset
  have h_lhs : ∫ x, fderiv ℝ φi x (b i) * g x = ∫ x, lineDeriv ℝ φi x (b i) • g x :=
    integral_congr_ae (ae_of_all _ fun x ↦ by
      dsimp only; rw [smul_eq_mul, (hφi_cd.differentiable (by simp) x).lineDeriv_eq_fderiv])
  have h_mid : ∫ x, φi x • innerSL ℝ (∇ g x) (b i) =
      ∫ x, lineDeriv ℝ (φ : _ → ℝ) x (b i) • fderiv ℝ g x (b i) :=
    integral_congr_ae (ae_of_all _ fun x ↦ by
      dsimp only; rw [smul_eq_mul, smul_eq_mul]; congr 1; simp [gradient])
  have h_rhs : ∫ x, (φ : _ → ℝ) x • innerSL ℝ (∇ (fun y ↦ fderiv ℝ g y (b i)) x) (b i) =
      ∫ x in (Ω : Set _), fderiv ℝ (fun y ↦ fderiv ℝ g y (b i)) x (b i) * (φ : _ → ℝ) x := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero]
    · refine setIntegral_congr_fun Ω.isOpen.measurableSet fun x _ ↦ ?_
      rw [smul_eq_mul, mul_comm]; congr 1; simp [gradient]
    · intro x hx; simp [image_eq_zero_of_notMem_tsupport (fun hmx ↦ hx (φ.tsupport_subset hmx))]
  rw [← hφi_eq, h_lhs, hwl1_eq, h_mid, hwl2_eq, neg_neg, h_rhs]

private lemma continuous_sum_finset {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma integral_sum_finset {E ι : Type*} [MeasurableSpace E] (μ : Measure E)
    (s : Finset ι) (f : ι → E → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  have hint : ∀ t : Finset ι, (∀ j ∈ t, Integrable (f j) μ) →
      Integrable (fun x ↦ ∑ j ∈ t, f j x) μ := fun t ht ↦ by
    induction t using Finset.induction_on with
    | empty => simp
    | @insert a t ha iht =>
      simp only [Finset.sum_insert ha]
      exact (ht a (Finset.mem_insert_self a t)).add
        (iht fun b hb ↦ ht b (Finset.mem_insert_of_mem hb))
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (integral_add (hf i (Finset.mem_insert_self i s))
      (hint s fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))).trans
      (congrArg _ (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)))

private lemma integral_laplacian_mul_contDiff_two {m : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin (m + 1)))}
    {g : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} (hg : ContDiff ℝ 2 g) (φ : 𝓓(Ω, ℝ)) :
    ∫ x, Δ (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x * g x =
      ∫ x in (Ω : Set _), Δ g x * (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x := by
  let b := EuclideanSpace.basisFun (Fin (m + 1)) ℝ
  have hφ3 : ContDiff ℝ 3 (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) := φ.contDiff.of_le (by simp)
  have hΔφ : Δ (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) =
      fun x ↦ ∑ i, fderiv ℝ (fun y ↦ fderiv ℝ (φ : _ → ℝ) y (b i)) x (b i) := funext fun x ↦
    TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b
      ((hφ3.fderiv_right (by norm_num : (2 : WithTop ℕ∞) + 1 ≤ 3)).differentiable (by norm_num) x)
  have hΔg : Δ g = fun x ↦ ∑ i, fderiv ℝ (fun y ↦ fderiv ℝ g y (b i)) x (b i) := funext fun x ↦
    TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b
      ((hg.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiable (by norm_num) x)
  have hintL : ∀ i : Fin (m + 1), Integrable (fun x ↦
      fderiv ℝ (fun y ↦ fderiv ℝ (φ : _ → ℝ) y (b i)) x (b i) * g x) := fun i ↦ by
    let ψ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ :=
      fun x ↦ fderiv ℝ (fun y ↦ fderiv ℝ (φ : _ → ℝ) y (b i)) x (b i)
    have hψ_cont : Continuous ψ := (((hφ3.fderiv_right
      (by norm_num : (2 : WithTop ℕ∞) + 1 ≤ 3)).clm_apply contDiff_const).fderiv_right
      (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).continuous.clm_apply continuous_const
    obtain ⟨M, hM⟩ := φ.hasCompactSupport.exists_bound_of_continuousOn hψ_cont.continuousOn
    refine (integrableOn_iff_integrable_of_support_subset fun x hx ↦ ?_).mp
      ((ContinuousOn.integrableOn_compact φ.hasCompactSupport.isCompact
        hg.continuous.continuousOn).bdd_mul hψ_cont.aestronglyMeasurable
        (ae_restrict_of_forall_mem (isClosed_tsupport _).measurableSet fun x hx ↦ hM x hx))
    by_contra hx_not
    have hfd0 : (fun y ↦ fderiv ℝ (φ : _ → ℝ) y (b i)) =ᶠ[𝓝 x] 0 :=
      ((testFun_eq_zero_of_notMem φ hx_not).fderiv (𝕜 := ℝ)).mono fun y hy ↦ by simp [hy]
    exact hx (by simp [hfd0.fderiv_eq])
  have hintR : ∀ i : Fin (m + 1), IntegrableOn (fun x ↦
      fderiv ℝ (fun y ↦ fderiv ℝ g y (b i)) x (b i) * (φ : _ → ℝ) x) (Ω : Set _) volume :=
    fun i ↦ by
      have hgi_cd : ContDiff ℝ 1 (fun y ↦ fderiv ℝ g y (b i)) :=
        (hg.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).clm_apply contDiff_const
      have hcd0 : Continuous
          (fun x ↦ fderiv ℝ (fun y ↦ fderiv ℝ g y (b i)) x (b i) * (φ : _ → ℝ) x) :=
        ((hgi_cd.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul
          φ.contDiff.continuous
      exact ((integrableOn_iff_integrable_of_support_subset (μ := volume)
        (fun x hx ↦ subset_tsupport _ fun h ↦ hx (by
          change fderiv ℝ (fun y ↦ fderiv ℝ g y (b i)) x (b i) * (φ : _ → ℝ) x = 0
          rw [h, mul_zero]))).mp
        (ContinuousOn.integrableOn_compact φ.hasCompactSupport.isCompact
          hcd0.continuousOn)).integrableOn
  rw [hΔφ, hΔg]; simp_rw [Finset.sum_mul]
  rw [integral_sum_finset volume Finset.univ _ fun i _ ↦ hintL i,
    integral_sum_finset (volume.restrict (Ω : Set _)) Finset.univ
      (fun i x ↦ fderiv ℝ (fun y ↦ fderiv ℝ g y (b i)) x (b i) * (φ : _ → ℝ) x) fun i _ ↦ hintR i]
  exact Finset.sum_congr rfl fun i _ ↦ integral_laplacian_mul_coord hg φ i

private lemma integrable_laplacian_smul_of_loc {m : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin (m + 1)))) (φ : 𝓓(Ω, ℝ))
    {h : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} (hh_loc : LocallyIntegrableOn h (Ω : Set _) volume) :
    Integrable (fun x ↦ Δ (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x • h x) := by
  let b := EuclideanSpace.basisFun (Fin (m + 1)) ℝ
  have hφ3 : ContDiff ℝ 3 (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) := φ.contDiff.of_le (by simp)
  have hΔφ_cd : Continuous (Δ (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)) := by
    rw [show Δ (φ : _ → ℝ) = fun x ↦ ∑ i, fderiv ℝ (fun y ↦ fderiv ℝ (φ : _ → ℝ) y (b i)) x (b i)
      from funext fun x ↦ TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b
        ((hφ3.fderiv_right (by norm_num : (2 : WithTop ℕ∞) + 1 ≤ 3)).differentiable
          (by norm_num) x)]
    exact continuous_sum_finset Finset.univ _ fun i _ ↦ (((hφ3.fderiv_right
      (by norm_num : (2 : WithTop ℕ∞) + 1 ≤ 3)).clm_apply contDiff_const).fderiv_right
      (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).continuous.clm_apply continuous_const
  obtain ⟨M, hM⟩ := φ.hasCompactSupport.exists_bound_of_continuousOn hΔφ_cd.continuousOn
  refine (integrableOn_iff_integrable_of_support_subset (f := fun x ↦
    Δ (φ : _ → ℝ) x • h x) (s := tsupport (φ : _ → ℝ)) fun x hx ↦ ?_).mp
    (((hh_loc.mono_set φ.tsupport_subset).integrableOn_isCompact
      φ.hasCompactSupport.isCompact).bdd_mul hΔφ_cd.aestronglyMeasurable
      (ae_restrict_of_forall_mem (isClosed_tsupport _).measurableSet fun x hx ↦ hM x hx))
  by_contra hx_not
  have hlap0 : Δ (φ : _ → ℝ) x = 0 := by
    rw [TauCeti.laplacian_eq_traceL,
      ((testFun_eq_zero_of_notMem φ hx_not).fderiv (𝕜 := ℝ)).fderiv_eq]; simp
  exact hx (by simp [hlap0])

private lemma weaklyHarmonicOn_add_lhs {m : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin (m + 1))))
    (v : TauCeti.W1p volume Ω 2) (φ : 𝓓(Ω, ℝ)) :
    ∫ x in (Ω : Set _), (W1p.gradient (W1p.ofTestFunctionₗ volume Ω 2 φ) x).ofLp ⬝ᵥ
        (W1p.gradient v x).ofLp =
      ∫ x, ⟪∇ (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x, W1p.gradient v x⟫_ℝ := by
  have hgf := gradientTestFunctionLp_apply_ae (mu := volume) (Omega := Ω) 2 φ
  rw [← W1p.gradient_ofTestFunctionₗ] at hgf
  have h1 : ∫ x in (Ω : Set _), (W1p.gradient (W1p.ofTestFunctionₗ volume Ω 2 φ) x).ofLp ⬝ᵥ
      (W1p.gradient v x).ofLp =
      ∫ x in (Ω : Set _), ⟪∇ (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x,
        W1p.gradient v x⟫_ℝ :=
    integral_congr_ae (hgf.mono fun x hx ↦ by
      dsimp only
      rw [hx, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm])
  exact h1.trans (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
    rw [(testFun_eq_zero_of_notMem φ fun h ↦ hx (φ.tsupport_subset h)).gradient_eq,
      show ∇ (0 : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x = 0 by simp [gradient], inner_zero_left])

/-- Adding a `C²` function `g` to the weak Dirichlet solution `v` of `-Δ v = Δ g` yields a
weakly harmonic function `v + g` on `Ω`. -/
theorem weaklyHarmonicOn_add_of_dirichlet_laplacian {m : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin (m + 1))))
    {g : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} (hg : ContDiff ℝ 2 g)
    (v : TauCeti.W1p0 volume Ω 2)
    (hv_eq : ∀ w : TauCeti.W1p0 volume Ω 2,
      TauCeti.PDE.energyFormH1 (fun _ ↦ 1) 0 0
        (v : TauCeti.W1p volume Ω 2) (w : TauCeti.W1p volume Ω 2) =
        ∫ x in (Ω : Set _), Δ g x * TauCeti.W1p.value (w : TauCeti.W1p volume Ω 2) x) :
    TauCeti.WeaklyHarmonicOn volume Ω
      (fun x ↦ TauCeti.W1p.value (v : TauCeti.W1p volume Ω 2) x + g x) := by
  rw [TauCeti.weaklyHarmonicOn_iff]
  have hv_loc := (W1p.hasWeakFDerivOn (v : W1p volume Ω 2)).locallyIntegrableOn
  have hg_loc : LocallyIntegrableOn g (Ω : Set _) volume :=
    hg.continuous.continuousOn.locallyIntegrableOn Ω.isOpen.measurableSet
  refine ⟨hv_loc.add hg_loc, fun φ ↦ ?_⟩
  rw [show (fun x ↦ Δ (φ : _ → ℝ) x • (W1p.value (v : W1p volume Ω 2) x + g x)) =
      (fun x ↦ Δ (φ : _ → ℝ) x • W1p.value (v : W1p volume Ω 2) x +
        Δ (φ : _ → ℝ) x • g x) by ext x; simp [smul_eq_mul, mul_add],
    integral_add (integrable_laplacian_smul_of_loc Ω φ hv_loc)
      (integrable_laplacian_smul_of_loc Ω φ hg_loc)]
  have hv_ibp : ∫ x, Δ (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x •
      W1p.value (v : W1p volume Ω 2) x =
      -∫ x in (Ω : Set _), Δ g x * (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x := by
    have hw := hv_eq ⟨W1p.ofTestFunctionₗ volume Ω 2 φ, W1p.ofTestFunctionₗ_mem_w1p0Submodule φ⟩
    dsimp only at hw; rw [energyFormH1_one_zero_zero_apply] at hw
    have hw_rhs : ∫ x in (Ω : Set _),
        Δ g x * W1p.value (W1p.ofTestFunctionₗ volume Ω 2 φ : W1p volume Ω 2) x =
        ∫ x in (Ω : Set _), Δ g x * (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x :=
      integral_congr_ae ((W1p.value_ofTestFunctionₗ_ae (mu := volume) (Omega := Ω) (p := 2)
        φ).mono fun x hx ↦ by dsimp only; rw [hx])
    rw [(W1p.hasWeakFDerivOn (v : W1p volume Ω 2)).integral_laplacian_smul_eq_neg_integral_inner φ,
      ← weaklyHarmonicOn_add_lhs Ω (v : W1p volume Ω 2) φ, hw, hw_rhs]
  rw [hv_ibp, show ∫ x, Δ (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x • g x =
      ∫ x in (Ω : Set _), Δ g x * (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) x from by
    simpa [smul_eq_mul] using integral_laplacian_mul_contDiff_two hg φ, neg_add_cancel]

/-- **Global `C^1(\overline{\Omega})` boundary regularity for harmonic Dirichlet problems on
`C^2` bounded domains.** -/
theorem exists_harmonic_grad_continuousOn_closure_of_c2BoundaryCharts {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ_open : IsOpen Ω)
    (hΩ_bdd : Bornology.IsBounded Ω)
    (hcharts : ∀ x₀ ∈ frontier Ω, Nonempty (C2BoundaryChart m Ω x₀))
    {g : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} (hg : ContDiff ℝ 3 g) :
    ∃ (u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)
      (G : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))),
      HarmonicOnNhd u Ω ∧ ContinuousOn u (closure Ω) ∧ Set.EqOn u g (frontier Ω) ∧
        ContinuousOn G (closure Ω) ∧ Set.EqOn (∇ u) G Ω := by
  let Ωo : Opens (EuclideanSpace ℝ (Fin (m + 1))) := ⟨Ω, hΩ_open⟩
  obtain ⟨R, _, hΩ_sub⟩ := hΩ_bdd.subset_ball_lt 0 0
  have hΩ_fin : volume Ω < ⊤ := (measure_mono hΩ_sub).trans_lt MeasureTheory.measure_ball_lt_top
  have hΔg_cd : ContDiff ℝ 1 (Δ g) := by
    let b := EuclideanSpace.basisFun (Fin (m + 1)) ℝ
    rw [show Δ g = fun x ↦ ∑ i, fderiv ℝ (fun y ↦ fderiv ℝ g y (b i)) x (b i) from
      funext fun x ↦ TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b
        ((hg.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 3)).differentiable
          (by norm_num) x)]
    exact ContDiff.sum fun i _ ↦ ((hg.fderiv_right
      (by norm_num : (2 : WithTop ℕ∞) + 1 ≤ 3)).clm_apply contDiff_const).fderiv_right
      (by norm_num) |>.clm_apply contDiff_const
  have hΔg_mem : MemLp (Δ g) ((2 : ℝ≥0) : ℝ≥0∞) (volume.restrict Ω) := by
    obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (m + 1)))
      R).exists_bound_of_continuousOn hΔg_cd.continuous.continuousOn
    have : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using hΩ_fin⟩
    refine (memLp_const M).mono' hΔg_cd.continuous.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hΩ_open.measurableSet] with x hx
    exact hM x (Metric.ball_subset_closedBall (hΩ_sub hx))
  obtain ⟨v, hv_sol, -⟩ := (uniformlyEllipticOn_const_one_one (Ωo : Set (EuclideanSpace ℝ
    (Fin (m + 1))))).existsUnique_forall_energyFormH1_eq_setIntegral_of_memLp
    (mu := volume) (Omega := Ωo) (c := 0) (gamma := 0) aestronglyMeasurable_const
    aestronglyMeasurable_const (fun _ _ ↦ by simp) (fun _ _ ↦ le_rfl) hΩ_fin.ne
    (by norm_num : (1 : ℝ≥0) < 2)
    (by norm_num : (Fintype.card (Fin (m + 1)) : ℝ) * (2 - (2 : ℝ≥0)) < 2 * (2 : ℝ≥0)) hΔg_mem
  have hv_lap : ∀ w : W1p0 volume Ωo 2,
      energyFormH1 (fun _ ↦ 1) 0 0 (v : W1p volume Ωo 2) (w : W1p volume Ωo 2) =
        ∫ x in (Ωo : Set _), Δ g x * W1p.value (w : W1p volume Ωo 2) x := fun w ↦ by
    have h := hv_sol w; simpa [zero_smul, zero_add] using h
  obtain ⟨uh, huh_harm, huh_ae⟩ := (weaklyHarmonicOn_add_of_dirichlet_laplacian Ωo
    (hg.of_le (by norm_num)) v hv_lap).exists_harmonicOnNhd_ae_eq
  let vh : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun x ↦ uh x - g x
  have hvh_cd : ContDiffOn ℝ 1 vh Ω :=
    (huh_harm.contDiffOn.of_le (by norm_num)).sub (hg.of_le (by norm_num)).contDiffOn
  have hvh_ae : ⇑(W1p.value (v : W1p volume Ωo 2)) =ᵐ[volume.restrict Ω] vh :=
    huh_ae.mono fun x hx ↦ by
      change W1p.value (v : W1p volume Ωo 2) x = uh x - g x
      linarith [show W1p.value (v : W1p volume Ωo 2) x + g x = uh x from hx]
  have hloc_all := fun x₀ hx₀ ↦
    (hcharts x₀ hx₀).some.exists_local_continuous_extension_at_frontier hΔg_cd hv_lap hvh_cd hvh_ae
  have hgrad_vh_cont : ContinuousOn (∇ vh) Ω := ContinuousOn.congr
    ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (m + 1)))).symm.continuous.comp_continuousOn
      (hvh_cd.continuousOn_fderiv_of_isOpen hΩ_open le_rfl)) (fun _ _ ↦ rfl)
  obtain ⟨hvF_cont, hvF_eq, hvF_bdry⟩ := continuousOn_limUnder_of_local_extensions hΩ_open
    hvh_cd.continuousOn (fun x₀ hx₀ ↦ match hloc_all x₀ hx₀ with
      | ⟨V, v_ext, _, hxV, hv_c, _, hv_eq, _, _⟩ => ⟨V, v_ext, hxV, hv_c, hv_eq⟩)
  obtain ⟨hgF_cont, hgF_eq, _⟩ := continuousOn_limUnder_of_local_extensions hΩ_open
    hgrad_vh_cont (fun x₀ hx₀ ↦ match hloc_all x₀ hx₀ with
      | ⟨V, _, W_ext, hxV, _, hW_c, _, hW_eq, _⟩ => ⟨V, W_ext, hxV, hW_c, hW_eq⟩)
  let u := fun x ↦ limUnder (𝓝[Ω] x) vh + g x
  have h_hev : ∀ z ∈ Ω, u =ᶠ[𝓝 z] uh := fun z hz ↦
    Filter.eventually_of_mem (hΩ_open.mem_nhds hz) fun w hw ↦ by simp [u, vh, hvF_eq hw]
  refine ⟨u, fun x ↦ limUnder (𝓝[Ω] x) (∇ vh) + ∇ g x, fun x hx ↦ ?_,
    hvF_cont.add hg.continuous.continuousOn, fun x hx ↦ ?_, ?_, fun x hx ↦ ?_⟩
  · have hlap_ev : Δ u =ᶠ[𝓝 x] Δ uh := Filter.eventually_of_mem (hΩ_open.mem_nhds hx) fun z hz ↦ by
      rw [TauCeti.laplacian_eq_traceL, TauCeti.laplacian_eq_traceL, (h_hev z hz).fderiv.fderiv_eq]
    exact ⟨(huh_harm x hx).1.congr_of_eventuallyEq (h_hev x hx), hlap_ev.trans (huh_harm x hx).2⟩
  · obtain ⟨V, v_ext, _, hxV, hv_c, _, hv_eq, _, hv_z⟩ := hloc_all x hx
    simp [u, hvF_bdry hx hxV hv_c hv_eq, hv_z x ⟨hx, hxV⟩]
  · exact hgF_cont.add ((InnerProductSpace.toDual ℝ
      (EuclideanSpace ℝ (Fin (m + 1)))).symm.continuous.comp
      (hg.continuous_fderiv (by norm_num))).continuousOn
  · have hev_ug : u =ᶠ[𝓝 x] fun z ↦ vh z + g z :=
      Filter.eventually_of_mem (hΩ_open.mem_nhds hx) fun z hz ↦ by simp [u, hvF_eq hz]
    have hfd_sum : fderiv ℝ (fun z ↦ vh z + g z) x = fderiv ℝ vh x + fderiv ℝ g x :=
      (((hvh_cd.differentiableOn one_ne_zero).differentiableAt
        (hΩ_open.mem_nhds hx)).hasFDerivAt.add
        ((hg.differentiable (by norm_num)) x).hasFDerivAt).fderiv
    rw [hev_ug.gradient_eq, show ∇ (fun z ↦ vh z + g z) x = ∇ vh x + ∇ g x by
      simp [gradient, hfd_sum]]
    dsimp only; rw [← hgF_eq hx]

/-! ### Non-vacuity witness on `(0, 1) ⊂ ℝ¹` -/

example : Nonempty (C2BoundaryChart 0 {x : EuclideanSpace ℝ (Fin 1) | 0 < x 0 ∧ x 0 < 1} 0) := by
  let Ω₁ : Set (EuclideanSpace ℝ (Fin 1)) := {x | 0 < x 0 ∧ x 0 < 1}
  have h1 : ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) (4 * (1 / 4 : ℝ)), |y 0| < 1 :=
    fun y hy ↦ by
      rw [Metric.mem_ball, dist_zero_right] at hy; norm_num at hy
      exact lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le y (0 : Fin 1)) hy
  refine ⟨⟨1 / 4, by norm_num, id, id, ⟨Metric.ball 0 (4 * (1 / 4)), Metric.isOpen_ball⟩,
    contDiffOn_id, rfl, Metric.mem_ball_self (by norm_num),
    fun _ h ↦ h, fun _ h ↦ h, fun _ _ ↦ rfl, fun _ _ ↦ rfl, contDiffOn_id,
    1, 1, 1, 1, one_pos, one_pos,
    fun _ _ ↦ by rw [fderiv_id]; exact ContinuousLinearMap.norm_id_le,
    fun _ _ ↦ by rw [fderiv_id]; exact ContinuousLinearMap.norm_id_le,
    fun _ _ ↦ by rw [fderiv_id, ContinuousLinearMap.det]; simp,
    fun _ _ ↦ by rw [fderiv_id, ContinuousLinearMap.det]; simp,
    fun y hy ↦ ⟨fun ⟨h0, _⟩ ↦ h0, fun h0 ↦ ⟨h0, (abs_lt.mp (h1 y hy)).2⟩⟩,
    fun y hy ↦ ?_, fun y _ _ ↦ ?_⟩⟩
  · have hcl : closure Ω₁ = {x : EuclideanSpace ℝ (Fin 1) | 0 ≤ x 0 ∧ x 0 ≤ 1} := by
      have hopen_map : IsOpenMap (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) 0 ∘L
          (EuclideanSpace.equiv (Fin 1) ℝ).toContinuousLinearMap).isOpenMap (fun t ↦
            ⟨WithLp.toLp 2 (fun _ ↦ t), by simp⟩)
      rw [show Ω₁ = (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) ⁻¹' Set.Ioo 0 1 from rfl,
        ← hopen_map.preimage_closure_eq_closure_preimage (by continuity), closure_Ioo zero_ne_one]
      rfl
    have hint : interior Ω₁ = Ω₁ := (isOpen_Ioo.preimage (by continuity)).interior_eq
    rw [frontier, hcl, hint]
    exact ⟨fun ⟨⟨h0, _⟩, hnot⟩ ↦ le_antisymm
      (not_lt.mp fun hlt ↦ hnot ⟨hlt, (abs_lt.mp (h1 y hy)).2⟩) h0, fun h0 ↦ by
      simp only [id_eq] at *; exact ⟨⟨by linarith, by linarith⟩, fun h ↦ by linarith [h.1]⟩⟩
  · let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    have hrefl : coordZeroReflect 0 e₀ = -e₀ := by ext i; fin_cases i; simp [e₀]
    have hbil := matrixBilinearForm_conj_coordZeroReflectMatrix
      (pullbackPrincipal (id : EuclideanSpace ℝ (Fin 1) → _) (fun _ ↦ 1) y) e₀ e₀
    simp only [hrefl, map_neg] at hbil
    ext i j; fin_cases i; fin_cases j
    simpa [matrixBilinearForm_apply, e₀, dotProduct, Matrix.mulVec] using hbil

end PaperLib.Analysis.PDE

