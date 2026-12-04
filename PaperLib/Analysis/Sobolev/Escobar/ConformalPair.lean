/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.BoundaryCodimOne
public import PaperLib.Geometry.Riemannian.BoundaryDivergence
public import PaperLib.Geometry.Riemannian.ClosedBallMetric
public import TauCeti.Analysis.PDE.Yamabe.Bubble.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Sobolev.H1
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.Riemannian.Gradient.Isometry
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Integral.ContinuousMap

/-!
# The Escobar Conformal Pair, Weak Bilinear Form, and Sharp Trace Constant

This module develops the conformal boundary-value pair `(L_g^∘, B_g^∘)`, the associated
`H¹`-weak bilinear form, coercivity (`Y^+_∂`), the Escobar trace quotient, and the sharp
Escobar constant on compact Riemannian manifolds with smooth boundary `(M, g)` of ambient
dimension `d = n + 1 ≥ 3` (modeled on `𝓡∂ (n + 1)`).

## Main results

* Dimensional constants: `PaperLib.Escobar.traceCritExp`, `PaperLib.Escobar.conformalCoeff`,
  `PaperLib.Escobar.invConformalCoeff`, `PaperLib.Escobar.boundaryConformalCoeff`, and algebraic
  identities.
* Conformal pair and Green's identity: `PaperLib.Escobar.conformalLaplacian`,
  `PaperLib.Escobar.conformalBoundaryOp`, `PaperLib.Escobar.weakFormSmooth`,
  `PaperLib.Escobar.scaledEnergySmooth`, `PaperLib.Escobar.green_identity_conformalPair`, and
  `PaperLib.Escobar.scaledEnergySmooth_eq_mul_weakEnergySmooth`.
* Boundary trace and `H¹` weak form: `PaperLib.Escobar.HasBoundaryTraceL2`,
  `PaperLib.Escobar.boundaryTraceL2`, `PaperLib.Escobar.HasCriticalBoundaryTrace`,
  `PaperLib.Escobar.weakForm`, `PaperLib.Escobar.weakEnergy`, `PaperLib.Escobar.IsCoercive`, and
  `PaperLib.Escobar.isCoercive_iff_smooth`.
* Escobar quotient and sharp constant: `PaperLib.Escobar.quotientSmooth`,
  `PaperLib.Escobar.quotient`, `PaperLib.Escobar.constraintSlice`, `PaperLib.Escobar.sharpConstant`,
  `PaperLib.Escobar.deficit`, `PaperLib.Escobar.sharpConstant_pos_of_coercive`, and
  `PaperLib.Escobar.deficit_nonneg`.
* Constructive non-vacuity on `FlatClosedBall n` (`n ≥ 2`):
  `PaperLib.Escobar.hasBoundaryTraceL2_flatClosedBall`,
  `PaperLib.Escobar.isCoercive_flatClosedBall`,
  `PaperLib.Escobar.weakEnergySmooth_one_flatClosedBall`, and
  `PaperLib.Escobar.quotientSmooth_one_flatClosedBall_pos`.
-/

public section

noncomputable section

open Bundle Filter MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal InnerProductSpace Manifold

namespace PaperLib.Escobar

/-! ### Dimensional Constants -/

section Constants

/-- The critical Sobolev boundary trace exponent `2^*_∂ = 2(d - 1) / (d - 2)`. -/
def traceCritExp (d : ℕ) : ℝ := 2 * ((d : ℝ) - 1) / ((d : ℝ) - 2)

theorem traceCritExp_def (d : ℕ) :
    traceCritExp d = 2 * ((d : ℝ) - 1) / ((d : ℝ) - 2) := by rfl

theorem traceCritExp_pos {d : ℕ} (hd : 2 < d) : 0 < traceCritExp d := by
  have hd' : (2 : ℝ) < (d : ℝ) := Nat.ofNat_lt_cast.mpr hd
  rw [traceCritExp_def]; exact div_pos (by linarith) (by linarith)

theorem two_lt_traceCritExp {d : ℕ} (hd : 2 < d) : 2 < traceCritExp d := by
  have hd' : (2 : ℝ) < (d : ℝ) := Nat.ofNat_lt_cast.mpr hd
  rw [traceCritExp_def, lt_div_iff₀ (by linarith)]; linarith

theorem two_div_traceCritExp {d : ℕ} (hd : 2 < d) :
    2 / traceCritExp d = ((d : ℝ) - 2) / ((d : ℝ) - 1) := by
  have hd' : (2 : ℝ) < (d : ℝ) := Nat.ofNat_lt_cast.mpr hd
  rw [traceCritExp_def]
  field_simp [show (d : ℝ) - 2 ≠ 0 by linarith, show (d : ℝ) - 1 ≠ 0 by linarith]

theorem one_sub_two_div_traceCritExp {d : ℕ} (hd : 2 < d) :
    1 - 2 / traceCritExp d = 1 / ((d : ℝ) - 1) := by
  have hd' : (2 : ℝ) < (d : ℝ) := Nat.ofNat_lt_cast.mpr hd
  rw [two_div_traceCritExp hd]; field_simp [show (d : ℝ) - 1 ≠ 0 by linarith]; ring

/-- The Yamabe–Escobar conformal coefficient `a_d = 4(d - 1) / (d - 2)`. -/
def conformalCoeff (d : ℕ) : ℝ := 4 * ((d : ℝ) - 1) / ((d : ℝ) - 2)

theorem conformalCoeff_def (d : ℕ) :
    conformalCoeff d = 4 * ((d : ℝ) - 1) / ((d : ℝ) - 2) := by rfl

theorem conformalCoeff_eq_yamabe (d : ℕ) :
    conformalCoeff d = TauCeti.Yamabe.conformalCoefficient d := by
  rw [conformalCoeff_def, TauCeti.Yamabe.conformalCoefficient_def]

theorem conformalCoeff_pos {d : ℕ} (hd : 2 < d) : 0 < conformalCoeff d := by
  rw [conformalCoeff_eq_yamabe]; exact TauCeti.Yamabe.conformalCoefficient_pos hd

/-- The inverse conformal coefficient `c_d = (d - 2) / (4(d - 1)) = a_d⁻¹`. -/
def invConformalCoeff (d : ℕ) : ℝ := ((d : ℝ) - 2) / (4 * ((d : ℝ) - 1))

theorem invConformalCoeff_def (d : ℕ) :
    invConformalCoeff d = ((d : ℝ) - 2) / (4 * ((d : ℝ) - 1)) := by rfl

theorem invConformalCoeff_pos {d : ℕ} (hd : 2 < d) : 0 < invConformalCoeff d := by
  have hd' : (2 : ℝ) < (d : ℝ) := Nat.ofNat_lt_cast.mpr hd
  rw [invConformalCoeff_def]; exact div_pos (by linarith) (by linarith)

theorem conformalCoeff_mul_invConformalCoeff {d : ℕ} (hd : 2 < d) :
    conformalCoeff d * invConformalCoeff d = 1 := by
  have hd' : (2 : ℝ) < (d : ℝ) := Nat.ofNat_lt_cast.mpr hd
  rw [conformalCoeff_def, invConformalCoeff_def]
  field_simp [show (d : ℝ) - 2 ≠ 0 by linarith, show (d : ℝ) - 1 ≠ 0 by linarith]

/-- The conformal boundary coefficient `b_d = (d - 2) / (2 * (d - 1))`. -/
def boundaryConformalCoeff (d : ℕ) : ℝ := ((d : ℝ) - 2) / (2 * ((d : ℝ) - 1))

theorem boundaryConformalCoeff_def (d : ℕ) :
    boundaryConformalCoeff d = ((d : ℝ) - 2) / (2 * ((d : ℝ) - 1)) := by rfl

theorem boundaryConformalCoeff_pos {d : ℕ} (hd : 2 < d) : 0 < boundaryConformalCoeff d := by
  have hd' : (2 : ℝ) < (d : ℝ) := Nat.ofNat_lt_cast.mpr hd
  rw [boundaryConformalCoeff_def]; exact div_pos (by linarith) (by linarith)

theorem conformalCoeff_mul_boundaryConformalCoeff {d : ℕ} (hd : 2 < d) :
    conformalCoeff d * boundaryConformalCoeff d = 2 := by
  have hd' : (2 : ℝ) < (d : ℝ) := Nat.ofNat_lt_cast.mpr hd
  rw [conformalCoeff_def, boundaryConformalCoeff_def]
  field_simp [show (d : ℝ) - 2 ≠ 0 by linarith, show (d : ℝ) - 1 ≠ 0 by linarith]
  ring

end Constants

/-! ### Conformal Pair `(L_g^∘, B_g^∘)` and Smooth Green's Identity -/

section BoundaryOp

open TauCeti.Manifold

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [IsManifold (𝓡∂ (n + 1)) 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) 1 (EuclideanSpace ℝ (Fin (n + 1)))
    (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]

/-- The normalized conformal boundary operator
`B_g^∘ u(y) = ⟪∇u(y), ν(y)⟫ + ((d - 2) / (2 * (d - 1))) H_g(y) u(y)` along `∂M`. -/
def conformalBoundaryOp (u : M → ℝ) (y : ↥((𝓡∂ (n + 1)).boundary M)) : ℝ :=
  inner ℝ (mgradient (𝓡∂ (n + 1)) u y.1) (unitOutwardNormal y.2) +
    boundaryConformalCoeff (n + 1) * boundaryMeanCurvature y.2 * u y.1

theorem conformalBoundaryOp_apply (u : M → ℝ) (y : ↥((𝓡∂ (n + 1)).boundary M)) :
    conformalBoundaryOp (n := n) u y =
      inner ℝ (mgradient (𝓡∂ (n + 1)) u y.1) (unitOutwardNormal y.2) +
        boundaryConformalCoeff (n + 1) * boundaryMeanCurvature y.2 * u y.1 := by rfl

theorem conformalBoundaryOp_def (u : M → ℝ) :
    conformalBoundaryOp (n := n) u = fun y ↦
      inner ℝ (mgradient (𝓡∂ (n + 1)) u y.1) (unitOutwardNormal y.2) +
        boundaryConformalCoeff (n + 1) * boundaryMeanCurvature y.2 * u y.1 := by rfl

theorem conformalBoundaryOp_const (c : ℝ) (y : ↥((𝓡∂ (n + 1)).boundary M)) :
    conformalBoundaryOp (n := n) (fun _ : M ↦ c) y =
      boundaryConformalCoeff (n + 1) * boundaryMeanCurvature y.2 * c := by
  simp [conformalBoundaryOp_apply, mgradient_const]

@[simp]
theorem conformalBoundaryOp_zero (y : ↥((𝓡∂ (n + 1)).boundary M)) :
    conformalBoundaryOp (n := n) (0 : M → ℝ) y = 0 := by
  rw [show (0 : M → ℝ) = fun _ ↦ 0 from rfl, conformalBoundaryOp_const]; ring

theorem conformalBoundaryOp_add {u v : M → ℝ}
    (hu : MDifferentiable (𝓡∂ (n + 1)) 𝓘(ℝ) u) (hv : MDifferentiable (𝓡∂ (n + 1)) 𝓘(ℝ) v)
    (y : ↥((𝓡∂ (n + 1)).boundary M)) :
    conformalBoundaryOp (n := n) (u + v) y =
      conformalBoundaryOp (n := n) u y + conformalBoundaryOp (n := n) v y := by
  simp only [conformalBoundaryOp_apply, Pi.add_apply, mgradient_add hu hv, inner_add_left]; ring

theorem conformalBoundaryOp_smul (c : ℝ) (u : M → ℝ) (y : ↥((𝓡∂ (n + 1)).boundary M)) :
    conformalBoundaryOp (n := n) (c • u) y = c * conformalBoundaryOp (n := n) u y := by
  simp only [conformalBoundaryOp_apply, Pi.smul_apply, smul_eq_mul, mgradient_smul,
    real_inner_smul_left]; ring

end BoundaryOp

section ConformalOperators

open TauCeti.Manifold

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [IsManifold (𝓡∂ (n + 1)) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (EuclideanSpace ℝ (Fin (n + 1)))
    (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]

/-- The normalized conformal Laplacian
`L_g^∘ u(x) = -Δ_g u(x) + ((d - 2) / (4(d - 1))) Scal_g(x) u(x)`. -/
def conformalLaplacian [T2Space M] (u : M → ℝ) (x : M) : ℝ :=
  -laplaceBeltrami (𝓡∂ (n + 1)) u x +
    invConformalCoeff (n + 1) *
      (CovariantDerivative.leviCivitaConnection (𝓡∂ (n + 1)) M).scalarCurvature x * u x

theorem conformalLaplacian_apply [T2Space M] (u : M → ℝ) (x : M) :
    conformalLaplacian (n := n) u x = -laplaceBeltrami (𝓡∂ (n + 1)) u x +
      invConformalCoeff (n + 1) *
        (CovariantDerivative.leviCivitaConnection (𝓡∂ (n + 1)) M).scalarCurvature x * u x := by
  rfl

theorem conformalLaplacian_def [T2Space M] (u : M → ℝ) :
    conformalLaplacian (n := n) u = fun x ↦ -laplaceBeltrami (𝓡∂ (n + 1)) u x +
      invConformalCoeff (n + 1) *
        (CovariantDerivative.leviCivitaConnection (𝓡∂ (n + 1)) M).scalarCurvature x * u x := by
  rfl

theorem conformalLaplacian_const [T2Space M] (c : ℝ) (x : M) :
    conformalLaplacian (n := n) (fun _ : M ↦ c) x =
      invConformalCoeff (n + 1) *
        (CovariantDerivative.leviCivitaConnection (𝓡∂ (n + 1)) M).scalarCurvature x * c := by
  simp [conformalLaplacian_apply, laplaceBeltrami_const]

@[simp]
theorem conformalLaplacian_zero [T2Space M] (x : M) :
    conformalLaplacian (n := n) (0 : M → ℝ) x = 0 := by
  rw [show (0 : M → ℝ) = fun _ ↦ 0 from rfl, conformalLaplacian_const]; ring

theorem conformalLaplacian_add [T2Space M] {u v : M → ℝ}
    (hu : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) 2 u) (hv : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) 2 v) (x : M) :
    conformalLaplacian (n := n) (u + v) x =
      conformalLaplacian (n := n) u x + conformalLaplacian (n := n) v x := by
  simp only [conformalLaplacian_apply, Pi.add_apply, laplaceBeltrami_add (𝓡∂ (n + 1)) hu hv x]; ring

theorem conformalLaplacian_smul [T2Space M] (c : ℝ) {u : M → ℝ}
    (hu : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) 2 u) (x : M) :
    conformalLaplacian (n := n) (c • u) x = c * conformalLaplacian (n := n) u x := by
  simp only [conformalLaplacian_apply, Pi.smul_apply, smul_eq_mul,
    laplaceBeltrami_smul (𝓡∂ (n + 1)) c hu x]; ring

/-- Continuity of `boundaryMeanCurvature` along `∂M` via local `C^∞` unit-norm extensions. -/
private lemma continuous_boundaryMeanCurvature_local :
    Continuous (fun y : ↥((𝓡∂ (n + 1)).boundary M) ↦ boundaryMeanCurvature y.2) := by
  refine continuous_iff_continuousAt.mpr fun y₀ ↦ ?_
  obtain ⟨N, hN_sm, hN_norm, hN_bd⟩ := exists_local_contMDiffOn_unitOutwardNormal y₀.2
  let E := EuclideanSpace ℝ (Fin (n + 1))
  let U : Set M := (chartAt (EuclideanHalfSpace (n + 1)) y₀.1).source
  have hU_open : IsOpen U := (chartAt (EuclideanHalfSpace (n + 1)) y₀.1).open_source
  have hy₀U : y₀.1 ∈ U := mem_chart_source _ _
  have hA : ContMDiffOn (𝓡∂ (n + 1)) ((𝓡∂ (n + 1)).prod 𝓘(ℝ, E →L[ℝ] E)) 0
      (fun z ↦ TotalSpace.mk' (E →L[ℝ] E) z
        (CovariantDerivative.leviCivitaConnection (𝓡∂ (n + 1)) M N z)) U :=
    CovariantDerivative.contMDiffOn_leviCivitaConnection (n := 0) (m := ∞) (k := ∞)
      hU_open (by simp) (by simp) (hN_sm.of_le (by simp))
  let e := trivializationAt E (TangentSpace (𝓡∂ (n + 1))) y₀.1
  let eh := e.continuousLinearMap (RingHom.id ℝ) e
  have hbase : e.baseSet = U := TangentBundle.trivializationAt_baseSet _
  let _ : IsManifold (𝓡∂ (n + 1)) (0 + 1) M := IsManifold.of_le (n := ∞) (by simp)
  let _ : ContMDiffVectorBundle 0 E (TangentSpace (𝓡∂ (n + 1)) : M → Type _) (𝓡∂ (n + 1)) :=
    TangentBundle.contMDiffVectorBundle
  have heh : ContMDiffOn (𝓡∂ (n + 1)) 𝓘(ℝ, E →L[ℝ] E) 0
      (fun z ↦ (eh ⟨z, CovariantDerivative.leviCivitaConnection (𝓡∂ (n + 1)) M N z⟩).2) U := by
    rw [← hbase, ← eh.contMDiffOn_section_iff e.open_baseSet (by simp [eh]), hbase]; exact hA
  have hdiv_cont : ContinuousOn (divergence (𝓡∂ (n + 1)) N) U := by
    refine ((ContMDiffOn.clm_apply
      (contMDiffOn_const (c := TauCeti.traceCLM ℝ E)) heh).continuousOn).congr fun z hz ↦ ?_
    have hzb : z ∈ e.baseSet := hbase.symm ▸ hz
    let L := e.continuousLinearEquivAt ℝ z hzb
    have hconj : (eh ⟨z, CovariantDerivative.leviCivitaConnection (𝓡∂ (n + 1)) M N z⟩).2 =
        L.toContinuousLinearMap.comp
          ((CovariantDerivative.leviCivitaConnection (𝓡∂ (n + 1)) M N z).comp
            L.symm.toContinuousLinearMap) := by
      ext v
      simp [eh, L, Bundle.Trivialization.continuousLinearMap_apply,
        Bundle.Trivialization.symm_continuousLinearEquivAt_eq',
        e.continuousLinearMapAt_apply_of_mem ℝ hzb]
    change divergence (𝓡∂ (n + 1)) N z = TauCeti.traceCLM ℝ E _
    rw [hconj, TauCeti.traceCLM_apply, divergence_def]
    exact (LinearMap.trace_conj'
      (CovariantDerivative.leviCivitaConnection (𝓡∂ (n + 1)) M N z).toLinearMap
      L.toLinearEquiv).symm
  refine ((hdiv_cont.continuousAt (hU_open.mem_nhds hy₀U)).comp
    continuous_subtype_val.continuousAt).congr ?_
  filter_upwards [(hU_open.preimage continuous_subtype_val).mem_nhds hy₀U] with y hyU
  have hN_md : MDifferentiableAt (𝓡∂ (n + 1)) (𝓡∂ (n + 1)).tangent (T% N) y.1 :=
    ((hN_sm.of_le (by simp)).contMDiffAt (hU_open.mem_nhds hyU)).mdifferentiableAt one_ne_zero
  have hN_ev : ∀ᶠ z in 𝓝 y.1, ∀ hz : z ∈ (𝓡∂ (n + 1)).boundary M, N z = unitOutwardNormal hz := by
    filter_upwards [hU_open.mem_nhds hyU] with z hzU hz; exact hN_bd z hzU hz
  let b := stdOrthonormalBasis ℝ (TangentSpace (𝓡 n) y)
  let e_b : Option (Fin (Module.finrank ℝ (TangentSpace (𝓡 n) y))) →
      TangentSpace (𝓡∂ (n + 1)) y.1 := fun
    | none => unitOutwardNormal y.2
    | some i => mfderiv (𝓡 n) (𝓡∂ (n + 1)) boundaryInclusion y (b i)
  have he_orth : Orthonormal ℝ e_b := by
    refine ⟨?_, ?_⟩
    · rintro (_ | i)
      · exact norm_unitOutwardNormal y.2
      · rw [norm_eq_sqrt_real_inner, ← inner_tangentSpace_boundary, ← norm_eq_sqrt_real_inner]
        exact b.orthonormal.1 i
    · rintro (_ | i) (_ | j) hij
      · exact (hij rfl).elim
      · exact inner_unitOutwardNormal_boundaryTangent y.2 (b j)
      · rw [real_inner_comm]; exact inner_unitOutwardNormal_boundaryTangent y.2 (b i)
      · rw [← inner_tangentSpace_boundary]; exact b.orthonormal.2 (fun h ↦ hij (congrArg some h))
  have htop : Submodule.span ℝ (Set.range e_b) = ⊤ := Submodule.eq_top_of_finrank_eq
    (by rw [finrank_span_eq_card he_orth.linearIndependent]; simp [TauCeti.finrank_tangentSpace])
  let B := OrthonormalBasis.mk he_orth htop.ge
  change divergence (𝓡∂ (n + 1)) N y.1 = boundaryMeanCurvature y.2
  rw [divergence_eq_sum_inner (𝓡∂ (n + 1)) N y.1 B, Fintype.sum_option,
    boundaryMeanCurvature_eq_sum_boundary_orthonormalBasis y b]
  have hB_none : B none = unitOutwardNormal y.2 := by simp [B, OrthonormalBasis.coe_mk, e_b]
  have hnorm_zero : inner ℝ (CovariantDerivative.leviCivitaConnection (𝓡∂ (n + 1)) M N y.1
      (B none)) (B none) = 0 := by
    have hconst : (fun z ↦ inner ℝ (N z) (N z)) =ᶠ[𝓝 y.1] fun _ ↦ (1 : ℝ) := by
      filter_upwards [hU_open.mem_nhds hyU] with z hzU
      rw [real_inner_self_eq_norm_sq, hN_norm z hzU, one_pow]
    have hNy : N y.1 = B none := by rw [hB_none]; exact hN_bd y.1 hyU y.2
    have hmvf : mvfderiv (𝓡∂ (n + 1)) (fun z ↦ inner ℝ (N z) (N z)) y.1 (N y.1) = 0 := by
      rw [mvfderiv_apply_eq_mfderiv_apply, hconst.mfderiv_eq, mfderiv_const]; rfl
    have hcomp := (CovariantDerivative.isMetricCompatible_leviCivitaConnection
      (𝓡∂ (n + 1))).mvfderiv_inner_eq N hN_md hN_md
    dsimp only at hcomp
    rw [hmvf, hNy, real_inner_comm (B none)] at hcomp
    rw [real_inner_comm]; linarith
  rw [hnorm_zero, zero_add]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hBi : B (some i) = mfderiv (𝓡 n) (𝓡∂ (n + 1)) boundaryInclusion y (b i) := by
    simp [B, OrthonormalBasis.coe_mk, e_b]
  rw [hBi]
  exact (boundarySecondFundamentalForm_eq_inner_normal_deriv y.2 hN_md hN_ev
    (by rw [real_inner_comm]; exact inner_unitOutwardNormal_boundaryTangent y.2 (b i))
    (by rw [real_inner_comm]; exact inner_unitOutwardNormal_boundaryTangent y.2 (b i))).symm

section SmoothForms

variable [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin (n + 1)))
    (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]

/-- The smooth Escobar weak bilinear form
`N_g^∘(u, v) = ∫_M ⟪∇u, ∇v⟫ dV + c_d ∫_M Scal_g u v dV + b_d ∫_{∂M} H_g u v dσ`. -/
def weakFormSmooth (u v : M → ℝ) : ℝ :=
  ∫ x, inner ℝ (mgradient (𝓡∂ (n + 1)) u x) (mgradient (𝓡∂ (n + 1)) v x)
      ∂TauCeti.riemannianVolume (𝓡∂ (n + 1)) M +
    invConformalCoeff (n + 1) *
      ∫ x, (CovariantDerivative.leviCivitaConnection (𝓡∂ (n + 1)) M).scalarCurvature x *
        (u x * v x) ∂TauCeti.riemannianVolume (𝓡∂ (n + 1)) M +
    boundaryConformalCoeff (n + 1) *
      ∫ y : ↥((𝓡∂ (n + 1)).boundary M), boundaryMeanCurvature y.2 * (u y.1 * v y.1)
        ∂TauCeti.riemannianVolume (𝓡 n) ↥((𝓡∂ (n + 1)).boundary M)

theorem weakFormSmooth_def (u v : M → ℝ) :
    weakFormSmooth (n := n) u v =
      ∫ x, inner ℝ (mgradient (𝓡∂ (n + 1)) u x) (mgradient (𝓡∂ (n + 1)) v x)
          ∂TauCeti.riemannianVolume (𝓡∂ (n + 1)) M +
        invConformalCoeff (n + 1) *
          ∫ x, (CovariantDerivative.leviCivitaConnection (𝓡∂ (n + 1)) M).scalarCurvature x *
            (u x * v x) ∂TauCeti.riemannianVolume (𝓡∂ (n + 1)) M +
        boundaryConformalCoeff (n + 1) *
          ∫ y : ↥((𝓡∂ (n + 1)).boundary M), boundaryMeanCurvature y.2 * (u y.1 * v y.1)
            ∂TauCeti.riemannianVolume (𝓡 n) ↥((𝓡∂ (n + 1)).boundary M) := by rfl

/-- The diagonal smooth Escobar energy `N_g^∘(u) = N_g^∘(u, u)`. -/
def weakEnergySmooth (u : M → ℝ) : ℝ := weakFormSmooth (n := n) u u

theorem weakEnergySmooth_def (u : M → ℝ) :
    weakEnergySmooth (n := n) u = weakFormSmooth (n := n) u u := by rfl

/-- The Yamabe-scaled smooth Escobar quadratic energy `Q_g(u)`. -/
def scaledEnergySmooth (u : M → ℝ) : ℝ :=
  conformalCoeff (n + 1) *
      ∫ x, ‖mgradient (𝓡∂ (n + 1)) u x‖ ^ 2 ∂TauCeti.riemannianVolume (𝓡∂ (n + 1)) M +
    ∫ x, (CovariantDerivative.leviCivitaConnection (𝓡∂ (n + 1)) M).scalarCurvature x * u x ^ 2
      ∂TauCeti.riemannianVolume (𝓡∂ (n + 1)) M +
    2 * ∫ y : ↥((𝓡∂ (n + 1)).boundary M), boundaryMeanCurvature y.2 * u y.1 ^ 2
      ∂TauCeti.riemannianVolume (𝓡 n) ↥((𝓡∂ (n + 1)).boundary M)

theorem scaledEnergySmooth_def (u : M → ℝ) :
    scaledEnergySmooth (n := n) u =
      conformalCoeff (n + 1) *
          ∫ x, ‖mgradient (𝓡∂ (n + 1)) u x‖ ^ 2 ∂TauCeti.riemannianVolume (𝓡∂ (n + 1)) M +
        ∫ x, (CovariantDerivative.leviCivitaConnection (𝓡∂ (n + 1)) M).scalarCurvature x *
            u x ^ 2 ∂TauCeti.riemannianVolume (𝓡∂ (n + 1)) M +
        2 * ∫ y : ↥((𝓡∂ (n + 1)).boundary M), boundaryMeanCurvature y.2 * u y.1 ^ 2
          ∂TauCeti.riemannianVolume (𝓡 n) ↥((𝓡∂ (n + 1)).boundary M) := by rfl

/-- **Bridge identity**: `Q_g(u) = a_d N_g^∘(u)` for `n ≥ 2` (`d = n + 1 ≥ 3`). -/
theorem scaledEnergySmooth_eq_mul_weakEnergySmooth (hn : 2 ≤ n) (u : M → ℝ) :
    scaledEnergySmooth (n := n) u = conformalCoeff (n + 1) * weakEnergySmooth (n := n) u := by
  have hd : 2 < n + 1 := by omega
  rw [scaledEnergySmooth_def, weakEnergySmooth_def, weakFormSmooth_def]
  simp only [real_inner_self_eq_norm_sq, ← sq]
  linear_combination
    -(conformalCoeff_mul_invConformalCoeff hd) *
      (∫ x, (CovariantDerivative.leviCivitaConnection (𝓡∂ (n + 1)) M).scalarCurvature x *
        u x ^ 2 ∂TauCeti.riemannianVolume (𝓡∂ (n + 1)) M) -
    (conformalCoeff_mul_boundaryConformalCoeff hd) *
      (∫ y : ↥((𝓡∂ (n + 1)).boundary M), boundaryMeanCurvature y.2 * u y.1 ^ 2
        ∂TauCeti.riemannianVolume (𝓡 n) ↥((𝓡∂ (n + 1)).boundary M))

/-- **Green's identity for the Escobar conformal pair `(L_g^∘, B_g^∘)`**:
`∫_M u L_g^∘ v dV + ∫_{∂M} u B_g^∘ v dσ = N_g^∘(u, v)` for `u ∈ C¹(M)` and `v ∈ C²(M)`. -/
theorem green_identity_conformalPair {u v : M → ℝ}
    (hu : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) 1 u) (hv : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) 2 v) :
    ∫ x, u x * conformalLaplacian (n := n) v x ∂TauCeti.riemannianVolume (𝓡∂ (n + 1)) M +
        ∫ y : ↥((𝓡∂ (n + 1)).boundary M), u y.1 * conformalBoundaryOp (n := n) v y
          ∂TauCeti.riemannianVolume (𝓡 n) ↥((𝓡∂ (n + 1)).boundary M) =
      weakFormSmooth (n := n) u v := by
  let _ : IsManifold (𝓡∂ (n + 1)) 1 M := IsManifold.of_le (n := ∞) (by simp)
  have hG := integral_mul_laplaceBeltrami_eq_boundary_sub hu hv
  have hint_Δ : Integrable (fun x ↦ -(u x * laplaceBeltrami (𝓡∂ (n + 1)) v x))
      (TauCeti.riemannianVolume (𝓡∂ (n + 1)) M) :=
    (hu.continuous.mul (continuous_laplaceBeltrami hv)).neg.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_R : Integrable (fun x ↦ invConformalCoeff (n + 1) *
      ((CovariantDerivative.leviCivitaConnection (𝓡∂ (n + 1)) M).scalarCurvature x *
        (u x * v x))) (TauCeti.riemannianVolume (𝓡∂ (n + 1)) M) :=
    (continuous_const.mul
      ((CovariantDerivative.leviCivitaConnection (𝓡∂ (n + 1)) M).continuous_scalarCurvature.mul
        (hu.continuous.mul hv.continuous))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hN_cont : Continuous (fun y : ↥((𝓡∂ (n + 1)).boundary M) ↦
      inner ℝ (mgradient (𝓡∂ (n + 1)) v y.1) (unitOutwardNormal y.2)) := by
    have h1 : IsManifold (𝓡∂ (n + 1)) (1 + 1) M := by rw [one_add_one_eq_two]; infer_instance
    have hsub := contMDiff_boundaryInclusion (n := n) (M := M) (r := ∞) (by simp)
    have hgrad : ContMDiff (𝓡∂ (n + 1)) (𝓡∂ (n + 1)).tangent 1
        (T% (mgradient (𝓡∂ (n + 1)) v)) :=
      contMDiff_mgradient (n := 1) (by rwa [one_add_one_eq_two])
    exact (ContMDiff.inner_bundle (IB := 𝓡∂ (n + 1)) (n := (0 : ℕ∞ω))
      (F := EuclideanSpace ℝ (Fin (n + 1))) (E := fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)
      (b := Subtype.val) ((hgrad.comp (hsub.of_le (by simp))).of_le (by simp))
      (contMDiff_unitOutwardNormal.of_le (by simp))).continuous
  have hint_N : Integrable (fun y : ↥((𝓡∂ (n + 1)).boundary M) ↦
      u y.1 * inner ℝ (mgradient (𝓡∂ (n + 1)) v y.1) (unitOutwardNormal y.2))
      (TauCeti.riemannianVolume (𝓡 n) ↥((𝓡∂ (n + 1)).boundary M)) :=
    ((hu.continuous.comp continuous_subtype_val).mul hN_cont).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_H : Integrable (fun y : ↥((𝓡∂ (n + 1)).boundary M) ↦
      boundaryConformalCoeff (n + 1) * (boundaryMeanCurvature y.2 * (u y.1 * v y.1)))
      (TauCeti.riemannianVolume (𝓡 n) ↥((𝓡∂ (n + 1)).boundary M)) :=
    (continuous_const.mul (continuous_boundaryMeanCurvature_local.mul
      ((hu.continuous.comp continuous_subtype_val).mul
        (hv.continuous.comp continuous_subtype_val)))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hL : ∫ x, u x * conformalLaplacian (n := n) v x
      ∂TauCeti.riemannianVolume (𝓡∂ (n + 1)) M =
      -(∫ x, u x * laplaceBeltrami (𝓡∂ (n + 1)) v x ∂TauCeti.riemannianVolume (𝓡∂ (n + 1)) M) +
      invConformalCoeff (n + 1) *
        ∫ x, (CovariantDerivative.leviCivitaConnection (𝓡∂ (n + 1)) M).scalarCurvature x *
          (u x * v x) ∂TauCeti.riemannianVolume (𝓡∂ (n + 1)) M := by
    have hpt : (fun x ↦ u x * conformalLaplacian (n := n) v x) = fun x ↦
        -(u x * laplaceBeltrami (𝓡∂ (n + 1)) v x) + invConformalCoeff (n + 1) *
          ((CovariantDerivative.leviCivitaConnection (𝓡∂ (n + 1)) M).scalarCurvature x *
            (u x * v x)) := by ext x; simp only [conformalLaplacian_apply]; ring
    rw [hpt, integral_add hint_Δ hint_R, integral_neg, integral_const_mul]
  have hB : ∫ y : ↥((𝓡∂ (n + 1)).boundary M), u y.1 * conformalBoundaryOp (n := n) v y
      ∂TauCeti.riemannianVolume (𝓡 n) ↥((𝓡∂ (n + 1)).boundary M) =
      ∫ y : ↥((𝓡∂ (n + 1)).boundary M),
        u y.1 * inner ℝ (mgradient (𝓡∂ (n + 1)) v y.1) (unitOutwardNormal y.2)
          ∂TauCeti.riemannianVolume (𝓡 n) ↥((𝓡∂ (n + 1)).boundary M) +
      boundaryConformalCoeff (n + 1) *
        ∫ y : ↥((𝓡∂ (n + 1)).boundary M), boundaryMeanCurvature y.2 * (u y.1 * v y.1)
          ∂TauCeti.riemannianVolume (𝓡 n) ↥((𝓡∂ (n + 1)).boundary M) := by
    have hpt : (fun y : ↥((𝓡∂ (n + 1)).boundary M) ↦ u y.1 * conformalBoundaryOp (n := n) v y) =
        fun y ↦ u y.1 * inner ℝ (mgradient (𝓡∂ (n + 1)) v y.1) (unitOutwardNormal y.2) +
        boundaryConformalCoeff (n + 1) * (boundaryMeanCurvature y.2 * (u y.1 * v y.1)) := by
      ext y; simp only [conformalBoundaryOp_apply]; ring
    rw [hpt, integral_add hint_N hint_H, integral_const_mul]
  rw [hL, hB, weakFormSmooth_def]; linarith

/-- Smooth Escobar trace quotient `N_g^∘(u) / (∫_{∂M} |u|^q dσ)^{2/q}`. -/
def quotientSmooth (u : M → ℝ) : ℝ :=
  weakEnergySmooth (n := n) u /
    (∫ y : ↥((𝓡∂ (n + 1)).boundary M), |u y.1| ^ traceCritExp (n + 1)
      ∂TauCeti.riemannianVolume (𝓡 n) ↥((𝓡∂ (n + 1)).boundary M)) ^
      (2 / traceCritExp (n + 1))

theorem quotientSmooth_def (u : M → ℝ) :
    quotientSmooth (n := n) u = weakEnergySmooth (n := n) u /
      (∫ y : ↥((𝓡∂ (n + 1)).boundary M), |u y.1| ^ traceCritExp (n + 1)
        ∂TauCeti.riemannianVolume (𝓡 n) ↥((𝓡∂ (n + 1)).boundary M)) ^
        (2 / traceCritExp (n + 1)) := by rfl

theorem quotientSmooth_smul (hn : 2 ≤ n) {c : ℝ} (hc : c ≠ 0) (u : M → ℝ) :
    quotientSmooth (n := n) (c • u) = quotientSmooth (n := n) u := by
  have hq : 0 < traceCritExp (n + 1) := traceCritExp_pos (by omega)
  have hnum : weakEnergySmooth (n := n) (c • u) = c ^ 2 * weakEnergySmooth (n := n) u := by
    rw [weakEnergySmooth_def, weakEnergySmooth_def, weakFormSmooth_def, weakFormSmooth_def]
    simp only [Pi.smul_apply, smul_eq_mul, mgradient_smul, real_inner_smul_left,
      real_inner_smul_right]
    have h1 : (fun x ↦ c * (c * inner ℝ (mgradient (𝓡∂ (n + 1)) u x)
        (mgradient (𝓡∂ (n + 1)) u x))) =
        fun x ↦ c ^ 2 * inner ℝ (mgradient (𝓡∂ (n + 1)) u x) (mgradient (𝓡∂ (n + 1)) u x) := by
      ext x; ring
    have h2 : (fun x ↦ (CovariantDerivative.leviCivitaConnection (𝓡∂ (n + 1)) M).scalarCurvature x *
        (c * u x * (c * u x))) = fun x ↦ c ^ 2 *
        ((CovariantDerivative.leviCivitaConnection (𝓡∂ (n + 1)) M).scalarCurvature x *
          (u x * u x)) := by ext x; ring
    have h3 : (fun y : ↥((𝓡∂ (n + 1)).boundary M) ↦
        boundaryMeanCurvature y.2 * (c * u y.1 * (c * u y.1))) =
        fun y ↦ c ^ 2 * (boundaryMeanCurvature y.2 * (u y.1 * u y.1)) := by ext y; ring
    rw [h1, h2, h3, integral_const_mul, integral_const_mul, integral_const_mul]; ring
  have hden : (∫ y : ↥((𝓡∂ (n + 1)).boundary M), |(c • u) y.1| ^ traceCritExp (n + 1)
      ∂TauCeti.riemannianVolume (𝓡 n) ↥((𝓡∂ (n + 1)).boundary M)) =
      |c| ^ traceCritExp (n + 1) *
        ∫ y : ↥((𝓡∂ (n + 1)).boundary M), |u y.1| ^ traceCritExp (n + 1)
          ∂TauCeti.riemannianVolume (𝓡 n) ↥((𝓡∂ (n + 1)).boundary M) := by
    have hpt : (fun y : ↥((𝓡∂ (n + 1)).boundary M) ↦ |(c • u) y.1| ^ traceCritExp (n + 1)) =
        fun y ↦ |c| ^ traceCritExp (n + 1) * |u y.1| ^ traceCritExp (n + 1) := by
      ext y; simp only [Pi.smul_apply, smul_eq_mul, abs_mul]
      exact Real.mul_rpow (abs_nonneg c) (abs_nonneg (u y.1))
    rw [hpt, integral_const_mul]
  rw [quotientSmooth_def, quotientSmooth_def, hnum, hden,
    Real.mul_rpow (by positivity) (integral_nonneg fun _ ↦ by positivity),
    ← Real.rpow_mul (abs_nonneg c), mul_div_cancel₀ _ hq.ne', Real.rpow_two, sq_abs,
    mul_div_mul_left _ _ (pow_ne_zero 2 hc)]

end SmoothForms

end ConformalOperators

/-! ### `H¹` Boundary Trace, Weak Bilinear Form, Coercivity, and Sharp Escobar Constant -/

section SobolevTheory

open TauCeti.Manifold

/-- Weighted `L²` inner product `(f, g) ↦ ∫ w f g dμ` for continuous `w` on compact `α`. -/
private def weightedInnerL2 {α : Type*} [TopologicalSpace α] [CompactSpace α]
    [MeasurableSpace α] [BorelSpace α] (μ : Measure α) (w : C(α, ℝ)) :
    Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ →L[ℝ] ℝ := by
  have hbdd : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : α, |w x| ≤ C := by
    rcases isEmpty_or_nonempty α with hE | hNE
    · exact ⟨0, le_rfl, fun x ↦ (IsEmpty.false x).elim⟩
    · obtain ⟨x₀, _, hx₀⟩ :=
        isCompact_univ.exists_isMaxOn Set.univ_nonempty (map_continuous w).abs.continuousOn
      exact ⟨|w x₀|, abs_nonneg _, fun x ↦ hx₀ (mem_univ x)⟩
  let C := Classical.choose hbdd
  have hC : 0 ≤ C ∧ ∀ x : α, |w x| ≤ C := Classical.choose_spec hbdd
  have hint (f g : Lp ℝ 2 μ) : Integrable (fun x ↦ w x * (f x * g x)) μ := by
    have hfg : Integrable (fun x ↦ f x * g x) μ := by
      simpa only [RCLike.inner_apply, conj_trivial, mul_comm] using
        (L2.integrable_inner (𝕜 := ℝ) f g)
    refine (hfg.norm.const_mul C).mono' ((map_continuous w).aestronglyMeasurable.mul
      ((Lp.aestronglyMeasurable f).mul (Lp.aestronglyMeasurable g)))
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hC.2 x) (abs_nonneg _)
  refine LinearMap.mkContinuous₂
    { toFun := fun f ↦
        { toFun := fun g ↦ ∫ x, w x * (f x * g x) ∂μ
          map_add' := fun g₁ g₂ ↦ by
            have hae : (fun x ↦ w x * (f x * (g₁ + g₂ : Lp ℝ 2 μ) x)) =ᵐ[μ]
                fun x ↦ w x * (f x * g₁ x) + w x * (f x * g₂ x) := by
              filter_upwards [Lp.coeFn_add g₁ g₂] with x hx; simp only [hx, Pi.add_apply]; ring
            rw [integral_congr_ae hae, integral_add (hint f g₁) (hint f g₂)]
          map_smul' := fun r g ↦ by
            have hae : (fun x ↦ w x * (f x * (r • g : Lp ℝ 2 μ) x)) =ᵐ[μ]
                fun x ↦ r * (w x * (f x * g x)) := by
              filter_upwards [Lp.coeFn_smul r g] with x hx
              simp only [hx, Pi.smul_apply, smul_eq_mul]; ring
            rw [integral_congr_ae hae, integral_const_mul, RingHom.id_apply, smul_eq_mul] }
      map_add' := fun f₁ f₂ ↦ by
        ext g
        have hae : (fun x ↦ w x * ((f₁ + f₂ : Lp ℝ 2 μ) x * g x)) =ᵐ[μ]
            fun x ↦ w x * (f₁ x * g x) + w x * (f₂ x * g x) := by
          filter_upwards [Lp.coeFn_add f₁ f₂] with x hx; simp only [hx, Pi.add_apply]; ring
        exact (integral_congr_ae hae).trans (integral_add (hint f₁ g) (hint f₂ g))
      map_smul' := fun r f ↦ by
        ext g
        have hae : (fun x ↦ w x * ((r • f : Lp ℝ 2 μ) x * g x)) =ᵐ[μ]
            fun x ↦ r * (w x * (f x * g x)) := by
          filter_upwards [Lp.coeFn_smul r f] with x hx
          simp only [hx, Pi.smul_apply, smul_eq_mul]; ring
        exact (integral_congr_ae hae).trans (integral_const_mul r _) }
    C fun f g ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, Real.norm_eq_abs]
      have hfg : Integrable (fun x ↦ |f x| * |g x|) μ :=
        (L2.integrable_inner (𝕜 := ℝ) f g).abs.congr (Eventually.of_forall fun x ↦ by
          simp only [RCLike.inner_apply, conj_trivial, abs_mul, mul_comm])
      have h1 : |∫ x, w x * (f x * g x) ∂μ| ≤ C * ∫ x, |f x| * |g x| ∂μ :=
        calc |∫ x, w x * (f x * g x) ∂μ|
            ≤ ∫ x, |w x * (f x * g x)| ∂μ := by
                simpa only [Real.norm_eq_abs] using
                  norm_integral_le_integral_norm (fun x ↦ w x * (f x * g x))
          _ ≤ ∫ x, C * (|f x| * |g x|) ∂μ :=
                integral_mono (hint f g).abs (hfg.const_mul C) fun x ↦ by
                  rw [abs_mul, abs_mul]; exact mul_le_mul_of_nonneg_right (hC.2 x) (by positivity)
          _ = C * ∫ x, |f x| * |g x| ∂μ := integral_const_mul _ _
      have hcs : ∫ x, |f x| * |g x| ∂μ ≤ ‖f‖ * ‖g‖ := by
        let fa : Lp ℝ 2 μ := ((Lp.memLp f).norm).toLp (fun x ↦ ‖f x‖)
        let ga : Lp ℝ 2 μ := ((Lp.memLp g).norm).toLp (fun x ↦ ‖g x‖)
        have h := abs_real_inner_le_norm fa ga
        have hEq : ⟪fa, ga⟫_ℝ = ∫ x, |f x| * |g x| ∂μ := by
          rw [L2.inner_def]; refine integral_congr_ae ?_
          filter_upwards [MemLp.coeFn_toLp ((Lp.memLp f).norm),
            MemLp.coeFn_toLp ((Lp.memLp g).norm)] with x hfx hgx
          dsimp only [fa, ga]
          rw [RCLike.inner_apply, conj_trivial, hfx, hgx, Real.norm_eq_abs, Real.norm_eq_abs,
            mul_comm]
        have hnf : ‖fa‖ = ‖f‖ := by
          rw [Lp.norm_toLp, Lp.norm_def, eLpNorm_norm]; exact Lp.aestronglyMeasurable f
        have hng : ‖ga‖ = ‖g‖ := by
          rw [Lp.norm_toLp, Lp.norm_def, eLpNorm_norm]; exact Lp.aestronglyMeasurable g
        rw [hEq, abs_of_nonneg (integral_nonneg fun _ ↦ by positivity), hnf, hng] at h; exact h
      exact (h1.trans (mul_le_mul_of_nonneg_left hcs hC.1)).trans_eq (mul_assoc _ _ _).symm

/-- Boundedness of the `L²(∂M)` boundary trace on smooth functions `C^∞(M)` in the `H¹(M)` norm. -/
def HasBoundaryTraceL2 (n : ℕ) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
    [IsManifold (𝓡∂ (n + 1)) ∞ M]
    [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]
    [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (EuclideanSpace ℝ (Fin (n + 1)))
      (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin (n + 1)))
      (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)] : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ u : C^∞⟮𝓡∂ (n + 1), M; ℝ⟯,
    ∫ y : ↥((𝓡∂ (n + 1)).boundary M), u y.1 ^ 2
        ∂TauCeti.riemannianVolume (𝓡 n) ↥((𝓡∂ (n + 1)).boundary M) ≤
      C * ‖SobolevH1.ofSmooth u‖ ^ 2

/-- Boundedness of the critical `L^{2^*_∂}(∂M)` boundary trace on smooth functions `C^∞(M)`. -/
def HasCriticalBoundaryTrace (n : ℕ) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
    [IsManifold (𝓡∂ (n + 1)) ∞ M]
    [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]
    [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (EuclideanSpace ℝ (Fin (n + 1)))
      (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin (n + 1)))
      (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)] : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ u : C^∞⟮𝓡∂ (n + 1), M; ℝ⟯,
    (∫ y : ↥((𝓡∂ (n + 1)).boundary M), |u y.1| ^ traceCritExp (n + 1)
        ∂TauCeti.riemannianVolume (𝓡 n) ↥((𝓡∂ (n + 1)).boundary M)) ^
        (1 / traceCritExp (n + 1)) ≤
      C * ‖SobolevH1.ofSmooth u‖

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContMDiffRiemannianBundle (𝓡∂ (n + 1)) ∞ (EuclideanSpace ℝ (Fin (n + 1)))
    (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin (n + 1)))
    (fun x : M ↦ TangentSpace (𝓡∂ (n + 1)) x)]

theorem hasBoundaryTraceL2_iff :
    HasBoundaryTraceL2 n M ↔
      ∃ C : ℝ, 0 ≤ C ∧ ∀ u : C^∞⟮𝓡∂ (n + 1), M; ℝ⟯,
        ∫ y : ↥((𝓡∂ (n + 1)).boundary M), u y.1 ^ 2
            ∂TauCeti.riemannianVolume (𝓡 n) ↥((𝓡∂ (n + 1)).boundary M) ≤
          C * ‖SobolevH1.ofSmooth u‖ ^ 2 := by rfl

theorem hasCriticalBoundaryTrace_iff :
    HasCriticalBoundaryTrace n M ↔
      ∃ C : ℝ, 0 ≤ C ∧ ∀ u : C^∞⟮𝓡∂ (n + 1), M; ℝ⟯,
        (∫ y : ↥((𝓡∂ (n + 1)).boundary M), |u y.1| ^ traceCritExp (n + 1)
            ∂TauCeti.riemannianVolume (𝓡 n) ↥((𝓡∂ (n + 1)).boundary M)) ^
            (1 / traceCritExp (n + 1)) ≤
          C * ‖SobolevH1.ofSmooth u‖ := by rfl

private def preBoundaryTraceL2 (hTr : HasBoundaryTraceL2 n M) :
    PreSobolevH1 (𝓡∂ (n + 1)) M →L[ℝ]
      Lp ℝ 2 (TauCeti.riemannianVolume (𝓡 n) ↥((𝓡∂ (n + 1)).boundary M)) := by
  let C := Classical.choose hTr
  have hC := Classical.choose_spec hTr
  refine LinearMap.mkContinuous
    ((ContinuousMap.toLp 2 (TauCeti.riemannianVolume (𝓡 n) ↥((𝓡∂ (n + 1)).boundary M))
        ℝ).toLinearMap ∘ₗ
      { toFun := fun u ↦
          ⟨fun y ↦ PreSobolevH1.ofPreSobolevH1 u y.1,
            (map_continuous (PreSobolevH1.ofPreSobolevH1 u)).comp continuous_subtype_val⟩
        map_add' := fun u v ↦ by ext y; simp [map_add]
        map_smul' := fun r u ↦ by ext y; simp [map_smul] })
    (Real.sqrt C) fun u ↦ ?_
  obtain ⟨u, rfl⟩ := PreSobolevH1.toPreSobolevH1.surjective u
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)),
    mul_pow, Real.sq_sqrt hC.1, ← real_inner_self_eq_norm_sq]
  simp only [LinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.coe_coe,
    LinearMap.coe_mk, AddHom.coe_mk, PreSobolevH1.ofPreSobolevH1_toPreSobolevH1,
    ContinuousMap.inner_toLp, ContinuousMap.coe_mk, conj_trivial, ← sq]
  have hnorm : ‖PreSobolevH1.toPreSobolevH1 (I := 𝓡∂ (n + 1)) (M := M) u‖ =
      ‖SobolevH1.ofSmooth u‖ := by
    rw [SobolevH1.ofSmooth_apply, UniformSpace.Completion.norm_coe]
  rw [hnorm]; exact hC.2 u

/-- The canonical continuous linear boundary trace `Tr : H¹(M) →L[ℝ] L²(∂M)`. -/
def boundaryTraceL2 (hTr : HasBoundaryTraceL2 n M) :
    SobolevH1 (𝓡∂ (n + 1)) M →L[ℝ]
      Lp ℝ 2 (TauCeti.riemannianVolume (𝓡 n) ↥((𝓡∂ (n + 1)).boundary M)) :=
  (preBoundaryTraceL2 hTr).fromCompletion

@[simp]
theorem boundaryTraceL2_ofSmooth (hTr : HasBoundaryTraceL2 n M) (u : C^∞⟮𝓡∂ (n + 1), M; ℝ⟯) :
    boundaryTraceL2 hTr (SobolevH1.ofSmooth u) =
      ContinuousMap.toLp 2 (TauCeti.riemannianVolume (𝓡 n) ↥((𝓡∂ (n + 1)).boundary M)) ℝ
        ⟨fun y ↦ u y.1, (map_continuous u).comp continuous_subtype_val⟩ := by
  rw [boundaryTraceL2, SobolevH1.ofSmooth_apply, ContinuousLinearMap.fromCompletion_apply_coe,
    preBoundaryTraceL2]
  simp [LinearMap.mkContinuous_apply]

theorem boundaryTraceL2_ofSmooth_ae_eq (hTr : HasBoundaryTraceL2 n M)
    (u : C^∞⟮𝓡∂ (n + 1), M; ℝ⟯) :
    (boundaryTraceL2 hTr (SobolevH1.ofSmooth u) :
        ↥((𝓡∂ (n + 1)).boundary M) → ℝ) =ᵐ[TauCeti.riemannianVolume (𝓡 n)
        ↥((𝓡∂ (n + 1)).boundary M)]
      fun y ↦ u y.1 := by
  rw [boundaryTraceL2_ofSmooth hTr u]; exact ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) _ _

/-- The unit boundary `L^q` constraint slice `𝒮 = {u ∈ H¹(M) | ∫_{∂M} |Tr u|^q dσ = 1}`. -/
def constraintSlice (hTr : HasBoundaryTraceL2 n M) : Set (SobolevH1 (𝓡∂ (n + 1)) M) :=
  {u | ∫ y : ↥((𝓡∂ (n + 1)).boundary M), |boundaryTraceL2 hTr u y| ^ traceCritExp (n + 1)
      ∂TauCeti.riemannianVolume (𝓡 n) ↥((𝓡∂ (n + 1)).boundary M) = 1}

@[simp]
theorem mem_constraintSlice_iff (hTr : HasBoundaryTraceL2 n M) (u : SobolevH1 (𝓡∂ (n + 1)) M) :
    u ∈ constraintSlice hTr ↔
      ∫ y : ↥((𝓡∂ (n + 1)).boundary M), |boundaryTraceL2 hTr u y| ^ traceCritExp (n + 1)
        ∂TauCeti.riemannianVolume (𝓡 n) ↥((𝓡∂ (n + 1)).boundary M) = 1 := by rfl

/-- Continuous extension of the Escobar weak bilinear form `N_g^∘ : H¹(M) × H¹(M) → ℝ`. -/
def weakForm [T2Space M] (hTr : HasBoundaryTraceL2 n M) :
    SobolevH1 (𝓡∂ (n + 1)) M →L[ℝ] SobolevH1 (𝓡∂ (n + 1)) M →L[ℝ] ℝ :=
  let scalC : C(M, ℝ) :=
    ⟨(CovariantDerivative.leviCivitaConnection (𝓡∂ (n + 1)) M).scalarCurvature,
      (CovariantDerivative.leviCivitaConnection (𝓡∂ (n + 1)) M).continuous_scalarCurvature⟩
  let meanC : C(↥((𝓡∂ (n + 1)).boundary M), ℝ) :=
    ⟨fun y ↦ boundaryMeanCurvature y.2, continuous_boundaryMeanCurvature_local⟩
  SobolevH1.dirichletForm +
    invConformalCoeff (n + 1) •
      (weightedInnerL2 (TauCeti.riemannianVolume (𝓡∂ (n + 1)) M) scalC).bilinearComp
        SobolevH1.toLp SobolevH1.toLp +
    boundaryConformalCoeff (n + 1) •
      (weightedInnerL2 (TauCeti.riemannianVolume (𝓡 n) ↥((𝓡∂ (n + 1)).boundary M))
        meanC).bilinearComp (boundaryTraceL2 hTr) (boundaryTraceL2 hTr)

section WeakFormProps

variable [T2Space M]

theorem weakForm_apply (hTr : HasBoundaryTraceL2 n M) (u v : SobolevH1 (𝓡∂ (n + 1)) M) :
    weakForm hTr u v =
      SobolevH1.dirichletForm u v +
      invConformalCoeff (n + 1) *
        ∫ x, (CovariantDerivative.leviCivitaConnection (𝓡∂ (n + 1)) M).scalarCurvature x *
          (SobolevH1.toLp u x * SobolevH1.toLp v x) ∂TauCeti.riemannianVolume (𝓡∂ (n + 1)) M +
      boundaryConformalCoeff (n + 1) *
        ∫ y : ↥((𝓡∂ (n + 1)).boundary M), boundaryMeanCurvature y.2 *
          (boundaryTraceL2 hTr u y * boundaryTraceL2 hTr v y)
          ∂TauCeti.riemannianVolume (𝓡 n) ↥((𝓡∂ (n + 1)).boundary M) := by rfl

@[simp]
theorem weakForm_ofSmooth (hTr : HasBoundaryTraceL2 n M) (u v : C^∞⟮𝓡∂ (n + 1), M; ℝ⟯) :
    weakForm hTr (SobolevH1.ofSmooth u) (SobolevH1.ofSmooth v) = weakFormSmooth (n := n) u v := by
  rw [weakForm_apply, weakFormSmooth_def, SobolevH1.dirichletForm_ofSmooth]
  congr 1
  · congr 1; congr 1; refine integral_congr_ae ?_
    filter_upwards [SobolevH1.toLp_ofSmooth_ae_eq u, SobolevH1.toLp_ofSmooth_ae_eq v] with x hu hv
    rw [hu, hv]
  · congr 1; refine integral_congr_ae ?_
    filter_upwards [boundaryTraceL2_ofSmooth_ae_eq hTr u,
      boundaryTraceL2_ofSmooth_ae_eq hTr v] with y hu hv
    rw [hu, hv]

theorem weakForm_comm (hTr : HasBoundaryTraceL2 n M) (u v : SobolevH1 (𝓡∂ (n + 1)) M) :
    weakForm hTr u v = weakForm hTr v u := by
  rw [weakForm_apply, weakForm_apply, SobolevH1.dirichletForm_comm]
  simp only [mul_comm (SobolevH1.toLp u _) (SobolevH1.toLp v _),
    mul_comm (boundaryTraceL2 hTr u _) (boundaryTraceL2 hTr v _)]

/-- The diagonal Escobar weak energy `N_g^∘(u) = weakForm hTr u u` on `H¹(M)`. -/
def weakEnergy (hTr : HasBoundaryTraceL2 n M) (u : SobolevH1 (𝓡∂ (n + 1)) M) : ℝ :=
  weakForm hTr u u

theorem weakEnergy_def (hTr : HasBoundaryTraceL2 n M) :
    weakEnergy hTr = fun u ↦ weakForm hTr u u := by rfl

@[simp]
theorem weakEnergy_apply (hTr : HasBoundaryTraceL2 n M) (u : SobolevH1 (𝓡∂ (n + 1)) M) :
    weakEnergy hTr u = weakForm hTr u u := by rfl

theorem weakEnergy_ofSmooth (hTr : HasBoundaryTraceL2 n M) (u : C^∞⟮𝓡∂ (n + 1), M; ℝ⟯) :
    weakEnergy hTr (SobolevH1.ofSmooth u) = weakEnergySmooth (n := n) u :=
  weakForm_ofSmooth hTr u u

theorem weakEnergy_smul (hTr : HasBoundaryTraceL2 n M) (c : ℝ) (u : SobolevH1 (𝓡∂ (n + 1)) M) :
    weakEnergy hTr (c • u) = c ^ 2 * weakEnergy hTr u := by
  simp only [weakEnergy_apply, map_smul, smul_apply, smul_eq_mul, sq, mul_assoc]

theorem continuous_weakEnergy (hTr : HasBoundaryTraceL2 n M) : Continuous (weakEnergy hTr) :=
  (weakForm hTr).isBoundedBilinearMap.continuous.comp (continuous_id.prodMk continuous_id)

theorem weakEnergy_le_opNorm_mul_sq (hTr : HasBoundaryTraceL2 n M) (u : SobolevH1 (𝓡∂ (n + 1)) M) :
    weakEnergy hTr u ≤ ‖weakForm hTr‖ * ‖u‖ ^ 2 := by
  have h := (weakForm hTr).le_opNorm₂ u u; rw [Real.norm_eq_abs] at h
  exact (le_abs_self _).trans (by simpa [sq, mul_assoc] using h)

/-- Strict coercivity `(Y^+_∂)` of the Escobar weak bilinear form on `H¹(M)`. -/
def IsCoercive (hTr : HasBoundaryTraceL2 n M) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ u : SobolevH1 (𝓡∂ (n + 1)) M, c * ‖u‖ ^ 2 ≤ weakEnergy hTr u

theorem isCoercive_iff (hTr : HasBoundaryTraceL2 n M) :
    IsCoercive hTr ↔
      ∃ c : ℝ, 0 < c ∧ ∀ u : SobolevH1 (𝓡∂ (n + 1)) M, c * ‖u‖ ^ 2 ≤ weakEnergy hTr u := by rfl

/-- Strict coercivity on `H¹(M)` is equivalent to uniform coercivity on smooth functions. -/
theorem isCoercive_iff_smooth (hTr : HasBoundaryTraceL2 n M) :
    IsCoercive hTr ↔
      ∃ c : ℝ, 0 < c ∧ ∀ u : C^∞⟮𝓡∂ (n + 1), M; ℝ⟯,
        c * ‖SobolevH1.ofSmooth u‖ ^ 2 ≤ weakEnergySmooth (n := n) u := by
  constructor
  · rintro ⟨c, hc, h⟩
    exact ⟨c, hc, fun u ↦ by rw [← weakEnergy_ofSmooth hTr u]; exact h (SobolevH1.ofSmooth u)⟩
  · rintro ⟨c, hc, h⟩
    refine ⟨c, hc, fun w ↦ SobolevH1.induction_on w
      (isClosed_le (continuous_const.mul (continuous_norm.pow 2)) (continuous_weakEnergy hTr))
      fun u ↦ by rw [weakEnergy_ofSmooth hTr u]; exact h u⟩

theorem weakForm_pos_of_ne_zero {hTr : HasBoundaryTraceL2 n M} (hCoerc : IsCoercive hTr)
    {u : SobolevH1 (𝓡∂ (n + 1)) M} (hu : u ≠ 0) : 0 < weakEnergy hTr u := by
  obtain ⟨c, hc, h⟩ := hCoerc
  exact lt_of_lt_of_le (mul_pos hc (sq_pos_of_pos (norm_pos_iff.mpr hu))) (h u)

/-- The Escobar trace quotient on `H¹(M)`:
`Q_Esc(u) = N_g^∘(u) / (∫_{∂M} |Tr u|^q dσ)^{2/q}`. -/
def quotient (hTr : HasBoundaryTraceL2 n M) (u : SobolevH1 (𝓡∂ (n + 1)) M) : ℝ :=
  weakEnergy hTr u /
    (∫ y : ↥((𝓡∂ (n + 1)).boundary M), |boundaryTraceL2 hTr u y| ^ traceCritExp (n + 1)
      ∂TauCeti.riemannianVolume (𝓡 n) ↥((𝓡∂ (n + 1)).boundary M)) ^
      (2 / traceCritExp (n + 1))

theorem quotient_def (hTr : HasBoundaryTraceL2 n M) :
    quotient hTr = fun u ↦ weakEnergy hTr u /
      (∫ y : ↥((𝓡∂ (n + 1)).boundary M), |boundaryTraceL2 hTr u y| ^ traceCritExp (n + 1)
        ∂TauCeti.riemannianVolume (𝓡 n) ↥((𝓡∂ (n + 1)).boundary M)) ^
        (2 / traceCritExp (n + 1)) := by rfl

@[simp]
theorem quotient_apply (hTr : HasBoundaryTraceL2 n M) (u : SobolevH1 (𝓡∂ (n + 1)) M) :
    quotient hTr u = weakEnergy hTr u /
      (∫ y : ↥((𝓡∂ (n + 1)).boundary M), |boundaryTraceL2 hTr u y| ^ traceCritExp (n + 1)
        ∂TauCeti.riemannianVolume (𝓡 n) ↥((𝓡∂ (n + 1)).boundary M)) ^
        (2 / traceCritExp (n + 1)) := by rfl

theorem quotient_ofSmooth (hTr : HasBoundaryTraceL2 n M) (u : C^∞⟮𝓡∂ (n + 1), M; ℝ⟯) :
    quotient hTr (SobolevH1.ofSmooth u) = quotientSmooth (n := n) u := by
  rw [quotient_apply, quotientSmooth_def, weakEnergy_ofSmooth]
  congr 2; refine integral_congr_ae ?_
  filter_upwards [boundaryTraceL2_ofSmooth_ae_eq hTr u] with y hy; rw [hy]

theorem quotient_smul (hTr : HasBoundaryTraceL2 n M) (hn : 2 ≤ n) {c : ℝ} (hc : c ≠ 0)
    (u : SobolevH1 (𝓡∂ (n + 1)) M) : quotient hTr (c • u) = quotient hTr u := by
  have hq : 0 < traceCritExp (n + 1) := traceCritExp_pos (by omega)
  have hden : (∫ y : ↥((𝓡∂ (n + 1)).boundary M),
      |boundaryTraceL2 hTr (c • u) y| ^ traceCritExp (n + 1)
      ∂TauCeti.riemannianVolume (𝓡 n) ↥((𝓡∂ (n + 1)).boundary M)) =
      |c| ^ traceCritExp (n + 1) *
        ∫ y : ↥((𝓡∂ (n + 1)).boundary M), |boundaryTraceL2 hTr u y| ^ traceCritExp (n + 1)
          ∂TauCeti.riemannianVolume (𝓡 n) ↥((𝓡∂ (n + 1)).boundary M) := by
    have hae : (fun y : ↥((𝓡∂ (n + 1)).boundary M) ↦
        |boundaryTraceL2 hTr (c • u) y| ^ traceCritExp (n + 1)) =ᵐ[
          TauCeti.riemannianVolume (𝓡 n) ↥((𝓡∂ (n + 1)).boundary M)]
        fun y ↦ |c| ^ traceCritExp (n + 1) * |boundaryTraceL2 hTr u y| ^ traceCritExp (n + 1) := by
      rw [map_smul]; filter_upwards [Lp.coeFn_smul c (boundaryTraceL2 hTr u)] with y hy
      simp only [hy, Pi.smul_apply, smul_eq_mul, abs_mul]
      exact Real.mul_rpow (abs_nonneg c) (abs_nonneg _)
    rw [integral_congr_ae hae, integral_const_mul]
  rw [quotient_apply, quotient_apply, weakEnergy_smul, hden,
    Real.mul_rpow (Real.rpow_nonneg (abs_nonneg c) _) (integral_nonneg fun _ ↦ by positivity),
    ← Real.rpow_mul (abs_nonneg c), mul_div_cancel₀ _ hq.ne', Real.rpow_two, sq_abs,
    mul_div_mul_left _ _ (pow_ne_zero 2 hc)]

theorem quotient_eq_weakEnergy_of_mem_constraintSlice (hTr : HasBoundaryTraceL2 n M)
    {u : SobolevH1 (𝓡∂ (n + 1)) M} (hu : u ∈ constraintSlice hTr) :
    quotient hTr u = weakEnergy hTr u := by
  rw [quotient_apply, (mem_constraintSlice_iff hTr u).mp hu, Real.one_rpow, div_one]

/-- The sharp Escobar constant `C^*_Esc(M, g) = inf {Q_Esc(u) | ∫_{∂M} |Tr u|^q dσ > 0}`. -/
def sharpConstant (hTr : HasBoundaryTraceL2 n M) : ℝ :=
  sInf {r : ℝ | ∃ u : SobolevH1 (𝓡∂ (n + 1)) M,
    0 < ∫ y : ↥((𝓡∂ (n + 1)).boundary M), |boundaryTraceL2 hTr u y| ^ traceCritExp (n + 1)
      ∂TauCeti.riemannianVolume (𝓡 n) ↥((𝓡∂ (n + 1)).boundary M) ∧
    r = quotient hTr u}

theorem sharpConstant_def (hTr : HasBoundaryTraceL2 n M) :
    sharpConstant hTr =
      sInf {r : ℝ | ∃ u : SobolevH1 (𝓡∂ (n + 1)) M,
        0 < ∫ y : ↥((𝓡∂ (n + 1)).boundary M), |boundaryTraceL2 hTr u y| ^ traceCritExp (n + 1)
          ∂TauCeti.riemannianVolume (𝓡 n) ↥((𝓡∂ (n + 1)).boundary M) ∧
        r = quotient hTr u} := by rfl

/-- The Escobar deficit `δ_Esc(u) = Q_Esc(u) - C^*_Esc(M, g)`. -/
def deficit (hTr : HasBoundaryTraceL2 n M) (u : SobolevH1 (𝓡∂ (n + 1)) M) : ℝ :=
  quotient hTr u - sharpConstant hTr

theorem deficit_def (hTr : HasBoundaryTraceL2 n M) :
    deficit hTr = fun u ↦ quotient hTr u - sharpConstant hTr := by rfl

@[simp]
theorem deficit_apply (hTr : HasBoundaryTraceL2 n M) (u : SobolevH1 (𝓡∂ (n + 1)) M) :
    deficit hTr u = quotient hTr u - sharpConstant hTr := by rfl

end WeakFormProps

/-- Lifting the critical boundary trace bound from smooth functions to all of `H¹(M)` via Fatou's
lemma and density of `C^∞(M)` in `H¹(M)`. -/
theorem criticalBoundaryTrace_bound (hTr : HasBoundaryTraceL2 n M)
    (hCrit : HasCriticalBoundaryTrace n M) (hn : 2 ≤ n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : SobolevH1 (𝓡∂ (n + 1)) M,
      (∫ y : ↥((𝓡∂ (n + 1)).boundary M), |boundaryTraceL2 hTr u y| ^ traceCritExp (n + 1)
        ∂TauCeti.riemannianVolume (𝓡 n) ↥((𝓡∂ (n + 1)).boundary M)) ^
        (1 / traceCritExp (n + 1)) ≤ C * ‖u‖ := by
  obtain ⟨C, hC, hCbound⟩ := hCrit
  refine ⟨C, hC, fun u ↦ ?_⟩
  have hq : 0 < traceCritExp (n + 1) := traceCritExp_pos (by omega)
  let σ := TauCeti.riemannianVolume (𝓡 n) ↥((𝓡∂ (n + 1)).boundary M)
  obtain ⟨seq, hseq_mem, hseq_tend⟩ :=
    mem_closure_iff_seq_limit.mp (SobolevH1.denseRange_ofSmooth (I := 𝓡∂ (n + 1)) (M := M) u)
  choose φ hφ using hseq_mem
  have hφ_tend : Tendsto (fun k ↦ SobolevH1.ofSmooth (φ k)) atTop (𝓝 u) := by
    simpa [hφ] using hseq_tend
  obtain ⟨ns, hns_mono, hns_ae⟩ :=
    (tendstoInMeasure_of_tendsto_Lp
      ((boundaryTraceL2 hTr).continuous.continuousAt.tendsto.comp hφ_tend)).exists_seq_tendsto_ae
  have hφ_ae : ∀ᵐ y ∂σ, Tendsto (fun j ↦ φ (ns j) y.1) atTop (𝓝 (boundaryTraceL2 hTr u y)) := by
    have hall : ∀ᵐ y ∂σ, ∀ j : ℕ,
        boundaryTraceL2 hTr (SobolevH1.ofSmooth (φ (ns j))) y = φ (ns j) y.1 :=
      ae_all_iff.mpr fun j ↦ boundaryTraceL2_ofSmooth_ae_eq hTr (φ (ns j))
    filter_upwards [hns_ae, hall] with y hy hEq; simpa only [Function.comp_apply, hEq] using hy
  have hlint_le :
      ∫⁻ y, ENNReal.ofReal (|boundaryTraceL2 hTr u y| ^ traceCritExp (n + 1)) ∂σ ≤
        ENNReal.ofReal ((C * ‖u‖) ^ traceCritExp (n + 1)) :=
    calc ∫⁻ y, ENNReal.ofReal (|boundaryTraceL2 hTr u y| ^ traceCritExp (n + 1)) ∂σ
        ≤ ∫⁻ y, liminf (fun j ↦ ENNReal.ofReal (|φ (ns j) y.1| ^ traceCritExp (n + 1))) atTop
            ∂σ := lintegral_mono_ae (by
          filter_upwards [hφ_ae] with y hy
          exact ((ENNReal.continuous_ofReal.comp
            (continuous_abs.rpow_const fun _ ↦ Or.inr hq.le)).continuousAt.tendsto.comp
              hy).liminf_eq.ge)
      _ ≤ liminf (fun j ↦ ∫⁻ y, ENNReal.ofReal (|φ (ns j) y.1| ^ traceCritExp (n + 1)) ∂σ)
            atTop := lintegral_liminf_le' fun j ↦
          (ENNReal.continuous_ofReal.comp (((map_continuous (φ (ns j))).comp
            continuous_subtype_val).abs.rpow_const fun _ ↦ Or.inr hq.le)).aemeasurable
      _ ≤ liminf (fun j ↦ ENNReal.ofReal ((C * ‖SobolevH1.ofSmooth (φ (ns j))‖) ^
            traceCritExp (n + 1))) atTop := by
          refine liminf_le_liminf (Eventually.of_forall fun j ↦ ?_)
            (by isBoundedDefault) (by isBoundedDefault)
          have hcont_j : Continuous (fun y : ↥((𝓡∂ (n + 1)).boundary M) ↦
              |φ (ns j) y.1| ^ traceCritExp (n + 1)) :=
            ((map_continuous (φ (ns j))).comp continuous_subtype_val).abs.rpow_const
              fun _ ↦ Or.inr hq.le
          rw [← ofReal_integral_eq_lintegral_ofReal hcont_j.integrable_of_compactSpace
            (Eventually.of_forall fun _ ↦ by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have hpow := Real.rpow_le_rpow (by positivity) (hCbound (φ (ns j))) hq.le
          rwa [← Real.rpow_mul (integral_nonneg fun _ ↦ by positivity), one_div_mul_cancel hq.ne',
            Real.rpow_one] at hpow
      _ = ENNReal.ofReal ((C * ‖u‖) ^ traceCritExp (n + 1)) :=
          (((ENNReal.continuous_ofReal.comp ((continuous_const.mul continuous_id).rpow_const
            fun _ ↦ Or.inr hq.le)).continuousAt.tendsto).comp
            (hφ_tend.comp hns_mono.tendsto_atTop).norm).liminf_eq
  have hint_le : ∫ y, |boundaryTraceL2 hTr u y| ^ traceCritExp (n + 1) ∂σ ≤
      (C * ‖u‖) ^ traceCritExp (n + 1) := by
    have hmeas : AEStronglyMeasurable
        (fun y : ↥((𝓡∂ (n + 1)).boundary M) ↦ |boundaryTraceL2 hTr u y| ^ traceCritExp (n + 1))
        σ := by
      simpa only [Real.norm_eq_abs] using
        ((Lp.aestronglyMeasurable (boundaryTraceL2 hTr u)).norm.aemeasurable.pow_const
          (traceCritExp (n + 1))).aestronglyMeasurable
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ by positivity) hmeas]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) hlint_le
  have hfinal := Real.rpow_le_rpow (integral_nonneg fun _ ↦ by positivity) hint_le
    (one_div_nonneg.mpr hq.le)
  rwa [← Real.rpow_mul (mul_nonneg hC (norm_nonneg u)), mul_one_div_cancel hq.ne',
    Real.rpow_one] at hfinal

/-- **Strict positivity of the sharp Escobar constant**: under coercivity `(Y^+_∂)`, critical
trace boundedness, and nonempty boundary, `0 < C^*_Esc(M, g)`. -/
theorem sharpConstant_pos_of_coercive [T2Space M] {hTr : HasBoundaryTraceL2 n M}
    (hCoerc : IsCoercive hTr) (hCrit : HasCriticalBoundaryTrace n M)
    (hn : 2 ≤ n) (hbd : ((𝓡∂ (n + 1)).boundary M).Nonempty) :
    0 < sharpConstant hTr := by
  obtain ⟨c, hc, hcoerc⟩ := hCoerc
  obtain ⟨C, hC, hbound⟩ := criticalBoundaryTrace_bound hTr hCrit hn
  let σ := TauCeti.riemannianVolume (𝓡 n) ↥((𝓡∂ (n + 1)).boundary M)
  have hvol_pos : 0 < σ.real Set.univ := by
    have : Nonempty ↥((𝓡∂ (n + 1)).boundary M) := hbd.to_subtype
    exact ENNReal.toReal_pos (isOpen_univ.measure_pos σ Set.univ_nonempty).ne'
      (measure_ne_top σ Set.univ)
  have hone_pos : 0 < ∫ y : ↥((𝓡∂ (n + 1)).boundary M),
      |boundaryTraceL2 hTr (SobolevH1.ofSmooth (1 : C^∞⟮𝓡∂ (n + 1), M; ℝ⟯)) y| ^
        traceCritExp (n + 1) ∂σ := by
    have hae : (fun y : ↥((𝓡∂ (n + 1)).boundary M) ↦
        |boundaryTraceL2 hTr (SobolevH1.ofSmooth (1 : C^∞⟮𝓡∂ (n + 1), M; ℝ⟯)) y| ^
          traceCritExp (n + 1)) =ᵐ[σ] fun _ ↦ (1 : ℝ) := by
      filter_upwards [boundaryTraceL2_ofSmooth_ae_eq hTr (1 : C^∞⟮𝓡∂ (n + 1), M; ℝ⟯)] with y hy
      rw [hy]; simp
    rw [integral_congr_ae hae, integral_const, smul_eq_mul, mul_one]; exact hvol_pos
  have hC_pos : 0 < C := by
    by_contra hC0
    have hCz : C = 0 := le_antisymm (not_lt.mp hC0) hC
    have hb := hbound (SobolevH1.ofSmooth (1 : C^∞⟮𝓡∂ (n + 1), M; ℝ⟯))
    rw [hCz, zero_mul] at hb
    linarith [Real.rpow_pos_of_pos hone_pos (1 / traceCritExp (n + 1))]
  have hne : {r : ℝ | ∃ u : SobolevH1 (𝓡∂ (n + 1)) M,
      0 < ∫ y : ↥((𝓡∂ (n + 1)).boundary M), |boundaryTraceL2 hTr u y| ^ traceCritExp (n + 1) ∂σ ∧
      r = quotient hTr u}.Nonempty :=
    ⟨quotient hTr (SobolevH1.ofSmooth (1 : C^∞⟮𝓡∂ (n + 1), M; ℝ⟯)),
      SobolevH1.ofSmooth (1 : C^∞⟮𝓡∂ (n + 1), M; ℝ⟯), hone_pos, rfl⟩
  have hlb : c / C ^ 2 ≤ sharpConstant hTr := by
    rw [sharpConstant_def]; refine le_csInf hne ?_
    rintro r ⟨u, hu_pos, rfl⟩
    have hden_le : (∫ y : ↥((𝓡∂ (n + 1)).boundary M),
        |boundaryTraceL2 hTr u y| ^ traceCritExp (n + 1) ∂σ) ^ (2 / traceCritExp (n + 1)) ≤
        C ^ 2 * ‖u‖ ^ 2 := by
      have hsq := pow_le_pow_left₀ (Real.rpow_nonneg hu_pos.le _) (hbound u) 2
      rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul hu_pos.le] at hsq
      simpa only [Nat.cast_ofNat, one_div_mul_eq_div] using hsq
    rw [quotient_apply, div_le_div_iff₀ (pow_pos hC_pos 2) (Real.rpow_pos_of_pos hu_pos _)]
    calc c * (∫ y : ↥((𝓡∂ (n + 1)).boundary M),
            |boundaryTraceL2 hTr u y| ^ traceCritExp (n + 1) ∂σ) ^ (2 / traceCritExp (n + 1))
        ≤ c * (C ^ 2 * ‖u‖ ^ 2) := mul_le_mul_of_nonneg_left hden_le hc.le
      _ = C ^ 2 * (c * ‖u‖ ^ 2) := by ring
      _ ≤ C ^ 2 * weakEnergy hTr u := mul_le_mul_of_nonneg_left (hcoerc u) (sq_nonneg C)
      _ = weakEnergy hTr u * C ^ 2 := by ring
  exact lt_of_lt_of_le (div_pos hc (pow_pos hC_pos 2)) hlb

/-- Nonnegativity of the Escobar deficit on functions with positive boundary `L^q` integral. -/
theorem deficit_nonneg [T2Space M] {hTr : HasBoundaryTraceL2 n M}
    (hCoerc : IsCoercive hTr) {u : SobolevH1 (𝓡∂ (n + 1)) M}
    (hu_pos : 0 < ∫ y : ↥((𝓡∂ (n + 1)).boundary M),
      |boundaryTraceL2 hTr u y| ^ traceCritExp (n + 1)
        ∂TauCeti.riemannianVolume (𝓡 n) ↥((𝓡∂ (n + 1)).boundary M)) :
    0 ≤ deficit hTr u := by
  obtain ⟨c, hc, hcoerc⟩ := hCoerc
  rw [deficit_apply, sub_nonneg, sharpConstant_def]
  refine csInf_le ⟨0, ?_⟩ ⟨u, hu_pos, rfl⟩
  rintro r ⟨v, hv_pos, rfl⟩
  rw [quotient_apply]
  exact div_nonneg ((mul_nonneg hc.le (sq_nonneg _)).trans (hcoerc v))
    (Real.rpow_nonneg hv_pos.le _)

end SobolevTheory

/-! ### Constructive Non-Vacuity Witness on `FlatClosedBall n` -/

section FlatClosedBallWitness

open TauCeti.Manifold

private lemma norm_mgradient_flatClosedBallHalfNormSq_le_one (n : ℕ) (x : FlatClosedBall n) :
    ‖mgradient (𝓡∂ (n + 1)) (flatClosedBallHalfNormSq n) x‖ ≤ 1 := by
  let E := EuclideanSpace ℝ (Fin (n + 1))
  let _ : Fact (Module.finrank ℝ E = n + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hsmul : flatClosedBallHalfNormSq n = ((2 : ℝ)⁻¹ : ℝ) •
      ((fun z : E ↦ ‖z‖ ^ 2) ∘ flatClosedBallVal n) := by
    ext z; simp [flatClosedBallHalfNormSq_apply, div_eq_inv_mul]
  have hmg : NormedSpace.fromTangentSpace (flatClosedBallVal n x)
      (mgradient 𝓘(ℝ, E) (fun z : E ↦ ‖z‖ ^ 2) (flatClosedBallVal n x)) =
      (2 : ℝ) • flatClosedBallVal n x := by
    simp only [mgradient_norm_sq_model_space, NormedSpace.fromTangentSpace_apply, two_smul]
    exact two_nsmul (flatClosedBallVal n x)
  have hmf : NormedSpace.fromTangentSpace (flatClosedBallVal n x)
      (mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, E) (flatClosedBallVal n) x
        (mgradient (𝓡∂ (n + 1)) (flatClosedBallHalfNormSq n) x)) = flatClosedBallVal n x := by
    rw [hsmul, mgradient_smul, Pi.smul_apply, map_smul,
      (isLocalRiemannianIsometry_flatClosedBallVal n).mfderiv_mgradient_comp
        (((contDiff_norm_sq ℝ (n := 1)).contMDiff.mdifferentiable one_ne_zero) _), map_smul, hmg,
      smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
  rw [norm_eq_sqrt_real_inner, ← (isLocalRiemannianIsometry_flatClosedBallVal n).inner_mfderiv x,
    inner_tangentSpace_vectorSpace, hmf, ← norm_eq_sqrt_real_inner]
  exact norm_flatClosedBallVal_le n x

/-- Exact Rellich-type boundary-interior identity on `FlatClosedBall n`. -/
private lemma integral_sq_boundary_flatClosedBall (n : ℕ)
    (u : C^∞⟮𝓡∂ (n + 1), FlatClosedBall n; ℝ⟯) :
    ∫ y : ↥((𝓡∂ (n + 1)).boundary (FlatClosedBall n)), u y.1 ^ 2
        ∂TauCeti.riemannianVolume (𝓡 n) ↥((𝓡∂ (n + 1)).boundary (FlatClosedBall n)) =
      ((n + 1 : ℕ) : ℝ) *
        ∫ x, u x ^ 2 ∂TauCeti.riemannianVolume (𝓡∂ (n + 1)) (FlatClosedBall n) +
      2 * ∫ x, u x * inner ℝ (mgradient (𝓡∂ (n + 1)) u x)
          (mgradient (𝓡∂ (n + 1)) (flatClosedBallHalfNormSq n) x)
        ∂TauCeti.riemannianVolume (𝓡∂ (n + 1)) (FlatClosedBall n) := by
  let _ : IsManifold (𝓡∂ (n + 1)) 1 (FlatClosedBall n) := IsManifold.of_le (n := ∞) (by simp)
  have hu1 : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) 1 (u : FlatClosedBall n → ℝ) :=
    u.contMDiff.of_le (by simp)
  have hv : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) 2 (flatClosedBallHalfNormSq n) :=
    (contMDiff_flatClosedBallHalfNormSq n).of_le (by simp)
  have hG := integral_mul_laplaceBeltrami_add_inner_mgradient_eq_boundary (hu1.pow 2) hv
  have hmgrad_sq (x : FlatClosedBall n) :
      mgradient (𝓡∂ (n + 1)) (fun z ↦ u z ^ 2) x = (2 * u x) • mgradient (𝓡∂ (n + 1)) u x := by
    have hmul : (fun z ↦ u z ^ 2) = (u : FlatClosedBall n → ℝ) * (u : FlatClosedBall n → ℝ) := by
      ext z; simp [sq]
    have hmd := hu1.mdifferentiable one_ne_zero
    rw [hmul, mgradient_mul hmd hmd]; dsimp only; rw [two_mul, add_smul]
  have hL_pt : (fun x ↦ u x ^ 2 * laplaceBeltrami (𝓡∂ (n + 1)) (flatClosedBallHalfNormSq n) x +
      inner ℝ (mgradient (𝓡∂ (n + 1)) (fun z ↦ u z ^ 2) x)
        (mgradient (𝓡∂ (n + 1)) (flatClosedBallHalfNormSq n) x)) =
      fun x ↦ ((n + 1 : ℕ) : ℝ) * u x ^ 2 +
        2 * (u x * inner ℝ (mgradient (𝓡∂ (n + 1)) u x)
          (mgradient (𝓡∂ (n + 1)) (flatClosedBallHalfNormSq n) x)) := by
    ext x; rw [laplaceBeltrami_flatClosedBallHalfNormSq, hmgrad_sq, real_inner_smul_left]; ring
  have hR_pt : (fun y : ↥((𝓡∂ (n + 1)).boundary (FlatClosedBall n)) ↦
      u y.1 ^ 2 * inner ℝ (mgradient (𝓡∂ (n + 1)) (flatClosedBallHalfNormSq n) y.1)
        (unitOutwardNormal y.2)) = fun y ↦ u y.1 ^ 2 := by
    ext y; rw [inner_mgradient_flatClosedBallHalfNormSq_unitOutwardNormal y.2, mul_one]
  rw [hL_pt, hR_pt] at hG
  have hint1 : Integrable (fun x : FlatClosedBall n ↦ ((n + 1 : ℕ) : ℝ) * u x ^ 2)
      (TauCeti.riemannianVolume (𝓡∂ (n + 1)) (FlatClosedBall n)) :=
    (continuous_const.mul ((map_continuous u).pow 2)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint2 : Integrable (fun x : FlatClosedBall n ↦
      2 * (u x * inner ℝ (mgradient (𝓡∂ (n + 1)) u x)
        (mgradient (𝓡∂ (n + 1)) (flatClosedBallHalfNormSq n) x)))
      (TauCeti.riemannianVolume (𝓡∂ (n + 1)) (FlatClosedBall n)) :=
    (continuous_const.mul ((map_continuous u).mul
      (continuous_inner_mgradient hu1 (hv.of_le (by simp))))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [integral_add hint1 hint2, integral_const_mul, integral_const_mul] at hG; exact hG.symm

/-- Parameterized Young bound for the radial cross term on `FlatClosedBall n`. -/
private lemma abs_two_mul_cross_le_flatClosedBall (n : ℕ)
    (u : C^∞⟮𝓡∂ (n + 1), FlatClosedBall n; ℝ⟯) {ε : ℝ} (hε : 0 < ε) :
    |2 * ∫ x, u x * inner ℝ (mgradient (𝓡∂ (n + 1)) u x)
        (mgradient (𝓡∂ (n + 1)) (flatClosedBallHalfNormSq n) x)
        ∂TauCeti.riemannianVolume (𝓡∂ (n + 1)) (FlatClosedBall n)| ≤
      ε * ∫ x, u x ^ 2 ∂TauCeti.riemannianVolume (𝓡∂ (n + 1)) (FlatClosedBall n) +
      ε⁻¹ * ∫ x, ‖mgradient (𝓡∂ (n + 1)) u x‖ ^ 2
        ∂TauCeti.riemannianVolume (𝓡∂ (n + 1)) (FlatClosedBall n) := by
  let _ : IsManifold (𝓡∂ (n + 1)) 1 (FlatClosedBall n) := IsManifold.of_le (n := ∞) (by simp)
  have hu1 : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) 1 (u : FlatClosedBall n → ℝ) :=
    u.contMDiff.of_le (by simp)
  have hv1 : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) 1 (flatClosedBallHalfNormSq n) :=
    (contMDiff_flatClosedBallHalfNormSq n).of_le (by simp)
  have hiu : Integrable (fun x : FlatClosedBall n ↦ ε * u x ^ 2)
      (TauCeti.riemannianVolume (𝓡∂ (n + 1)) (FlatClosedBall n)) :=
    (continuous_const.mul ((map_continuous u).pow 2)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hig : Integrable (fun x : FlatClosedBall n ↦ ε⁻¹ * ‖mgradient (𝓡∂ (n + 1)) u x‖ ^ 2)
      (TauCeti.riemannianVolume (𝓡∂ (n + 1)) (FlatClosedBall n)) :=
    (continuous_const.mul ((continuous_norm_mgradient hu1).pow 2)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hic : Integrable (fun x : FlatClosedBall n ↦
      2 * (u x * inner ℝ (mgradient (𝓡∂ (n + 1)) u x)
        (mgradient (𝓡∂ (n + 1)) (flatClosedBallHalfNormSq n) x)))
      (TauCeti.riemannianVolume (𝓡∂ (n + 1)) (FlatClosedBall n)) :=
    (continuous_const.mul ((map_continuous u).mul
      (continuous_inner_mgradient hu1 hv1))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul, ← integral_add hiu hig]
  refine (show |∫ x, 2 * (u x * inner ℝ (mgradient (𝓡∂ (n + 1)) u x)
      (mgradient (𝓡∂ (n + 1)) (flatClosedBallHalfNormSq n) x))
      ∂TauCeti.riemannianVolume (𝓡∂ (n + 1)) (FlatClosedBall n)| ≤
      ∫ x, |2 * (u x * inner ℝ (mgradient (𝓡∂ (n + 1)) u x)
        (mgradient (𝓡∂ (n + 1)) (flatClosedBallHalfNormSq n) x))|
      ∂TauCeti.riemannianVolume (𝓡∂ (n + 1)) (FlatClosedBall n) by
    simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
      (fun x : FlatClosedBall n ↦ 2 * (u x * inner ℝ (mgradient (𝓡∂ (n + 1)) u x)
        (mgradient (𝓡∂ (n + 1)) (flatClosedBallHalfNormSq n) x)))).trans
      (integral_mono hic.abs (hiu.add hig) fun x ↦ ?_)
  set a : ℝ := |u x|
  set b : ℝ := ‖mgradient (𝓡∂ (n + 1)) u x‖
  have hcs : |inner ℝ (mgradient (𝓡∂ (n + 1)) u x)
      (mgradient (𝓡∂ (n + 1)) (flatClosedBallHalfNormSq n) x)| ≤ b := by
    simpa [mul_one] using (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (norm_mgradient_flatClosedBallHalfNormSq_le_one n x)
        (norm_nonneg (mgradient (𝓡∂ (n + 1)) u x)))
  have habs : |2 * (u x * inner ℝ (mgradient (𝓡∂ (n + 1)) u x)
      (mgradient (𝓡∂ (n + 1)) (flatClosedBallHalfNormSq n) x))| ≤ 2 * (a * b) := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcs (abs_nonneg _)) (by positivity)
  have hsq : 0 ≤ (ε * a - b) ^ 2 / ε := by positivity
  have heq : ε * u x ^ 2 + ε⁻¹ * b ^ 2 - 2 * (a * b) = (ε * a - b) ^ 2 / ε := by
    rw [show u x ^ 2 = a ^ 2 from (sq_abs (u x)).symm]; field_simp [hε.ne']; ring
  linarith

/-- Constructive `L²(∂B^{n+1})` boundary trace inequality on `FlatClosedBall n`. -/
theorem hasBoundaryTraceL2_flatClosedBall (n : ℕ) :
    HasBoundaryTraceL2 n (FlatClosedBall n) := by
  refine ⟨((n + 2 : ℕ) : ℝ), by positivity, fun u ↦ ?_⟩
  rw [integral_sq_boundary_flatClosedBall n u, SobolevH1.norm_ofSmooth_sq]
  have hcross := (le_abs_self _).trans (abs_two_mul_cross_le_flatClosedBall n u one_pos)
  set Iu := ∫ x, u x ^ 2 ∂TauCeti.riemannianVolume (𝓡∂ (n + 1)) (FlatClosedBall n)
  set Ig := ∫ x, ‖mgradient (𝓡∂ (n + 1)) u x‖ ^ 2
    ∂TauCeti.riemannianVolume (𝓡∂ (n + 1)) (FlatClosedBall n)
  have hIg_le : Ig ≤ ((n + 2 : ℕ) : ℝ) * Ig := by
    simpa using mul_le_mul_of_nonneg_right
      (by exact_mod_cast (by omega : 1 ≤ n + 2) : (1 : ℝ) ≤ ((n + 2 : ℕ) : ℝ))
      (integral_nonneg fun _ ↦ sq_nonneg _ : 0 ≤ Ig)
  have hnat : ((n + 2 : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
  simp only [inv_one, one_mul] at hcross; rw [hnat] at hIg_le ⊢; linarith

/-- On `FlatClosedBall n` (`n ≥ 2`), the Escobar weak energy is strictly coercive with `c = 1/2`. -/
theorem isCoercive_flatClosedBall {n : ℕ} (hn : 2 ≤ n) :
    IsCoercive (hasBoundaryTraceL2_flatClosedBall n) := by
  rw [isCoercive_iff_smooth]
  refine ⟨(1 : ℝ) / 2, by positivity, fun u ↦ ?_⟩
  have hnR : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hn0 : (n : ℝ) ≠ 0 := by linarith
  have hE : weakEnergySmooth (n := n) u =
      ∫ x, ‖mgradient (𝓡∂ (n + 1)) u x‖ ^ 2
        ∂TauCeti.riemannianVolume (𝓡∂ (n + 1)) (FlatClosedBall n) +
      (((n : ℝ) - 1) / 2) *
        ∫ y : ↥((𝓡∂ (n + 1)).boundary (FlatClosedBall n)), u y.1 ^ 2
          ∂TauCeti.riemannianVolume (𝓡 n) ↥((𝓡∂ (n + 1)).boundary (FlatClosedBall n)) := by
    rw [weakEnergySmooth_def, weakFormSmooth_def, boundaryConformalCoeff_def]
    simp only [real_inner_self_eq_norm_sq, scalarCurvature_flatClosedBall_eq_zero, zero_mul,
      integral_zero, mul_zero, add_zero, boundaryMeanCurvature_flatClosedBall, ← sq,
      integral_const_mul, Nat.cast_add, Nat.cast_one]
    have hcoeff : (((n : ℝ) + 1 - 2) / (2 * ((n : ℝ) + 1 - 1))) * (n : ℝ) =
        ((n : ℝ) - 1) / 2 := by
      field_simp [hn0]; ring
    rw [← mul_assoc, hcoeff]
  rw [SobolevH1.norm_ofSmooth_sq, hE]
  have hrel := integral_sq_boundary_flatClosedBall n u
  have hε : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) / 2 := by positivity
  have hneg := (neg_le_abs _).trans (abs_two_mul_cross_le_flatClosedBall n u hε)
  rw [inv_div] at hneg
  set Iu := ∫ x, u x ^ 2 ∂TauCeti.riemannianVolume (𝓡∂ (n + 1)) (FlatClosedBall n)
  set Ig := ∫ x, ‖mgradient (𝓡∂ (n + 1)) u x‖ ^ 2
    ∂TauCeti.riemannianVolume (𝓡∂ (n + 1)) (FlatClosedBall n)
  set Ib := ∫ y : ↥((𝓡∂ (n + 1)).boundary (FlatClosedBall n)), u y.1 ^ 2
    ∂TauCeti.riemannianVolume (𝓡 n) ↥((𝓡∂ (n + 1)).boundary (FlatClosedBall n))
  have hnp3 : (3 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
  have hIu_le : (1 / 2 : ℝ) * Iu ≤ (((n + 1 : ℕ) : ℝ) / 4) * Iu := by
    have hIu0 : 0 ≤ Iu := integral_nonneg fun _ ↦ sq_nonneg _
    nlinarith
  have hIg_le : (1 / ((n + 1 : ℕ) : ℝ)) * Ig ≤ (1 / 2 : ℝ) * Ig := by
    have hIg0 : 0 ≤ Ig := integral_nonneg fun _ ↦ sq_nonneg _
    have hdiv : 1 / ((n + 1 : ℕ) : ℝ) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    exact mul_le_mul_of_nonneg_right hdiv hIg0
  have hIb_le : (1 / 2 : ℝ) * Ib ≤ (((n : ℝ) - 1) / 2) * Ib := by
    have hIb0 : 0 ≤ Ib := integral_nonneg fun _ ↦ sq_nonneg _
    nlinarith
  have hhalf : ((n + 1 : ℕ) : ℝ) * Iu - (((n + 1 : ℕ) : ℝ) / 2) * Iu =
      (((n + 1 : ℕ) : ℝ) / 2) * Iu := by ring
  have hbound : (((n + 1 : ℕ) : ℝ) / 2) * Iu ≤ Ib + (2 / ((n + 1 : ℕ) : ℝ)) * Ig := by
    linarith
  have hbound_half : (((n + 1 : ℕ) : ℝ) / 4) * Iu ≤
      (1 / 2 : ℝ) * Ib + (1 / ((n + 1 : ℕ) : ℝ)) * Ig := by
    have hmul := mul_le_mul_of_nonneg_left hbound (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have hL : (1 / 2 : ℝ) * ((((n + 1 : ℕ) : ℝ) / 2) * Iu) = (((n + 1 : ℕ) : ℝ) / 4) * Iu := by
      ring
    have hR : (1 / 2 : ℝ) * (Ib + (2 / ((n + 1 : ℕ) : ℝ)) * Ig) =
        (1 / 2 : ℝ) * Ib + (1 / ((n + 1 : ℕ) : ℝ)) * Ig := by
      ring
    rwa [hL, hR] at hmul
  linarith

/-- On `FlatClosedBall n`, `L_g^∘ 1 = 0` everywhere. -/
theorem conformalLaplacian_one_flatClosedBall (n : ℕ) (x : FlatClosedBall n) :
    conformalLaplacian (n := n) (fun _ : FlatClosedBall n ↦ (1 : ℝ)) x = 0 := by
  rw [conformalLaplacian_const, scalarCurvature_flatClosedBall_eq_zero]; ring

/-- On `FlatClosedBall n` (`n ≥ 1`), `B_g^∘ 1 = (n - 1) / 2` along `∂B^{n+1}`. -/
theorem conformalBoundaryOp_one_flatClosedBall {n : ℕ} (hn : 1 ≤ n)
    (y : ↥((𝓡∂ (n + 1)).boundary (FlatClosedBall n))) :
    conformalBoundaryOp (n := n) (fun _ : FlatClosedBall n ↦ (1 : ℝ)) y =
      ((n : ℝ) - 1) / 2 := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [conformalBoundaryOp_const, boundaryConformalCoeff_def,
    boundaryMeanCurvature_flatClosedBall y.2]
  push_cast; field_simp [hn0]; ring

/-- Exact smooth Escobar energy of the constant function `1` on `FlatClosedBall n` (`n ≥ 1`). -/
theorem weakEnergySmooth_one_flatClosedBall {n : ℕ} (hn : 1 ≤ n) :
    weakEnergySmooth (n := n) (fun _ : FlatClosedBall n ↦ (1 : ℝ)) =
      (((n : ℝ) - 1) / 2) *
        (TauCeti.riemannianVolume (𝓡 n)
          ↥((𝓡∂ (n + 1)).boundary (FlatClosedBall n))).real Set.univ := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [weakEnergySmooth_def, weakFormSmooth_def, boundaryConformalCoeff_def]
  simp only [mgradient_const, Pi.zero_apply, inner_zero_right, integral_zero,
    scalarCurvature_flatClosedBall_eq_zero, mul_zero, zero_add,
    boundaryMeanCurvature_flatClosedBall, mul_one, integral_const, smul_eq_mul,
    Nat.cast_add, Nat.cast_one]
  field_simp [hn0]; ring

/-- Non-vacuity witness: on `FlatClosedBall n` (`n ≥ 2`), the smooth Escobar quotient of `1`
is strictly positive. -/
theorem quotientSmooth_one_flatClosedBall_pos {n : ℕ} (hn : 2 ≤ n) :
    0 < quotientSmooth (n := n) (fun _ : FlatClosedBall n ↦ (1 : ℝ)) := by
  let _ : IsManifold (𝓡∂ (n + 1)) 1 (FlatClosedBall n) := IsManifold.of_le (n := ∞) (by simp)
  rw [quotientSmooth_def, weakEnergySmooth_one_flatClosedBall (by omega)]
  let σ := TauCeti.riemannianVolume (𝓡 n) ↥((𝓡∂ (n + 1)).boundary (FlatClosedBall n))
  have : Nonempty ↥((𝓡∂ (n + 1)).boundary (FlatClosedBall n)) :=
    (boundary_flatClosedBall_nonempty n).to_subtype
  have hvol_pos : 0 < σ.real Set.univ :=
    ENNReal.toReal_pos (isOpen_univ.measure_pos σ Set.univ_nonempty).ne'
      (measure_ne_top σ Set.univ)
  have hnR : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hcoef : 0 < ((n : ℝ) - 1) / 2 := by linarith
  have hden_pos : 0 < (∫ _ : ↥((𝓡∂ (n + 1)).boundary (FlatClosedBall n)),
      |(1 : ℝ)| ^ traceCritExp (n + 1) ∂σ) ^ (2 / traceCritExp (n + 1)) := by
    simp only [abs_one, Real.one_rpow, integral_const, smul_eq_mul, mul_one]
    exact Real.rpow_pos_of_pos hvol_pos _
  exact div_pos (mul_pos hcoef hvol_pos) hden_pos

end FlatClosedBallWitness

end PaperLib.Escobar

end
