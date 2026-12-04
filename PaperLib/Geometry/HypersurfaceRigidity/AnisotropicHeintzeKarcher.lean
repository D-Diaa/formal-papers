module

public import PaperLib.Geometry.HypersurfaceRigidity.AnisotropicSecondMinkowski

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.NormDet
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
import TauCeti.Analysis.InnerProductSpace.NormDet
import TauCeti.MeasureTheory.Function.AreaFormula.Graph
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Anisotropic Heintze–Karcher Volume Squeeze and Wulff Rigidity

Establishes the `(n + 1)`-dimensional boundary-chart Jacobian formula for the inward Cahn–Hoffman
map `Φ(x, s) = x - s • Ξ(x)`, the anisotropic Heintze–Karcher volume squeeze via the first and
second Minkowski integral identities, and the core constant-anisotropic-mean-curvature Wulff
rigidity theorem `anisotropic_alexandrov_core`.

## Main declarations

* `HypersurfaceRigidity.anisotropic_alexandrov_core`:
  every connected `C^2` bounded domain `Ω ⊆ ℝ^{n+1}` (`1 ≤ n`) with constant anisotropic mean
  curvature is an open Wulff shape `{x | dualNorm F (x - x₀) < t}` (`t > 0`) whose closure equals
  `wulffShape F x₀ t`.
-/

@[expose] public section

namespace HypersurfaceRigidity

open Filter Function MeasureTheory Metric Module Set
open scoped ContDiff ENNReal NNReal Pointwise Topology

local notation "Euc[" d "]" => EuclideanSpace ℝ (Fin d)
local notation "e[" i "]" => EuclideanSpace.single i (1 : ℝ)

/-! ### 1. Ambient Weingarten Determinant and Inward Cahn–Hoffman Chart Jacobian -/

section ChartJacobian

private lemma inner_eq_zero_of_mem_orth {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u v : E} (hv : v ∈ (ℝ ∙ u)ᗮ) : inner ℝ u v = 0 := by
  rw [real_inner_comm]
  exact Submodule.mem_orthogonal_singleton_iff_inner_left.mp hv

private lemma mem_orth_sub_inner_smul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u : E} (hu : ‖u‖ = 1) (y : E) : y - inner ℝ u y • u ∈ (ℝ ∙ u)ᗮ := by
  rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, hu, one_pow, mul_one, real_inner_comm, sub_self]

private lemma affineIsometryEquiv_eq_add {P Q : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    (e : P ≃ᵃⁱ[ℝ] Q) (y : P) : e y = e.linearIsometryEquiv y + e 0 := by
  have h := e.map_vadd (0 : P) y
  rwa [vadd_eq_add, add_zero, vadd_eq_add] at h

private lemma affineIsometryEquiv_hasFDerivAt {P Q : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    (e : P ≃ᵃⁱ[ℝ] Q) (x : P) :
    HasFDerivAt e e.linearIsometryEquiv.toContinuousLinearEquiv.toContinuousLinearMap x := by
  have heq : (e : P → Q) = fun y ↦
      e.linearIsometryEquiv.toContinuousLinearEquiv.toContinuousLinearMap y + e 0 :=
    funext fun y ↦ affineIsometryEquiv_eq_add e y
  rw [heq]
  exact e.linearIsometryEquiv.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.add_const
    (e 0)

private lemma affineIsometryEquiv_contDiff {P Q : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    {k : WithTop ℕ∞} (e : P ≃ᵃⁱ[ℝ] Q) : ContDiff ℝ k e := by
  have heq : (e : P → Q) = fun y ↦
      e.linearIsometryEquiv.toContinuousLinearEquiv.toContinuousLinearMap y + e 0 :=
    funext fun y ↦ affineIsometryEquiv_eq_add e y
  rw [heq]
  exact e.linearIsometryEquiv.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.add
    contDiff_const

private lemma normalGraphEmbedding_eq {V : Type*} (g : V → ℝ) (y : V) :
    TauCeti.normalGraphEmbedding g y = WithLp.toLp 2 (g y, y) :=
  WithLp.ofLp_injective 2
    (Prod.ext (TauCeti.normalGraphEmbedding_fst g y) (TauCeti.normalGraphEmbedding_snd g y))

private lemma continuous_normalGraphEmbedding {V : Type*} [NormedAddCommGroup V]
    {g : V → ℝ} (hg : Continuous g) :
    Continuous (TauCeti.normalGraphEmbedding g) := by
  have h : TauCeti.normalGraphEmbedding g = fun y ↦ WithLp.toLp 2 (g y, y) :=
    funext (normalGraphEmbedding_eq g)
  rw [h]
  exact (WithLp.homeomorphProd 2 ℝ V).symm.continuous.comp (hg.prodMk continuous_id)

private noncomputable def orthProjCLM {n : ℕ} (u : Euc[n + 1]) : Euc[n + 1] →L[ℝ] Euc[n + 1] :=
  ContinuousLinearMap.id ℝ Euc[n + 1] - (innerSL ℝ u).smulRight u

private noncomputable def ambWeingartenDet {n : ℕ} (N : Euc[n + 1] → Euc[n + 1])
    (L : Euc[n + 1] → Euc[n + 1] →L[ℝ] Euc[n + 1]) (x : Euc[n + 1]) (s : ℝ) : ℝ :=
  (ContinuousLinearMap.id ℝ Euc[n + 1] -
    s • ((orthProjCLM (N x)).comp ((L x).comp (orthProjCLM (N x))))).det

private lemma continuous_ambWeingartenDet {n : ℕ} {N : Euc[n + 1] → Euc[n + 1]}
    {L : Euc[n + 1] → Euc[n + 1] →L[ℝ] Euc[n + 1]} (hN : Continuous N) (hL : Continuous L) :
    Continuous (fun q : Euc[n + 1] × ℝ ↦ ambWeingartenDet N L q.1 q.2) := by
  let b := (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis
  have heq : ∀ q : Euc[n + 1] × ℝ,
      ambWeingartenDet N L q.1 q.2 =
        (Matrix.of fun i j : Fin (n + 1) ↦
          inner ℝ e[i]
            ((ContinuousLinearMap.id ℝ Euc[n + 1] -
              q.2 • ((orthProjCLM (N q.1)).comp ((L q.1).comp (orthProjCLM (N q.1))))) e[j])).det :=
    fun q ↦ by
      dsimp [ambWeingartenDet]
      rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix b]
      congr 1; ext i j
      rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
        OrthonormalBasis.repr_apply_apply, OrthonormalBasis.coe_toBasis,
        EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_apply, Matrix.of_apply,
        ContinuousLinearMap.coe_coe]
  simp_rw [heq]
  refine Continuous.matrix_det (continuous_matrix fun i j ↦ ?_)
  have hp1 : Continuous (fun q : Euc[n + 1] × ℝ ↦ orthProjCLM (N q.1) e[j]) := by
    change Continuous (fun q : Euc[n + 1] × ℝ ↦ e[j] - inner ℝ (N q.1) e[j] • N q.1)
    exact (continuous_const (y := e[j])).sub
      ((Continuous.inner (𝕜 := ℝ) (hN.comp continuous_fst) (continuous_const (y := e[j]))).smul
        (hN.comp continuous_fst))
  have hp2 : Continuous (fun q : Euc[n + 1] × ℝ ↦ L q.1 (orthProjCLM (N q.1) e[j])) :=
    (hL.comp continuous_fst).clm_apply hp1
  have hp3 : Continuous
      (fun q : Euc[n + 1] × ℝ ↦ orthProjCLM (N q.1) (L q.1 (orthProjCLM (N q.1) e[j]))) := by
    change Continuous (fun q : Euc[n + 1] × ℝ ↦
      L q.1 (orthProjCLM (N q.1) e[j]) -
        inner ℝ (N q.1) (L q.1 (orthProjCLM (N q.1) e[j])) • N q.1)
    exact hp2.sub
      ((Continuous.inner (𝕜 := ℝ) (hN.comp continuous_fst) hp2).smul (hN.comp continuous_fst))
  change Continuous (fun q : Euc[n + 1] × ℝ ↦
    inner ℝ e[i] (e[j] - q.2 • orthProjCLM (N q.1) (L q.1 (orthProjCLM (N q.1) e[j]))))
  exact Continuous.inner (𝕜 := ℝ) (continuous_const (y := e[i]))
    ((continuous_const (y := e[j])).sub (continuous_snd.smul hp3))

private noncomputable def normalOrthJoin {n : ℕ} (u : Euc[n + 1]) :
    WithLp 2 (ℝ × (ℝ ∙ u)ᗮ) →ₗ[ℝ] Euc[n + 1] :=
  ((LinearMap.toSpanSingleton ℝ Euc[n + 1] u).coprod (ℝ ∙ u)ᗮ.subtype).comp
    (WithLp.linearEquiv 2 ℝ (ℝ × (ℝ ∙ u)ᗮ)).toLinearMap

private noncomputable def normalOrthSplit {n : ℕ} {u : Euc[n + 1]} (hu : ‖u‖ = 1) :
    Euc[n + 1] →ₗ[ℝ] WithLp 2 (ℝ × (ℝ ∙ u)ᗮ) :=
  (WithLp.linearEquiv 2 ℝ (ℝ × (ℝ ∙ u)ᗮ)).symm.toLinearMap.comp
    ((innerSL ℝ u).toLinearMap.prod
      ((orthProjCLM u).toLinearMap.codRestrict (ℝ ∙ u)ᗮ (mem_orth_sub_inner_smul hu)))

private lemma normalOrthSplit_comp_join {n : ℕ} {u : Euc[n + 1]} (hu : ‖u‖ = 1) :
    normalOrthSplit hu ∘ₗ normalOrthJoin u = LinearMap.id := by
  refine LinearMap.ext fun p ↦ WithLp.ofLp_injective 2 (Prod.ext ?_ (Subtype.ext ?_))
  · change inner ℝ u (p.fst • u + p.snd.1) = p.fst
    rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hu, one_pow, mul_one,
      inner_eq_zero_of_mem_orth p.snd.2, add_zero]
  · change (p.fst • u + p.snd.1) - inner ℝ u (p.fst • u + p.snd.1) • u = p.snd.1
    rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hu, one_pow, mul_one,
      inner_eq_zero_of_mem_orth p.snd.2, add_zero, add_sub_cancel_left]

private lemma normalOrthJoin_comp_split {n : ℕ} {u : Euc[n + 1]} (hu : ‖u‖ = 1) :
    normalOrthJoin u ∘ₗ normalOrthSplit hu = LinearMap.id := by
  refine LinearMap.ext fun w ↦ ?_
  change inner ℝ u w • u + (w - inner ℝ u w • u) = w
  exact add_sub_cancel _ _

private lemma normDet_normalOrthJoin {n : ℕ} {u : Euc[n + 1]} (hu : ‖u‖ = 1) :
    (normalOrthJoin u).normDet = 1 := by
  dsimp [normalOrthJoin]
  rw [LinearMap.normDet_toSpanSingleton_coprod hu (fun v ↦ inner_eq_zero_of_mem_orth v.2)]
  exact (ℝ ∙ u)ᗮ.subtypeₗᵢ.normDet_eq_one

private lemma ambWeingartenDet_eq_det_restrict {n : ℕ} {N : Euc[n + 1] → Euc[n + 1]}
    {L : Euc[n + 1] → Euc[n + 1] →L[ℝ] Euc[n + 1]} {x u : Euc[n + 1]}
    (hNx : N x = u) (hu : ‖u‖ = 1) (hmem : ∀ v ∈ (ℝ ∙ u)ᗮ, L x v ∈ (ℝ ∙ u)ᗮ) (s : ℝ) :
    ambWeingartenDet N L x s = (1 - s • (L x).toLinearMap.restrict hmem).det := by
  let K : Submodule ℝ Euc[n + 1] := (ℝ ∙ u)ᗮ
  let Wop : K →ₗ[ℝ] K := (L x).toLinearMap.restrict hmem
  let Eamb : Euc[n + 1] →ₗ[ℝ] Euc[n + 1] :=
    (ContinuousLinearMap.id ℝ Euc[n + 1] -
      s • ((orthProjCLM u).comp ((L x).comp (orthProjCLM u)))).toLinearMap
  have hamb : ambWeingartenDet N L x s = Eamb.det := by
    dsimp [ambWeingartenDet, Eamb]; rw [hNx]; rfl
  rw [hamb]
  let b1 : OrthonormalBasis Unit ℝ ℝ := OrthonormalBasis.singleton Unit ℝ
  let bK : OrthonormalBasis (Fin (Module.finrank ℝ K)) ℝ K := stdOrthonormalBasis ℝ K
  let bP := (b1.prod bK).toBasis
  let equivP : WithLp 2 (ℝ × K) ≃ₗ[ℝ] Euc[n + 1] :=
    LinearEquiv.ofLinearMap (normalOrthJoin u) (normalOrthSplit hu)
      (normalOrthJoin_comp_split hu) (normalOrthSplit_comp_join hu)
  have hconj_0 := LinearMap.det_conj Eamb equivP.symm
  have hconj_det : (normalOrthSplit hu ∘ₗ Eamb ∘ₗ normalOrthJoin u).det = Eamb.det := hconj_0
  rw [← hconj_det, ← LinearMap.det_toMatrix bP]
  have hconj_app : ∀ p : WithLp 2 (ℝ × K),
      (normalOrthSplit hu ∘ₗ Eamb ∘ₗ normalOrthJoin u) p =
        WithLp.toLp 2 (p.fst, (1 - s • Wop) p.snd) := fun p ↦ by
    have hp_proj : orthProjCLM u (normalOrthJoin u p) = p.snd.1 := by
      change (p.fst • u + p.snd.1) - inner ℝ u (p.fst • u + p.snd.1) • u = p.snd.1
      rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hu, one_pow, mul_one,
        inner_eq_zero_of_mem_orth p.snd.2, add_zero, add_sub_cancel_left]
    have hL_proj : orthProjCLM u (L x p.snd.1) = L x p.snd.1 := by
      change L x p.snd.1 - inner ℝ u (L x p.snd.1) • u = L x p.snd.1
      rw [inner_eq_zero_of_mem_orth (hmem p.snd.1 p.snd.2), zero_smul, sub_zero]
    have hE_app : Eamb (normalOrthJoin u p) =
        p.fst • u + ((1 - s • Wop) p.snd).1 := by
      dsimp [Eamb]
      rw [hp_proj, hL_proj]
      change (p.fst • u + p.snd.1) - s • L x p.snd.1 = p.fst • u + (p.snd.1 - s • L x p.snd.1)
      abel
    have hRHS : normalOrthJoin u (WithLp.toLp 2 (p.fst, (1 - s • Wop) p.snd)) =
        p.fst • u + ((1 - s • Wop) p.snd).1 := rfl
    simp only [LinearMap.comp_apply, hE_app, ← hRHS]
    exact LinearMap.congr_fun (normalOrthSplit_comp_join hu) _
  have hmat : LinearMap.toMatrix bP bP (normalOrthSplit hu ∘ₗ Eamb ∘ₗ normalOrthJoin u) =
      Matrix.fromBlocks (1 : Matrix Unit Unit ℝ) 0 0
        (LinearMap.toMatrix bK.toBasis bK.toBasis (1 - s • Wop)) := by
    ext i j
    rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
      OrthonormalBasis.repr_apply_apply, OrthonormalBasis.coe_toBasis, hconj_app]
    generalize 1 - s • Wop = W'
    cases i <;> cases j <;>
      simp [b1, OrthonormalBasis.prod_apply, WithLp.prod_inner_apply,
        LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
        OrthonormalBasis.repr_apply_apply]
  rw [hmat, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul,
    LinearMap.det_toMatrix bK.toBasis]

/-- `(n + 1)`-dimensional Jacobian determinant of the inward Cahn–Hoffman boundary-chart map
`p = (s, y) ↦ ψ(y) - s • Ξ(ψ(y))` along the graph `ψ(y) = e.symm (g y, y)`. -/
private lemma normDet_fderiv_inwardCahnHoffman_chart {n : ℕ}
    {F : Euc[n + 1] → ℝ} (hF : IsAnisotropicNorm F) (hconv : IsUniformlyConvexSq F)
    {Ω : Set Euc[n + 1]} {ν N Ξ : Euc[n + 1] → Euc[n + 1]}
    (hν : IsOutwardUnitNormal Ω ν)
    (hN_eq : ∀ x ∈ frontier Ω, N x = ν x)
    (hΞ_cd : ContDiff ℝ 1 Ξ) (hΞ_fr : ∀ x ∈ frontier Ω, Ξ x = gradient F (ν x))
    {e : Euc[n + 1] ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × Euc[n])} {g : Euc[n] → ℝ} {a b : ℝ}
    (hg_cd : ContDiff ℝ 2 g)
    (hmem_fr : ∀ z ∈ TauCeti.normalCylinder a b,
      e.symm z ∈ frontier Ω ↔ (WithLp.ofLp z).1 = g (WithLp.ofLp z).2)
    (hnorm_f : ∀ y ∈ TauCeti.normalGraphEmbedding g ⁻¹' TauCeti.normalCylinder a b,
      e.linear (ν (e.symm (TauCeti.normalGraphEmbedding g y))) =
        -(Real.sqrt (1 + ‖fderiv ℝ g y‖ ^ 2))⁻¹ • WithLp.toLp 2 (1, -gradient g y))
    {p : WithLp 2 (ℝ × Euc[n])}
    (hy : p.snd ∈ TauCeti.normalGraphEmbedding g ⁻¹' TauCeti.normalCylinder a b) :
    let ψ : Euc[n] → Euc[n + 1] := fun y ↦ e.symm (TauCeti.normalGraphEmbedding g y)
    let Φ : WithLp 2 (ℝ × Euc[n]) → Euc[n + 1] := fun q ↦ ψ q.snd - q.fst • Ξ (ψ q.snd)
    DifferentiableAt ℝ Φ p ∧
      (fderiv ℝ Φ p).toLinearMap.normDet =
        F (ν (ψ p.snd)) * |ambWeingartenDet N (fderiv ℝ Ξ) (ψ p.snd) p.fst| *
          Real.sqrt (1 + ‖fderiv ℝ g p.snd‖ ^ 2) := by
  intro ψ Φ
  let y := p.snd
  let s := p.fst
  let x := ψ y
  have hx_fr : x ∈ frontier Ω := (hmem_fr _ hy).mpr (by simp)
  have hν1 : ‖ν x‖ = 1 := (hν x hx_fr).1
  have hν_ne : ν x ≠ 0 := fun h0 ↦ by simp [h0] at hν1
  have hgd : DifferentiableAt ℝ g y := hg_cd.differentiable (by norm_num) y
  let Gy : Euc[n] →L[ℝ] Euc[n + 1] :=
    e.symm.linearIsometryEquiv.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (fderiv ℝ g y).normalGraphL
  have hψ_fd : HasFDerivAt ψ Gy y :=
    (affineIsometryEquiv_hasFDerivAt e.symm _).comp y hgd.hasFDerivAt.normalGraphEmbedding
  have hGy_orth : ∀ u : Euc[n], Gy u ∈ (ℝ ∙ ν x)ᗮ := fun u ↦ by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left,
      ← e.linearIsometryEquiv.inner_map_map]
    have heGy : e.linearIsometryEquiv (Gy u) = WithLp.toLp 2 (fderiv ℝ g y u, u) := by
      dsimp [Gy]
      have hsymm : e.symm.linearIsometryEquiv = e.linearIsometryEquiv.symm := rfl
      rw [hsymm, e.linearIsometryEquiv.apply_symm_apply, ContinuousLinearMap.normalGraphL_apply,
        normalGraphEmbedding_eq]
    have heν : e.linearIsometryEquiv (ν x) =
        -(Real.sqrt (1 + ‖fderiv ℝ g y‖ ^ 2))⁻¹ • WithLp.toLp 2 (1, -gradient g y) :=
      hnorm_f y hy
    rw [heGy, heν, real_inner_smul_right, WithLp.prod_inner_apply]
    have hg_grad : fderiv ℝ g y u = inner ℝ (gradient g y) u := by
      rw [← InnerProductSpace.toDual_apply_apply]
      exact congrArg (fun M : Euc[n] →L[ℝ] ℝ ↦ M u)
        (hasGradientAt_iff_hasFDerivAt.mp hgd.hasGradientAt).fderiv
    simp only [RCLike.inner_apply, conj_trivial, inner_neg_right]
    rw [hg_grad, real_inner_comm (gradient g y) u]
    ring
  let K : Submodule ℝ Euc[n + 1] := (ℝ ∙ ν x)ᗮ
  let Ty : Euc[n] →ₗ[ℝ] K := Gy.toLinearMap.codRestrict K hGy_orth
  have hTy_normDet : Ty.normDet = Real.sqrt (1 + ‖fderiv ℝ g y‖ ^ 2) := by
    dsimp [Ty]
    rw [LinearMap.normDet_codRestrict]
    dsimp [Gy]
    rw [LinearMap.normDet_comp]
    calc _ = 1 * ((fderiv ℝ g y).normalGraphL.toLinearMap).normDet := by
            congr 1
            exact (e.symm.linearIsometryEquiv.toLinearIsometry.comp
              ((fderiv ℝ g y).normalGraphL.toLinearMap.range.subtypeₗᵢ)).normDet_eq_one
      _ = Real.sqrt (1 + ‖fderiv ℝ g y‖ ^ 2) := by
            rw [one_mul]
            exact ContinuousLinearMap.normDet_normalGraphL (fderiv ℝ g y)
  have hψp_0 := HasFDerivAt.comp p hψ_fd (WithLp.sndL 2 ℝ ℝ Euc[n]).hasFDerivAt
  have hψp : HasFDerivAt (fun q : WithLp 2 (ℝ × Euc[n]) ↦ ψ q.snd)
      (Gy.comp (WithLp.sndL 2 ℝ ℝ Euc[n])) p := hψp_0
  have hΞp_0 := HasFDerivAt.comp p (hΞ_cd.differentiable one_ne_zero x).hasFDerivAt hψp
  have hΞp : HasFDerivAt (fun q : WithLp 2 (ℝ × Euc[n]) ↦ Ξ (ψ q.snd))
      ((fderiv ℝ Ξ x).comp (Gy.comp (WithLp.sndL 2 ℝ ℝ Euc[n]))) p := hΞp_0
  have hΦ_fd : HasFDerivAt Φ
      (Gy.comp (WithLp.sndL 2 ℝ ℝ Euc[n]) -
        (s • ((fderiv ℝ Ξ x).comp (Gy.comp (WithLp.sndL 2 ℝ ℝ Euc[n]))) +
          (WithLp.fstL 2 ℝ ℝ Euc[n]).smulRight (Ξ x))) p :=
    hψp.sub ((WithLp.fstL 2 ℝ ℝ Euc[n]).hasFDerivAt.smul hΞp)
  refine ⟨hΦ_fd.differentiableAt, ?_⟩
  rw [hΦ_fd.fderiv]
  have hmem_W : ∀ v ∈ K, fderiv ℝ Ξ x v ∈ K :=
    fderiv_cahnHoffman_mem_orth hF hconv hν hx_fr isOpen_univ (mem_univ x) hΞ_cd.contDiffOn
      (fun w hw ↦ hΞ_fr w hw.2)
  let Wop : K →ₗ[ℝ] K := (fderiv ℝ Ξ x).toLinearMap.restrict hmem_W
  have hΞ_inner : inner ℝ (ν x) (-Ξ x) = -F (ν x) := by
    rw [hΞ_fr x hx_fr, inner_neg_right, real_inner_comm,
      inner_gradient_anisotropicNorm_self hF hconv hν_ne]
  let ξT : K := ⟨-Ξ x - (-F (ν x)) • ν x, by
    rw [← hΞ_inner]; exact mem_orth_sub_inner_smul hν1 (-Ξ x)⟩
  let M1 : WithLp 2 (ℝ × Euc[n]) →ₗ[ℝ] WithLp 2 (ℝ × K) :=
    ((LinearMap.toSpanSingleton ℝ (WithLp 2 (ℝ × K)) (WithLp.toLp 2 (1, (0 : K)))).coprod
      ((WithLp.linearEquiv 2 ℝ (ℝ × K)).symm.toLinearMap.comp
        ((LinearMap.inr ℝ ℝ K).comp Ty))).comp
      (WithLp.linearEquiv 2 ℝ (ℝ × Euc[n])).toLinearMap
  have hM1_app : ∀ q : WithLp 2 (ℝ × Euc[n]),
      M1 q = WithLp.toLp 2 (q.fst, Ty q.snd) := fun q ↦ by
    refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
    · change q.fst * 1 + 0 = q.fst; ring
    · change q.fst • (0 : K) + Ty q.snd = Ty q.snd; simp only [smul_zero, zero_add]
  have hM1_normDet : M1.normDet = Real.sqrt (1 + ‖fderiv ℝ g y‖ ^ 2) := by
    let T_in : Euc[n] →ₗ[ℝ] WithLp 2 (ℝ × K) :=
      (WithLp.linearEquiv 2 ℝ (ℝ × K)).symm.toLinearMap.comp
        ((LinearMap.inr ℝ ℝ K).comp Ty)
    have he1_norm : ‖(WithLp.toLp 2 ((1 : ℝ), (0 : K)) : WithLp 2 (ℝ × K))‖ = 1 := by
      refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
      rw [WithLp.prod_norm_sq_eq_of_L2]; simp
    have horth_T : ∀ u : Euc[n],
        inner ℝ (WithLp.toLp 2 ((1 : ℝ), (0 : K))) (T_in u) = 0 := fun u ↦ by
      simp [T_in, WithLp.prod_inner_apply]
    have h1 := LinearMap.normDet_toSpanSingleton_coprod he1_norm horth_T
    change M1.normDet = T_in.normDet at h1
    let hli : LinearIsometry (RingHom.id ℝ) K (WithLp 2 (ℝ × K)) :=
      { toLinearMap := (WithLp.linearEquiv 2 ℝ (ℝ × K)).symm.toLinearMap.comp
          (LinearMap.inr ℝ ℝ K)
        norm_map' := fun v ↦ by
          refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
          rw [WithLp.prod_norm_sq_eq_of_L2]; simp }
    have hT_eq : T_in = hli.toLinearMap ∘ₗ Ty := LinearMap.ext fun _ ↦ rfl
    rw [h1, hT_eq, LinearMap.normDet_comp]
    calc _ = 1 * Ty.normDet := by
            congr 1
            exact (hli.comp Ty.range.subtypeₗᵢ).normDet_eq_one
      _ = Real.sqrt (1 + ‖fderiv ℝ g y‖ ^ 2) := by rw [one_mul, hTy_normDet]
  let M2 : WithLp 2 (ℝ × K) →ₗ[ℝ] WithLp 2 (ℝ × K) :=
    (WithLp.linearEquiv 2 ℝ (ℝ × K)).symm.toLinearMap.comp
      (((-F (ν x)) • (WithLp.fstL 2 ℝ ℝ K).toLinearMap).prod
        ((WithLp.fstL 2 ℝ ℝ K).toLinearMap.smulRight ξT +
          (1 - s • Wop).comp (WithLp.sndL 2 ℝ ℝ K).toLinearMap))
  have hM2_app : ∀ r : WithLp 2 (ℝ × K),
      M2 r = WithLp.toLp 2 (-F (ν x) * r.fst, r.fst • ξT + (1 - s • Wop) r.snd) :=
    fun _ ↦ rfl
  have hM2_normDet : M2.normDet =
      F (ν x) * |ambWeingartenDet N (fderiv ℝ Ξ) x s| := by
    rw [LinearMap.normDet_eq_abs_det]
    let b1 : OrthonormalBasis Unit ℝ ℝ := OrthonormalBasis.singleton Unit ℝ
    let bK := stdOrthonormalBasis ℝ K
    let bP := (b1.prod bK).toBasis
    rw [← LinearMap.det_toMatrix bP]
    have hmat : LinearMap.toMatrix bP bP M2 =
        Matrix.fromBlocks (Matrix.of fun _ _ : Unit ↦ -F (ν x)) 0
          (Matrix.of fun i (_ : Unit) ↦ inner ℝ (bK i) ξT)
          (LinearMap.toMatrix bK.toBasis bK.toBasis (1 - s • Wop)) := by
      ext i j
      rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
        OrthonormalBasis.repr_apply_apply, OrthonormalBasis.coe_toBasis, hM2_app]
      generalize 1 - s • Wop = W'
      cases i <;> cases j <;>
        simp [b1, OrthonormalBasis.prod_apply, WithLp.prod_inner_apply,
          LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
          OrthonormalBasis.repr_apply_apply]
    rw [hmat, Matrix.det_fromBlocks_zero₁₂, Matrix.det_unique, Matrix.of_apply,
      LinearMap.det_toMatrix bK.toBasis, abs_mul, abs_neg,
      abs_of_nonneg (hF.nonneg (ν x)),
      ambWeingartenDet_eq_det_restrict (hN_eq x hx_fr) hν1 hmem_W s]
  have hfin_K : Module.finrank ℝ (WithLp 2 (ℝ × K)) = n + 1 := by
    have heq := (LinearEquiv.ofLinearMap (normalOrthJoin (ν x)) (normalOrthSplit hν1)
      (normalOrthJoin_comp_split hν1) (normalOrthSplit_comp_join hν1)).finrank_eq
    rwa [finrank_euclideanSpace_fin] at heq
  have hfin_E : Module.finrank ℝ (WithLp 2 (ℝ × Euc[n])) = n + 1 := by
    have heq := e.symm.linearIsometryEquiv.toLinearEquiv.finrank_eq
    rwa [finrank_euclideanSpace_fin] at heq
  have hL_eq : (Gy.comp (WithLp.sndL 2 ℝ ℝ Euc[n]) -
      (s • ((fderiv ℝ Ξ x).comp (Gy.comp (WithLp.sndL 2 ℝ ℝ Euc[n]))) +
        (WithLp.fstL 2 ℝ ℝ Euc[n]).smulRight (Ξ x))).toLinearMap =
      normalOrthJoin (ν x) ∘ₗ (M2 ∘ₗ M1) := by
    refine LinearMap.ext fun q ↦ ?_
    simp only [LinearMap.comp_apply, hM1_app, hM2_app]
    change Gy q.snd - (s • fderiv ℝ Ξ x (Gy q.snd) + q.fst • Ξ x) =
      (-F (ν x) * q.fst) • ν x + (q.fst • ξT.1 + (Gy q.snd - s • fderiv ℝ Ξ x (Gy q.snd)))
    dsimp [ξT]
    module
  rw [hL_eq, LinearMap.normDet_comp_of_finrank_eq _ _ (hfin_E.trans hfin_K.symm),
    LinearMap.normDet_comp_of_finrank_eq M1 M2 (hfin_E.trans hfin_K.symm),
    normDet_normalOrthJoin hν1, hM2_normDet, hM1_normDet, one_mul]

/-- Volume upper bound on `Euc[n + 1]` for a differentiable map from `WithLp 2 (ℝ × Euc[n])`. -/
private lemma volume_image_le_lintegral_normDet_fderiv {n : ℕ}
    (I₀ : WithLp 2 (ℝ × Euc[n]) ≃ₗᵢ[ℝ] Euc[n + 1])
    {Φ : WithLp 2 (ℝ × Euc[n]) → Euc[n + 1]} {A : Set (WithLp 2 (ℝ × Euc[n]))}
    (hA : MeasurableSet A) (hΦ : ∀ p ∈ A, DifferentiableAt ℝ Φ p) :
    volume (Φ '' A) ≤ ∫⁻ p in A, ENNReal.ofReal (fderiv ℝ Φ p).toLinearMap.normDet := by
  let B : Set Euc[n + 1] := I₀.symm ⁻¹' A
  have hB : MeasurableSet B := hA.preimage I₀.symm.continuous.measurable
  let Ψ : Euc[n + 1] → Euc[n + 1] := Φ ∘ I₀.symm
  have himg : Φ '' A = Ψ '' B := by
    ext z; simp only [mem_image, B, Ψ, Function.comp_apply, mem_preimage]
    exact ⟨fun ⟨p, hp, hpz⟩ ↦ ⟨I₀ p, by simpa using hp, by simp [hpz]⟩,
      fun ⟨w, hw, hwz⟩ ↦ ⟨I₀.symm w, hw, hwz⟩⟩
  have hΨ_fd : ∀ w ∈ B,
      HasFDerivWithinAt Ψ
        ((fderiv ℝ Φ (I₀.symm w)).comp
          I₀.symm.toContinuousLinearEquiv.toContinuousLinearMap) B w := fun w hw ↦
    ((hΦ (I₀.symm w) hw).hasFDerivAt.comp w
      I₀.symm.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt).hasFDerivWithinAt
  rw [himg]
  calc volume (Ψ '' B)
      ≤ ∫⁻ w in B, ENNReal.ofReal
          |((fderiv ℝ Φ (I₀.symm w)).comp
              I₀.symm.toContinuousLinearEquiv.toContinuousLinearMap).det| :=
        MeasureTheory.addHaar_image_le_lintegral_abs_det_fderiv volume hB hΨ_fd
    _ = ∫⁻ w in B, ENNReal.ofReal (fderiv ℝ Φ (I₀.symm w)).toLinearMap.normDet := by
        refine setLIntegral_congr_fun hB fun w _ ↦ ?_
        congr 1
        have hdet1 :
            (I₀.symm.toContinuousLinearEquiv.toContinuousLinearMap :
              Euc[n + 1] →ₗ[ℝ] WithLp 2 (ℝ × Euc[n])).normDet = 1 :=
          I₀.symm.toLinearIsometry.normDet_eq_one
        rw [ContinuousLinearMap.det, ← LinearMap.normDet_eq_abs_det,
          ContinuousLinearMap.toLinearMap_comp,
          LinearMap.normDet_comp_of_finrank_eq _ _ I₀.symm.toLinearEquiv.finrank_eq,
          hdet1, mul_one]
    _ = ∫⁻ p in A, ENNReal.ofReal (fderiv ℝ Φ p).toLinearMap.normDet := by
        have hme : MeasurableEmbedding (I₀.symm : Euc[n + 1] → WithLp 2 (ℝ × Euc[n])) :=
          I₀.symm.toHomeomorph.measurableEmbedding
        have hmap_eq : Measure.map I₀.symm (volume.restrict B) = volume.restrict A := by
          ext T hT
          rw [Measure.map_apply hme.measurable hT, Measure.restrict_apply (hme.measurable hT),
            Measure.restrict_apply hT, ← preimage_inter]
          exact I₀.symm.measurePreserving.measure_preimage_emb hme _
        rw [← hmap_eq, hme.lintegral_map]

end ChartJacobian

/-! ### 3. Anisotropic Heintze–Karcher Volume Squeeze and Wulff Rigidity -/

section HeintzeKarcherRigidity

private lemma subset_of_isPreconnected_disjoint_frontier {E : Type*} [TopologicalSpace E]
    {W Ω : Set E} (hΩ : IsOpen Ω) (hW : IsPreconnected W) (hne : (W ∩ Ω).Nonempty)
    (hdisj : Disjoint W (frontier Ω)) : W ⊆ Ω := by
  have hsub : W ⊆ Ω ∪ (closure Ω)ᶜ := fun y hyW ↦ by
    by_cases hyΩ : y ∈ Ω
    · exact Or.inl hyΩ
    · refine Or.inr fun hycl ↦ disjoint_left.mp hdisj hyW ⟨hycl, ?_⟩
      rwa [hΩ.interior_eq]
  exact hW.subset_left_of_subset_union hΩ isClosed_closure.isOpen_compl
    (disjoint_left.mpr fun z hz hzc ↦ hzc (subset_closure hz)) hsub hne

private lemma lintegral_one_sub_div_pow (n : ℕ) {T : ℝ} (hT : 0 < T) :
    (∫⁻ s in Ioc 0 T, ENNReal.ofReal ((1 - s / T) ^ n)) =
      ENNReal.ofReal (T / ((n : ℝ) + 1)) := by
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  let P : ℝ → ℝ := fun s ↦ -(T / ((n : ℝ) + 1)) * (1 - s / T) ^ (n + 1)
  have hP_deriv : ∀ s : ℝ, HasDerivAt P ((1 - s / T) ^ n) s := fun s ↦ by
    have hlin : HasDerivAt (fun r : ℝ ↦ 1 - r / T) (-(1 / T)) s := by
      have h1 := ((hasDerivAt_id s).div_const T).const_sub 1
      exact h1.congr_deriv (by ring)
    have hpow := (hlin.pow (n + 1)).const_mul (-(T / ((n : ℝ) + 1)))
    change HasDerivAt P _ s at hpow
    refine hpow.congr_deriv ?_
    push_cast
    field_simp [hT.ne', hn1_pos.ne']
  have hcont : Continuous (fun s : ℝ ↦ (1 - s / T) ^ n) :=
    (continuous_const.sub (continuous_id.div_const T)).pow n
  have hint_eq : ∫ s in Ioc 0 T, (1 - s / T) ^ n = T / ((n : ℝ) + 1) := by
    rw [← intervalIntegral.integral_of_le hT.le,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hP_deriv s)
        (hcont.intervalIntegrable 0 T)]
    dsimp [P]
    rw [div_self hT.ne', sub_self, zero_pow (by omega : n + 1 ≠ 0), mul_zero,
      zero_div, sub_zero, one_pow, mul_one, zero_sub, neg_neg]
  rw [← hint_eq, ofReal_integral_eq_lintegral_ofReal hcont.integrableOn_Ioc]
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  refine pow_nonneg ?_ n
  have hdiv : s / T ≤ 1 := (div_le_one hT).mpr hs.2
  linarith

private lemma eq_on_open_of_le_of_setLIntegral_eq {α : Type*} [TopologicalSpace α]
    [MeasurableSpace α] [OpensMeasurableSpace α] {μ : Measure α} [μ.IsOpenPosMeasure]
    {U : Set α} (hU : IsOpen U) {f g : α → ℝ≥0∞}
    (h_le : ∀ x ∈ U, f x ≤ g x) (h_fin : ∫⁻ x in U, g x ∂μ ≠ ⊤)
    (h_eq : ∫⁻ x in U, f x ∂μ = ∫⁻ x in U, g x ∂μ)
    {x₀ : α} (hx₀ : x₀ ∈ U)
    (h_gap : f x₀ < g x₀ → ∃ V, IsOpen V ∧ x₀ ∈ V ∧ V ⊆ U ∧ ∃ δ : ℝ≥0∞, δ ≠ 0 ∧
      ∀ x ∈ V, f x + δ ≤ g x) :
    f x₀ = g x₀ := by
  by_contra hne
  obtain ⟨V, hV_open, hx₀V, hVU, δ, hδ0, hV_gap⟩ := h_gap ((h_le x₀ hx₀).lt_of_ne hne)
  have hsplit_f : ∫⁻ x in U, f x ∂μ = (∫⁻ x in V, f x ∂μ) + ∫⁻ x in U \ V, f x ∂μ := by
    rw [← lintegral_union (hU.measurableSet.diff hV_open.measurableSet) disjoint_sdiff_self_right,
      union_sdiff_cancel hVU]
  have hsplit_g : ∫⁻ x in U, g x ∂μ = (∫⁻ x in V, g x ∂μ) + ∫⁻ x in U \ V, g x ∂μ := by
    rw [← lintegral_union (hU.measurableSet.diff hV_open.measurableSet) disjoint_sdiff_self_right,
      union_sdiff_cancel hVU]
  have hpos : 0 < δ * μ V := ENNReal.mul_pos hδ0 (hV_open.measure_pos μ ⟨x₀, hx₀V⟩).ne'
  have hV_le : (∫⁻ x in V, f x ∂μ) + δ * μ V ≤ ∫⁻ x in V, g x ∂μ := by
    rw [← setLIntegral_const V δ, ← lintegral_add_right _ measurable_const]
    exact setLIntegral_mono' hV_open.measurableSet hV_gap
  have hrest_le : ∫⁻ x in U \ V, f x ∂μ ≤ ∫⁻ x in U \ V, g x ∂μ :=
    setLIntegral_mono' (hU.measurableSet.diff hV_open.measurableSet) fun x hx ↦ h_le x hx.1
  have hsum_le : (∫⁻ x in U, f x ∂μ) + δ * μ V ≤ ∫⁻ x in U, g x ∂μ := by
    rw [hsplit_f, hsplit_g, add_right_comm]
    exact add_le_add hV_le hrest_le
  rw [h_eq] at hsum_le
  have hzero : δ * μ V ≤ 0 := by
    have h1 : (∫⁻ x in U, g x ∂μ) + δ * μ V ≤ (∫⁻ x in U, g x ∂μ) + 0 := by simpa using hsum_le
    exact (ENNReal.add_le_add_iff_left h_fin).mp h1
  exact (not_le_of_gt hpos) hzero

private lemma boundary_point_wulff_and_umbilic {n : ℕ} (hn : 1 ≤ n)
    {F : Euc[n + 1] → ℝ} (hF : IsAnisotropicNorm F) (hconv : IsUniformlyConvexSq F)
    {Ω : Set Euc[n + 1]} (hΩ : IsC2BoundedDomain n Ω)
    {ν N Ξ : Euc[n + 1] → Euc[n + 1]} {HF : Euc[n + 1] → ℝ}
    (hMC : HasAnisotropicMeanCurvature n F Ω ν HF)
    (hN_cd : ContDiff ℝ 1 N) (hN_eq : ∀ x ∈ frontier Ω, N x = ν x)
    (hΞ_cd : ContDiff ℝ 1 Ξ) (hΞ_fr : ∀ x ∈ frontier Ω, Ξ x = gradient F (ν x))
    {c : ℝ} (hc_pos : 0 < c) (hconst : ∀ x ∈ frontier Ω, HF x = c)
    {x₁ : Euc[n + 1]} (hx₁ : x₁ ∈ frontier Ω) :
    let T : ℝ := (n : ℝ) / c
    {w : Euc[n + 1] | dualNorm F (w - (x₁ - T • gradient F (ν x₁))) < T} ⊆ Ω ∧
      ∀ v ∈ (ℝ ∙ ν x₁)ᗮ, fderiv ℝ Ξ x₁ v = (c / (n : ℝ)) • v := by
  classical
  intro T
  have hΩo : IsC2BoundedOpen n Ω := isC2BoundedOpen_of_isC2BoundedDomain hΩ
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hT_pos : 0 < T := div_pos hn_pos hc_pos
  have hFstar := isAnisotropicNorm_dualNorm hF
  -- Volume identity from first and second Minkowski identities.
  have hvol_mink : volume Ω =
      ENNReal.ofReal ((T / ((n : ℝ) + 1)) * anisotropicPerimeter n F Ω ν) := by
    have hm1 := first_minkowski_c2BoundedOpen hn hΩo hMC.1
    have hm2 := second_anisotropic_minkowski_c2BoundedOpen hn hF hconv hΩo hMC
    have hcongr : ∫ x in frontier Ω, HF x * inner ℝ x (ν x) ∂μHE[n] =
        c * ∫ x in frontier Ω, inner ℝ x (ν x) ∂μHE[n] := by
      rw [← integral_const_mul]
      exact setIntegral_congr_fun isClosed_frontier.measurableSet fun x hx ↦ by rw [hconst x hx]
    rw [hcongr, ← hm1] at hm2
    have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have heucl : euclideanVolume n Ω = (T / ((n : ℝ) + 1)) * anisotropicPerimeter n F Ω ν := by
      dsimp [T]
      field_simp [hc_pos.ne', hn1_pos.ne']
      linarith
    have hlt_top : volume Ω < ⊤ := hΩ.2.1.measure_lt_top
    rw [← heucl, euclideanVolume_def, ENNReal.ofReal_toReal hlt_top.ne]
  -- Closedness of the contact condition `S_closed`.
  let Φg : Euc[n + 1] × ℝ → Euc[n + 1] := fun q ↦ q.1 - q.2 • Ξ q.1
  have hΦg_cont : Continuous Φg :=
    continuous_fst.sub (continuous_snd.smul (hΞ_cd.continuous.comp continuous_fst))
  let S_closed : Set (Euc[n + 1] × ℝ) :=
    ⋂ y ∈ Ωᶜ, {q : Euc[n + 1] × ℝ | q.2 ≤ dualNorm F (y - Φg q)}
  have hS_closed : IsClosed S_closed :=
    isClosed_biInter fun y _ ↦
      isClosed_le continuous_snd (hFstar.continuous.comp (continuous_const.sub hΦg_cont))
  have hinsc_of_S : ∀ {x : Euc[n + 1]} {s : ℝ}, x ∈ frontier Ω → 0 < s → (x, s) ∈ S_closed →
      {w : Euc[n + 1] | dualNorm F (w - (x - s • gradient F (ν x))) < s} ⊆ Ω := by
    intro x s hx _ hmem w hw
    by_contra hwc
    have hle : s ≤ dualNorm F (w - Φg (x, s)) := mem_iInter₂.mp hmem w hwc
    dsimp [Φg] at hle
    rw [hΞ_fr x hx] at hle
    exact (not_lt_of_ge hle) hw
  let detF : Euc[n + 1] → ℝ → ℝ := ambWeingartenDet N (fderiv ℝ Ξ)
  have hdetF_cont : Continuous (fun q : Euc[n + 1] × ℝ ↦ detF q.1 q.2) :=
    continuous_ambWeingartenDet hN_cd.continuous (hΞ_cd.continuous_fderiv one_ne_zero)
  have hdetF_bound : ∀ {x : Euc[n + 1]} {s : ℝ},
      x ∈ frontier Ω → s ∈ Ioc 0 T → (x, s) ∈ S_closed →
      0 ≤ detF x s ∧ detF x s ≤ (1 - s / T) ^ n := by
    intro x s hx hs hmem
    have hν1 : ‖ν x‖ = 1 := (hMC.1 x hx).1
    have hmem_W := fderiv_cahnHoffman_mem_orth hF hconv hMC.1 hx isOpen_univ (mem_univ x)
      hΞ_cd.contDiffOn (fun y hy ↦ hΞ_fr y hy.2)
    have hbnd := inscribed_wulff_det_bound hn hF hconv hMC hx isOpen_univ (mem_univ x)
      hΞ_cd.contDiffOn (fun y hy ↦ hΞ_fr y hy.2) hs.1 (hinsc_of_S hx hs.1 hmem)
    dsimp [detF]
    rw [ambWeingartenDet_eq_det_restrict (hN_eq x hx) hν1 hmem_W s]
    have hratio : s * HF x / (n : ℝ) = s / T := by
      rw [hconst x hx]; dsimp [T]; field_simp [hc_pos.ne', hn_pos.ne']
    rw [hratio] at hbnd
    exact ⟨hbnd.2.1, hbnd.2.2⟩
  -- Finite adapted chart cover with `x₁` at index `0`.
  have hchart_all : ∀ x : frontier Ω,
      ∃ (e : Euc[n + 1] ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × Euc[n])) (g : Euc[n] → ℝ) (a b : ℝ),
        e x.1 = 0 ∧ 0 < a ∧ 0 < b ∧ ContDiff ℝ 2 g ∧ g 0 = 0 ∧
        (∀ z ∈ TauCeti.normalCylinder a b,
          e.symm z ∈ frontier Ω ↔ (WithLp.ofLp z).1 = g (WithLp.ofLp z).2) ∧
        (∀ y ∈ TauCeti.normalGraphEmbedding g ⁻¹' TauCeti.normalCylinder a b,
          e.linear (ν (e.symm (TauCeti.normalGraphEmbedding g y))) =
            -(Real.sqrt (1 + ‖fderiv ℝ g y‖ ^ 2))⁻¹ • WithLp.toLp 2 (1, -gradient g y)) := by
    intro x
    obtain ⟨e, g, a, b, hex, -, ha, hb, hg_cd, -, hg0, -, -, hmem_fr, -, hnorm_f⟩ :=
      exists_c2GraphChart_of_isC2BoundedOpen hn hΩo hMC.1 x.2
    exact ⟨e, g, a, b, hex, ha, hb, hg_cd, hg0, hmem_fr, hnorm_f⟩
  choose e_ch g_ch a_ch b_ch hex_ch ha_ch hb_ch hg_cd_ch hg0_ch hmem_fr_ch hnorm_ch using hchart_all
  let cyl_ch : frontier Ω → Set Euc[n + 1] :=
    fun x ↦ (e_ch x).symm '' TauCeti.normalCylinder (a_ch x) (b_ch x)
  have hcyl_open : ∀ x : frontier Ω, IsOpen (cyl_ch x) := fun x ↦
    (e_ch x).symm.toHomeomorph.isOpenMap _ (TauCeti.isOpen_normalCylinder _ _)
  have hx_in_cyl : ∀ x : frontier Ω, x.1 ∈ cyl_ch x := fun x ↦
    ⟨0, TauCeti.zero_mem_normalCylinder (ha_ch x) (hb_ch x),
      by rw [← hex_ch x, (e_ch x).symm_apply_apply]⟩
  obtain ⟨t_sub, ht_sub⟩ := hΩo.isCompact_frontier.elim_finite_subcover
    cyl_ch hcyl_open (fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, hx_in_cyl ⟨x, hx⟩⟩)
  let L : List (frontier Ω) := ⟨x₁, hx₁⟩ :: t_sub.toList
  let m : ℕ := t_sub.toList.length
  have hL_len : L.length = m + 1 := rfl
  let pt : Fin (m + 1) → frontier Ω := fun i ↦ L.get (i.cast hL_len.symm)
  have hpt0 : pt 0 = ⟨x₁, hx₁⟩ := rfl
  let e : Fin (m + 1) → Euc[n + 1] ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × Euc[n]) := fun i ↦ e_ch (pt i)
  let g : Fin (m + 1) → Euc[n] → ℝ := fun i ↦ g_ch (pt i)
  let a : Fin (m + 1) → ℝ := fun i ↦ a_ch (pt i)
  let b : Fin (m + 1) → ℝ := fun i ↦ b_ch (pt i)
  let C : Fin (m + 1) → Set Euc[n + 1] := fun i ↦ cyl_ch (pt i)
  have hC_cov : frontier Ω ⊆ ⋃ i : Fin (m + 1), C i := fun x hx ↦ by
    obtain ⟨p, hp_mem, hxp⟩ := mem_iUnion₂.mp (ht_sub hx)
    have hp_list : p ∈ t_sub.toList := Finset.mem_toList.mpr hp_mem
    obtain ⟨k, hk⟩ := List.mem_iff_get.mp hp_list
    refine mem_iUnion.mpr ⟨⟨(k : ℕ) + 1, by omega⟩, ?_⟩
    have hget : pt ⟨(k : ℕ) + 1, by omega⟩ = p := by
      dsimp [pt, L]; simpa using hk
    simpa [C, hget] using hxp
  let B : Fin (m + 1) → Set Euc[n + 1] := fun i ↦
    (frontier Ω ∩ C i) \ ⋃ j ∈ Finset.Iio i, C j
  have hB_meas : ∀ i, MeasurableSet (B i) := fun i ↦
    (isClosed_frontier.measurableSet.inter (hcyl_open (pt i)).measurableSet).diff
      (Finset.measurableSet_biUnion _ fun j _ ↦ (hcyl_open (pt j)).measurableSet)
  have hB0 : B 0 = frontier Ω ∩ C 0 := by simp [B]
  have hB_disj : Pairwise (Disjoint on B) := fun i j hij ↦ by
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · refine disjoint_left.mpr fun x hxi hxj ↦ hxj.2 ?_
      exact mem_biUnion (Finset.mem_Iio.mpr hlt) hxi.1.2
    · refine disjoint_left.mpr fun x hxi hxj ↦ hxi.2 ?_
      exact mem_biUnion (Finset.mem_Iio.mpr hgt) hxj.1.2
  have hB_union : (⋃ i : Fin (m + 1), B i) = frontier Ω := by
    refine Subset.antisymm (iUnion_subset fun i x hx ↦ hx.1.1) fun x hx ↦ ?_
    obtain ⟨i₀, hxi₀⟩ := mem_iUnion.mp (hC_cov hx)
    let Sx : Finset (Fin (m + 1)) := Finset.univ.filter (fun i ↦ x ∈ C i)
    have hSx_ne : Sx.Nonempty := ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxi₀⟩⟩
    let imin := Sx.min' hSx_ne
    have himin_in : x ∈ C imin := (Finset.mem_filter.mp (Sx.min'_mem hSx_ne)).2
    refine mem_iUnion.mpr ⟨imin, ⟨hx, himin_in⟩, ?_⟩
    intro hprev
    obtain ⟨j, hj_lt, hxj⟩ := mem_iUnion₂.mp hprev
    have hj_mem : j ∈ Sx := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxj⟩
    exact (not_le_of_gt (Finset.mem_Iio.mp hj_lt)) (Sx.min'_le j hj_mem)
  let ψ : Fin (m + 1) → Euc[n] → Euc[n + 1] :=
    fun i y ↦ (e i).symm (TauCeti.normalGraphEmbedding (g i) y)
  have hψ_cont : ∀ i, Continuous (ψ i) := fun i ↦
    (e i).symm.continuous.comp (continuous_normalGraphEmbedding (hg_cd_ch (pt i)).continuous)
  let U_cyl : Fin (m + 1) → Set Euc[n] :=
    fun i ↦ TauCeti.normalGraphEmbedding (g i) ⁻¹' TauCeti.normalCylinder (a i) (b i)
  have hU_cyl_open : ∀ i, IsOpen (U_cyl i) := fun i ↦
    (TauCeti.isOpen_normalCylinder _ _).preimage
      (continuous_normalGraphEmbedding (hg_cd_ch (pt i)).continuous)
  let S_param : Fin (m + 1) → Set Euc[n] :=
    fun i ↦ {y ∈ U_cyl i | ψ i y ∈ B i}
  have hS_param_meas : ∀ i, MeasurableSet (S_param i) := fun i ↦
    (hU_cyl_open i).measurableSet.inter ((hB_meas i).preimage (hψ_cont i).measurable)
  have hS_param0 : S_param 0 = U_cyl 0 := by
    ext y; simp only [S_param, mem_sep_iff, hB0, mem_inter_iff, and_iff_left_iff_imp]
    intro hy
    exact ⟨(hmem_fr_ch (pt 0) _ hy).mpr (by simp; rfl), ⟨_, hy, rfl⟩⟩
  have h0_in_U0 : (0 : Euc[n]) ∈ U_cyl 0 := by
    change TauCeti.normalGraphEmbedding (g 0) 0 ∈ TauCeti.normalCylinder (a 0) (b 0)
    have hng0 : TauCeti.normalGraphEmbedding (g 0) 0 = 0 := by
      rw [normalGraphEmbedding_eq]; dsimp [g]; rw [hg0_ch (pt 0)]; rfl
    rw [hng0]
    exact TauCeti.zero_mem_normalCylinder (ha_ch (pt 0)) (hb_ch (pt 0))
  have hψ0_zero : ψ 0 0 = x₁ := by
    dsimp [ψ]
    have hng0 : TauCeti.normalGraphEmbedding (g 0) 0 = 0 := by
      rw [normalGraphEmbedding_eq]; dsimp [g]; rw [hg0_ch (pt 0)]; rfl
    rw [hng0, ← hex_ch (pt 0), (e 0).symm_apply_apply, hpt0]
  have himg_S_param : ∀ i,
      TauCeti.normalGraphEmbedding (g i) '' S_param i = (e i).symm ⁻¹' B i := fun i ↦ by
    ext z; constructor
    · rintro ⟨y, hy, rfl⟩; exact hy.2
    · intro hzB
      have hzBi : (e i).symm z ∈ B i := hzB
      rcases hzBi.1.2 with ⟨w, hw, hwz⟩
      have hzw : z = w := (e i).symm.injective hwz.symm; subst hzw
      have hfst : (WithLp.ofLp z).1 = g i (WithLp.ofLp z).2 :=
        (hmem_fr_ch (pt i) z hw).mp hzBi.1.1
      have hng : TauCeti.normalGraphEmbedding (g i) z.snd = z := by
        rw [normalGraphEmbedding_eq]
        exact WithLp.ofLp_injective 2 (Prod.ext hfst.symm rfl)
      refine ⟨z.snd, ⟨?_, ?_⟩, hng⟩
      · rwa [mem_preimage, hng]
      · dsimp [ψ]; rwa [hng]
  -- Parametrize `Ω` by the chart pieces `Φ_chart i '' A_chart i`.
  let Φ_chart : Fin (m + 1) → WithLp 2 (ℝ × Euc[n]) → Euc[n + 1] :=
    fun i p ↦ ψ i p.snd - p.fst • Ξ (ψ i p.snd)
  let A_chart : Fin (m + 1) → Set (WithLp 2 (ℝ × Euc[n])) := fun i ↦
    {p : WithLp 2 (ℝ × Euc[n]) |
      p.fst ∈ Ioc 0 T ∧ p.snd ∈ S_param i ∧ (ψ i p.snd, p.fst) ∈ S_closed}
  have hA_meas : ∀ i, MeasurableSet (A_chart i) := fun i ↦ by
    have hm1 : MeasurableSet {p : WithLp 2 (ℝ × Euc[n]) | p.fst ∈ Ioc 0 T} :=
      measurableSet_Ioc.preimage (WithLp.continuous_fst 2 ℝ Euc[n]).measurable
    have hm2 : MeasurableSet {p : WithLp 2 (ℝ × Euc[n]) | p.snd ∈ S_param i} :=
      (hS_param_meas i).preimage (WithLp.continuous_snd 2 ℝ Euc[n]).measurable
    have hm3 : MeasurableSet {p : WithLp 2 (ℝ × Euc[n]) | (ψ i p.snd, p.fst) ∈ S_closed} :=
      hS_closed.measurableSet.preimage
        (((hψ_cont i).comp (WithLp.continuous_snd 2 ℝ Euc[n])).prodMk
          (WithLp.continuous_fst 2 ℝ Euc[n])).measurable
    exact hm1.inter (hm2.inter hm3)
  have hΩ_sub : Ω ⊆ ⋃ i : Fin (m + 1), Φ_chart i '' A_chart i := fun z hz ↦ by
    obtain ⟨x, hx_fr, s, hs_Ioc, hS_mem, hzx⟩ :=
      exists_inward_wulff_contact hn hF hconv hΩ hMC hΞ_cd hΞ_fr hc_pos hconst ⟨x₁, hx₁⟩ hz
    obtain ⟨i, hxi⟩ := mem_iUnion.mp (hB_union.symm ▸ hx_fr)
    have hpre : e i x ∈ (e i).symm ⁻¹' B i := by simpa using hxi
    rw [← himg_S_param i] at hpre
    rcases hpre with ⟨y, hyS, hng_y⟩
    have hψy : ψ i y = x := by dsimp [ψ]; rw [hng_y, (e i).symm_apply_apply]
    refine mem_iUnion.mpr ⟨i, ⟨WithLp.toLp 2 (s, y), ⟨hs_Ioc, hyS, ?_⟩, ?_⟩⟩
    · change (ψ i y, s) ∈ S_closed; rw [hψy]; exact mem_iInter₂.mpr hS_mem
    · dsimp [Φ_chart]; rwa [hψy]
  -- Evaluate chart Jacobian integrals via Tonelli and normal-graph area formula.
  let indS : Euc[n + 1] → ℝ → ℝ≥0∞ :=
    fun x s ↦ S_closed.indicator (fun q ↦ ENNReal.ofReal (detF q.1 q.2)) (x, s)
  have hindS_meas : Measurable (Function.uncurry indS) :=
    (ENNReal.measurable_ofReal.comp hdetF_cont.measurable).indicator hS_closed.measurableSet
  have hindS_le : ∀ {x : Euc[n + 1]} {s : ℝ}, x ∈ frontier Ω → s ∈ Ioc 0 T →
      indS x s ≤ ENNReal.ofReal ((1 - s / T) ^ n) := fun {x s} hx hs ↦ by
    by_cases hmem : (x, s) ∈ S_closed
    · simp only [indS, indicator_of_mem hmem]
      exact ENNReal.ofReal_le_ofReal (hdetF_bound hx hs hmem).2
    · simp [indS, indicator_of_notMem hmem]
  have hchart_bound : ∀ i : Fin (m + 1),
      volume (Φ_chart i '' A_chart i) ≤
        ∫⁻ q in Ioc 0 T ×ˢ S_param i,
          ENNReal.ofReal (Real.sqrt (1 + ‖fderiv ℝ (g i) q.2‖ ^ 2) * F (ν (ψ i q.2))) *
            indS (ψ i q.2) q.1 := fun i ↦ by
    have h1 := volume_image_le_lintegral_normDet_fderiv (e i).symm.linearIsometryEquiv (hA_meas i)
      fun p hp ↦ (normDet_fderiv_inwardCahnHoffman_chart hF hconv hMC.1 hN_eq hΞ_cd hΞ_fr
        (hg_cd_ch (pt i)) (hmem_fr_ch (pt i)) (hnorm_ch (pt i)) hp.2.1.1).1
    have hme : MeasurableEmbedding (WithLp.toLp 2 : ℝ × Euc[n] → WithLp 2 (ℝ × Euc[n])) :=
      (WithLp.homeomorphProd 2 ℝ Euc[n]).symm.measurableEmbedding
    have hmp := WithLp.volume_preserving_toLp ℝ Euc[n]
    have hrew : ∫⁻ p in A_chart i, ENNReal.ofReal (fderiv ℝ (Φ_chart i) p).toLinearMap.normDet =
        ∫⁻ q in Ioc 0 T ×ˢ S_param i,
          ENNReal.ofReal (Real.sqrt (1 + ‖fderiv ℝ (g i) q.2‖ ^ 2) * F (ν (ψ i q.2))) *
            indS (ψ i q.2) q.1 := by
      let rect : Set (WithLp 2 (ℝ × Euc[n])) :=
        (WithLp.homeomorphProd 2 ℝ Euc[n]) ⁻¹' (Ioc 0 T ×ˢ S_param i)
      have hsub_A : A_chart i ⊆ rect := fun p hp ↦ ⟨hp.1, hp.2.1⟩
      rw [← lintegral_indicator (hA_meas i)]
      have hpull : ∀ q : ℝ × Euc[n],
          rect.indicator (fun p : WithLp 2 (ℝ × Euc[n]) ↦
            ENNReal.ofReal (Real.sqrt (1 + ‖fderiv ℝ (g i) p.snd‖ ^ 2) * F (ν (ψ i p.snd))) *
              indS (ψ i p.snd) p.fst) (WithLp.toLp 2 q) =
          (Ioc 0 T ×ˢ S_param i).indicator (fun r : ℝ × Euc[n] ↦
            ENNReal.ofReal (Real.sqrt (1 + ‖fderiv ℝ (g i) r.2‖ ^ 2) * F (ν (ψ i r.2))) *
              indS (ψ i r.2) r.1) q := fun q ↦ by
        by_cases hq : q ∈ Ioc 0 T ×ˢ S_param i
        · have hqp : WithLp.toLp 2 q ∈ rect := hq
          rw [indicator_of_mem hqp, indicator_of_mem hq]; rfl
        · have hqp : WithLp.toLp 2 q ∉ rect := hq
          rw [indicator_of_notMem hqp, indicator_of_notMem hq]
      have hcongr_p : ∀ p : WithLp 2 (ℝ × Euc[n]),
          (A_chart i).indicator
            (fun w ↦ ENNReal.ofReal (fderiv ℝ (Φ_chart i) w).toLinearMap.normDet) p =
          rect.indicator (fun w ↦
            ENNReal.ofReal (Real.sqrt (1 + ‖fderiv ℝ (g i) w.snd‖ ^ 2) * F (ν (ψ i w.snd))) *
              indS (ψ i w.snd) w.fst) p := fun p ↦ by
        by_cases hp_r : p ∈ rect
        · have hy_u : p.snd ∈ U_cyl i := hp_r.2.1
          have hx_fr : ψ i p.snd ∈ frontier Ω := (hmem_fr_ch (pt i) _ hy_u).mpr (by simp; rfl)
          have hjac := (normDet_fderiv_inwardCahnHoffman_chart hF hconv hMC.1 hN_eq hΞ_cd hΞ_fr
            (hg_cd_ch (pt i)) (hmem_fr_ch (pt i)) (hnorm_ch (pt i)) hy_u).2
          by_cases hpS : (ψ i p.snd, p.fst) ∈ S_closed
          · have hpA : p ∈ A_chart i := ⟨hp_r.1, hp_r.2, hpS⟩
            have hd_nn : 0 ≤ detF (ψ i p.snd) p.fst := (hdetF_bound hx_fr hp_r.1 hpS).1
            rw [indicator_of_mem hpA, indicator_of_mem hp_r, hjac]
            dsimp [indS, detF]
            rw [indicator_of_mem hpS, abs_of_nonneg hd_nn,
              ← ENNReal.ofReal_mul (mul_nonneg (Real.sqrt_nonneg _) (hF.nonneg _))]
            congr 1; ring
          · have hpA : p ∉ A_chart i := fun h ↦ hpS h.2.2
            rw [indicator_of_notMem hpA, indicator_of_mem hp_r]
            simp [indS, indicator_of_notMem hpS]
        · have hpA : p ∉ A_chart i := fun h ↦ hp_r (hsub_A h)
          rw [indicator_of_notMem hpA, indicator_of_notMem hp_r]
      simp_rw [hcongr_p]
      rw [← hmp.map_eq, hme.lintegral_map]
      simp_rw [hpull]
      rw [lintegral_indicator (measurableSet_Ioc.prod (hS_param_meas i)), Measure.volume_eq_prod]
    exact h1.trans_eq hrew
  have htonelli : ∀ i : Fin (m + 1),
      (∫⁻ q in Ioc 0 T ×ˢ S_param i,
        ENNReal.ofReal (Real.sqrt (1 + ‖fderiv ℝ (g i) q.2‖ ^ 2) * F (ν (ψ i q.2))) *
          indS (ψ i q.2) q.1) =
        ∫⁻ x in B i, ENNReal.ofReal (F (ν x)) * (∫⁻ s in Ioc 0 T, indS x s) ∂μHE[n] := fun i ↦ by
    have hreplace_N : ∀ q ∈ Ioc 0 T ×ˢ S_param i,
        ENNReal.ofReal (Real.sqrt (1 + ‖fderiv ℝ (g i) q.2‖ ^ 2) * F (ν (ψ i q.2))) *
          indS (ψ i q.2) q.1 =
        ENNReal.ofReal (Real.sqrt (1 + ‖fderiv ℝ (g i) q.2‖ ^ 2) * F (N (ψ i q.2))) *
          indS (ψ i q.2) q.1 := fun q hq ↦ by
      have hx_fr : ψ i q.2 ∈ frontier Ω := hq.2.2.1.1
      rw [hN_eq _ hx_fr]
    have hmeas_prod : Measurable (fun q : ℝ × Euc[n] ↦
        ENNReal.ofReal (Real.sqrt (1 + ‖fderiv ℝ (g i) q.2‖ ^ 2) * F (N (ψ i q.2))) *
          indS (ψ i q.2) q.1) := by
      have hc1 : Continuous (fun q : ℝ × Euc[n] ↦
          Real.sqrt (1 + ‖fderiv ℝ (g i) q.2‖ ^ 2) * F (N (ψ i q.2))) :=
        (Real.continuous_sqrt.comp (continuous_const.add
          (((hg_cd_ch (pt i)).continuous_fderiv (by norm_num)).norm.pow 2 |>.comp
            continuous_snd))).mul
          (hF.continuous.comp (hN_cd.continuous.comp ((hψ_cont i).comp continuous_snd)))
      exact (ENNReal.measurable_ofReal.comp hc1.measurable).mul
        (hindS_meas.comp (((hψ_cont i).comp continuous_snd).prodMk continuous_fst).measurable)
    rw [setLIntegral_congr_fun (measurableSet_Ioc.prod (hS_param_meas i)) hreplace_N,
      Measure.volume_eq_prod, ← Measure.prod_restrict,
      lintegral_prod_symm _ hmeas_prod.aemeasurable]
    have hfactor : ∀ y ∈ S_param i,
        (∫⁻ s in Ioc 0 T,
          ENNReal.ofReal (Real.sqrt (1 + ‖fderiv ℝ (g i) y‖ ^ 2) * F (N (ψ i y))) *
            indS (ψ i y) s) =
        ENNReal.ofReal (Real.sqrt (1 + ‖fderiv ℝ (g i) y‖ ^ 2)) *
          (ENNReal.ofReal (F (ν (ψ i y))) * ∫⁻ s in Ioc 0 T, indS (ψ i y) s) := fun y hy ↦ by
      have hx_fr : ψ i y ∈ frontier Ω := hy.2.1.1
      have hm_s : Measurable (fun s : ℝ ↦ indS (ψ i y) s) :=
        hindS_meas.comp (measurable_const.prodMk measurable_id)
      rw [lintegral_const_mul _ hm_s,
        hN_eq _ hx_fr, ENNReal.ofReal_mul (Real.sqrt_nonneg _), mul_assoc]
    rw [setLIntegral_congr_fun (hS_param_meas i) hfactor]
    have hfin : Module.finrank ℝ Euc[n] = n := finrank_euclideanSpace_fin
    have hsurf :=
      TauCeti.lintegral_normalGraphEmbedding_image_eq_lintegral_sqrt_one_add_norm_fderiv_sq_mul
        (hS_param_meas i) (fun y _ ↦ (hg_cd_ch (pt i)).differentiable (by norm_num) y)
        (fun z ↦ ENNReal.ofReal (F (ν ((e i).symm z))) * ∫⁻ s in Ioc 0 T, indS ((e i).symm z) s)
    rw [hfin, himg_S_param i] at hsurf
    rw [← hsurf]
    have hme_e : MeasurableEmbedding ((e i).symm : WithLp 2 (ℝ × Euc[n]) → Euc[n + 1]) :=
      (e i).symm.toHomeomorph.measurableEmbedding
    have hmp_e : MeasurePreserving (e i).symm μHE[n] μHE[n] :=
      (e i).symm.toIsometryEquiv.measurePreserving_euclideanHausdorffMeasure n
    have hmap_B : Measure.map (e i).symm (μHE[n].restrict ((e i).symm ⁻¹' B i)) =
        μHE[n].restrict (B i) := by
      ext T_set hT_set
      rw [Measure.map_apply hme_e.measurable hT_set,
        Measure.restrict_apply (hme_e.measurable hT_set),
        Measure.restrict_apply hT_set, ← preimage_inter]
      exact hmp_e.measure_preimage_emb hme_e _
    rw [← hmap_B, hme_e.lintegral_map]
  -- Also evaluate the upper model integral on chart `0` via Tonelli.
  let U0 : Set (ℝ × Euc[n]) := Ioo 0 T ×ˢ U_cyl 0
  have hU0_open : IsOpen U0 := isOpen_Ioo.prod (hU_cyl_open 0)
  let f_lo : ℝ × Euc[n] → ℝ≥0∞ := fun q ↦
    ENNReal.ofReal (Real.sqrt (1 + ‖fderiv ℝ (g 0) q.2‖ ^ 2) * F (N (ψ 0 q.2))) *
      indS (ψ 0 q.2) q.1
  let f_hi : ℝ × Euc[n] → ℝ≥0∞ := fun q ↦
    ENNReal.ofReal (Real.sqrt (1 + ‖fderiv ℝ (g 0) q.2‖ ^ 2) * F (N (ψ 0 q.2))) *
      ENNReal.ofReal ((1 - q.1 / T) ^ n)
  have hf_lo_eq0 : ∫⁻ q in U0, f_lo q =
      ∫⁻ x in B 0, ENNReal.ofReal (F (ν x)) * (∫⁻ s in Ioc 0 T, indS x s) ∂μHE[n] := by
    rw [← htonelli 0]
    have hN0 : ∀ q ∈ Ioc 0 T ×ˢ S_param 0,
        ENNReal.ofReal (Real.sqrt (1 + ‖fderiv ℝ (g 0) q.2‖ ^ 2) * F (ν (ψ 0 q.2))) *
          indS (ψ 0 q.2) q.1 = f_lo q := fun q hq ↦ by
      dsimp [f_lo]; rw [hN_eq _ hq.2.2.1.1]
    rw [setLIntegral_congr_fun (measurableSet_Ioc.prod (hS_param_meas 0)) hN0,
      hS_param0, Measure.volume_eq_prod, ← Measure.prod_restrict, ← Measure.prod_restrict,
      Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  have hf_hi_eq0 : ∫⁻ q in U0, f_hi q =
      ∫⁻ x in B 0, ENNReal.ofReal (F (ν x)) * ENNReal.ofReal (T / ((n : ℝ) + 1)) ∂μHE[n] := by
    have hmeas_hi : Measurable f_hi := by
      have hc1 : Continuous (fun q : ℝ × Euc[n] ↦
          Real.sqrt (1 + ‖fderiv ℝ (g 0) q.2‖ ^ 2) * F (N (ψ 0 q.2))) :=
        (Real.continuous_sqrt.comp (continuous_const.add
          (((hg_cd_ch (pt 0)).continuous_fderiv (by norm_num)).norm.pow 2 |>.comp
            continuous_snd))).mul
          (hF.continuous.comp (hN_cd.continuous.comp ((hψ_cont 0).comp continuous_snd)))
      have hc2 : Continuous (fun q : ℝ × Euc[n] ↦ (1 - q.1 / T) ^ n) :=
        (continuous_const.sub (continuous_fst.div_const T)).pow n
      exact (ENNReal.measurable_ofReal.comp hc1.measurable).mul
        (ENNReal.measurable_ofReal.comp hc2.measurable)
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict,
      Measure.restrict_congr_set Ioo_ae_eq_Ioc, lintegral_prod_symm _ hmeas_hi.aemeasurable]
    have hfactor : ∀ y ∈ U_cyl 0,
        (∫⁻ s in Ioc 0 T, f_hi (s, y)) =
        ENNReal.ofReal (Real.sqrt (1 + ‖fderiv ℝ (g 0) y‖ ^ 2)) *
          (ENNReal.ofReal (F (ν (ψ 0 y))) * ENNReal.ofReal (T / ((n : ℝ) + 1))) := fun y hy ↦ by
      have hyS : y ∈ S_param 0 := by rwa [hS_param0]
      have hx_fr : ψ 0 y ∈ frontier Ω := hyS.2.1.1
      have hmeas_p : Measurable (fun s : ℝ ↦ ENNReal.ofReal ((1 - s / T) ^ n)) :=
        ENNReal.measurable_ofReal.comp
          (((continuous_const (y := (1 : ℝ))).sub (continuous_id.div_const T)).pow n).measurable
      dsimp [f_hi]
      rw [lintegral_const_mul _ hmeas_p, lintegral_one_sub_div_pow n hT_pos, hN_eq _ hx_fr,
        ENNReal.ofReal_mul (Real.sqrt_nonneg _), mul_assoc]
    rw [← hS_param0, setLIntegral_congr_fun (hS_param_meas 0) fun y hy ↦
      hfactor y (hS_param0 ▸ hy)]
    have hfin : Module.finrank ℝ Euc[n] = n := finrank_euclideanSpace_fin
    have hsurf :=
      TauCeti.lintegral_normalGraphEmbedding_image_eq_lintegral_sqrt_one_add_norm_fderiv_sq_mul
        (hS_param_meas 0) (fun y _ ↦ (hg_cd_ch (pt 0)).differentiable (by norm_num) y)
        (fun z ↦ ENNReal.ofReal (F (ν ((e 0).symm z))) * ENNReal.ofReal (T / ((n : ℝ) + 1)))
    rw [hfin, himg_S_param 0] at hsurf
    rw [← hsurf]
    have hme_e : MeasurableEmbedding ((e 0).symm : WithLp 2 (ℝ × Euc[n]) → Euc[n + 1]) :=
      (e 0).symm.toHomeomorph.measurableEmbedding
    have hmp_e : MeasurePreserving (e 0).symm μHE[n] μHE[n] :=
      (e 0).symm.toIsometryEquiv.measurePreserving_euclideanHausdorffMeasure n
    have hmap_B : Measure.map (e 0).symm (μHE[n].restrict ((e 0).symm ⁻¹' B 0)) =
        μHE[n].restrict (B 0) := by
      ext T_set hT_set
      rw [Measure.map_apply hme_e.measurable hT_set,
        Measure.restrict_apply (hme_e.measurable hT_set),
        Measure.restrict_apply hT_set, ← preimage_inter]
      exact hmp_e.measure_preimage_emb hme_e _
    rw [← hmap_B, hme_e.lintegral_map]
  -- Total surface integral of the upper bound equals `volume Ω`.
  have hsum_hi : (∑ i : Fin (m + 1),
      ∫⁻ x in B i, ENNReal.ofReal (F (ν x)) * ENNReal.ofReal (T / ((n : ℝ) + 1)) ∂μHE[n]) =
        volume Ω := by
    have hiUnion := lintegral_iUnion (μ := μHE[n]) hB_meas hB_disj
      (fun x ↦ ENNReal.ofReal (F (ν x)) * ENNReal.ofReal (T / ((n : ℝ) + 1)))
    rw [tsum_fintype, hB_union] at hiUnion
    rw [← hiUnion]
    have hint_F : IntegrableOn (fun x ↦ F (ν x)) (frontier Ω) μHE[n] := by
      have : IsFiniteMeasure (μHE[n].restrict (frontier Ω)) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact hΩo.measure_frontier_lt_top⟩
      have hcont : Continuous (fun x ↦ F (N x)) := hF.continuous.comp hN_cd.continuous
      obtain ⟨C₀, hC₀⟩ := hΩo.isCompact_frontier.exists_bound_of_continuousOn hcont.continuousOn
      have hint0 : IntegrableOn (fun x ↦ F (N x)) (frontier Ω) μHE[n] :=
        Integrable.of_bound hcont.aestronglyMeasurable C₀ (by
          filter_upwards [ae_restrict_mem isClosed_frontier.measurableSet] with x hx
          exact hC₀ x hx)
      exact hint0.congr_fun (fun x hx ↦ by dsimp; rw [hN_eq x hx]) isClosed_frontier.measurableSet
    have hlint_F : ∫⁻ x in frontier Ω, ENNReal.ofReal (F (ν x)) ∂μHE[n] =
        ENNReal.ofReal (anisotropicPerimeter n F Ω ν) := by
      rw [anisotropicPerimeter_def, ← ofReal_integral_eq_lintegral_ofReal hint_F]
      exact Eventually.of_forall fun x ↦ hF.nonneg (ν x)
    have hpull_c : (∫⁻ x in frontier Ω,
        ENNReal.ofReal (F (ν x)) * ENNReal.ofReal (T / ((n : ℝ) + 1)) ∂μHE[n]) =
        ENNReal.ofReal (T / ((n : ℝ) + 1)) *
          ∫⁻ x in frontier Ω, ENNReal.ofReal (F (ν x)) ∂μHE[n] := by
      simp_rw [mul_comm _ (ENNReal.ofReal (T / ((n : ℝ) + 1)))]
      exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    rw [hpull_c, hlint_F, hvol_mink,
      ENNReal.ofReal_mul (div_nonneg hT_pos.le (by positivity))]
  -- Squeeze on chart `0`!
  have hpiece_le : ∀ i : Fin (m + 1),
      (∫⁻ x in B i, ENNReal.ofReal (F (ν x)) * (∫⁻ s in Ioc 0 T, indS x s) ∂μHE[n]) ≤
        ∫⁻ x in B i, ENNReal.ofReal (F (ν x)) * ENNReal.ofReal (T / ((n : ℝ) + 1)) ∂μHE[n] :=
    fun i ↦ setLIntegral_mono' (hB_meas i) fun x hx ↦ by
      gcongr
      rw [← lintegral_one_sub_div_pow n hT_pos]
      exact setLIntegral_mono' measurableSet_Ioc fun s hs ↦ hindS_le hx.1.1 hs
  have hvol_le_sum : volume Ω ≤
      ∑ i : Fin (m + 1),
        ∫⁻ x in B i, ENNReal.ofReal (F (ν x)) * (∫⁻ s in Ioc 0 T, indS x s) ∂μHE[n] := by
    calc volume Ω ≤ volume (⋃ i : Fin (m + 1), Φ_chart i '' A_chart i) := measure_mono hΩ_sub
      _ ≤ ∑ i : Fin (m + 1), volume (Φ_chart i '' A_chart i) := measure_iUnion_fintype_le _ _
      _ ≤ ∑ i : Fin (m + 1),
            ∫⁻ x in B i, ENNReal.ofReal (F (ν x)) * (∫⁻ s in Ioc 0 T, indS x s) ∂μHE[n] :=
          Finset.sum_le_sum fun i _ ↦ (hchart_bound i).trans_eq (htonelli i)
  have hI0_eq : ∫⁻ q in U0, f_lo q = ∫⁻ q in U0, f_hi q := by
    let R_lo := ∑ i ∈ Finset.univ.erase (0 : Fin (m + 1)),
      ∫⁻ x in B i, ENNReal.ofReal (F (ν x)) * (∫⁻ s in Ioc 0 T, indS x s) ∂μHE[n]
    let R_hi := ∑ i ∈ Finset.univ.erase (0 : Fin (m + 1)),
      ∫⁻ x in B i, ENNReal.ofReal (F (ν x)) * ENNReal.ofReal (T / ((n : ℝ) + 1)) ∂μHE[n]
    have hsplit_lo : (∑ i : Fin (m + 1),
        ∫⁻ x in B i, ENNReal.ofReal (F (ν x)) * (∫⁻ s in Ioc 0 T, indS x s) ∂μHE[n]) =
        (∫⁻ q in U0, f_lo q) + R_lo := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (m + 1))), hf_lo_eq0]
    have hsplit_hi : volume Ω = (∫⁻ q in U0, f_hi q) + R_hi := by
      rw [← hsum_hi, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (m + 1))), hf_hi_eq0]
    have hR_le : R_lo ≤ R_hi := Finset.sum_le_sum fun i _ ↦ hpiece_le i
    have h0_le : ∫⁻ q in U0, f_lo q ≤ ∫⁻ q in U0, f_hi q := by
      rw [hf_lo_eq0, hf_hi_eq0]; exact hpiece_le 0
    have htot_fin : (∫⁻ q in U0, f_hi q) + R_hi < ⊤ := hsplit_hi ▸ hΩ.2.1.measure_lt_top
    have hR_fin : R_hi ≠ ⊤ := (lt_of_le_of_lt le_add_self htot_fin).ne
    have hge_tot : (∫⁻ q in U0, f_hi q) + R_hi ≤ (∫⁻ q in U0, f_lo q) + R_lo := by
      rw [← hsplit_hi, ← hsplit_lo]; exact hvol_le_sum
    refine le_antisymm h0_le ?_
    have hstep1 : (∫⁻ q in U0, f_hi q) + R_hi ≤ (∫⁻ q in U0, f_lo q) + R_hi :=
      hge_tot.trans (add_le_add le_rfl hR_le)
    exact (ENNReal.add_le_add_iff_right hR_fin).mp hstep1
  have hI0_fin : ∫⁻ q in U0, f_hi q ≠ ⊤ := by
    have hle : ∫⁻ q in U0, f_hi q ≤ volume Ω := by
      rw [hf_hi_eq0, ← hsum_hi]
      exact Finset.single_le_sum
        (f := fun i : Fin (m + 1) ↦
          ∫⁻ x in B i, ENNReal.ofReal (F (ν x)) * ENNReal.ofReal (T / ((n : ℝ) + 1)) ∂μHE[n])
        (fun _ _ ↦ zero_le) (Finset.mem_univ (0 : Fin (m + 1)))
    exact (lt_of_le_of_lt hle hΩ.2.1.measure_lt_top).ne
  have hf_le_U0 : ∀ q ∈ U0, f_lo q ≤ f_hi q := fun q hq ↦ by
    have hyS : q.2 ∈ S_param 0 := by rw [hS_param0]; exact hq.2
    dsimp [f_lo, f_hi]
    gcongr
    exact hindS_le hyS.2.1.1 ⟨hq.1.1, hq.1.2.le⟩
  have hweight_cont : Continuous (fun q : ℝ × Euc[n] ↦
      Real.sqrt (1 + ‖fderiv ℝ (g 0) q.2‖ ^ 2) * F (N (ψ 0 q.2)) * (1 - q.1 / T) ^ n) :=
    ((Real.continuous_sqrt.comp (continuous_const.add
      (((hg_cd_ch (pt 0)).continuous_fderiv (by norm_num)).norm.pow 2 |>.comp continuous_snd))).mul
      (hF.continuous.comp (hN_cd.continuous.comp ((hψ_cont 0).comp continuous_snd)))).mul
      ((continuous_const.sub (continuous_fst.div_const T)).pow n)
  have hweight_pos : ∀ q ∈ U0,
      0 < Real.sqrt (1 + ‖fderiv ℝ (g 0) q.2‖ ^ 2) * F (N (ψ 0 q.2)) * (1 - q.1 / T) ^ n :=
    fun q hq ↦ by
      have hyS : q.2 ∈ S_param 0 := by rw [hS_param0]; exact hq.2
      have hx_fr : ψ 0 q.2 ∈ frontier Ω := hyS.2.1.1
      have hν1 : ‖ν (ψ 0 q.2)‖ = 1 := (hMC.1 _ hx_fr).1
      have hν_ne : ν (ψ 0 q.2) ≠ 0 := fun h0 ↦ by simp [h0] at hν1
      rw [hN_eq _ hx_fr]
      have h1_lt : q.1 / T < 1 := (div_lt_one hT_pos).mpr hq.1.2
      exact mul_pos (mul_pos (Real.sqrt_pos.mpr (by positivity)) (hF.pos_of_ne_zero hν_ne))
        (pow_pos (by linarith) n)
  -- Step A: Every `q ∈ U0` satisfies `(ψ 0 q.2, q.1) ∈ S_closed`.
  have hU0_in_S : ∀ q ∈ U0, (ψ 0 q.2, q.1) ∈ S_closed := by
    intro q₀ hq₀
    by_contra hnotS
    have heq_q₀ := eq_on_open_of_le_of_setLIntegral_eq hU0_open hf_le_U0 hI0_fin hI0_eq hq₀
      fun _ ↦ by
        let w₀ := Real.sqrt (1 + ‖fderiv ℝ (g 0) q₀.2‖ ^ 2) * F (N (ψ 0 q₀.2)) * (1 - q₀.1 / T) ^ n
        have hw₀_pos : 0 < w₀ := hweight_pos q₀ hq₀
        let V_pos := {q : ℝ × Euc[n] | w₀ / 2 <
          Real.sqrt (1 + ‖fderiv ℝ (g 0) q.2‖ ^ 2) * F (N (ψ 0 q.2)) * (1 - q.1 / T) ^ n}
        let V_out := {q : ℝ × Euc[n] | (ψ 0 q.2, q.1) ∉ S_closed}
        have hV_open : IsOpen (U0 ∩ V_pos ∩ V_out) :=
          (hU0_open.inter (isOpen_lt continuous_const hweight_cont)).inter
            (hS_closed.isOpen_compl.preimage
              (((hψ_cont 0).comp continuous_snd).prodMk continuous_fst))
        refine ⟨U0 ∩ V_pos ∩ V_out, hV_open, ⟨⟨hq₀, half_lt_self hw₀_pos⟩, hnotS⟩,
          fun _ h ↦ h.1.1, ENNReal.ofReal (w₀ / 2),
          (ENNReal.ofReal_pos.mpr (half_pos hw₀_pos)).ne', fun q hq ↦ ?_⟩
        have hflo0 : f_lo q = 0 := by simp [f_lo, indS, indicator_of_notMem hq.2]
        rw [hflo0, zero_add]
        have hfhi_eq : f_hi q = ENNReal.ofReal
            (Real.sqrt (1 + ‖fderiv ℝ (g 0) q.2‖ ^ 2) * F (N (ψ 0 q.2)) * (1 - q.1 / T) ^ n) := by
          dsimp [f_hi]
          have hyS : q.2 ∈ S_param 0 := by rw [hS_param0]; exact hq.1.1.2
          have hN_nn : 0 ≤ F (N (ψ 0 q.2)) := by rw [hN_eq _ hyS.2.1.1]; exact hF.nonneg _
          rw [← ENNReal.ofReal_mul (mul_nonneg (Real.sqrt_nonneg _) hN_nn)]
        rw [hfhi_eq]
        exact ENNReal.ofReal_le_ofReal (le_of_lt hq.1.2)
    have hflo0 : f_lo q₀ = 0 := by simp [f_lo, indS, indicator_of_notMem hnotS]
    rw [hflo0] at heq_q₀
    have hfhi_pos : 0 < f_hi q₀ := by
      have hyS : q₀.2 ∈ S_param 0 := by rw [hS_param0]; exact hq₀.2
      have hN_nn : 0 ≤ F (N (ψ 0 q₀.2)) := by rw [hN_eq _ hyS.2.1.1]; exact hF.nonneg _
      dsimp [f_hi]
      rw [← ENNReal.ofReal_mul (mul_nonneg (Real.sqrt_nonneg _) hN_nn)]
      exact ENNReal.ofReal_pos.mpr (hweight_pos q₀ hq₀)
    exact hfhi_pos.ne heq_q₀
  -- Deduce `{w | F_*(w - (x₁ - T • ∇F(ν x₁))) < T} ⊆ Ω` by letting `s ↑ T` along `y = 0`.
  have hinsc_T : {w : Euc[n + 1] | dualNorm F (w - (x₁ - T • gradient F (ν x₁))) < T} ⊆ Ω := by
    intro w hw
    have hcont_s : Continuous (fun s : ℝ ↦
        s - dualNorm F (w - (x₁ - s • gradient F (ν x₁)))) :=
      continuous_id.sub
        (hFstar.continuous.comp (continuous_const.sub
          (continuous_const.sub (continuous_id.smul continuous_const))))
    have hpos_T : 0 < T - dualNorm F (w - (x₁ - T • gradient F (ν x₁))) := sub_pos.mpr hw
    have hev := (hcont_s.tendsto T).eventually (lt_mem_nhds hpos_T)
    obtain ⟨δ, hδ, hδ_prop⟩ := Metric.eventually_nhds_iff.mp hev
    let s₁ : ℝ := max (T / 2) (T - δ / 2)
    have hs₁_Ioo : s₁ ∈ Ioo 0 T :=
      ⟨lt_of_lt_of_le (half_pos hT_pos) (le_max_left _ _),
        max_lt (half_lt_self hT_pos) (by linarith)⟩
    have hs₁_dist : dist s₁ T < δ := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hs₁_Ioo.2)]
      have hge : T - δ / 2 ≤ s₁ := le_max_right _ _
      linarith
    have hlt_s₁ : dualNorm F (w - (x₁ - s₁ • gradient F (ν x₁))) < s₁ :=
      sub_pos.mp (hδ_prop hs₁_dist)
    have hmem_S := hU0_in_S (s₁, 0) ⟨hs₁_Ioo, h0_in_U0⟩
    rw [hψ0_zero] at hmem_S
    exact hinsc_of_S hx₁ hs₁_Ioo.1 hmem_S hlt_s₁
  -- Step B: At `q₁ = (T / 2, 0) ∈ U0`, `f_lo q₁ = f_hi q₁`, hence `detF x₁ (T / 2) = (1 - 1/2)^n`.
  let q₁ : ℝ × Euc[n] := (T / 2, 0)
  have hq₁_U0 : q₁ ∈ U0 := ⟨⟨half_pos hT_pos, half_lt_self hT_pos⟩, h0_in_U0⟩
  have hlo_cont_on_U0 : ∀ q ∈ U0,
      f_lo q = ENNReal.ofReal
        (Real.sqrt (1 + ‖fderiv ℝ (g 0) q.2‖ ^ 2) * F (N (ψ 0 q.2)) * detF (ψ 0 q.2) q.1) := by
    intro q hq
    have hqS := hU0_in_S q hq
    have hyS : q.2 ∈ S_param 0 := by rw [hS_param0]; exact hq.2
    have hN_nn : 0 ≤ F (N (ψ 0 q.2)) := by rw [hN_eq _ hyS.2.1.1]; exact hF.nonneg _
    dsimp [f_lo, indS]
    rw [indicator_of_mem hqS, ← ENNReal.ofReal_mul (mul_nonneg (Real.sqrt_nonneg _) hN_nn)]
  have hhi_val_on_U0 : ∀ q ∈ U0,
      f_hi q = ENNReal.ofReal
        (Real.sqrt (1 + ‖fderiv ℝ (g 0) q.2‖ ^ 2) * F (N (ψ 0 q.2)) * (1 - q.1 / T) ^ n) := by
    intro q hq
    have hyS : q.2 ∈ S_param 0 := by rw [hS_param0]; exact hq.2
    have hN_nn : 0 ≤ F (N (ψ 0 q.2)) := by rw [hN_eq _ hyS.2.1.1]; exact hF.nonneg _
    dsimp [f_hi]
    rw [← ENNReal.ofReal_mul (mul_nonneg (Real.sqrt_nonneg _) hN_nn)]
  have heq_q₁ : f_lo q₁ = f_hi q₁ := by
    refine eq_on_open_of_le_of_setLIntegral_eq hU0_open hf_le_U0 hI0_fin hI0_eq hq₁_U0 fun hlt ↦ ?_
    rw [hlo_cont_on_U0 q₁ hq₁_U0, hhi_val_on_U0 q₁ hq₁_U0] at hlt
    let val_lo : ℝ × Euc[n] → ℝ := fun q ↦
      Real.sqrt (1 + ‖fderiv ℝ (g 0) q.2‖ ^ 2) * F (N (ψ 0 q.2)) * detF (ψ 0 q.2) q.1
    let val_hi : ℝ × Euc[n] → ℝ := fun q ↦
      Real.sqrt (1 + ‖fderiv ℝ (g 0) q.2‖ ^ 2) * F (N (ψ 0 q.2)) * (1 - q.1 / T) ^ n
    have hdiff_pos : 0 < val_hi q₁ - val_lo q₁ := by
      have hlt_r : val_lo q₁ < val_hi q₁ := by
        by_contra hge; push Not at hge
        exact (not_le_of_gt hlt) (ENNReal.ofReal_le_ofReal hge)
      linarith
    have hdiff_cont : Continuous (fun q ↦ val_hi q - val_lo q) :=
      hweight_cont.sub
        (((Real.continuous_sqrt.comp (continuous_const.add
          ((((hg_cd_ch (pt 0)).continuous_fderiv (by norm_num)).norm.pow 2).comp
            continuous_snd))).mul
          (hF.continuous.comp (hN_cd.continuous.comp ((hψ_cont 0).comp continuous_snd)))).mul
          (hdetF_cont.comp (((hψ_cont 0).comp continuous_snd).prodMk continuous_fst)))
    let ε : ℝ := (val_hi q₁ - val_lo q₁) / 2
    have hε_pos : 0 < ε := half_pos hdiff_pos
    let V_gap := U0 ∩ {q | ε < val_hi q - val_lo q}
    have hV_open : IsOpen V_gap := hU0_open.inter (isOpen_lt continuous_const hdiff_cont)
    refine ⟨V_gap, hV_open, ⟨hq₁_U0, half_lt_self hdiff_pos⟩, inter_subset_left,
      ENNReal.ofReal ε, (ENNReal.ofReal_pos.mpr hε_pos).ne', fun q hq ↦ ?_⟩
    have hyS : q.2 ∈ S_param 0 := by rw [hS_param0]; exact hq.1.2
    have hlo_nn : 0 ≤ val_lo q := by
      have hN_nn : 0 ≤ F (N (ψ 0 q.2)) := by rw [hN_eq _ hyS.2.1.1]; exact hF.nonneg _
      have hd_nn : 0 ≤ detF (ψ 0 q.2) q.1 :=
        (hdetF_bound hyS.2.1.1 ⟨hq.1.1.1, hq.1.1.2.le⟩ (hU0_in_S q hq.1)).1
      exact mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hN_nn) hd_nn
    have hgap_q : ε < val_hi q - val_lo q := hq.2
    rw [hlo_cont_on_U0 q hq.1, hhi_val_on_U0 q hq.1, ← ENNReal.ofReal_add hlo_nn hε_pos.le]
    exact ENNReal.ofReal_le_ofReal (by dsimp [val_lo, val_hi] at hgap_q; linarith)
  rw [hlo_cont_on_U0 q₁ hq₁_U0, hhi_val_on_U0 q₁ hq₁_U0] at heq_q₁
  have hhi_pos_q₁ : 0 <
      Real.sqrt (1 + ‖fderiv ℝ (g 0) q₁.2‖ ^ 2) * F (N (ψ 0 q₁.2)) * (1 - q₁.1 / T) ^ n :=
    hweight_pos q₁ hq₁_U0
  have hlo_nn_q₁ : 0 ≤
      Real.sqrt (1 + ‖fderiv ℝ (g 0) q₁.2‖ ^ 2) * F (N (ψ 0 q₁.2)) * detF (ψ 0 q₁.2) q₁.1 := by
    have hN_nn : 0 ≤ F (N x₁) := by rw [hN_eq x₁ hx₁]; exact hF.nonneg _
    have hd_nn : 0 ≤ detF x₁ (T / 2) :=
      (hdetF_bound hx₁ ⟨half_pos hT_pos, (half_lt_self hT_pos).le⟩
        (by simpa [q₁, hψ0_zero] using hU0_in_S q₁ hq₁_U0)).1
    dsimp [q₁]; rw [hψ0_zero]
    exact mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hN_nn) hd_nn
  have hreal_eq := (ENNReal.ofReal_eq_ofReal_iff hlo_nn_q₁ hhi_pos_q₁.le).mp heq_q₁
  have hfac_pos : 0 < Real.sqrt (1 + ‖fderiv ℝ (g 0) 0‖ ^ 2) * F (N x₁) := by
    have hν1 : ‖ν x₁‖ = 1 := (hMC.1 x₁ hx₁).1
    have hν_ne : ν x₁ ≠ 0 := fun h0 ↦ by simp [h0] at hν1
    rw [hN_eq x₁ hx₁]
    exact mul_pos (Real.sqrt_pos.mpr (by positivity)) (hF.pos_of_ne_zero hν_ne)
  dsimp [q₁] at hreal_eq
  rw [hψ0_zero] at hreal_eq
  have hdet_eq_half : detF x₁ (T / 2) = (1 - (T / 2) / T) ^ n :=
    mul_left_cancel₀ hfac_pos.ne' hreal_eq
  have hmem_W1 := fderiv_cahnHoffman_mem_orth hF hconv hMC.1 hx₁ isOpen_univ (mem_univ x₁)
    hΞ_cd.contDiffOn (fun y hy ↦ hΞ_fr y hy.2)
  have hdet_umb : (1 - (T / 2) • ((fderiv ℝ Ξ x₁).toLinearMap.restrict hmem_W1)).det =
      (1 - (T / 2) * HF x₁ / (n : ℝ)) ^ n := by
    have hν1 : ‖ν x₁‖ = 1 := (hMC.1 x₁ hx₁).1
    rw [← ambWeingartenDet_eq_det_restrict (hN_eq x₁ hx₁) hν1 hmem_W1 (T / 2)]
    change detF x₁ (T / 2) = _
    rw [hdet_eq_half, hconst x₁ hx₁]
    congr 1; dsimp [T]; field_simp [hc_pos.ne', hn_pos.ne']
  have hs_lt_n : (T / 2) * HF x₁ < (n : ℝ) := by
    rw [hconst x₁ hx₁]; dsimp [T]
    have h1 : (n : ℝ) / c / 2 * c = (n : ℝ) / 2 := by field_simp [hc_pos.ne']
    rw [h1]; linarith
  have hinsc_half :
      {w : Euc[n + 1] | dualNorm F (w - (x₁ - (T / 2) • gradient F (ν x₁))) < T / 2} ⊆ Ω :=
    hinsc_of_S hx₁ (half_pos hT_pos) (by simpa [q₁, hψ0_zero] using hU0_in_S q₁ hq₁_U0)
  have humb := inscribed_wulff_umbilic_of_det_eq hn hF hconv hMC hx₁ isOpen_univ (mem_univ x₁)
    hΞ_cd.contDiffOn (fun y hy ↦ hΞ_fr y hy.2) (half_pos hT_pos) hs_lt_n hinsc_half hdet_umb
  rw [hconst x₁ hx₁] at humb
  exact ⟨hinsc_T, humb⟩

private lemma exists_open_inter_frontier_wulff_subset {n : ℕ} (hn : 1 ≤ n)
    {F : Euc[n + 1] → ℝ} (hF : IsAnisotropicNorm F) (hconv : IsUniformlyConvexSq F)
    {Ω : Set Euc[n + 1]} (hΩ : IsC2BoundedOpen n Ω)
    {ν Ξ : Euc[n + 1] → Euc[n + 1]} (hν : IsOutwardUnitNormal Ω ν)
    (hΞ_cd : ContDiff ℝ 1 Ξ) (hΞ_fr : ∀ x ∈ frontier Ω, Ξ x = gradient F (ν x))
    {t : ℝ} (ht : 0 < t)
    (humb : ∀ z ∈ frontier Ω, ∀ v ∈ (ℝ ∙ ν z)ᗮ, fderiv ℝ Ξ z v = t⁻¹ • v)
    {x₀ x : Euc[n + 1]} (hx_fr : x ∈ frontier Ω) (hx_c : x - t • Ξ x = x₀) :
    ∃ U : Set Euc[n + 1], IsOpen U ∧ x ∈ U ∧
      U ∩ frontier {w : Euc[n + 1] | dualNorm F (w - x₀) < t} ⊆
        {z ∈ frontier Ω | z - t • Ξ z = x₀} := by
  obtain ⟨e, g, a, b, hex, heν, ha, hb, hg_cd, -, hg0, -, -, hmem_fr, -, hnorm_f⟩ :=
    exists_c2GraphChart_of_isC2BoundedOpen hn hΩ hν hx_fr
  have he0 : e.symm 0 = x := by rw [← hex, e.symm_apply_apply]
  have he_symm_e1 : e.symm.linearIsometryEquiv (WithLp.toLp 2 ((1 : ℝ), (0 : Euc[n]))) = -ν x := by
    have hsymm_l : e.symm.linearIsometryEquiv = e.linearIsometryEquiv.symm := rfl
    rw [hsymm_l, LinearIsometryEquiv.symm_apply_eq]
    exact heν.symm
  let ψ : Euc[n] → Euc[n + 1] := fun y ↦ e.symm (TauCeti.normalGraphEmbedding g y)
  let U_cyl : Set Euc[n] := TauCeti.normalGraphEmbedding g ⁻¹' TauCeti.normalCylinder a b
  have hU_cyl_open : IsOpen U_cyl :=
    (TauCeti.isOpen_normalCylinder a b).preimage (continuous_normalGraphEmbedding hg_cd.continuous)
  have hng0 : TauCeti.normalGraphEmbedding g (0 : Euc[n]) = 0 := by
    rw [normalGraphEmbedding_eq, hg0]; rfl
  have h0_in_U : (0 : Euc[n]) ∈ U_cyl := by
    change TauCeti.normalGraphEmbedding g 0 ∈ TauCeti.normalCylinder a b
    rw [hng0]; exact TauCeti.zero_mem_normalCylinder ha hb
  have hψ0 : ψ 0 = x := by dsimp [ψ]; rw [hng0, he0]
  obtain ⟨b₀, hb₀, hb₀_sub⟩ := Metric.isOpen_iff.mp hU_cyl_open 0 h0_in_U
  let C_map : Euc[n] → Euc[n + 1] := fun y ↦ ψ y - t • Ξ (ψ y)
  have hC_fd : ∀ y ∈ ball (0 : Euc[n]) b₀, HasFDerivAt C_map (0 : Euc[n] →L[ℝ] Euc[n + 1]) y :=
    fun y hy ↦ by
      have hy_cyl : y ∈ U_cyl := hb₀_sub hy
      have hy_fr : ψ y ∈ frontier Ω := (hmem_fr _ hy_cyl).mpr (by simp)
      have hgd : DifferentiableAt ℝ g y := hg_cd.differentiable (by norm_num) y
      let Gy : Euc[n] →L[ℝ] Euc[n + 1] :=
        e.symm.linearIsometryEquiv.toContinuousLinearEquiv.toContinuousLinearMap.comp
          (fderiv ℝ g y).normalGraphL
      have hψ_fd : HasFDerivAt ψ Gy y :=
        (affineIsometryEquiv_hasFDerivAt e.symm _).comp y hgd.hasFDerivAt.normalGraphEmbedding
      have hGy_orth : ∀ u : Euc[n], Gy u ∈ (ℝ ∙ ν (ψ y))ᗮ := fun u ↦ by
        rw [Submodule.mem_orthogonal_singleton_iff_inner_left,
          ← e.linearIsometryEquiv.inner_map_map]
        have heGy : e.linearIsometryEquiv (Gy u) = WithLp.toLp 2 (fderiv ℝ g y u, u) := by
          dsimp [Gy]
          have hsymm : e.symm.linearIsometryEquiv = e.linearIsometryEquiv.symm := rfl
          rw [hsymm, e.linearIsometryEquiv.apply_symm_apply,
            ContinuousLinearMap.normalGraphL_apply, normalGraphEmbedding_eq]
        have heν_y : e.linearIsometryEquiv (ν (ψ y)) =
            -(Real.sqrt (1 + ‖fderiv ℝ g y‖ ^ 2))⁻¹ • WithLp.toLp 2 (1, -gradient g y) :=
          hnorm_f y hy_cyl
        rw [heGy, heν_y, real_inner_smul_right, WithLp.prod_inner_apply]
        have hg_grad : fderiv ℝ g y u = inner ℝ (gradient g y) u := by
          rw [← InnerProductSpace.toDual_apply_apply]
          exact congrArg (fun M : Euc[n] →L[ℝ] ℝ ↦ M u)
            (hasGradientAt_iff_hasFDerivAt.mp hgd.hasGradientAt).fderiv
        simp only [RCLike.inner_apply, conj_trivial, inner_neg_right]
        rw [hg_grad, real_inner_comm (gradient g y) u]
        ring
      have h1 := hψ_fd.sub
        (((hΞ_cd.differentiable one_ne_zero (ψ y)).hasFDerivAt.comp y hψ_fd).const_smul t)
      refine h1.congr_fderiv ?_
      ext u
      simp only [sub_apply, smul_apply, ContinuousLinearMap.comp_apply, zero_apply]
      rw [humb (ψ y) hy_fr (Gy u) (hGy_orth u), smul_smul, mul_inv_cancel₀ ht.ne',
        one_smul, sub_self]
  have hC_const : ∀ y ∈ ball (0 : Euc[n]) b₀, C_map y = x₀ := fun y hy ↦ by
    have heq := isOpen_ball.is_const_of_fderiv_eq_zero (convex_ball (0 : Euc[n]) b₀).isPreconnected
      (fun w hw ↦ (hC_fd w hw).differentiableAt.differentiableWithinAt)
      (fun w hw ↦ (hC_fd w hw).fderiv) hy (mem_ball_self hb₀)
    rw [heq]; dsimp [C_map]; rw [hψ0, hx_c]
  -- Step 2: Strict decrease of `s ↦ dualNorm F (t⁻¹ • (e.symm (s, y) - x₀))` near `0`.
  let α : WithLp 2 (ℝ × Euc[n]) → Euc[n + 1] := fun z ↦ t⁻¹ • (e.symm z - x₀)
  let δF : WithLp 2 (ℝ × Euc[n]) → ℝ := fun z ↦ dualNorm F (α z)
  have hα_cd : ContDiff ℝ 2 α :=
    ((affineIsometryEquiv_contDiff e.symm).sub (contDiff_const (c := x₀))).const_smul t⁻¹
  have hν1 : ‖ν x‖ = 1 := (hν x hx_fr).1
  have hν_ne : ν x ≠ 0 := fun h0 ↦ by simp [h0] at hν1
  have hα0 : α 0 = gradient F (ν x) := by
    dsimp [α]
    have hdiff : x - x₀ = t • Ξ x := by rw [← hx_c]; abel
    rw [he0, hdiff, hΞ_fr x hx_fr, inv_smul_smul₀ ht.ne']
  have hα0_ne : α 0 ≠ 0 := fun h0 ↦ by
    have h1 := dualNorm_gradient_eq_one hF hconv hν_ne
    rw [← hα0, h0, dualNorm_zero] at h1; norm_num at h1
  let U_nz : Set (WithLp 2 (ℝ × Euc[n])) := {z | α z ≠ 0}
  have hU_nz_open : IsOpen U_nz := isOpen_compl_singleton.preimage hα_cd.continuous
  have hδF_cd : ContDiffOn ℝ 2 δF U_nz :=
    (contDiffOn_dualNorm hF hconv).comp hα_cd.contDiffOn fun _ hz ↦ hz
  have hd1_cont : ContinuousOn
      (fun z ↦ fderiv ℝ δF z (WithLp.toLp 2 ((1 : ℝ), (0 : Euc[n])))) U_nz :=
    (hδF_cd.continuousOn_fderiv_of_isOpen hU_nz_open one_le_two).clm_apply continuousOn_const
  have hd1_zero : fderiv ℝ δF 0 (WithLp.toLp 2 ((1 : ℝ), (0 : Euc[n]))) < 0 := by
    have hd_du : HasFDerivAt (dualNorm F)
        (InnerProductSpace.toDual ℝ Euc[n + 1] (gradient (dualNorm F) (α 0))) (α 0) :=
      hasGradientAt_iff_hasFDerivAt.mp
        (((contDiffOn_dualNorm hF hconv).contDiffAt
          (isOpen_compl_singleton.mem_nhds hα0_ne)).differentiableAt (by norm_num)).hasGradientAt
    have hd_α : HasFDerivAt α
        (t⁻¹ • e.symm.linearIsometryEquiv.toContinuousLinearEquiv.toContinuousLinearMap) 0 :=
      ((affineIsometryEquiv_hasFDerivAt e.symm 0).sub_const x₀).const_smul t⁻¹
    have hcomp : HasFDerivAt δF _ 0 := hd_du.comp 0 hd_α
    rw [hcomp.fderiv]
    simp only [ContinuousLinearMap.comp_apply, smul_apply,
      InnerProductSpace.toDual_apply_apply, ContinuousLinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv]
    rw [he_symm_e1, hα0, gradient_dualNorm_gradient_F hF hconv hν_ne, smul_neg, inner_neg_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, hν1, one_pow,
      mul_one, neg_lt_zero]
    exact mul_pos (inv_pos.mpr (hF.pos_of_ne_zero hν_ne)) (inv_pos.mpr ht)
  let U_neg : Set (WithLp 2 (ℝ × Euc[n])) :=
    {z ∈ U_nz | fderiv ℝ δF z (WithLp.toLp 2 ((1 : ℝ), (0 : Euc[n]))) < 0}
  have hU_neg_open : IsOpen U_neg := hd1_cont.isOpen_inter_preimage hU_nz_open isOpen_Iio
  obtain ⟨r₁, hr₁, hr₁_sub⟩ := Metric.isOpen_iff.mp hU_neg_open 0 ⟨hα0_ne, hd1_zero⟩
  let a₁ : ℝ := min a (r₁ / 2)
  have ha₁ : 0 < a₁ := lt_min ha (half_pos hr₁)
  obtain ⟨r₂, hr₂, hr₂_g⟩ := Metric.isOpen_iff.mp
    (isOpen_lt hg_cd.continuous.abs (continuous_const (y := a₁))) (0 : Euc[n]) (by simp [hg0, ha₁])
  let b₁ : ℝ := min b (min b₀ (min (r₁ / 2) r₂))
  have hb₁ : 0 < b₁ := lt_min hb (lt_min hb₀ (lt_min (half_pos hr₁) hr₂))
  have hcyl1_ball : TauCeti.normalCylinder a₁ b₁ ⊆ ball (0 : WithLp 2 (ℝ × Euc[n])) r₁ := by
    intro z hz
    rw [TauCeti.mem_normalCylinder] at hz
    rw [Metric.mem_ball, dist_zero_right, ← sq_lt_sq₀ (norm_nonneg _) hr₁.le,
      WithLp.prod_norm_sq_eq_of_L2]
    have h1 : |z.fst| < r₁ / 2 := (abs_lt.mpr ⟨hz.1, hz.2.1⟩).trans_le (min_le_right _ _)
    have h2 : ‖z.snd‖ < r₁ / 2 :=
      hz.2.2.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have h1sq : ‖z.fst‖ ^ 2 < (r₁ / 2) ^ 2 := by
      rw [Real.norm_eq_abs]; exact sq_lt_sq' (by linarith [abs_nonneg z.fst]) h1
    have h2sq : ‖z.snd‖ ^ 2 < (r₁ / 2) ^ 2 := sq_lt_sq' (by linarith [norm_nonneg z.snd]) h2
    linarith [sq_pos_of_pos hr₁]
  refine ⟨e.symm '' TauCeti.normalCylinder a₁ b₁,
    e.symm.toHomeomorph.isOpenMap _ (TauCeti.isOpen_normalCylinder a₁ b₁),
    ⟨0, TauCeti.zero_mem_normalCylinder ha₁ hb₁, he0⟩, ?_⟩
  rintro _ ⟨⟨z, hz_cyl, rfl⟩, hz_frW⟩
  rw [frontier_openWulff_eq hF x₀ ht, mem_ofPred_eq] at hz_frW
  let y := z.snd
  have hz_c := TauCeti.mem_normalCylinder.mp hz_cyl
  have hy_b₀ : y ∈ ball (0 : Euc[n]) b₀ := mem_ball_zero_iff.mpr
    (hz_c.2.2.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  have hy_r₂ : y ∈ ball (0 : Euc[n]) r₂ := mem_ball_zero_iff.mpr
    (hz_c.2.2.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  have hgy_abs : |g y| < a₁ := hr₂_g hy_r₂
  have hgy_Ioo : g y ∈ Ioo (-a₁) a₁ := abs_lt.mp hgy_abs
  have hzf_Ioo : z.fst ∈ Ioo (-a₁) a₁ := ⟨hz_c.1, hz_c.2.1⟩
  have hanti : StrictAntiOn (fun s : ℝ ↦ δF (WithLp.toLp 2 (s, y))) (Ioo (-a₁) a₁) := by
    have hmem1 : ∀ s ∈ Ioo (-a₁) a₁, WithLp.toLp 2 (s, y) ∈ TauCeti.normalCylinder a₁ b₁ :=
      fun s hs ↦ TauCeti.mem_normalCylinder.mpr ⟨hs.1, hs.2, hz_c.2.2⟩
    have hd : ∀ s ∈ Ioo (-a₁) a₁, HasDerivAt (fun r ↦ δF (WithLp.toLp 2 (r, y)))
        (fderiv ℝ δF (WithLp.toLp 2 (s, y)) (WithLp.toLp 2 (1, 0))) s := fun s hs ↦ by
      have hnz := (hr₁_sub (hcyl1_ball (hmem1 s hs))).1
      exact TauCeti.hasDerivAt_comp_toLp_fst
        ((hδF_cd.contDiffAt (hU_nz_open.mem_nhds hnz)).differentiableAt (by norm_num))
    refine strictAntiOn_of_deriv_neg (convex_Ioo _ _)
      (fun s hs ↦ (hd s hs).continuousAt.continuousWithinAt) fun s hs ↦ ?_
    rw [isOpen_Ioo.interior_eq] at hs
    rw [(hd s hs).deriv]
    exact (hr₁_sub (hcyl1_ball (hmem1 s hs))).2
  have hy_fr : ψ y ∈ frontier Ω := (hmem_fr _ (hb₀_sub hy_b₀)).mpr (by simp)
  have hy_c : ψ y - t • Ξ (ψ y) = x₀ := hC_const y hy_b₀
  have hνy1 : ‖ν (ψ y)‖ = 1 := (hν _ hy_fr).1
  have hνy_ne : ν (ψ y) ≠ 0 := fun h0 ↦ by simp [h0] at hνy1
  have hδF_gy : δF (WithLp.toLp 2 (g y, y)) = 1 := by
    have hng_eq : e.symm (WithLp.toLp 2 (g y, y)) = ψ y := by
      dsimp [ψ]; rw [normalGraphEmbedding_eq]
    dsimp [δF, α]
    rw [hng_eq, show ψ y - x₀ = t • Ξ (ψ y) by rw [← hy_c]; abel,
      hΞ_fr (ψ y) hy_fr, inv_smul_smul₀ ht.ne', dualNorm_gradient_eq_one hF hconv hνy_ne]
  have hδF_z : δF (WithLp.toLp 2 (z.fst, y)) = 1 := by
    have hz_eq : WithLp.toLp 2 (z.fst, y) = z := rfl
    rw [hz_eq]; dsimp [δF, α]
    rw [dualNorm_smul_of_nonneg F (inv_nonneg.mpr ht.le), hz_frW, inv_mul_cancel₀ ht.ne']
  have hfst_eq : z.fst = g y := hanti.injOn hzf_Ioo hgy_Ioo (hδF_z.trans hδF_gy.symm)
  have hz_ng : e.symm z = ψ y := by
    dsimp [ψ]; rw [normalGraphEmbedding_eq]
    congr 1
    exact WithLp.ofLp_injective 2 (Prod.ext hfst_eq rfl)
  rw [hz_ng]
  exact ⟨hy_fr, hy_c⟩

/-- **Core Anisotropic Alexandrov Wulff Rigidity Theorem**: every connected `C^2` bounded domain
`Ω ⊆ ℝ^{n+1}` (`1 ≤ n`) with constant anisotropic mean curvature for a uniformly convex anisotropic
norm `F` equals `{x | dualNorm F (x - x₀) < t}` (`t > 0`), with `closure Ω = wulffShape F x₀ t`. -/
theorem anisotropic_alexandrov_core {n : ℕ} (hn : 1 ≤ n)
    {F : Euc[n + 1] → ℝ} (hF : IsAnisotropicNorm F) (hconv : IsUniformlyConvexSq F)
    {Ω : Set Euc[n + 1]} (hΩ : IsC2BoundedDomain n Ω)
    {ν : Euc[n + 1] → Euc[n + 1]} {HF : Euc[n + 1] → ℝ}
    (hMC : HasAnisotropicMeanCurvature n F Ω ν HF)
    (hconst : ∃ c : ℝ, ∀ x ∈ frontier Ω, HF x = c) :
    ∃ (x₀ : Euc[n + 1]) (t : ℝ),
      0 < t ∧ Ω = {x | dualNorm F (x - x₀) < t} ∧ closure Ω = wulffShape F x₀ t := by
  rcases hconst with ⟨c, hc_eq⟩
  have hΩo : IsC2BoundedOpen n Ω := isC2BoundedOpen_of_isC2BoundedDomain hΩ
  obtain ⟨x₁, hx₁, hHF_pos⟩ := exists_pos_anisotropicMeanCurvature hn hF hconv hΩo hMC
  have hc_pos : 0 < c := by rwa [hc_eq x₁ hx₁] at hHF_pos
  obtain ⟨N, hN_cd, -, hN_eq⟩ := exists_global_c1_outwardNormal hΩo hMC.1
  obtain ⟨Ξ, _, hΞ_cd, -, -, -, hΞ_fr, -⟩ :=
    exists_global_cahnHoffman_extension hconv hΩo hMC
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let t : ℝ := (n : ℝ) / c
  have ht : 0 < t := div_pos hn_pos hc_pos
  have hall := fun {x : Euc[n + 1]} (hx : x ∈ frontier Ω) ↦
    boundary_point_wulff_and_umbilic hn hF hconv hΩ hMC hN_cd hN_eq hΞ_cd hΞ_fr hc_pos hc_eq hx
  have humb : ∀ z ∈ frontier Ω, ∀ v ∈ (ℝ ∙ ν z)ᗮ, fderiv ℝ Ξ z v = t⁻¹ • v := fun z hz v hv ↦ by
    have h1 := (hall hz).2 v hv
    have hinv : c / (n : ℝ) = t⁻¹ := (inv_div (n : ℝ) c).symm
    rwa [hinv] at h1
  let x₀ : Euc[n + 1] := x₁ - t • Ξ x₁
  let W₀ : Set Euc[n + 1] := {w | dualNorm F (w - x₀) < t}
  have hW₀_open : IsOpen W₀ :=
    isOpen_lt ((isAnisotropicNorm_dualNorm hF).continuous.comp
      (continuous_id.sub continuous_const)) continuous_const
  have hW₀_sub : W₀ ⊆ Ω := by
    have hcenter : x₁ - t • gradient F (ν x₁) = x₀ := by
      dsimp [x₀]; rw [hΞ_fr x₁ hx₁]
    simpa [W₀, t, hcenter] using (hall hx₁).1
  let S_star : Set Euc[n + 1] := {x ∈ frontier Ω | x - t • Ξ x = x₀}
  have hx₁_S : x₁ ∈ S_star := ⟨hx₁, rfl⟩
  have hS_closed : IsClosed S_star :=
    isClosed_frontier.inter
      (isClosed_eq (continuous_id.sub (hΞ_cd.continuous.const_smul t))
        (continuous_const (y := x₀)))
  have hS_sub_frW : S_star ⊆ frontier W₀ := fun x ⟨hx_fr, hx_c⟩ ↦ by
    rw [frontier_openWulff_eq hF x₀ ht, mem_ofPred_eq]
    have hν1 : ‖ν x‖ = 1 := (hMC.1 x hx_fr).1
    have hν_ne : ν x ≠ 0 := fun h0 ↦ by simp [h0] at hν1
    have hdiff : x - x₀ = t • gradient F (ν x) := by
      rw [← hΞ_fr x hx_fr, ← hx_c]; abel
    rw [hdiff, dualNorm_smul_of_nonneg F ht.le, dualNorm_gradient_eq_one hF hconv hν_ne, mul_one]
  let V_open : Set Euc[n + 1] := {y | ∃ U, IsOpen U ∧ y ∈ U ∧ U ∩ frontier W₀ ⊆ S_star}
  have hV_isOpen : IsOpen V_open :=
    isOpen_iff_forall_mem_open.mpr fun _ ⟨U, hU, hyU, hsub⟩ ↦
      ⟨U, fun _ hzU ↦ ⟨U, hU, hzU, hsub⟩, hU, hyU⟩
  have hS_sub_V : S_star ⊆ V_open := fun x ⟨hx_fr, hx_c⟩ ↦
    exists_open_inter_frontier_wulff_subset hn hF hconv hΩo hMC.1 hΞ_cd hΞ_fr
      ht humb hx_fr hx_c
  have hfrW_sub_S : frontier W₀ ⊆ S_star := fun y hy ↦ by
    by_contra hy_not
    have hcov : frontier W₀ ⊆ V_open ∪ S_starᶜ := fun z _ ↦
      (em (z ∈ S_star)).elim (fun hzS ↦ Or.inl (hS_sub_V hzS)) Or.inr
    obtain ⟨z, hz_frW, hz_V, hz_notS⟩ :=
      (isPreconnected_frontier_openWulff hn hF x₀ ht) V_open S_starᶜ
        hV_isOpen hS_closed.isOpen_compl
        hcov ⟨x₁, hS_sub_frW hx₁_S, hS_sub_V hx₁_S⟩ ⟨y, hy, hy_not⟩
    rcases hz_V with ⟨U, -, hzU, hsub⟩
    exact hz_notS (hsub ⟨hzU, hz_frW⟩)
  have hx₀_W₀ : x₀ ∈ W₀ := by
    change dualNorm F (x₀ - x₀) < t
    simpa using ht
  have hΩ_sub : Ω ⊆ W₀ := by
    refine subset_of_isPreconnected_disjoint_frontier hW₀_open hΩ.2.2.2.1
      ⟨x₀, hW₀_sub hx₀_W₀, hx₀_W₀⟩ (disjoint_left.mpr fun z hzΩ hz_frW ↦ ?_)
    have hz_frΩ : z ∈ frontier Ω := (hfrW_sub_S hz_frW).1
    exact hz_frΩ.2 (hΩ.1.interior_eq.symm ▸ hzΩ)
  have hΩ_eq : Ω = W₀ := Subset.antisymm hΩ_sub hW₀_sub
  refine ⟨x₀, t, ht, hΩ_eq, ?_⟩
  rw [hΩ_eq]
  exact closure_openWulff_eq_wulffShape hF x₀ ht

end HeintzeKarcherRigidity

end HypersurfaceRigidity
