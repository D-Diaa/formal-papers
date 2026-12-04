module

public import PaperLib.Analysis.NonlinearParabolicRegularity.BoundaryFlattening

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic

/-!
# Normal Collar Charts on Smooth Bounded Domains

Constructs local `C^∞` normal collar diffeomorphisms `Φ : W → U` with inverse `Ψ : U → W`
straightening a boundary patch of an open domain `Ω ⊆ ℝ^N` (`1 ≤ N`) onto the hyperplane
`{y₀ = 0}`, with `Φ y ∈ Ω ↔ 0 < y₀`, exact boundary orthogonality
`⟪DΦ(y) e₀, DΦ(y) v⟫ = v₀` (hence `metricOp y e₀ = e₀` and commutation with reflection across
`{v₀ = 0}`) everywhere on `W ∩ {y₀ = 0}`, and uniform `C^k` derivative and two-sided Jacobian
determinant bounds (`NormalCollarBounds`) for any prescribed order `k : ℕ` and Jacobian window
`0 < cLower < 1 < cUpper`.
-/

noncomputable section

open Filter Metric Set Real TopologicalSpace
open scoped ContDiff Gradient InnerProductSpace Topology

namespace PaperLib.Analysis.NonlinearParabolicRegularity

private abbrev Euc (N : ℕ) := EuclideanSpace ℝ (Fin N)

/-! ### Section 1: Private Geometric Helpers -/

private lemma abs_det_linearIsometryEquiv {N : ℕ}
    (Q : EuclideanSpace ℝ (Fin N) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N)) :
    |(Q.toContinuousLinearEquiv :
      EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)).det| = 1 := by
  let QL : Euc N →L[ℝ] Euc N := Q.toContinuousLinearEquiv.toContinuousLinearMap
  have hcompQ : QL.adjoint ∘L QL = ContinuousLinearMap.id ℝ (Euc N) := by
    refine ContinuousLinearMap.ext fun v => ?_
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, QL]
    have hadj : (Q.toContinuousLinearEquiv.toContinuousLinearMap).adjoint =
        Q.symm.toContinuousLinearEquiv.toContinuousLinearMap :=
      Q.adjoint_eq_symm
    rw [hadj]
    exact Q.symm_apply_apply v
  have h1 : QL.adjoint.det * QL.det = 1 := by
    have h := congrArg ContinuousLinearMap.det hcompQ
    change LinearMap.det ((QL.adjoint : Euc N →ₗ[ℝ] Euc N).comp (QL : Euc N →ₗ[ℝ] Euc N)) =
      LinearMap.det (LinearMap.id (R := ℝ) (M := Euc N)) at h
    rw [LinearMap.det_comp, LinearMap.det_id] at h
    exact h
  have h2 : QL.adjoint.det = QL.det := by
    let b := stdOrthonormalBasis ℝ (Euc N)
    change LinearMap.det (QL.adjoint : Euc N →ₗ[ℝ] Euc N) = LinearMap.det (QL : Euc N →ₗ[ℝ] Euc N)
    rw [← LinearMap.det_toMatrix b.toBasis (QL.adjoint : Euc N →ₗ[ℝ] Euc N),
      ← LinearMap.det_toMatrix b.toBasis (QL : Euc N →ₗ[ℝ] Euc N),
      ← Matrix.det_transpose]
    congr 1
    ext i j
    simp only [Matrix.transpose_apply, LinearMap.toMatrix_apply,
      OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply,
      ContinuousLinearMap.coe_coe, OrthonormalBasis.coe_toBasis]
    rw [ContinuousLinearMap.adjoint_inner_right, real_inner_comm]
  have hsq : QL.det ^ 2 = 1 := by rw [h2, ← sq] at h1; exact h1
  exact (sq_eq_one_iff.1 (by rw [sq_abs]; exact hsq)).elim id
    (fun h => by linarith [abs_nonneg QL.det])

private lemma convex_preimage_normalCylinder {N : ℕ} (hN : 1 ≤ N) {rNormal rTang : ℝ} :
    Convex ℝ ((TauCeti.PDE.eucSplitIso N hN) ⁻¹' TauCeti.normalCylinder rNormal rTang) := by
  intro x hx y hy s t hs ht hst
  change TauCeti.PDE.eucSplitIso N hN (s • x + t • y) ∈ TauCeti.normalCylinder rNormal rTang
  rw [map_add, map_smul, map_smul, TauCeti.mem_normalCylinder]
  have hx' := TauCeti.mem_normalCylinder.1 hx
  have hy' := TauCeti.mem_normalCylinder.1 hy
  have hfst : (s • TauCeti.PDE.eucSplitIso N hN x + t • TauCeti.PDE.eucSplitIso N hN y).fst =
      s * (TauCeti.PDE.eucSplitIso N hN x).fst + t * (TauCeti.PDE.eucSplitIso N hN y).fst := by
    rw [WithLp.add_fst, WithLp.smul_fst, WithLp.smul_fst, smul_eq_mul, smul_eq_mul]
  have hconv_lt : ∀ {a b c : ℝ}, a < c → b < c → s * a + t * b < c := fun {a b c} ha hb => by
    rcases eq_or_lt_of_le hs with rfl | hs_pos
    · have ht1 : t = 1 := by linarith
      rw [ht1, zero_mul, one_mul, zero_add]; exact hb
    · calc s * a + t * b < s * c + t * c := by nlinarith
        _ = (s + t) * c := by ring
        _ = c := by rw [hst, one_mul]
  have hconv_gt : ∀ {a b c : ℝ}, c < a → c < b → c < s * a + t * b := fun ha hb => by
    have h := hconv_lt (neg_lt_neg ha) (neg_lt_neg hb)
    linarith
  refine ⟨by rw [hfst]; exact hconv_gt hx'.1 hy'.1,
    by rw [hfst]; exact hconv_lt hx'.2.1 hy'.2.1, ?_⟩
  have hsnd : (s • TauCeti.PDE.eucSplitIso N hN x + t • TauCeti.PDE.eucSplitIso N hN y).snd =
      s • (TauCeti.PDE.eucSplitIso N hN x).snd + t • (TauCeti.PDE.eucSplitIso N hN y).snd := by
    rw [WithLp.add_snd, WithLp.smul_snd, WithLp.smul_snd]
  calc ‖(s • TauCeti.PDE.eucSplitIso N hN x + t • TauCeti.PDE.eucSplitIso N hN y).snd‖
      = ‖s • (TauCeti.PDE.eucSplitIso N hN x).snd +
          t • (TauCeti.PDE.eucSplitIso N hN y).snd‖ := by rw [hsnd]
    _ ≤ ‖s • (TauCeti.PDE.eucSplitIso N hN x).snd‖ +
          ‖t • (TauCeti.PDE.eucSplitIso N hN y).snd‖ :=
        norm_add_le _ _
    _ = s * ‖(TauCeti.PDE.eucSplitIso N hN x).snd‖ +
          t * ‖(TauCeti.PDE.eucSplitIso N hN y).snd‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg hs, Real.norm_of_nonneg ht]
    _ < rTang := hconv_lt hx'.2.2 hy'.2.2

private lemma contDiffOn_abs_det_of_convex {N : ℕ} {W : Opens (EuclideanSpace ℝ (Fin N))}
    (hW_conv : Convex ℝ (W : Set (EuclideanSpace ℝ (Fin N))))
    (h0 : (0 : EuclideanSpace ℝ (Fin N)) ∈ (W : Set (EuclideanSpace ℝ (Fin N))))
    {Φ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hΦ : ContDiffOn ℝ ∞ Φ W)
    (hne : ∀ y ∈ (W : Set (EuclideanSpace ℝ (Fin N))), (fderiv ℝ Φ y).det ≠ 0) :
    ContDiffOn ℝ ∞ (fun y => |(fderiv ℝ Φ y).det|) W := by
  have hdet_fn : ContDiffOn ℝ ∞ (fun y => (fderiv ℝ Φ y).det) W :=
    ContinuousLinearMap.contDiff_det.comp_contDiffOn (hΦ.fderiv_of_isOpen W.isOpen (by simp))
  rcases lt_or_gt_of_ne (hne 0 h0) with hneg | hpos
  · have hall : ∀ y ∈ (W : Set (Euc N)), (fderiv ℝ Φ y).det < 0 := fun y hy => by
      by_contra hge
      push Not at hge
      have hpos_y : 0 < (fderiv ℝ Φ y).det := lt_of_le_of_ne hge (hne y hy).symm
      obtain ⟨z, hz, hz0⟩ := hW_conv.isPreconnected.intermediate_value₂ h0 hy
        hdet_fn.continuousOn continuousOn_const hneg.le hpos_y.le
      exact hne z hz hz0
    exact hdet_fn.neg.congr fun y hy => abs_of_neg (hall y hy)
  · have hall : ∀ y ∈ (W : Set (Euc N)), 0 < (fderiv ℝ Φ y).det := fun y hy => by
      by_contra hle
      push Not at hle
      have hneg_y : (fderiv ℝ Φ y).det < 0 := lt_of_le_of_ne hle (hne y hy)
      obtain ⟨z, hz, hz0⟩ := hW_conv.isPreconnected.intermediate_value₂ hy h0
        hdet_fn.continuousOn continuousOn_const hneg_y.le hpos.le
      exact hne z hz hz0
    exact hdet_fn.congr fun y hy => abs_of_pos (hall y hy)

/-! ### Section 2: Normal Collar Charts and Uniform Derivative/Jacobian Bounds -/

section NormalCollar

/-- A local `C^∞` normal collar diffeomorphism straightening a piece of `∂Ω` onto `{y₀ = 0}` with
exact boundary orthogonality `⟪DΦ(y) e₀, DΦ(y) v⟫ = v₀` along `W ∩ {y₀ = 0}`. -/
public structure NormalCollarChart {N : ℕ} (hN : 1 ≤ N)
    (Ω : Opens (EuclideanSpace ℝ (Fin N))) where
  /-- Boundary base point `x₀ ∈ ∂Ω`. -/
  x0 : EuclideanSpace ℝ (Fin N)
  hx0 : x0 ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin N)))
  /-- Normal collar cylinder half-height `rNormal > 0`. -/
  rNormal : ℝ
  hrNormal : 0 < rNormal
  /-- Tangential collar cylinder radius `rTang > 0`. -/
  rTang : ℝ
  hrTang : 0 < rTang
  /-- Flattened collar cylinder domain `W ⊆ ℝ^N`. -/
  W : Opens (EuclideanSpace ℝ (Fin N))
  hW : (W : Set (EuclideanSpace ℝ (Fin N))) =
    (TauCeti.PDE.eucSplitIso N hN) ⁻¹' TauCeti.normalCylinder rNormal rTang
  /-- Image open neighborhood `U = Φ(W) ⊆ ℝ^N` around `x₀`. -/
  U : Opens (EuclideanSpace ℝ (Fin N))
  /-- Smooth collar diffeomorphism `Φ : W → U`. -/
  Φ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)
  /-- Inverse diffeomorphism `Ψ : U → W`. -/
  Ψ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)
  hΦ0 : Φ 0 = x0
  hΦ_smooth : ContDiffOn ℝ ∞ Φ W
  hΨ_smooth : ContDiffOn ℝ ∞ Ψ U
  hmaps_Φ : MapsTo Φ W U
  hmaps_Ψ : MapsTo Ψ U W
  hleft : LeftInvOn Ψ Φ W
  hright : RightInvOn Ψ Φ U
  hmem : ∀ y ∈ (W : Set (EuclideanSpace ℝ (Fin N))),
    Φ y ∈ (Ω : Set (EuclideanSpace ℝ (Fin N))) ↔ 0 < y ⟨0, hN⟩
  hfr : ∀ y ∈ (W : Set (EuclideanSpace ℝ (Fin N))),
    Φ y ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin N))) ↔ y ⟨0, hN⟩ = 0
  hDΦ_inner : ∀ y ∈ (W : Set (EuclideanSpace ℝ (Fin N))), y ⟨0, hN⟩ = 0 →
    ∀ v : EuclideanSpace ℝ (Fin N),
      ⟪fderiv ℝ Φ y (TauCeti.PDE.e0Vec N hN), fderiv ℝ Φ y v⟫_ℝ = v ⟨0, hN⟩

namespace NormalCollarChart

variable {N : ℕ} {hN : 1 ≤ N} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
  (C : NormalCollarChart hN Ω)

/-- Matrix field `A(y) = DΨ(Φ y) ∘ (DΨ(Φ y))†` on `W`. -/
public def metricOp (y : EuclideanSpace ℝ (Fin N)) :
    EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
  (fderiv ℝ C.Ψ (C.Φ y)) ∘L (fderiv ℝ C.Ψ (C.Φ y)).adjoint

/-- Pointwise evaluation formula for `NormalCollarChart.metricOp`. -/
@[simp]
public theorem metricOp_apply (y v : EuclideanSpace ℝ (Fin N)) :
    C.metricOp y v = fderiv ℝ C.Ψ (C.Φ y) ((fderiv ℝ C.Ψ (C.Φ y)).adjoint v) := by
  rw [metricOp]; rfl

/-- The origin `0` lies in the flattened collar cylinder `C.W`. -/
public theorem zero_mem_W :
    (0 : EuclideanSpace ℝ (Fin N)) ∈ (C.W : Set (EuclideanSpace ℝ (Fin N))) := by
  rw [C.hW, mem_preimage, map_zero]
  exact TauCeti.zero_mem_normalCylinder C.hrNormal C.hrTang

/-- The boundary base point `C.x0` lies in the chart image `C.U`. -/
public theorem x0_mem_U : C.x0 ∈ (C.U : Set (EuclideanSpace ℝ (Fin N))) :=
  C.hΦ0 ▸ C.hmaps_Φ C.zero_mem_W

/-- The inverse chart sends the boundary base point `C.x0` back to the origin `0`. -/
public theorem psi_x0 : C.Ψ C.x0 = 0 :=
  C.hΦ0 ▸ C.hleft C.zero_mem_W

/-- Chain rule identity `DΨ(Φ y) ∘ DΦ(y) = id` on `C.W`. -/
public theorem fderiv_Ψ_comp_fderiv_Φ {y : EuclideanSpace ℝ (Fin N)}
    (hy : y ∈ (C.W : Set (EuclideanSpace ℝ (Fin N)))) :
    (fderiv ℝ C.Ψ (C.Φ y)) ∘L (fderiv ℝ C.Φ y) =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N)) := by
  have hΦd := (C.hΦ_smooth.contDiffAt (C.W.isOpen.mem_nhds hy)).differentiableAt (by simp)
  have hΨd := (C.hΨ_smooth.contDiffAt (C.U.isOpen.mem_nhds (C.hmaps_Φ hy))).differentiableAt
    (by simp)
  have hcomp := hΨd.hasFDerivAt.comp y hΦd.hasFDerivAt
  have hev : (C.Ψ ∘ C.Φ) =ᶠ[𝓝 y] id := by
    filter_upwards [C.W.isOpen.mem_nhds hy] with z hz
    exact C.hleft hz
  exact hcomp.unique ((hasFDerivAt_id y).congr_of_eventuallyEq hev)

/-- Chain rule identity `DΦ(y) ∘ DΨ(Φ y) = id` on `C.W`. -/
public theorem fderiv_Φ_comp_fderiv_Ψ {y : EuclideanSpace ℝ (Fin N)}
    (hy : y ∈ (C.W : Set (EuclideanSpace ℝ (Fin N)))) :
    (fderiv ℝ C.Φ y) ∘L (fderiv ℝ C.Ψ (C.Φ y)) =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N)) := by
  have hΦd := (C.hΦ_smooth.contDiffAt (C.W.isOpen.mem_nhds hy)).differentiableAt (by simp)
  have hΨd := (C.hΨ_smooth.contDiffAt (C.U.isOpen.mem_nhds (C.hmaps_Φ hy))).differentiableAt
    (by simp)
  have hcomp := (C.hleft hy ▸ hΦd.hasFDerivAt).comp (C.Φ y) hΨd.hasFDerivAt
  have hev : (C.Φ ∘ C.Ψ) =ᶠ[𝓝 (C.Φ y)] id := by
    filter_upwards [C.U.isOpen.mem_nhds (C.hmaps_Φ hy)] with z hz
    exact C.hright hz
  simpa only [C.hleft hy] using hcomp.unique ((hasFDerivAt_id (C.Φ y)).congr_of_eventuallyEq hev)

/-- The invertible linear map `DΨ(Φ y) : ℝ^N ≃L[ℝ] ℝ^N` at any `y ∈ W`. -/
@[expose] public def fderivPsiEquiv {y : EuclideanSpace ℝ (Fin N)}
    (hy : y ∈ (C.W : Set (EuclideanSpace ℝ (Fin N)))) :
    EuclideanSpace ℝ (Fin N) ≃L[ℝ] EuclideanSpace ℝ (Fin N) :=
  ContinuousLinearEquiv.equivOfInverse (fderiv ℝ C.Ψ (C.Φ y)) (fderiv ℝ C.Φ y)
    (fun v => by
      have h := congrArg (fun L : Euc N →L[ℝ] Euc N => L v) (C.fderiv_Φ_comp_fderiv_Ψ hy)
      exact h)
    (fun v => by
      have h := congrArg (fun L : Euc N →L[ℝ] Euc N => L v) (C.fderiv_Ψ_comp_fderiv_Φ hy)
      exact h)

/-- The underlying continuous linear map of `C.fderivPsiEquiv hy` is `DΨ(Φ y)`. -/
@[simp]
public theorem fderivPsiEquiv_coe {y : EuclideanSpace ℝ (Fin N)}
    (hy : y ∈ (C.W : Set (EuclideanSpace ℝ (Fin N)))) :
    ((C.fderivPsiEquiv hy :
        EuclideanSpace ℝ (Fin N) ≃L[ℝ] EuclideanSpace ℝ (Fin N)) :
        EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)) =
      fderiv ℝ C.Ψ (C.Φ y) := rfl

/-- The inverse of `C.fderivPsiEquiv hy` as a continuous linear map is `DΦ(y)`. -/
@[simp]
public theorem fderivPsiEquiv_symm_coe {y : EuclideanSpace ℝ (Fin N)}
    (hy : y ∈ (C.W : Set (EuclideanSpace ℝ (Fin N)))) :
    (((C.fderivPsiEquiv hy).symm :
        EuclideanSpace ℝ (Fin N) ≃L[ℝ] EuclideanSpace ℝ (Fin N)) :
        EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)) =
      fderiv ℝ C.Φ y := rfl

/-- The invertible differential `DΦ(y) : ℝ^N ≃L[ℝ] ℝ^N` at any `y ∈ W`. -/
@[expose] public def fderivPhiEquiv {y : EuclideanSpace ℝ (Fin N)}
    (hy : y ∈ (C.W : Set (EuclideanSpace ℝ (Fin N)))) :
    EuclideanSpace ℝ (Fin N) ≃L[ℝ] EuclideanSpace ℝ (Fin N) :=
  (C.fderivPsiEquiv hy).symm

/-- The underlying continuous linear map of `C.fderivPhiEquiv hy` is `DΦ(y)`. -/
@[simp]
public theorem fderivPhiEquiv_coe {y : EuclideanSpace ℝ (Fin N)}
    (hy : y ∈ (C.W : Set (EuclideanSpace ℝ (Fin N)))) :
    ((C.fderivPhiEquiv hy :
        EuclideanSpace ℝ (Fin N) ≃L[ℝ] EuclideanSpace ℝ (Fin N)) :
        EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)) =
      fderiv ℝ C.Φ y := rfl

/-- The Jacobian determinant `det DΦ(y)` is nonzero everywhere on `C.W`. -/
public theorem det_fderiv_Φ_ne_zero {y : EuclideanSpace ℝ (Fin N)}
    (hy : y ∈ (C.W : Set (EuclideanSpace ℝ (Fin N)))) :
    (fderiv ℝ C.Φ y).det ≠ 0 := by
  intro h0
  have h := congrArg ContinuousLinearMap.det (C.fderiv_Ψ_comp_fderiv_Φ hy)
  change LinearMap.det
      ((fderiv ℝ C.Ψ (C.Φ y) : Euc N →ₗ[ℝ] Euc N).comp (fderiv ℝ C.Φ y : Euc N →ₗ[ℝ] Euc N)) =
    LinearMap.det (LinearMap.id (R := ℝ) (M := Euc N)) at h
  rw [LinearMap.det_comp, LinearMap.det_id] at h
  change (fderiv ℝ C.Ψ (C.Φ y)).det * (fderiv ℝ C.Φ y).det = 1 at h
  rw [h0, mul_zero] at h
  exact zero_ne_one h

/-- The Jacobian determinant `det DΨ(x)` is nonzero everywhere on `C.U`. -/
public theorem det_fderiv_Ψ_ne_zero {x : EuclideanSpace ℝ (Fin N)}
    (hx : x ∈ (C.U : Set (EuclideanSpace ℝ (Fin N)))) :
    (fderiv ℝ C.Ψ x).det ≠ 0 := by
  intro h0
  have hy : C.Ψ x ∈ (C.W : Set (Euc N)) := C.hmaps_Ψ hx
  have h := congrArg ContinuousLinearMap.det (C.fderiv_Ψ_comp_fderiv_Φ hy)
  change LinearMap.det
      ((fderiv ℝ C.Ψ (C.Φ (C.Ψ x)) : Euc N →ₗ[ℝ] Euc N).comp
        (fderiv ℝ C.Φ (C.Ψ x) : Euc N →ₗ[ℝ] Euc N)) =
    LinearMap.det (LinearMap.id (R := ℝ) (M := Euc N)) at h
  rw [LinearMap.det_comp, LinearMap.det_id, C.hright hx] at h
  change (fderiv ℝ C.Ψ x).det * (fderiv ℝ C.Φ (C.Ψ x)).det = 1 at h
  rw [h0, zero_mul] at h
  exact zero_ne_one h

/-- Smoothness of `y ↦ |det DΦ(y)|` on the convex collar domain `C.W`. -/
public theorem contDiffOn_abs_det :
    ContDiffOn ℝ ∞ (fun y => |(fderiv ℝ C.Φ y).det|) C.W :=
  contDiffOn_abs_det_of_convex
    (by rw [C.hW]; exact @convex_preimage_normalCylinder N hN C.rNormal C.rTang)
    C.zero_mem_W C.hΦ_smooth fun _ hy => C.det_fderiv_Φ_ne_zero hy

/-- The induced metric operator `A(y) = DΨ(Φ y) ∘ DΨ(Φ y)†` is symmetric at every `y`. -/
public theorem metricOp_isSymmetric (y : EuclideanSpace ℝ (Fin N)) :
    ((C.metricOp y : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)) :
        EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin N)).IsSymmetric :=
  fun u v => by
  change ⟪fderiv ℝ C.Ψ (C.Φ y) ((fderiv ℝ C.Ψ (C.Φ y)).adjoint u), v⟫_ℝ =
    ⟪u, fderiv ℝ C.Ψ (C.Φ y) ((fderiv ℝ C.Ψ (C.Φ y)).adjoint v)⟫_ℝ
  calc ⟪fderiv ℝ C.Ψ (C.Φ y) ((fderiv ℝ C.Ψ (C.Φ y)).adjoint u), v⟫_ℝ
      = ⟪(fderiv ℝ C.Ψ (C.Φ y)).adjoint u, (fderiv ℝ C.Ψ (C.Φ y)).adjoint v⟫_ℝ :=
          (ContinuousLinearMap.adjoint_inner_right _ _ _).symm
    _ = ⟪u, fderiv ℝ C.Ψ (C.Φ y) ((fderiv ℝ C.Ψ (C.Φ y)).adjoint v)⟫_ℝ :=
          ContinuousLinearMap.adjoint_inner_left _ _ _

/-- On the flattened boundary `{y₀ = 0}`, `(DΨ(Φ y))† e₀ = DΦ(y) e₀`. -/
public theorem adjoint_fderiv_Ψ_e0 {y : EuclideanSpace ℝ (Fin N)}
    (hy : y ∈ (C.W : Set (EuclideanSpace ℝ (Fin N)))) (hy0 : y ⟨0, hN⟩ = 0) :
    (fderiv ℝ C.Ψ (C.Φ y)).adjoint (TauCeti.PDE.e0Vec N hN) =
      fderiv ℝ C.Φ y (TauCeti.PDE.e0Vec N hN) := by
  have h1 : (fderiv ℝ C.Φ y).adjoint (fderiv ℝ C.Φ y (TauCeti.PDE.e0Vec N hN)) =
      TauCeti.PDE.e0Vec N hN := by
    refine ext_inner_right ℝ fun v => ?_
    rw [ContinuousLinearMap.adjoint_inner_left, C.hDΦ_inner y hy hy0 v,
      real_inner_comm, TauCeti.PDE.inner_e0Vec]
  have h2 := congrArg (fderiv ℝ C.Ψ (C.Φ y)).adjoint h1
  rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.adjoint_comp,
    C.fderiv_Φ_comp_fderiv_Ψ hy, ContinuousLinearMap.adjoint_id,
    ContinuousLinearMap.id_apply] at h2
  exact h2.symm

/-- On the flattened boundary `{y₀ = 0}`, the metric operator fixes `e₀`. -/
public theorem metricOp_e0 {y : EuclideanSpace ℝ (Fin N)}
    (hy : y ∈ (C.W : Set (EuclideanSpace ℝ (Fin N)))) (hy0 : y ⟨0, hN⟩ = 0) :
    C.metricOp y (TauCeti.PDE.e0Vec N hN) = TauCeti.PDE.e0Vec N hN := by
  change fderiv ℝ C.Ψ (C.Φ y) ((fderiv ℝ C.Ψ (C.Φ y)).adjoint (TauCeti.PDE.e0Vec N hN)) =
    TauCeti.PDE.e0Vec N hN
  rw [C.adjoint_fderiv_Ψ_e0 hy hy0, ← ContinuousLinearMap.comp_apply,
    C.fderiv_Ψ_comp_fderiv_Φ hy, ContinuousLinearMap.id_apply]

/-- On the flattened boundary `{y₀ = 0}`, `DΦ(y) e₀` is a unit vector. -/
public theorem norm_fderiv_Φ_e0 {y : EuclideanSpace ℝ (Fin N)}
    (hy : y ∈ (C.W : Set (EuclideanSpace ℝ (Fin N)))) (hy0 : y ⟨0, hN⟩ = 0) :
    ‖fderiv ℝ C.Φ y (TauCeti.PDE.e0Vec N hN)‖ = 1 := by
  have hsq : ‖fderiv ℝ C.Φ y (TauCeti.PDE.e0Vec N hN)‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, C.hDΦ_inner y hy hy0 (TauCeti.PDE.e0Vec N hN),
      TauCeti.PDE.e0Vec_apply_zero]
  nlinarith [norm_nonneg (fderiv ℝ C.Φ y (TauCeti.PDE.e0Vec N hN))]

/-- On the flattened boundary `{y₀ = 0}`, the metric operator `A(y)` commutes with the orthogonal
reflection `R` across `{v₀ = 0}` (`R v = v - 2 v₀ e₀`). -/
public theorem metricOp_comm_reflect0 {y : EuclideanSpace ℝ (Fin N)}
    (hy : y ∈ (C.W : Set (EuclideanSpace ℝ (Fin N)))) (hy0 : y ⟨0, hN⟩ = 0)
    (R : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (hR : ∀ v, R v = v - (2 * v ⟨0, hN⟩) • TauCeti.PDE.e0Vec N hN) :
    R ∘L C.metricOp y = C.metricOp y ∘L R := by
  refine ContinuousLinearMap.ext fun v => ?_
  change R (C.metricOp y v) = C.metricOp y (R v)
  have hv0 : (C.metricOp y v) ⟨0, hN⟩ = v ⟨0, hN⟩ := by
    rw [← TauCeti.PDE.inner_e0Vec, real_inner_comm]
    have hsym := C.metricOp_isSymmetric y (TauCeti.PDE.e0Vec N hN) v
    change ⟪C.metricOp y (TauCeti.PDE.e0Vec N hN), v⟫_ℝ =
      ⟪TauCeti.PDE.e0Vec N hN, C.metricOp y v⟫_ℝ at hsym
    rw [← hsym, C.metricOp_e0 hy hy0, real_inner_comm, TauCeti.PDE.inner_e0Vec]
  rw [hR (C.metricOp y v), hR v, map_sub, map_smul, C.metricOp_e0 hy hy0, hv0]

/-- Smoothness of the induced metric operator `y ↦ A(y)` on `C.W`. -/
public theorem contDiffOn_metricOp : ContDiffOn ℝ ∞ C.metricOp C.W := by
  have hΨf : ContDiffOn ℝ ∞ (fderiv ℝ C.Ψ) C.U :=
    C.hΨ_smooth.fderiv_of_isOpen C.U.isOpen (by simp)
  have hcomp : ContDiffOn ℝ ∞ (fun y => fderiv ℝ C.Ψ (C.Φ y)) C.W :=
    hΨf.comp C.hΦ_smooth C.hmaps_Φ
  let adjIso : (Euc N →L[ℝ] Euc N) ≃ₗᵢ[ℝ] (Euc N →L[ℝ] Euc N) :=
    ContinuousLinearMap.adjoint
  let adjCLM : (Euc N →L[ℝ] Euc N) →L[ℝ] (Euc N →L[ℝ] Euc N) :=
    adjIso.toContinuousLinearEquiv.toContinuousLinearMap
  have hadj : ContDiffOn ℝ ∞ (fun y => (fderiv ℝ C.Ψ (C.Φ y)).adjoint) C.W :=
    adjCLM.contDiff.comp_contDiffOn hcomp
  exact (ContinuousLinearMap.compL ℝ (Euc N) (Euc N) (Euc N)).isBoundedBilinearMap.contDiff
    |>.comp_contDiffOn (hcomp.prodMk hadj)

end NormalCollarChart

/-- Uniform `C^k` derivative bounds and two-sided Jacobian determinant bounds for a
`NormalCollarChart` in both directions. -/
public structure NormalCollarBounds {N : ℕ} {hN : 1 ≤ N}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (C : NormalCollarChart hN Ω) (k : ℕ) where
  /-- Uniform bound `L ≥ 1` on `1`-st through `k`-th Fréchet derivatives of `Φ` and `Ψ`. -/
  L : ℝ
  hL : 1 ≤ L
  /-- Positive lower bound `cLower > 0` on `|det DΦ|` and `|det DΨ|`. -/
  cLower : ℝ
  hcLower : 0 < cLower
  /-- Upper bound `cUpper` on `|det DΦ|` and `|det DΨ|`. -/
  cUpper : ℝ
  hΦ_deriv : ∀ i, 1 ≤ i → i ≤ k → ∀ y ∈ (C.W : Set (EuclideanSpace ℝ (Fin N))),
    ‖iteratedFDeriv ℝ i C.Φ y‖ ≤ L
  hΨ_deriv : ∀ i, 1 ≤ i → i ≤ k → ∀ x ∈ (C.U : Set (EuclideanSpace ℝ (Fin N))),
    ‖iteratedFDeriv ℝ i C.Ψ x‖ ≤ L
  hΦ_det_lower : ∀ y ∈ (C.W : Set (EuclideanSpace ℝ (Fin N))),
    cLower ≤ |(fderiv ℝ C.Φ y).det|
  hΦ_det_upper : ∀ y ∈ (C.W : Set (EuclideanSpace ℝ (Fin N))),
    |(fderiv ℝ C.Φ y).det| ≤ cUpper
  hΨ_det_lower : ∀ x ∈ (C.U : Set (EuclideanSpace ℝ (Fin N))),
    cLower ≤ |(fderiv ℝ C.Ψ x).det|
  hΨ_det_upper : ∀ x ∈ (C.U : Set (EuclideanSpace ℝ (Fin N))),
    |(fderiv ℝ C.Ψ x).det| ≤ cUpper

namespace NormalCollarBounds

variable {N : ℕ} {hN : 1 ≤ N} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
  {C : NormalCollarChart hN Ω} {k : ℕ} (B : NormalCollarBounds C k)

/-- Restrict `C^k` normal collar bounds to any lower regularity order `m ≤ k`. -/
public def mono {m : ℕ} (hm : m ≤ k) : NormalCollarBounds C m where
  L := B.L
  hL := B.hL
  cLower := B.cLower
  hcLower := B.hcLower
  cUpper := B.cUpper
  hΦ_deriv := fun i hi1 hi2 => B.hΦ_deriv i hi1 (hi2.trans hm)
  hΨ_deriv := fun i hi1 hi2 => B.hΨ_deriv i hi1 (hi2.trans hm)
  hΦ_det_lower := B.hΦ_det_lower
  hΦ_det_upper := B.hΦ_det_upper
  hΨ_det_lower := B.hΨ_det_lower
  hΨ_det_upper := B.hΨ_det_upper

/-- First-derivative operator-norm bound `‖DΦ(y)‖ ≤ B.L` on `C.W` when `1 ≤ k`. -/
public theorem norm_fderiv_Φ_le (hk : 1 ≤ k) {y : EuclideanSpace ℝ (Fin N)}
    (hy : y ∈ (C.W : Set (EuclideanSpace ℝ (Fin N)))) :
    ‖fderiv ℝ C.Φ y‖ ≤ B.L := by
  rw [← norm_iteratedFDeriv_one (𝕜 := ℝ)]
  exact B.hΦ_deriv 1 le_rfl hk y hy

/-- First-derivative operator-norm bound `‖DΨ(x)‖ ≤ B.L` on `C.U` when `1 ≤ k`. -/
public theorem norm_fderiv_Ψ_le (hk : 1 ≤ k) {x : EuclideanSpace ℝ (Fin N)}
    (hx : x ∈ (C.U : Set (EuclideanSpace ℝ (Fin N)))) :
    ‖fderiv ℝ C.Ψ x‖ ≤ B.L := by
  rw [← norm_iteratedFDeriv_one (𝕜 := ℝ)]
  exact B.hΨ_deriv 1 le_rfl hk x hx

/-- Operator-norm bound on `(C.fderivPsiEquiv hy).symm = DΦ(y)` when `1 ≤ k`. -/
public theorem norm_fderivPsiEquiv_symm_le (hk : 1 ≤ k) {y : EuclideanSpace ℝ (Fin N)}
    (hy : y ∈ (C.W : Set (EuclideanSpace ℝ (Fin N)))) :
    ‖((C.fderivPsiEquiv hy).symm :
        EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))‖ ≤
      B.L :=
  B.norm_fderiv_Φ_le hk hy

/-- Uniform operator-norm bound `‖C.metricOp y‖ ≤ B.L ^ 2` on `C.W` when `1 ≤ k`. -/
public theorem norm_metricOp_le (hk : 1 ≤ k) {y : EuclideanSpace ℝ (Fin N)}
    (hy : y ∈ (C.W : Set (EuclideanSpace ℝ (Fin N)))) :
    ‖C.metricOp y‖ ≤ B.L ^ 2 := by
  have hΨ : ‖fderiv ℝ C.Ψ (C.Φ y)‖ ≤ B.L := B.norm_fderiv_Ψ_le hk (C.hmaps_Φ hy)
  have hdef : C.metricOp y = (fderiv ℝ C.Ψ (C.Φ y)) ∘L (fderiv ℝ C.Ψ (C.Φ y)).adjoint :=
    ContinuousLinearMap.ext (C.metricOp_apply y)
  rw [hdef]
  calc ‖(fderiv ℝ C.Ψ (C.Φ y)) ∘L (fderiv ℝ C.Ψ (C.Φ y)).adjoint‖
      ≤ ‖fderiv ℝ C.Ψ (C.Φ y)‖ * ‖(fderiv ℝ C.Ψ (C.Φ y)).adjoint‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ = ‖fderiv ℝ C.Ψ (C.Φ y)‖ * ‖fderiv ℝ C.Ψ (C.Φ y)‖ := by
        rw [LinearIsometryEquiv.norm_map]
    _ ≤ B.L * B.L := mul_le_mul hΨ hΨ (norm_nonneg _) (by linarith [B.hL])
    _ = B.L ^ 2 := (sq B.L).symm

end NormalCollarBounds

/-! ### Section 3: Inward Normal Overlap Consistency and Existence -/

/-- Two overlapping normal collar charts share the exact same inward unit normal
`DΦ₁(y₁) e₀ = DΦ₂(y₂) e₀` at shared boundary points `Φ₁ y₁ = Φ₂ y₂ ∈ ∂Ω`. -/
public theorem normalCollarChart_normal_eq_of_overlap {N : ℕ} (hN : 1 ≤ N)
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (C₁ C₂ : NormalCollarChart hN Ω) {y₁ y₂ : EuclideanSpace ℝ (Fin N)}
    (hy₁ : y₁ ∈ (C₁.W : Set (EuclideanSpace ℝ (Fin N))))
    (hy₂ : y₂ ∈ (C₂.W : Set (EuclideanSpace ℝ (Fin N))))
    (h10 : y₁ ⟨0, hN⟩ = 0) (heq : C₁.Φ y₁ = C₂.Φ y₂) :
    fderiv ℝ C₁.Φ y₁ (TauCeti.PDE.e0Vec N hN) = fderiv ℝ C₂.Φ y₂ (TauCeti.PDE.e0Vec N hN) := by
  have h20 : y₂ ⟨0, hN⟩ = 0 := (C₂.hfr y₂ hy₂).1 (heq ▸ (C₁.hfr y₁ hy₁).2 h10)
  let τ : Euc N → Euc N := C₂.Ψ ∘ C₁.Φ
  let v₁ : Euc N := fderiv ℝ C₁.Φ y₁ (TauCeti.PDE.e0Vec N hN)
  let v₂ : Euc N := fderiv ℝ C₂.Φ y₂ (TauCeti.PDE.e0Vec N hN)
  have hΦ₁d :=
    (C₁.hΦ_smooth.contDiffAt (C₁.W.isOpen.mem_nhds hy₁)).differentiableAt (by simp)
  have hΨ₂d := (C₂.hΨ_smooth.contDiffAt (C₂.U.isOpen.mem_nhds
    (heq ▸ C₂.hmaps_Φ hy₂))).differentiableAt (by simp)
  have hτ_deriv :
      HasFDerivAt τ ((fderiv ℝ C₂.Ψ (C₁.Φ y₁)) ∘L (fderiv ℝ C₁.Φ y₁)) y₁ :=
    hΨ₂d.hasFDerivAt.comp y₁ hΦ₁d.hasFDerivAt
  have hopen_dom : IsOpen ((C₁.W : Set (Euc N)) ∩ C₁.Φ ⁻¹' (C₂.U : Set (Euc N))) :=
    C₁.hΦ_smooth.continuousOn.isOpen_inter_preimage C₁.W.isOpen C₂.U.isOpen
  have hy₁_dom : y₁ ∈ (C₁.W : Set (Euc N)) ∩ C₁.Φ ⁻¹' (C₂.U : Set (Euc N)) :=
    ⟨hy₁, show C₁.Φ y₁ ∈ (C₂.U : Set (Euc N)) from heq ▸ C₂.hmaps_Φ hy₂⟩
  -- For any tangential vector `u` (`u₀ = 0`), `t ↦ (τ (y₁ + t u))₀` vanishes near `t = 0`.
  have htang : ∀ u : Euc N, u ⟨0, hN⟩ = 0 →
      ⟪(fderiv ℝ C₁.Φ y₁).adjoint v₂, u⟫_ℝ = 0 := fun u hu0 => by
    have hcurve : HasDerivAt (fun t : ℝ => (τ (y₁ + t • u)) ⟨0, hN⟩)
        (((fderiv ℝ C₂.Ψ (C₁.Φ y₁)) (fderiv ℝ C₁.Φ y₁ u)) ⟨0, hN⟩) 0 := by
      let L_u : ℝ →L[ℝ] Euc N := (ContinuousLinearMap.id ℝ ℝ).smulRight u
      have hline_fd : HasFDerivAt (fun t : ℝ => y₁ + t • u) L_u 0 := by
        simpa only [L_u, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply]
          using (L_u.hasFDerivAt (x := (0 : ℝ))).const_add y₁
      have hcomp_fd : HasFDerivAt (fun t : ℝ => (τ (y₁ + t • u)) ⟨0, hN⟩)
          ((EuclideanSpace.proj (⟨0, hN⟩ : Fin N)).comp
            (((fderiv ℝ C₂.Ψ (C₁.Φ y₁)) ∘L (fderiv ℝ C₁.Φ y₁)).comp L_u)) 0 := by
        have h1 : HasFDerivAt (τ ∘ fun t : ℝ => y₁ + t • u)
            (((fderiv ℝ C₂.Ψ (C₁.Φ y₁)) ∘L (fderiv ℝ C₁.Φ y₁)).comp L_u) 0 := by
          refine HasFDerivAt.comp (0 : ℝ) ?_ hline_fd
          simpa only [zero_smul, add_zero] using hτ_deriv
        exact (EuclideanSpace.proj (⟨0, hN⟩ : Fin N)).hasFDerivAt.comp (0 : ℝ) h1
      simpa only [ContinuousLinearMap.comp_apply, L_u, ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.id_apply, one_smul, EuclideanSpace.proj, PiLp.proj_apply]
        using hcomp_fd.hasDerivAt
    have hzero_ev :
        (fun t : ℝ => (τ (y₁ + t • u)) ⟨0, hN⟩) =ᶠ[𝓝 (0 : ℝ)] fun _ => 0 := by
      have hline_cont : Continuous (fun t : ℝ => y₁ + t • u) :=
        continuous_const.add (continuous_id.smul continuous_const)
      have hmem0 : (0 : ℝ) ∈ (fun t : ℝ => y₁ + t • u) ⁻¹'
          ((C₁.W : Set (Euc N)) ∩ C₁.Φ ⁻¹' (C₂.U : Set (Euc N))) := by
        simpa only [mem_preimage, zero_smul, add_zero] using hy₁_dom
      filter_upwards [(hopen_dom.preimage hline_cont).mem_nhds hmem0] with t ht
      have ht0 : (y₁ + t • u) ⟨0, hN⟩ = 0 := by
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, h10, hu0, mul_zero, add_zero]
      have hfr1 : C₁.Φ (y₁ + t • u) ∈ frontier (Ω : Set (Euc N)) :=
        (C₁.hfr _ ht.1).2 ht0
      have hmemW2 : τ (y₁ + t • u) ∈ (C₂.W : Set (Euc N)) := C₂.hmaps_Ψ ht.2
      exact (C₂.hfr _ hmemW2).1 (by dsimp only [τ, Function.comp_apply]; rwa [C₂.hright ht.2])
    have h0 := hcurve.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hzero_ev)
    rw [← TauCeti.PDE.inner_e0Vec, real_inner_comm, ← ContinuousLinearMap.adjoint_inner_left, heq,
      C₂.adjoint_fderiv_Ψ_e0 hy₂ h20] at h0
    rw [ContinuousLinearMap.adjoint_inner_left]
    exact h0
  -- Hence `(DΦ₁ y₁)† v₂ = c • e₀` with `c = ⟪v₂, v₁⟫`, so `v₂ = c • v₁`.
  let c : ℝ := ⟪v₂, v₁⟫_ℝ
  have hadj_eq : (fderiv ℝ C₁.Φ y₁).adjoint v₂ = c • TauCeti.PDE.e0Vec N hN := by
    refine ext_inner_right ℝ fun w => ?_
    let w_perp : Euc N := w - w ⟨0, hN⟩ • TauCeti.PDE.e0Vec N hN
    have hwp0 : w_perp ⟨0, hN⟩ = 0 := by
      simp [w_perp, TauCeti.PDE.e0Vec_apply_zero]
    have hw_split : w = w_perp + w ⟨0, hN⟩ • TauCeti.PDE.e0Vec N hN := by simp [w_perp]
    conv_lhs => rw [hw_split]
    rw [inner_add_right, htang w_perp hwp0, zero_add, inner_smul_right,
      ContinuousLinearMap.adjoint_inner_left, inner_smul_left, RCLike.conj_to_real,
      real_inner_comm w (TauCeti.PDE.e0Vec N hN), TauCeti.PDE.inner_e0Vec]
    ring
  have hv2_eq : v₂ = c • v₁ := by
    have h := congrArg (fderiv ℝ C₁.Ψ (C₁.Φ y₁)).adjoint hadj_eq
    rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.adjoint_comp,
      C₁.fderiv_Φ_comp_fderiv_Ψ hy₁, ContinuousLinearMap.adjoint_id,
      ContinuousLinearMap.id_apply, map_smul, C₁.adjoint_fderiv_Ψ_e0 hy₁ h10] at h
    exact h
  -- Since `‖v₁‖ = ‖v₂‖ = 1`, `|c| = 1`; sign follows from `(τ (y₁ + t e₀))₀ > 0`.
  have hcnorm : |c| = 1 := by
    have h := congrArg norm hv2_eq
    rw [C₂.norm_fderiv_Φ_e0 hy₂ h20, norm_smul, Real.norm_eq_abs,
      C₁.norm_fderiv_Φ_e0 hy₁ h10, mul_one] at h
    exact h.symm
  have hc_nonneg : 0 ≤ c := by
    have hcurve :
        HasDerivAt (fun t : ℝ => (τ (y₁ + t • TauCeti.PDE.e0Vec N hN)) ⟨0, hN⟩) c 0 := by
      let L_e : ℝ →L[ℝ] Euc N :=
        (ContinuousLinearMap.id ℝ ℝ).smulRight (TauCeti.PDE.e0Vec N hN)
      have hline_fd : HasFDerivAt (fun t : ℝ => y₁ + t • TauCeti.PDE.e0Vec N hN) L_e 0 := by
        simpa only [L_e, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply]
          using (L_e.hasFDerivAt (x := (0 : ℝ))).const_add y₁
      have hcomp_fd : HasFDerivAt (fun t : ℝ => (τ (y₁ + t • TauCeti.PDE.e0Vec N hN)) ⟨0, hN⟩)
          ((EuclideanSpace.proj (⟨0, hN⟩ : Fin N)).comp
            (((fderiv ℝ C₂.Ψ (C₁.Φ y₁)) ∘L (fderiv ℝ C₁.Φ y₁)).comp L_e)) 0 := by
        have h1 : HasFDerivAt (τ ∘ fun t : ℝ => y₁ + t • TauCeti.PDE.e0Vec N hN)
            (((fderiv ℝ C₂.Ψ (C₁.Φ y₁)) ∘L (fderiv ℝ C₁.Φ y₁)).comp L_e) 0 := by
          refine HasFDerivAt.comp (0 : ℝ) ?_ hline_fd
          simpa only [zero_smul, add_zero] using hτ_deriv
        exact (EuclideanSpace.proj (⟨0, hN⟩ : Fin N)).hasFDerivAt.comp (0 : ℝ) h1
      have h2 : HasDerivAt (fun t : ℝ => (τ (y₁ + t • TauCeti.PDE.e0Vec N hN)) ⟨0, hN⟩)
          (((fderiv ℝ C₂.Ψ (C₁.Φ y₁)) v₁) ⟨0, hN⟩) 0 := by
        simpa only [ContinuousLinearMap.comp_apply, L_e, ContinuousLinearMap.smulRight_apply,
          ContinuousLinearMap.id_apply, one_smul, EuclideanSpace.proj, PiLp.proj_apply]
          using hcomp_fd.hasDerivAt
      have hval : ((fderiv ℝ C₂.Ψ (C₁.Φ y₁)) v₁) ⟨0, hN⟩ = c := by
        rw [← TauCeti.PDE.inner_e0Vec, real_inner_comm, ← ContinuousLinearMap.adjoint_inner_left,
          heq, C₂.adjoint_fderiv_Ψ_e0 hy₂ h20]
      rwa [hval] at h2
    have hτ0 : (τ (y₁ + (0 : ℝ) • TauCeti.PDE.e0Vec N hN)) ⟨0, hN⟩ = 0 := by
      simp only [zero_smul, add_zero, τ, Function.comp_apply, heq, C₂.hleft hy₂, h20]
    have hslope := (hasDerivAt_iff_tendsto_slope.1 hcurve).mono_left
      (nhdsWithin_mono 0 (show Ioi (0 : ℝ) ⊆ ({0} : Set ℝ)ᶜ from fun t ht => ht.ne'))
    refine ge_of_tendsto hslope ?_
    have hline_cont : Continuous (fun t : ℝ => y₁ + t • TauCeti.PDE.e0Vec N hN) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hmem0 : (0 : ℝ) ∈ (fun t : ℝ => y₁ + t • TauCeti.PDE.e0Vec N hN) ⁻¹'
        ((C₁.W : Set (Euc N)) ∩ C₁.Φ ⁻¹' (C₂.U : Set (Euc N))) := by
      simpa only [mem_preimage, zero_smul, add_zero] using hy₁_dom
    filter_upwards [nhdsWithin_le_nhds ((hopen_dom.preimage hline_cont).mem_nhds hmem0),
      self_mem_nhdsWithin] with t ht htpos
    change 0 ≤ slope (fun s : ℝ => (τ (y₁ + s • TauCeti.PDE.e0Vec N hN)) ⟨0, hN⟩) 0 t
    rw [slope_def_field, hτ0, sub_zero, sub_zero]
    have ht0 : 0 < (y₁ + t • TauCeti.PDE.e0Vec N hN) ⟨0, hN⟩ := by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, h10, TauCeti.PDE.e0Vec_apply_zero,
        mul_one, zero_add]
      exact htpos
    have hΩ1 : C₁.Φ (y₁ + t • TauCeti.PDE.e0Vec N hN) ∈ (Ω : Set (Euc N)) :=
      (C₁.hmem _ ht.1).2 ht0
    have hpos2 : 0 < (τ (y₁ + t • TauCeti.PDE.e0Vec N hN)) ⟨0, hN⟩ :=
      (C₂.hmem _ (C₂.hmaps_Ψ ht.2)).1
        (by dsimp only [τ, Function.comp_apply]; rwa [C₂.hright ht.2])
    exact div_nonneg hpos2.le htpos.le
  have hc1 : c = 1 := by rwa [abs_of_nonneg hc_nonneg] at hcnorm
  exact (hv2_eq.trans (by rw [hc1, one_smul])).symm

/-- Existence of a `C^∞` normal collar chart centered at any boundary point `x₀ ∈ ∂Ω` of a smooth
bounded domain `Ω ⊆ ℝ^N`, equipped with uniform `C^k` derivative bounds and two-sided Jacobian
bounds `cLower ≤ |det DΦ|, |det DΨ| ≤ cUpper` for any prescribed `k : ℕ` and
`0 < cLower < 1 < cUpper`. -/
public theorem exists_normalCollarChart {N : ℕ} (hN : 1 ≤ N)
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {x₀ : EuclideanSpace ℝ (Fin N)}
    (hx₀ : x₀ ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (k : ℕ) {cLower cUpper : ℝ} (hcLower : 0 < cLower)
    (hcLower_lt : cLower < 1) (hcUpper_gt : 1 < cUpper) :
    ∃ (C : NormalCollarChart hN Ω) (B : NormalCollarBounds C k),
      C.x0 = x₀ ∧ B.cLower = cLower ∧ B.cUpper = cUpper := by
  obtain ⟨Q, g, a, b, ha, hb, hg0, hdg0, hg_sm, -, hiff_mem, hiff_fr⟩ :=
    TauCeti.PDE.exists_local_boundary_graph hN hΩ hx₀
  let e := TauCeti.PDE.eucSplitIso N hN
  let E_sp := WithLp 2 (ℝ × Euc (N - 1))
  let S_clm : Euc N →L[ℝ] Euc (N - 1) :=
    (ContinuousLinearMap.snd ℝ ℝ (Euc (N - 1))).comp
      ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ (Euc (N - 1))).toContinuousLinearMap.comp
        e.toContinuousLinearEquiv.toContinuousLinearMap)
  have hS_apply : ∀ y : Euc N, S_clm y = (e y).snd := fun _ => rfl
  let nVec : Euc (N - 1) → Euc N := fun y' =>
    (√(1 + ‖gradient g y'‖ ^ 2))⁻¹ • e.symm (WithLp.toLp 2 ((1 : ℝ), -gradient g y'))
  let qVec : Euc (N - 1) → Euc N := fun y' =>
    e.symm (WithLp.toLp 2 (g y', y'))
  let Φ : Euc N → Euc N := fun y =>
    x₀ + Q (qVec (S_clm y) + (y ⟨0, hN⟩) • nVec (S_clm y))
  have hgrad_g0 : gradient g 0 = 0 := by
    rw [_root_.gradient, hdg0, map_zero]
  have hn0 : nVec 0 = TauCeti.PDE.e0Vec N hN := by
    simp only [nVec, hgrad_g0, norm_zero, sq, mul_zero, add_zero, Real.sqrt_one, inv_one,
      one_smul, neg_zero]
    exact TauCeti.PDE.eucSplitIso_symm_one_zero hN
  have hq0 : qVec 0 = 0 := by
    have : WithLp.toLp 2 (g 0, (0 : Euc (N - 1))) = 0 := by
      apply WithLp.ofLp_injective 2; exact Prod.ext hg0 rfl
    simp [qVec, this]
  have hΦ0 : Φ 0 = x₀ := by simp [Φ, hq0]
  have hgrad_sm : ContDiffOn ℝ ∞ (gradient g) (ball 0 b) :=
    (InnerProductSpace.toDual ℝ
      (Euc (N - 1))).symm.toContinuousLinearEquiv.contDiff.comp_contDiffOn
      (hg_sm.fderiv_of_isOpen isOpen_ball (by simp))
  have hn_sm : ContDiffOn ℝ ∞ nVec (ball 0 b) := by
    have hsq :
        ContDiffOn ℝ ∞ (fun y' : Euc (N - 1) => 1 + ‖gradient g y'‖ ^ 2) (ball 0 b) := by
      have h : (fun y' : Euc (N - 1) => 1 + ‖gradient g y'‖ ^ 2) =
          fun y' => 1 + ⟪gradient g y', gradient g y'⟫_ℝ :=
        funext fun y' => by rw [real_inner_self_eq_norm_sq]
      rw [h]
      exact contDiffOn_const.add (hgrad_sm.inner ℝ hgrad_sm)
    have hinv : ContDiffOn ℝ ∞ (fun y' => (√(1 + ‖gradient g y'‖ ^ 2))⁻¹) (ball 0 b) :=
      (hsq.sqrt fun y' _ => by positivity).inv fun y' _ =>
        (Real.sqrt_pos.2 (by positivity)).ne'
    have hvec : ContDiffOn ℝ ∞ (fun y' => e.symm (WithLp.toLp 2 ((1 : ℝ), -gradient g y')))
        (ball 0 b) :=
      e.symm.toContinuousLinearEquiv.contDiff.comp_contDiffOn
        ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ (Euc (N - 1))).symm.contDiff.comp_contDiffOn
          (contDiffOn_const.prodMk hgrad_sm.neg))
    exact hinv.smul hvec
  have hq_sm : ContDiffOn ℝ ∞ qVec (ball 0 b) :=
    e.symm.toContinuousLinearEquiv.contDiff.comp_contDiffOn
      ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ (Euc (N - 1))).symm.contDiff.comp_contDiffOn
        (hg_sm.prodMk contDiffOn_id))
  let W_big : Set (Euc N) := e ⁻¹' TauCeti.normalCylinder a b
  have hW_big_open : IsOpen W_big := (TauCeti.isOpen_normalCylinder a b).preimage e.continuous
  have h0_W_big : (0 : Euc N) ∈ W_big := by
    change e 0 ∈ TauCeti.normalCylinder a b
    rw [map_zero]; exact TauCeti.zero_mem_normalCylinder ha hb
  have hS_maps : MapsTo S_clm W_big (ball 0 b) := fun y hy => by
    rw [mem_ball_zero_iff, hS_apply]; exact (TauCeti.mem_normalCylinder.1 hy).2.2
  have hΦ_sm_big : ContDiffOn ℝ ∞ Φ W_big := by
    have h1 : ContDiffOn ℝ ∞ (fun y => qVec (S_clm y)) W_big :=
      hq_sm.comp S_clm.contDiff.contDiffOn hS_maps
    have h2 : ContDiffOn ℝ ∞ (fun y => (y ⟨0, hN⟩) • nVec (S_clm y)) W_big :=
      (EuclideanSpace.proj (⟨0, hN⟩ : Fin N)).contDiff.contDiffOn.smul
        (hn_sm.comp S_clm.contDiff.contDiffOn hS_maps)
    exact contDiffOn_const.add (Q.toContinuousLinearEquiv.contDiff.comp_contDiffOn (h1.add h2))
  -- Exact derivative of `Φ` at any point `y ∈ W_big` with `y₀ = 0`.
  have hDΦ_bdy : ∀ y ∈ W_big, y ⟨0, hN⟩ = 0 →
      ∀ v : Euc N, fderiv ℝ Φ y v =
        Q (e.symm (WithLp.toLp 2 (fderiv ℝ g (S_clm y) (S_clm v), S_clm v)) +
          (v ⟨0, hN⟩) • nVec (S_clm y)) := fun y hy hy0 v => by
    have hSy_mem : S_clm y ∈ ball (0 : Euc (N - 1)) b := hS_maps hy
    have hg_d := (hg_sm.contDiffAt (isOpen_ball.mem_nhds hSy_mem)).differentiableAt (by simp)
    have hn_d := (hn_sm.contDiffAt (isOpen_ball.mem_nhds hSy_mem)).differentiableAt (by simp)
    let toL2 : ℝ × Euc (N - 1) →L[ℝ] E_sp :=
      (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ (Euc (N - 1))).symm.toContinuousLinearMap
    have hq_d : HasFDerivAt (fun z => qVec (S_clm z))
        ((e.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp toL2).comp
          (((fderiv ℝ g (S_clm y)).comp S_clm).prod S_clm)) y :=
      (e.symm.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp _
        toL2.hasFDerivAt).comp y
        ((hg_d.hasFDerivAt.comp y S_clm.hasFDerivAt).prodMk S_clm.hasFDerivAt)
    have hsm_d : HasFDerivAt (fun z => (z ⟨0, hN⟩) • nVec (S_clm z))
        ((y ⟨0, hN⟩) • ((fderiv ℝ nVec (S_clm y)).comp S_clm) +
          (EuclideanSpace.proj (⟨0, hN⟩ : Fin N)).smulRight (nVec (S_clm y))) y :=
      (EuclideanSpace.proj (⟨0, hN⟩ : Fin N)).hasFDerivAt.smul
        (hn_d.hasFDerivAt.comp y S_clm.hasFDerivAt)
    have hΦ_d : HasFDerivAt Φ
        (Q.toContinuousLinearEquiv.toContinuousLinearMap.comp
          (((e.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp toL2).comp
            (((fderiv ℝ g (S_clm y)).comp S_clm).prod S_clm)) +
          ((y ⟨0, hN⟩) • ((fderiv ℝ nVec (S_clm y)).comp S_clm) +
            (EuclideanSpace.proj (⟨0, hN⟩ : Fin N)).smulRight (nVec (S_clm y))))) y :=
      (Q.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp y
        (hq_d.add hsm_d)).const_add x₀
    rw [hΦ_d.fderiv]
    simp only [toL2, ContinuousLinearMap.comp_apply, add_apply,
      ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.prod_apply, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
      ContinuousLinearEquiv.coe_coe, EuclideanSpace.proj, PiLp.proj_apply,
      hy0, zero_smul, zero_add]
    rfl
  -- At `y = 0`, `fderiv ℝ Φ 0 = Q`.
  have hDΦ0 : HasFDerivAt Φ (Q.toContinuousLinearEquiv : Euc N →L[ℝ] Euc N) 0 := by
    have hdiff := (hΦ_sm_big.contDiffAt (hW_big_open.mem_nhds h0_W_big)).differentiableAt (by simp)
    convert hdiff.hasFDerivAt using 1
    refine ContinuousLinearMap.ext fun v => ?_
    have h := hDΦ_bdy 0 h0_W_big rfl v
    rw [h, map_zero, hdg0, zero_apply, hn0]
    have hsplit :
        e.symm (WithLp.toLp 2 ((0 : ℝ), S_clm v)) + v ⟨0, hN⟩ • TauCeti.PDE.e0Vec N hN = v := by
      apply e.injective
      rw [map_add, map_smul, LinearIsometryEquiv.apply_symm_apply, TauCeti.PDE.eucSplitIso_e0Vec]
      apply WithLp.ofLp_injective 2
      exact Prod.ext (by simp [e, TauCeti.PDE.eucSplitIso_fst hN]) (by simp [hS_apply])
    change Q v =
      Q (e.symm (WithLp.toLp 2 ((0 : ℝ), S_clm v)) + v ⟨0, hN⟩ • TauCeti.PDE.e0Vec N hN)
    exact (congrArg Q hsplit).symm
  -- Exact orthogonality `⟪DΦ y e₀, DΦ y v⟫ = v₀` for all `y ∈ W_big` with `y₀ = 0`.
  have hinner_bdy : ∀ y ∈ W_big, y ⟨0, hN⟩ = 0 → ∀ v : Euc N,
      ⟪fderiv ℝ Φ y (TauCeti.PDE.e0Vec N hN), fderiv ℝ Φ y v⟫_ℝ = v ⟨0, hN⟩ :=
    fun y hy hy0 v => by
    rw [hDΦ_bdy y hy hy0 (TauCeti.PDE.e0Vec N hN), hDΦ_bdy y hy hy0 v, Q.inner_map_map]
    have hSe0 : S_clm (TauCeti.PDE.e0Vec N hN) = 0 := by
      rw [hS_apply, TauCeti.PDE.eucSplitIso_e0Vec]; rfl
    have hq0_e0 :
        e.symm (WithLp.toLp 2
          (fderiv ℝ g (S_clm y) (S_clm (TauCeti.PDE.e0Vec N hN)),
            S_clm (TauCeti.PDE.e0Vec N hN))) = 0 := by
      rw [hSe0, map_zero]
      have : WithLp.toLp 2 ((0 : ℝ), (0 : Euc (N - 1))) = 0 := by
        apply WithLp.ofLp_injective 2; exact Prod.ext rfl rfl
      rw [this, map_zero]
    rw [hq0_e0, zero_add, TauCeti.PDE.e0Vec_apply_zero, one_smul, inner_add_right,
      inner_smul_right]
    have hnn : ⟪nVec (S_clm y), nVec (S_clm y)⟫_ℝ = 1 := by
      simp only [nVec, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
        LinearIsometryEquiv.inner_map_map]
      have hnorm : ‖WithLp.toLp 2 ((1 : ℝ), -gradient g (S_clm y))‖ ^ 2 =
          1 + ‖gradient g (S_clm y)‖ ^ 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2]
        change ‖(1 : ℝ)‖ ^ 2 + ‖-gradient g (S_clm y)‖ ^ 2 =
          1 + ‖gradient g (S_clm y)‖ ^ 2
        rw [norm_one, one_pow, norm_neg]
      rw [real_inner_self_eq_norm_sq, hnorm]
      have hpos : 0 < 1 + ‖gradient g (S_clm y)‖ ^ 2 := by positivity
      have hsq : √(1 + ‖gradient g (S_clm y)‖ ^ 2) * √(1 + ‖gradient g (S_clm y)‖ ^ 2) =
          1 + ‖gradient g (S_clm y)‖ ^ 2 := Real.mul_self_sqrt hpos.le
      have hne : √(1 + ‖gradient g (S_clm y)‖ ^ 2) ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
      field_simp [hne]
      linarith
    have hnt :
        ⟪nVec (S_clm y),
          e.symm (WithLp.toLp 2 (fderiv ℝ g (S_clm y) (S_clm v), S_clm v))⟫_ℝ = 0 := by
      simp only [nVec, inner_smul_left, RCLike.conj_to_real, LinearIsometryEquiv.inner_map_map]
      have hprod : ⟪WithLp.toLp 2 ((1 : ℝ), -gradient g (S_clm y)),
          WithLp.toLp 2 (fderiv ℝ g (S_clm y) (S_clm v), S_clm v)⟫_ℝ = 0 := by
        rw [WithLp.prod_inner_apply]
        change ⟪(1 : ℝ), fderiv ℝ g (S_clm y) (S_clm v)⟫_ℝ +
          ⟪-gradient g (S_clm y), S_clm v⟫_ℝ = 0
        simp only [RCLike.inner_apply, conj_trivial, mul_one, inner_neg_left, inner_gradient_left]
        ring
      rw [hprod, mul_zero]
    rw [hnt, hnn, zero_add, mul_one]
  -- Apply inverse function theorem at `y = 0`.
  obtain ⟨P, W1, U1, -, hW1_open, hU1_open, h0W1, -, hW1_sub, -, hmaps1, -, hleft1, hright1,
    hΨ_sm1, -⟩ :=
    TauCeti.PDE.exists_local_smooth_inverse hW_big_open h0_W_big hΦ_sm_big hDΦ0
  -- Choose `r > 0` so that the closed normal cylinder of radius `r` lies inside `W1` and satisfies
  -- `cLower ≤ |det DΦ|, |det DΨ| ≤ cUpper`, and `Q.symm (Φ y - x₀) ∈ normalCylinder a b`.
  let dΦ_det : Euc N → ℝ := fun y => |(fderiv ℝ Φ y).det|
  let dΨ_det : Euc N → ℝ := fun y => |(fderiv ℝ P.symm (Φ y)).det|
  have hdetΦ0 : dΦ_det 0 = 1 := by
    change |(fderiv ℝ Φ 0).det| = 1
    rw [hDΦ0.fderiv]
    exact abs_det_linearIsometryEquiv Q
  have hdetΨ0 : dΨ_det 0 = 1 := by
    change |(fderiv ℝ P.symm (Φ 0)).det| = 1
    have hcomp :
        (fderiv ℝ P.symm (Φ 0)) ∘L (fderiv ℝ Φ 0) = ContinuousLinearMap.id ℝ (Euc N) := by
      have h1 := (hΨ_sm1.contDiffAt (hU1_open.mem_nhds (hmaps1 h0W1))).differentiableAt (by simp)
      have h3 := h1.hasFDerivAt.comp 0 hDΦ0
      have hev : (P.symm ∘ Φ) =ᶠ[𝓝 (0 : Euc N)] id := by
        filter_upwards [hW1_open.mem_nhds h0W1] with z hz
        exact hleft1 hz
      rw [hDΦ0.fderiv]
      exact h3.unique ((hasFDerivAt_id 0).congr_of_eventuallyEq hev)
    have hmul : (fderiv ℝ P.symm (Φ 0)).det * (fderiv ℝ Φ 0).det = 1 := by
      have h := congrArg ContinuousLinearMap.det hcomp
      change LinearMap.det
          ((fderiv ℝ P.symm (Φ 0) : Euc N →ₗ[ℝ] Euc N).comp
            (fderiv ℝ Φ 0 : Euc N →ₗ[ℝ] Euc N)) =
        LinearMap.det (LinearMap.id (R := ℝ) (M := Euc N)) at h
      rw [LinearMap.det_comp, LinearMap.det_id] at h
      exact h
    have habs : |(fderiv ℝ P.symm (Φ 0)).det| * |(fderiv ℝ Φ 0).det| = 1 := by
      rw [← abs_mul, hmul, abs_one]
    rw [show |(fderiv ℝ Φ 0).det| = 1 from hdetΦ0, mul_one] at habs
    exact habs
  have hdetΦ_cont : ContinuousOn dΦ_det W1 :=
    (ContinuousLinearMap.continuous_det.comp_continuousOn
      ((hΦ_sm_big.mono (hW1_sub.trans inter_subset_right)).continuousOn_fderiv_of_isOpen
        hW1_open (by simp))).abs
  have hdetΨ_cont : ContinuousOn dΨ_det W1 :=
    (ContinuousLinearMap.continuous_det.comp_continuousOn
      ((hΨ_sm1.continuousOn_fderiv_of_isOpen hU1_open (by simp)).comp
        (hΦ_sm_big.continuousOn.mono (hW1_sub.trans inter_subset_right)) hmaps1)).abs
  -- Map `z(y) = e (qVec (S_clm y) + y₀ • nVec (S_clm y))` sends `0 ↦ 0` into the cylinder.
  let zMap : Euc N → E_sp := fun y => e (qVec (S_clm y) + (y ⟨0, hN⟩) • nVec (S_clm y))
  have hzMap_cont : ContinuousOn zMap W1 := by
    have h1 := hΦ_sm_big.continuousOn.mono (hW1_sub.trans inter_subset_right)
    have h2 : ContinuousOn (fun y => e (Q.symm (Φ y - x₀))) W1 :=
      (e.continuous.comp
        (Q.symm.continuous.comp (continuous_id.sub continuous_const))).comp_continuousOn h1
    refine h2.congr fun y _ => ?_
    simp [zMap, Φ]
  have hzMap0 : zMap 0 = 0 := by simp [zMap, hq0]
  -- Height function `heightFn y = (zMap y).fst - g (zMap y).snd`: vanishes on `{y₀ = 0}` and
  -- has `∂_{y₀} heightFn 0 = 1 > 0`, giving `Φ y ∈ Ω ↔ 0 < y₀` on a small cylinder.
  let heightFn : Euc N → ℝ := fun y => (zMap y).fst - g (zMap y).snd
  let W_good := {y ∈ W1 | dΦ_det y ∈ Ioo cLower cUpper ∧
      dΨ_det y ∈ Ioo cLower cUpper ∧ zMap y ∈ TauCeti.normalCylinder a b}
  have hopen_good : IsOpen W_good := by
    have h1 := hdetΦ_cont.isOpen_inter_preimage hW1_open (isOpen_Ioo (a := cLower) (b := cUpper))
    have h2 := hdetΨ_cont.isOpen_inter_preimage hW1_open (isOpen_Ioo (a := cLower) (b := cUpper))
    have h3 := hzMap_cont.isOpen_inter_preimage hW1_open (TauCeti.isOpen_normalCylinder a b)
    have heq : W_good =
        (W1 ∩ dΦ_det ⁻¹' Ioo cLower cUpper) ∩ (W1 ∩ dΨ_det ⁻¹' Ioo cLower cUpper) ∩
          (W1 ∩ zMap ⁻¹' TauCeti.normalCylinder a b) := by
      ext y
      exact ⟨fun ⟨h, h1, h2, h3⟩ => ⟨⟨⟨h, h1⟩, ⟨h, h2⟩⟩, ⟨h, h3⟩⟩,
        fun ⟨⟨⟨h, h1⟩, ⟨_, h2⟩⟩, ⟨_, h3⟩⟩ => ⟨h, h1, h2, h3⟩⟩
    rw [heq]; exact (h1.inter h2).inter h3
  have h0_good : (0 : Euc N) ∈ W_good :=
    ⟨h0W1, ⟨by rw [hdetΦ0]; exact hcLower_lt, by rw [hdetΦ0]; exact hcUpper_gt⟩,
      ⟨by rw [hdetΨ0]; exact hcLower_lt, by rw [hdetΨ0]; exact hcUpper_gt⟩,
      by rw [hzMap0]; exact TauCeti.zero_mem_normalCylinder ha hb⟩
  have hW_good_sub_W1 : W_good ⊆ W1 := fun _ hy => hy.1
  have hzMap_sm : ContDiffOn ℝ ∞ zMap W_good := by
    have h1 : ContDiffOn ℝ ∞ (fun y => e (Q.symm (Φ y - x₀))) W_good :=
      (e.toContinuousLinearEquiv.contDiff.comp (Q.symm.toContinuousLinearEquiv.contDiff.comp
        (contDiff_id.sub contDiff_const))).comp_contDiffOn
        (hΦ_sm_big.mono (hW_good_sub_W1.trans (hW1_sub.trans inter_subset_right)))
    exact h1.congr fun y _ => by simp [zMap, Φ]
  have hheight_sm : ContDiffOn ℝ ∞ heightFn W_good := by
    have hfst := ((ContinuousLinearMap.fst ℝ ℝ (Euc (N - 1))).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ (Euc (N - 1))).toContinuousLinearMap).contDiff
      |>.comp_contDiffOn hzMap_sm
    have hsnd := ((ContinuousLinearMap.snd ℝ ℝ (Euc (N - 1))).comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ (Euc (N - 1))).toContinuousLinearMap).contDiff
      |>.comp_contDiffOn hzMap_sm
    exact hfst.sub (hg_sm.comp hsnd fun y hy => by
      rw [mem_ball_zero_iff]; exact (TauCeti.mem_normalCylinder.1 hy.2.2.2).2.2)
  let d0_height : Euc N → ℝ := fun y => fderiv ℝ heightFn y (TauCeti.PDE.e0Vec N hN)
  have hd0h_cont : ContinuousOn d0_height W_good :=
    (hheight_sm.continuousOn_fderiv_of_isOpen hopen_good (by simp)).clm_apply continuousOn_const
  have hd0h_zero : d0_height 0 = 1 := by
    have hz_d0 : HasFDerivAt zMap (e.toContinuousLinearEquiv : Euc N →L[ℝ] E_sp) 0 := by
      have h1 : HasFDerivAt (fun y => e (Q.symm (Φ y - x₀)))
          (e.toContinuousLinearEquiv.toContinuousLinearMap.comp
            (Q.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
              Q.toContinuousLinearEquiv.toContinuousLinearMap)) 0 :=
        e.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp 0
          (Q.symm.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp 0
            (hDΦ0.sub_const x₀))
      have heq_f : (fun y => e (Q.symm (Φ y - x₀))) = zMap := funext fun y => by simp [zMap, Φ]
      rw [heq_f] at h1
      convert h1 using 1
      refine ContinuousLinearMap.ext fun v => ?_
      simp
    let toProd : E_sp →L[ℝ] ℝ × Euc (N - 1) :=
      (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ (Euc (N - 1))).toContinuousLinearMap
    have hfst_d : HasFDerivAt (fun y => (zMap y).fst)
        (((ContinuousLinearMap.fst ℝ ℝ (Euc (N - 1))).comp toProd).comp
          e.toContinuousLinearEquiv.toContinuousLinearMap) 0 :=
      ((ContinuousLinearMap.fst ℝ ℝ (Euc (N - 1))).comp toProd).hasFDerivAt.comp 0 hz_d0
    have hsnd_d : HasFDerivAt (fun y => (zMap y).snd)
        (((ContinuousLinearMap.snd ℝ ℝ (Euc (N - 1))).comp toProd).comp
          e.toContinuousLinearEquiv.toContinuousLinearMap) 0 :=
      ((ContinuousLinearMap.snd ℝ ℝ (Euc (N - 1))).comp toProd).hasFDerivAt.comp 0 hz_d0
    have hz0_snd : (zMap 0).snd = 0 := by rw [hzMap0]; rfl
    have hg_d0 : HasFDerivAt g (0 : Euc (N - 1) →L[ℝ] ℝ) ((zMap 0).snd) := by
      rw [hz0_snd]
      have hd := (hg_sm.contDiffAt (isOpen_ball.mem_nhds (mem_ball_self hb))).differentiableAt
        (by simp)
      rw [← hdg0]
      exact hd.hasFDerivAt
    have hdiff : HasFDerivAt heightFn
        ((((ContinuousLinearMap.fst ℝ ℝ (Euc (N - 1))).comp toProd).comp
          e.toContinuousLinearEquiv.toContinuousLinearMap) -
          (0 : Euc (N - 1) →L[ℝ] ℝ).comp
            (((ContinuousLinearMap.snd ℝ ℝ (Euc (N - 1))).comp toProd).comp
              e.toContinuousLinearEquiv.toContinuousLinearMap)) 0 :=
      hfst_d.sub (hg_d0.comp 0 hsnd_d)
    change fderiv ℝ heightFn 0 (TauCeti.PDE.e0Vec N hN) = 1
    rw [hdiff.fderiv]
    simp [toProd, e, TauCeti.PDE.eucSplitIso_e0Vec]
    rfl
  have hopen_pos : IsOpen (W_good ∩ d0_height ⁻¹' Ioi (0 : ℝ)) :=
    hd0h_cont.isOpen_inter_preimage hopen_good isOpen_Ioi
  have h0_pos : (0 : Euc N) ∈ W_good ∩ d0_height ⁻¹' Ioi (0 : ℝ) :=
    ⟨h0_good, by change 0 < d0_height 0; rw [hd0h_zero]; exact zero_lt_one⟩
  obtain ⟨r0, hr0_pos, hr0_sub⟩ := Metric.isOpen_iff.1 hopen_pos 0 h0_pos
  let r : ℝ := r0 / 4
  have hr_pos : 0 < r := by positivity
  let W_cl : Set (Euc N) := e ⁻¹' {z : E_sp | |z.fst| ≤ r ∧ ‖z.snd‖ ≤ r}
  have hW_cl_ball : W_cl ⊆ ball (0 : Euc N) r0 := fun y hy => by
    rw [mem_ball_zero_iff]
    have h1 : |(e y).fst| ^ 2 ≤ r ^ 2 := by nlinarith [hy.1, abs_nonneg (e y).fst]
    have h2 : ‖(e y).snd‖ ^ 2 ≤ r ^ 2 := by nlinarith [hy.2, norm_nonneg (e y).snd]
    have hsq : ‖y‖ ^ 2 < r0 ^ 2 := by
      rw [← e.norm_map y, WithLp.prod_norm_sq_eq_of_L2, Real.norm_eq_abs]
      dsimp only [r] at h1 h2
      nlinarith
    nlinarith [norm_nonneg y]
  have hW_cl_sub : W_cl ⊆ W_good ∩ d0_height ⁻¹' Ioi (0 : ℝ) := hW_cl_ball.trans hr0_sub
  have hW_cl_cpt : IsCompact W_cl := by
    have hclosed : IsClosed W_cl :=
      (isClosed_le ((WithLp.prod_continuous_ofLp 2 ℝ (Euc (N - 1))).fst.abs.comp e.continuous)
        continuous_const).inter
        (isClosed_le ((WithLp.prod_continuous_ofLp 2 ℝ (Euc (N - 1))).snd.norm.comp e.continuous)
          continuous_const)
    exact isCompact_of_isClosed_isBounded hclosed (isBounded_ball.subset hW_cl_ball)
  let W_op : Opens (Euc N) :=
    ⟨e ⁻¹' TauCeti.normalCylinder r r,
      (TauCeti.isOpen_normalCylinder r r).preimage e.continuous⟩
  have hW_sub_cl : (W_op : Set (Euc N)) ⊆ W_cl := fun y hy => by
    have hm := TauCeti.mem_normalCylinder.1 hy
    exact ⟨abs_le.2 ⟨hm.1.le, hm.2.1.le⟩, hm.2.2.le⟩
  have hW_sub_pos : (W_op : Set (Euc N)) ⊆ W_good ∩ d0_height ⁻¹' Ioi (0 : ℝ) :=
    hW_sub_cl.trans hW_cl_sub
  have hW_sub_W1 : (W_op : Set (Euc N)) ⊆ W1 := fun y hy => (hW_sub_pos hy).1.1
  have hW_sub_big : (W_op : Set (Euc N)) ⊆ W_big :=
    hW_sub_W1.trans (hW1_sub.trans inter_subset_right)
  let U_op : Opens (Euc N) := ⟨U1 ∩ P.symm ⁻¹' (W_op : Set (Euc N)),
    hΨ_sm1.continuousOn.isOpen_inter_preimage hU1_open W_op.isOpen⟩
  have hmaps_W_U : MapsTo Φ W_op U_op := fun y hy =>
    ⟨hmaps1 (hW_sub_W1 hy),
      by change P.symm (Φ y) ∈ (W_op : Set (Euc N)); rwa [hleft1 (hW_sub_W1 hy)]⟩
  have hmaps_U_W : MapsTo P.symm U_op W_op := fun x hx => hx.2
  have hleft_W : LeftInvOn P.symm Φ W_op := hleft1.mono hW_sub_W1
  have hright_U : RightInvOn P.symm Φ U_op := hright1.mono inter_subset_left
  -- Compactness of `W_cl` and `Φ '' W_cl` yields uniform `C^k` derivative bounds `L ≥ 1`.
  have hW_cl_sub_big : W_cl ⊆ W_big :=
    (hW_cl_sub.trans (inter_subset_left.trans hW_good_sub_W1)).trans
      (hW1_sub.trans inter_subset_right)
  have hU_cl_cpt : IsCompact (Φ '' W_cl) :=
    hW_cl_cpt.image_of_continuousOn (hΦ_sm_big.continuousOn.mono hW_cl_sub_big)
  have hU_cl_sub : Φ '' W_cl ⊆ U1 := by
    rintro _ ⟨y, hy, rfl⟩; exact hmaps1 (hW_cl_sub hy).1.1
  have hU_sub_cl : (U_op : Set (Euc N)) ⊆ Φ '' W_cl := fun x hx =>
    ⟨P.symm x, hW_sub_cl hx.2, hright1 hx.1⟩
  have hΦ_di_bound : ∀ i : ℕ, ∃ M : ℝ, ∀ y ∈ W_cl, ‖iteratedFDeriv ℝ i Φ y‖ ≤ M := fun i => by
    have hcont : ContinuousOn (iteratedFDeriv ℝ i Φ) W_big :=
      (hΦ_sm_big.continuousOn_iteratedFDerivWithin (m := i) (by simp)
        hW_big_open.uniqueDiffOn).congr fun y hy =>
          (iteratedFDerivWithin_of_isOpen (n := i) hW_big_open hy).symm
    exact hW_cl_cpt.exists_bound_of_continuousOn (hcont.mono hW_cl_sub_big)
  have hΨ_di_bound : ∀ i : ℕ, ∃ M : ℝ, ∀ x ∈ Φ '' W_cl, ‖iteratedFDeriv ℝ i P.symm x‖ ≤ M :=
    fun i => by
      have hcont : ContinuousOn (iteratedFDeriv ℝ i P.symm) U1 :=
        (hΨ_sm1.continuousOn_iteratedFDerivWithin (m := i) (by simp)
          hU1_open.uniqueDiffOn).congr fun x hx =>
            (iteratedFDerivWithin_of_isOpen (n := i) hU1_open hx).symm
      exact hU_cl_cpt.exists_bound_of_continuousOn (hcont.mono hU_cl_sub)
  choose MΦ hMΦ using hΦ_di_bound
  choose MΨ hMΨ using hΨ_di_bound
  let L : ℝ := 1 + ∑ i ∈ Finset.Icc 1 k, (max (MΦ i) 0 + max (MΨ i) 0)
  have hL_sum_nonneg : 0 ≤ ∑ i ∈ Finset.Icc 1 k, (max (MΦ i) 0 + max (MΨ i) 0) :=
    Finset.sum_nonneg fun i _ => add_nonneg (le_max_right _ _) (le_max_right _ _)
  have hL1 : 1 ≤ L := by linarith
  -- Check `Φ y ∈ Ω ↔ 0 < y₀` and `Φ y ∈ frontier Ω ↔ y₀ = 0` on `W_op`.
  have hheight_zero : ∀ y ∈ (W_op : Set (Euc N)), y ⟨0, hN⟩ = 0 → heightFn y = 0 :=
    fun y _ hy0 => by
    have hz : zMap y = WithLp.toLp 2 (g (S_clm y), S_clm y) := by
      simp [zMap, hy0, qVec]
    simp [heightFn, hz]
  have hheight_strict : ∀ y ∈ (W_op : Set (Euc N)),
      StrictMonoOn (fun s : ℝ => heightFn (e.symm (WithLp.toLp 2 (s, S_clm y)))) (Ioo (-r) r) :=
    fun y hy => by
      have hSy : ‖S_clm y‖ < r := by rw [hS_apply]; exact (TauCeti.mem_normalCylinder.1 hy).2.2
      let γ : ℝ → Euc N := fun s => e.symm (WithLp.toLp 2 (s, S_clm y))
      have hγ_maps : MapsTo γ (Ioo (-r) r) (W_op : Set (Euc N)) := fun s hs => by
        change e (γ s) ∈ TauCeti.normalCylinder r r
        rw [LinearIsometryEquiv.apply_symm_apply, TauCeti.mem_normalCylinder]
        exact ⟨hs.1, hs.2, hSy⟩
      have hγ_cont : Continuous γ :=
        e.symm.continuous.comp
          ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ (Euc (N - 1))).symm.continuous.comp
            (continuous_id.prodMk continuous_const))
      refine strictMonoOn_of_deriv_pos (convex_Ioo (-r) r)
        ((hheight_sm.continuousOn.mono
          (show W_good ∩ d0_height ⁻¹' Ioi 0 ⊆ W_good from inter_subset_left)).comp
            hγ_cont.continuousOn (hγ_maps.mono_right hW_sub_pos)) fun s hs => ?_
      rw [interior_Ioo] at hs
      have hmem := hW_sub_pos (hγ_maps hs)
      have hd_pos : 0 < d0_height (γ s) := hmem.2
      let L_e0 : ℝ →L[ℝ] Euc N :=
        (ContinuousLinearMap.id ℝ ℝ).smulRight (TauCeti.PDE.e0Vec N hN)
      have hγ_eq : ∀ t : ℝ, γ t = γ 0 + t • TauCeti.PDE.e0Vec N hN := fun t => by
        apply e.injective
        rw [map_add, map_smul, LinearIsometryEquiv.apply_symm_apply,
          LinearIsometryEquiv.apply_symm_apply, TauCeti.PDE.eucSplitIso_e0Vec]
        apply WithLp.ofLp_injective 2
        exact Prod.ext (by simp) (by simp)
      have hγ_fd : HasFDerivAt γ L_e0 s := by
        have h1 : HasFDerivAt (fun t : ℝ => γ 0 + t • TauCeti.PDE.e0Vec N hN) L_e0 s := by
          simpa only [L_e0, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply]
            using (L_e0.hasFDerivAt (x := s)).const_add (γ 0)
        exact h1.congr_of_eventuallyEq (Eventually.of_forall hγ_eq)
      have hh_d := (hheight_sm.contDiffAt (hopen_good.mem_nhds hmem.1)).differentiableAt (by simp)
      have hcomp : HasDerivAt (heightFn ∘ γ) (d0_height (γ s)) s := by
        simpa only [ContinuousLinearMap.comp_apply, L_e0, ContinuousLinearMap.smulRight_apply,
          ContinuousLinearMap.id_apply, one_smul]
          using (hh_d.hasFDerivAt.comp s hγ_fd).hasDerivAt
      change 0 < deriv (heightFn ∘ γ) s
      rw [hcomp.deriv]
      exact hd_pos
  have hmem_W : ∀ y ∈ (W_op : Set (Euc N)), Φ y ∈ (Ω : Set (Euc N)) ↔ 0 < y ⟨0, hN⟩ :=
    fun y hy => by
    have hz_cyl : zMap y ∈ TauCeti.normalCylinder a b := (hW_sub_pos hy).1.2.2.2
    have hΦ_eq : Φ y = x₀ + Q (e.symm (zMap y)) := by simp [Φ, zMap]
    rw [hΦ_eq, hiff_mem (zMap y) hz_cyl, ← sub_pos]
    change 0 < heightFn y ↔ 0 < y ⟨0, hN⟩
    let γ : ℝ → Euc N := fun s => e.symm (WithLp.toLp 2 (s, S_clm y))
    have hγ_y : γ (y ⟨0, hN⟩) = y := by
      apply e.injective
      rw [LinearIsometryEquiv.apply_symm_apply]
      apply WithLp.ofLp_injective 2
      exact Prod.ext (TauCeti.PDE.eucSplitIso_fst hN y).symm (hS_apply y)
    have hγ_0_mem : γ 0 ∈ (W_op : Set (Euc N)) := by
      change e (γ 0) ∈ TauCeti.normalCylinder r r
      rw [LinearIsometryEquiv.apply_symm_apply, TauCeti.mem_normalCylinder]
      exact ⟨neg_lt_zero.2 hr_pos, hr_pos, (TauCeti.mem_normalCylinder.1 hy).2.2⟩
    have hγ0_zero : (γ 0) ⟨0, hN⟩ = 0 := by
      rw [← TauCeti.PDE.eucSplitIso_fst hN (γ 0), LinearIsometryEquiv.apply_symm_apply]; rfl
    have h0_eq : heightFn (γ 0) = 0 := hheight_zero (γ 0) hγ_0_mem hγ0_zero
    have hy0_Ioo : y ⟨0, hN⟩ ∈ Ioo (-r) r := by
      have hm := TauCeti.mem_normalCylinder.1 hy
      rw [TauCeti.PDE.eucSplitIso_fst hN y] at hm
      exact ⟨hm.1, hm.2.1⟩
    have h0_Ioo : (0 : ℝ) ∈ Ioo (-r) r := ⟨neg_lt_zero.2 hr_pos, hr_pos⟩
    have hLHS : 0 < heightFn y ↔ heightFn (γ 0) < heightFn (γ (y ⟨0, hN⟩)) := by
      rw [h0_eq, hγ_y]
    rw [hLHS]
    exact (hheight_strict y hy).lt_iff_lt h0_Ioo hy0_Ioo
  have hfr_W : ∀ y ∈ (W_op : Set (Euc N)),
      Φ y ∈ frontier (Ω : Set (Euc N)) ↔ y ⟨0, hN⟩ = 0 := fun y hy => by
    have hz_cyl : zMap y ∈ TauCeti.normalCylinder a b := (hW_sub_pos hy).1.2.2.2
    have hΦ_eq : Φ y = x₀ + Q (e.symm (zMap y)) := by simp [Φ, zMap]
    rw [hΦ_eq, hiff_fr (zMap y) hz_cyl, eq_comm, ← sub_eq_zero]
    change heightFn y = 0 ↔ y ⟨0, hN⟩ = 0
    let γ : ℝ → Euc N := fun s => e.symm (WithLp.toLp 2 (s, S_clm y))
    have hγ_y : γ (y ⟨0, hN⟩) = y := by
      apply e.injective
      rw [LinearIsometryEquiv.apply_symm_apply]
      apply WithLp.ofLp_injective 2
      exact Prod.ext (TauCeti.PDE.eucSplitIso_fst hN y).symm (hS_apply y)
    have hγ_0_mem : γ 0 ∈ (W_op : Set (Euc N)) := by
      change e (γ 0) ∈ TauCeti.normalCylinder r r
      rw [LinearIsometryEquiv.apply_symm_apply, TauCeti.mem_normalCylinder]
      exact ⟨neg_lt_zero.2 hr_pos, hr_pos, (TauCeti.mem_normalCylinder.1 hy).2.2⟩
    have hγ0_zero : (γ 0) ⟨0, hN⟩ = 0 := by
      rw [← TauCeti.PDE.eucSplitIso_fst hN (γ 0), LinearIsometryEquiv.apply_symm_apply]; rfl
    have h0_eq : heightFn (γ 0) = 0 := hheight_zero (γ 0) hγ_0_mem hγ0_zero
    have hy0_Ioo : y ⟨0, hN⟩ ∈ Ioo (-r) r := by
      have hm := TauCeti.mem_normalCylinder.1 hy
      rw [TauCeti.PDE.eucSplitIso_fst hN y] at hm
      exact ⟨hm.1, hm.2.1⟩
    have h0_Ioo : (0 : ℝ) ∈ Ioo (-r) r := ⟨neg_lt_zero.2 hr_pos, hr_pos⟩
    have hLHS : heightFn y = 0 ↔ heightFn (γ (y ⟨0, hN⟩)) = heightFn (γ 0) := by
      rw [h0_eq, hγ_y]
    rw [hLHS]
    exact (hheight_strict y hy).injOn.eq_iff hy0_Ioo h0_Ioo
  let C : NormalCollarChart hN Ω := {
    x0 := x₀
    hx0 := hx₀
    rNormal := r
    hrNormal := hr_pos
    rTang := r
    hrTang := hr_pos
    W := W_op
    hW := rfl
    U := U_op
    Φ := Φ
    Ψ := P.symm
    hΦ0 := hΦ0
    hΦ_smooth := hΦ_sm_big.mono hW_sub_big
    hΨ_smooth := hΨ_sm1.mono inter_subset_left
    hmaps_Φ := hmaps_W_U
    hmaps_Ψ := hmaps_U_W
    hleft := hleft_W
    hright := hright_U
    hmem := hmem_W
    hfr := hfr_W
    hDΦ_inner := fun y hy hy0 v => hinner_bdy y (hW_sub_big hy) hy0 v }
  let B : NormalCollarBounds C k := {
    L := L
    hL := hL1
    cLower := cLower
    hcLower := hcLower
    cUpper := cUpper
    hΦ_deriv := fun i hi1 hi2 y hy => by
      have hmemI : i ∈ Finset.Icc 1 k := Finset.mem_Icc.2 ⟨hi1, hi2⟩
      have hterm : max (MΦ i) 0 + max (MΨ i) 0 ≤
          ∑ j ∈ Finset.Icc 1 k, (max (MΦ j) 0 + max (MΨ j) 0) :=
        Finset.single_le_sum
          (fun j _ => add_nonneg (le_max_right _ _) (le_max_right _ _)) hmemI
      have hM := hMΦ i y (hW_sub_cl hy)
      have hle : MΦ i ≤ max (MΦ i) 0 + max (MΨ i) 0 :=
        (le_max_left _ _).trans (le_add_of_nonneg_right (le_max_right _ _))
      linarith [hM, hle, hterm]
    hΨ_deriv := fun i hi1 hi2 x hx => by
      have hmemI : i ∈ Finset.Icc 1 k := Finset.mem_Icc.2 ⟨hi1, hi2⟩
      have hterm : max (MΦ i) 0 + max (MΨ i) 0 ≤
          ∑ j ∈ Finset.Icc 1 k, (max (MΦ j) 0 + max (MΨ j) 0) :=
        Finset.single_le_sum
          (fun j _ => add_nonneg (le_max_right _ _) (le_max_right _ _)) hmemI
      have hM := hMΨ i x (hU_sub_cl hx)
      have hle : MΨ i ≤ max (MΦ i) 0 + max (MΨ i) 0 :=
        (le_max_left _ _).trans (le_add_of_nonneg_left (le_max_right _ _))
      linarith [hM, hle, hterm]
    hΦ_det_lower := fun y hy => (hW_sub_pos hy).1.2.1.1.le
    hΦ_det_upper := fun y hy => (hW_sub_pos hy).1.2.1.2.le
    hΨ_det_lower := fun x hx => by
      have h := (hW_sub_pos hx.2).1.2.2.1.1.le
      change cLower ≤ |(fderiv ℝ P.symm (Φ (P.symm x))).det| at h
      rwa [hright1 hx.1] at h
    hΨ_det_upper := fun x hx => by
      have h := (hW_sub_pos hx.2).1.2.2.1.2.le
      change |(fderiv ℝ P.symm (Φ (P.symm x))).det| ≤ cUpper at h
      rwa [hright1 hx.1] at h }
  exact ⟨C, B, rfl, rfl, rfl⟩

end NormalCollar

end PaperLib.Analysis.NonlinearParabolicRegularity
