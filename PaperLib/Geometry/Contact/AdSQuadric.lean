module

public import PaperLib.Geometry.Contact.IndefiniteAlmostContact
public import PaperLib.Geometry.Contact.SplitOctonionQuadric
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Signature

import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Geometry.Manifold.Algebra.SmoothFunctions
import TauCeti.Geometry.Manifold.Immersion.Differential
import TauCeti.Geometry.Manifold.Riemannian.Pullback.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Hom
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorField.Immersion
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Manifold.VectorField.Regularity
import TauCeti.LinearAlgebra.QuadraticForm.Real

/-!
# Strictly Nearly Cosymplectic Structure on the Five-Dimensional Anti-de Sitter Quadric

This module endows the `5`-dimensional split-octonionic anti-de Sitter quadric `AdSQuadric5`
(`H⁵₂ ⊂ Im O_s`) with its induced smooth pseudo-Riemannian metric `adsQuadric5Metric` of constant
signature `(3, 2)` and its split-octonionic indefinite almost contact metric structure
`adsQuadric5AlmostContact` (`ξ_x = e₀ × x`, `η_x(u) = g_x(u, ξ_x)`, `φ_x u = x × u - η_x(u) e₀`).
Via the Koszul and Gauss formulas for the Levi-Civita connection `adsQuadric5LC`, it computes the
ambient directional derivatives of `ξ`, `φ`, and the structural operator `H = nearlyCosymplecticOp`,
proving that `AdSQuadric5` is strictly nearly cosymplectic with `H² u = u - η(u) • ξ` and `H ≠ 0`
at every point.

## Main declarations
- `Manifold.adsQuadric5Metric`, `Manifold.adsQuadric5Metric_signature`,
  `Manifold.adsQuadric5TanProj`: induced smooth anti-de Sitter metric of signature `(3, 2)` and
  orthogonal tangential projection `Fin 7 → ℝ →L[ℝ] T_x H⁵₂`.
- `Manifold.adsQuadric5Reeb`, `Manifold.adsQuadric5Eta`, `Manifold.adsQuadric5Phi`,
  `Manifold.adsQuadric5AlmostContact`: smooth split-octonionic indefinite almost contact metric
  structure `(φ, ξ, η, g)` on `AdSQuadric5`.
- `Manifold.adsQuadric5LC`, `Manifold.adsQuadric5LC_eq_tanProj`,
  `Manifold.mvfderiv_adsQuadric5LC_eq`, `Manifold.mvfderiv_adsQuadric5LC_ξ`,
  `Manifold.mvfderiv_covDerivPhi_adsQuadric5AlmostContact`: Levi-Civita connection, Gauss formula,
  and explicit ambient formulas for `∇⁰_u ξ` and `(∇⁰_u φ) v`.
- `Manifold.isNearlyCosymplectic_adsQuadric5AlmostContact`,
  `Manifold.mvfderiv_nearlyCosymplecticOp_adsQuadric5AlmostContact`,
  `Manifold.nearlyCosymplecticOp_sq_adsQuadric5AlmostContact`,
  `Manifold.nearlyCosymplecticOp_adsQuadric5AlmostContact_ne_zero`,
  `Manifold.isStrictlyNearlyCosymplectic_adsQuadric5AlmostContact`: nearly cosymplectic property,
  ambient formula `dι_x(H_x u) = -e₀ × dι_x u + η_x(u) • x`, horizontal involution
  `H² u = u - η(u) • ξ`, nowhere-vanishing `H ≠ 0`, and strictness.
-/

public section

open Bundle ContinuousLinearMap CovariantDerivative FiberBundle Metric Set TauCeti.Manifold
  VectorField
open scoped ContDiff Manifold Matrix Topology

noncomputable section

namespace Manifold

/-! ### 1. Induced Signature `(3, 2)` Metric and Tangential Projection on `AdSQuadric5` -/

private theorem contMDiff_const_bilin_modelSpace {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (B : E →L[ℝ] E →L[ℝ] ℝ) :
    ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun x : E ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun y : E ↦ TangentSpace 𝓘(ℝ, E) y →L[ℝ] TangentSpace 𝓘(ℝ, E) y →L[ℝ] ℝ) x B) := by
  refine TauCeti.contMDiff_hom_bundle_of_inCoordinates_eq_const
    (F₁ := E) (V := TangentSpace 𝓘(ℝ, E))
    (F₂ := E →L[ℝ] ℝ) (W := fun x : E ↦ TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ)
    (c := fun _ ↦ B) fun a x _ hx₂ ↦ ?_
  ext u v
  simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply,
    TangentBundle.symmL_model_space]
  let L : TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ := B u
  change ((trivializationAt (E →L[ℝ] ℝ)
      (fun y : E ↦ TangentSpace 𝓘(ℝ, E) y →L[ℝ] ℝ) a).continuousLinearMapAt ℝ x L) v = _
  rw [Trivialization.continuousLinearMapAt_apply, Trivialization.coe_linearMapAt_of_mem _ hx₂]
  dsimp only; rw [hom_trivializationAt_apply]
  simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply,
    TangentBundle.symmL_model_space, Trivial.fiberBundle_trivializationAt',
    Trivial.continuousLinearMapAt_trivialization, ContinuousLinearMap.id_apply]
  rfl

private def negSplitOctonionMetric :
    ContMDiffNondegenerateMetric (I := 𝓘(ℝ, Fin 7 → ℝ)) (M := Fin 7 → ℝ) where
  toContMDiffSection :=
    ⟨fun _ ↦ (-splitOctonionBilin).toContinuousBilinearMap, contMDiff_const_bilin_modelSpace _⟩
  symm _ := ⟨fun u v ↦ by
    change -splitOctonionBilin (u : Fin 7 → ℝ) (v : Fin 7 → ℝ) = -splitOctonionBilin v u
    rw [splitOctonionBilin_comm (u : Fin 7 → ℝ) (v : Fin 7 → ℝ)]⟩
  nondegenerate _ := by
    have hc : PseudoEuclidean.IsCausalSignVec (![-1, -1, -1, 1, 1, 1, 1] : Fin 7 → ℝ) := by
      rw [PseudoEuclidean.isCausalSignVec_iff]
      intro m; fin_cases m <;> norm_num
    have heq : -splitOctonionBilin =
        PseudoEuclidean.signedBilinForm (![-1, -1, -1, 1, 1, 1, 1] : Fin 7 → ℝ) := by
      apply LinearMap.ext; intro u; apply LinearMap.ext; intro v
      change -splitOctonionBilin u v =
        PseudoEuclidean.signedBilinForm (![-1, -1, -1, 1, 1, 1, 1] : Fin 7 → ℝ) u v
      rw [splitOctonionBilin_apply, PseudoEuclidean.signedBilinForm_apply, Fin.sum_univ_seven]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.cons_val_four, Matrix.cons_val, Matrix.head_cons,
        Matrix.tail_cons]
      ring
    change ((-splitOctonionBilin).toContinuousBilinearMap).toBilinForm.Nondegenerate
    rw [LinearMap.BilinForm.toBilinForm_toContinuousBilinearMap, heq]
    exact PseudoEuclidean.nondegenerate_signedBilinForm hc

/-- Induced smooth anti-de Sitter metric `g_x(u, v) = -⟨dι_x u, dι_x v⟩_{O_s}` of signature `(3, 2)`
on `AdSQuadric5`. -/
def adsQuadric5Metric :
    ContMDiffNondegenerateMetric (I := adsQuadric5ModelWithCorners) (M := AdSQuadric5) where
  toContMDiffSection :=
    { toFun x :=
        (ContinuousLinearMap.precomp ℝ
          (mfderiv adsQuadric5ModelWithCorners 𝓘(ℝ, Fin 7 → ℝ) adsQuadric5Val x)).comp
          ((negSplitOctonionMetric (adsQuadric5Val x)).comp
            (mfderiv adsQuadric5ModelWithCorners 𝓘(ℝ, Fin 7 → ℝ) adsQuadric5Val x))
      contMDiff_toFun x₀ :=
        Bundle.contMDiffAt_bilinearForm_pullback (n := ∞)
          (negSplitOctonionMetric.contMDiff (adsQuadric5Val x₀))
          (by simpa using contMDiff_adsQuadric5Val.contMDiffAt (x := x₀)) }
  symm x := ⟨fun u v ↦ by
    change -splitOctonionBilin
        (mvfderiv adsQuadric5ModelWithCorners adsQuadric5Val x u)
        (mvfderiv adsQuadric5ModelWithCorners adsQuadric5Val x v) =
      -splitOctonionBilin
        (mvfderiv adsQuadric5ModelWithCorners adsQuadric5Val x v)
        (mvfderiv adsQuadric5ModelWithCorners adsQuadric5Val x u)
    rw [splitOctonionBilin_comm]⟩
  nondegenerate x := by
    have hsep : (((ContinuousLinearMap.precomp ℝ
        (mfderiv adsQuadric5ModelWithCorners 𝓘(ℝ, Fin 7 → ℝ) adsQuadric5Val x)).comp
        ((negSplitOctonionMetric (adsQuadric5Val x)).comp
          (mfderiv adsQuadric5ModelWithCorners 𝓘(ℝ, Fin 7 → ℝ)
            adsQuadric5Val x))).toBilinForm).SeparatingLeft := by
      intro u hu
      let w : Fin 7 → ℝ := mvfderiv adsQuadric5ModelWithCorners adsQuadric5Val x u
      have hw_orth : ∀ z : Fin 7 → ℝ, splitOctonionBilin w z = 0 := fun z ↦ by
        let zTan : Fin 7 → ℝ :=
          z - z 3 • splitOctonionEll - splitOctonionBilin (adsQuadric5Val x) z • adsQuadric5Val x
        have hzTan_mem : zTan ∈ LinearMap.range
            (mvfderiv adsQuadric5ModelWithCorners adsQuadric5Val x).toLinearMap := by
          rw [mem_range_mvfderiv_adsQuadric5Val_iff]
          refine ⟨?_, ?_⟩
          · simp [zTan]
          · simp only [zTan, map_sub, map_smul, smul_eq_mul,
              splitOctonionBilin_comm (adsQuadric5Val x) splitOctonionEll,
              splitOctonionBilin_ell_adsQuadric5Val, mul_zero, sub_zero,
              splitOctonionBilin_adsQuadric5Val_self, mul_one, sub_self]
        obtain ⟨v, hv⟩ := hzTan_mem
        have huv : -splitOctonionBilin w
            (mvfderiv adsQuadric5ModelWithCorners adsQuadric5Val x v) = 0 := hu v
        have hwzTan : splitOctonionBilin w zTan = 0 := by
          have : splitOctonionBilin w (mvfderiv adsQuadric5ModelWithCorners adsQuadric5Val x v) =
              0 := neg_eq_zero.1 huv
          exact hv ▸ this
        have hwe : splitOctonionBilin w splitOctonionEll = 0 := by
          rw [splitOctonionBilin_comm]; exact splitOctonionBilin_ell_mvfderiv_adsQuadric5Val x u
        have hwx : splitOctonionBilin w (adsQuadric5Val x) = 0 := by
          rw [splitOctonionBilin_comm]; exact splitOctonionBilin_adsQuadric5Val_mvfderiv x u
        dsimp only [zTan] at hwzTan
        rw [map_sub, map_sub, map_smul, map_smul, hwe, hwx] at hwzTan
        simpa using hwzTan
      have hw0 : w = 0 := negSplitOctonionMetric.nondegenerate (adsQuadric5Val x) |>.1 w
        fun z ↦ neg_eq_zero.2 (hw_orth z)
      have hinj : Function.Injective (mvfderiv adsQuadric5ModelWithCorners adsQuadric5Val x) :=
        TauCeti.injective_mvfderiv_iff.2 (isImmersion_adsQuadric5Val.mfderiv_injective (by simp) x)
      exact hinj (hw0.trans (map_zero _).symm)
    exact ⟨hsep, fun u hu ↦ hsep u fun v ↦ by
      change -splitOctonionBilin
          (mvfderiv adsQuadric5ModelWithCorners adsQuadric5Val x u)
          (mvfderiv adsQuadric5ModelWithCorners adsQuadric5Val x v) = 0
      rw [splitOctonionBilin_comm]
      exact hu v⟩

@[simp, grind =]
theorem adsQuadric5Metric_apply (x : AdSQuadric5)
    (u v : TangentSpace adsQuadric5ModelWithCorners x) :
    adsQuadric5Metric x u v =
      -splitOctonionBilin
        (mvfderiv adsQuadric5ModelWithCorners adsQuadric5Val x u)
        (mvfderiv adsQuadric5ModelWithCorners adsQuadric5Val x v) := by rfl

/-- `adsQuadric5Metric` has constant signature `(3, 2)` across `AdSQuadric5`. -/
theorem adsQuadric5Metric_signature (x : AdSQuadric5) :
    adsQuadric5Metric.signature x = (3, 2) := by
  have hconn : IsConnected (univ : Set AdSQuadric5) := by
    have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
      ⟨finrank_euclideanSpace_fin⟩
    have : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
      Subtype.connectedSpace <| _root_.isConnected_sphere
        (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) 0 zero_le_one
    have : ConnectedSpace AdSQuadric5 :=
      adsQuadric5Homeomorph.symm.surjective.connectedSpace adsQuadric5Homeomorph.symm.continuous
    exact isConnected_univ
  have hconst := adsQuadric5Metric.isLocallyConstant_signature.apply_eq_of_isPreconnected
    hconn.isPreconnected (mem_univ x) (mem_univ adsQuadric5Basepoint)
  rw [hconst]
  let x₀ := adsQuadric5Basepoint
  let L := (mvfderiv adsQuadric5ModelWithCorners adsQuadric5Val x₀).toLinearMap
  have hinj : Function.Injective L :=
    TauCeti.injective_mvfderiv_iff.2 (isImmersion_adsQuadric5Val.mfderiv_injective (by simp) x₀)
  let emb : (Fin 3 ⊕ Fin 2 → ℝ) →ₗ[ℝ] Fin 7 → ℝ :=
    { toFun p :=
        ![0, p (Sum.inr 0), p (Sum.inr 1), 0, p (Sum.inl 0), p (Sum.inl 1), p (Sum.inl 2)]
      map_add' p q := by ext m; fin_cases m <;> simp
      map_smul' c p := by ext m; fin_cases m <;> simp }
  have hemb_mem (p : Fin 3 ⊕ Fin 2 → ℝ) : emb p ∈ LinearMap.range L := by
    rw [mem_range_mvfderiv_adsQuadric5Val_iff]
    refine ⟨rfl, ?_⟩
    simp [emb, x₀, adsQuadric5Val_basepoint, splitOctonionBilin_apply]
  have hemb_inj : Function.Injective emb := fun p q hpq ↦ by
    ext k; rcases k with i | j
    · fin_cases i
      · exact congrFun hpq 4
      · exact congrFun hpq 5
      · exact congrFun hpq 6
    · fin_cases j
      · exact congrFun hpq 1
      · exact congrFun hpq 2
  let e1 : (Fin 3 ⊕ Fin 2 → ℝ) ≃ₗ[ℝ]
      LinearMap.range (emb.codRestrict (LinearMap.range L) hemb_mem) :=
    LinearEquiv.ofInjective (emb.codRestrict (LinearMap.range L) hemb_mem)
      (fun p q h ↦ hemb_inj (congrArg Subtype.val h))
  have : FiniteDimensional ℝ (LinearMap.range L) :=
    FiniteDimensional.of_injective (LinearMap.range L).subtype Subtype.val_injective
  let eRange : (Fin 3 ⊕ Fin 2 → ℝ) ≃ₗ[ℝ] LinearMap.range L :=
    e1.trans (LinearEquiv.ofTop
      (LinearMap.range (emb.codRestrict (LinearMap.range L) hemb_mem)) (by
        apply Submodule.eq_top_of_finrank_eq
        rw [LinearEquiv.finrank_eq e1.symm, Module.finrank_pi (R := ℝ)]
        have hr : Module.finrank ℝ (LinearMap.range L) = 5 := by
          rw [LinearMap.finrank_range_of_inj hinj]
          exact finrank_adsQuadric5Model
        rw [hr]; simp))
  let eTot : (Fin 3 ⊕ Fin 2 → ℝ) ≃ₗ[ℝ] TangentSpace adsQuadric5ModelWithCorners x₀ :=
    eRange.trans (LinearEquiv.ofInjective L hinj).symm
  have heq : QuadraticMap.Equivalent (QuadraticForm.realSignatureForm 3 2)
      (adsQuadric5Metric x₀).toBilinForm.toQuadraticMap := by
    refine ⟨{ toLinearEquiv := eTot, map_app' := fun p ↦ ?_ }⟩
    have hLp : L (eTot p) = emb p := by
      have hsub : ((LinearEquiv.ofInjective L hinj)
          ((LinearEquiv.ofInjective L hinj).symm (eRange p))).1 = (eRange p).1 := by
        rw [LinearEquiv.apply_symm_apply]
      exact hsub
    change -splitOctonionBilin (L (eTot p)) (L (eTot p)) = QuadraticForm.realSignatureForm 3 2 p
    rw [hLp]
    simp only [emb, LinearMap.coe_mk, AddHom.coe_mk, splitOctonionBilin_apply,
      QuadraticForm.realSignatureForm_apply, Fin.sum_univ_three, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.cons_val_four, Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons]
    ring
  exact Prod.ext
    (by rw [ContMDiffNondegenerateMetric.signature_fst, ← heq.sigPos_eq,
          QuadraticForm.sigPos_realSignatureForm])
    (by rw [ContMDiffNondegenerateMetric.signature_snd, ← heq.sigNeg_eq,
          QuadraticForm.sigNeg_realSignatureForm])

/-- Tangential projection `Fin 7 → ℝ →L[ℝ] TangentSpace _ x` onto `T_x H⁵₂ = {e₀, x}⊥`. -/
def adsQuadric5TanProj (x : AdSQuadric5) :
    (Fin 7 → ℝ) →L[ℝ] TangentSpace adsQuadric5ModelWithCorners x :=
  let L : TangentSpace adsQuadric5ModelWithCorners x →ₗ[ℝ] Fin 7 → ℝ :=
    (mvfderiv adsQuadric5ModelWithCorners adsQuadric5Val x).toLinearMap
  let hinj : Function.Injective L :=
    TauCeti.injective_mvfderiv_iff.2 (isImmersion_adsQuadric5Val.mfderiv_injective (by simp) x)
  let P : (Fin 7 → ℝ) →ₗ[ℝ] Fin 7 → ℝ :=
    LinearMap.id -
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 7 ↦ ℝ) 3).toLinearMap.smulRight
        splitOctonionEll -
      (splitOctonionBilin (adsQuadric5Val x)).smulRight (adsQuadric5Val x)
  have hP : ∀ w, P w ∈ LinearMap.range L := fun w ↦ by
    rw [mem_range_mvfderiv_adsQuadric5Val_iff]
    refine ⟨?_, ?_⟩
    · simp [P]
    · simp only [P, LinearMap.sub_apply, LinearMap.id_apply,
        LinearMap.smulRight_apply, ContinuousLinearMap.coe_coe, ContinuousLinearMap.proj_apply,
        map_sub, map_smul, smul_eq_mul,
        splitOctonionBilin_comm (adsQuadric5Val x) splitOctonionEll,
        splitOctonionBilin_ell_adsQuadric5Val, mul_zero, sub_zero,
        splitOctonionBilin_adsQuadric5Val_self, mul_one, sub_self]
  have : FiniteDimensional ℝ (TangentSpace adsQuadric5ModelWithCorners x) :=
    inferInstanceAs (FiniteDimensional ℝ AdSQuadric5Model)
  ((LinearEquiv.ofInjective L hinj).symm.toLinearMap.comp
    (P.codRestrict (LinearMap.range L) hP)).toContinuousLinearMap

/-- Ambient formula for `mvfderiv _ adsQuadric5Val x (adsQuadric5TanProj x w)`:
`w - w 3 • e₀ - ⟨x, w⟩_{O_s} • x`. -/
@[grind =]
theorem mvfderiv_adsQuadric5TanProj (x : AdSQuadric5) (w : Fin 7 → ℝ) :
    mvfderiv adsQuadric5ModelWithCorners adsQuadric5Val x (adsQuadric5TanProj x w) =
      w - w 3 • splitOctonionEll -
        splitOctonionBilin (adsQuadric5Val x) w • adsQuadric5Val x := by
  let L := (mvfderiv adsQuadric5ModelWithCorners adsQuadric5Val x).toLinearMap
  have hinj : Function.Injective L :=
    TauCeti.injective_mvfderiv_iff.2 (isImmersion_adsQuadric5Val.mfderiv_injective (by simp) x)
  let e := LinearEquiv.ofInjective L hinj
  change (e (e.symm _)).1 = _
  rw [LinearEquiv.apply_symm_apply]
  rfl

@[grind =]
theorem adsQuadric5TanProj_mvfderiv (x : AdSQuadric5)
    (u : TangentSpace adsQuadric5ModelWithCorners x) :
    adsQuadric5TanProj x (mvfderiv adsQuadric5ModelWithCorners adsQuadric5Val x u) = u := by
  have hinj : Function.Injective (mvfderiv adsQuadric5ModelWithCorners adsQuadric5Val x) :=
    TauCeti.injective_mvfderiv_iff.2 (isImmersion_adsQuadric5Val.mfderiv_injective (by simp) x)
  apply hinj
  rw [mvfderiv_adsQuadric5TanProj, mvfderiv_adsQuadric5Val_three,
    splitOctonionBilin_adsQuadric5Val_mvfderiv, zero_smul, zero_smul, sub_zero, sub_zero]

private theorem contMDiff_adsQuadric5TanProj_apply {W : AdSQuadric5 → (Fin 7 → ℝ)}
    (hW : ContMDiff adsQuadric5ModelWithCorners 𝓘(ℝ, Fin 7 → ℝ) ∞ W) :
    ContMDiff adsQuadric5ModelWithCorners adsQuadric5ModelWithCorners.tangent ∞
      (T% (fun x ↦ adsQuadric5TanProj x (W x))) := by
  have : CompleteSpace AdSQuadric5Model := FiniteDimensional.completeSpace ℝ AdSQuadric5Model
  intro x₀
  have hleft :
      (mfderiv adsQuadric5ModelWithCorners 𝓘(ℝ, Fin 7 → ℝ) adsQuadric5Val x₀).HasLeftInverse :=
    ContinuousLinearMap.HasLeftInverse.of_injective_of_finiteDimensional
      (isImmersion_adsQuadric5Val.mfderiv_injective (by simp) x₀)
  refine ContMDiffAt.vectorField_of_mfderiv (f := adsQuadric5Val) (n := ∞) (m := ∞)
    contMDiff_adsQuadric5Val.contMDiffAt (by simp) hleft ?_
  let F : AdSQuadric5 → (Fin 7 → ℝ) := fun x ↦
    W x - (W x 3) • splitOctonionEll -
      splitOctonionBilin (adsQuadric5Val x) (W x) • adsQuadric5Val x
  have hF : ContMDiff adsQuadric5ModelWithCorners 𝓘(ℝ, Fin 7 → ℝ) ∞ F := by
    let p3 := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 7 ↦ ℝ) 3
    have hw3 : ContMDiff adsQuadric5ModelWithCorners 𝓘(ℝ, ℝ) ∞ (fun x ↦ W x 3) :=
      p3.contDiff.contMDiff.comp hW
    have hbil : ContMDiff adsQuadric5ModelWithCorners 𝓘(ℝ, ℝ) ∞
        (fun x ↦ splitOctonionBilin (adsQuadric5Val x) (W x)) := by
      have hcb : ContDiff ℝ ∞
          (fun q : (Fin 7 → ℝ) × (Fin 7 → ℝ) ↦
            splitOctonionBilin.toContinuousBilinearMap q.1 q.2) :=
        splitOctonionBilin.toContinuousBilinearMap.isBoundedBilinearMap.contDiff
      have hpr : ContMDiff adsQuadric5ModelWithCorners 𝓘(ℝ, (Fin 7 → ℝ) × (Fin 7 → ℝ)) ∞
          (fun x ↦ (adsQuadric5Val x, W x)) :=
        contMDiff_adsQuadric5Val.prodMk_space hW
      exact hcb.contMDiff.comp hpr
    exact (hW.sub (hw3.smul contMDiff_const)).sub (hbil.smul contMDiff_adsQuadric5Val)
  have heq : (fun x ↦ (⟨adsQuadric5Val x,
        mfderiv adsQuadric5ModelWithCorners 𝓘(ℝ, Fin 7 → ℝ) adsQuadric5Val x
          (adsQuadric5TanProj x (W x))⟩ : TangentBundle 𝓘(ℝ, Fin 7 → ℝ) (Fin 7 → ℝ))) =
      fun x ↦ ⟨adsQuadric5Val x, F x⟩ := by
    funext x
    apply congrArg (fun v : TangentSpace 𝓘(ℝ, Fin 7 → ℝ) (adsQuadric5Val x) ↦
      (⟨adsQuadric5Val x, v⟩ : TangentBundle 𝓘(ℝ, Fin 7 → ℝ) (Fin 7 → ℝ)))
    rw [← mvfderiv_apply_eq_mfderiv_apply, mvfderiv_adsQuadric5TanProj]
  rw [heq, contMDiffAt_totalSpace_iff]
  simpa [Trivial.fiberBundle_trivializationAt'] using
    ⟨contMDiff_adsQuadric5Val x₀, hF x₀⟩

/-! ### 2. Split-Octonionic Indefinite Almost Contact Metric Structure on `AdSQuadric5` -/

private theorem adsQuadric5_xi_mem (x : AdSQuadric5) :
    splitOctonionCross splitOctonionEll (adsQuadric5Val x) 3 = 0 ∧
      splitOctonionBilin (adsQuadric5Val x)
        (splitOctonionCross splitOctonionEll (adsQuadric5Val x)) = 0 := by
  refine ⟨splitOctonionCross_ell_three (adsQuadric5Val x), ?_⟩
  rw [splitOctonionCross_anticomm splitOctonionEll (adsQuadric5Val x), map_neg,
    splitOctonionBilin_comm (adsQuadric5Val x), splitOctonionBilin_cross_self_right, neg_zero]

/-- Reeb vector field `ξ_x = e₀ × x` on `AdSQuadric5`. -/
def adsQuadric5Reeb (x : AdSQuadric5) : TangentSpace adsQuadric5ModelWithCorners x :=
  adsQuadric5TanProj x (splitOctonionCross splitOctonionEll (adsQuadric5Val x))

theorem adsQuadric5Reeb_def (x : AdSQuadric5) :
    adsQuadric5Reeb x =
      adsQuadric5TanProj x (splitOctonionCross splitOctonionEll (adsQuadric5Val x)) := by rfl

@[grind =]
theorem mvfderiv_adsQuadric5Reeb (x : AdSQuadric5) :
    mvfderiv adsQuadric5ModelWithCorners adsQuadric5Val x (adsQuadric5Reeb x) =
      splitOctonionCross splitOctonionEll (adsQuadric5Val x) := by
  obtain ⟨h3, hx⟩ := adsQuadric5_xi_mem x
  rw [adsQuadric5Reeb_def, mvfderiv_adsQuadric5TanProj, h3, hx, zero_smul, zero_smul, sub_zero,
    sub_zero]

/-- Reeb `1`-form `η_x(u) = -⟨dι_x u, e₀ × x⟩_{O_s} = g_x(u, ξ_x)` on `AdSQuadric5`. -/
def adsQuadric5Eta (x : AdSQuadric5) :
    TangentSpace adsQuadric5ModelWithCorners x →ₗ[ℝ] ℝ where
  toFun u := adsQuadric5Metric x u (adsQuadric5Reeb x)
  map_add' u v := by simp
  map_smul' c u := by simp

@[simp, grind =]
theorem adsQuadric5Eta_apply (x : AdSQuadric5)
    (u : TangentSpace adsQuadric5ModelWithCorners x) :
    adsQuadric5Eta x u =
      -splitOctonionBilin (mvfderiv adsQuadric5ModelWithCorners adsQuadric5Val x u)
        (splitOctonionCross splitOctonionEll (adsQuadric5Val x)) := by
  change adsQuadric5Metric x u (adsQuadric5Reeb x) = _
  rw [adsQuadric5Metric_apply, mvfderiv_adsQuadric5Reeb]

private theorem adsQuadric5_cross_ell (x : AdSQuadric5)
    (u : TangentSpace adsQuadric5ModelWithCorners x) :
    splitOctonionBilin (splitOctonionCross (adsQuadric5Val x)
        (mvfderiv adsQuadric5ModelWithCorners adsQuadric5Val x u)) splitOctonionEll =
      -adsQuadric5Eta x u := by
  let u' := mvfderiv adsQuadric5ModelWithCorners adsQuadric5Val x u
  calc splitOctonionBilin (splitOctonionCross (adsQuadric5Val x) u') splitOctonionEll
      = -splitOctonionBilin (splitOctonionCross u' (adsQuadric5Val x)) splitOctonionEll := by
          rw [splitOctonionCross_anticomm (adsQuadric5Val x) u', LinearMap.map_neg,
            LinearMap.neg_apply]
    _ = -splitOctonionBilin u' (splitOctonionCross (adsQuadric5Val x) splitOctonionEll) := by
          rw [splitOctonionBilin_cross_left]
    _ = splitOctonionBilin u' (splitOctonionCross splitOctonionEll (adsQuadric5Val x)) := by
          rw [splitOctonionCross_anticomm (adsQuadric5Val x) splitOctonionEll, map_neg, neg_neg]
    _ = -adsQuadric5Eta x u := by rw [adsQuadric5Eta_apply, neg_neg]

private theorem adsQuadric5_phi_mem (x : AdSQuadric5)
    (u : TangentSpace adsQuadric5ModelWithCorners x) :
    let u' := mvfderiv adsQuadric5ModelWithCorners adsQuadric5Val x u
    let w := splitOctonionCross (adsQuadric5Val x) u' - adsQuadric5Eta x u • splitOctonionEll
    w 3 = 0 ∧ splitOctonionBilin (adsQuadric5Val x) w = 0 := by
  intro u' w
  have hw3 : w 3 = 0 := by
    have h := splitOctonionBilin_ell_right w
    have hbil : splitOctonionBilin w splitOctonionEll = 0 := by
      dsimp only [w]
      rw [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
        adsQuadric5_cross_ell x u, splitOctonionBilin_ell_self]
      ring
    linarith
  refine ⟨hw3, ?_⟩
  dsimp only [w]
  rw [map_sub, map_smul, splitOctonionBilin_comm (adsQuadric5Val x),
    splitOctonionBilin_cross_self_right,
    splitOctonionBilin_comm (adsQuadric5Val x) splitOctonionEll,
    splitOctonionBilin_ell_adsQuadric5Val, smul_zero, sub_zero]

/-- Structure endomorphism `φ_x u = x × dι_x u - η_x(u) e₀` on `AdSQuadric5`. -/
def adsQuadric5Phi (x : AdSQuadric5) :
    TangentSpace adsQuadric5ModelWithCorners x →ₗ[ℝ]
      TangentSpace adsQuadric5ModelWithCorners x where
  toFun u :=
    adsQuadric5TanProj x
      (splitOctonionCross (adsQuadric5Val x)
        (mvfderiv adsQuadric5ModelWithCorners adsQuadric5Val x u) -
        adsQuadric5Eta x u • splitOctonionEll)
  map_add' u v := by
    rw [← (adsQuadric5TanProj x).map_add]
    congr 1
    simp only [map_add, add_smul]
    abel
  map_smul' c u := by
    simp only [RingHom.id_apply]
    rw [← (adsQuadric5TanProj x).map_smul]
    congr 1
    simp only [map_smul, smul_sub, smul_eq_mul, mul_smul]

@[grind =]
theorem mvfderiv_adsQuadric5Phi (x : AdSQuadric5)
    (u : TangentSpace adsQuadric5ModelWithCorners x) :
    mvfderiv adsQuadric5ModelWithCorners adsQuadric5Val x (adsQuadric5Phi x u) =
      splitOctonionCross (adsQuadric5Val x)
        (mvfderiv adsQuadric5ModelWithCorners adsQuadric5Val x u) -
        adsQuadric5Eta x u • splitOctonionEll := by
  obtain ⟨h3, hx⟩ := adsQuadric5_phi_mem x u
  change mvfderiv adsQuadric5ModelWithCorners adsQuadric5Val x (adsQuadric5TanProj x _) = _
  rw [mvfderiv_adsQuadric5TanProj, h3, hx, zero_smul, zero_smul, sub_zero, sub_zero]

/-- Strictly nearly cosymplectic indefinite almost contact metric structure on the anti-de Sitter
quadric `AdSQuadric5` (`H⁵₂ ⊂ Im O_s`) of signature `(3, 2)`. -/
def adsQuadric5AlmostContact :
    IndefiniteAlmostContactMetric adsQuadric5ModelWithCorners AdSQuadric5 adsQuadric5Metric where
  toAlmostContact x :=
    { φ := adsQuadric5Phi x
      ξ := adsQuadric5Reeb x
      η := adsQuadric5Eta x
      η_ξ := by
        rw [adsQuadric5Eta_apply, mvfderiv_adsQuadric5Reeb, splitOctonionBilin_cross_cross_self,
          splitOctonionBilin_ell_self, splitOctonionBilin_adsQuadric5Val_self,
          splitOctonionBilin_ell_adsQuadric5Val]
        norm_num
      φ_apply_φ := fun u ↦ by
        have hinj : Function.Injective (mvfderiv adsQuadric5ModelWithCorners adsQuadric5Val x) :=
          TauCeti.injective_mvfderiv_iff.2
            (isImmersion_adsQuadric5Val.mfderiv_injective (by simp) x)
        apply hinj
        let u' := mvfderiv adsQuadric5ModelWithCorners adsQuadric5Val x u
        have hηφ : adsQuadric5Eta x (adsQuadric5Phi x u) = 0 := by
          rw [adsQuadric5Eta_apply, mvfderiv_adsQuadric5Phi, map_sub, map_smul,
            LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
            splitOctonionBilin_comm splitOctonionEll, splitOctonionBilin_cross_self_right,
            mul_zero, sub_zero]
          have h1 : splitOctonionBilin (splitOctonionCross (adsQuadric5Val x) u')
              (splitOctonionCross splitOctonionEll (adsQuadric5Val x)) = 0 := by
            rw [splitOctonionCross_anticomm splitOctonionEll (adsQuadric5Val x), map_neg,
              splitOctonionBilin_cross_cross,
              splitOctonionBilin_adsQuadric5Val_self,
              splitOctonionBilin_comm u' splitOctonionEll,
              splitOctonionBilin_ell_mvfderiv_adsQuadric5Val,
              splitOctonionBilin_adsQuadric5Val_mvfderiv]
            ring
          rw [h1, neg_zero]
        rw [mvfderiv_adsQuadric5Phi, hηφ, zero_smul, sub_zero, mvfderiv_adsQuadric5Phi,
          map_sub, map_smul, splitOctonionCross_cross_self_left,
          splitOctonionBilin_adsQuadric5Val_self, splitOctonionBilin_adsQuadric5Val_mvfderiv,
          zero_smul, add_zero, neg_one_smul,
          splitOctonionCross_anticomm (adsQuadric5Val x) splitOctonionEll, smul_neg,
          sub_neg_eq_add, map_add, map_neg, map_smul, mvfderiv_adsQuadric5Reeb] }
  contMDiff_ξ := by
    refine contMDiff_adsQuadric5TanProj_apply ?_
    exact (splitOctonionCross splitOctonionEll).toContinuousLinearMap.contDiff.contMDiff.comp
      contMDiff_adsQuadric5Val
  contMDiff_φ_apply X hX := by
    have hX_amb : ContMDiff adsQuadric5ModelWithCorners 𝓘(ℝ, Fin 7 → ℝ) ∞
        (fun x ↦ mvfderiv adsQuadric5ModelWithCorners adsQuadric5Val x (X x)) :=
      (contMDiff_adsQuadric5Val.contMDiff_mvfderiv_apply (m := ∞) (by simp)).comp hX
    have hηX : ContMDiff adsQuadric5ModelWithCorners 𝓘(ℝ, ℝ) ∞
        (fun x ↦ adsQuadric5Eta x (X x)) := by
      have hreeb : ContMDiff adsQuadric5ModelWithCorners 𝓘(ℝ, Fin 7 → ℝ) ∞
          (fun x ↦ splitOctonionCross splitOctonionEll (adsQuadric5Val x)) :=
        (splitOctonionCross splitOctonionEll).toContinuousLinearMap.contDiff.contMDiff.comp
          contMDiff_adsQuadric5Val
      have heq : (fun x ↦ adsQuadric5Eta x (X x)) =
          fun x ↦ -splitOctonionBilin
            (mvfderiv adsQuadric5ModelWithCorners adsQuadric5Val x (X x))
            (splitOctonionCross splitOctonionEll (adsQuadric5Val x)) :=
        funext fun x ↦ adsQuadric5Eta_apply x (X x)
      rw [heq]
      exact
        (splitOctonionBilin.toContinuousBilinearMap.isBoundedBilinearMap.contDiff.contMDiff.comp
          (hX_amb.prodMk_space hreeb)).neg
    refine contMDiff_adsQuadric5TanProj_apply ?_
    exact (splitOctonionCross.toContinuousBilinearMap.isBoundedBilinearMap.contDiff.contMDiff.comp
      (contMDiff_adsQuadric5Val.prodMk_space hX_amb)).sub (hηX.smul contMDiff_const)
  metric_φ_φ x u v := by
    let u' := mvfderiv adsQuadric5ModelWithCorners adsQuadric5Val x u
    let v' := mvfderiv adsQuadric5ModelWithCorners adsQuadric5Val x v
    change adsQuadric5Metric x (adsQuadric5Phi x u) (adsQuadric5Phi x v) =
      adsQuadric5Metric x u v - adsQuadric5Eta x u * adsQuadric5Eta x v
    rw [adsQuadric5Metric_apply, adsQuadric5Metric_apply, mvfderiv_adsQuadric5Phi,
      mvfderiv_adsQuadric5Phi]
    have hu_ell := adsQuadric5_cross_ell x u
    have hv_ell : splitOctonionBilin splitOctonionEll (splitOctonionCross (adsQuadric5Val x) v') =
        -adsQuadric5Eta x v := by
      rw [splitOctonionBilin_comm]; exact adsQuadric5_cross_ell x v
    have hcross : splitOctonionBilin (splitOctonionCross (adsQuadric5Val x) u')
        (splitOctonionCross (adsQuadric5Val x) v') = splitOctonionBilin u' v' := by
      rw [splitOctonionBilin_cross_cross, splitOctonionBilin_adsQuadric5Val_self,
        splitOctonionBilin_adsQuadric5Val_mvfderiv]
      ring
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
      splitOctonionBilin_ell_self]
    dsimp only [u', v'] at hu_ell hv_ell hcross
    rw [hcross, hu_ell, hv_ell]
    ring

@[simp, grind =]
theorem adsQuadric5AlmostContact_φ (x : AdSQuadric5) :
    adsQuadric5AlmostContact.φ x = adsQuadric5Phi x := by
  rw [IndefiniteAlmostContactMetric.φ_def]; rfl

@[simp, grind =]
theorem adsQuadric5AlmostContact_ξ (x : AdSQuadric5) :
    adsQuadric5AlmostContact.ξ x = adsQuadric5Reeb x := by
  rw [IndefiniteAlmostContactMetric.ξ_def]; rfl

@[simp, grind =]
theorem adsQuadric5AlmostContact_η (x : AdSQuadric5) :
    adsQuadric5AlmostContact.η x = adsQuadric5Eta x := by
  rw [IndefiniteAlmostContactMetric.η_def]; rfl

/-! ### 3. Levi-Civita Connection, Gauss Formula, and Strictly Nearly Cosymplectic Structure -/

/-- Smooth Levi-Civita connection of `adsQuadric5Metric` on `AdSQuadric5`. -/
def adsQuadric5LC :
    CovariantDerivative adsQuadric5ModelWithCorners AdSQuadric5Model
      (fun x : AdSQuadric5 ↦ TangentSpace adsQuadric5ModelWithCorners x) :=
  have : FiniteDimensional ℝ AdSQuadric5Model := inferInstance
  adsQuadric5Metric.leviCivitaConnection

theorem adsQuadric5LC_def :
    adsQuadric5LC =
      have : FiniteDimensional ℝ AdSQuadric5Model := inferInstance
      adsQuadric5Metric.leviCivitaConnection := by rfl

/-- Smoothness (`C^∞`) of the Levi-Civita connection `adsQuadric5LC`. -/
instance instContMDiffCovariantDerivativeAdsQuadric5LC :
    ContMDiffCovariantDerivative adsQuadric5LC ∞ := by
  have : FiniteDimensional ℝ AdSQuadric5Model := inferInstance
  have : CompleteSpace AdSQuadric5Model := FiniteDimensional.completeSpace ℝ AdSQuadric5Model
  exact adsQuadric5Metric.isLeviCivitaConnection_leviCivitaConnection.contMDiffCovariantDerivative
    le_rfl

/-- `adsQuadric5LC` is the Levi-Civita connection of `adsQuadric5Metric`. -/
theorem isLeviCivitaConnection_adsQuadric5LC :
    adsQuadric5Metric.IsLeviCivitaConnection adsQuadric5LC :=
  adsQuadric5Metric.isLeviCivitaConnection_leviCivitaConnection

/-- **Gauss formula on `AdSQuadric5`**: for differentiable vector fields `Y` and tangent vectors
`u`, `∇⁰_u Y x` is the tangential projection `adsQuadric5TanProj x` of the ambient directional
derivative `mvfderiv _ (fun y ↦ dι_y (Y y)) x u`. -/
theorem adsQuadric5LC_eq_tanProj {x : AdSQuadric5}
    {Y : Π y : AdSQuadric5, TangentSpace adsQuadric5ModelWithCorners y}
    (hY : MDifferentiableAt adsQuadric5ModelWithCorners adsQuadric5ModelWithCorners.tangent
      (T% Y) x)
    (u : TangentSpace adsQuadric5ModelWithCorners x) :
    adsQuadric5LC Y x u =
      adsQuadric5TanProj x
        (mvfderiv adsQuadric5ModelWithCorners
          (fun y ↦ mvfderiv adsQuadric5ModelWithCorners adsQuadric5Val y (Y y)) x u) := by
  have : CompleteSpace AdSQuadric5Model := FiniteDimensional.completeSpace ℝ AdSQuadric5Model
  have : IsManifold adsQuadric5ModelWithCorners (minSmoothness ℝ 2) AdSQuadric5 :=
    IsManifold.of_le (n := ∞) (by simp [minSmoothness_of_isRCLikeNormedField])
  apply adsQuadric5Metric.injective_apply_mdifferentiableAt_vectorField x
  ext Z hZ
  let X := extend AdSQuadric5Model u
  have hX : MDifferentiableAt adsQuadric5ModelWithCorners adsQuadric5ModelWithCorners.tangent
      (T% X) x := mdifferentiableAt_extend adsQuadric5ModelWithCorners AdSQuadric5Model u
  have hXu : X x = u := by simp [X]
  have hk := isLeviCivitaConnection_adsQuadric5LC.two_apply_eq_koszul hX hY hZ
  rw [hXu] at hk
  have hn : minSmoothness ℝ 2 ≤ (∞ : ℕ∞ω) := by simp [minSmoothness_of_isRCLikeNormedField]
  let B := (-splitOctonionBilin).toContinuousBilinearMap
  have hdiff_pair {U V W : Π y : AdSQuadric5, TangentSpace adsQuadric5ModelWithCorners y}
      (hV : MDifferentiableAt adsQuadric5ModelWithCorners adsQuadric5ModelWithCorners.tangent
        (T% V) x)
      (hW : MDifferentiableAt adsQuadric5ModelWithCorners adsQuadric5ModelWithCorners.tangent
        (T% W) x) :
      mvfderiv adsQuadric5ModelWithCorners (fun y ↦ adsQuadric5Metric y (V y) (W y)) x (U x) =
        -splitOctonionBilin
          (mvfderiv adsQuadric5ModelWithCorners
            (fun y ↦ mvfderiv adsQuadric5ModelWithCorners adsQuadric5Val y (V y)) x (U x))
          (mvfderiv adsQuadric5ModelWithCorners adsQuadric5Val x (W x)) -
        splitOctonionBilin
          (mvfderiv adsQuadric5ModelWithCorners adsQuadric5Val x (V x))
          (mvfderiv adsQuadric5ModelWithCorners
            (fun y ↦ mvfderiv adsQuadric5ModelWithCorners adsQuadric5Val y (W y)) x (U x)) := by
    have hdV := TauCeti.mdifferentiableAt_mvfderiv_apply (contMDiff_adsQuadric5Val x) (by simp) hV
    have hdW := TauCeti.mdifferentiableAt_mvfderiv_apply (contMDiff_adsQuadric5Val x) (by simp) hW
    let Fv := fun y ↦ mvfderiv adsQuadric5ModelWithCorners adsQuadric5Val y (V y)
    let Fw := fun y ↦ mvfderiv adsQuadric5ModelWithCorners adsQuadric5Val y (W y)
    have hprod := hdV.prodMk_space hdW
    have hdB := B.isBoundedBilinearMap.hasFDerivAt (Fv x, Fw x)
    have hchain := TauCeti.mvfderiv_comp_apply_of_differentiableAt
      (g := fun y ↦ (Fv y, Fw y)) (φ := fun q : (Fin 7 → ℝ) × (Fin 7 → ℝ) ↦ B q.1 q.2)
      hdB.differentiableAt hprod (U x)
    have hfun : (fun y ↦ adsQuadric5Metric y (V y) (W y)) =
        (fun q : (Fin 7 → ℝ) × (Fin 7 → ℝ) ↦ B q.1 q.2) ∘ fun y ↦ (Fv y, Fw y) := rfl
    have hfst :=
      (ContinuousLinearMap.fst ℝ (Fin 7 → ℝ) (Fin 7 → ℝ)).mvfderiv_comp_apply hprod (U x)
    have hsnd :=
      (ContinuousLinearMap.snd ℝ (Fin 7 → ℝ) (Fin 7 → ℝ)).mvfderiv_comp_apply hprod (U x)
    have hpair_eq : mvfderiv adsQuadric5ModelWithCorners (fun y ↦ (Fv y, Fw y)) x (U x) =
        (mvfderiv adsQuadric5ModelWithCorners Fv x (U x),
          mvfderiv adsQuadric5ModelWithCorners Fw x (U x)) :=
      Prod.ext hfst.symm hsnd.symm
    rw [hfun, hchain, hdB.fderiv, hpair_eq]
    simp only [IsBoundedBilinearMap.deriv_apply]
    change -splitOctonionBilin (Fv x) (mvfderiv adsQuadric5ModelWithCorners Fw x (U x)) +
        -splitOctonionBilin (mvfderiv adsQuadric5ModelWithCorners Fv x (U x)) (Fw x) = _
    ring
  have hbrack {U V W : Π y : AdSQuadric5, TangentSpace adsQuadric5ModelWithCorners y}
      (hU : MDifferentiableAt adsQuadric5ModelWithCorners adsQuadric5ModelWithCorners.tangent
        (T% U) x)
      (hV : MDifferentiableAt adsQuadric5ModelWithCorners adsQuadric5ModelWithCorners.tangent
        (T% V) x) :
      adsQuadric5Metric x (mlieBracket adsQuadric5ModelWithCorners U V x) (W x) =
        -splitOctonionBilin
          (mvfderiv adsQuadric5ModelWithCorners
            (fun y ↦ mvfderiv adsQuadric5ModelWithCorners adsQuadric5Val y (V y)) x (U x))
          (mvfderiv adsQuadric5ModelWithCorners adsQuadric5Val x (W x)) +
        splitOctonionBilin
          (mvfderiv adsQuadric5ModelWithCorners
            (fun y ↦ mvfderiv adsQuadric5ModelWithCorners adsQuadric5Val y (U y)) x (V x))
          (mvfderiv adsQuadric5ModelWithCorners adsQuadric5Val x (W x)) := by
    rw [adsQuadric5Metric_apply,
      mvfderiv_mlieBracket (contMDiff_adsQuadric5Val x) hn hU hV, LinearMap.map_sub,
      LinearMap.sub_apply]
    ring
  rw [ContMDiffNondegenerateMetric.koszul_apply,
    hdiff_pair hY hZ, hdiff_pair hZ hX, hdiff_pair hX hY,
    hbrack hX hY, hbrack hX hZ, hbrack hY hZ] at hk
  rw [hXu] at hk
  have htan : adsQuadric5Metric x
      (adsQuadric5TanProj x
        (mvfderiv adsQuadric5ModelWithCorners
          (fun y ↦ mvfderiv adsQuadric5ModelWithCorners adsQuadric5Val y (Y y)) x u)) (Z x) =
      -splitOctonionBilin
        (mvfderiv adsQuadric5ModelWithCorners
          (fun y ↦ mvfderiv adsQuadric5ModelWithCorners adsQuadric5Val y (Y y)) x u)
        (mvfderiv adsQuadric5ModelWithCorners adsQuadric5Val x (Z x)) := by
    rw [adsQuadric5Metric_apply, mvfderiv_adsQuadric5TanProj]
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
      splitOctonionBilin_ell_mvfderiv_adsQuadric5Val,
      splitOctonionBilin_adsQuadric5Val_mvfderiv, mul_zero, sub_zero]
  dsimp only
  rw [htan]
  simp only [splitOctonionBilin_comm (mvfderiv adsQuadric5ModelWithCorners adsQuadric5Val x _)
    (mvfderiv adsQuadric5ModelWithCorners (fun y ↦ _) x _)] at hk
  linarith

/-- Ambient Gauss decomposition `D_u Y = dι_x(∇⁰_u Y) + g_x(u, Y_x) • x` on `AdSQuadric5`. -/
theorem mvfderiv_adsQuadric5LC_eq {x : AdSQuadric5}
    {Y : Π y : AdSQuadric5, TangentSpace adsQuadric5ModelWithCorners y}
    (hY : MDifferentiableAt adsQuadric5ModelWithCorners adsQuadric5ModelWithCorners.tangent
      (T% Y) x)
    (u : TangentSpace adsQuadric5ModelWithCorners x) :
    mvfderiv adsQuadric5ModelWithCorners adsQuadric5Val x (adsQuadric5LC Y x u) =
      mvfderiv adsQuadric5ModelWithCorners
        (fun y ↦ mvfderiv adsQuadric5ModelWithCorners adsQuadric5Val y (Y y)) x u -
      adsQuadric5Metric x u (Y x) • adsQuadric5Val x := by
  have : IsManifold adsQuadric5ModelWithCorners (minSmoothness ℝ 2) AdSQuadric5 :=
    IsManifold.of_le (n := ∞) (by simp [minSmoothness_of_isRCLikeNormedField])
  let FY := fun y ↦ mvfderiv adsQuadric5ModelWithCorners adsQuadric5Val y (Y y)
  let DY := mvfderiv adsQuadric5ModelWithCorners FY x u
  have hDY3 : DY 3 = 0 := by
    let p3 := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 7 ↦ ℝ) 3
    have hc : (fun y ↦ p3 (FY y)) =
        fun _ ↦ (0 : ℝ) := funext fun y ↦ mvfderiv_adsQuadric5Val_three y (Y y)
    have hdY := TauCeti.mdifferentiableAt_mvfderiv_apply (contMDiff_adsQuadric5Val x) (by simp) hY
    have h := p3.mvfderiv_comp_apply hdY u
    change mvfderiv adsQuadric5ModelWithCorners (fun y ↦ p3 (FY y)) x u = DY 3 at h
    rw [hc] at h
    have h0 : mvfderiv adsQuadric5ModelWithCorners (fun _ : AdSQuadric5 ↦ (0 : ℝ)) x u = 0 := by
      rw [mvfderiv, mfderiv_const, ContinuousLinearMap.comp_zero, zero_apply]
    exact h.symm.trans h0
  have hDYx : splitOctonionBilin (adsQuadric5Val x) DY = adsQuadric5Metric x u (Y x) := by
    let B := splitOctonionBilin.toContinuousBilinearMap
    have hdY := TauCeti.mdifferentiableAt_mvfderiv_apply (contMDiff_adsQuadric5Val x) (by simp) hY
    have hprod : MDifferentiableAt adsQuadric5ModelWithCorners 𝓘(ℝ, (Fin 7 → ℝ) × (Fin 7 → ℝ))
        (fun y ↦ (adsQuadric5Val y, FY y)) x :=
      (contMDiff_adsQuadric5Val.mdifferentiableAt (by simp)).prodMk_space hdY
    have hdB := B.isBoundedBilinearMap.hasFDerivAt (adsQuadric5Val x, FY x)
    have hchain := TauCeti.mvfderiv_comp_apply_of_differentiableAt
      (g := fun y ↦ (adsQuadric5Val y, FY y))
      (φ := fun q : (Fin 7 → ℝ) × (Fin 7 → ℝ) ↦ B q.1 q.2) hdB.differentiableAt hprod u
    have hconst : ((fun q : (Fin 7 → ℝ) × (Fin 7 → ℝ) ↦ B q.1 q.2) ∘
        fun y ↦ (adsQuadric5Val y, FY y)) =
        fun _ ↦ (0 : ℝ) :=
      funext fun y ↦ splitOctonionBilin_adsQuadric5Val_mvfderiv y (Y y)
    have hfst := (ContinuousLinearMap.fst ℝ (Fin 7 → ℝ) (Fin 7 → ℝ)).mvfderiv_comp_apply hprod u
    have hsnd := (ContinuousLinearMap.snd ℝ (Fin 7 → ℝ) (Fin 7 → ℝ)).mvfderiv_comp_apply hprod u
    have hpair_eq : mvfderiv adsQuadric5ModelWithCorners
        (fun y ↦ (adsQuadric5Val y, FY y)) x u =
        (mvfderiv adsQuadric5ModelWithCorners adsQuadric5Val x u, DY) :=
      Prod.ext hfst.symm hsnd.symm
    rw [hconst, hdB.fderiv, hpair_eq] at hchain
    have h0 : mvfderiv adsQuadric5ModelWithCorners (fun _ : AdSQuadric5 ↦ (0 : ℝ)) x u = 0 := by
      rw [mvfderiv, mfderiv_const, ContinuousLinearMap.comp_zero, zero_apply]
    rw [h0] at hchain
    simp only [IsBoundedBilinearMap.deriv_apply] at hchain
    change 0 = splitOctonionBilin (adsQuadric5Val x) DY +
      splitOctonionBilin (mvfderiv adsQuadric5ModelWithCorners adsQuadric5Val x u)
        (mvfderiv adsQuadric5ModelWithCorners adsQuadric5Val x (Y x)) at hchain
    rw [adsQuadric5Metric_apply]
    linarith
  rw [adsQuadric5LC_eq_tanProj hY u, mvfderiv_adsQuadric5TanProj]
  change DY - DY 3 • splitOctonionEll - splitOctonionBilin (adsQuadric5Val x) DY •
      adsQuadric5Val x = _
  rw [hDY3, hDYx, zero_smul, sub_zero]

/-- Ambient formula for the Reeb covariant derivative on `AdSQuadric5`:
`dι_x(∇⁰_u ξ) = e₀ × dι_x u - η_x(u) • x`. -/
theorem mvfderiv_adsQuadric5LC_ξ (x : AdSQuadric5)
    (u : TangentSpace adsQuadric5ModelWithCorners x) :
    mvfderiv adsQuadric5ModelWithCorners adsQuadric5Val x
        (adsQuadric5LC adsQuadric5AlmostContact.ξ x u) =
      splitOctonionCross splitOctonionEll
        (mvfderiv adsQuadric5ModelWithCorners adsQuadric5Val x u) -
        adsQuadric5AlmostContact.η x u • adsQuadric5Val x := by
  have hξ := adsQuadric5AlmostContact.mdifferentiableAt_ξ x
  rw [mvfderiv_adsQuadric5LC_eq hξ u, adsQuadric5AlmostContact.apply_ξ_right]
  have heq : (fun y ↦ mvfderiv adsQuadric5ModelWithCorners adsQuadric5Val y
      (adsQuadric5AlmostContact.ξ y)) =
      (splitOctonionCross splitOctonionEll).toContinuousLinearMap ∘ adsQuadric5Val := by
    funext y
    rw [adsQuadric5AlmostContact_ξ, mvfderiv_adsQuadric5Reeb]
    rfl
  rw [heq, ((splitOctonionCross splitOctonionEll).toContinuousLinearMap).mvfderiv_comp_apply
    (contMDiff_adsQuadric5Val.mdifferentiableAt (by simp)) u]
  rfl

/-- Explicit skew-symmetric ambient formula for `dι_x((∇⁰_u φ) v)` on `AdSQuadric5`:
`dι_x u × dι_x v - g_x(u, φ_x v) • x + ⟨dι_x u × dι_x v, e₀⟩_{O_s} • e₀`. -/
theorem mvfderiv_covDerivPhi_adsQuadric5AlmostContact (x : AdSQuadric5)
    (u v : TangentSpace adsQuadric5ModelWithCorners x) :
    mvfderiv adsQuadric5ModelWithCorners adsQuadric5Val x
        (adsQuadric5AlmostContact.covDerivPhi adsQuadric5LC x u v) =
      splitOctonionCross
          (mvfderiv adsQuadric5ModelWithCorners adsQuadric5Val x u)
          (mvfderiv adsQuadric5ModelWithCorners adsQuadric5Val x v) -
        adsQuadric5Metric x u (adsQuadric5AlmostContact.φ x v) • adsQuadric5Val x +
        splitOctonionBilin
          (splitOctonionCross
            (mvfderiv adsQuadric5ModelWithCorners adsQuadric5Val x u)
            (mvfderiv adsQuadric5ModelWithCorners adsQuadric5Val x v))
          splitOctonionEll • splitOctonionEll := by
  have : CompleteSpace AdSQuadric5Model := FiniteDimensional.completeSpace ℝ AdSQuadric5Model
  have : IsManifold adsQuadric5ModelWithCorners (minSmoothness ℝ 2) AdSQuadric5 :=
    IsManifold.of_le (n := ∞) (by simp [minSmoothness_of_isRCLikeNormedField])
  obtain ⟨Y, hYs, hYv⟩ := FiberBundle.exists_contMDiff_section_eq adsQuadric5ModelWithCorners
    AdSQuadric5Model ∞ v
  have hYd := (hYs x).mdifferentiableAt (by simp)
  rw [← hYv, adsQuadric5AlmostContact.covDerivPhi_apply adsQuadric5LC hYd u, map_sub]
  have hφY : MDifferentiableAt adsQuadric5ModelWithCorners adsQuadric5ModelWithCorners.tangent
      (T% (fun y ↦ adsQuadric5AlmostContact.φ y (Y y))) x := by
    have hφ_eq : (T% (fun y ↦ adsQuadric5AlmostContact.φ y (Y y))) =
        (T% (fun y ↦ (adsQuadric5AlmostContact.toAlmostContact y).φ (Y y))) := by
      funext y
      exact congrArg (TotalSpace.mk' AdSQuadric5Model y)
        (DFunLike.congr_fun (adsQuadric5AlmostContact.φ_def y) (Y y))
    rw [hφ_eq]
    exact ((adsQuadric5AlmostContact.contMDiff_φ_apply hYs) x).mdifferentiableAt (by simp)
  rw [mvfderiv_adsQuadric5LC_eq hφY u, adsQuadric5AlmostContact_φ x, mvfderiv_adsQuadric5Phi,
    mvfderiv_adsQuadric5LC_eq hYd u]
  let FY := fun y ↦ mvfderiv adsQuadric5ModelWithCorners adsQuadric5Val y (Y y)
  have hdFY := TauCeti.mdifferentiableAt_mvfderiv_apply (contMDiff_adsQuadric5Val x) (by simp) hYd
  have hφ_fun : (fun y ↦ mvfderiv adsQuadric5ModelWithCorners adsQuadric5Val y
        (adsQuadric5AlmostContact.φ y (Y y))) =
      fun y ↦ splitOctonionCross (adsQuadric5Val y) (FY y) -
        adsQuadric5AlmostContact.η y (Y y) • splitOctonionEll := by
    funext y
    rw [adsQuadric5AlmostContact_φ, adsQuadric5AlmostContact_η, mvfderiv_adsQuadric5Phi]
  let C := splitOctonionCross.toContinuousBilinearMap
  have hprod := (contMDiff_adsQuadric5Val.mdifferentiableAt (by simp)).prodMk_space hdFY
  have hdC := C.isBoundedBilinearMap.hasFDerivAt (adsQuadric5Val x, FY x)
  have hchainC := TauCeti.mvfderiv_comp_apply_of_differentiableAt
    (g := fun y ↦ (adsQuadric5Val y, FY y))
    (φ := fun q : (Fin 7 → ℝ) × (Fin 7 → ℝ) ↦ C q.1 q.2) hdC.differentiableAt hprod u
  have hfst := (ContinuousLinearMap.fst ℝ (Fin 7 → ℝ) (Fin 7 → ℝ)).mvfderiv_comp_apply hprod u
  have hsnd := (ContinuousLinearMap.snd ℝ (Fin 7 → ℝ) (Fin 7 → ℝ)).mvfderiv_comp_apply hprod u
  have hpair_eq : mvfderiv adsQuadric5ModelWithCorners (fun y ↦ (adsQuadric5Val y, FY y)) x u =
      (mvfderiv adsQuadric5ModelWithCorners adsQuadric5Val x u,
        mvfderiv adsQuadric5ModelWithCorners FY x u) :=
    Prod.ext hfst.symm hsnd.symm
  rw [hdC.fderiv, hpair_eq] at hchainC
  have hdEta := adsQuadric5AlmostContact.mdifferentiableAt_η_apply hYd
  have hsmul_ell : mvfderiv adsQuadric5ModelWithCorners
      (fun y ↦ adsQuadric5AlmostContact.η y (Y y) • splitOctonionEll) x u =
      mvfderiv adsQuadric5ModelWithCorners (fun y ↦ adsQuadric5AlmostContact.η y (Y y)) x u •
        splitOctonionEll := by
    let smL := (ContinuousLinearMap.id ℝ ℝ).smulRight splitOctonionEll
    exact smL.mvfderiv_comp_apply hdEta u
  have hd_diff : mvfderiv adsQuadric5ModelWithCorners
      (fun y ↦ splitOctonionCross (adsQuadric5Val y) (FY y) -
        adsQuadric5AlmostContact.η y (Y y) • splitOctonionEll) x u =
      mvfderiv adsQuadric5ModelWithCorners
        (fun y ↦ splitOctonionCross (adsQuadric5Val y) (FY y)) x u -
      mvfderiv adsQuadric5ModelWithCorners (fun y ↦ adsQuadric5AlmostContact.η y (Y y)) x u •
        splitOctonionEll := by
    have hd1 := hdC.differentiableAt.mdifferentiableAt.comp x hprod
    have hd2 :=
      ((ContinuousLinearMap.id ℝ ℝ).smulRight splitOctonionEll).differentiableAt.mdifferentiableAt
        |>.comp x hdEta
    have hsub : mvfderiv adsQuadric5ModelWithCorners
        (fun y ↦ splitOctonionCross (adsQuadric5Val y) (FY y) -
          adsQuadric5AlmostContact.η y (Y y) • splitOctonionEll) x u =
        mvfderiv adsQuadric5ModelWithCorners
          (fun y ↦ splitOctonionCross (adsQuadric5Val y) (FY y)) x u -
        mvfderiv adsQuadric5ModelWithCorners
          (fun y ↦ adsQuadric5AlmostContact.η y (Y y) • splitOctonionEll) x u :=
      congrArg (fun L ↦ L u) (mvfderiv_sub hd1 hd2)
    rw [hsub, hsmul_ell]
  have hmetric_compat :
      mvfderiv adsQuadric5ModelWithCorners (fun y ↦ adsQuadric5AlmostContact.η y (Y y)) x u -
        adsQuadric5Eta x (adsQuadric5LC Y x u) =
      -splitOctonionBilin (FY x)
        (splitOctonionCross splitOctonionEll
          (mvfderiv adsQuadric5ModelWithCorners adsQuadric5Val x u)) := by
    have hmc := isLeviCivitaConnection_adsQuadric5LC.isMetricCompatible.mvfderiv_eq hYd
      (adsQuadric5AlmostContact.mdifferentiableAt_ξ x) u
    have heq_eta : (fun y ↦ adsQuadric5Metric y (Y y) (adsQuadric5AlmostContact.ξ y)) =
        fun y ↦ adsQuadric5AlmostContact.η y (Y y) :=
      funext fun y ↦ adsQuadric5AlmostContact.apply_ξ_right y (Y y)
    rw [heq_eta] at hmc
    have hEtaLC : adsQuadric5Metric x (adsQuadric5LC Y x u) (adsQuadric5AlmostContact.ξ x) =
        adsQuadric5Eta x (adsQuadric5LC Y x u) := by
      rw [adsQuadric5AlmostContact.apply_ξ_right, adsQuadric5AlmostContact_η]
    have hLC_xi : adsQuadric5Metric x (Y x) (adsQuadric5LC adsQuadric5AlmostContact.ξ x u) =
        -splitOctonionBilin (FY x)
          (splitOctonionCross splitOctonionEll
            (mvfderiv adsQuadric5ModelWithCorners adsQuadric5Val x u)) := by
      rw [adsQuadric5Metric_apply, mvfderiv_adsQuadric5LC_ξ, map_sub, map_smul, smul_eq_mul,
        splitOctonionBilin_comm (FY x) (adsQuadric5Val x),
        splitOctonionBilin_adsQuadric5Val_mvfderiv, mul_zero, sub_zero]
    linarith
  have hbil_cyc : -splitOctonionBilin (FY x)
        (splitOctonionCross splitOctonionEll
          (mvfderiv adsQuadric5ModelWithCorners adsQuadric5Val x u)) =
      -splitOctonionBilin
        (splitOctonionCross (mvfderiv adsQuadric5ModelWithCorners adsQuadric5Val x u) (FY x))
        splitOctonionEll := by
    rw [splitOctonionBilin_comm (FY x), splitOctonionBilin_cross_left,
      splitOctonionBilin_comm splitOctonionEll]
  rw [hφ_fun, hd_diff]
  change (mvfderiv adsQuadric5ModelWithCorners ((fun q : (Fin 7 → ℝ) × (Fin 7 → ℝ) ↦ C q.1 q.2) ∘
        fun y ↦ (adsQuadric5Val y, FY y)) x u -
      mvfderiv adsQuadric5ModelWithCorners (fun y ↦ adsQuadric5AlmostContact.η y (Y y)) x u •
        splitOctonionEll -
      adsQuadric5Metric x u (adsQuadric5Phi x (Y x)) • adsQuadric5Val x) -
    (splitOctonionCross (adsQuadric5Val x)
        (mvfderiv adsQuadric5ModelWithCorners FY x u -
          adsQuadric5Metric x u (Y x) • adsQuadric5Val x) -
      adsQuadric5Eta x (adsQuadric5LC Y x u) • splitOctonionEll) = _
  rw [hchainC]
  simp only [IsBoundedBilinearMap.deriv_apply]
  change (splitOctonionCross (adsQuadric5Val x) (mvfderiv adsQuadric5ModelWithCorners FY x u) +
      splitOctonionCross (mvfderiv adsQuadric5ModelWithCorners adsQuadric5Val x u) (FY x) -
      mvfderiv adsQuadric5ModelWithCorners (fun y ↦ adsQuadric5AlmostContact.η y (Y y)) x u •
        splitOctonionEll -
      adsQuadric5Metric x u (adsQuadric5Phi x (Y x)) • adsQuadric5Val x) -
    (splitOctonionCross (adsQuadric5Val x)
        (mvfderiv adsQuadric5ModelWithCorners FY x u -
          adsQuadric5Metric x u (Y x) • adsQuadric5Val x) -
      adsQuadric5Eta x (adsQuadric5LC Y x u) • splitOctonionEll) = _
  rw [map_sub, map_smul, splitOctonionCross_self, smul_zero, sub_zero]
  have hcoef_ell :
      (adsQuadric5Eta x (adsQuadric5LC Y x u) -
        mvfderiv adsQuadric5ModelWithCorners (fun y ↦ adsQuadric5AlmostContact.η y (Y y)) x u) =
      splitOctonionBilin
        (splitOctonionCross (mvfderiv adsQuadric5ModelWithCorners adsQuadric5Val x u) (FY x))
        splitOctonionEll := by linarith [hmetric_compat, hbil_cyc]
  dsimp only [FY] at hcoef_ell ⊢
  rw [hYv] at hcoef_ell ⊢
  calc _ = splitOctonionCross (mvfderiv adsQuadric5ModelWithCorners adsQuadric5Val x u)
          (mvfderiv adsQuadric5ModelWithCorners adsQuadric5Val x v) -
        adsQuadric5Metric x u (adsQuadric5Phi x v) • adsQuadric5Val x +
        (adsQuadric5Eta x (adsQuadric5LC Y x u) -
          mvfderiv adsQuadric5ModelWithCorners
            (fun y ↦ adsQuadric5AlmostContact.η y (Y y)) x u) • splitOctonionEll := by module
    _ = _ := by rw [hcoef_ell]

/-- `adsQuadric5AlmostContact` is nearly cosymplectic (`(∇⁰_u φ) v + (∇⁰_v φ) u = 0`) with respect
to its Levi-Civita connection `adsQuadric5LC`. -/
theorem isNearlyCosymplectic_adsQuadric5AlmostContact :
    adsQuadric5AlmostContact.IsNearlyCosymplectic adsQuadric5LC := by
  rw [IndefiniteAlmostContactMetric.isNearlyCosymplectic_iff]
  intro x u v
  have hinj : Function.Injective (mvfderiv adsQuadric5ModelWithCorners adsQuadric5Val x) :=
    TauCeti.injective_mvfderiv_iff.2 (isImmersion_adsQuadric5Val.mfderiv_injective (by simp) x)
  apply hinj
  have hskew : adsQuadric5Metric x v (adsQuadric5AlmostContact.φ x u) =
      -adsQuadric5Metric x u (adsQuadric5AlmostContact.φ x v) := by
    rw [adsQuadric5AlmostContact.apply_φ_right x v u, adsQuadric5Metric.apply_comm]
  rw [map_add, map_zero, mvfderiv_covDerivPhi_adsQuadric5AlmostContact,
    mvfderiv_covDerivPhi_adsQuadric5AlmostContact,
    splitOctonionCross_anticomm (mvfderiv adsQuadric5ModelWithCorners adsQuadric5Val x v),
    LinearMap.map_neg, LinearMap.neg_apply, hskew]
  module

/-- Ambient formula for the structural operator `H = nearlyCosymplecticOp` on `AdSQuadric5`:
`dι_x(H_x u) = -e₀ × dι_x u + η_x(u) • x`. -/
theorem mvfderiv_nearlyCosymplecticOp_adsQuadric5AlmostContact (x : AdSQuadric5)
    (u : TangentSpace adsQuadric5ModelWithCorners x) :
    mvfderiv adsQuadric5ModelWithCorners adsQuadric5Val x
        (adsQuadric5AlmostContact.nearlyCosymplecticOp adsQuadric5LC x u) =
      -splitOctonionCross splitOctonionEll
        (mvfderiv adsQuadric5ModelWithCorners adsQuadric5Val x u) +
        adsQuadric5AlmostContact.η x u • adsQuadric5Val x := by
  have h1 := IndefiniteAlmostContactMetric.covDeriv_ξ_eq_neg_nearlyCosymplecticOp
    isLeviCivitaConnection_adsQuadric5LC.isMetricCompatible
    isNearlyCosymplectic_adsQuadric5AlmostContact x u
  have h2 : adsQuadric5AlmostContact.nearlyCosymplecticOp adsQuadric5LC x u =
      -adsQuadric5LC adsQuadric5AlmostContact.ξ x u := by
    rw [h1, neg_neg]
  rw [h2, map_neg, mvfderiv_adsQuadric5LC_ξ]
  abel

/-- On `AdSQuadric5`, the structural operator `H = nearlyCosymplecticOp` satisfies
`H² u = u - η(u) • ξ` everywhere. -/
theorem nearlyCosymplecticOp_sq_adsQuadric5AlmostContact (x : AdSQuadric5)
    (u : TangentSpace adsQuadric5ModelWithCorners x) :
    let H := adsQuadric5AlmostContact.nearlyCosymplecticOp adsQuadric5LC x
    H (H u) = u - adsQuadric5AlmostContact.η x u • adsQuadric5AlmostContact.ξ x := by
  intro H
  have hinj : Function.Injective (mvfderiv adsQuadric5ModelWithCorners adsQuadric5Val x) :=
    TauCeti.injective_mvfderiv_iff.2 (isImmersion_adsQuadric5Val.mfderiv_injective (by simp) x)
  apply hinj
  have hηH : adsQuadric5AlmostContact.η x (H u) = 0 :=
    adsQuadric5AlmostContact.η_nearlyCosymplecticOp adsQuadric5LC x u
  dsimp only [H] at hηH ⊢
  rw [mvfderiv_nearlyCosymplecticOp_adsQuadric5AlmostContact, hηH, zero_smul, add_zero,
    mvfderiv_nearlyCosymplecticOp_adsQuadric5AlmostContact, map_add, map_neg, map_smul, neg_add,
    neg_neg, splitOctonionCross_cross_self_left, splitOctonionBilin_ell_self,
    splitOctonionBilin_ell_mvfderiv_adsQuadric5Val, zero_smul, add_zero, neg_neg, one_smul,
    map_sub, map_smul, adsQuadric5AlmostContact_ξ, mvfderiv_adsQuadric5Reeb]
  abel

/-- The structural operator `H = nearlyCosymplecticOp` is non-vanishing at every point of
`AdSQuadric5` (since `dim ker η_x = 4 > 0` and `H² = id` on `ker η_x`). -/
theorem nearlyCosymplecticOp_adsQuadric5AlmostContact_ne_zero (x : AdSQuadric5) :
    adsQuadric5AlmostContact.nearlyCosymplecticOp adsQuadric5LC x ≠ 0 := by
  intro hH0
  have : FiniteDimensional ℝ (TangentSpace adsQuadric5ModelWithCorners x) :=
    inferInstanceAs (FiniteDimensional ℝ AdSQuadric5Model)
  have hrank : Module.finrank ℝ (TangentSpace adsQuadric5ModelWithCorners x) = 5 :=
    finrank_adsQuadric5Model
  have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker (adsQuadric5AlmostContact.η x)) := by
    have hnull := LinearMap.finrank_range_add_finrank_ker (adsQuadric5AlmostContact.η x)
    have hle : Module.finrank ℝ (LinearMap.range (adsQuadric5AlmostContact.η x)) ≤ 1 := by
      simpa [Module.finrank_self] using Submodule.finrank_le
        (LinearMap.range (adsQuadric5AlmostContact.η x))
    omega
  have hne_bot : LinearMap.ker (adsQuadric5AlmostContact.η x) ≠ ⊥ := fun hbot ↦ by
    rw [hbot, finrank_bot] at hker_pos; omega
  obtain ⟨u, hu_ker, hu_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
  have hsq := nearlyCosymplecticOp_sq_adsQuadric5AlmostContact x u
  dsimp only at hsq
  have hηu : adsQuadric5AlmostContact.η x u = 0 := hu_ker
  rw [hH0, zero_apply, hηu, zero_smul, sub_zero] at hsq
  exact hu_ne hsq.symm

/-- `adsQuadric5AlmostContact` is strictly nearly cosymplectic (`IsNearlyCosymplectic` and
`¬ IsCosymplectic`) with respect to its Levi-Civita connection `adsQuadric5LC`. -/
theorem isStrictlyNearlyCosymplectic_adsQuadric5AlmostContact :
    adsQuadric5AlmostContact.IsStrictlyNearlyCosymplectic adsQuadric5LC :=
  isNearlyCosymplectic_adsQuadric5AlmostContact
    |>.isStrictlyNearlyCosymplectic_of_nearlyCosymplecticOp_ne_zero
    (nearlyCosymplecticOp_adsQuadric5AlmostContact_ne_zero adsQuadric5Basepoint)

end Manifold
