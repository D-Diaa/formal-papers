module

public import PaperLib.NumericalAnalysis.SimplicialSobolev.GlobalRTInterp
public import PaperLib.NumericalAnalysis.SimplicialSobolev.PoissonLifting

import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Divergence-Constrained $H(\mathrm{div}; \Omega)$ Raviart–Thomas Projection

Constructs higher-order coordinate partial derivative extractors `coordGradWkpL` on
`TauCeti.Wkp volume Omega 2 (m + 1)` and the divergence-constrained $[L^2(\Omega)]^2$-orthogonal
Raviart–Thomas projection `hDivRTProjL : HDiv2D Omega →L[ℝ] globalRTSpace Omega mesh k`
($\mathbb{Q}_h$) on conforming triangulations `mesh` of bounded regular-open domains
`Omega ⊆ ℝ²`.

## Main declarations

* `FiniteElement.SimplicialSobolev.coordGradWkpL`,
  `FiniteElement.SimplicialSobolev.value_coordGradWkpL`,
  `FiniteElement.SimplicialSobolev.lowerOrderN_one_coordGradWkpL`,
  `FiniteElement.SimplicialSobolev.sobolevSeminorm_coordGradWkpL_le`.
* `FiniteElement.SimplicialSobolev.globalRTDivZeroSpace`,
  `FiniteElement.SimplicialSobolev.mem_globalRTDivZeroSpace_iff`,
  `FiniteElement.SimplicialSobolev.div_eq_zero_of_mem_globalRTDivZeroSpace`.
* `FiniteElement.SimplicialSobolev.hDivRTProjL`,
  `FiniteElement.SimplicialSobolev.setIntegral_div_hDivRTProjL_mul`,
  `FiniteElement.SimplicialSobolev.inner_val_hDivRTProjL_eq`,
  `FiniteElement.SimplicialSobolev.norm_val_sub_hDivRTProjL_le`,
  `FiniteElement.SimplicialSobolev.exists_hDivRTProjL_approx_bound`,
  `FiniteElement.SimplicialSobolev.exists_hDivRTProjL_gradWkp_approx_bound`.
-/

public section

noncomputable section

namespace FiniteElement.SimplicialSobolev

open Bornology Filter MeasureTheory Metric Module Set TopologicalSpace
open FiniteElement FiniteElement.TaylorHood
open PaperLib.FiniteElement.TaylorHood
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal Topology

/-! ### 1. Higher-Order Coordinate Partial Derivatives on `TauCeti.Wkp` -/

section CoordGradWkp

private def adjointEvalCLM (v : Vec2) : (Vec2 →L[ℝ] Vec2) →L[ℝ] Vec2 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A ↦ ContinuousLinearMap.adjoint A v
      map_add' := fun _ _ ↦ by simp
      map_smul' := fun _ _ ↦ by simp }

private lemma inner_adjointEvalCLM (v : Vec2) (A : Vec2 →L[ℝ] Vec2) (h : Vec2) :
    ⟪adjointEvalCLM v A, h⟫_ℝ = ⟪v, A h⟫_ℝ :=
  ContinuousLinearMap.adjoint_inner_left A h v

private lemma norm_adjointEvalCLM_le (v : Vec2) (A : Vec2 →L[ℝ] Vec2) :
    ‖adjointEvalCLM v A‖ ≤ ‖v‖ * ‖A‖ := by
  change ‖ContinuousLinearMap.adjoint A v‖ ≤ ‖v‖ * ‖A‖
  calc ‖ContinuousLinearMap.adjoint A v‖
      ≤ ‖ContinuousLinearMap.adjoint A‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ v
    _ = ‖A‖ * ‖v‖ := by rw [LinearIsometryEquiv.norm_map]
    _ = ‖v‖ * ‖A‖ := mul_comm _ _

private def contractIterGradCLM (v : Vec2) :
    (k : ℕ) → TauCeti.IteratedGradient Vec2 (k + 1) →L[ℝ] TauCeti.IteratedGradient Vec2 k
  | 0 => adjointEvalCLM v
  | k + 1 => ContinuousLinearMap.compL ℝ Vec2
      (TauCeti.IteratedGradient Vec2 (k + 1)) (TauCeti.IteratedGradient Vec2 k)
      (contractIterGradCLM v k)

private lemma contractIterGradCLM_succ_apply (v : Vec2) (k : ℕ)
    (A : TauCeti.IteratedGradient Vec2 (k + 2)) :
    contractIterGradCLM v (k + 1) A = (contractIterGradCLM v k).comp A := rfl

private lemma norm_contractIterGradCLM_le (v : Vec2) :
    ∀ (k : ℕ) (A : TauCeti.IteratedGradient Vec2 (k + 1)),
      ‖contractIterGradCLM v k A‖ ≤ ‖v‖ * ‖A‖
  | 0, A => norm_adjointEvalCLM_le v A
  | k + 1, A => by
      have hsub : ‖contractIterGradCLM v k‖ ≤ ‖v‖ :=
        ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg v) (norm_contractIterGradCLM_le v k)
      calc ‖(contractIterGradCLM v k).comp A‖
          ≤ ‖contractIterGradCLM v k‖ * ‖A‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ ‖v‖ * ‖A‖ := mul_le_mul_of_nonneg_right hsub (norm_nonneg A)

private lemma norm_single_fin2 (i : Fin 2) : ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by
  rw [PiLp.norm_eq_of_L2]; simp

private lemma opNorm_innerSL_single_compLpL_le (Omega : Opens Vec2) (i : Fin 2) :
    ‖((innerSL ℝ (EuclideanSpace.single i (1 : ℝ))).compLpL 2
      (volume.restrict (Omega : Set Vec2)))‖ ≤ 1 := by
  refine (ContinuousLinearMap.norm_compLpL_le
    (innerSL ℝ (EuclideanSpace.single i (1 : ℝ)))).trans ?_
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w ↦ ?_
  simpa only [innerSL_apply_apply, Real.norm_eq_abs, one_mul] using
    (abs_real_inner_le_norm (EuclideanSpace.single i (1 : ℝ)) w).trans_eq
      (by rw [norm_single_fin2, one_mul])

private lemma opNorm_contractIterGradCLM_compLpL_le (Omega : Opens Vec2) (i : Fin 2) (j : ℕ) :
    ‖((contractIterGradCLM (EuclideanSpace.single i (1 : ℝ)) j).compLpL 2
      (volume.restrict (Omega : Set Vec2)))‖ ≤ 1 := by
  refine (ContinuousLinearMap.norm_compLpL_le
    (contractIterGradCLM (EuclideanSpace.single i (1 : ℝ)) j)).trans ?_
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun A ↦ ?_
  simpa only [norm_single_fin2, one_mul] using
    norm_contractIterGradCLM_le (EuclideanSpace.single i (1 : ℝ)) j A

private lemma hasWeakFDerivOn_coordGradZero (Omega : Opens Vec2) (i : Fin 2)
    (u : TauCeti.Wkp volume Omega 2 2) :
    TauCeti.HasWeakFDerivOn volume Omega
      (((innerSL ℝ (EuclideanSpace.single i (1 : ℝ))).compLpL 2
        (volume.restrict (Omega : Set Vec2))) (TauCeti.Wkp.iteratedGradient 0
          (TauCeti.Wkp.lowerOrder 1 u)))
      (fun x ↦ innerSL ℝ (((contractIterGradCLM (EuclideanSpace.single i (1 : ℝ)) 0).compLpL 2
        (volume.restrict (Omega : Set Vec2))) (TauCeti.Wkp.iteratedGradient 1 u) x)) := by
  let v : Vec2 := EuclideanSpace.single i (1 : ℝ)
  have hH := TauCeti.Wkp.hasWeakFDerivOn_iteratedGradient 0 u
  refine ((hH.clm_comp (innerSL ℝ v)).congr_ae ?_).congr_ae_deriv ?_
  · filter_upwards [(innerSL ℝ v).coeFn_compLpL (p := 2)
        (μ := volume.restrict (Omega : Set Vec2))
        (TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 u))] with x hx
    exact hx.symm
  · filter_upwards [(contractIterGradCLM v 0).coeFn_compLpL (p := 2)
        (μ := volume.restrict (Omega : Set Vec2)) (TauCeti.Wkp.iteratedGradient 1 u)] with x hx
    ext h
    rw [hx, innerSL_apply_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply]
    exact (inner_adjointEvalCLM v (TauCeti.Wkp.iteratedGradient 1 u x) h).symm

private def coordGradOneAux (Omega : Opens Vec2) (i : Fin 2)
    (u : TauCeti.Wkp volume Omega 2 2) : TauCeti.Wkp volume Omega 2 1 :=
  TauCeti.W1p.mk
    (((innerSL ℝ (EuclideanSpace.single i (1 : ℝ))).compLpL 2
      (volume.restrict (Omega : Set Vec2)))
      (TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 u)))
    (((contractIterGradCLM (EuclideanSpace.single i (1 : ℝ)) 0).compLpL 2
      (volume.restrict (Omega : Set Vec2))) (TauCeti.Wkp.iteratedGradient 1 u))
    (hasWeakFDerivOn_coordGradZero Omega i u)

private lemma coordGradSuccStep_hasWeak (Omega : Opens Vec2) (i : Fin 2) (k : ℕ)
    (u : TauCeti.Wkp volume Omega 2 (k + 3))
    (prev : TauCeti.Wkp volume Omega 2 (k + 1))
    (hprev : TauCeti.Wkp.iteratedGradient k prev =
      ((contractIterGradCLM (EuclideanSpace.single i (1 : ℝ)) k).compLpL 2
        (volume.restrict (Omega : Set Vec2)))
        (TauCeti.Wkp.iteratedGradient (k + 1) (TauCeti.Wkp.lowerOrder (k + 2) u))) :
    TauCeti.HasWeakFDerivOn volume Omega (TauCeti.Wkp.iteratedGradient k prev)
      (((contractIterGradCLM (EuclideanSpace.single i (1 : ℝ)) (k + 1)).compLpL 2
        (volume.restrict (Omega : Set Vec2))) (TauCeti.Wkp.iteratedGradient (k + 2) u)) := by
  let v : Vec2 := EuclideanSpace.single i (1 : ℝ)
  have hH := TauCeti.Wkp.hasWeakFDerivOn_iteratedGradient (k + 1) u
  refine ((hH.clm_comp (contractIterGradCLM v k)).congr_ae ?_).congr_ae_deriv ?_
  · rw [hprev]
    filter_upwards [(contractIterGradCLM v k).coeFn_compLpL (p := 2)
        (μ := volume.restrict (Omega : Set Vec2))
        (TauCeti.Wkp.iteratedGradient (k + 1) (TauCeti.Wkp.lowerOrder (k + 2) u))] with x hx
    exact hx.symm
  · filter_upwards [(contractIterGradCLM v (k + 1)).coeFn_compLpL (p := 2)
        (μ := volume.restrict (Omega : Set Vec2))
        (TauCeti.Wkp.iteratedGradient (k + 2) u)] with x hx
    exact (hx.trans
      (contractIterGradCLM_succ_apply v k (TauCeti.Wkp.iteratedGradient (k + 2) u x))).symm

private def coordGradSuccData (Omega : Opens Vec2) (i : Fin 2) :
    (k : ℕ) → (u : TauCeti.Wkp volume Omega 2 (k + 2)) →
      { w : TauCeti.Wkp volume Omega 2 (k + 1) //
        TauCeti.Wkp.iteratedGradient k w =
          ((contractIterGradCLM (EuclideanSpace.single i (1 : ℝ)) k).compLpL 2
            (volume.restrict (Omega : Set Vec2))) (TauCeti.Wkp.iteratedGradient (k + 1) u) }
  | 0, u =>
      ⟨coordGradOneAux Omega i u,
        (TauCeti.Wkp.iteratedGradient_zero (coordGradOneAux Omega i u)).trans
          (TauCeti.W1p.gradient_mk _ _ _)⟩
  | k + 1, u =>
      let prev := coordGradSuccData Omega i k (TauCeti.Wkp.lowerOrder (k + 2) u)
      let D := ((contractIterGradCLM (EuclideanSpace.single i (1 : ℝ)) (k + 1)).compLpL 2
        (volume.restrict (Omega : Set Vec2))) (TauCeti.Wkp.iteratedGradient (k + 2) u)
      let hD := coordGradSuccStep_hasWeak Omega i k u prev.1 prev.2
      ⟨TauCeti.Wkp.mk k prev.1 D hD, TauCeti.Wkp.iteratedGradient_mk k prev.1 D hD⟩

private lemma value_coordGradSuccData (Omega : Opens Vec2) (i : Fin 2) :
    ∀ (k : ℕ) (u : TauCeti.Wkp volume Omega 2 (k + 2)),
      TauCeti.Wkp.value (k + 1) (coordGradSuccData Omega i k u).1 =
        ((innerSL ℝ (EuclideanSpace.single i (1 : ℝ))).compLpL 2
          (volume.restrict (Omega : Set Vec2)))
          (TauCeti.Wkp.iteratedGradient 0 (lowerOrderN Omega (by omega : 1 ≤ k + 2) u))
  | 0, u => by
      have hlo : lowerOrderN Omega (by omega : 1 ≤ 2) u = TauCeti.Wkp.lowerOrder 1 u := by
        apply TauCeti.Wkp.ext 1
        rw [value_lowerOrderN, TauCeti.Wkp.value_succ]
      rw [hlo, TauCeti.Wkp.value_one]
      exact TauCeti.W1p.value_mk _ _ _
  | k + 1, u => by
      have hlo : lowerOrderN Omega (by omega : 1 ≤ k + 3) u =
          lowerOrderN Omega (by omega : 1 ≤ k + 2) (TauCeti.Wkp.lowerOrder (k + 2) u) := by
        apply TauCeti.Wkp.ext 1
        rw [value_lowerOrderN, value_lowerOrderN, TauCeti.Wkp.value_succ]
      rw [coordGradSuccData, TauCeti.Wkp.value_mk, hlo]
      exact value_coordGradSuccData Omega i k (TauCeti.Wkp.lowerOrder (k + 2) u)

private lemma lowerOrder_coordGradSuccData (Omega : Opens Vec2) (i : Fin 2) (k : ℕ)
    (u : TauCeti.Wkp volume Omega 2 (k + 3)) :
    TauCeti.Wkp.lowerOrder (k + 1) (coordGradSuccData Omega i (k + 1) u).1 =
      (coordGradSuccData Omega i k (TauCeti.Wkp.lowerOrder (k + 2) u)).1 :=
  TauCeti.Wkp.lowerOrder_mk _ _ _ _

private lemma lowerOrderN_coordGradSuccData {Omega : Opens Vec2} {i : Fin 2} {r k : ℕ}
    (hrk : r ≤ k) (u : TauCeti.Wkp volume Omega 2 (k + 2)) :
    lowerOrderN Omega (Nat.succ_le_succ hrk) (coordGradSuccData Omega i k u).1 =
      (coordGradSuccData Omega i r
        (lowerOrderN Omega (Nat.succ_le_succ (Nat.succ_le_succ hrk)) u)).1 := by
  apply TauCeti.Wkp.ext (r + 1)
  rw [value_lowerOrderN, value_coordGradSuccData, value_coordGradSuccData]
  have h1 : lowerOrderN Omega (by omega : 1 ≤ k + 2) u =
      lowerOrderN Omega (by omega : 1 ≤ r + 2)
        (lowerOrderN Omega (Nat.succ_le_succ (Nat.succ_le_succ hrk)) u) := by
    apply TauCeti.Wkp.ext 1
    rw [value_lowerOrderN, value_lowerOrderN, value_lowerOrderN]
  rw [h1]

private def coordGradFun (Omega : Opens Vec2) (i : Fin 2) :
    (m : ℕ) → TauCeti.Wkp volume Omega 2 (m + 1) → TauCeti.Wkp volume Omega 2 m
  | 0, u =>
      ((innerSL ℝ (EuclideanSpace.single i (1 : ℝ))).compLpL 2
        (volume.restrict (Omega : Set Vec2))) (TauCeti.Wkp.iteratedGradient 0 u)
  | m + 1, u => (coordGradSuccData Omega i m u).1

private lemma value_coordGradFun (Omega : Opens Vec2) (m : ℕ) (i : Fin 2)
    (u : TauCeti.Wkp volume Omega 2 (m + 1)) :
    TauCeti.Wkp.value m (coordGradFun Omega i m u) =
      ((innerSL ℝ (EuclideanSpace.single i (1 : ℝ))).compLpL 2
        (volume.restrict (Omega : Set Vec2)))
        (TauCeti.Wkp.iteratedGradient 0 (lowerOrderN Omega (Nat.succ_pos m) u)) := by
  cases m with
  | zero =>
      rw [TauCeti.Wkp.value_zero, lowerOrderN_self]; rfl
  | succ k =>
      exact value_coordGradSuccData Omega i k u

private lemma iteratedGradient_coordGradFun {Omega : Opens Vec2} {i : Fin 2} {j m : ℕ}
    (hjm : j + 1 ≤ m) (u : TauCeti.Wkp volume Omega 2 (m + 1)) :
    TauCeti.Wkp.iteratedGradient j (lowerOrderN Omega hjm (coordGradFun Omega i m u)) =
      ((contractIterGradCLM (EuclideanSpace.single i (1 : ℝ)) j).compLpL 2
        (volume.restrict (Omega : Set Vec2)))
        (TauCeti.Wkp.iteratedGradient (j + 1)
          (lowerOrderN Omega (Nat.succ_le_succ hjm) u)) := by
  cases m with
  | zero => omega
  | succ k =>
      have hjk : j ≤ k := Nat.le_of_lt_succ hjm
      have hlo := lowerOrderN_coordGradSuccData (Omega := Omega) (i := i) hjk u
      change TauCeti.Wkp.iteratedGradient j
          (lowerOrderN Omega (Nat.succ_le_succ hjk) (coordGradSuccData Omega i k u).1) = _
      rw [hlo]
      exact (coordGradSuccData Omega i j
        (lowerOrderN Omega (Nat.succ_le_succ (Nat.succ_le_succ hjk)) u)).2

private lemma norm_coordGradFun_le (Omega : Opens Vec2) (i : Fin 2) :
    ∀ (m : ℕ) (u : TauCeti.Wkp volume Omega 2 (m + 1)),
      ‖coordGradFun Omega i m u‖ ≤ ‖u‖
  | 0, u => by
      let L := (innerSL ℝ (EuclideanSpace.single i (1 : ℝ))).compLpL 2
        (volume.restrict (Omega : Set Vec2))
      change ‖L (TauCeti.Wkp.iteratedGradient 0 u)‖ ≤ ‖u‖
      have hc : ‖L (TauCeti.Wkp.iteratedGradient 0 u)‖ ≤ ‖TauCeti.Wkp.iteratedGradient 0 u‖ :=
        (L.le_opNorm _).trans
          (mul_le_of_le_one_left (norm_nonneg _) (opNorm_innerSL_single_compLpL_le Omega i))
      exact hc.trans (TauCeti.Wkp.norm_iteratedGradient_le 0 u)
  | m + 1, u => by
      refine le_of_sq_le_sq ?_ (norm_nonneg u)
      rw [TauCeti.Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq m,
        TauCeti.Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq (m + 1) u]
      have hlo : TauCeti.Wkp.lowerOrder m (coordGradFun Omega i (m + 1) u) =
          coordGradFun Omega i m (TauCeti.Wkp.lowerOrder (m + 1) u) := by
        cases m with
        | zero =>
            apply Lp.ext
            rw [TauCeti.Wkp.lowerOrder_zero, ← TauCeti.Wkp.value_one, value_coordGradFun]
            have h0 : coordGradFun Omega i 0 (TauCeti.Wkp.lowerOrder 1 u) =
                TauCeti.Wkp.value 0 (coordGradFun Omega i 0 (TauCeti.Wkp.lowerOrder 1 u)) :=
              (TauCeti.Wkp.value_zero _).symm
            rw [h0, value_coordGradFun, lowerOrderN_self]
            have h1 : lowerOrderN Omega (by omega : 1 ≤ 2) u = TauCeti.Wkp.lowerOrder 1 u := by
              apply TauCeti.Wkp.ext 1; rw [value_lowerOrderN, TauCeti.Wkp.value_succ]
            rw [h1]
        | succ k => exact lowerOrder_coordGradSuccData Omega i k u
      have h1 : ‖TauCeti.Wkp.lowerOrder m (coordGradFun Omega i (m + 1) u)‖ ^ 2 ≤
          ‖TauCeti.Wkp.lowerOrder (m + 1) u‖ ^ 2 := by
        rw [hlo]
        exact pow_le_pow_left₀ (norm_nonneg _)
          (norm_coordGradFun_le Omega i m (TauCeti.Wkp.lowerOrder (m + 1) u)) 2
      have h2 : ‖TauCeti.Wkp.iteratedGradient m (coordGradFun Omega i (m + 1) u)‖ ^ 2 ≤
          ‖TauCeti.Wkp.iteratedGradient (m + 1) u‖ ^ 2 := by
        let L := (contractIterGradCLM (EuclideanSpace.single i (1 : ℝ)) m).compLpL 2
          (volume.restrict (Omega : Set Vec2))
        have hiter : TauCeti.Wkp.iteratedGradient m (coordGradFun Omega i (m + 1) u) =
            L (TauCeti.Wkp.iteratedGradient (m + 1) u) := (coordGradSuccData Omega i m u).2
        rw [hiter]
        have hc : ‖L (TauCeti.Wkp.iteratedGradient (m + 1) u)‖ ≤
            ‖TauCeti.Wkp.iteratedGradient (m + 1) u‖ :=
          (L.le_opNorm _).trans
            (mul_le_of_le_one_left (norm_nonneg _)
              (opNorm_contractIterGradCLM_compLpL_le Omega i m))
        exact pow_le_pow_left₀ (norm_nonneg _) hc 2
      exact add_le_add h1 h2

/-- Continuous linear partial-derivative extractor
`coordGradWkpL Omega m i : TauCeti.Wkp volume Omega 2 (m + 1) →L[ℝ] TauCeti.Wkp volume Omega 2 m`
(`\label{def:ss-coord-grad-wkp}`), contracting weak derivatives along the `i`-th coordinate
vector `EuclideanSpace.single i 1`. -/
def coordGradWkpL (Omega : Opens Vec2) (m : ℕ) (i : Fin 2) :
    TauCeti.Wkp volume Omega 2 (m + 1) →L[ℝ] TauCeti.Wkp volume Omega 2 m :=
  LinearMap.mkContinuous
    { toFun := coordGradFun Omega i m
      map_add' := fun u₁ u₂ ↦ TauCeti.Wkp.ext m <| by
        rw [TauCeti.Wkp.value_add, value_coordGradFun, value_coordGradFun, value_coordGradFun,
          lowerOrderN_add, ← TauCeti.Wkp.iteratedGradientL_apply 0,
          ← TauCeti.Wkp.iteratedGradientL_apply 0, ← TauCeti.Wkp.iteratedGradientL_apply 0,
          map_add, map_add]
      map_smul' := fun c u ↦ TauCeti.Wkp.ext m <| by
        rw [RingHom.id_apply, TauCeti.Wkp.value_smul, value_coordGradFun, value_coordGradFun,
          lowerOrderN_smul, ← TauCeti.Wkp.iteratedGradientL_apply 0,
          ← TauCeti.Wkp.iteratedGradientL_apply 0, map_smul, map_smul] }
    1 fun u ↦ by
      change ‖coordGradFun Omega i m u‖ ≤ 1 * ‖u‖
      simpa only [one_mul] using norm_coordGradFun_le Omega i m u

/-- Value component of `coordGradWkpL Omega m i u`. -/
theorem value_coordGradWkpL (Omega : Opens Vec2) (m : ℕ) (i : Fin 2)
    (u : TauCeti.Wkp volume Omega 2 (m + 1)) :
    TauCeti.Wkp.value m (coordGradWkpL Omega m i u) =
      ((innerSL ℝ (EuclideanSpace.single i (1 : ℝ))).compLpL 2
        (volume.restrict (Omega : Set Vec2)))
        (TauCeti.Wkp.iteratedGradient 0 (lowerOrderN Omega (Nat.succ_pos m) u)) :=
  value_coordGradFun Omega m i u

/-- For `1 ≤ m`, truncating `coordGradWkpL Omega m i u` to order `1` recovers `coordGradW1pL`. -/
theorem lowerOrderN_one_coordGradWkpL {Omega : Opens Vec2} {m : ℕ} (hm : 1 ≤ m) (i : Fin 2)
    (u : TauCeti.Wkp volume Omega 2 (m + 1)) :
    lowerOrderN Omega hm (coordGradWkpL Omega m i u) =
      coordGradW1pL Omega i (lowerOrderN Omega (Nat.succ_le_succ hm) u) := by
  apply TauCeti.W1p.ext_value
  rw [← TauCeti.Wkp.value_one, value_lowerOrderN, value_coordGradWkpL, value_coordGradW1pL]
  have h1 : TauCeti.Wkp.iteratedGradient 0 (lowerOrderN Omega (Nat.succ_pos m) u) =
      TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder 1
        (lowerOrderN Omega (Nat.succ_le_succ hm) u)) := by
    rw [TauCeti.Wkp.iteratedGradient_zero, TauCeti.Wkp.firstOrder_one]
    congr 1
    apply TauCeti.Wkp.ext 1
    rw [value_lowerOrderN, ← TauCeti.Wkp.value_succ, value_lowerOrderN]
  rw [h1]

/-- **Seminorm contractivity of `coordGradWkpL`** (`\label{lem:ss-coord-grad-wkp-seminorm}`):
for every `r ≤ m` and `u : TauCeti.Wkp volume Omega 2 (m + 1)`,
`|∂_i u|_{W^{r,2}(Ω)} ≤ |u|_{W^{r+1,2}(Ω)}`. -/
theorem sobolevSeminorm_coordGradWkpL_le (Omega : Opens Vec2) {r m : ℕ} (hrm : r ≤ m) (i : Fin 2)
    (u : TauCeti.Wkp volume Omega 2 (m + 1)) :
    sobolevSeminorm Omega r m hrm (coordGradWkpL Omega m i u) ≤
      sobolevSeminorm Omega (r + 1) (m + 1) (Nat.succ_le_succ hrm) u := by
  cases r with
  | zero =>
      rw [sobolevSeminorm_zero_order, sobolevSeminorm_succ_order, value_coordGradWkpL]
      have h1 : lowerOrderN Omega (Nat.succ_pos m) u =
          lowerOrderN Omega (Nat.succ_le_succ (Nat.zero_le m)) u := by
        apply TauCeti.Wkp.ext 1; rw [value_lowerOrderN]
      rw [h1]
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_of_le_one_left (norm_nonneg _) (opNorm_innerSL_single_compLpL_le Omega i))
  | succ j =>
      rw [sobolevSeminorm_succ_order, sobolevSeminorm_succ_order]
      change ‖TauCeti.Wkp.iteratedGradient j
          (lowerOrderN Omega hrm (coordGradFun Omega i m u))‖ ≤ _
      rw [iteratedGradient_coordGradFun]
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_of_le_one_left (norm_nonneg _) (opNorm_contractIterGradCLM_compLpL_le Omega i j))

end CoordGradWkp

/-! ### 2. Conforming $H(\mathrm{div}; \Omega)$ Projection $\mathbb{Q}_h$ (`hDivRTProjL`) -/

section GlobalRTProj

private lemma memLp_ind_poly (Omega : Opens Vec2) (T : Affine.Triangle ℝ Vec2) {k : ℕ}
    {q : Vec2 → ℝ} (hq : q ∈ Module.polyFunSubmodule Vec2 k) :
    MemLp ((openTriangle T).indicator q) 2 (volume.restrict (Omega : Set Vec2)) := by
  have hq_cont := (contDiff_of_mem_polyFunSubmodule hq).continuous
  have hfin : IsFiniteMeasure (volume.restrict (openTriangle T)) :=
    ⟨by rw [Measure.restrict_apply_univ]
        exact lt_of_le_of_lt (measure_mono subset_closure)
          (isBounded_openTriangle T).isCompact_closure.measure_lt_top⟩
  obtain ⟨M, hM⟩ :=
    (isBounded_openTriangle T).isCompact_closure.exists_bound_of_continuousOn hq_cont.continuousOn
  have hm : MemLp q 2 (volume.restrict (openTriangle T)) :=
    MemLp.of_bound hq_cont.aestronglyMeasurable M
      ((ae_restrict_iff' (isOpen_openTriangle T).measurableSet).mpr
        (Eventually.of_forall fun x hx ↦ hM x (subset_closure hx)))
  have hm2 : MemLp ((openTriangle T).indicator q) 2 volume :=
    (memLp_indicator_iff_restrict (isOpen_openTriangle T).nullMeasurableSet).mpr hm
  exact hm2.mono_measure Measure.restrict_le_self

private def lpIndPoly (Omega : Opens Vec2) (T : Affine.Triangle ℝ Vec2) {k : ℕ}
    (q : Module.polyFunSubmodule Vec2 k) : Lp ℝ 2 (volume.restrict (Omega : Set Vec2)) :=
  (memLp_ind_poly Omega T q.2).toLp ((openTriangle T).indicator q.1)

private lemma inner_lpIndPoly_eq (Omega : Opens Vec2) {T : Affine.Triangle ℝ Vec2}
    (hsub : openTriangle T ⊆ (Omega : Set Vec2)) {k : ℕ}
    (q : Module.polyFunSubmodule Vec2 k) (f : Lp ℝ 2 (volume.restrict (Omega : Set Vec2))) :
    ⟪lpIndPoly Omega T q, f⟫_ℝ = ∫ x in openTriangle T, (f : Vec2 → ℝ) x * q.1 x := by
  rw [L2.inner_def]
  have h1 : ∫ x in (Omega : Set Vec2), ⟪(lpIndPoly Omega T q : Vec2 → ℝ) x, (f : Vec2 → ℝ) x⟫_ℝ =
      ∫ x in (Omega : Set Vec2),
        (openTriangle T).indicator (fun y ↦ (f : Vec2 → ℝ) y * q.1 y) x := by
    refine integral_congr_ae ?_
    filter_upwards [(memLp_ind_poly Omega T q.2).coeFn_toLp] with x hx
    simp only [RCLike.inner_apply, conj_trivial]
    have hxt : (lpIndPoly Omega T q : Vec2 → ℝ) x = (openTriangle T).indicator q.1 x := hx
    rw [hxt]
    by_cases hm : x ∈ openTriangle T
    · simp only [Set.indicator_of_mem hm]
    · simp only [Set.indicator_of_notMem hm, mul_zero]
  rw [h1, setIntegral_indicator (isOpen_openTriangle T).measurableSet, inter_comm,
    inter_eq_left.mpr hsub]

/-- Submodule of `globalRTSpace Omega mesh k` consisting of Raviart–Thomas fields whose weak
divergence has vanishing elementwise $\mathcal{P}_k(T)$-moments
(`\label{def:ss-global-rt-div-zero}`). -/
def globalRTDivZeroSpace (Omega : Opens Vec2) (mesh : Finset (Affine.Triangle ℝ Vec2))
    (k : ℕ) : Submodule ℝ (globalRTSpace Omega mesh k) where
  carrier := { τ | ∀ T ∈ mesh, ∀ q : Module.polyFunSubmodule Vec2 k,
    ⟪lpIndPoly Omega T q, HDiv2D.div τ.1⟫_ℝ = 0 }
  zero_mem' T _ q := by
    change ⟪lpIndPoly Omega T q, HDiv2D.div (0 : HDiv2D Omega)⟫_ℝ = 0
    rw [map_zero, inner_zero_right]
  add_mem' {τ₁ τ₂} h₁ h₂ T hT q := by
    change ⟪lpIndPoly Omega T q, HDiv2D.div (τ₁.1 + τ₂.1)⟫_ℝ = 0
    rw [map_add, inner_add_right, h₁ T hT q, h₂ T hT q, add_zero]
  smul_mem' c τ hτ T hT q := by
    change ⟪lpIndPoly Omega T q, HDiv2D.div (c • τ.1)⟫_ℝ = 0
    rw [map_smul, inner_smul_right, hτ T hT q, mul_zero]

/-- Characterization of `globalRTDivZeroSpace` via elementwise $\mathcal{P}_k$-divergence
integrals under open-triangle inclusion. -/
@[simp]
theorem mem_globalRTDivZeroSpace_iff_of_subset {Omega : Opens Vec2}
    {mesh : Finset (Affine.Triangle ℝ Vec2)}
    (hsub : ∀ T ∈ mesh, openTriangle T ⊆ (Omega : Set Vec2))
    {k : ℕ} {τ : globalRTSpace Omega mesh k} :
    τ ∈ globalRTDivZeroSpace Omega mesh k ↔
      ∀ T ∈ mesh, ∀ q : Vec2 → ℝ, q ∈ Module.polyFunSubmodule Vec2 k →
        ∫ x in openTriangle T, HDiv2D.div τ.1 x * q x = 0 := by
  constructor
  · intro h τT hT q hq
    rw [← inner_lpIndPoly_eq Omega (hsub τT hT) ⟨q, hq⟩]
    exact h τT hT ⟨q, hq⟩
  · intro h T hT q
    rw [inner_lpIndPoly_eq Omega (hsub T hT) q]
    exact h T hT q.1 q.2

/-- Characterization of `globalRTDivZeroSpace` via elementwise $\mathcal{P}_k$-divergence
integrals. -/
theorem mem_globalRTDivZeroSpace_iff {Omega : Opens Vec2}
    {mesh : Finset (Affine.Triangle ℝ Vec2)}
    (hconf : IsConformingTriangulation2D (Omega : Set Vec2) mesh)
    (hreg : IsRegularOpen (Omega : Set Vec2)) {k : ℕ} {τ : globalRTSpace Omega mesh k} :
    τ ∈ globalRTDivZeroSpace Omega mesh k ↔
      ∀ T ∈ mesh, ∀ q : Vec2 → ℝ, q ∈ Module.polyFunSubmodule Vec2 k →
        ∫ x in openTriangle T, HDiv2D.div τ.1 x * q x = 0 :=
  mem_globalRTDivZeroSpace_iff_of_subset
    fun _ hT ↦ openTriangle_subset_of_isConformingTriangulation2D hconf hreg hT

private lemma integrable_div_sq {Omega : Opens Vec2} (τ : HDiv2D Omega) :
    Integrable (fun x ↦ ‖(HDiv2D.div τ : Vec2 → ℝ) x‖ ^ 2)
      (volume.restrict (Omega : Set Vec2)) := by
  simpa using (Lp.memLp (HDiv2D.div τ)).integrable_norm_rpow (by norm_num) ENNReal.ofNat_ne_top

/-- Every field in `globalRTDivZeroSpace Omega mesh k` is globally divergence-free on `Omega`. -/
theorem div_eq_zero_of_mem_globalRTDivZeroSpace {Omega : Opens Vec2}
    {mesh : Finset (Affine.Triangle ℝ Vec2)}
    (hconf : IsConformingTriangulation2D (Omega : Set Vec2) mesh)
    (hreg : IsRegularOpen (Omega : Set Vec2)) {k : ℕ} {τ : globalRTSpace Omega mesh k}
    (hτ : τ ∈ globalRTDivZeroSpace Omega mesh k) :
    HDiv2D.div τ.1 = 0 := by
  have hsub : ∀ T ∈ mesh, openTriangle T ⊆ (Omega : Set Vec2) :=
    fun _ hT ↦ openTriangle_subset_of_isConformingTriangulation2D hconf hreg hT
  have hdiv0 := (mem_globalRTDivZeroSpace_iff hconf hreg).mp hτ
  have hnorm_sq : ‖HDiv2D.div τ.1‖ ^ 2 = 0 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq (HDiv2D.div τ.1),
      setIntegral_openTriangle_sum_eq hconf hreg (integrable_div_sq τ.1)]
    refine Finset.sum_eq_zero fun T hT ↦ ?_
    let q : Vec2 → ℝ := divVec2 (globalRTAt τ hT : Vec2 → Vec2)
    have hq_mem : q ∈ Module.polyFunSubmodule Vec2 k :=
      divVec2_mem_polyFunSubmodule_of_mem_physicalRTSpace (globalRTAt τ hT).2
    have hq_ae := div_globalRTSpace_ae hsub τ hT
    have heq : ∫ x in openTriangle T, ‖(HDiv2D.div τ.1 : Vec2 → ℝ) x‖ ^ 2 =
        ∫ x in openTriangle T, (HDiv2D.div τ.1 : Vec2 → ℝ) x * q x := by
      refine integral_congr_ae ?_
      filter_upwards [hq_ae] with x hx
      rw [Real.norm_eq_abs, sq_abs, sq]; exact congrArg (_ * ·) hx
    exact heq.trans (hdiv0 T hT q hq_mem)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm_sq)

private def rtDivZeroSub (Omega : Opens Vec2) (mesh : Finset (Affine.Triangle ℝ Vec2))
    (k : ℕ) : Submodule ℝ (HDiv2D Omega) :=
  (globalRTDivZeroSpace Omega mesh k).map (globalRTSpace Omega mesh k).subtype

private lemma rtDivZeroSub_le_globalRTSpace (Omega : Opens Vec2)
    (mesh : Finset (Affine.Triangle ℝ Vec2)) (k : ℕ) :
    rtDivZeroSub Omega mesh k ≤ globalRTSpace Omega mesh k := by
  rintro x ⟨τ, _, rfl⟩; exact τ.2

private lemma instCompleteSpace_rtDivZeroSub {Omega : Opens Vec2}
    {mesh : Finset (Affine.Triangle ℝ Vec2)}
    (hconf : IsConformingTriangulation2D (Omega : Set Vec2) mesh)
    (hreg : IsRegularOpen (Omega : Set Vec2)) (k : ℕ) :
    CompleteSpace (rtDivZeroSub Omega mesh k) := by
  have hfin1 : FiniteDimensional ℝ (globalRTSpace Omega mesh k) :=
    finiteDimensional_globalRTSpace hconf hreg k
  have hfin2 : FiniteDimensional ℝ (rtDivZeroSub Omega mesh k) :=
    Submodule.finiteDimensional_of_le (rtDivZeroSub_le_globalRTSpace Omega mesh k)
  exact FiniteDimensional.completeSpace ℝ (rtDivZeroSub Omega mesh k)

@[irreducible]
private def rtLiftInterp (k : ℕ) {Omega : Opens Vec2}
    {mesh : Finset (Affine.Triangle ℝ Vec2)}
    (hconf : IsConformingTriangulation2D (Omega : Set Vec2) mesh)
    (hreg : IsRegularOpen (Omega : Set Vec2)) (hOb : IsBounded (Omega : Set Vec2)) :
    HDiv2D Omega →L[ℝ] globalRTSpace Omega mesh k :=
  (globalRTInterpL k hconf hreg).comp
    (ContinuousLinearMap.pi fun j ↦ (weakPoissonCoordL Omega hOb j).comp HDiv2D.div)

private lemma rtLiftInterp_apply (k : ℕ) {Omega : Opens Vec2}
    {mesh : Finset (Affine.Triangle ℝ Vec2)}
    (hconf : IsConformingTriangulation2D (Omega : Set Vec2) mesh)
    (hreg : IsRegularOpen (Omega : Set Vec2)) (hOb : IsBounded (Omega : Set Vec2))
    (τ : HDiv2D Omega) :
    rtLiftInterp k hconf hreg hOb τ =
      globalRTInterpL k hconf hreg (fun j ↦ weakPoissonCoordL Omega hOb j (HDiv2D.div τ)) := by
  unfold rtLiftInterp; rfl

@[irreducible]
private def projDivZero (k : ℕ) {Omega : Opens Vec2}
    {mesh : Finset (Affine.Triangle ℝ Vec2)}
    (hconf : IsConformingTriangulation2D (Omega : Set Vec2) mesh)
    (hreg : IsRegularOpen (Omega : Set Vec2)) :
    HDiv2D Omega →L[ℝ] globalRTSpace Omega mesh k :=
  have hc : CompleteSpace (rtDivZeroSub Omega mesh k) :=
    instCompleteSpace_rtDivZeroSub hconf hreg k
  let K := rtDivZeroSub Omega mesh k
  let incl : K →L[ℝ] globalRTSpace Omega mesh k :=
    (Submodule.inclusion (rtDivZeroSub_le_globalRTSpace Omega mesh k)).mkContinuous
      1 fun x ↦ by simp
  incl.comp K.orthogonalProjectionOnto

private lemma projDivZero_mem {k : ℕ} {Omega : Opens Vec2}
    {mesh : Finset (Affine.Triangle ℝ Vec2)}
    (hconf : IsConformingTriangulation2D (Omega : Set Vec2) mesh)
    (hreg : IsRegularOpen (Omega : Set Vec2)) (u : HDiv2D Omega) :
    projDivZero k hconf hreg u ∈ globalRTDivZeroSpace Omega mesh k := by
  have hc : CompleteSpace (rtDivZeroSub Omega mesh k) :=
    instCompleteSpace_rtDivZeroSub hconf hreg k
  rcases ((rtDivZeroSub Omega mesh k).orthogonalProjectionOnto u).2 with ⟨w, hw, hw_eq⟩
  have heq : projDivZero k hconf hreg u = w := by
    unfold projDivZero
    exact Subtype.ext hw_eq.symm
  rwa [heq]

private lemma inner_sub_projDivZero {k : ℕ} {Omega : Opens Vec2}
    {mesh : Finset (Affine.Triangle ℝ Vec2)}
    (hconf : IsConformingTriangulation2D (Omega : Set Vec2) mesh)
    (hreg : IsRegularOpen (Omega : Set Vec2)) (u : HDiv2D Omega)
    {φ₀ : globalRTSpace Omega mesh k} (hφ₀ : φ₀ ∈ globalRTDivZeroSpace Omega mesh k) :
    ⟪u - (projDivZero k hconf hreg u : HDiv2D Omega), φ₀.1⟫_ℝ = 0 := by
  have hc : CompleteSpace (rtDivZeroSub Omega mesh k) :=
    instCompleteSpace_rtDivZeroSub hconf hreg k
  have hmem : φ₀.1 ∈ rtDivZeroSub Omega mesh k := ⟨φ₀, hφ₀, rfl⟩
  have hcoe : (projDivZero k hconf hreg u : HDiv2D Omega) =
      (rtDivZeroSub Omega mesh k).starProjection u := by
    unfold projDivZero; rfl
  rw [hcoe]
  exact ((rtDivZeroSub Omega mesh k).mem_orthogonal' _).mp
    ((rtDivZeroSub Omega mesh k).sub_starProjection_mem_orthogonal u) φ₀.1 hmem

/-- **Conforming $H(\mathrm{div}; \Omega)$ Raviart–Thomas projection $\mathbb{Q}_h$**
(`\label{def:ss-hdiv-rt-proj}`): bounded linear projection
`hDivRTProjL k hconf hreg hOb : HDiv2D Omega →L[ℝ] globalRTSpace Omega mesh k` preserving
elementwise $\mathcal{P}_k(T)$-divergence moments and minimizing $[L^2(\Omega)]^2$ error among all
such elements of `globalRTSpace Omega mesh k`. -/
@[irreducible]
def hDivRTProjL (k : ℕ) {Omega : Opens Vec2} {mesh : Finset (Affine.Triangle ℝ Vec2)}
    (hconf : IsConformingTriangulation2D (Omega : Set Vec2) mesh)
    (hreg : IsRegularOpen (Omega : Set Vec2)) (hOb : IsBounded (Omega : Set Vec2)) :
    HDiv2D Omega →L[ℝ] globalRTSpace Omega mesh k :=
  let lift := rtLiftInterp k hconf hreg hOb
  lift + (projDivZero k hconf hreg).comp
    (ContinuousLinearMap.id ℝ (HDiv2D Omega) - (globalRTSpace Omega mesh k).subtypeL.comp lift)

private lemma hDivRTProjL_apply (k : ℕ) {Omega : Opens Vec2}
    {mesh : Finset (Affine.Triangle ℝ Vec2)}
    (hconf : IsConformingTriangulation2D (Omega : Set Vec2) mesh)
    (hreg : IsRegularOpen (Omega : Set Vec2)) (hOb : IsBounded (Omega : Set Vec2))
    (τ : HDiv2D Omega) :
    hDivRTProjL k hconf hreg hOb τ =
      rtLiftInterp k hconf hreg hOb τ +
        projDivZero k hconf hreg (τ - (rtLiftInterp k hconf hreg hOb τ).1) := by
  unfold hDivRTProjL; rfl

private lemma hDivRTProjL_sub_rtLiftInterp_mem (k : ℕ) {Omega : Opens Vec2}
    {mesh : Finset (Affine.Triangle ℝ Vec2)}
    (hconf : IsConformingTriangulation2D (Omega : Set Vec2) mesh)
    (hreg : IsRegularOpen (Omega : Set Vec2)) (hOb : IsBounded (Omega : Set Vec2))
    (τ : HDiv2D Omega) :
    hDivRTProjL k hconf hreg hOb τ - rtLiftInterp k hconf hreg hOb τ ∈
      globalRTDivZeroSpace Omega mesh k := by
  rw [hDivRTProjL_apply, add_sub_cancel_left]
  exact projDivZero_mem hconf hreg _

/-- **Elementwise $\mathcal{P}_k$-divergence preservation of $\mathbb{Q}_h$** (`\label{key}`):
for every `τ : HDiv2D Omega`, `T ∈ mesh`, and `q ∈ Module.polyFunSubmodule Vec2 k`,
`∫ x in openTriangle T, HDiv2D.div (hDivRTProjL k hconf hreg hOb τ).1 x * q x =
∫ x in openTriangle T, HDiv2D.div τ x * q x`. -/
theorem setIntegral_div_hDivRTProjL_mul (k : ℕ) {Omega : Opens Vec2}
    {mesh : Finset (Affine.Triangle ℝ Vec2)}
    (hconf : IsConformingTriangulation2D (Omega : Set Vec2) mesh)
    (hreg : IsRegularOpen (Omega : Set Vec2)) (hOb : IsBounded (Omega : Set Vec2))
    (τ : HDiv2D Omega) {T : Affine.Triangle ℝ Vec2} (hT : T ∈ mesh)
    {q : Vec2 → ℝ} (hq : q ∈ Module.polyFunSubmodule Vec2 k) :
    ∫ x in openTriangle T, HDiv2D.div (hDivRTProjL k hconf hreg hOb τ).1 x * q x =
      ∫ x in openTriangle T, HDiv2D.div τ x * q x := by
  have hzero := div_eq_zero_of_mem_globalRTDivZeroSpace hconf hreg
    (hDivRTProjL_sub_rtLiftInterp_mem k hconf hreg hOb τ)
  have hdiv_eq : HDiv2D.div (hDivRTProjL k hconf hreg hOb τ).1 =
      HDiv2D.div (rtLiftInterp k hconf hreg hOb τ).1 := by
    have h1 : HDiv2D.div (hDivRTProjL k hconf hreg hOb τ).1 -
        HDiv2D.div (rtLiftInterp k hconf hreg hOb τ).1 = 0 := by
      rw [← map_sub]; exact hzero
    exact sub_eq_zero.mp h1
  have hlift := setIntegral_div_globalRTInterpL_mul k hconf hreg
    (fun j ↦ weakPoissonCoordL Omega hOb j (HDiv2D.div τ)) hT hq
  have hpot : ofCoordW1p (weakPoissonCoordL Omega hOb 0 (HDiv2D.div τ))
      (weakPoissonCoordL Omega hOb 1 (HDiv2D.div τ)) =
      weakPoissonLiftingL Omega hOb (HDiv2D.div τ) :=
    (weakPoissonLiftingL_apply Omega hOb (HDiv2D.div τ)).symm
  rw [hdiv_eq, rtLiftInterp_apply, hlift, hpot, div_weakPoissonLiftingL]

/-- **$[L^2(\Omega)]^2$-orthogonality of $\tau - \mathbb{Q}_h \tau$ against
$\mathrm{RT}_k^0(\mathcal{T}_h)$**: for every `φ₀ ∈ globalRTDivZeroSpace Omega mesh k`,
`⟪HDiv2D.val τ - HDiv2D.val (hDivRTProjL k hconf hreg hOb τ).1, HDiv2D.val φ₀.1⟫_ℝ = 0`. -/
theorem inner_val_hDivRTProjL_eq (k : ℕ) {Omega : Opens Vec2}
    {mesh : Finset (Affine.Triangle ℝ Vec2)}
    (hconf : IsConformingTriangulation2D (Omega : Set Vec2) mesh)
    (hreg : IsRegularOpen (Omega : Set Vec2)) (hOb : IsBounded (Omega : Set Vec2))
    (τ : HDiv2D Omega) {φ₀ : globalRTSpace Omega mesh k}
    (hφ₀ : φ₀ ∈ globalRTDivZeroSpace Omega mesh k) :
    ⟪HDiv2D.val τ - HDiv2D.val (hDivRTProjL k hconf hreg hOb τ).1, HDiv2D.val φ₀.1⟫_ℝ = 0 := by
  have hsub_eq : τ - (hDivRTProjL k hconf hreg hOb τ).1 =
      (τ - (rtLiftInterp k hconf hreg hOb τ).1) -
        (projDivZero k hconf hreg (τ - (rtLiftInterp k hconf hreg hOb τ).1) : HDiv2D Omega) := by
    rw [hDivRTProjL_apply]
    exact (congrArg (τ - ·) (Submodule.coe_add _ _)).trans (sub_add_eq_sub_sub _ _ _)
  have hhd_eq : ⟪τ - (hDivRTProjL k hconf hreg hOb τ).1, φ₀.1⟫_ℝ = 0 := by
    rw [hsub_eq]
    exact inner_sub_projDivZero hconf hreg (τ - (rtLiftInterp k hconf hreg hOb τ).1) hφ₀
  have hdiv0 := div_eq_zero_of_mem_globalRTDivZeroSpace hconf hreg hφ₀
  have hinner := HDiv2D.inner_eq_inner_val_add_inner_div
    (τ - (hDivRTProjL k hconf hreg hOb τ).1) φ₀.1
  have hdiv_zero :
      ⟪HDiv2D.div (τ - (hDivRTProjL k hconf hreg hOb τ).1), HDiv2D.div φ₀.1⟫_ℝ = 0 :=
    (congrArg (fun d : Lp ℝ 2 (volume.restrict (Omega : Set Vec2)) ↦
        ⟪HDiv2D.div (τ - (hDivRTProjL k hconf hreg hOb τ).1), d⟫_ℝ) hdiv0).trans
      (inner_zero_right _)
  have hv : HDiv2D.val (τ - (hDivRTProjL k hconf hreg hOb τ).1) =
      HDiv2D.val τ - HDiv2D.val (hDivRTProjL k hconf hreg hOb τ).1 :=
    HDiv2D.val.map_sub _ _
  have hval_inner : ⟪HDiv2D.val τ - HDiv2D.val (hDivRTProjL k hconf hreg hOb τ).1,
        HDiv2D.val φ₀.1⟫_ℝ =
      ⟪HDiv2D.val (τ - (hDivRTProjL k hconf hreg hOb τ).1), HDiv2D.val φ₀.1⟫_ℝ :=
    congrArg (fun v : Lp Vec2 2 (volume.restrict (Omega : Set Vec2)) ↦
      ⟪v, HDiv2D.val φ₀.1⟫_ℝ) hv.symm
  exact hval_inner.trans <|
    (add_zero _).symm.trans <|
      (congrArg (_ + ·) hdiv_zero.symm).trans <|
        hinner.symm.trans hhd_eq

/-- **Best $[L^2(\Omega)]^2$-approximation property of $\mathbb{Q}_h$**: for every
`w ∈ globalRTSpace Omega mesh k` matching the elementwise $\mathcal{P}_k$-divergence moments of `τ`,
`‖HDiv2D.val τ - HDiv2D.val (hDivRTProjL k hconf hreg hOb τ).1‖ ≤
‖HDiv2D.val τ - HDiv2D.val w.1‖`. -/
theorem norm_val_sub_hDivRTProjL_le (k : ℕ) {Omega : Opens Vec2}
    {mesh : Finset (Affine.Triangle ℝ Vec2)}
    (hconf : IsConformingTriangulation2D (Omega : Set Vec2) mesh)
    (hreg : IsRegularOpen (Omega : Set Vec2)) (hOb : IsBounded (Omega : Set Vec2))
    (τ : HDiv2D Omega) (w : globalRTSpace Omega mesh k)
    (hdiv : ∀ T ∈ mesh, ∀ q : Vec2 → ℝ, q ∈ Module.polyFunSubmodule Vec2 k →
      ∫ x in openTriangle T, HDiv2D.div w.1 x * q x =
        ∫ x in openTriangle T, HDiv2D.div τ x * q x) :
    ‖HDiv2D.val τ - HDiv2D.val (hDivRTProjL k hconf hreg hOb τ).1‖ ≤
      ‖HDiv2D.val τ - HDiv2D.val w.1‖ := by
  have hsub : ∀ T ∈ mesh, openTriangle T ⊆ (Omega : Set Vec2) :=
    fun _ hT ↦ openTriangle_subset_of_isConformingTriangulation2D hconf hreg hT
  have hdiff_mem : hDivRTProjL k hconf hreg hOb τ - w ∈ globalRTDivZeroSpace Omega mesh k := by
    refine (mem_globalRTDivZeroSpace_iff hconf hreg).mpr fun T hT q hq ↦ ?_
    have h1 := inner_lpIndPoly_eq Omega (hsub T hT) ⟨q, hq⟩
      (HDiv2D.div (hDivRTProjL k hconf hreg hOb τ).1)
    have h2 := inner_lpIndPoly_eq Omega (hsub T hT) ⟨q, hq⟩ (HDiv2D.div w.1)
    have h0 := inner_lpIndPoly_eq Omega (hsub T hT) ⟨q, hq⟩
      (HDiv2D.div (hDivRTProjL k hconf hreg hOb τ - w).1)
    have hlin : ⟪lpIndPoly Omega T ⟨q, hq⟩,
          HDiv2D.div (hDivRTProjL k hconf hreg hOb τ - w).1⟫_ℝ =
        ⟪lpIndPoly Omega T ⟨q, hq⟩, HDiv2D.div (hDivRTProjL k hconf hreg hOb τ).1⟫_ℝ -
          ⟪lpIndPoly Omega T ⟨q, hq⟩, HDiv2D.div w.1⟫_ℝ := by
      have hm : HDiv2D.div (hDivRTProjL k hconf hreg hOb τ - w).1 =
          HDiv2D.div (hDivRTProjL k hconf hreg hOb τ).1 - HDiv2D.div w.1 :=
        (congrArg HDiv2D.div (Submodule.coe_sub _ _ _)).trans (HDiv2D.div.map_sub _ _)
      exact (congrArg (fun x : Lp ℝ 2 (volume.restrict (Omega : Set Vec2)) ↦
          ⟪lpIndPoly Omega T ⟨q, hq⟩, x⟫_ℝ) hm).trans
        (inner_sub_right (𝕜 := ℝ) (E := Lp ℝ 2 (volume.restrict (Omega : Set Vec2)))
          (lpIndPoly Omega T ⟨q, hq⟩) (HDiv2D.div (hDivRTProjL k hconf hreg hOb τ).1)
          (HDiv2D.div w.1))
    exact h0.symm.trans <| hlin.trans <|
      (congrArg₂ (· - ·)
        (h1.trans (setIntegral_div_hDivRTProjL_mul k hconf hreg hOb τ hT hq))
        (h2.trans (hdiv T hT q hq))).trans (sub_self _)
  have horth := inner_val_hDivRTProjL_eq k hconf hreg hOb τ hdiff_mem
  have hm_val : HDiv2D.val (hDivRTProjL k hconf hreg hOb τ - w).1 =
      HDiv2D.val (hDivRTProjL k hconf hreg hOb τ).1 - HDiv2D.val w.1 :=
    (congrArg HDiv2D.val (Submodule.coe_sub _ _ _)).trans (HDiv2D.val.map_sub _ _)
  have hsplit : HDiv2D.val τ - HDiv2D.val w.1 =
      (HDiv2D.val τ - HDiv2D.val (hDivRTProjL k hconf hreg hOb τ).1) +
        HDiv2D.val (hDivRTProjL k hconf hreg hOb τ - w).1 :=
    ((congrArg ((HDiv2D.val τ - HDiv2D.val (hDivRTProjL k hconf hreg hOb τ).1) + ·) hm_val).trans
      (sub_add_sub_cancel _ _ _)).symm
  have hpyth_sq : ‖(HDiv2D.val τ - HDiv2D.val (hDivRTProjL k hconf hreg hOb τ).1) +
        HDiv2D.val (hDivRTProjL k hconf hreg hOb τ - w).1‖ ^ 2 =
      ‖HDiv2D.val τ - HDiv2D.val (hDivRTProjL k hconf hreg hOb τ).1‖ ^ 2 +
        ‖HDiv2D.val (hDivRTProjL k hconf hreg hOb τ - w).1‖ ^ 2 :=
    (sq _).trans ((norm_add_sq_eq_norm_sq_add_norm_sq_real horth).trans
      (congrArg₂ (· + ·) (sq _).symm (sq _).symm))
  exact le_of_sq_le_sq
    ((le_add_of_nonneg_right (sq_nonneg _)).trans_eq
      (hpyth_sq.symm.trans
        (congrArg (fun x : Lp Vec2 2 (volume.restrict (Omega : Set Vec2)) ↦ ‖x‖ ^ 2)
          hsplit.symm)))
    (norm_nonneg _)

/-- **Optimal $O(h^m)$ $[L^2(\Omega)]^2$ approximation bound for $\mathbb{Q}_h$**
(`\label{thm:ss-hdiv-rt-proj-approx}` (1)): for `1 ≤ m ≤ k + 1` and `σ > 0`, there exists `C > 0`
such that on every `σ`-shape-regular conforming triangulation `mesh`,
`‖HDiv2D.val (ofCoordW1p τ1) - HDiv2D.val (hDivRTProjL k hconf hreg hOb (ofCoordW1p τ1)).1‖ ≤
C * meshSize mesh hne ^ m * √(|τ 0|_{W^{m,2}(Ω)}^2 + |τ 1|_{W^{m,2}(Ω)}^2)`. -/
theorem exists_hDivRTProjL_approx_bound (k m : ℕ) (hm : 1 ≤ m) (hmk : m ≤ k + 1)
    {σ : ℝ} (hσ : 0 < σ) :
    ∃ C > 0, ∀ {Omega : Opens Vec2} {mesh : Finset (Affine.Triangle ℝ Vec2)}
      (hconf : IsConformingTriangulation2D (Omega : Set Vec2) mesh)
      (hreg : IsRegularOpen (Omega : Set Vec2))
      (hOb : IsBounded (Omega : Set Vec2)) (hne : mesh.Nonempty),
      IsShapeRegularMesh σ mesh →
      ∀ τ : Fin 2 → TauCeti.Wkp volume Omega 2 m,
        let τH : HDiv2D Omega :=
          ofCoordW1p (lowerOrderN Omega hm (τ 0)) (lowerOrderN Omega hm (τ 1))
        ‖HDiv2D.val τH - HDiv2D.val (hDivRTProjL k hconf hreg hOb τH).1‖ ≤
          C * meshSize mesh hne ^ m *
            Real.sqrt (sobolevSeminorm Omega m m le_rfl (τ 0) ^ 2 +
              sobolevSeminorm Omega m m le_rfl (τ 1) ^ 2) := by
  obtain ⟨C, hC, hrt⟩ := exists_global_rtInterp_approx_bound k m hm hmk hσ
  refine ⟨C, hC, fun {Omega mesh} hconf hreg hOb hne hmesh τ ↦ ?_⟩
  dsimp only
  let τ1 : Fin 2 → TauCeti.W1p volume Omega 2 := fun j ↦ lowerOrderN Omega hm (τ j)
  let τH : HDiv2D Omega := ofCoordW1p (τ1 0) (τ1 1)
  have hbest := norm_val_sub_hDivRTProjL_le k hconf hreg hOb τH (globalRTInterpL k hconf hreg τ1)
    (fun T hT q hq ↦ setIntegral_div_globalRTInterpL_mul k hconf hreg τ1 hT hq)
  exact hbest.trans (hrt hconf hreg hne hmesh τ)

/-- **Optimal $O(h^m)$ $[L^2(\Omega)]^2$ gradient approximation bound for $\mathbb{Q}_h(\nabla u)$**
(`\label{thm:ss-hdiv-rt-proj-approx}` (2)): for `1 ≤ m ≤ k + 1` and `σ > 0`, there exists `C > 0`
such that on every `σ`-shape-regular conforming triangulation `mesh` and every
`u : TauCeti.Wkp volume Omega 2 (m + 1)`,
`‖HDiv2D.val (gradWkpTwoHDiv2DL Omega u2) -
  HDiv2D.val (hDivRTProjL k hconf hreg hOb (gradWkpTwoHDiv2DL Omega u2)).1‖ ≤
C * meshSize mesh hne ^ m * |u|_{W^{m+1,2}(Ω)}`. -/
theorem exists_hDivRTProjL_gradWkp_approx_bound (k m : ℕ) (hm : 1 ≤ m) (hmk : m ≤ k + 1)
    {σ : ℝ} (hσ : 0 < σ) :
    ∃ C > 0, ∀ {Omega : Opens Vec2} {mesh : Finset (Affine.Triangle ℝ Vec2)}
      (hconf : IsConformingTriangulation2D (Omega : Set Vec2) mesh)
      (hreg : IsRegularOpen (Omega : Set Vec2))
      (hOb : IsBounded (Omega : Set Vec2)) (hne : mesh.Nonempty),
      IsShapeRegularMesh σ mesh →
      ∀ u : TauCeti.Wkp volume Omega 2 (m + 1),
        ‖HDiv2D.val (gradWkpTwoHDiv2DL Omega (lowerOrderN Omega (by omega : 2 ≤ m + 1) u)) -
            HDiv2D.val (hDivRTProjL k hconf hreg hOb
              (gradWkpTwoHDiv2DL Omega (lowerOrderN Omega (by omega : 2 ≤ m + 1) u))).1‖ ≤
          C * meshSize mesh hne ^ m * sobolevSeminorm Omega (m + 1) (m + 1) le_rfl u := by
  obtain ⟨C, hC, hq⟩ := exists_hDivRTProjL_approx_bound k m hm hmk hσ
  refine ⟨Real.sqrt 2 * C, by positivity, fun {Omega mesh} hconf hreg hOb hne hmesh u ↦ ?_⟩
  let τ : Fin 2 → TauCeti.Wkp volume Omega 2 m := fun j ↦ coordGradWkpL Omega m j u
  have hlo_eq (j : Fin 2) :
      lowerOrderN Omega hm (τ j) =
        coordGradW1pL Omega j (lowerOrderN Omega (by omega : 2 ≤ m + 1) u) :=
    lowerOrderN_one_coordGradWkpL hm j u
  have hH_eq : ofCoordW1p (lowerOrderN Omega hm (τ 0)) (lowerOrderN Omega hm (τ 1)) =
      gradWkpTwoHDiv2DL Omega (lowerOrderN Omega (by omega : 2 ≤ m + 1) u) :=
    (congrArg₂ ofCoordW1p (hlo_eq 0) (hlo_eq 1)).trans (gradWkpTwoHDiv2DL_apply Omega _).symm
  have hbd0 := hq hconf hreg hOb hne hmesh τ
  dsimp only at hbd0
  have hbd : ‖HDiv2D.val (gradWkpTwoHDiv2DL Omega (lowerOrderN Omega (by omega : 2 ≤ m + 1) u)) -
        HDiv2D.val (hDivRTProjL k hconf hreg hOb
          (gradWkpTwoHDiv2DL Omega (lowerOrderN Omega (by omega : 2 ≤ m + 1) u))).1‖ ≤
      C * meshSize mesh hne ^ m *
        Real.sqrt (sobolevSeminorm Omega m m le_rfl (τ 0) ^ 2 +
          sobolevSeminorm Omega m m le_rfl (τ 1) ^ 2) :=
    (congrArg (fun x : HDiv2D Omega ↦
      ‖HDiv2D.val x - HDiv2D.val (hDivRTProjL k hconf hreg hOb x).1‖ ≤ _) hH_eq).mp hbd0
  have hs0 : sobolevSeminorm Omega m m le_rfl (τ 0) ^ 2 ≤
      sobolevSeminorm Omega (m + 1) (m + 1) le_rfl u ^ 2 :=
    pow_le_pow_left₀ (sobolevSeminorm_nonneg _ _ _ _ _)
      (sobolevSeminorm_coordGradWkpL_le Omega le_rfl 0 u) 2
  have hs1 : sobolevSeminorm Omega m m le_rfl (τ 1) ^ 2 ≤
      sobolevSeminorm Omega (m + 1) (m + 1) le_rfl u ^ 2 :=
    pow_le_pow_left₀ (sobolevSeminorm_nonneg _ _ _ _ _)
      (sobolevSeminorm_coordGradWkpL_le Omega le_rfl 1 u) 2
  have hsum : sobolevSeminorm Omega m m le_rfl (τ 0) ^ 2 +
      sobolevSeminorm Omega m m le_rfl (τ 1) ^ 2 ≤
      2 * sobolevSeminorm Omega (m + 1) (m + 1) le_rfl u ^ 2 :=
    (add_le_add hs0 hs1).trans_eq (two_mul _).symm
  have hsqrt : Real.sqrt (sobolevSeminorm Omega m m le_rfl (τ 0) ^ 2 +
        sobolevSeminorm Omega m m le_rfl (τ 1) ^ 2) ≤
      Real.sqrt 2 * sobolevSeminorm Omega (m + 1) (m + 1) le_rfl u :=
    (Real.sqrt_le_sqrt hsum).trans_eq
      ((Real.sqrt_mul zero_le_two _).trans
        (congrArg (Real.sqrt 2 * ·) (Real.sqrt_sq (sobolevSeminorm_nonneg _ _ _ _ _))))
  exact hbd.trans <|
    (mul_le_mul_of_nonneg_left hsqrt
      (mul_nonneg hC.le (pow_nonneg (meshSize_pos hne).le _))).trans_eq (by ring)

end GlobalRTProj

end FiniteElement.SimplicialSobolev

end
