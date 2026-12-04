module

public import PaperLib.NumericalAnalysis.FiniteElement.HyperrectangleSobolev.Basic
public import PaperLib.NumericalAnalysis.FiniteElement.HyperrectangleSobolev.Approximation
public import PaperLib.Analysis.ConvexPolyhedronSobolev.FacetRegularity
public import PaperLib.Analysis.ConvexPolyhedronSobolev.FacetTrace
public import PaperLib.Analysis.PDE.Biharmonic

import TauCeti.Analysis.Sobolev.Wkp.LineDeriv
import TauCeti.Analysis.Sobolev.Wkp.Laplacian
import TauCeti.Geometry.Euclidean.Volume.Measure
import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreservingEquiv

/-!
# Weak Derivatives, Side Traces, and Sobolev Green Identities on Hyperrectangles

Develops weak directional derivatives (`wkpLineDeriv`), coordinate weak partial derivatives
(`wkpPartialDeriv`, `wkpPartialDerivList`), and the weak Laplacian (`wkpLaplacian`) on
higher-order Hilbertian Sobolev spaces `TauCeti.Wkp volume U 2 m`, establishes isometric
one-dimensional parameterizations (`boxSideEmbed`) and `L^2` side trace operators (`boxSideTrace`)
for open rectangles `openBox a b` in `EuclideanSpace ℝ (Fin 2)` together with inter-element trace
continuity and subbox zero-trace inheritance, and proves Sobolev integration by parts as well as
Green's first and second identities on `openBox a b`.

## Main declarations
- `FiniteElement.wkpLineDeriv`, `FiniteElement.wkpLineDerivL`, `FiniteElement.wkpPartialDeriv`,
  `FiniteElement.wkpPartialDerivL`, `FiniteElement.wkpPartialDerivList`,
  `FiniteElement.wkpLaplacian`, `FiniteElement.wkpLaplacianL`
- `FiniteElement.norm_value_zero_wkpPartialDerivList_le_sobolevSeminorm`,
  `FiniteElement.value_wkpPartialDeriv_ae_of_contDiffOn`,
  `FiniteElement.value_wkpLaplacian_ae_of_contDiffOn`,
  `FiniteElement.trace_iteratedGradient_ae_eq_value_wkpLaplacian`
- `FiniteElement.finTwoOther`, `FiniteElement.boxSideToSum`, `FiniteElement.boxSideNormal`,
  `FiniteElement.boxSideEmbed`, `FiniteElement.openBox_eq_polyhedronBox`,
  `FiniteElement.image_Icc_boxSideEmbed_eq_polyhedronFacet`,
  `FiniteElement.measurePreserving_boxSideEmbed`
- `FiniteElement.boxSideTrace`, `FiniteElement.boxSideTrace_ae_eq_of_continuousOn`,
  `FiniteElement.setIntegral_polyhedronFacet_eq_setIntegral_Ioo`,
  `FiniteElement.boxSideTrace_adjacent_eq`, `FiniteElement.boxSideTrace_adjacent_ae_eq`,
  `FiniteElement.boxSideTrace_subbox_eq_zero`
- `FiniteElement.setIntegral_openBox_partialDeriv_mul_add_mul_wkpPartialDeriv`,
  `FiniteElement.setIntegral_openBox_partialDeriv_mul_add_mul_wkpPartialDeriv_sub`,
  `FiniteElement.setIntegral_openBox_grad_inner`,
  `FiniteElement.setIntegral_openBox_wkpLaplacian_mul`
-/

public section

noncomputable section

open Bornology Filter InnerProductSpace Laplacian MeasureTheory Module PaperLib.Analysis.PDE Set
  TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient NNReal RealInnerProductSpace Topology

namespace FiniteElement

/-! ### Part 1: Weak Directional/Coordinate Derivatives and Weak Laplacian on `TauCeti.Wkp` -/

section WeakDerivatives

variable {n : ℕ} {U : Opens (EuclideanSpace ℝ (Fin n))}

private def contractIteratedGradientL {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (v : E) :
    (j : ℕ) → TauCeti.IteratedGradient E (j + 1) →L[ℝ] TauCeti.IteratedGradient E j
  | 0 =>
      LinearMap.mkContinuous
        { toFun := fun A : E →L[ℝ] E ↦ ContinuousLinearMap.adjoint A v
          map_add' := fun A B ↦ by simp
          map_smul' := fun c A ↦ by simp }
        ‖v‖ (fun A ↦ by
          calc ‖ContinuousLinearMap.adjoint A v‖
              ≤ ‖ContinuousLinearMap.adjoint A‖ * ‖v‖ :=
                (ContinuousLinearMap.adjoint A).le_opNorm v
            _ = ‖v‖ * ‖A‖ := by rw [ContinuousLinearMap.adjoint.norm_map, mul_comm])
  | j + 1 => ContinuousLinearMap.compL ℝ E _ _ (contractIteratedGradientL v j)

private theorem norm_contractIteratedGradientL_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (v : E) :
    ∀ j : ℕ, ‖contractIteratedGradientL v j‖ ≤ ‖v‖
  | 0 => LinearMap.mkContinuous_norm_le _ (norm_nonneg v) _
  | j + 1 =>
      ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg v) fun A ↦ by
        change ‖(contractIteratedGradientL v j).comp A‖ ≤ ‖v‖ * ‖A‖
        exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul_of_nonneg_right (norm_contractIteratedGradientL_le v j) (norm_nonneg A))

private theorem inner_contractIteratedGradientL_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (v : E) (A : E →L[ℝ] E) (h : E) :
    ⟪contractIteratedGradientL v 0 A, h⟫_ℝ = ⟪v, A h⟫_ℝ :=
  ContinuousLinearMap.adjoint_inner_left A h v

/-- Weak directional derivative `∂_v u ∈ W^{m, 2}(U)` of `u ∈ W^{m + 1, 2}(U)` along `v`. -/
def wkpLineDeriv (m : ℕ) (u : TauCeti.Wkp volume U 2 (m + 1))
    (v : EuclideanSpace ℝ (Fin n)) : TauCeti.Wkp volume U 2 m :=
  (TauCeti.Wkp.exists_hasWeakLineDerivOn_value m u v).choose

/-- The value of `wkpLineDeriv m u v` is the weak directional derivative of `Wkp.value (m + 1) u`
  in direction `v` on `U`. -/
theorem hasWeakLineDerivOn_wkpLineDeriv (m : ℕ) (u : TauCeti.Wkp volume U 2 (m + 1))
    (v : EuclideanSpace ℝ (Fin n)) :
    TauCeti.HasWeakLineDerivOn volume U (TauCeti.Wkp.value (m + 1) u)
      (TauCeti.Wkp.value m (wkpLineDeriv m u v)) v :=
  (TauCeti.Wkp.exists_hasWeakLineDerivOn_value m u v).choose_spec

/-- Uniqueness of `wkpLineDeriv` from `HasWeakLineDerivOn`. -/
theorem eq_wkpLineDeriv {m : ℕ} {u : TauCeti.Wkp volume U 2 (m + 1)}
    {v : EuclideanSpace ℝ (Fin n)} {d : TauCeti.Wkp volume U 2 m}
    (hd : TauCeti.HasWeakLineDerivOn volume U (TauCeti.Wkp.value (m + 1) u)
      (TauCeti.Wkp.value m d) v) :
    d = wkpLineDeriv m u v :=
  TauCeti.Wkp.ext m (Lp.ext (hd.ae_eq (hasWeakLineDerivOn_wkpLineDeriv m u v)))

/-- Weak directional derivative of the zero Sobolev element vanishes. -/
@[simp, grind =]
theorem wkpLineDeriv_zero (m : ℕ) (v : EuclideanSpace ℝ (Fin n)) :
    wkpLineDeriv m (0 : TauCeti.Wkp volume U 2 (m + 1)) v = 0 := by
  symm; refine eq_wkpLineDeriv ?_
  have h0 : ∀ k, TauCeti.Wkp.value k (0 : TauCeti.Wkp volume U 2 k) = 0 := fun k ↦ by
    simpa only [← TauCeti.Wkp.valueL_apply] using map_zero (TauCeti.Wkp.valueL k)
  rw [h0 (m + 1), h0 m]
  exact (TauCeti.hasWeakLineDerivOn_zero.congr_ae
    (Filter.EventuallyEq.symm (Lp.coeFn_zero ℝ 2 _))).congr_ae_deriv
      (Filter.EventuallyEq.symm (Lp.coeFn_zero ℝ 2 _))

/-- Additivity of `wkpLineDeriv` in the Sobolev argument. -/
@[grind =]
theorem wkpLineDeriv_add (m : ℕ) (u₁ u₂ : TauCeti.Wkp volume U 2 (m + 1))
    (v : EuclideanSpace ℝ (Fin n)) :
    wkpLineDeriv m (u₁ + u₂) v = wkpLineDeriv m u₁ v + wkpLineDeriv m u₂ v := by
  symm; refine eq_wkpLineDeriv ?_
  rw [TauCeti.Wkp.value_add, TauCeti.Wkp.value_add]
  exact (((hasWeakLineDerivOn_wkpLineDeriv m u₁ v).add
    (hasWeakLineDerivOn_wkpLineDeriv m u₂ v)).congr_ae
      (Filter.EventuallyEq.symm (Lp.coeFn_add _ _))).congr_ae_deriv
        (Filter.EventuallyEq.symm (Lp.coeFn_add _ _))

/-- Scalar homogeneity of `wkpLineDeriv` in the Sobolev argument. -/
@[grind =]
theorem wkpLineDeriv_smul (m : ℕ) (c : ℝ) (u : TauCeti.Wkp volume U 2 (m + 1))
    (v : EuclideanSpace ℝ (Fin n)) :
    wkpLineDeriv m (c • u) v = c • wkpLineDeriv m u v := by
  symm; refine eq_wkpLineDeriv ?_
  rw [TauCeti.Wkp.value_smul, TauCeti.Wkp.value_smul]
  exact (((hasWeakLineDerivOn_wkpLineDeriv m u v).const_smul c).congr_ae
    (Filter.EventuallyEq.symm (Lp.coeFn_smul c _))).congr_ae_deriv
      (Filter.EventuallyEq.symm (Lp.coeFn_smul c _))

/-- Compatibility of `wkpLineDeriv` with subtraction. -/
@[grind =]
theorem wkpLineDeriv_sub (m : ℕ) (u₁ u₂ : TauCeti.Wkp volume U 2 (m + 1))
    (v : EuclideanSpace ℝ (Fin n)) :
    wkpLineDeriv m (u₁ - u₂) v = wkpLineDeriv m u₁ v - wkpLineDeriv m u₂ v := by
  have hneg : ∀ w : TauCeti.Wkp volume U 2 (m + 1),
      wkpLineDeriv m (-w) v = -wkpLineDeriv m w v := fun w ↦ by
    simpa using wkpLineDeriv_smul m (-1 : ℝ) w v
  rw [sub_eq_add_neg, wkpLineDeriv_add, hneg, ← sub_eq_add_neg]

/-- Compatibility of `wkpLineDeriv` with finite sums. -/
theorem wkpLineDeriv_sum {ι : Type*} (s : Finset ι) (m : ℕ)
    (u : ι → TauCeti.Wkp volume U 2 (m + 1)) (v : EuclideanSpace ℝ (Fin n)) :
    wkpLineDeriv m (∑ j ∈ s, u j) v = ∑ j ∈ s, wkpLineDeriv m (u j) v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, wkpLineDeriv_add, ih, Finset.sum_insert ha]

/-- Commutation of `wkpLineDeriv` with `TauCeti.Wkp.lowerOrder`. -/
theorem lowerOrder_wkpLineDeriv (m : ℕ) (u : TauCeti.Wkp volume U 2 (m + 2))
    (v : EuclideanSpace ℝ (Fin n)) :
    TauCeti.Wkp.lowerOrder m (wkpLineDeriv (m + 1) u v) =
      wkpLineDeriv m (TauCeti.Wkp.lowerOrder (m + 1) u) v := by
  refine eq_wkpLineDeriv ?_
  rw [← TauCeti.Wkp.value_succ (m + 1) u, ← TauCeti.Wkp.value_succ m (wkpLineDeriv (m + 1) u v)]
  exact hasWeakLineDerivOn_wkpLineDeriv (m + 1) u v

/-- Commutation of `wkpLineDeriv` with iterated order restriction `lowerOrderN`. -/
theorem lowerOrderN_wkpLineDeriv {k m : ℕ} (hkm : k ≤ m)
    (u : TauCeti.Wkp volume U 2 (m + 1)) (v : EuclideanSpace ℝ (Fin n)) :
    lowerOrderN U hkm (wkpLineDeriv m u v) =
      wkpLineDeriv k (lowerOrderN U (Nat.succ_le_succ hkm) u) v := by
  refine eq_wkpLineDeriv ?_
  rw [value_lowerOrderN, value_lowerOrderN]
  exact hasWeakLineDerivOn_wkpLineDeriv m u v

/-- Commutation of `wkpLineDeriv` with open-subdomain restriction `TauCeti.Wkp.restrictL`. -/
theorem restrictL_wkpLineDeriv {U₁ U₂ : Opens (EuclideanSpace ℝ (Fin n))} (hU : U₁ ≤ U₂)
    (m : ℕ) (u : TauCeti.Wkp volume U₂ 2 (m + 1)) (v : EuclideanSpace ℝ (Fin n)) :
    TauCeti.Wkp.restrictL hU m (wkpLineDeriv m u v) =
      wkpLineDeriv m (TauCeti.Wkp.restrictL hU (m + 1) u) v :=
  eq_wkpLineDeriv ((((hasWeakLineDerivOn_wkpLineDeriv m u v).mono hU).congr_ae
    (Filter.EventuallyEq.symm (TauCeti.Wkp.value_restrictL_ae hU (m + 1) u))).congr_ae_deriv
      (Filter.EventuallyEq.symm (TauCeti.Wkp.value_restrictL_ae hU m (wkpLineDeriv m u v))))

/-- At first order (`m = 0`), `wkpLineDeriv 0 u v` agrees a.e. on `U` with `⟪∇ u x, v⟫_ℝ`. -/
theorem value_wkpLineDeriv_zero_ae (u : TauCeti.Wkp volume U 2 1)
    (v : EuclideanSpace ℝ (Fin n)) :
    (TauCeti.Wkp.value 0 (wkpLineDeriv 0 u v) : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[volume.restrict U] fun x ↦ ⟪TauCeti.W1p.gradient u x, v⟫_ℝ := by
  have hg : TauCeti.HasWeakLineDerivOn volume U (TauCeti.Wkp.value 1 u)
      (fun x ↦ ⟪TauCeti.W1p.gradient u x, v⟫_ℝ) v := by
    simpa only [TauCeti.Wkp.iteratedGradient_zero, innerSL_apply_apply] using
      (TauCeti.Wkp.hasWeakFDerivOn_value u).hasWeakLineDerivOn v
  exact (hasWeakLineDerivOn_wkpLineDeriv 0 u v).ae_eq hg

private theorem wkpLineDeriv_zero_eq_compLp (u : TauCeti.Wkp volume U 2 1)
    (v : EuclideanSpace ℝ (Fin n)) :
    wkpLineDeriv 0 u v = (innerSL ℝ v).compLp (TauCeti.Wkp.iteratedGradient 0 u) := by
  apply Lp.ext
  filter_upwards [value_wkpLineDeriv_zero_ae u v,
    (innerSL ℝ v).coeFn_compLp (TauCeti.Wkp.iteratedGradient 0 u)] with x hx1 hx2
  rw [TauCeti.Wkp.value_zero] at hx1
  rw [hx1, hx2, TauCeti.Wkp.iteratedGradient_zero, innerSL_apply_apply, real_inner_comm]

private theorem iteratedGradient_wkpLineDeriv (v : EuclideanSpace ℝ (Fin n)) :
    ∀ (k : ℕ) (u : TauCeti.Wkp volume U 2 (k + 2)),
      TauCeti.Wkp.iteratedGradient k (wkpLineDeriv (k + 1) u v) =
        (contractIteratedGradientL v k).compLp (TauCeti.Wkp.iteratedGradient (k + 1) u)
  | 0, u => by
      set d := wkpLineDeriv 1 u v
      have hval : TauCeti.Wkp.value 1 d = (innerSL ℝ v).compLp
          (TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 u)) := by
        rw [TauCeti.Wkp.value_succ 0 d, lowerOrder_wkpLineDeriv 0 u v,
          TauCeti.Wkp.value_zero, wkpLineDeriv_zero_eq_compLp]
      have hd1 := TauCeti.Wkp.hasWeakFDerivOn_value d; rw [hval] at hd1
      have hd2 : TauCeti.HasWeakFDerivOn volume U
          ((innerSL ℝ v).compLp (TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 u)))
          (fun x ↦ innerSL ℝ
            ((contractIteratedGradientL v 0).compLp (TauCeti.Wkp.iteratedGradient 1 u) x)) := by
        refine (((TauCeti.Wkp.hasWeakFDerivOn_iteratedGradient 0 u).clm_comp
          (innerSL ℝ v)).congr_ae
            (Filter.EventuallyEq.symm ((innerSL ℝ v).coeFn_compLp _))).congr_ae_deriv ?_
        filter_upwards [(contractIteratedGradientL v 0).coeFn_compLp
          (TauCeti.Wkp.iteratedGradient 1 u)] with x hx
        ext h
        rw [ContinuousLinearMap.comp_apply, innerSL_apply_apply, innerSL_apply_apply, hx,
          inner_contractIteratedGradientL_zero]
      apply Lp.ext
      filter_upwards [hd1.ae_eq hd2] with x hx
      exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).injective (by
        ext h
        simpa only [InnerProductSpace.toDual_apply_apply, innerSL_apply_apply] using
          congrArg (fun l : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ ↦ l h) hx)
  | k + 1, u => by
      set d := wkpLineDeriv (k + 2) u v
      have hlow : TauCeti.Wkp.iteratedGradient k (TauCeti.Wkp.lowerOrder (k + 1) d) =
          (contractIteratedGradientL v k).compLp
            (TauCeti.Wkp.iteratedGradient (k + 1) (TauCeti.Wkp.lowerOrder (k + 2) u)) := by
        rw [lowerOrder_wkpLineDeriv (k + 1) u v]
        exact iteratedGradient_wkpLineDeriv v k (TauCeti.Wkp.lowerOrder (k + 2) u)
      have hd1 := TauCeti.Wkp.hasWeakFDerivOn_iteratedGradient k d; rw [hlow] at hd1
      have hd2 : TauCeti.HasWeakFDerivOn volume U
          ((contractIteratedGradientL v k).compLp
            (TauCeti.Wkp.iteratedGradient (k + 1) (TauCeti.Wkp.lowerOrder (k + 2) u)))
          ((contractIteratedGradientL v (k + 1)).compLp
            (TauCeti.Wkp.iteratedGradient (k + 2) u)) := by
        refine (((TauCeti.Wkp.hasWeakFDerivOn_iteratedGradient (k + 1) u).clm_comp
          (contractIteratedGradientL v k)).congr_ae
            (Filter.EventuallyEq.symm
              ((contractIteratedGradientL v k).coeFn_compLp _))).congr_ae_deriv ?_
        filter_upwards [(contractIteratedGradientL v (k + 1)).coeFn_compLp
          (TauCeti.Wkp.iteratedGradient (k + 2) u)] with x hx
        rw [hx]; rfl
      exact Lp.ext (hd1.ae_eq hd2)

/-- Norm bound `‖wkpLineDeriv m u v‖ ≤ ‖v‖ * ‖u‖` on `W^{m + 1, 2}(U)`. -/
theorem norm_wkpLineDeriv_le :
    ∀ (m : ℕ) (u : TauCeti.Wkp volume U 2 (m + 1)) (v : EuclideanSpace ℝ (Fin n)),
      ‖wkpLineDeriv m u v‖ ≤ ‖v‖ * ‖u‖
  | 0, u, v => by
      rw [wkpLineDeriv_zero_eq_compLp]
      calc ‖(innerSL ℝ v).compLp (TauCeti.Wkp.iteratedGradient 0 u)‖
          ≤ ‖innerSL ℝ v‖ * ‖TauCeti.Wkp.iteratedGradient 0 u‖ :=
            ContinuousLinearMap.norm_compLp_le _ _
        _ = ‖v‖ * ‖TauCeti.Wkp.iteratedGradient 0 u‖ := by rw [innerSL_apply_norm]
        _ ≤ ‖v‖ * ‖u‖ :=
            mul_le_mul_of_nonneg_left (TauCeti.Wkp.norm_iteratedGradient_le 0 u) (norm_nonneg v)
  | m + 1, u, v => by
      refine le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (norm_nonneg v) (norm_nonneg u)) ?_
      rw [TauCeti.Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq m
        (wkpLineDeriv (m + 1) u v), lowerOrder_wkpLineDeriv, iteratedGradient_wkpLineDeriv,
        mul_pow, TauCeti.Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq (m + 1) u,
        mul_add]
      have h1 := norm_wkpLineDeriv_le m (TauCeti.Wkp.lowerOrder (m + 1) u) v
      have h2 :
          ‖(contractIteratedGradientL v m).compLp (TauCeti.Wkp.iteratedGradient (m + 1) u)‖ ≤
            ‖v‖ * ‖TauCeti.Wkp.iteratedGradient (m + 1) u‖ :=
        (ContinuousLinearMap.norm_compLp_le _ _).trans
          (mul_le_mul_of_nonneg_right (norm_contractIteratedGradientL_le v m) (norm_nonneg _))
      exact add_le_add
        (by simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) h1 2)
        (by simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) h2 2)

/-- Sobolev seminorm bound `|∂_v u|_{H^k(U)} ≤ ‖v‖ |u|_{H^{k + 1}(U)}`. -/
theorem sobolevSeminorm_wkpLineDeriv_le {k m : ℕ} (hkm : k ≤ m)
    (u : TauCeti.Wkp volume U 2 (m + 1)) (v : EuclideanSpace ℝ (Fin n)) :
    sobolevSeminorm U k m hkm (wkpLineDeriv m u v) ≤
      ‖v‖ * sobolevSeminorm U (k + 1) (m + 1) (Nat.succ_le_succ hkm) u := by
  cases k with
  | zero =>
      rw [sobolevSeminorm_zero_order, sobolevSeminorm_succ_order,
        ← value_lowerOrderN U (Nat.zero_le m) (wkpLineDeriv m u v),
        lowerOrderN_wkpLineDeriv (Nat.zero_le m) u v, TauCeti.Wkp.value_zero,
        wkpLineDeriv_zero_eq_compLp]
      exact (ContinuousLinearMap.norm_compLp_le _ _).trans_eq (by rw [innerSL_apply_norm])
  | succ j =>
      rw [sobolevSeminorm_succ_order, sobolevSeminorm_succ_order,
        lowerOrderN_wkpLineDeriv hkm u v, iteratedGradient_wkpLineDeriv]
      exact (ContinuousLinearMap.norm_compLp_le _ _).trans
        (mul_le_mul_of_nonneg_right (norm_contractIteratedGradientL_le v j) (norm_nonneg _))

/-- Continuous linear weak directional derivative operator `W^{m + 1, 2}(U) →L[ℝ] W^{m, 2}(U)`. -/
def wkpLineDerivL (m : ℕ) (v : EuclideanSpace ℝ (Fin n)) :
    TauCeti.Wkp volume U 2 (m + 1) →L[ℝ] TauCeti.Wkp volume U 2 m :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ wkpLineDeriv m u v
      map_add' := fun u₁ u₂ ↦ wkpLineDeriv_add m u₁ u₂ v
      map_smul' := fun c u ↦ wkpLineDeriv_smul m c u v }
    ‖v‖ (fun u ↦ norm_wkpLineDeriv_le m u v)

/-- Evaluation of `wkpLineDerivL` equals `wkpLineDeriv`. -/
@[grind =]
theorem wkpLineDerivL_apply (m : ℕ) (v : EuclideanSpace ℝ (Fin n))
    (u : TauCeti.Wkp volume U 2 (m + 1)) :
    wkpLineDerivL m v u = wkpLineDeriv m u v := by rfl

/-- Classical consistency of `wkpLineDeriv` on `C^{m + 1}(U)` representatives. -/
theorem value_wkpLineDeriv_ae_of_contDiffOn (m : ℕ) (u : TauCeti.Wkp volume U 2 (m + 1))
    (v : EuclideanSpace ℝ (Fin n)) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiffOn ℝ (m + 1) f U)
    (hu : (TauCeti.Wkp.value (m + 1) u : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[volume.restrict U] f) :
    (TauCeti.Wkp.value m (wkpLineDeriv m u v) : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[volume.restrict U] fun x ↦ fderiv ℝ f x v := by
  have hf1 : ContDiffOn ℝ 1 f U := hf.of_le (by exact_mod_cast Nat.le_add_left 1 m)
  have hdiff : ∀ x ∈ (U : Set (EuclideanSpace ℝ (Fin n))), DifferentiableAt ℝ f x :=
    fun x hx ↦ (hf1.contDiffAt (U.isOpen.mem_nhds hx)).differentiableAt one_ne_zero
  have hline_eq : ∀ x ∈ (U : Set (EuclideanSpace ℝ (Fin n))),
      lineDeriv ℝ f x v = fderiv ℝ f x v :=
    fun x hx ↦ ((hdiff x hx).hasFDerivAt.hasLineDerivAt v).lineDeriv
  have hcont : ContinuousOn (fun x ↦ lineDeriv ℝ f x v) U :=
    (((ContinuousLinearMap.apply ℝ ℝ v).continuous.comp_continuousOn
      (hf1.continuousOn_fderiv_of_isOpen U.isOpen le_rfl))).congr fun x hx ↦ hline_eq x hx
  have hweak := (hasWeakLineDerivOn_wkpLineDeriv m u v).congr_ae hu
  filter_upwards [hweak.ae_eq_lineDeriv (hcont.locallyIntegrableOn U.isOpen.measurableSet)
    (fun x hx ↦ (hdiff x hx).lineDifferentiableAt),
    ae_restrict_mem U.isOpen.measurableSet] with x hx hxU
  exact hx.trans (hline_eq x hxU)

/-- Coordinate weak partial derivative `∂_i u ∈ W^{m, 2}(U)` along `EuclideanSpace.single i 1`. -/
def wkpPartialDeriv (i : Fin n) (m : ℕ) (u : TauCeti.Wkp volume U 2 (m + 1)) :
    TauCeti.Wkp volume U 2 m :=
  wkpLineDeriv m u (EuclideanSpace.single i 1)

/-- Explicit definition of `wkpPartialDeriv`. -/
theorem wkpPartialDeriv_def (i : Fin n) (m : ℕ) (u : TauCeti.Wkp volume U 2 (m + 1)) :
    wkpPartialDeriv i m u = wkpLineDeriv m u (EuclideanSpace.single i 1) := by rfl

/-- Coordinate weak partial derivative of zero vanishes. -/
@[simp, grind =]
theorem wkpPartialDeriv_zero (i : Fin n) (m : ℕ) :
    wkpPartialDeriv i m (0 : TauCeti.Wkp volume U 2 (m + 1)) = 0 :=
  wkpLineDeriv_zero m _

/-- Additivity of `wkpPartialDeriv`. -/
@[grind =]
theorem wkpPartialDeriv_add (i : Fin n) (m : ℕ) (u₁ u₂ : TauCeti.Wkp volume U 2 (m + 1)) :
    wkpPartialDeriv i m (u₁ + u₂) = wkpPartialDeriv i m u₁ + wkpPartialDeriv i m u₂ :=
  wkpLineDeriv_add m u₁ u₂ _

/-- Subtraction compatibility of `wkpPartialDeriv`. -/
@[grind =]
theorem wkpPartialDeriv_sub (i : Fin n) (m : ℕ) (u₁ u₂ : TauCeti.Wkp volume U 2 (m + 1)) :
    wkpPartialDeriv i m (u₁ - u₂) = wkpPartialDeriv i m u₁ - wkpPartialDeriv i m u₂ :=
  wkpLineDeriv_sub m u₁ u₂ _

/-- Scalar homogeneity of `wkpPartialDeriv`. -/
@[grind =]
theorem wkpPartialDeriv_smul (i : Fin n) (m : ℕ) (c : ℝ)
    (u : TauCeti.Wkp volume U 2 (m + 1)) :
    wkpPartialDeriv i m (c • u) = c • wkpPartialDeriv i m u :=
  wkpLineDeriv_smul m c u _

/-- Finite-sum linearity of `wkpPartialDeriv`. -/
theorem wkpPartialDeriv_sum {ι : Type*} (s : Finset ι) (i : Fin n) (m : ℕ)
    (u : ι → TauCeti.Wkp volume U 2 (m + 1)) :
    wkpPartialDeriv i m (∑ j ∈ s, u j) = ∑ j ∈ s, wkpPartialDeriv i m (u j) :=
  wkpLineDeriv_sum s m u _

/-- Commutation of `wkpPartialDeriv` with `TauCeti.Wkp.lowerOrder`. -/
theorem lowerOrder_wkpPartialDeriv (i : Fin n) (m : ℕ)
    (u : TauCeti.Wkp volume U 2 (m + 2)) :
    TauCeti.Wkp.lowerOrder m (wkpPartialDeriv i (m + 1) u) =
      wkpPartialDeriv i m (TauCeti.Wkp.lowerOrder (m + 1) u) :=
  lowerOrder_wkpLineDeriv m u _

/-- Commutation of `wkpPartialDeriv` with open-subdomain restriction `TauCeti.Wkp.restrictL`. -/
theorem restrictL_wkpPartialDeriv {U₁ U₂ : Opens (EuclideanSpace ℝ (Fin n))} (hU : U₁ ≤ U₂)
    (i : Fin n) (m : ℕ) (u : TauCeti.Wkp volume U₂ 2 (m + 1)) :
    TauCeti.Wkp.restrictL hU m (wkpPartialDeriv i m u) =
      wkpPartialDeriv i m (TauCeti.Wkp.restrictL hU (m + 1) u) :=
  restrictL_wkpLineDeriv hU m u _

/-- Norm contractivity `‖wkpPartialDeriv i m u‖ ≤ ‖u‖`. -/
theorem norm_wkpPartialDeriv_le (i : Fin n) (m : ℕ)
    (u : TauCeti.Wkp volume U 2 (m + 1)) :
    ‖wkpPartialDeriv i m u‖ ≤ ‖u‖ := by
  rw [wkpPartialDeriv_def]
  simpa using norm_wkpLineDeriv_le m u (EuclideanSpace.single i (1 : ℝ))

/-- Sobolev seminorm bound `|∂_i u|_{H^k(U)} ≤ |u|_{H^{k + 1}(U)}`. -/
theorem sobolevSeminorm_wkpPartialDeriv_le (i : Fin n) {k m : ℕ} (hkm : k ≤ m)
    (u : TauCeti.Wkp volume U 2 (m + 1)) :
    sobolevSeminorm U k m hkm (wkpPartialDeriv i m u) ≤
      sobolevSeminorm U (k + 1) (m + 1) (Nat.succ_le_succ hkm) u := by
  rw [wkpPartialDeriv_def]
  simpa using sobolevSeminorm_wkpLineDeriv_le hkm u (EuclideanSpace.single i (1 : ℝ))

/-- Continuous linear weak coordinate partial derivative `W^{m + 1, 2}(U) →L[ℝ] W^{m, 2}(U)`. -/
def wkpPartialDerivL (i : Fin n) (m : ℕ) :
    TauCeti.Wkp volume U 2 (m + 1) →L[ℝ] TauCeti.Wkp volume U 2 m :=
  wkpLineDerivL m (EuclideanSpace.single i 1)

/-- Evaluation of `wkpPartialDerivL` equals `wkpPartialDeriv`. -/
@[grind =]
theorem wkpPartialDerivL_apply (i : Fin n) (m : ℕ)
    (u : TauCeti.Wkp volume U 2 (m + 1)) :
    wkpPartialDerivL i m u = wkpPartialDeriv i m u := by rfl

/-- Classical consistency of `wkpPartialDeriv` on `C^{m + 1}(U)` representatives. -/
theorem value_wkpPartialDeriv_ae_of_contDiffOn (i : Fin n) (m : ℕ)
    (u : TauCeti.Wkp volume U 2 (m + 1)) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiffOn ℝ (m + 1) f U)
    (hu : (TauCeti.Wkp.value (m + 1) u : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[volume.restrict U] f) :
    (TauCeti.Wkp.value m (wkpPartialDeriv i m u) : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[volume.restrict U] PaperLib.Analysis.PDE.partialDeriv i f :=
  value_wkpLineDeriv_ae_of_contDiffOn m u (EuclideanSpace.single i 1) hf hu

/-- Compatibility of `wkpPartialDeriv` with `smoothToWkp` on bounded open sets. -/
theorem wkpPartialDeriv_smoothToWkp (hUb : IsBounded (U : Set (EuclideanSpace ℝ (Fin n))))
    (i : Fin n) (m : ℕ) (f : EuclideanSpace ℝ (Fin n) → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    wkpPartialDeriv i m (smoothToWkp U hUb (m + 1) f hf) =
      smoothToWkp U hUb m (PaperLib.Analysis.PDE.partialDeriv i f)
        (ContDiff.partialDeriv hf (by simp) i) :=
  TauCeti.Wkp.ext m (Lp.ext ((value_wkpPartialDeriv_ae_of_contDiffOn i m _
    ((hf.of_le (by simp)).contDiffOn) (value_smoothToWkp_ae U hUb (m + 1) f hf)).trans
      (value_smoothToWkp_ae U hUb m _ _).symm))

/-- Iterated coordinate weak partial derivative along `dirs : List (Fin n)`. -/
def wkpPartialDerivList :
    (dirs : List (Fin n)) → (m : ℕ) →
      TauCeti.Wkp volume U 2 (m + dirs.length) → TauCeti.Wkp volume U 2 m
  | [], _, u => u
  | i :: rest, m, u => wkpPartialDerivList rest m (wkpPartialDeriv i (m + rest.length) u)

/-- Empty direction list acts as the identity in `wkpPartialDerivList`. -/
@[simp, grind =]
theorem wkpPartialDerivList_nil (m : ℕ) (u : TauCeti.Wkp volume U 2 m) :
    wkpPartialDerivList [] m u = u := by rfl

/-- Cons step for `wkpPartialDerivList`. -/
@[simp, grind =]
theorem wkpPartialDerivList_cons (i : Fin n) (rest : List (Fin n)) (m : ℕ)
    (u : TauCeti.Wkp volume U 2 (m + (i :: rest).length)) :
    wkpPartialDerivList (i :: rest) m u =
      wkpPartialDerivList rest m (wkpPartialDeriv i (m + rest.length) u) := by rfl

/-- General Sobolev seminorm bound for `wkpPartialDerivList`. -/
theorem sobolevSeminorm_wkpPartialDerivList_le :
    ∀ (dirs : List (Fin n)) {k m : ℕ} (hkm : k ≤ m)
      (u : TauCeti.Wkp volume U 2 (m + dirs.length)),
      sobolevSeminorm U k m hkm (wkpPartialDerivList dirs m u) ≤
        sobolevSeminorm U (k + dirs.length) (m + dirs.length)
          (Nat.add_le_add_right hkm dirs.length) u
  | [], _, _, _, _ => by simp
  | i :: rest, _, m, hkm, u => by
      rw [wkpPartialDerivList_cons]
      exact (sobolevSeminorm_wkpPartialDerivList_le rest hkm
        (wkpPartialDeriv i (m + rest.length) u)).trans
        (sobolevSeminorm_wkpPartialDeriv_le i (Nat.add_le_add_right hkm rest.length) u)

/-- Bound `‖Wkp.value 0 (wkpPartialDerivList dirs 0 u)‖ ≤ |u|_{H^{dirs.length}(U)}`. -/
theorem norm_value_zero_wkpPartialDerivList_le_sobolevSeminorm (dirs : List (Fin n))
    (u : TauCeti.Wkp volume U 2 (0 + dirs.length)) :
    ‖TauCeti.Wkp.value 0 (wkpPartialDerivList dirs 0 u)‖ ≤
      sobolevSeminorm U dirs.length (0 + dirs.length) (Nat.le_add_left _ _) u := by
  simpa only [sobolevSeminorm_zero_order, Nat.zero_add] using
    sobolevSeminorm_wkpPartialDerivList_le dirs (le_rfl : 0 ≤ 0) u

/-- Weak Laplacian `∑ i, ∂_i (∂_i u) ∈ W^{m, 2}(U)` of `u ∈ W^{m + 2, 2}(U)`. -/
def wkpLaplacian (m : ℕ) (u : TauCeti.Wkp volume U 2 (m + 2)) :
    TauCeti.Wkp volume U 2 m :=
  ∑ i : Fin n, wkpPartialDeriv i m (wkpPartialDeriv i (m + 1) u)

/-- Explicit definition of `wkpLaplacian`. -/
theorem wkpLaplacian_def (m : ℕ) (u : TauCeti.Wkp volume U 2 (m + 2)) :
    wkpLaplacian m u = ∑ i : Fin n, wkpPartialDeriv i m (wkpPartialDeriv i (m + 1) u) := by rfl

/-- Weak Laplacian of zero vanishes. -/
@[simp, grind =]
theorem wkpLaplacian_zero (m : ℕ) :
    wkpLaplacian m (0 : TauCeti.Wkp volume U 2 (m + 2)) = 0 := by simp [wkpLaplacian_def]

/-- Additivity of `wkpLaplacian`. -/
@[grind =]
theorem wkpLaplacian_add (m : ℕ) (u₁ u₂ : TauCeti.Wkp volume U 2 (m + 2)) :
    wkpLaplacian m (u₁ + u₂) = wkpLaplacian m u₁ + wkpLaplacian m u₂ := by
  rw [wkpLaplacian_def, wkpLaplacian_def, wkpLaplacian_def, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [wkpPartialDeriv_add i (m + 1) u₁ u₂, wkpPartialDeriv_add]

/-- Subtraction compatibility of `wkpLaplacian`. -/
@[grind =]
theorem wkpLaplacian_sub (m : ℕ) (u₁ u₂ : TauCeti.Wkp volume U 2 (m + 2)) :
    wkpLaplacian m (u₁ - u₂) = wkpLaplacian m u₁ - wkpLaplacian m u₂ := by
  rw [wkpLaplacian_def, wkpLaplacian_def, wkpLaplacian_def, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [wkpPartialDeriv_sub i (m + 1) u₁ u₂, wkpPartialDeriv_sub]

/-- Scalar homogeneity of `wkpLaplacian`. -/
@[grind =]
theorem wkpLaplacian_smul (m : ℕ) (c : ℝ) (u : TauCeti.Wkp volume U 2 (m + 2)) :
    wkpLaplacian m (c • u) = c • wkpLaplacian m u := by
  rw [wkpLaplacian_def, wkpLaplacian_def, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [wkpPartialDeriv_smul i (m + 1) c u, wkpPartialDeriv_smul]

/-- Finite-sum linearity of `wkpLaplacian`. -/
theorem wkpLaplacian_sum {ι : Type*} (s : Finset ι) (m : ℕ)
    (u : ι → TauCeti.Wkp volume U 2 (m + 2)) :
    wkpLaplacian m (∑ j ∈ s, u j) = ∑ j ∈ s, wkpLaplacian m (u j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, wkpLaplacian_add, ih, Finset.sum_insert ha]

/-- Continuous linear weak Laplacian operator `W^{m + 2, 2}(U) →L[ℝ] W^{m, 2}(U)`. -/
def wkpLaplacianL (m : ℕ) :
    TauCeti.Wkp volume U 2 (m + 2) →L[ℝ] TauCeti.Wkp volume U 2 m :=
  ∑ i : Fin n, (wkpPartialDerivL (U := U) i m).comp (wkpPartialDerivL i (m + 1))

/-- Evaluation of `wkpLaplacianL` equals `wkpLaplacian`. -/
@[grind =]
theorem wkpLaplacianL_apply (m : ℕ) (u : TauCeti.Wkp volume U 2 (m + 2)) :
    wkpLaplacianL m u = wkpLaplacian m u := by
  simp only [wkpLaplacianL, wkpLaplacian_def, FunLike.coe_sum, Finset.sum_apply,
    ContinuousLinearMap.comp_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [wkpPartialDerivL_apply i (m + 1) u, wkpPartialDerivL_apply]

/-- Commutation of `wkpLaplacian` with `TauCeti.Wkp.lowerOrder`. -/
theorem lowerOrder_wkpLaplacian (m : ℕ) (u : TauCeti.Wkp volume U 2 (m + 3)) :
    TauCeti.Wkp.lowerOrder m (wkpLaplacian (m + 1) u) =
      wkpLaplacian m (TauCeti.Wkp.lowerOrder (m + 2) u) := by
  rw [wkpLaplacian_def, wkpLaplacian_def, ← TauCeti.Wkp.lowerOrderL_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [TauCeti.Wkp.lowerOrderL_apply, lowerOrder_wkpPartialDeriv, lowerOrder_wkpPartialDeriv]

/-- Commutation of `wkpLaplacian` with open-subdomain restriction `TauCeti.Wkp.restrictL`. -/
theorem restrictL_wkpLaplacian {U₁ U₂ : Opens (EuclideanSpace ℝ (Fin n))} (hU : U₁ ≤ U₂)
    (m : ℕ) (u : TauCeti.Wkp volume U₂ 2 (m + 2)) :
    TauCeti.Wkp.restrictL hU m (wkpLaplacian m u) =
      wkpLaplacian m (TauCeti.Wkp.restrictL hU (m + 2) u) := by
  rw [wkpLaplacian_def, wkpLaplacian_def, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [restrictL_wkpPartialDeriv, restrictL_wkpPartialDeriv]

/-- Classical consistency of `wkpLaplacian` on `C^{m + 2}(U)` representatives. -/
theorem value_wkpLaplacian_ae_of_contDiffOn (m : ℕ) (u : TauCeti.Wkp volume U 2 (m + 2))
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiffOn ℝ (m + 2) f U)
    (hu : (TauCeti.Wkp.value (m + 2) u : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[volume.restrict U] f) :
    (TauCeti.Wkp.value m (wkpLaplacian m u) : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[volume.restrict U] Δ f := by
  have h2 : ∀ i : Fin n,
      (TauCeti.Wkp.value m (wkpPartialDeriv i m (wkpPartialDeriv i (m + 1) u)) :
          EuclideanSpace ℝ (Fin n) → ℝ)
        =ᵐ[volume.restrict U]
          PaperLib.Analysis.PDE.partialDeriv i (PaperLib.Analysis.PDE.partialDeriv i f) :=
    fun i ↦ value_wkpPartialDeriv_ae_of_contDiffOn i m _
      (ContDiffOn.partialDeriv hf U.isOpen (by exact_mod_cast le_rfl) i)
      (value_wkpPartialDeriv_ae_of_contDiffOn i (m + 1) u hf hu)
  rw [wkpLaplacian_def]
  filter_upwards [TauCeti.Wkp.value_finsetSum_ae m Finset.univ
      (fun i : Fin n ↦ wkpPartialDeriv i m (wkpPartialDeriv i (m + 1) u)),
    ae_all_iff.mpr h2, ae_restrict_mem U.isOpen.measurableSet] with x hsum hx hxU
  rw [hsum, PaperLib.Analysis.PDE.laplacian_eq_sum_partialDeriv_of_contDiffAt
    ((hf.contDiffAt (U.isOpen.mem_nhds hxU)).of_le (by exact_mod_cast Nat.le_add_left 2 m))]
  exact Finset.sum_congr rfl fun i _ ↦ hx i

/-- Compatibility of `wkpLaplacian` with `smoothToWkp` on bounded open sets. -/
theorem wkpLaplacian_smoothToWkp (hUb : IsBounded (U : Set (EuclideanSpace ℝ (Fin n))))
    (m : ℕ) (f : EuclideanSpace ℝ (Fin n) → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    wkpLaplacian m (smoothToWkp U hUb (m + 2) f hf) =
      smoothToWkp U hUb m (Δ f)
        (Eq.mpr (congrArg (ContDiff ℝ (⊤ : ℕ∞))
            (funext fun x : EuclideanSpace ℝ (Fin n) ↦
              PaperLib.Analysis.PDE.laplacian_eq_sum_partialDeriv_of_contDiffAt
                ((hf.contDiffAt (x := x)).of_le (by simp))))
          (ContDiff.sum fun i (_ : i ∈ Finset.univ) ↦
            ContDiff.partialDeriv (ContDiff.partialDeriv hf (m := (⊤ : ℕ∞)) (by simp) i)
              (by simp) i)) :=
  TauCeti.Wkp.ext m (Lp.ext ((value_wkpLaplacian_ae_of_contDiffOn m _
    ((hf.of_le (by simp)).contDiffOn) (value_smoothToWkp_ae U hUb (m + 2) f hf)).trans
      (value_smoothToWkp_ae U hUb m _ _).symm))

/-- Almost everywhere on `U`, `LinearMap.trace ℝ _ (Wkp.iteratedGradient 1 u x)` equals
  `Wkp.value 0 (wkpLaplacian 0 u) x`. -/
theorem trace_iteratedGradient_ae_eq_value_wkpLaplacian
    (u : TauCeti.Wkp volume U 2 2) :
    (fun x ↦ LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n))
      (TauCeti.Wkp.iteratedGradient 1 u x))
      =ᵐ[volume.restrict U] TauCeti.Wkp.value 0 (wkpLaplacian 0 u) := by
  refine (TauCeti.Wkp.forall_integral_laplacian_smul_value_eq_iff u
    (Lp.locallyIntegrableOn (TauCeti.Wkp.value 0 (wkpLaplacian 0 u)) Fact.out)).mp fun φ ↦ ?_
  have hψ_eq : ∀ (i : Fin n) (g : 𝓓(U, ℝ)) (x : EuclideanSpace ℝ (Fin n)),
      ((TestFunction.lineDerivCLM ℝ (EuclideanSpace.single i (1 : ℝ)) g : 𝓓(U, ℝ)) :
        EuclideanSpace ℝ (Fin n) → ℝ) x = PaperLib.Analysis.PDE.partialDeriv i (g : _ → ℝ) x :=
    fun i g x ↦ (TestFunction.lineDerivCLM_apply_of_le le_top).trans
      (((g.contDiff.differentiable (by simp) x).hasFDerivAt).hasLineDerivAt _).lineDeriv
  have hterm : ∀ i : Fin n,
      ∫ x, PaperLib.Analysis.PDE.partialDeriv i (PaperLib.Analysis.PDE.partialDeriv i (φ : _ →
        ℝ)) x •
          TauCeti.Wkp.value 2 u x =
        ∫ x, (φ : _ → ℝ) x •
          TauCeti.Wkp.value 0 (wkpPartialDeriv i 0 (wkpPartialDeriv i 1 u)) x := fun i ↦ by
    let e := EuclideanSpace.single i (1 : ℝ)
    let ψ : 𝓓(U, ℝ) := TestFunction.lineDerivCLM ℝ e φ
    have hψ_d : ∀ x, lineDeriv ℝ (ψ : _ → ℝ) x e =
        PaperLib.Analysis.PDE.partialDeriv i (PaperLib.Analysis.PDE.partialDeriv i (φ : _ → ℝ)) x :=
          fun x ↦ by
      rw [(((ψ.contDiff.differentiable (by simp) x).hasFDerivAt).hasLineDerivAt e).lineDeriv,
        funext (hψ_eq i φ)]; rfl
    have h1 := (hasWeakLineDerivOn_wkpLineDeriv 1 u
      e).integral_lineDeriv_smul_eq_neg_integral_smul ψ
    have h2 := (hasWeakLineDerivOn_wkpLineDeriv 0 (wkpPartialDeriv i 1 u)
      e).integral_lineDeriv_smul_eq_neg_integral_smul φ
    have hφ_d : ∀ x, lineDeriv ℝ (φ : _ → ℝ) x e = (ψ : _ → ℝ) x := fun _ ↦
      (TestFunction.lineDerivCLM_apply_of_le le_top).symm
    simp_rw [hψ_d] at h1; simp_rw [hφ_d] at h2
    rw [← wkpPartialDeriv_def i 1 u] at h1
    rw [← wkpPartialDeriv_def i 0 (wkpPartialDeriv i 1 u)] at h2
    linarith [h1, h2]
  have hΔ : ∀ x, Δ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x • TauCeti.Wkp.value 2 u x =
      ∑ i : Fin n,
        PaperLib.Analysis.PDE.partialDeriv i (PaperLib.Analysis.PDE.partialDeriv i (φ : _ → ℝ)) x •
        TauCeti.Wkp.value 2 u x := fun x ↦ by
    rw [PaperLib.Analysis.PDE.laplacian_eq_sum_partialDeriv_of_contDiffAt
      ((φ.contDiff.of_le (by simp)).contDiffAt), Finset.sum_smul]
  simp_rw [hΔ]
  rw [integral_finsetSum Finset.univ fun i _ ↦ by
      let e := EuclideanSpace.single i (1 : ℝ)
      let ψ₁ : 𝓓(U, ℝ) := TestFunction.lineDerivCLM ℝ e φ
      let ψ₂ : 𝓓(U, ℝ) := TestFunction.lineDerivCLM ℝ e ψ₁
      have hcoe : ∀ x, (ψ₂ : _ → ℝ) x =
          PaperLib.Analysis.PDE.partialDeriv i (PaperLib.Analysis.PDE.partialDeriv i (φ : _ →
            ℝ)) x := fun x ↦ by
        rw [hψ_eq i ψ₁ x, funext (hψ_eq i φ)]
      simpa only [← hcoe] using
        ψ₂.integrable_smul (Lp.locallyIntegrableOn (TauCeti.Wkp.value 2 u) Fact.out)]
  simp_rw [hterm]
  rw [← integral_finsetSum Finset.univ fun i _ ↦
      φ.integrable_smul (Lp.locallyIntegrableOn _ Fact.out)]
  simp_rw [← Finset.smul_sum]
  rw [← TauCeti.setIntegral_smul_eq_integral_smul (μ := volume) φ,
    ← TauCeti.setIntegral_smul_eq_integral_smul (μ := volume)
      (w := fun x ↦ TauCeti.Wkp.value 0 (wkpLaplacian 0 u) x) φ]
  refine integral_congr_ae ?_
  filter_upwards [TauCeti.Wkp.value_finsetSum_ae 0 Finset.univ
    (fun i : Fin n ↦ wkpPartialDeriv i 0 (wkpPartialDeriv i 1 u))] with x hx
  rw [wkpLaplacian_def, hx]

end WeakDerivatives

/-! ### Part 2: 2D Hyperrectangle Side Parametrization and Isometric `L^2` Trace -/

section BoxSideTrace

private theorem two_ne_top : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num

/-- Complementary coordinate index in `Fin 2`, swapping `0` and `1`. -/
def finTwoOther : Fin 2 → Fin 2
  | 0 => 1
  | 1 => 0

/-- `finTwoOther 0 = 1`. -/
@[simp, grind =] theorem finTwoOther_zero : finTwoOther 0 = 1 := by rfl

/-- `finTwoOther 1 = 0`. -/
@[simp, grind =] theorem finTwoOther_one : finTwoOther 1 = 0 := by rfl

/-- `finTwoOther` is an involution on `Fin 2`. -/
@[simp, grind =]
theorem finTwoOther_finTwoOther (i : Fin 2) : finTwoOther (finTwoOther i) = i := by
  fin_cases i <;> rfl

/-- `finTwoOther i` is never equal to `i`. -/
@[simp]
theorem finTwoOther_ne (i : Fin 2) : finTwoOther i ≠ i := by fin_cases i <;> decide

/-- Bijection between `(dir, upper) ∈ Fin 2 × Bool` and the box facet index `Fin 2 ⊕ Fin 2`. -/
def boxSideToSum (dir : Fin 2) (upper : Bool) : Fin 2 ⊕ Fin 2 :=
  if upper then Sum.inl (finTwoOther dir) else Sum.inr (finTwoOther dir)

/-- Explicit definition of `boxSideToSum`. -/
theorem boxSideToSum_def (dir : Fin 2) (upper : Bool) :
    boxSideToSum dir upper =
      if upper then Sum.inl (finTwoOther dir) else Sum.inr (finTwoOther dir) := by rfl

/-- On `upper = true`, `boxSideToSum` selects `Sum.inl (finTwoOther dir)`. -/
@[simp, grind =]
theorem boxSideToSum_true (dir : Fin 2) :
    boxSideToSum dir true = Sum.inl (finTwoOther dir) := by rfl

/-- On `upper = false`, `boxSideToSum` selects `Sum.inr (finTwoOther dir)`. -/
@[simp, grind =]
theorem boxSideToSum_false (dir : Fin 2) :
    boxSideToSum dir false = Sum.inr (finTwoOther dir) := by rfl

/-- Equivalence `(Fin 2 × Bool) ≃ (Fin 2 ⊕ Fin 2)` induced by `boxSideToSum`. -/
def boxSideEquiv : Fin 2 × Bool ≃ Fin 2 ⊕ Fin 2 where
  toFun p := boxSideToSum p.1 p.2
  invFun
    | Sum.inl j => (finTwoOther j, true)
    | Sum.inr j => (finTwoOther j, false)
  left_inv := fun ⟨_, upper⟩ ↦ by cases upper <;> simp
  right_inv := fun s ↦ by cases s <;> simp

/-- Reindexing a sum over `Fin 2 ⊕ Fin 2` as a double sum over `Fin 2` and `Bool`. -/
theorem sum_boxSideToSum {M : Type*} [AddCommMonoid M] (F : Fin 2 ⊕ Fin 2 → M) :
    ∑ i : Fin 2 ⊕ Fin 2, F i = ∑ dir : Fin 2, ∑ upper : Bool, F (boxSideToSum dir upper) := by
  rw [← boxSideEquiv.sum_comp, Fintype.sum_prod_type]; rfl

/-- Outward unit normal vector to the `(dir, upper)` side of a 2D axis-aligned rectangle. -/
def boxSideNormal (dir : Fin 2) (upper : Bool) : EuclideanSpace ℝ (Fin 2) :=
  TauCeti.polyhedronBoxNormal (boxSideToSum dir upper)

/-- Coordinate formula for `boxSideNormal`. -/
@[simp, grind =]
theorem boxSideNormal_apply (dir : Fin 2) (upper : Bool) (m : Fin 2) :
    boxSideNormal dir upper m =
      if m = finTwoOther dir then (if upper then 1 else -1) else 0 := by
  fin_cases dir <;> cases upper <;> fin_cases m <;> simp [boxSideNormal]

/-- Tangential coordinate component `boxSideNormal dir upper dir` vanishes. -/
theorem boxSideNormal_self (dir : Fin 2) (upper : Bool) :
    boxSideNormal dir upper dir = 0 := by simp [Ne.symm (finTwoOther_ne dir)]

/-- Normal coordinate component `boxSideNormal dir upper (finTwoOther dir)` is `±1`. -/
theorem boxSideNormal_finTwoOther (dir : Fin 2) (upper : Bool) :
    boxSideNormal dir upper (finTwoOther dir) = if upper then 1 else -1 := by simp

/-- Every side normal `boxSideNormal dir upper` has Euclidean norm `1`. -/
@[simp]
theorem norm_boxSideNormal (dir : Fin 2) (upper : Bool) : ‖boxSideNormal dir upper‖ = 1 :=
  TauCeti.norm_polyhedronBoxNormal (boxSideToSum dir upper)

/-- Opposite side normals `boxSideNormal dir true` and `boxSideNormal dir false` sum to zero. -/
@[simp]
theorem boxSideNormal_true_add_false (dir : Fin 2) :
    boxSideNormal dir true + boxSideNormal dir false = 0 := by
  ext m; fin_cases dir <;> fin_cases m <;> simp

/-- Isometric line parametrization of the `(dir, upper)` side of `[a 0, b 0] × [a 1, b 1]`. -/
def boxSideEmbed (a b : Fin 2 → ℝ) (dir : Fin 2) (upper : Bool) (t : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  match dir with
  | 0 => WithLp.toLp 2 ![t, if upper then b 1 else a 1]
  | 1 => WithLp.toLp 2 ![if upper then b 0 else a 0, t]

/-- Explicit formula for `boxSideEmbed` along `dir = 0`. -/
@[simp, grind =]
theorem boxSideEmbed_zero (a b : Fin 2 → ℝ) (upper : Bool) (t : ℝ) :
    boxSideEmbed a b 0 upper t = WithLp.toLp 2 ![t, if upper then b 1 else a 1] := by rfl

/-- Explicit formula for `boxSideEmbed` along `dir = 1`. -/
@[simp, grind =]
theorem boxSideEmbed_one (a b : Fin 2 → ℝ) (upper : Bool) (t : ℝ) :
    boxSideEmbed a b 1 upper t = WithLp.toLp 2 ![if upper then b 0 else a 0, t] := by rfl

/-- Evaluating `boxSideEmbed a b dir upper t` at coordinate `dir` recovers `t`. -/
theorem boxSideEmbed_apply_self (a b : Fin 2 → ℝ) (dir : Fin 2) (upper : Bool) (t : ℝ) :
    boxSideEmbed a b dir upper t dir = t := by fin_cases dir <;> simp

/-- Evaluating `boxSideEmbed a b dir upper t` at `finTwoOther dir` gives the fixed side value. -/
theorem boxSideEmbed_apply_finTwoOther (a b : Fin 2 → ℝ) (dir : Fin 2) (upper : Bool) (t : ℝ) :
    boxSideEmbed a b dir upper t (finTwoOther dir) =
      if upper then b (finTwoOther dir) else a (finTwoOther dir) := by fin_cases dir <;> simp

/-- `boxSideEmbed a b dir upper` is an Euclidean isometry `ℝ → EuclideanSpace ℝ (Fin 2)`. -/
theorem isometry_boxSideEmbed (a b : Fin 2 → ℝ) (dir : Fin 2) (upper : Bool) :
    Isometry (boxSideEmbed a b dir upper) := by
  refine Isometry.of_dist_eq fun s t ↦ ?_
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq]
  fin_cases dir <;> simp [Real.dist_eq, Real.sqrt_sq_eq_abs]

/-- Identification of `FiniteElement.openBox a b` with `TauCeti.polyhedronBox a b`. -/
theorem openBox_eq_polyhedronBox {n : ℕ} (a b : Fin n → ℝ) :
    openBox a b = TauCeti.polyhedronBox a b :=
  SetLike.ext fun x ↦ by simp [mem_openBox_iff, TauCeti.mem_polyhedronBox_iff]

/-- Identification of `TauCeti.openPolyhedronOpens` for the box presentation with `openBox`. -/
theorem openPolyhedronOpens_eq_openBox {n : ℕ} (a b : Fin n → ℝ) :
    TauCeti.openPolyhedronOpens (TauCeti.polyhedronBoxNormal (ι := Fin n))
      (TauCeti.polyhedronBoxThreshold a b) = openBox a b :=
  (TauCeti.openPolyhedronOpens_polyhedronBox a b).trans (openBox_eq_polyhedronBox a b).symm

/-- Carrier-set equality between `TauCeti.openPolyhedron` of the box presentation and
  `openBox`. -/
theorem openPolyhedron_eq_openBox {n : ℕ} (a b : Fin n → ℝ) :
    TauCeti.openPolyhedron (TauCeti.polyhedronBoxNormal (ι := Fin n))
      (TauCeti.polyhedronBoxThreshold a b) = (openBox a b : Set (EuclideanSpace ℝ (Fin n))) := by
  rw [TauCeti.openPolyhedron_polyhedronBox, openBox_eq_polyhedronBox]

/-- Image of `[a dir, b dir]` under `boxSideEmbed` equals the corresponding polyhedral facet. -/
theorem image_Icc_boxSideEmbed_eq_polyhedronFacet {a b : Fin 2 → ℝ} (hab : ∀ i, a i < b i)
    (dir : Fin 2) (upper : Bool) :
    boxSideEmbed a b dir upper '' Icc (a dir) (b dir) =
      TauCeti.polyhedronFacet TauCeti.polyhedronBoxNormal
        (TauCeti.polyhedronBoxThreshold a b) (boxSideToSum dir upper) := by
  have hne : (TauCeti.openPolyhedron (TauCeti.polyhedronBoxNormal (ι := Fin 2))
      (TauCeti.polyhedronBoxThreshold a b)).Nonempty := by
    rw [openPolyhedron_eq_openBox]; exact nonempty_openBox hab
  rw [TauCeti.polyhedronFacet_eq_closedPolyhedron_inter hne]
  have hclosed : ∀ x : EuclideanSpace ℝ (Fin 2),
      x ∈ TauCeti.closedPolyhedron TauCeti.polyhedronBoxNormal
        (TauCeti.polyhedronBoxThreshold a b) ↔
        ∀ m : Fin 2, a m ≤ x m ∧ x m ≤ b m := fun x ↦ by
    simp only [TauCeti.mem_closedPolyhedron_iff, Sum.forall, TauCeti.polyhedronBoxNormal_inl,
      TauCeti.polyhedronBoxNormal_inr, TauCeti.polyhedronBoxThreshold_inl,
      TauCeti.polyhedronBoxThreshold_inr, EuclideanSpace.inner_single_right, inner_neg_right,
      one_mul, neg_le_neg_iff]
    exact ⟨fun ⟨hb', ha'⟩ m ↦ ⟨ha' m, hb' m⟩, fun h ↦ ⟨fun m ↦ (h m).2, fun m ↦ (h m).1⟩⟩
  have hhyp : ∀ x : EuclideanSpace ℝ (Fin 2),
      x ∈ TauCeti.polyhedronHyperplane TauCeti.polyhedronBoxNormal
        (TauCeti.polyhedronBoxThreshold a b) (boxSideToSum dir upper) ↔
        x (finTwoOther dir) = if upper then b (finTwoOther dir) else a (finTwoOther dir) :=
    fun x ↦ by
      cases upper <;>
        simp [TauCeti.mem_polyhedronHyperplane_iff, EuclideanSpace.inner_single_right, neg_inj]
  ext x; rw [mem_inter_iff, hclosed, hhyp, mem_image]
  constructor
  · rintro ⟨t, ht, rfl⟩
    refine ⟨fun m ↦ ?_, boxSideEmbed_apply_finTwoOther a b dir upper t⟩
    fin_cases dir <;> fin_cases m
    · exact ht
    · cases upper <;> simp [(hab 1).le]
    · cases upper <;> simp [(hab 0).le]
    · exact ht
  · rintro ⟨hx_box, hx_side⟩
    refine ⟨x dir, hx_box dir, ?_⟩
    ext m; fin_cases dir <;> fin_cases m
    · simp
    · simpa using hx_side.symm
    · simpa using hx_side.symm
    · simp

/-- `boxSideEmbed a b dir upper` is measure-preserving from
  `volume.restrict (Ioo (a dir) (b dir))` to `μHE[1].restrict (polyhedronFacet ...)`. -/
theorem measurePreserving_boxSideEmbed {a b : Fin 2 → ℝ} (hab : ∀ i, a i < b i)
    (dir : Fin 2) (upper : Bool) :
    MeasurePreserving (boxSideEmbed a b dir upper)
      (volume.restrict (Ioo (a dir) (b dir)))
      ((μHE[1] : Measure (EuclideanSpace ℝ (Fin 2))).restrict
        (TauCeti.polyhedronFacet TauCeti.polyhedronBoxNormal
          (TauCeti.polyhedronBoxThreshold a b) (boxSideToSum dir upper))) := by
  set e := boxSideEmbed a b dir upper
  set Γ := TauCeti.polyhedronFacet TauCeti.polyhedronBoxNormal
    (TauCeti.polyhedronBoxThreshold a b) (boxSideToSum dir upper)
  have hiso : Isometry e := isometry_boxSideEmbed a b dir upper
  have hemb : MeasurableEmbedding e := hiso.isClosedEmbedding.measurableEmbedding
  refine ⟨hiso.continuous.measurable, ?_⟩
  have hvol : (volume : Measure ℝ) = (μHE[1] : Measure ℝ) := by
    rw [← InnerProductSpace.euclideanHausdorffMeasure_eq_volume, Module.finrank_self]
  have himg : e '' Icc (a dir) (b dir) = Γ :=
    image_Icc_boxSideEmbed_eq_polyhedronFacet hab dir upper
  have hpre : Icc (a dir) (b dir) = e ⁻¹' Γ := by rw [← himg, hemb.injective.preimage_image]
  rw [restrict_Ioo_eq_restrict_Icc, hpre, ← hemb.restrict_map, hvol,
    hiso.map_euclideanHausdorffMeasure,
    Measure.restrict_restrict (TauCeti.measurableSet_polyhedronFacet _ _ _)]
  have hsub : Γ ⊆ range e := by rw [← himg]; exact image_subset_range e _
  rw [inter_eq_self_of_subset_left hsub]

private theorem measurePreserving_boxSideEmbed_finrank {a b : Fin 2 → ℝ}
    (hab : ∀ i, a i < b i) (dir : Fin 2) (upper : Bool) :
    MeasurePreserving (boxSideEmbed a b dir upper)
      (volume.restrict (Ioo (a dir) (b dir)))
      ((μHE[finrank ℝ (EuclideanSpace ℝ (Fin 2)) - 1] :
          Measure (EuclideanSpace ℝ (Fin 2))).restrict
        (TauCeti.polyhedronFacet TauCeti.polyhedronBoxNormal
          (TauCeti.polyhedronBoxThreshold a b) (boxSideToSum dir upper))) := by
  have hfr : finrank ℝ (EuclideanSpace ℝ (Fin 2)) - 1 = 1 := by simp
  rw [hfr]; exact measurePreserving_boxSideEmbed hab dir upper

private theorem isBounded_openPolyhedron_box {n : ℕ} (a b : Fin n → ℝ) :
    IsBounded (TauCeti.openPolyhedron (TauCeti.polyhedronBoxNormal (ι := Fin n))
      (TauCeti.polyhedronBoxThreshold a b)) := by
  rw [openPolyhedron_eq_openBox]; exact isBounded_openBox a b

/-- Canonical continuous linear `L^2` side trace operator on the `(dir, upper)` side of
  `openBox a b`. -/
def boxSideTrace {a b : Fin 2 → ℝ} (hab : ∀ i, a i < b i) (dir : Fin 2) (upper : Bool) :
    TauCeti.W1p volume (openBox a b) 2 →L[ℝ]
      Lp ℝ (2 : ℝ≥0∞) (volume.restrict (Ioo (a dir) (b dir))) :=
  ((Lp.compMeasurePreservingₗᵢ ℝ (boxSideEmbed a b dir upper)
      (measurePreserving_boxSideEmbed_finrank hab dir upper)).toContinuousLinearMap).comp <|
    (TauCeti.W1p.polyhedronFacetTrace two_ne_top (isBounded_openPolyhedron_box a b)
        (boxSideToSum dir upper)).comp <|
      TauCeti.W1p.restrictL (openPolyhedronOpens_eq_openBox a b).le

/-- Classical boundary consistency of `boxSideTrace` for functions continuous on `closure Q`. -/
theorem boxSideTrace_ae_eq_of_continuousOn {a b : Fin 2 → ℝ} (hab : ∀ i, a i < b i)
    (dir : Fin 2) (upper : Bool) {u : TauCeti.W1p volume (openBox a b) 2}
    {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : ContinuousOn f (closure (openBox a b : Set (EuclideanSpace ℝ (Fin 2)))))
    (hu : TauCeti.W1p.value u =ᵐ[volume.restrict (openBox a b)] f) :
    boxSideTrace hab dir upper u =ᵐ[volume.restrict (Ioo (a dir) (b dir))]
      fun t ↦ f (boxSideEmbed a b dir upper t) := by
  have hΩ_eq := openPolyhedron_eq_openBox a b
  have hfΩ : ContinuousOn f (closure (TauCeti.openPolyhedron
      (TauCeti.polyhedronBoxNormal (ι := Fin 2)) (TauCeti.polyhedronBoxThreshold a b))) := by
    rwa [hΩ_eq]
  set uΩ := TauCeti.W1p.restrictL (openPolyhedronOpens_eq_openBox a b).le u
  have huΩ : TauCeti.W1p.value uΩ =ᵐ[volume.restrict (TauCeti.openPolyhedron
      (TauCeti.polyhedronBoxNormal (ι := Fin 2)) (TauCeti.polyhedronBoxThreshold a b))] f := by
    refine (TauCeti.W1p.value_restrictL_ae (openPolyhedronOpens_eq_openBox a b).le u).trans ?_
    change _ =ᵐ[volume.restrict (TauCeti.openPolyhedron _ _)] f; rwa [hΩ_eq]
  have htr := TauCeti.W1p.polyhedronFacetTrace_ae_eq_of_continuousOn two_ne_top
    (isBounded_openPolyhedron_box a b) (boxSideToSum dir upper) hfΩ huΩ
  have hmp := measurePreserving_boxSideEmbed_finrank hab dir upper
  filter_upwards [Lp.coeFn_compMeasurePreserving
      (TauCeti.W1p.polyhedronFacetTrace two_ne_top (isBounded_openPolyhedron_box a b)
        (boxSideToSum dir upper) uΩ) hmp,
    hmp.quasiMeasurePreserving.ae htr] with t ht1 ht2
  simpa only [boxSideTrace, ContinuousLinearMap.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap, Lp.compMeasurePreservingₗᵢ_apply] using
    ht1.trans ht2

/-- Rewrites a `μHE[1]` surface integral on a box facet as a 1D integral over `Ioo (a dir)
  (b dir)` against `boxSideTrace`. -/
theorem setIntegral_polyhedronFacet_eq_setIntegral_Ioo {a b : Fin 2 → ℝ}
    (hab : ∀ i, a i < b i) (dir : Fin 2) (upper : Bool)
    {hp : (2 : ℝ≥0∞) ≠ ⊤}
    {hbdd : IsBounded (TauCeti.openPolyhedron (TauCeti.polyhedronBoxNormal (ι := Fin 2))
      (TauCeti.polyhedronBoxThreshold a b))}
    (g : EuclideanSpace ℝ (Fin 2) → ℝ) (u : TauCeti.W1p volume (openBox a b) 2) :
    ∫ x in TauCeti.polyhedronFacet TauCeti.polyhedronBoxNormal
        (TauCeti.polyhedronBoxThreshold a b) (boxSideToSum dir upper),
        g x * TauCeti.W1p.polyhedronFacetTrace hp hbdd
          (boxSideToSum dir upper)
          (TauCeti.W1p.restrictL (openPolyhedronOpens_eq_openBox a b).le u) x ∂μHE[1] =
      ∫ t in Ioo (a dir) (b dir),
        g (boxSideEmbed a b dir upper t) * boxSideTrace hab dir upper u t := by
  have hmp1 := measurePreserving_boxSideEmbed hab dir upper
  have hemb := (isometry_boxSideEmbed a b dir upper).isClosedEmbedding.measurableEmbedding
  set uΩ := TauCeti.W1p.restrictL (openPolyhedronOpens_eq_openBox a b).le u
  set tr := TauCeti.W1p.polyhedronFacetTrace hp hbdd (boxSideToSum dir upper) uΩ
  change ∫ x, g x * tr x ∂((μHE[1] : Measure (EuclideanSpace ℝ (Fin 2))).restrict _) = _
  rw [← hmp1.map_eq, hemb.integral_map]
  have hmp_fr := measurePreserving_boxSideEmbed_finrank hab dir upper
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_compMeasurePreserving tr hmp_fr] with t ht
  have hproof1 : hp = two_ne_top := Subsingleton.elim _ _
  have hproof2 : hbdd = isBounded_openPolyhedron_box a b := Subsingleton.elim _ _
  subst hproof1; subst hproof2
  simpa only [boxSideTrace, ContinuousLinearMap.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap, Lp.compMeasurePreservingₗᵢ_apply,
    Function.comp_apply] using congrArg (g (boxSideEmbed a b dir upper t) * ·) ht.symm

/-- Smooth test functions on `ℝ^n` (`0 < n`) restrict to a dense subspace of
  `W^{1, 2}(openBox a b)`. -/
theorem denseRange_restrictL_ofTestFunctionₗ_openBox {n : ℕ} [NeZero n] (a b : Fin n → ℝ) :
    DenseRange fun φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℝ) ↦
      TauCeti.W1p.restrictL (le_top : openBox a b ≤ ⊤)
        (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 φ) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := inferInstance
  set Ω := TauCeti.openPolyhedronOpens (TauCeti.polyhedronBoxNormal (ι := Fin n))
    (TauCeti.polyhedronBoxThreshold a b)
  have hd := TauCeti.W1p.denseRange_restrictL_ofTestFunctionₗ_openPolyhedron
    (F := EuclideanSpace ℝ (Fin n)) (p := 2) two_ne_top
    (isBounded_openPolyhedron_box a b)
  have hle1 : openBox a b ≤ Ω := (openPolyhedronOpens_eq_openBox a b).ge
  have hle2 : Ω ≤ openBox a b := (openPolyhedronOpens_eq_openBox a b).le
  have hsurj : Function.Surjective
      (TauCeti.W1p.restrictL (mu := volume) (p := 2) hle1) := fun u ↦
    ⟨TauCeti.W1p.restrictL hle2 u, by
      rw [TauCeti.W1p.restrictL_restrictL, TauCeti.W1p.restrictL_self]⟩
  have hcomp : (fun φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin n))), ℝ) ↦
      TauCeti.W1p.restrictL (le_top : openBox a b ≤ ⊤)
        (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 φ)) =
      (TauCeti.W1p.restrictL hle1) ∘ fun φ ↦
        TauCeti.W1p.restrictL (le_top : Ω ≤ ⊤)
          (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 φ) := by
    ext φ : 1; simp only [Function.comp_apply, TauCeti.W1p.restrictL_restrictL]
  rw [hcomp]
  exact hsurj.denseRange.comp hd (TauCeti.W1p.restrictL hle1).continuous

/-- Almost-everywhere inter-element continuity of `boxSideTrace` across a shared interior side. -/
theorem boxSideTrace_adjacent_ae_eq {a₁ b₁ a₂ b₂ c d : Fin 2 → ℝ}
    (hab₁ : ∀ i, a₁ i < b₁ i) (hab₂ : ∀ i, a₂ i < b₂ i)
    (h₁ : openBox a₁ b₁ ≤ openBox c d) (h₂ : openBox a₂ b₂ ≤ openBox c d)
    (dir : Fin 2) (hemb : boxSideEmbed a₁ b₁ dir true = boxSideEmbed a₂ b₂ dir false)
    (ha : a₁ dir = a₂ dir) (hb : b₁ dir = b₂ dir)
    (u : TauCeti.W1p volume (openBox c d) 2) :
    (boxSideTrace hab₁ dir true (TauCeti.W1p.restrictL h₁ u) : ℝ → ℝ)
      =ᵐ[volume.restrict (Ioo (a₁ dir) (b₁ dir))]
      boxSideTrace hab₂ dir false (TauCeti.W1p.restrictL h₂ u) := by
  have hmeas : volume.restrict (Ioo (a₁ dir) (b₁ dir)) ≤
      (1 : ℝ≥0∞) • volume.restrict (Ioo (a₂ dir) (b₂ dir)) := by rw [one_smul, ha, hb]
  let R : Lp ℝ (2 : ℝ≥0∞) (volume.restrict (Ioo (a₂ dir) (b₂ dir))) →L[ℝ]
      Lp ℝ (2 : ℝ≥0∞) (volume.restrict (Ioo (a₁ dir) (b₁ dir))) :=
    Lp.LpToLpOfMeasureLeSMul ENNReal.one_ne_top hmeas
  let L₁ := (boxSideTrace hab₁ dir true).comp (TauCeti.W1p.restrictL h₁)
  let L₂ := R.comp ((boxSideTrace hab₂ dir false).comp (TauCeti.W1p.restrictL h₂))
  have hL : L₁ u = L₂ u := by
    refine DenseRange.induction_on (denseRange_restrictL_ofTestFunctionₗ_openBox c d) u
      (isClosed_eq L₁.continuous L₂.continuous) fun φ ↦ Lp.ext ?_
    have ht₁ := boxSideTrace_ae_eq_of_continuousOn hab₁ dir true φ.continuous.continuousOn
      (TauCeti.W1p.value_restrictL_ofTestFunctionₗ_ae (mu := volume) (p := 2) le_top φ)
    have ht₂ := boxSideTrace_ae_eq_of_continuousOn hab₂ dir false φ.continuous.continuousOn
      (TauCeti.W1p.value_restrictL_ofTestFunctionₗ_ae (mu := volume) (p := 2) le_top φ)
    have ht₂' : boxSideTrace hab₂ dir false
        (TauCeti.W1p.restrictL (le_top : openBox a₂ b₂ ≤ ⊤)
          (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 φ))
        =ᵐ[volume.restrict (Ioo (a₁ dir) (b₁ dir))]
        fun t ↦ (φ : _ → ℝ) (boxSideEmbed a₁ b₁ dir true t) := by rw [ha, hb, hemb]; exact ht₂
    simp only [L₁, L₂, ContinuousLinearMap.comp_apply, TauCeti.W1p.restrictL_restrictL]
    exact ht₁.trans ((Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.one_ne_top hmeas _).trans ht₂').symm
  simpa only [L₁, L₂, ContinuousLinearMap.comp_apply] using
    (Filter.EventuallyEq.rfl.trans
      (hL ▸ Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.one_ne_top hmeas _))

/-- `L^2`-space equality of adjacent `boxSideTrace` values across a shared internal interface. -/
theorem boxSideTrace_adjacent_eq {a₁ b₁ a₂ b₂ c d : Fin 2 → ℝ}
    (hab₁ : ∀ i, a₁ i < b₁ i) (hab₂ : ∀ i, a₂ i < b₂ i)
    (h₁ : openBox a₁ b₁ ≤ openBox c d) (h₂ : openBox a₂ b₂ ≤ openBox c d)
    (dir : Fin 2) (hemb : boxSideEmbed a₁ b₁ dir true = boxSideEmbed a₂ b₂ dir false)
    (ha : a₁ dir = a₂ dir) (hb : b₁ dir = b₂ dir)
    (u : TauCeti.W1p volume (openBox c d) 2) :
    (congrArg₂ Ioo ha hb ▸ boxSideTrace hab₁ dir true (TauCeti.W1p.restrictL h₁ u) :
        Lp ℝ (2 : ℝ≥0∞) (volume.restrict (Ioo (a₂ dir) (b₂ dir)))) =
      boxSideTrace hab₂ dir false (TauCeti.W1p.restrictL h₂ u) := by
  have hae := boxSideTrace_adjacent_ae_eq hab₁ hab₂ h₁ h₂ dir hemb ha hb u
  have hcast : ∀ {I₁ I₂ : Set ℝ} (hI : I₁ = I₂)
      (w₁ : Lp ℝ (2 : ℝ≥0∞) (volume.restrict I₁))
      (w₂ : Lp ℝ (2 : ℝ≥0∞) (volume.restrict I₂)),
      (w₁ : ℝ → ℝ) =ᵐ[volume.restrict I₁] w₂ →
      (hI ▸ w₁ : Lp ℝ (2 : ℝ≥0∞) (volume.restrict I₂)) = w₂ := by
    rintro I _ rfl w₁ w₂ h; exact Lp.ext h
  exact hcast (congrArg₂ Ioo ha hb) _ _ hae

/-- Equality of 1D interface integrals across an internal edge shared by two sub-rectangles. -/
theorem setIntegral_boxSideTrace_adjacent {a₁ b₁ a₂ b₂ c d : Fin 2 → ℝ}
    (hab₁ : ∀ i, a₁ i < b₁ i) (hab₂ : ∀ i, a₂ i < b₂ i)
    (h₁ : openBox a₁ b₁ ≤ openBox c d) (h₂ : openBox a₂ b₂ ≤ openBox c d)
    (dir : Fin 2) (hemb : boxSideEmbed a₁ b₁ dir true = boxSideEmbed a₂ b₂ dir false)
    (ha : a₁ dir = a₂ dir) (hb : b₁ dir = b₂ dir)
    (g : ℝ → ℝ) (u : TauCeti.W1p volume (openBox c d) 2) :
    ∫ t in Ioo (a₁ dir) (b₁ dir),
        boxSideTrace hab₁ dir true (TauCeti.W1p.restrictL h₁ u) t * g t =
      ∫ t in Ioo (a₂ dir) (b₂ dir),
        boxSideTrace hab₂ dir false (TauCeti.W1p.restrictL h₂ u) t * g t := by
  have hae := boxSideTrace_adjacent_ae_eq hab₁ hab₂ h₁ h₂ dir hemb ha hb u
  have hmeas : volume.restrict (Ioo (a₁ dir) (b₁ dir)) =
      volume.restrict (Ioo (a₂ dir) (b₂ dir)) := by rw [ha, hb]
  exact (integral_congr_ae (hae.mono fun _ ht ↦ by rw [ht])).trans (by rw [hmeas])

private theorem Ioo_subset_of_openBox_le {a b c d : Fin 2 → ℝ}
    (hab : ∀ i, a i < b i) (hsub : openBox a b ≤ openBox c d) (dir : Fin 2) :
    Ioo (a dir) (b dir) ⊆ Ioo (c dir) (d dir) := fun t ht ↦ by
  let p : EuclideanSpace ℝ (Fin 2) :=
    WithLp.toLp 2 fun i ↦ if i = dir then t else (a i + b i) / 2
  have hp : p ∈ openBox a b := mem_openBox_iff.mpr fun i ↦ by
    by_cases hi : i = dir
    · subst hi; simpa [p] using ht
    · have := hab i
      change a i < (if i = dir then t else (a i + b i) / 2) ∧
        (if i = dir then t else (a i + b i) / 2) < b i
      simp only [hi, ↓reduceIte]; constructor <;> linarith
  simpa [p] using mem_openBox_iff.mp (hsub hp) dir

/-- Restriction consistency of `boxSideTrace` to a sub-rectangle sharing the `(dir, upper)`
  boundary hyperplane of `openBox c d`. -/
theorem boxSideTrace_subbox_ae_eq {a b c d : Fin 2 → ℝ}
    (hab : ∀ i, a i < b i) (hcd : ∀ i, c i < d i)
    (hsub : openBox a b ≤ openBox c d) (dir : Fin 2) (upper : Bool)
    (hbdry : (if upper then b else a) (finTwoOther dir) =
      (if upper then d else c) (finTwoOther dir))
    (u : TauCeti.W1p volume (openBox c d) 2) :
    boxSideTrace hab dir upper (TauCeti.W1p.restrictL hsub u)
      =ᵐ[volume.restrict (Ioo (a dir) (b dir))]
      boxSideTrace hcd dir upper u := by
  have hIoo := Ioo_subset_of_openBox_le hab hsub dir
  have hemb : boxSideEmbed a b dir upper = boxSideEmbed c d dir upper := by
    ext t m; fin_cases dir <;> fin_cases m
    · simp
    · cases upper <;> simpa using hbdry
    · cases upper <;> simpa using hbdry
    · simp
  have hmeas : volume.restrict (Ioo (a dir) (b dir)) ≤
      (1 : ℝ≥0∞) • volume.restrict (Ioo (c dir) (d dir)) := by
    rw [one_smul]; exact Measure.restrict_mono hIoo le_rfl
  let R : Lp ℝ (2 : ℝ≥0∞) (volume.restrict (Ioo (c dir) (d dir))) →L[ℝ]
      Lp ℝ (2 : ℝ≥0∞) (volume.restrict (Ioo (a dir) (b dir))) :=
    Lp.LpToLpOfMeasureLeSMul ENNReal.one_ne_top hmeas
  let L₁ := (boxSideTrace hab dir upper).comp (TauCeti.W1p.restrictL hsub)
  let L₂ := R.comp (boxSideTrace hcd dir upper)
  have hL : L₁ u = L₂ u := by
    refine DenseRange.induction_on (denseRange_restrictL_ofTestFunctionₗ_openBox c d) u
      (isClosed_eq L₁.continuous L₂.continuous) fun φ ↦ Lp.ext ?_
    have ht_ab := boxSideTrace_ae_eq_of_continuousOn hab dir upper φ.continuous.continuousOn
      (TauCeti.W1p.value_restrictL_ofTestFunctionₗ_ae (mu := volume) (p := 2) le_top φ)
    have ht_cd := ae_restrict_of_ae_restrict_of_subset hIoo
      (boxSideTrace_ae_eq_of_continuousOn hcd dir upper φ.continuous.continuousOn
        (TauCeti.W1p.value_restrictL_ofTestFunctionₗ_ae (mu := volume) (p := 2) le_top φ))
    rw [← hemb] at ht_cd
    simp only [L₁, L₂, ContinuousLinearMap.comp_apply, TauCeti.W1p.restrictL_restrictL]
    exact ht_ab.trans
      ((Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.one_ne_top hmeas _).trans ht_cd).symm
  simpa only [L₁, L₂, ContinuousLinearMap.comp_apply] using
    (Filter.EventuallyEq.rfl.trans
      (hL ▸ Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.one_ne_top hmeas _))

/-- Zero-trace inheritance on boundary-aligned sub-rectangles. -/
theorem boxSideTrace_subbox_eq_zero {a b c d : Fin 2 → ℝ}
    (hab : ∀ i, a i < b i) (hcd : ∀ i, c i < d i)
    (hsub : openBox a b ≤ openBox c d) (dir : Fin 2) (upper : Bool)
    (hbdry : (if upper then b else a) (finTwoOther dir) =
      (if upper then d else c) (finTwoOther dir))
    {u : TauCeti.W1p volume (openBox c d) 2}
    (hu : boxSideTrace hcd dir upper u = 0) :
    boxSideTrace hab dir upper (TauCeti.W1p.restrictL hsub u) = 0 := by
  rw [Lp.eq_zero_iff_ae_eq_zero] at hu ⊢
  exact (boxSideTrace_subbox_ae_eq hab hcd hsub dir upper hbdry u).trans
    (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_of_openBox_le hab hsub dir) hu)

end BoxSideTrace

/-! ### Part 3: 2D Hyperrectangle Sobolev Green's First and Second Identities -/

section GreenIdentities

private theorem integrableOn_cont_mul_lp {E : Type*} [NormedAddCommGroup E]
    [MeasureSpace E] [BorelSpace E] [ProperSpace E] [(volume : Measure E).IsAddHaarMeasure]
    {s : Set E} (hs_bdd : IsBounded s) (hs_meas : MeasurableSet s)
    {g : E → ℝ} (hg : Continuous g) (f : Lp ℝ (2 : ℝ≥0∞) (volume.restrict s)) :
    Integrable (fun x ↦ g x * f x) (volume.restrict s) ∧
      Integrable (fun x ↦ f x * g x) (volume.restrict s) := by
  have : IsFiniteMeasure (volume.restrict s) :=
    ⟨by
      rw [Measure.restrict_apply_univ]
      exact lt_of_le_of_lt (measure_mono subset_closure) hs_bdd.isCompact_closure.measure_lt_top⟩
  obtain ⟨C, hC⟩ := hs_bdd.isCompact_closure.exists_bound_of_continuousOn hg.continuousOn
  have h1 : Integrable (fun x ↦ g x * f x) (volume.restrict s) :=
    ((Lp.memLp f).integrable one_le_two).bdd_mul hg.aestronglyMeasurable
      ((ae_restrict_iff' hs_meas).mpr (Eventually.of_forall fun x hx ↦ hC x (subset_closure hx)))
  exact ⟨h1, by simpa only [mul_comm] using h1⟩

/-- Coordinate Sobolev integration by parts on `openBox a b` in `ℝ²`, expressed as a sum over
  all four oriented rectangle sides. -/
theorem setIntegral_openBox_partialDeriv_mul_add_mul_wkpPartialDeriv
    {a b : Fin 2 → ℝ} (hab : ∀ i, a i < b i)
    (u : TauCeti.Wkp volume (openBox a b) 2 1)
    {χ : EuclideanSpace ℝ (Fin 2) → ℝ} (hχ : ContDiff ℝ 1 χ) (m : Fin 2) :
    ∫ x in (openBox a b : Set (EuclideanSpace ℝ (Fin 2))),
        (PaperLib.Analysis.PDE.partialDeriv m χ x * TauCeti.Wkp.value 1 u x +
          χ x * TauCeti.Wkp.value 0 (wkpPartialDeriv m 0 u) x) =
      ∑ dir : Fin 2, ∑ upper : Bool,
        boxSideNormal dir upper m *
          ∫ t in Ioo (a dir) (b dir),
            χ (boxSideEmbed a b dir upper t) * boxSideTrace hab dir upper u t := by
  set uΩ : TauCeti.W1p volume
      (TauCeti.openPolyhedronOpens (TauCeti.polyhedronBoxNormal (ι := Fin 2))
        (TauCeti.polyhedronBoxThreshold a b)) 2 :=
    TauCeti.W1p.restrictL (openPolyhedronOpens_eq_openBox a b).le u
  have hgg := TauCeti.W1p.setIntegral_openPolyhedron_fderiv_mul_value_add_mul_inner_gradient
    two_ne_top TauCeti.norm_polyhedronBoxNormal TauCeti.pairwise_ne_polyhedronBoxNormal
    (isBounded_openPolyhedron_box a b) uΩ hχ (EuclideanSpace.single m 1)
  have hlhs : ∫ x in TauCeti.openPolyhedron (TauCeti.polyhedronBoxNormal (ι := Fin 2))
        (TauCeti.polyhedronBoxThreshold a b),
        (fderiv ℝ χ x (EuclideanSpace.single m 1) * TauCeti.W1p.value uΩ x +
          χ x * ⟪EuclideanSpace.single m 1, TauCeti.W1p.gradient uΩ x⟫_ℝ) =
      ∫ x in (openBox a b : Set (EuclideanSpace ℝ (Fin 2))),
        (PaperLib.Analysis.PDE.partialDeriv m χ x * TauCeti.Wkp.value 1 u x +
          χ x * TauCeti.Wkp.value 0 (wkpPartialDeriv m 0 u) x) := by
    have hv : TauCeti.W1p.value uΩ =ᵐ[volume.restrict (openBox a b)] TauCeti.Wkp.value 1 u := by
      rw [TauCeti.Wkp.value_one u]
      have h := TauCeti.W1p.value_restrictL_ae (openPolyhedronOpens_eq_openBox a b).le u
      change _ =ᵐ[volume.restrict (TauCeti.openPolyhedron _ _)] _ at h
      rwa [openPolyhedron_eq_openBox] at h
    have hg : TauCeti.W1p.gradient uΩ =ᵐ[volume.restrict (openBox a b)]
        TauCeti.W1p.gradient u := by
      have h := TauCeti.W1p.gradient_restrictL_ae (openPolyhedronOpens_eq_openBox a b).le u
      change _ =ᵐ[volume.restrict (TauCeti.openPolyhedron _ _)] _ at h
      rwa [openPolyhedron_eq_openBox] at h
    rw [openPolyhedron_eq_openBox]
    refine integral_congr_ae ?_
    filter_upwards [hv, hg, value_wkpLineDeriv_zero_ae u (EuclideanSpace.single m 1)]
      with x hxv hxg hxw
    rw [hxv, hxg, real_inner_comm, wkpPartialDeriv_def, hxw]
    rfl
  rw [← hlhs, hgg]
  have hfr : finrank ℝ (EuclideanSpace ℝ (Fin 2)) - 1 = 1 := by simp
  simp_rw [hfr]; rw [sum_boxSideToSum]
  refine Finset.sum_congr rfl fun dir _ ↦ Finset.sum_congr rfl fun upper _ ↦ ?_
  have hn : ⟪EuclideanSpace.single m (1 : ℝ),
      TauCeti.polyhedronBoxNormal (boxSideToSum dir upper)⟫_ℝ = boxSideNormal dir upper m := by
    change ⟪EuclideanSpace.single m (1 : ℝ), boxSideNormal dir upper⟫_ℝ = _
    simp [EuclideanSpace.inner_single_left]
  rw [hn, setIntegral_polyhedronFacet_eq_setIntegral_Ioo hab dir upper χ u]

/-- Explicit two-side difference form of coordinate Sobolev integration by parts on `openBox a b`
  along the opposing sides in tangential direction `finTwoOther m`. -/
theorem setIntegral_openBox_partialDeriv_mul_add_mul_wkpPartialDeriv_sub
    {a b : Fin 2 → ℝ} (hab : ∀ i, a i < b i)
    (u : TauCeti.Wkp volume (openBox a b) 2 1)
    {χ : EuclideanSpace ℝ (Fin 2) → ℝ} (hχ : ContDiff ℝ 1 χ) (m : Fin 2) :
    ∫ x in (openBox a b : Set (EuclideanSpace ℝ (Fin 2))),
        (PaperLib.Analysis.PDE.partialDeriv m χ x * TauCeti.Wkp.value 1 u x +
          χ x * TauCeti.Wkp.value 0 (wkpPartialDeriv m 0 u) x) =
      (∫ t in Ioo (a (finTwoOther m)) (b (finTwoOther m)),
          χ (boxSideEmbed a b (finTwoOther m) true t) *
            boxSideTrace hab (finTwoOther m) true u t) -
        ∫ t in Ioo (a (finTwoOther m)) (b (finTwoOther m)),
          χ (boxSideEmbed a b (finTwoOther m) false t) *
            boxSideTrace hab (finTwoOther m) false u t := by
  rw [setIntegral_openBox_partialDeriv_mul_add_mul_wkpPartialDeriv hab u hχ m]
  fin_cases m
  · change _ = (∫ t in Ioo (a 1) (b 1),
        χ (boxSideEmbed a b 1 true t) * boxSideTrace hab 1 true u t) -
      ∫ t in Ioo (a 1) (b 1),
        χ (boxSideEmbed a b 1 false t) * boxSideTrace hab 1 false u t
    rw [Fin.sum_univ_two]; simp [sub_eq_add_neg]
  · change _ = (∫ t in Ioo (a 0) (b 0),
        χ (boxSideEmbed a b 0 true t) * boxSideTrace hab 0 true u t) -
      ∫ t in Ioo (a 0) (b 0),
        χ (boxSideEmbed a b 0 false t) * boxSideTrace hab 0 false u t
    rw [Fin.sum_univ_two]; simp [sub_eq_add_neg]

/-- Vector-field Sobolev Green's first identity on `openBox a b` in `ℝ²`. -/
theorem setIntegral_openBox_grad_inner
    {a b : Fin 2 → ℝ} (hab : ∀ i, a i < b i)
    (u : TauCeti.Wkp volume (openBox a b) 2 1)
    {q : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ} (hq : ∀ m, ContDiff ℝ 1 (q m)) :
    ∫ x in (openBox a b : Set (EuclideanSpace ℝ (Fin 2))),
        (∑ m : Fin 2, TauCeti.Wkp.value 0 (wkpPartialDeriv m 0 u) x * q m x) =
      -(∫ x in (openBox a b : Set (EuclideanSpace ℝ (Fin 2))),
          TauCeti.Wkp.value 1 u x * ∑ m : Fin 2, PaperLib.Analysis.PDE.partialDeriv m (q m) x) +
        ∑ dir : Fin 2, ∑ upper : Bool,
          ∫ t in Ioo (a dir) (b dir),
            boxSideTrace hab dir upper u t *
              ∑ m : Fin 2, q m (boxSideEmbed a b dir upper t) * boxSideNormal dir upper m := by
  have hQ_bdd := isBounded_openBox a b; have hQ_meas := (openBox a b).isOpen.measurableSet
  have hint_grad : ∀ m : Fin 2,
      Integrable (fun x ↦ TauCeti.Wkp.value 0 (wkpPartialDeriv m 0 u) x * q m x)
        (volume.restrict (openBox a b : Set _)) := fun m ↦
    (integrableOn_cont_mul_lp hQ_bdd hQ_meas (hq m).continuous _).2
  have hint_div : ∀ m : Fin 2,
      Integrable (fun x ↦ TauCeti.Wkp.value 1 u x * PaperLib.Analysis.PDE.partialDeriv m (q m) x)
        (volume.restrict (openBox a b : Set _)) := fun m ↦
    (integrableOn_cont_mul_lp hQ_bdd hQ_meas
      ((ContDiff.partialDeriv (hq m) (m := 0) (by norm_num) m).continuous) _).2
  have hint_side : ∀ (dir : Fin 2) (upper : Bool) (m : Fin 2),
      Integrable (fun t ↦ boxSideTrace hab dir upper u t *
          (q m (boxSideEmbed a b dir upper t) * boxSideNormal dir upper m))
        (volume.restrict (Ioo (a dir) (b dir))) := fun dir upper m ↦
    (integrableOn_cont_mul_lp (Metric.isBounded_Ioo (a dir) (b dir)) measurableSet_Ioo
      (((hq m).continuous.comp (isometry_boxSideEmbed a b dir upper).continuous).mul
        continuous_const) _).2
  have hstep : ∀ m : Fin 2,
      ∫ x in (openBox a b : Set _), TauCeti.Wkp.value 0 (wkpPartialDeriv m 0 u) x * q m x =
        -(∫ x in (openBox a b : Set _),
            TauCeti.Wkp.value 1 u x * PaperLib.Analysis.PDE.partialDeriv m (q m) x) +
          ∑ dir : Fin 2, ∑ upper : Bool, ∫ t in Ioo (a dir) (b dir),
            boxSideTrace hab dir upper u t *
              (q m (boxSideEmbed a b dir upper t) * boxSideNormal dir upper m) := fun m ↦ by
    have hibp := setIntegral_openBox_partialDeriv_mul_add_mul_wkpPartialDeriv hab u (hq m) m
    have hlhs : ∫ x in (openBox a b : Set _),
        (PaperLib.Analysis.PDE.partialDeriv m (q m) x * TauCeti.Wkp.value 1 u x +
          q m x * TauCeti.Wkp.value 0 (wkpPartialDeriv m 0 u) x) =
        (∫ x in (openBox a b : Set _),
          TauCeti.Wkp.value 1 u x * PaperLib.Analysis.PDE.partialDeriv m (q m) x) +
          ∫ x in (openBox a b : Set _),
            TauCeti.Wkp.value 0 (wkpPartialDeriv m 0 u) x * q m x := by
      rw [show (fun x ↦ PaperLib.Analysis.PDE.partialDeriv m (q m) x * TauCeti.Wkp.value 1 u x +
            q m x * TauCeti.Wkp.value 0 (wkpPartialDeriv m 0 u) x) =
          (fun x ↦ TauCeti.Wkp.value 1 u x * PaperLib.Analysis.PDE.partialDeriv m (q m) x +
            TauCeti.Wkp.value 0 (wkpPartialDeriv m 0 u) x * q m x) by ext x; ring,
        integral_add (hint_div m) (hint_grad m)]
    have hrhs : (∑ dir : Fin 2, ∑ upper : Bool, boxSideNormal dir upper m *
        ∫ t in Ioo (a dir) (b dir),
          q m (boxSideEmbed a b dir upper t) * boxSideTrace hab dir upper u t) =
        ∑ dir : Fin 2, ∑ upper : Bool, ∫ t in Ioo (a dir) (b dir),
          boxSideTrace hab dir upper u t *
            (q m (boxSideEmbed a b dir upper t) * boxSideNormal dir upper m) :=
      Finset.sum_congr rfl fun dir _ ↦ Finset.sum_congr rfl fun upper _ ↦ by
        rw [← integral_const_mul]; exact integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)
    linarith
  rw [integral_finsetSum Finset.univ fun m _ ↦ hint_grad m]
  simp_rw [hstep, Finset.sum_add_distrib, Finset.sum_neg_distrib]
  congr 1
  · simp_rw [Finset.mul_sum]; rw [integral_finsetSum Finset.univ fun m _ ↦ hint_div m]
  · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun dir _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun upper _ ↦ ?_
    simp_rw [Finset.mul_sum]; rw [integral_finsetSum Finset.univ fun m _ ↦ hint_side dir upper m]

/-- Sobolev Green's second identity on `openBox a b` in `ℝ²` (`u ∈ W^{2, 2}`, `τ ∈ C²(ℝ²)`). -/
theorem setIntegral_openBox_wkpLaplacian_mul
    {a b : Fin 2 → ℝ} (hab : ∀ i, a i < b i)
    (u : TauCeti.Wkp volume (openBox a b) 2 2)
    {τ : EuclideanSpace ℝ (Fin 2) → ℝ} (hτ : ContDiff ℝ 2 τ) :
    ∫ x in (openBox a b : Set (EuclideanSpace ℝ (Fin 2))),
        TauCeti.Wkp.value 0 (wkpLaplacian 0 u) x * τ x =
      (∫ x in (openBox a b : Set (EuclideanSpace ℝ (Fin 2))),
          TauCeti.Wkp.value 2 u x * Δ τ x) -
        (∑ dir : Fin 2, ∑ upper : Bool,
          ∫ t in Ioo (a dir) (b dir),
            boxSideTrace hab dir upper (TauCeti.Wkp.lowerOrder 1 u) t *
              ∑ m : Fin 2,
                PaperLib.Analysis.PDE.partialDeriv m τ (boxSideEmbed a b dir upper t) *
                  boxSideNormal dir upper m) +
        ∑ dir : Fin 2, ∑ upper : Bool,
          ∫ t in Ioo (a dir) (b dir),
            (∑ m : Fin 2,
              boxSideTrace hab dir upper (wkpPartialDeriv m 1 u) t *
                boxSideNormal dir upper m) *
              τ (boxSideEmbed a b dir upper t) := by
  have hQ_bdd := isBounded_openBox a b; have hQ_meas := (openBox a b).isOpen.measurableSet
  have hτ1 : ContDiff ℝ 1 τ := hτ.of_le (by norm_num)
  have hdτ : ∀ m : Fin 2, ContDiff ℝ 1 (PaperLib.Analysis.PDE.partialDeriv m τ) := fun m ↦
    ContDiff.partialDeriv hτ (by norm_num) m
  have hlhs_sum : ∫ x in (openBox a b : Set _),
      TauCeti.Wkp.value 0 (wkpLaplacian 0 u) x * τ x =
      ∑ m : Fin 2, ∫ x in (openBox a b : Set _),
        TauCeti.Wkp.value 0 (wkpPartialDeriv m 0 (wkpPartialDeriv m 1 u)) x * τ x := by
    have hae : (fun x ↦ TauCeti.Wkp.value 0 (wkpLaplacian 0 u) x * τ x)
        =ᵐ[volume.restrict (openBox a b)]
        fun x ↦ ∑ m : Fin 2,
          TauCeti.Wkp.value 0 (wkpPartialDeriv m 0 (wkpPartialDeriv m 1 u)) x * τ x := by
      filter_upwards [TauCeti.Wkp.value_finsetSum_ae 0 Finset.univ
        (fun m : Fin 2 ↦ wkpPartialDeriv m 0 (wkpPartialDeriv m 1 u))] with x hx
      rw [wkpLaplacian_def, hx, Finset.sum_mul]
    rw [integral_congr_ae hae, integral_finsetSum Finset.univ fun m _ ↦
      (integrableOn_cont_mul_lp hQ_bdd hQ_meas hτ.continuous _).2]
  have hstep1 : ∀ m : Fin 2,
      ∫ x in (openBox a b : Set _),
          TauCeti.Wkp.value 0 (wkpPartialDeriv m 0 (wkpPartialDeriv m 1 u)) x * τ x =
        -(∫ x in (openBox a b : Set _),
            TauCeti.Wkp.value 0 (wkpPartialDeriv m 0 (TauCeti.Wkp.lowerOrder 1 u)) x *
              PaperLib.Analysis.PDE.partialDeriv m τ x) +
          ∑ dir : Fin 2, ∑ upper : Bool, ∫ t in Ioo (a dir) (b dir),
            (boxSideTrace hab dir upper (wkpPartialDeriv m 1 u) t *
              boxSideNormal dir upper m) * τ (boxSideEmbed a b dir upper t) := fun m ↦ by
    have hibp := setIntegral_openBox_partialDeriv_mul_add_mul_wkpPartialDeriv hab
      (wkpPartialDeriv m 1 u) hτ1 m
    rw [TauCeti.Wkp.value_succ 0, lowerOrder_wkpPartialDeriv] at hibp
    have hint1 := (integrableOn_cont_mul_lp hQ_bdd hQ_meas (hdτ m).continuous
      (TauCeti.Wkp.value 0 (wkpPartialDeriv m 0 (TauCeti.Wkp.lowerOrder 1 u)))).2
    have hint2 := (integrableOn_cont_mul_lp hQ_bdd hQ_meas hτ.continuous
      (TauCeti.Wkp.value 0 (wkpPartialDeriv m 0 (wkpPartialDeriv m 1 u)))).2
    have hlhs_m : ∫ x in (openBox a b : Set _),
        (PaperLib.Analysis.PDE.partialDeriv m τ x *
          TauCeti.Wkp.value 0 (wkpPartialDeriv m 0 (TauCeti.Wkp.lowerOrder 1 u)) x +
          τ x * TauCeti.Wkp.value 0 (wkpPartialDeriv m 0 (wkpPartialDeriv m 1 u)) x) =
        (∫ x in (openBox a b : Set _),
          TauCeti.Wkp.value 0 (wkpPartialDeriv m 0 (TauCeti.Wkp.lowerOrder 1 u)) x *
            PaperLib.Analysis.PDE.partialDeriv m τ x) +
          ∫ x in (openBox a b : Set _),
            TauCeti.Wkp.value 0 (wkpPartialDeriv m 0 (wkpPartialDeriv m 1 u)) x * τ x := by
      rw [show (fun x ↦ PaperLib.Analysis.PDE.partialDeriv m τ x *
            TauCeti.Wkp.value 0 (wkpPartialDeriv m 0 (TauCeti.Wkp.lowerOrder 1 u)) x +
            τ x * TauCeti.Wkp.value 0 (wkpPartialDeriv m 0 (wkpPartialDeriv m 1 u)) x) =
          (fun x ↦ TauCeti.Wkp.value 0 (wkpPartialDeriv m 0 (TauCeti.Wkp.lowerOrder 1 u)) x *
            PaperLib.Analysis.PDE.partialDeriv m τ x +
            TauCeti.Wkp.value 0 (wkpPartialDeriv m 0 (wkpPartialDeriv m 1 u)) x * τ x) by
            ext x; ring,
        integral_add hint1 hint2]
    have hrhs_m : (∑ dir : Fin 2, ∑ upper : Bool, boxSideNormal dir upper m *
        ∫ t in Ioo (a dir) (b dir),
          τ (boxSideEmbed a b dir upper t) *
            boxSideTrace hab dir upper (wkpPartialDeriv m 1 u) t) =
        ∑ dir : Fin 2, ∑ upper : Bool, ∫ t in Ioo (a dir) (b dir),
          (boxSideTrace hab dir upper (wkpPartialDeriv m 1 u) t *
            boxSideNormal dir upper m) * τ (boxSideEmbed a b dir upper t) :=
      Finset.sum_congr rfl fun dir _ ↦ Finset.sum_congr rfl fun upper _ ↦ by
        rw [← integral_const_mul]; exact integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)
    linarith
  rw [hlhs_sum]; simp_rw [hstep1, Finset.sum_add_distrib, Finset.sum_neg_distrib]
  have hfirst : -(∑ m : Fin 2, ∫ x in (openBox a b : Set _),
        TauCeti.Wkp.value 0 (wkpPartialDeriv m 0 (TauCeti.Wkp.lowerOrder 1 u)) x *
          PaperLib.Analysis.PDE.partialDeriv m τ x) =
      (∫ x in (openBox a b : Set _), TauCeti.Wkp.value 2 u x * Δ τ x) -
        ∑ dir : Fin 2, ∑ upper : Bool, ∫ t in Ioo (a dir) (b dir),
          boxSideTrace hab dir upper (TauCeti.Wkp.lowerOrder 1 u) t *
            ∑ m : Fin 2, PaperLib.Analysis.PDE.partialDeriv m τ (boxSideEmbed a b dir upper t) *
              boxSideNormal dir upper m := by
    rw [← integral_finsetSum Finset.univ fun m _ ↦
      (integrableOn_cont_mul_lp hQ_bdd hQ_meas (hdτ m).continuous _).2,
      setIntegral_openBox_grad_inner hab (TauCeti.Wkp.lowerOrder 1 u) hdτ]
    have hΔ : ∫ x in (openBox a b : Set _),
        TauCeti.Wkp.value 1 (TauCeti.Wkp.lowerOrder 1 u) x *
          (∑ m : Fin 2,
            PaperLib.Analysis.PDE.partialDeriv m (PaperLib.Analysis.PDE.partialDeriv m τ) x) =
        ∫ x in (openBox a b : Set _), TauCeti.Wkp.value 2 u x * Δ τ x := by
      rw [← TauCeti.Wkp.value_succ 1 u]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [PaperLib.Analysis.PDE.laplacian_eq_sum_partialDeriv_of_contDiffAt hτ.contDiffAt]
    linarith
  have hsecond : (∑ m : Fin 2, ∑ dir : Fin 2, ∑ upper : Bool,
      ∫ t in Ioo (a dir) (b dir), (boxSideTrace hab dir upper (wkpPartialDeriv m 1 u) t *
        boxSideNormal dir upper m) * τ (boxSideEmbed a b dir upper t)) =
      ∑ dir : Fin 2, ∑ upper : Bool, ∫ t in Ioo (a dir) (b dir),
        (∑ m : Fin 2, boxSideTrace hab dir upper (wkpPartialDeriv m 1 u) t *
          boxSideNormal dir upper m) * τ (boxSideEmbed a b dir upper t) := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun dir _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun upper _ ↦ ?_
    simp_rw [Finset.sum_mul]
    rw [integral_finsetSum Finset.univ fun m _ ↦ by
      simpa only [mul_assoc] using
        (integrableOn_cont_mul_lp (Metric.isBounded_Ioo (a dir) (b dir)) measurableSet_Ioo
          (g := fun t ↦ boxSideNormal dir upper m * τ (boxSideEmbed a b dir upper t))
          (continuous_const.mul (hτ.continuous.comp
            (isometry_boxSideEmbed a b dir upper).continuous))
          (boxSideTrace hab dir upper (wkpPartialDeriv m 1 u))).2]
  rw [hfirst, hsecond]

end GreenIdentities

end FiniteElement

end
