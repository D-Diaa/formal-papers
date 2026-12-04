module

public import PaperLib.NumericalAnalysis.FiniteElement.SpaceTimePrism.Inverse
public import PaperLib.Order.Interval.Subdivision
public import Mathlib.Topology.ContinuousMap.Compact
public import TauCeti.Analysis.Sobolev.W1p.Interval.Representative
public import TauCeti.Analysis.Sobolev.Wkp.Basic

import Mathlib.MeasureTheory.Covering.OneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.Topology.MetricSpace.Holder

/-!
# Broken Fractional Sobolev Spaces and Mesh-Interface Trace Operators in One Dimension

This module develops one-dimensional scalar weak derivatives, continuous endpoint traces,
fractional 1D Morrey--Campanato embeddings, real-order interval Sobolev spaces $H^s(a, b)$
($s \ge 0$), broken Sobolev spaces $H^s(\mathcal{E}_h)$ on strict interval subdivisions,
inter-element and boundary jump/average trace operators, and the element-boundary to
mesh-interface summation identity.

## Main declarations

* `wkpIntervalDerivStep`, `wkpIntervalDeriv`, `norm_sq_wkp_eq_sum_wkpIntervalDeriv`,
  `wkpIntervalTrace`, `wkpIntervalDeriv_ae_eq_wkpIntervalTrace`
* `fractionalMorreyConst1D`, `exists_holderRepresentative_of_slobodeckijEnergy1D`
* `IntervalHs`, `intervalHsNorm`, `intervalHsTrace`, `wkpIntervalDeriv_ae_eq_intervalHsTrace`
* `BrokenHs`, `brokenCell`, `brokenHsNorm`, `brokenCellTrace`, `nodeJump`, `nodeAvg`,
  `sum_cell_boundary_eq_jump_avg`
-/

public section

noncomputable section

namespace NumericalAnalysis.DiscontinuousGalerkin

open Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ContDiff ENNReal NNReal Polynomial Topology

/-! ### 1. Scalar 1D Iterated Weak Derivatives and Traces on `(a, b)` -/

private def iterGradStepLIE1D (j : ℕ) :
    TauCeti.IteratedGradient ℝ (j + 1) ≃ₗᵢ[ℝ] TauCeti.IteratedGradient ℝ j where
  toFun A := A 1
  invFun v := ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) v
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv A := by ext; simp
  right_inv v := by change ((ContinuousLinearMap.id ℝ ℝ).smulRight v) 1 = v; simp
  norm_map' A := by
    change ‖A 1‖ = ‖A‖
    refine le_antisymm (by simpa using A.le_opNorm 1)
      (ContinuousLinearMap.opNorm_le_bound A (norm_nonneg _) fun x ↦ ?_)
    rw [show A x = x • A 1 by simpa using A.map_smul x (1 : ℝ), norm_smul, mul_comm]

private noncomputable def iterGradInnerStepLIE1D :
    (j : ℕ) → TauCeti.IteratedGradient ℝ (j + 1) ≃ₗᵢ[ℝ] TauCeti.IteratedGradient ℝ j
  | 0 => iterGradStepLIE1D 0
  | j + 1 =>
    { toFun := fun A ↦ (iterGradInnerStepLIE1D j).toLinearIsometry.toContinuousLinearMap.comp A
      invFun := fun B ↦
        (iterGradInnerStepLIE1D j).symm.toLinearIsometry.toContinuousLinearMap.comp B
      map_add' := fun _ _ ↦ by ext; simp
      map_smul' := fun _ _ ↦ by ext; simp
      left_inv := fun _ ↦ by ext; simp
      right_inv := fun _ ↦ by ext; simp
      norm_map' := fun A ↦ le_antisymm
        (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun x ↦ by
          simpa using A.le_opNorm x)
        (ContinuousLinearMap.opNorm_le_bound A (norm_nonneg _) fun x ↦ by
          simpa using ((iterGradInnerStepLIE1D j).toLinearIsometry.toContinuousLinearMap.comp
            A).le_opNorm x) }

private lemma norm_compLp_lie1D {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {μ : Measure ℝ}
    (e : E ≃ₗᵢ[ℝ] F) (f : Lp E 2 μ) :
    ‖e.toLinearIsometry.toContinuousLinearMap.compLp f‖ = ‖f‖ := by
  have hsq : ‖e.toLinearIsometry.toContinuousLinearMap.compLp f‖ ^ 2 = ‖f‖ ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq, ← Lp.integral_norm_sq_eq_norm_sq]
    exact integral_congr_ae
      ((e.toLinearIsometry.toContinuousLinearMap.coeFn_compLp f).mono fun x hx ↦ by simp [hx])
  nlinarith [norm_nonneg (e.toLinearIsometry.toContinuousLinearMap.compLp f), norm_nonneg f]

private noncomputable def wkpIntervalDerivAux (a b : ℝ) :
    (k : ℕ) → TauCeti.Wkp (volume : Measure ℝ) ⟨Ioo a b, isOpen_Ioo⟩ 2 (k + 1) →
      TauCeti.Wkp (volume : Measure ℝ) ⟨Ioo a b, isOpen_Ioo⟩ 2 k
  | 0, u => TauCeti.Wkp.iteratedGradient 0 u
  | 1, u =>
    let L := (iterGradInnerStepLIE1D 0).toLinearIsometry.toContinuousLinearMap
    let D := L.compLp (TauCeti.Wkp.iteratedGradient 1 u)
    TauCeti.W1p.mk (TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 u)) D
      ((TauCeti.Wkp.hasWeakFDerivOn_iteratedGradient 0 u).congr_ae_deriv
        ((L.coeFn_compLp (TauCeti.Wkp.iteratedGradient 1 u)).mono fun x hx ↦ by
          ext; have hLx : D x = (TauCeti.Wkp.iteratedGradient 1 u x) 1 := hx; simp [hLx]))
  | k + 2, u => by
    classical
    let prev := wkpIntervalDerivAux a b (k + 1) (TauCeti.Wkp.lowerOrder (k + 2) u)
    let L := (iterGradInnerStepLIE1D (k + 1)).toLinearIsometry.toContinuousLinearMap
    let D := L.compLp (TauCeti.Wkp.iteratedGradient (k + 2) u)
    exact if hD : TauCeti.HasWeakFDerivOn (volume : Measure ℝ) ⟨Ioo a b, isOpen_Ioo⟩
        (TauCeti.Wkp.iteratedGradient k prev) D then
      TauCeti.Wkp.mk k prev D hD
    else 0

private lemma value_and_iteratedGradient_wkpIntervalDerivAux (a b : ℝ) :
    ∀ (k : ℕ) (u : TauCeti.Wkp (volume : Measure ℝ) ⟨Ioo a b, isOpen_Ioo⟩ 2 (k + 1)),
      TauCeti.Wkp.value k (wkpIntervalDerivAux a b k u) =
        TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder k u) ∧
      (∀ (m : ℕ) (hm : k = m + 1),
        TauCeti.Wkp.iteratedGradient m (hm ▸ wkpIntervalDerivAux a b k u) =
          (iterGradInnerStepLIE1D m).toLinearIsometry.toContinuousLinearMap.compLp
            (TauCeti.Wkp.iteratedGradient (m + 1) (hm ▸ u)))
  | 0, u => ⟨by simp [wkpIntervalDerivAux, TauCeti.Wkp.value_zero,
      TauCeti.Wkp.firstOrder_zero, TauCeti.Wkp.iteratedGradient_zero],
      fun _ hm ↦ absurd hm (Nat.zero_ne_add_one _)⟩
  | 1, u =>
    ⟨by
       rw [TauCeti.Wkp.value_one, TauCeti.Wkp.firstOrder_one, ← TauCeti.Wkp.iteratedGradient_zero]
       exact TauCeti.W1p.value_mk _ _ _,
     fun m hm ↦ by
       cases hm
       rw [TauCeti.Wkp.iteratedGradient_zero]
       exact TauCeti.W1p.gradient_mk _ _ _⟩
  | k + 2, u => by
    obtain ⟨hval, hgrad⟩ := value_and_iteratedGradient_wkpIntervalDerivAux a b (k + 1)
      (TauCeti.Wkp.lowerOrder (k + 2) u)
    have hprev := hgrad k rfl
    let Lk := (iterGradInnerStepLIE1D k).toLinearIsometry.toContinuousLinearMap
    let L := (iterGradInnerStepLIE1D (k + 1)).toLinearIsometry.toContinuousLinearMap
    let D := L.compLp (TauCeti.Wkp.iteratedGradient (k + 2) u)
    have hD : TauCeti.HasWeakFDerivOn (volume : Measure ℝ) ⟨Ioo a b, isOpen_Ioo⟩
        (TauCeti.Wkp.iteratedGradient k
          (wkpIntervalDerivAux a b (k + 1) (TauCeti.Wkp.lowerOrder (k + 2) u))) D := by
      rw [hprev]
      exact (((TauCeti.Wkp.hasWeakFDerivOn_iteratedGradient (k + 1) u).clm_comp Lk).congr_ae
        (EventuallyEq.symm
          (Lk.coeFn_compLp (TauCeti.Wkp.iteratedGradient (k + 1)
            (TauCeti.Wkp.lowerOrder (k + 2) u))))
        ).congr_ae_deriv ((L.coeFn_compLp _).mono fun x hx ↦ by rw [hx]; rfl)
    have heq : wkpIntervalDerivAux a b (k + 2) u =
        TauCeti.Wkp.mk k (wkpIntervalDerivAux a b (k + 1) (TauCeti.Wkp.lowerOrder (k + 2) u))
          D hD := by
      conv_lhs => rw [wkpIntervalDerivAux]
      split_ifs with hD'
      · rfl
      · exact False.elim (hD' hD)
    refine ⟨by rw [heq, TauCeti.Wkp.value_mk, hval, ← TauCeti.Wkp.firstOrder_succ],
      fun m hm ↦ ?_⟩
    cases hm; rw [heq, TauCeti.Wkp.iteratedGradient_mk]

private lemma value_wkpIntervalDerivAux (a b : ℝ) (k : ℕ)
    (u : TauCeti.Wkp (volume : Measure ℝ) ⟨Ioo a b, isOpen_Ioo⟩ 2 (k + 1)) :
    TauCeti.Wkp.value k (wkpIntervalDerivAux a b k u) =
      TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder k u) :=
  (value_and_iteratedGradient_wkpIntervalDerivAux a b k u).1

private lemma iteratedGradient_wkpIntervalDerivAux (a b : ℝ) (k : ℕ)
    (u : TauCeti.Wkp (volume : Measure ℝ) ⟨Ioo a b, isOpen_Ioo⟩ 2 (k + 2)) :
    TauCeti.Wkp.iteratedGradient k (wkpIntervalDerivAux a b (k + 1) u) =
      (iterGradInnerStepLIE1D k).toLinearIsometry.toContinuousLinearMap.compLp
        (TauCeti.Wkp.iteratedGradient (k + 1) u) :=
  (value_and_iteratedGradient_wkpIntervalDerivAux a b (k + 1) u).2 k rfl

private lemma hasWeakLineDerivOn_wkpIntervalDerivAux (a b : ℝ) (k : ℕ)
    (u : TauCeti.Wkp (volume : Measure ℝ) ⟨Ioo a b, isOpen_Ioo⟩ 2 (k + 1)) :
    TauCeti.HasWeakLineDerivOn (volume : Measure ℝ) ⟨Ioo a b, isOpen_Ioo⟩
      (TauCeti.Wkp.value (k + 1) u)
      (TauCeti.Wkp.value k (wkpIntervalDerivAux a b k u)) (1 : ℝ) := by
  rw [value_wkpIntervalDerivAux, ← TauCeti.Wkp.value_firstOrder k u]
  simpa using (TauCeti.W1p.hasWeakFDerivOn (TauCeti.Wkp.firstOrder k u)).hasWeakLineDerivOn (1 : ℝ)

private lemma lowerOrder_wkpIntervalDerivAux (a b : ℝ) (k : ℕ)
    (u : TauCeti.Wkp (volume : Measure ℝ) ⟨Ioo a b, isOpen_Ioo⟩ 2 (k + 2)) :
    TauCeti.Wkp.lowerOrder k (wkpIntervalDerivAux a b (k + 1) u) =
      wkpIntervalDerivAux a b k (TauCeti.Wkp.lowerOrder (k + 1) u) :=
  TauCeti.Wkp.ext k (by
    rw [← TauCeti.Wkp.value_succ, value_wkpIntervalDerivAux, value_wkpIntervalDerivAux,
      TauCeti.Wkp.firstOrder_succ])

private lemma norm_wkpIntervalDerivAux_le (a b : ℝ) :
    ∀ (k : ℕ) (u : TauCeti.Wkp (volume : Measure ℝ) ⟨Ioo a b, isOpen_Ioo⟩ 2 (k + 1)),
      ‖wkpIntervalDerivAux a b k u‖ ≤ ‖u‖
  | 0, u => by simpa [wkpIntervalDerivAux] using TauCeti.Wkp.norm_iteratedGradient_le 0 u
  | k + 1, u => by
      have hsq : ‖wkpIntervalDerivAux a b (k + 1) u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
        rw [TauCeti.Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq k
            (wkpIntervalDerivAux a b (k + 1) u),
          lowerOrder_wkpIntervalDerivAux, iteratedGradient_wkpIntervalDerivAux,
          norm_compLp_lie1D (iterGradInnerStepLIE1D k),
          TauCeti.Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq (k + 1) u]
        nlinarith [norm_wkpIntervalDerivAux_le a b k (TauCeti.Wkp.lowerOrder (k + 1) u),
          norm_nonneg (wkpIntervalDerivAux a b k (TauCeti.Wkp.lowerOrder (k + 1) u)),
          norm_nonneg (TauCeti.Wkp.lowerOrder (k + 1) u)]
      nlinarith [norm_nonneg (wkpIntervalDerivAux a b (k + 1) u), norm_nonneg u]

private def wkpIntervalDerivStepLinear (a b : ℝ) (k : ℕ) :
    TauCeti.Wkp (volume : Measure ℝ) ⟨Ioo a b, isOpen_Ioo⟩ 2 (k + 1) →ₗ[ℝ]
      TauCeti.Wkp (volume : Measure ℝ) ⟨Ioo a b, isOpen_Ioo⟩ 2 k where
  toFun := wkpIntervalDerivAux a b k
  map_add' u v := by
    apply TauCeti.Wkp.ext k
    have h1 := hasWeakLineDerivOn_wkpIntervalDerivAux a b k (u + v)
    have h2 := (hasWeakLineDerivOn_wkpIntervalDerivAux a b k u).add
      (hasWeakLineDerivOn_wkpIntervalDerivAux a b k v)
    rw [TauCeti.Wkp.value_add] at h1 ⊢
    apply Lp.ext
    exact ((h1.congr_ae (Lp.coeFn_add (TauCeti.Wkp.value (k + 1) u)
      (TauCeti.Wkp.value (k + 1) v))).ae_eq h2).trans
      (Lp.coeFn_add (TauCeti.Wkp.value k (wkpIntervalDerivAux a b k u))
        (TauCeti.Wkp.value k (wkpIntervalDerivAux a b k v))).symm
  map_smul' c u := by
    apply TauCeti.Wkp.ext k
    have h1 := hasWeakLineDerivOn_wkpIntervalDerivAux a b k (c • u)
    have h2 := (hasWeakLineDerivOn_wkpIntervalDerivAux a b k u).const_smul c
    rw [TauCeti.Wkp.value_smul] at h1
    rw [RingHom.id_apply, TauCeti.Wkp.value_smul]
    apply Lp.ext
    exact ((h1.congr_ae (Lp.coeFn_smul c (TauCeti.Wkp.value (k + 1) u))).ae_eq h2).trans
      (Lp.coeFn_smul c (TauCeti.Wkp.value k (wkpIntervalDerivAux a b k u))).symm

/-- One-step spatial weak derivative `W^{k+1,2}(a, b) →L[ℝ] W^{k,2}(a, b)` on `(a, b)`. -/
def wkpIntervalDerivStep (a b : ℝ) (k : ℕ) :
    TauCeti.Wkp (volume : Measure ℝ) ⟨Ioo a b, isOpen_Ioo⟩ 2 (k + 1) →L[ℝ]
      TauCeti.Wkp (volume : Measure ℝ) ⟨Ioo a b, isOpen_Ioo⟩ 2 k :=
  (wkpIntervalDerivStepLinear a b k).mkContinuous 1 fun u ↦ by
    simpa [wkpIntervalDerivStepLinear] using norm_wkpIntervalDerivAux_le a b k u

/-- Definitional characterization of `wkpIntervalDerivStep` via its `L²` value component. -/
theorem wkpIntervalDerivStep_def (a b : ℝ) (k : ℕ)
    (u : TauCeti.Wkp (volume : Measure ℝ) ⟨Ioo a b, isOpen_Ioo⟩ 2 (k + 1)) :
    TauCeti.Wkp.value k (wkpIntervalDerivStep a b k u) =
      TauCeti.W1p.gradient (TauCeti.Wkp.firstOrder k u) := by
  change TauCeti.Wkp.value k (wkpIntervalDerivAux a b k u) = _
  exact value_wkpIntervalDerivAux a b k u

/-- Weak derivative relation for `wkpIntervalDerivStep`. -/
theorem hasWeakLineDerivOn_wkpIntervalDerivStep (a b : ℝ) (k : ℕ)
    (u : TauCeti.Wkp (volume : Measure ℝ) ⟨Ioo a b, isOpen_Ioo⟩ 2 (k + 1)) :
    TauCeti.HasWeakLineDerivOn (volume : Measure ℝ) ⟨Ioo a b, isOpen_Ioo⟩
      (TauCeti.Wkp.value (k + 1) u)
      (TauCeti.Wkp.value k (wkpIntervalDerivStep a b k u)) (1 : ℝ) :=
  hasWeakLineDerivOn_wkpIntervalDerivAux a b k u

/-- Contraction bound `‖wkpIntervalDerivStep a b k u‖ ≤ ‖u‖`. -/
theorem norm_wkpIntervalDerivStep_le (a b : ℝ) (k : ℕ)
    (u : TauCeti.Wkp (volume : Measure ℝ) ⟨Ioo a b, isOpen_Ioo⟩ 2 (k + 1)) :
    ‖wkpIntervalDerivStep a b k u‖ ≤ ‖u‖ :=
  norm_wkpIntervalDerivAux_le a b k u

/-- Commutation of `wkpIntervalDerivStep` with `TauCeti.Wkp.lowerOrder`. -/
theorem lowerOrder_wkpIntervalDerivStep (a b : ℝ) (k : ℕ)
    (u : TauCeti.Wkp (volume : Measure ℝ) ⟨Ioo a b, isOpen_Ioo⟩ 2 (k + 2)) :
    TauCeti.Wkp.lowerOrder k (wkpIntervalDerivStep a b (k + 1) u) =
      wkpIntervalDerivStep a b k (TauCeti.Wkp.lowerOrder (k + 1) u) :=
  lowerOrder_wkpIntervalDerivAux a b k u

/-- Scalar `j`-th weak derivative operator `W^{m,2}(a, b) →L[ℝ] L²(a, b)`, returning `0` when
`m < j`. -/
noncomputable def wkpIntervalDeriv (a b : ℝ) : (m j : ℕ) →
    TauCeti.Wkp (volume : Measure ℝ) ⟨Ioo a b, isOpen_Ioo⟩ 2 m →L[ℝ]
      Lp ℝ 2 (volume.restrict (Ioo a b))
  | m, 0 => TauCeti.Wkp.valueL m
  | 0, _ + 1 => 0
  | m + 1, j + 1 => (wkpIntervalDeriv a b m j).comp (wkpIntervalDerivStep a b m)

/-- Definitional recursion for `wkpIntervalDeriv`. -/
theorem wkpIntervalDeriv_def (a b : ℝ) (m j : ℕ) :
    wkpIntervalDeriv a b m j =
      match m, j with
      | m, 0 => TauCeti.Wkp.valueL m
      | 0, _ + 1 => 0
      | m + 1, j + 1 => (wkpIntervalDeriv a b m j).comp (wkpIntervalDerivStep a b m) := by
  cases m <;> cases j <;> rfl

@[simp] theorem wkpIntervalDeriv_zero (a b : ℝ) (m : ℕ) :
    wkpIntervalDeriv a b m 0 = TauCeti.Wkp.valueL m := by simp [wkpIntervalDeriv]

@[simp] theorem wkpIntervalDeriv_succ_succ (a b : ℝ) (m j : ℕ) :
    wkpIntervalDeriv a b (m + 1) (j + 1) =
      (wkpIntervalDeriv a b m j).comp (wkpIntervalDerivStep a b m) := by simp [wkpIntervalDeriv]

@[simp] theorem wkpIntervalDeriv_eq_zero_of_lt (a b : ℝ) :
    ∀ {m j : ℕ}, m < j → wkpIntervalDeriv a b m j = 0
  | 0, _ + 1, _ => by simp [wkpIntervalDeriv]
  | m + 1, j + 1, hmj => by
      rw [wkpIntervalDeriv_succ_succ, wkpIntervalDeriv_eq_zero_of_lt a b
        (Nat.lt_of_succ_lt_succ hmj), ContinuousLinearMap.zero_comp]

theorem wkpIntervalDeriv_lowerOrder (a b : ℝ) :
    ∀ (m j : ℕ) (_ : j ≤ m)
      (u : TauCeti.Wkp (volume : Measure ℝ) ⟨Ioo a b, isOpen_Ioo⟩ 2 (m + 1)),
      wkpIntervalDeriv a b m j (TauCeti.Wkp.lowerOrder m u) =
        wkpIntervalDeriv a b (m + 1) j u
  | m, 0, _, u => by
      rw [wkpIntervalDeriv_zero, wkpIntervalDeriv_zero, TauCeti.Wkp.valueL_apply,
        TauCeti.Wkp.valueL_apply, TauCeti.Wkp.value_succ]
  | m + 1, j + 1, hjm, u => by
      rw [wkpIntervalDeriv_succ_succ, wkpIntervalDeriv_succ_succ,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        ← lowerOrder_wkpIntervalDerivStep]
      exact wkpIntervalDeriv_lowerOrder a b m j (Nat.le_of_succ_le_succ hjm) _

theorem hasWeakLineDerivOn_wkpIntervalDeriv (a b : ℝ) :
    ∀ (m j : ℕ) (_ : j + 1 ≤ m)
      (u : TauCeti.Wkp (volume : Measure ℝ) ⟨Ioo a b, isOpen_Ioo⟩ 2 m),
      TauCeti.HasWeakLineDerivOn (volume : Measure ℝ) ⟨Ioo a b, isOpen_Ioo⟩
        (wkpIntervalDeriv a b m j u) (wkpIntervalDeriv a b m (j + 1) u) (1 : ℝ)
  | m + 1, 0, _, u => by
      rw [wkpIntervalDeriv_zero, wkpIntervalDeriv_succ_succ, ContinuousLinearMap.comp_apply,
        wkpIntervalDeriv_zero, TauCeti.Wkp.valueL_apply, TauCeti.Wkp.valueL_apply]
      exact hasWeakLineDerivOn_wkpIntervalDerivStep a b m u
  | m + 1, j + 1, hjm, u => by
      rw [wkpIntervalDeriv_succ_succ, wkpIntervalDeriv_succ_succ,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
      exact hasWeakLineDerivOn_wkpIntervalDeriv a b m j (Nat.le_of_succ_le_succ hjm) _

private theorem norm_wkpIntervalDeriv_self_eq_norm_iteratedGradient (a b : ℝ) :
    ∀ (k : ℕ) (u : TauCeti.Wkp (volume : Measure ℝ) ⟨Ioo a b, isOpen_Ioo⟩ 2 (k + 1)),
      ‖wkpIntervalDeriv a b (k + 1) (k + 1) u‖ = ‖TauCeti.Wkp.iteratedGradient k u‖
  | 0, u => by
      rw [wkpIntervalDeriv_succ_succ, ContinuousLinearMap.comp_apply, wkpIntervalDeriv_zero,
        TauCeti.Wkp.valueL_apply, wkpIntervalDerivStep_def, TauCeti.Wkp.firstOrder_zero,
        TauCeti.Wkp.iteratedGradient_zero]
  | k + 1, u => by
      rw [wkpIntervalDeriv_succ_succ, ContinuousLinearMap.comp_apply,
        norm_wkpIntervalDeriv_self_eq_norm_iteratedGradient a b k
          (wkpIntervalDerivStep a b (k + 1) u),
        show TauCeti.Wkp.iteratedGradient k (wkpIntervalDerivStep a b (k + 1) u) =
          (iterGradInnerStepLIE1D k).toLinearIsometry.toContinuousLinearMap.compLp
            (TauCeti.Wkp.iteratedGradient (k + 1) u)
          from iteratedGradient_wkpIntervalDerivAux a b k u,
        norm_compLp_lie1D (iterGradInnerStepLIE1D k)]

/-- Exact squared-norm decomposition on `W^{m,2}(a, b)`:
`‖u‖² = ∑ j ∈ Finset.range (m + 1), ‖wkpIntervalDeriv a b m j u‖²`. -/
theorem norm_sq_wkp_eq_sum_wkpIntervalDeriv (a b : ℝ) :
    ∀ (m : ℕ) (u : TauCeti.Wkp (volume : Measure ℝ) ⟨Ioo a b, isOpen_Ioo⟩ 2 m),
      ‖u‖ ^ 2 = ∑ j ∈ Finset.range (m + 1), ‖wkpIntervalDeriv a b m j u‖ ^ 2
  | 0, u => by
      rw [Finset.sum_range_one, wkpIntervalDeriv_zero, TauCeti.Wkp.valueL_apply,
        TauCeti.Wkp.value_zero]
  | m + 1, u => by
      rw [TauCeti.Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq m u,
        norm_sq_wkp_eq_sum_wkpIntervalDeriv a b m (TauCeti.Wkp.lowerOrder m u),
        ← norm_wkpIntervalDeriv_self_eq_norm_iteratedGradient a b m u,
        Finset.sum_range_succ (fun j ↦ ‖wkpIntervalDeriv a b (m + 1) j u‖ ^ 2) (m + 1)]
      congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [wkpIntervalDeriv_lowerOrder a b m j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) u]

/-- Continuous trace representative operator `W^{m,2}(a, b) →L[ℝ] C([a, b], ℝ)` of the `j`-th
weak derivative, returning `0` when `m ≤ j`. -/
def wkpIntervalTrace {a b : ℝ} (hab : a < b) : (m j : ℕ) →
    TauCeti.Wkp (volume : Measure ℝ) ⟨Ioo a b, isOpen_Ioo⟩ 2 m →L[ℝ] C(Icc a b, ℝ)
  | 0, _ => 0
  | m + 1, 0 =>
      (TauCeti.W1p.intervalRepresentativeL (p := 2) hab).comp (TauCeti.Wkp.firstOrderL m)
  | m + 1, j + 1 =>
      (wkpIntervalTrace hab m j).comp (wkpIntervalDerivStep a b m)

/-- Definitional recursion for `wkpIntervalTrace`. -/
theorem wkpIntervalTrace_def {a b : ℝ} (hab : a < b) (m j : ℕ) :
    wkpIntervalTrace hab m j =
      match m, j with
      | 0, _ => 0
      | m + 1, 0 =>
          (TauCeti.W1p.intervalRepresentativeL (p := 2) hab).comp (TauCeti.Wkp.firstOrderL m)
      | m + 1, j + 1 =>
          (wkpIntervalTrace hab m j).comp (wkpIntervalDerivStep a b m) := by
  cases m <;> cases j <;> rfl

@[simp] theorem wkpIntervalTrace_succ_zero {a b : ℝ} (hab : a < b) (m : ℕ) :
    wkpIntervalTrace hab (m + 1) 0 =
      (TauCeti.W1p.intervalRepresentativeL (p := 2) hab).comp (TauCeti.Wkp.firstOrderL m) := by
  simp [wkpIntervalTrace]

@[simp] theorem wkpIntervalTrace_succ_succ {a b : ℝ} (hab : a < b) (m j : ℕ) :
    wkpIntervalTrace hab (m + 1) (j + 1) =
      (wkpIntervalTrace hab m j).comp (wkpIntervalDerivStep a b m) := by simp [wkpIntervalTrace]

@[simp] theorem wkpIntervalTrace_eq_zero_of_le {a b : ℝ} (hab : a < b) :
    ∀ {m j : ℕ}, m ≤ j → wkpIntervalTrace hab m j = 0
  | 0, _, _ => by simp [wkpIntervalTrace]
  | m + 1, j + 1, hmj => by
      rw [wkpIntervalTrace_succ_succ, wkpIntervalTrace_eq_zero_of_le hab
        (Nat.le_of_succ_le_succ hmj), ContinuousLinearMap.zero_comp]

/-- Almost everywhere on `(a, b)`, `wkpIntervalDeriv` agrees with `wkpIntervalTrace` for `j < m`. -/
theorem wkpIntervalDeriv_ae_eq_wkpIntervalTrace {a b : ℝ} (hab : a < b) :
    ∀ (m j : ℕ) (_ : j < m)
      (u : TauCeti.Wkp (volume : Measure ℝ) ⟨Ioo a b, isOpen_Ioo⟩ 2 m),
      (wkpIntervalDeriv a b m j u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
        fun t ↦ wkpIntervalTrace hab m j u (projIcc a b hab.le t)
  | m + 1, 0, _, u => by
      rw [wkpIntervalDeriv_zero, wkpIntervalTrace_succ_zero, ContinuousLinearMap.comp_apply,
        TauCeti.Wkp.valueL_apply, TauCeti.Wkp.firstOrderL_apply,
        ← TauCeti.Wkp.value_firstOrder m u]
      exact TauCeti.W1p.value_ae_eq_intervalRepresentativeL hab (TauCeti.Wkp.firstOrder m u)
  | m + 1, j + 1, hjm, u => by
      rw [wkpIntervalDeriv_succ_succ, wkpIntervalTrace_succ_succ,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
      exact wkpIntervalDeriv_ae_eq_wkpIntervalTrace hab m j (Nat.lt_of_succ_lt_succ hjm) _

/-! ### 2. Fractional 1D Morrey--Campanato Embedding for `1/2 < σ < 1` -/

/-- Almost-everywhere congruence of `FiniteElement.slobodeckijEnergy1D` on `(a, b)`. -/
theorem slobodeckijEnergy1D_congr_ae {σ a b : ℝ} {f g : ℝ → ℝ}
    (hfg : f =ᵐ[volume.restrict (Ioo a b)] g) :
    FiniteElement.slobodeckijEnergy1D σ a b f = FiniteElement.slobodeckijEnergy1D σ a b g := by
  rw [FiniteElement.slobodeckijEnergy1D_def, FiniteElement.slobodeckijEnergy1D_def]
  refine lintegral_congr_ae (hfg.mono fun t ht ↦ ?_)
  exact lintegral_congr_ae (hfg.mono fun u hu ↦ by dsimp only; rw [ht, hu])

private lemma nested_interval_average_sub_sq_le {σ a b c₁ d₁ c₂ d₂ : ℝ} (hσ0 : 0 ≤ σ)
    (hc₁a : a ≤ c₁) (hd₁b : d₁ ≤ b) (hc₂ : c₁ ≤ c₂) (hd₂ : d₂ ≤ d₁)
    (hlen₁ : 0 < d₁ - c₁) (hlen₂ : 0 < d₂ - c₂) {g : ℝ → ℝ}
    (hg : IntegrableOn g (Ioo a b) volume)
    (hE : FiniteElement.slobodeckijEnergy1D σ a b g < ⊤) :
    ((⨍ t in Ioo c₂ d₂, g t) - (⨍ y in Ioo c₁ d₁, g y)) ^ 2 ≤
      (d₁ - c₁) ^ (1 + 2 * σ) / ((d₂ - c₂) * (d₁ - c₁)) *
        (FiniteElement.slobodeckijEnergy1D σ c₁ d₁ g).toReal := by
  have hsub₁ : Ioo c₁ d₁ ⊆ Ioo a b := Ioo_subset_Ioo hc₁a hd₁b
  have hsub₂ : Ioo c₂ d₂ ⊆ Ioo c₁ d₁ := Ioo_subset_Ioo hc₂ hd₂
  have hg₁ : IntegrableOn g (Ioo c₁ d₁) volume := hg.mono_set hsub₁
  have hg₂ : IntegrableOn g (Ioo c₂ d₂) volume := hg₁.mono_set hsub₂
  have hm₁ : volume.real (Ioo c₁ d₁) = d₁ - c₁ := by
    simp [Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal hlen₁.le]
  have hm₂ : volume.real (Ioo c₂ d₂) = d₂ - c₂ := by
    simp [Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal hlen₂.le]
  have hdiff : (d₂ - c₂) * (d₁ - c₁) * ((⨍ t in Ioo c₂ d₂, g t) - (⨍ y in Ioo c₁ d₁, g y)) =
      ∫ t in Ioo c₂ d₂, ∫ y in Ioo c₁ d₁, (g t - g y) := by
    have hinner : ∀ t : ℝ, ∫ y in Ioo c₁ d₁, (g t - g y) =
        (d₁ - c₁) * g t - ∫ y in Ioo c₁ d₁, g y := fun t ↦ by
      rw [integral_sub (integrableOn_const (by simp)) hg₁, setIntegral_const, hm₁, smul_eq_mul]
    simp_rw [hinner]
    rw [integral_sub (hg₂.const_mul _) (integrableOn_const (by simp)),
      MeasureTheory.integral_const_mul, setIntegral_const, hm₂, smul_eq_mul,
      setAverage_eq, setAverage_eq, hm₁, hm₂, smul_eq_mul, smul_eq_mul]
    field_simp [hlen₁.ne', hlen₂.ne']
  have hE₁ : FiniteElement.slobodeckijEnergy1D σ c₁ d₁ g < ⊤ :=
    (FiniteElement.slobodeckijEnergy1D_mono hc₁a hd₁b g).trans_lt hE
  have hL1_le : |∫ t in Ioo c₂ d₂, ∫ y in Ioo c₁ d₁, (g t - g y)| ^ 2 ≤
      (d₂ - c₂) * (d₁ - c₁) * (d₁ - c₁) ^ (1 + 2 * σ) *
        (FiniteElement.slobodeckijEnergy1D σ c₁ d₁ g).toReal := by
    let μ₂ := volume.restrict (Ioo c₂ d₂)
    let μ₁ := volume.restrict (Ioo c₁ d₁)
    have hint_outer :
        IntegrableOn (fun t ↦ |∫ y in Ioo c₁ d₁, (g t - g y)|) (Ioo c₂ d₂) volume := by
      have hbound : ∀ t : ℝ, |∫ y in Ioo c₁ d₁, (g t - g y)| ≤
          (d₁ - c₁) * |g t| + ∫ y in Ioo c₁ d₁, |g y| := fun t ↦ by
        rw [integral_sub (integrableOn_const (by simp)) hg₁, setIntegral_const, hm₁, smul_eq_mul]
        refine (abs_sub _ _).trans ?_
        rw [abs_mul, abs_of_pos hlen₁]
        exact add_le_add le_rfl (by simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm g)
      have hmeas_in : AEStronglyMeasurable (fun t ↦ ∫ y in Ioo c₁ d₁, (g t - g y)) μ₂ := by
        have heq : (fun t ↦ ∫ y in Ioo c₁ d₁, (g t - g y)) =
            fun t ↦ (d₁ - c₁) * g t - ∫ y in Ioo c₁ d₁, g y := funext fun t ↦ by
          rw [integral_sub (integrableOn_const (by simp)) hg₁, setIntegral_const, hm₁, smul_eq_mul]
        rw [heq]
        exact (hg₂.aestronglyMeasurable.const_mul _).sub aestronglyMeasurable_const
      refine Integrable.mono'
        ((hg₂.abs.const_mul (d₁ - c₁)).add
          (integrableOn_const (C := ∫ y in Ioo c₁ d₁, |g y|) (by simp)))
        hmeas_in.norm (ae_of_all _ fun t ↦ ?_)
      rw [Real.norm_eq_abs, abs_abs]
      exact hbound t
    have habs₁ : |∫ t in Ioo c₂ d₂, ∫ y in Ioo c₁ d₁, (g t - g y)| ≤
        ∫ t in Ioo c₂ d₂, |∫ y in Ioo c₁ d₁, (g t - g y)| := by
      simpa [Real.norm_eq_abs] using
        MeasureTheory.norm_integral_le_integral_norm (fun t ↦ ∫ y in Ioo c₁ d₁, (g t - g y))
    have habs₂ : ∀ t : ℝ, ENNReal.ofReal |∫ y in Ioo c₁ d₁, (g t - g y)| ≤
        ∫⁻ y in Ioo c₁ d₁, ‖g t - g y‖ₑ := fun t ↦ by
      have hiy : IntegrableOn (fun y ↦ |g t - g y|) (Ioo c₁ d₁) volume :=
        ((integrableOn_const (by simp)).sub hg₁).abs
      have hle_in : |∫ y in Ioo c₁ d₁, (g t - g y)| ≤ ∫ y in Ioo c₁ d₁, |g t - g y| := by
        simpa [Real.norm_eq_abs] using
          MeasureTheory.norm_integral_le_integral_norm (fun y ↦ g t - g y)
      refine (ENNReal.ofReal_le_ofReal hle_in).trans_eq ?_
      rw [ofReal_integral_eq_lintegral_ofReal hiy (ae_of_all _ fun _ ↦ abs_nonneg _)]
      exact lintegral_congr fun y ↦ (Real.eNorm_eq_ofReal_abs _).symm
    have hL1_le_enorm : ENNReal.ofReal |∫ t in Ioo c₂ d₂, ∫ y in Ioo c₁ d₁, (g t - g y)| ≤
        ∫⁻ p, ‖g p.1 - g p.2‖ₑ ∂(μ₂.prod μ₁) := by
      have hm_ae : AEMeasurable (fun p : ℝ × ℝ ↦ ‖g p.1 - g p.2‖ₑ) (μ₂.prod μ₁) :=
        ((hg₂.aestronglyMeasurable.aemeasurable.comp_fst).sub
          (hg₁.aestronglyMeasurable.aemeasurable.comp_snd)).eNorm
      refine (ENNReal.ofReal_le_ofReal habs₁).trans ?_
      rw [ofReal_integral_eq_lintegral_ofReal hint_outer (ae_of_all _ fun _ ↦ abs_nonneg _),
        lintegral_prod _ hm_ae]
      exact lintegral_mono fun t ↦ habs₂ t
    have hcs_enorm : (∫⁻ p, ‖g p.1 - g p.2‖ₑ ∂(μ₂.prod μ₁)) ^ 2 ≤
        (μ₂.prod μ₁) univ * ∫⁻ p, ‖g p.1 - g p.2‖ₑ ^ 2 ∂(μ₂.prod μ₁) := by
      have hm_ae : AEMeasurable (fun p : ℝ × ℝ ↦ ‖g p.1 - g p.2‖ₑ) (μ₂.prod μ₁) :=
        ((hg₂.aestronglyMeasurable.aemeasurable.comp_fst).sub
          (hg₁.aestronglyMeasurable.aemeasurable.comp_snd)).eNorm
      have hconj : (2 : ℝ).HolderConjugate 2 := by
        rw [Real.holderConjugate_iff]; norm_num
      have h1 := ENNReal.lintegral_mul_le_Lp_mul_Lq (μ₂.prod μ₁) hconj hm_ae aemeasurable_one
      simp only [Pi.mul_apply, mul_one, ENNReal.rpow_two] at h1
      have hsq := pow_le_pow_left₀ zero_le h1 2
      rw [mul_pow, ← ENNReal.rpow_natCast (_ ^ (1 / 2 : ℝ)) 2,
        ← ENNReal.rpow_natCast (_ ^ (1 / 2 : ℝ)) 2, Nat.cast_ofNat,
        ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
        show (1 : ℝ) / 2 * 2 = 1 by norm_num, ENNReal.rpow_one, ENNReal.rpow_one, mul_comm,
        one_pow, lintegral_one] at hsq
      exact hsq
    have hpt : ∀ p ∈ (Ioo c₂ d₂) ×ˢ (Ioo c₁ d₁),
        ‖g p.1 - g p.2‖ₑ ^ 2 ≤
          ENNReal.ofReal ((d₁ - c₁) ^ (1 + 2 * σ)) *
            (‖g p.1 - g p.2‖ₑ ^ 2 / ENNReal.ofReal (|p.1 - p.2| ^ (1 + 2 * σ))) := by
      intro p ⟨hp2, hp1⟩
      have hp2' : p.1 ∈ Ioo c₁ d₁ := hsub₂ hp2
      by_cases htu : p.1 = p.2
      · simp [htu]
      · have hpos : 0 < |p.1 - p.2| := abs_pos.mpr (sub_ne_zero.mpr htu)
        have hle : |p.1 - p.2| ≤ d₁ - c₁ := (abs_lt.mpr
          ⟨by linarith [hp2'.1, hp1.2], by linarith [hp1.1, hp2'.2]⟩).le
        have hrpow_pos : 0 < |p.1 - p.2| ^ (1 + 2 * σ) := Real.rpow_pos_of_pos hpos _
        have hrpow_le : |p.1 - p.2| ^ (1 + 2 * σ) ≤ (d₁ - c₁) ^ (1 + 2 * σ) :=
          Real.rpow_le_rpow hpos.le hle (by linarith)
        have hof_pos : ENNReal.ofReal (|p.1 - p.2| ^ (1 + 2 * σ)) ≠ 0 :=
          (ENNReal.ofReal_pos.mpr hrpow_pos).ne'
        rw [ENNReal.div_eq_inv_mul, ← mul_assoc]
        refine le_mul_of_one_le_left' ?_
        rw [mul_comm, ← ENNReal.div_eq_inv_mul,
          ENNReal.le_div_iff_mul_le (Or.inl hof_pos) (Or.inl ENNReal.ofReal_ne_top), one_mul]
        exact ENNReal.ofReal_le_ofReal hrpow_le
    have hker_le : ∫⁻ p, ‖g p.1 - g p.2‖ₑ ^ 2 ∂(μ₂.prod μ₁) ≤
        ENNReal.ofReal ((d₁ - c₁) ^ (1 + 2 * σ)) *
          FiniteElement.slobodeckijEnergy1D σ c₁ d₁ g := by
      calc ∫⁻ p, ‖g p.1 - g p.2‖ₑ ^ 2 ∂(μ₂.prod μ₁)
          = ∫⁻ p in (Ioo c₂ d₂) ×ˢ (Ioo c₁ d₁), ‖g p.1 - g p.2‖ₑ ^ 2 ∂(volume.prod volume) := by
            rw [Measure.prod_restrict]
        _ ≤ ∫⁻ p in (Ioo c₂ d₂) ×ˢ (Ioo c₁ d₁),
              ENNReal.ofReal ((d₁ - c₁) ^ (1 + 2 * σ)) *
                (‖g p.1 - g p.2‖ₑ ^ 2 / ENNReal.ofReal (|p.1 - p.2| ^ (1 + 2 * σ)))
              ∂(volume.prod volume) :=
            setLIntegral_mono_ae' (measurableSet_Ioo.prod measurableSet_Ioo)
              (ae_of_all _ hpt)
        _ ≤ ∫⁻ p in (Ioo c₁ d₁) ×ˢ (Ioo c₁ d₁),
              ENNReal.ofReal ((d₁ - c₁) ^ (1 + 2 * σ)) *
                (‖g p.1 - g p.2‖ₑ ^ 2 / ENNReal.ofReal (|p.1 - p.2| ^ (1 + 2 * σ)))
              ∂(volume.prod volume) :=
            lintegral_mono_set (Set.prod_mono_left hsub₂)
        _ = ENNReal.ofReal ((d₁ - c₁) ^ (1 + 2 * σ)) *
              FiniteElement.slobodeckijEnergy1D σ c₁ d₁ g := by
            rw [← Measure.prod_restrict, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
              FiniteElement.slobodeckijEnergy1D_def,
              lintegral_prod _ (by
                have hg_ae : AEMeasurable g μ₁ := hg₁.aestronglyMeasurable.aemeasurable
                exact ((hg_ae.comp_fst.sub hg_ae.comp_snd).eNorm.pow_const 2).div
                  (((continuous_abs.measurable.comp
                    (measurable_fst.sub measurable_snd)).pow_const _).ennreal_ofReal.aemeasurable))]
    have huniv : (μ₂.prod μ₁) univ = ENNReal.ofReal ((d₂ - c₂) * (d₁ - c₁)) := by
      rw [← univ_prod_univ, Measure.prod_prod, Measure.restrict_apply_univ,
        Measure.restrict_apply_univ, Real.volume_Ioo, Real.volume_Ioo, ENNReal.ofReal_mul hlen₂.le]
    have hcomb : ENNReal.ofReal (|∫ t in Ioo c₂ d₂, ∫ y in Ioo c₁ d₁, (g t - g y)| ^ 2) ≤
        ENNReal.ofReal ((d₂ - c₂) * (d₁ - c₁) * (d₁ - c₁) ^ (1 + 2 * σ) *
          (FiniteElement.slobodeckijEnergy1D σ c₁ d₁ g).toReal) := by
      rw [ENNReal.ofReal_pow (abs_nonneg _)]
      refine ((pow_le_pow_left₀ zero_le hL1_le_enorm 2).trans hcs_enorm).trans
        ((mul_le_mul_right hker_le _).trans_eq ?_)
      set E₁ := (FiniteElement.slobodeckijEnergy1D σ c₁ d₁ g).toReal
      have hE_eq : FiniteElement.slobodeckijEnergy1D σ c₁ d₁ g = ENNReal.ofReal E₁ :=
        (ENNReal.ofReal_toReal hE₁.ne).symm
      rw [huniv, hE_eq, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      exact congrArg ENNReal.ofReal (by ring)
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hcomb
  have hsq_eq : ((d₂ - c₂) * (d₁ - c₁)) ^ 2 *
      ((⨍ t in Ioo c₂ d₂, g t) - (⨍ y in Ioo c₁ d₁, g y)) ^ 2 =
      |∫ t in Ioo c₂ d₂, ∫ y in Ioo c₁ d₁, (g t - g y)| ^ 2 := by
    rw [sq_abs, ← hdiff]; ring
  have hpos_prod : 0 < (d₂ - c₂) * (d₁ - c₁) := mul_pos hlen₂ hlen₁
  have hdiv := div_le_div_of_nonneg_right (hsq_eq.trans_le hL1_le) (sq_pos_of_pos hpos_prod).le
  convert hdiv using 1
  · field_simp [hpos_prod.ne']
  · field_simp [hpos_prod.ne']

private def dyadicLeft (x c : ℝ) (n : ℕ) : ℝ := x + (c - x) / (2 : ℝ) ^ n

private def dyadicRight (x d : ℝ) (n : ℕ) : ℝ := x + (d - x) / (2 : ℝ) ^ n

private lemma dyadic_interval_props {a b c d x : ℝ} (hc : a ≤ c) (hd : d ≤ b)
    (hx : x ∈ Icc c d) (n : ℕ) :
    a ≤ dyadicLeft x c n ∧ dyadicRight x d n ≤ b ∧
      dyadicLeft x c n ≤ dyadicLeft x c (n + 1) ∧
      dyadicRight x d (n + 1) ≤ dyadicRight x d n ∧
      dyadicRight x d n - dyadicLeft x c n = (d - c) / (2 : ℝ) ^ n ∧
      x ∈ Icc (dyadicLeft x c n) (dyadicRight x d n) := by
  have hp : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hp1 : (0 : ℝ) < (2 : ℝ) ^ (n + 1) := by positivity
  have hcx : c - x ≤ 0 := sub_nonpos.mpr hx.1
  have hdx : 0 ≤ d - x := sub_nonneg.mpr hx.2
  have hle_pow : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
  have hcx_div : c - x ≤ (c - x) / (2 : ℝ) ^ n := by rw [le_div_iff₀ hp]; nlinarith
  have hdx_div : (d - x) / (2 : ℝ) ^ n ≤ d - x := by rw [div_le_iff₀ hp]; nlinarith
  have hcx_step : (c - x) / (2 : ℝ) ^ n ≤ (c - x) / (2 : ℝ) ^ (n + 1) := by
    rw [div_le_div_iff₀ hp hp1, pow_succ]; linarith [mul_nonpos_of_nonpos_of_nonneg hcx hp.le]
  have hdx_step : (d - x) / (2 : ℝ) ^ (n + 1) ≤ (d - x) / (2 : ℝ) ^ n := by
    rw [div_le_div_iff₀ hp1 hp, pow_succ]; linarith [mul_nonneg hdx hp.le]
  refine ⟨by dsimp [dyadicLeft]; linarith, by dsimp [dyadicRight]; linarith,
    by dsimp [dyadicLeft]; linarith, by dsimp [dyadicRight]; linarith,
    by dsimp [dyadicLeft, dyadicRight]; ring, ?_, ?_⟩
  · dsimp [dyadicLeft]; linarith [div_nonpos_of_nonpos_of_nonneg hcx hp.le]
  · dsimp [dyadicRight]; linarith [div_nonneg hdx hp.le]

private lemma tendsto_dyadic_average_of_vitali {a b c d x : ℝ} {g : ℝ → ℝ}
    (hc : a ≤ c) (hd : d ≤ b) (hx : x ∈ Ioo c d)
    (hvit : Tendsto (fun S ↦ ⨍ y in S, g y)
      ((IsUnifLocDoublingMeasure.vitaliFamily (volume : Measure ℝ) 1).filterAt x) (𝓝 (g x))) :
    Tendsto (fun n : ℕ ↦ ⨍ y in Ioo (dyadicLeft x c n) (dyadicRight x d n), g y)
      atTop (𝓝 (g x)) := by
  have hlen : 0 < d - c := by linarith [hx.1, hx.2]
  let w : ℕ → ℝ := fun n ↦ (dyadicLeft x c n + dyadicRight x d n) / 2
  let δ : ℕ → ℝ := fun n ↦ (d - c) / (2 * (2 : ℝ) ^ n)
  have hδ_pos : ∀ n, 0 < δ n := fun n ↦ by dsimp [δ]; positivity
  have hδ_lim : Tendsto δ atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within δ ?_
      (Eventually.of_forall fun n ↦ hδ_pos n)
    have h0 : Tendsto (fun n : ℕ ↦ ((1 / 2 : ℝ) ^ n)) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have heq : δ = fun n : ℕ ↦ ((d - c) / 2) * (1 / 2 : ℝ) ^ n := funext fun n ↦ by
      dsimp [δ]; rw [one_div, inv_pow]; ring
    rw [heq, show (0 : ℝ) = ((d - c) / 2) * 0 by ring]
    exact h0.const_mul _
  have hxmem : ∀ᶠ n in atTop, x ∈ Metric.closedBall (w n) (1 * δ n) := by
    refine Eventually.of_forall fun n ↦ ?_
    have hp := dyadic_interval_props hc hd (Ioo_subset_Icc_self hx) n
    rw [one_mul, Real.closedBall_eq_Icc]
    have h1 : w n - δ n = dyadicLeft x c n := by dsimp [w, δ, dyadicLeft, dyadicRight]; ring
    have h2 : w n + δ n = dyadicRight x d n := by dsimp [w, δ, dyadicLeft, dyadicRight]; ring
    rw [h1, h2]; exact hp.2.2.2.2.2
  have hfilter := IsUnifLocDoublingMeasure.tendsto_closedBall_filterAt
    (volume : Measure ℝ) w δ hδ_lim hxmem
  refine (hvit.comp hfilter).congr fun n ↦ ?_
  have hball : Metric.closedBall (w n) (δ n) = Icc (dyadicLeft x c n) (dyadicRight x d n) := by
    rw [Real.closedBall_eq_Icc]; congr 1 <;> (dsimp [w, δ, dyadicLeft, dyadicRight]; ring)
  dsimp only [Function.comp_apply]; rw [hball]; exact setAverage_congr Ioo_ae_eq_Icc.symm

private lemma abs_point_sub_interval_average_le {σ a b c d x : ℝ}
    (hσ : 1 / 2 < σ) (hc : a ≤ c) (hd : d ≤ b) (hx : x ∈ Ioo c d)
    {g : ℝ → ℝ} (hg : IntegrableOn g (Ioo a b) volume)
    (hE : FiniteElement.slobodeckijEnergy1D σ a b g < ⊤)
    (hvit : Tendsto (fun S ↦ ⨍ y in S, g y)
      ((IsUnifLocDoublingMeasure.vitaliFamily (volume : Measure ℝ) 1).filterAt x) (𝓝 (g x))) :
    |g x - ⨍ y in Ioo c d, g y| ≤
      (Real.sqrt 2 / (1 - (2 : ℝ) ^ (-(σ - 1 / 2)))) * (d - c) ^ (σ - 1 / 2) *
        Real.sqrt (FiniteElement.slobodeckijEnergy1D σ a b g).toReal := by
  have hlen : 0 < d - c := by linarith [hx.1, hx.2]
  let r : ℝ := (2 : ℝ) ^ (-(σ - 1 / 2))
  have hr_pos : 0 < r := Real.rpow_pos_of_pos two_pos _
  have hr_lt : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  let A : ℕ → ℝ := fun n ↦ ⨍ y in Ioo (dyadicLeft x c n) (dyadicRight x d n), g y
  have hA0 : A 0 = ⨍ y in Ioo c d, g y := by
    dsimp [A, dyadicLeft, dyadicRight]
    rw [show x + (c - x) / (2 : ℝ) ^ 0 = c by ring, show x + (d - x) / (2 : ℝ) ^ 0 = d by ring]
  let M : ℝ := Real.sqrt 2 * (d - c) ^ (σ - 1 / 2) *
    Real.sqrt (FiniteElement.slobodeckijEnergy1D σ a b g).toReal
  have hM_nn : 0 ≤ M := by positivity
  have hstep : ∀ n : ℕ, |A (n + 1) - A n| ≤ M * r ^ n := fun n ↦ by
    have hp_n := dyadic_interval_props hc hd (Ioo_subset_Icc_self hx) n
    have hp_s := dyadic_interval_props hc hd (Ioo_subset_Icc_self hx) (n + 1)
    have hlen_n : 0 < dyadicRight x d n - dyadicLeft x c n := by rw [hp_n.2.2.2.2.1]; positivity
    have hlen_s : 0 < dyadicRight x d (n + 1) - dyadicLeft x c (n + 1) := by
      rw [hp_s.2.2.2.2.1]; positivity
    have hsq := nested_interval_average_sub_sq_le (by linarith : 0 ≤ σ)
      hp_n.1 hp_n.2.1 hp_n.2.2.1 hp_n.2.2.2.1 hlen_n hlen_s hg hE
    have hmono_E : (FiniteElement.slobodeckijEnergy1D σ
        (dyadicLeft x c n) (dyadicRight x d n) g).toReal ≤
        (FiniteElement.slobodeckijEnergy1D σ a b g).toReal :=
      ENNReal.toReal_mono hE.ne (FiniteElement.slobodeckijEnergy1D_mono hp_n.1 hp_n.2.1 g)
    have hcoeff : (dyadicRight x d n - dyadicLeft x c n) ^ (1 + 2 * σ) /
        ((dyadicRight x d (n + 1) - dyadicLeft x c (n + 1)) *
          (dyadicRight x d n - dyadicLeft x c n)) =
        2 * ((d - c) ^ (σ - 1 / 2) * r ^ n) ^ 2 := by
      rw [hp_n.2.2.2.2.1, hp_s.2.2.2.2.1]
      set L := d - c; let P := (2 : ℝ) ^ n
      have hP : 0 < P := by positivity
      have hLP : 0 < L / P := div_pos hlen hP
      have hden : (L / (2 : ℝ) ^ (n + 1)) * (L / P) = (L / P) ^ 2 / 2 := by
        dsimp [P]; rw [pow_succ]; ring
      change (L / P) ^ (1 + 2 * σ) / ((L / (2 : ℝ) ^ (n + 1)) * (L / P)) = _
      rw [hden, show (1 : ℝ) + 2 * σ = 2 + 2 * (σ - 1 / 2) by ring,
        Real.rpow_add hLP, Real.rpow_two, show (L / P) ^ 2 * (L / P) ^ (2 * (σ - 1 / 2)) /
          ((L / P) ^ 2 / 2) = 2 * (L / P) ^ (2 * (σ - 1 / 2)) by field_simp [hLP.ne'],
        Real.div_rpow hlen.le hP.le, mul_pow, ← Real.rpow_natCast (L ^ (σ - 1 / 2)) 2,
        Nat.cast_ofNat, ← Real.rpow_mul hlen.le, show (σ - 1 / 2) * 2 = 2 * (σ - 1 / 2) by ring]
      congr 1
      have hrn : (r ^ n) ^ 2 = P ^ (-(2 * (σ - 1 / 2))) := by
        dsimp [r, P]
        rw [← Real.rpow_natCast ((2 : ℝ) ^ (-(σ - 1 / 2))) n, ← Real.rpow_natCast _ 2,
          Nat.cast_ofNat, ← Real.rpow_mul two_pos.le, ← Real.rpow_mul two_pos.le,
          ← Real.rpow_natCast 2 n, ← Real.rpow_mul two_pos.le]
        congr 1; ring
      rw [hrn, Real.rpow_neg hP.le, div_eq_mul_inv]
    have hsq2 : (A (n + 1) - A n) ^ 2 ≤ (M * r ^ n) ^ 2 := by
      refine (hsq.trans (mul_le_mul_of_nonneg_left hmono_E (by positivity))).trans_eq ?_
      rw [hcoeff]; dsimp [M]
      rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt two_pos.le,
        Real.sq_sqrt ENNReal.toReal_nonneg]; ring
    exact abs_le_of_sq_le_sq hsq2 (by positivity)
  have htel : ∀ N : ℕ, |A N - A 0| ≤ M / (1 - r) := fun N ↦ by
    rw [← Finset.sum_range_sub A N]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun k _ ↦ hstep k).trans ?_)
    rw [← Finset.mul_sum, div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_left ?_ hM_nn
    rw [geom_sum_eq hr_lt.ne, show (r ^ N - 1) / (r - 1) = (1 - r ^ N) / (1 - r) by
      have : r - 1 ≠ 0 := sub_ne_zero.mpr hr_lt.ne
      have : 1 - r ≠ 0 := sub_ne_zero.mpr hr_lt.ne'
      field_simp; ring, div_le_iff₀ (by linarith), inv_mul_cancel₀ (by linarith)]
    linarith [pow_nonneg hr_pos.le N]
  have hlim : Tendsto (fun N : ℕ ↦ |A N - A 0|) atTop (𝓝 |g x - A 0|) :=
    ((tendsto_dyadic_average_of_vitali hc hd hx hvit).sub tendsto_const_nhds).abs
  rw [← hA0]; exact (le_of_tendsto' hlim htel).trans_eq (by dsimp [M, r]; ring)

/-- Explicit universal constant for the 1D fractional Morrey--Campanato Hölder embedding at
exponent `σ > 1 / 2`. -/
noncomputable def fractionalMorreyConst1D (σ : ℝ) : ℝ :=
  2 * (Real.sqrt 2 / (1 - (2 : ℝ) ^ (-(σ - 1 / 2)))) * (2 : ℝ) ^ (σ - 1 / 2)

/-- Definitional formula for `fractionalMorreyConst1D`. -/
theorem fractionalMorreyConst1D_def (σ : ℝ) :
    fractionalMorreyConst1D σ =
      2 * (Real.sqrt 2 / (1 - (2 : ℝ) ^ (-(σ - 1 / 2)))) * (2 : ℝ) ^ (σ - 1 / 2) := by
  simp [fractionalMorreyConst1D]

/-- Strict positivity of `fractionalMorreyConst1D σ` when `1 / 2 < σ`. -/
theorem fractionalMorreyConst1D_pos {σ : ℝ} (hσ : 1 / 2 < σ) :
    0 < fractionalMorreyConst1D σ := by
  have hr_lt : (2 : ℝ) ^ (-(σ - 1 / 2)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have h1 : 0 < Real.sqrt 2 / (1 - (2 : ℝ) ^ (-(σ - 1 / 2))) :=
    div_pos (by positivity) (by linarith)
  rw [fractionalMorreyConst1D_def]
  exact mul_pos (mul_pos two_pos h1) (Real.rpow_pos_of_pos two_pos _)

/-- **Fractional 1D Morrey--Campanato Hölder embedding (`1/2 < σ`)**:
every `u ∈ L²(a, b)` with finite Slobodeckij energy `slobodeckijEnergy1D σ a b u < ⊤` admits a
continuous representative `w : C([a, b], ℝ)` agreeing almost everywhere on `(a, b)` with `u`,
satisfying the global `(σ - 1/2)`-Hölder seminorm bound with `fractionalMorreyConst1D σ` and
explicit `L^∞([a, b])` bound in terms of `(b - a)^{-1/2} ‖u‖_{L²(a, b)}` and
`(b - a)^{σ - 1/2} [u]_{H^σ(a, b)}`. -/
theorem exists_holderRepresentative_of_slobodeckijEnergy1D {a b σ : ℝ} (hab : a < b)
    (hσ_lo : 1 / 2 < σ) {u : ℝ → ℝ}
    (hu_l2 : MemLp u 2 (volume.restrict (Ioo a b)))
    (hu_slob : FiniteElement.slobodeckijEnergy1D σ a b u < ⊤) :
    ∃ w : C(Icc a b, ℝ),
      (u =ᵐ[volume.restrict (Ioo a b)] fun t ↦ w (projIcc a b hab.le t)) ∧
      (∀ (x y : Icc a b),
        |w x - w y| ≤
          fractionalMorreyConst1D σ *
            Real.sqrt (FiniteElement.slobodeckijEnergy1D σ a b u).toReal *
            |x.1 - y.1| ^ (σ - 1 / 2)) ∧
      (∀ x : Icc a b,
        |w x| ≤
          (b - a)⁻¹ ^ (1 / 2 : ℝ) * Real.sqrt (∫ t in Ioo a b, (u t) ^ 2) +
            fractionalMorreyConst1D σ * (b - a) ^ (σ - 1 / 2) *
              Real.sqrt (FiniteElement.slobodeckijEnergy1D σ a b u).toReal) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hα : 0 < σ - 1 / 2 := by linarith
  have : IsFiniteMeasure (volume.restrict (Ioo a b)) := Real.isFiniteMeasure_restrict_Ioo a b
  have hu_int : IntegrableOn u (Ioo a b) volume := hu_l2.integrable one_le_two
  let g : ℝ → ℝ := (Ioo a b).indicator u
  have hg_int : Integrable g volume := (integrable_indicator_iff measurableSet_Ioo).mpr hu_int
  have hg_ae : g =ᵐ[volume.restrict (Ioo a b)] u :=
    indicator_ae_eq_restrict measurableSet_Ioo.nullMeasurableSet
  have hg_int_Ioo : IntegrableOn g (Ioo a b) volume :=
    hu_int.congr_fun (fun x hx ↦ (indicator_of_mem hx u).symm) measurableSet_Ioo
  have hg_slob : FiniteElement.slobodeckijEnergy1D σ a b g =
      FiniteElement.slobodeckijEnergy1D σ a b u := slobodeckijEnergy1D_congr_ae hg_ae
  have hLDT := (IsUnifLocDoublingMeasure.vitaliFamily (volume : Measure ℝ) 1).ae_tendsto_average
    hg_int.locallyIntegrable
  let K_const := fractionalMorreyConst1D σ
  have hK_pos : 0 < K_const := fractionalMorreyConst1D_pos hσ_lo
  set E_real := Real.sqrt (FiniteElement.slobodeckijEnergy1D σ a b u).toReal
  set S : Set ℝ := {x ∈ Ioo a b | Tendsto (fun A ↦ ⨍ y in A, g y)
    ((IsUnifLocDoublingMeasure.vitaliFamily (volume : Measure ℝ) 1).filterAt x) (𝓝 (g x))}
  have hS_ae : ∀ᵐ x ∂volume.restrict (Ioo a b), x ∈ S := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae hLDT] with x hx1 hx2
    exact ⟨hx1, hx2⟩
  have hpt_lt : ∀ {x y : ℝ}, x ∈ S → y ∈ S → x < y →
      |g x - g y| ≤ K_const * E_real * |x - y| ^ (σ - 1 / 2) := by
    intro x y hx hy hxy
    set δ := y - x
    have hδ : 0 < δ := sub_pos.mpr hxy
    set c := max a (x - δ / 2)
    set d := min b (y + δ / 2)
    have hc_lt_x : c < x := max_lt hx.1.1 (by linarith)
    have hy_lt_d : y < d := lt_min hy.1.2 (by linarith)
    have hx_cd : x ∈ Ioo c d := ⟨hc_lt_x, hxy.trans hy_lt_d⟩
    have hy_cd : y ∈ Ioo c d := ⟨hc_lt_x.trans hxy, hy_lt_d⟩
    have hcd_le : d - c ≤ 2 * δ := by
      have h1 : d ≤ y + δ / 2 := min_le_right _ _
      have h2 : x - δ / 2 ≤ c := le_max_right _ _
      linarith
    have hcd_pos : 0 < d - c := by linarith
    have hbx := abs_point_sub_interval_average_le hσ_lo (le_max_left _ _) (min_le_left _ _)
      hx_cd hg_int_Ioo (hg_slob.trans_lt hu_slob) hx.2
    have hby := abs_point_sub_interval_average_le hσ_lo (le_max_left _ _) (min_le_left _ _)
      hy_cd hg_int_Ioo (hg_slob.trans_lt hu_slob) hy.2
    rw [hg_slob] at hbx hby
    have hr_lt : (2 : ℝ) ^ (-(σ - 1 / 2)) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
    have hC0_nn : 0 ≤ Real.sqrt 2 / (1 - (2 : ℝ) ^ (-(σ - 1 / 2))) :=
      div_nonneg (by positivity) (by linarith)
    have hrpow_le : (d - c) ^ (σ - 1 / 2) ≤ (2 : ℝ) ^ (σ - 1 / 2) * δ ^ (σ - 1 / 2) :=
      (Real.rpow_le_rpow hcd_pos.le hcd_le hα.le).trans_eq
        (Real.mul_rpow two_pos.le hδ.le)
    have hsum : |g x - g y| ≤
        |g x - ⨍ z in Ioo c d, g z| + |g y - ⨍ z in Ioo c d, g z| := by
      have heq : g x - g y = (g x - ⨍ z in Ioo c d, g z) - (g y - ⨍ z in Ioo c d, g z) := by ring
      rw [heq]; exact abs_sub _ _
    have habs_xy : |x - y| = δ := by rw [abs_sub_comm, abs_of_pos hδ]
    rw [habs_xy]
    calc |g x - g y|
        ≤ 2 * ((Real.sqrt 2 / (1 - (2 : ℝ) ^ (-(σ - 1 / 2)))) *
            (d - c) ^ (σ - 1 / 2) * E_real) := by
          linarith [hbx, hby]
      _ ≤ 2 * ((Real.sqrt 2 / (1 - (2 : ℝ) ^ (-(σ - 1 / 2)))) *
            ((2 : ℝ) ^ (σ - 1 / 2) * δ ^ (σ - 1 / 2)) * E_real) := by
          gcongr
      _ = K_const * E_real * δ ^ (σ - 1 / 2) := by
          dsimp [K_const, fractionalMorreyConst1D]; ring
  have hpt_holder : ∀ x ∈ S, ∀ y ∈ S,
      |g x - g y| ≤ K_const * E_real * |x - y| ^ (σ - 1 / 2) := by
    intro x hx y hy
    rcases lt_trichotomy x y with hxy | rfl | hyx
    · exact hpt_lt hx hy hxy
    · rw [sub_self, abs_zero]; positivity
    · rw [abs_sub_comm (g x) (g y), abs_sub_comm x y]
      exact hpt_lt hy hx hyx
  let S' : Set (Icc a b) := {p : Icc a b | p.1 ∈ S}
  have hdense_S' : Dense S' := by
    rw [Metric.dense_iff]
    intro p ε hε
    let low := max a (p.1 - ε / 2)
    let high := min b (p.1 + ε / 2)
    have hlow_lt_high : low < high := by
      rcases p.2 with ⟨hpa, hpb⟩
      dsimp [low, high]
      exact max_lt (lt_min hab (by linarith)) (lt_min (by linarith) (by linarith))
    have hsub : Ioo low high ⊆ Ioo a b := Ioo_subset_Ioo (le_max_left _ _) (min_le_left _ _)
    have hS_sub : ∀ᵐ x ∂volume.restrict (Ioo low high), x ∈ S :=
      ae_restrict_of_ae_restrict_of_subset hsub hS_ae
    have hne : (ae (volume.restrict (Ioo low high))).NeBot :=
      ae_restrict_neBot.2 (by simp [hlow_lt_high])
    obtain ⟨y, hyS, hyI⟩ := (hS_sub.and (ae_restrict_mem measurableSet_Ioo)).exists
    refine ⟨⟨y, Ioo_subset_Icc_self hyS.1⟩, ?_, hyS⟩
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt]
    have h1 : p.1 - ε / 2 < y := (le_max_right a (p.1 - ε / 2)).trans_lt hyI.1
    have h2 : y < p.1 + ε / 2 := hyI.2.trans_le (min_le_right b (p.1 + ε / 2))
    exact ⟨by linarith, by linarith⟩
  let C_nn : ℝ≥0 := Real.toNNReal (K_const * E_real)
  let r_nn : ℝ≥0 := Real.toNNReal (σ - 1 / 2)
  have hr_nn_pos : 0 < r_nn := Real.toNNReal_pos.mpr hα
  have hr_coe : (r_nn : ℝ) = σ - 1 / 2 := Real.coe_toNNReal _ hα.le
  have hC_coe : (C_nn : ℝ) = K_const * E_real := Real.coe_toNNReal _ (by positivity)
  have hholder_S' : HolderOnWith C_nn r_nn (fun p : Icc a b ↦ g p.1) S' := by
    refine HolderOnWith.of_dist_le fun p hp q hq ↦ ?_
    rw [Real.dist_eq, Subtype.dist_eq, Real.dist_eq, hr_coe, hC_coe]
    exact hpt_holder p.1 hp q.1 hq
  obtain ⟨wFun, hw_hol, hw_eqOn⟩ := hholder_S'.extend_of_dense hdense_S'
  let w : C(Icc a b, ℝ) := ⟨wFun, hw_hol.continuous hr_nn_pos⟩
  have hw_ae : u =ᵐ[volume.restrict (Ioo a b)] fun t ↦ w (projIcc a b hab.le t) := by
    filter_upwards [hg_ae.symm, hS_ae] with t htu htS
    have htIcc : t ∈ Icc a b := Ioo_subset_Icc_self htS.1
    have htS' : (⟨t, htIcc⟩ : Icc a b) ∈ S' := htS
    rw [htu, projIcc_of_mem hab.le htIcc]
    exact hw_eqOn htS'
  have hw_holder_Icc : ∀ x y : Icc a b,
      |w x - w y| ≤ K_const * E_real * |x.1 - y.1| ^ (σ - 1 / 2) := by
    intro x y
    have hd := hw_hol.dist_le x y
    rwa [Real.dist_eq, Subtype.dist_eq, Real.dist_eq, hr_coe, hC_coe] at hd
  refine ⟨w, hw_ae, hw_holder_Icc, fun x ↦ ?_⟩
  have hw_int : IntegrableOn (fun t ↦ w (projIcc a b hab.le t)) (Ioo a b) volume :=
    ((w.continuous.comp continuous_projIcc).continuousOn.integrableOn_compact
      isCompact_Icc).mono_set Ioo_subset_Icc_self
  have havg_eq : ⨍ t in Ioo a b, w (projIcc a b hab.le t) = ⨍ t in Ioo a b, u t :=
    average_congr hw_ae.symm
  have hsub_avg : w x - ⨍ t in Ioo a b, u t =
      ⨍ t in Ioo a b, (w x - w (projIcc a b hab.le t)) := by
    rw [← havg_eq, setAverage_fun_sub (integrableOn_const (by simp)) hw_int,
      setAverage_const (by simp [hab]) (by simp)]
  have habs_sub_avg : |w x - ⨍ t in Ioo a b, u t| ≤
      K_const * (b - a) ^ (σ - 1 / 2) * E_real := by
    rw [hsub_avg, setAverage_eq, smul_eq_mul, abs_mul]
    have hm : volume.real (Ioo a b) = b - a := by
      simp [Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal hba.le]
    rw [hm, abs_of_pos (inv_pos.mpr hba)]
    have hpt_bd : ∀ t ∈ Ioo a b,
        |w x - w (projIcc a b hab.le t)| ≤ K_const * (b - a) ^ (σ - 1 / 2) * E_real := by
      intro t ht
      have htIcc : t ∈ Icc a b := Ioo_subset_Icc_self ht
      rw [projIcc_of_mem hab.le htIcc]
      have h1 := hw_holder_Icc x ⟨t, htIcc⟩
      have hxy_le : |x.1 - t| ≤ b - a :=
        abs_sub_le_iff.mpr ⟨by linarith [x.2.2, htIcc.1], by linarith [htIcc.2, x.2.1]⟩
      have hrp : |x.1 - t| ^ (σ - 1 / 2) ≤ (b - a) ^ (σ - 1 / 2) :=
        Real.rpow_le_rpow (abs_nonneg _) hxy_le hα.le
      calc |w x - w ⟨t, htIcc⟩|
          ≤ K_const * E_real * |x.1 - t| ^ (σ - 1 / 2) := h1
        _ ≤ K_const * E_real * (b - a) ^ (σ - 1 / 2) :=
            mul_le_mul_of_nonneg_left hrp (by positivity)
        _ = K_const * (b - a) ^ (σ - 1 / 2) * E_real := by ring
    have hint_diff : IntegrableOn (fun t ↦ w x - w (projIcc a b hab.le t)) (Ioo a b) volume :=
      (integrableOn_const (by simp)).sub hw_int
    have hnorm_int : |∫ t in Ioo a b, (w x - w (projIcc a b hab.le t))| ≤
        (b - a) * (K_const * (b - a) ^ (σ - 1 / 2) * E_real) := by
      have hle1 : |∫ t in Ioo a b, (w x - w (projIcc a b hab.le t))| ≤
          ∫ t in Ioo a b, |w x - w (projIcc a b hab.le t)| := by
        simpa [Real.norm_eq_abs] using
          MeasureTheory.norm_integral_le_integral_norm
            (μ := volume.restrict (Ioo a b)) (fun t ↦ w x - w (projIcc a b hab.le t))
      refine hle1.trans ((setIntegral_mono_on hint_diff.abs (integrableOn_const (by simp))
        measurableSet_Ioo hpt_bd).trans_eq ?_)
      rw [setIntegral_const, hm, smul_eq_mul]
    calc (b - a)⁻¹ * |∫ t in Ioo a b, (w x - w (projIcc a b hab.le t))|
        ≤ (b - a)⁻¹ * ((b - a) * (K_const * (b - a) ^ (σ - 1 / 2) * E_real)) :=
          mul_le_mul_of_nonneg_left hnorm_int (inv_pos.mpr hba).le
      _ = K_const * (b - a) ^ (σ - 1 / 2) * E_real := inv_mul_cancel_left₀ hba.ne' _
  have havg_l2 : |⨍ t in Ioo a b, u t| ≤
      (b - a)⁻¹ ^ (1 / 2 : ℝ) * Real.sqrt (∫ t in Ioo a b, (u t) ^ 2) := by
    have hm : volume.real (Ioo a b) = b - a := by
      simp [Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal hba.le]
    have hvar := MeasureTheory.setIntegral_norm_sub_sq_eq_add (by simp [Real.volume_Ioo]) hu_l2 0
    simp only [sub_zero, Real.norm_eq_abs, sq_abs, hm] at hvar
    have hsq : (b - a) * (⨍ t in Ioo a b, u t) ^ 2 ≤ ∫ t in Ioo a b, (u t) ^ 2 := by
      rw [hvar]; exact le_add_of_nonneg_left (integral_nonneg fun _ ↦ sq_nonneg _)
    have hdiv : (⨍ t in Ioo a b, u t) ^ 2 ≤ (b - a)⁻¹ * ∫ t in Ioo a b, (u t) ^ 2 := by
      rw [show (⨍ t in Ioo a b, u t) ^ 2 = (b - a)⁻¹ * ((b - a) * (⨍ t in Ioo a b, u t) ^ 2) by
        field_simp [hba.ne']]
      exact mul_le_mul_of_nonneg_left hsq (inv_pos.mpr hba).le
    have hsqrt := Real.sqrt_le_sqrt hdiv
    rwa [Real.sqrt_sq_eq_abs, Real.sqrt_mul (inv_nonneg.mpr hba.le),
      Real.sqrt_eq_rpow ((b - a)⁻¹)] at hsqrt
  exact (show |w x| ≤ |⨍ t in Ioo a b, u t| + |w x - ⨍ t in Ioo a b, u t| by
    conv_lhs => rw [show w x = (⨍ t in Ioo a b, u t) + (w x - ⨍ t in Ioo a b, u t) by ring]
    exact abs_add_le _ _).trans (add_le_add havg_l2 habs_sub_avg)

/-! ### 3. Real-Order Interval Sobolev Space `H^s(a, b)` (`s ≥ 0`) -/

private lemma aemeasurable_slobodeckij_kernel {σ a b : ℝ} {u : ℝ → ℝ}
    (hu : AEMeasurable u (volume.restrict (Ioo a b))) :
    AEMeasurable (fun p : ℝ × ℝ ↦
      ‖u p.1 - u p.2‖ₑ ^ 2 / ENNReal.ofReal (|p.1 - p.2| ^ (1 + 2 * σ)))
      ((volume.restrict (Ioo a b)).prod (volume.restrict (Ioo a b))) :=
  ((hu.comp_fst.sub hu.comp_snd).eNorm.pow_const 2).div
    (((continuous_abs.measurable.comp
      (measurable_fst.sub measurable_snd)).pow_const _).ennreal_ofReal.aemeasurable)

private lemma slobodeckijEnergy1D_add_le {σ a b : ℝ} {u v : ℝ → ℝ}
    (hu : AEMeasurable u (volume.restrict (Ioo a b)))
    (hv : AEMeasurable v (volume.restrict (Ioo a b))) :
    FiniteElement.slobodeckijEnergy1D σ a b (u + v) ≤
      2 * FiniteElement.slobodeckijEnergy1D σ a b u +
        2 * FiniteElement.slobodeckijEnergy1D σ a b v := by
  have hpt : ∀ p : ℝ × ℝ,
      ‖(u + v) p.1 - (u + v) p.2‖ₑ ^ 2 / ENNReal.ofReal (|p.1 - p.2| ^ (1 + 2 * σ)) ≤
        2 * (‖u p.1 - u p.2‖ₑ ^ 2 / ENNReal.ofReal (|p.1 - p.2| ^ (1 + 2 * σ))) +
          2 * (‖v p.1 - v p.2‖ₑ ^ 2 / ENNReal.ofReal (|p.1 - p.2| ^ (1 + 2 * σ))) := fun p ↦ by
    have hnum : ‖(u p.1 + v p.1) - (u p.2 + v p.2)‖ₑ ^ 2 ≤
        2 * ‖u p.1 - u p.2‖ₑ ^ 2 + 2 * ‖v p.1 - v p.2‖ₑ ^ 2 := by
      have hof := ENNReal.ofReal_le_ofReal (show |(u p.1 + v p.1) - (u p.2 + v p.2)| ^ 2 ≤
          2 * |u p.1 - u p.2| ^ 2 + 2 * |v p.1 - v p.2| ^ 2 by
        simp only [sq_abs]; nlinarith [sq_nonneg ((u p.1 - u p.2) - (v p.1 - v p.2))])
      rwa [ENNReal.ofReal_pow (abs_nonneg _), ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat,
        ENNReal.ofReal_pow (abs_nonneg _), ENNReal.ofReal_pow (abs_nonneg _),
        ← Real.eNorm_eq_ofReal_abs, ← Real.eNorm_eq_ofReal_abs,
        ← Real.eNorm_eq_ofReal_abs] at hof
    rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul,
      ← mul_assoc, ← mul_assoc, mul_comm 2 _, mul_comm 2 _, mul_assoc _ 2, mul_assoc _ 2,
      ← mul_add]
    exact mul_le_mul_right hnum _
  rw [FiniteElement.slobodeckijEnergy1D_def, FiniteElement.slobodeckijEnergy1D_def,
    FiniteElement.slobodeckijEnergy1D_def,
    ← lintegral_prod _ (aemeasurable_slobodeckij_kernel (hu.add hv)),
    ← lintegral_prod _ (aemeasurable_slobodeckij_kernel hu),
    ← lintegral_prod _ (aemeasurable_slobodeckij_kernel hv),
    ← lintegral_const_mul' 2 _ ENNReal.ofNat_ne_top,
    ← lintegral_const_mul' 2 _ ENNReal.ofNat_ne_top,
    ← lintegral_add_left' ((aemeasurable_slobodeckij_kernel hu).const_mul 2)]
  exact lintegral_mono hpt

private lemma slobodeckijEnergy1D_smul_le {σ a b : ℝ} (c : ℝ) (u : ℝ → ℝ) :
    FiniteElement.slobodeckijEnergy1D σ a b (c • u) =
      ENNReal.ofReal (c ^ 2) * FiniteElement.slobodeckijEnergy1D σ a b u := by
  rw [FiniteElement.slobodeckijEnergy1D_def, FiniteElement.slobodeckijEnergy1D_def,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun t ↦ ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun y ↦ ?_
  have hnum : ‖c * u t - c * u y‖ₑ ^ 2 = ENNReal.ofReal (c ^ 2) * ‖u t - u y‖ₑ ^ 2 := by
    rw [← mul_sub, Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs,
      ← ENNReal.ofReal_pow (abs_nonneg _), ← ENNReal.ofReal_pow (abs_nonneg _),
      sq_abs, sq_abs, mul_pow, ENNReal.ofReal_mul (sq_nonneg c)]
  dsimp only [Pi.smul_apply, smul_eq_mul]
  rw [hnum, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, ← mul_assoc,
    mul_comm _ (ENNReal.ofReal (c ^ 2)), mul_assoc]

/-- Real-order Sobolev submodule of `W^{⌊s⌋₊, 2}(a, b)`: when `fract s = 0` it is `⊤`, and when
`0 < fract s` it requires finite fractional Gagliardo--Slobodeckij energy of the highest weak
derivative `wkpIntervalDeriv a b ⌊s⌋₊ ⌊s⌋₊ u`. -/
noncomputable def intervalHsSubmodule (a b s : ℝ) :
    Submodule ℝ (TauCeti.Wkp (volume : Measure ℝ) ⟨Ioo a b, isOpen_Ioo⟩ 2 ⌊s⌋₊) where
  carrier := {u | Int.fract s = 0 ∨
    FiniteElement.slobodeckijEnergy1D (Int.fract s) a b
      (wkpIntervalDeriv a b ⌊s⌋₊ ⌊s⌋₊ u) < ⊤}
  zero_mem' := by
    by_cases h0 : Int.fract s = 0
    · exact Or.inl h0
    · refine Or.inr ?_
      have hae : (wkpIntervalDeriv a b ⌊s⌋₊ ⌊s⌋₊ 0 : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
          fun _ ↦ (0 : ℝ) := by
        rw [map_zero]
        exact Lp.coeFn_zero ℝ 2 _
      rw [slobodeckijEnergy1D_congr_ae hae, FiniteElement.slobodeckijEnergy1D_const]
      exact ENNReal.zero_lt_top
  add_mem' {u v} hu hv := by
    by_cases h0 : Int.fract s = 0
    · exact Or.inl h0
    · refine Or.inr ?_
      have hu' := hu.resolve_left h0
      have hv' := hv.resolve_left h0
      have hae : (wkpIntervalDeriv a b ⌊s⌋₊ ⌊s⌋₊ (u + v) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
          (wkpIntervalDeriv a b ⌊s⌋₊ ⌊s⌋₊ u : ℝ → ℝ) +
            (wkpIntervalDeriv a b ⌊s⌋₊ ⌊s⌋₊ v : ℝ → ℝ) := by
        rw [map_add]
        exact Lp.coeFn_add _ _
      rw [slobodeckijEnergy1D_congr_ae hae]
      refine (slobodeckijEnergy1D_add_le
        (Lp.aestronglyMeasurable _).aemeasurable
        (Lp.aestronglyMeasurable _).aemeasurable).trans_lt ?_
      exact ENNReal.add_lt_top.mpr
        ⟨ENNReal.mul_lt_top ENNReal.ofNat_lt_top hu',
          ENNReal.mul_lt_top ENNReal.ofNat_lt_top hv'⟩
  smul_mem' c {u} hu := by
    by_cases h0 : Int.fract s = 0
    · exact Or.inl h0
    · refine Or.inr ?_
      have hu' := hu.resolve_left h0
      have hae : (wkpIntervalDeriv a b ⌊s⌋₊ ⌊s⌋₊ (c • u) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
          c • (wkpIntervalDeriv a b ⌊s⌋₊ ⌊s⌋₊ u : ℝ → ℝ) := by
        rw [map_smul]
        exact Lp.coeFn_smul c _
      rw [slobodeckijEnergy1D_congr_ae hae, slobodeckijEnergy1D_smul_le]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hu'

@[simp, grind =] theorem mem_intervalHsSubmodule_iff {a b s : ℝ}
    {u : TauCeti.Wkp (volume : Measure ℝ) ⟨Ioo a b, isOpen_Ioo⟩ 2 ⌊s⌋₊} :
    u ∈ intervalHsSubmodule a b s ↔ Int.fract s = 0 ∨
      FiniteElement.slobodeckijEnergy1D (Int.fract s) a b
        (wkpIntervalDeriv a b ⌊s⌋₊ ⌊s⌋₊ u) < ⊤ := Iff.rfl

/-- The real-order interval Sobolev space `H^s(a, b)` (`s ≥ 0`). -/
abbrev IntervalHs (a b s : ℝ) : Type := intervalHsSubmodule a b s

/-- Squared norm on `IntervalHs a b s`. -/
noncomputable def intervalHsNormSq {a b s : ℝ} (u : IntervalHs a b s) : ℝ :=
  ‖u.1‖ ^ 2 + if Int.fract s = 0 then 0
    else (FiniteElement.slobodeckijEnergy1D (Int.fract s) a b
      (wkpIntervalDeriv a b ⌊s⌋₊ ⌊s⌋₊ u.1)).toReal

/-- Definitional formula for `intervalHsNormSq`. -/
theorem intervalHsNormSq_def {a b s : ℝ} (u : IntervalHs a b s) :
    intervalHsNormSq u = ‖u.1‖ ^ 2 + if Int.fract s = 0 then 0
      else (FiniteElement.slobodeckijEnergy1D (Int.fract s) a b
        (wkpIntervalDeriv a b ⌊s⌋₊ ⌊s⌋₊ u.1)).toReal := by simp [intervalHsNormSq]

/-- Nonnegativity of `intervalHsNormSq`. -/
theorem intervalHsNormSq_nonneg {a b s : ℝ} (u : IntervalHs a b s) :
    0 ≤ intervalHsNormSq u := by rw [intervalHsNormSq_def]; split_ifs <;> positivity

/-- Norm `‖u‖_{H^s(a, b)} = √(intervalHsNormSq u)` on `IntervalHs a b s`. -/
noncomputable def intervalHsNorm {a b s : ℝ} (u : IntervalHs a b s) : ℝ :=
  Real.sqrt (intervalHsNormSq u)

/-- Definitional formula for `intervalHsNorm`. -/
theorem intervalHsNorm_def {a b s : ℝ} (u : IntervalHs a b s) :
    intervalHsNorm u = Real.sqrt (intervalHsNormSq u) := by simp [intervalHsNorm]

/-! ### 4. Broken Sobolev Space `H^s(ℰ_h)` and Jump / Average Trace Operators -/

/-- Predicate asserting that `v : ℝ → ℝ` agrees almost everywhere on `(a, b)` with some element
of `IntervalHs a b s`. -/
def MemIntervalHs (a b s : ℝ) (v : ℝ → ℝ) : Prop :=
  ∃ u : IntervalHs a b s,
    (TauCeti.Wkp.value ⌊s⌋₊ u.1 : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] v

@[simp, grind =] theorem memIntervalHs_iff {a b s : ℝ} {v : ℝ → ℝ} :
    MemIntervalHs a b s v ↔ ∃ u : IntervalHs a b s,
      (TauCeti.Wkp.value ⌊s⌋₊ u.1 : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] v := Iff.rfl

/-- Uniqueness of the `IntervalHs a b s` witness representing `v` on `(a, b)`. -/
theorem intervalHs_witness_unique {a b s : ℝ} {u₁ u₂ : IntervalHs a b s} {v : ℝ → ℝ}
    (hu₁ : (TauCeti.Wkp.value ⌊s⌋₊ u₁.1 : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] v)
    (hu₂ : (TauCeti.Wkp.value ⌊s⌋₊ u₂.1 : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)] v) :
    u₁ = u₂ :=
  Subtype.ext (TauCeti.Wkp.ext ⌊s⌋₊ (Lp.ext (hu₁.trans hu₂.symm)))

private lemma cell_Ioo_subset {N : ℕ} {a b : ℝ} {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) (i : Fin N) :
    Ioo (x i.castSucc) (x i.succ) ⊆ Ioo a b :=
  Ioo_subset_Ioo (hx.isIntervalSubdivision.apply_zero ▸
      hx.isIntervalSubdivision.monotone (Fin.zero_le _))
    (hx.isIntervalSubdivision.apply_last ▸ hx.isIntervalSubdivision.monotone (Fin.le_last _))

/-- Submodule of `L²(a, b)` consisting of broken `H^s(ℰ_h)` classes on a strict interval
subdivision `hx : Order.IsStrictIntervalSubdivision x a b`. -/
noncomputable def brokenHsSubmodule {N : ℕ} {a b : ℝ} {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) (s : ℝ) :
    Submodule ℝ (Lp ℝ 2 (volume.restrict (Ioo a b))) where
  carrier := {v | ∀ i : Fin N, MemIntervalHs (x i.castSucc) (x i.succ) s v}
  zero_mem' i := ⟨0, by
    rw [ZeroMemClass.coe_zero, ← TauCeti.Wkp.valueL_apply, map_zero]
    exact (Lp.coeFn_zero ℝ 2 _).trans
      (EventuallyEq.symm
        (ae_restrict_of_ae_restrict_of_subset (cell_Ioo_subset hx i) (Lp.coeFn_zero ℝ 2 _)))⟩
  add_mem' {v₁ v₂} hv₁ hv₂ i := by
    obtain ⟨u₁, hu₁⟩ := hv₁ i; obtain ⟨u₂, hu₂⟩ := hv₂ i; refine ⟨u₁ + u₂, ?_⟩
    rw [AddMemClass.coe_add, TauCeti.Wkp.value_add]
    exact (Lp.coeFn_add _ _).trans ((hu₁.add hu₂).trans
      (EventuallyEq.symm
        (ae_restrict_of_ae_restrict_of_subset (cell_Ioo_subset hx i) (Lp.coeFn_add v₁ v₂))))
  smul_mem' c {v} hv i := by
    obtain ⟨u, hu⟩ := hv i; refine ⟨c • u, ?_⟩
    rw [SetLike.val_smul, TauCeti.Wkp.value_smul]
    exact (Lp.coeFn_smul c _).trans ((hu.const_smul c).trans
      (EventuallyEq.symm
        (ae_restrict_of_ae_restrict_of_subset (cell_Ioo_subset hx i) (Lp.coeFn_smul c v))))

@[simp, grind =] theorem mem_brokenHsSubmodule_iff {N : ℕ} {a b : ℝ} {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) (s : ℝ)
    {v : Lp ℝ 2 (volume.restrict (Ioo a b))} :
    v ∈ brokenHsSubmodule hx s ↔ ∀ i : Fin N, MemIntervalHs (x i.castSucc) (x i.succ) s v :=
  Iff.rfl

/-- The broken Sobolev space `H^s(ℰ_h)` on a strict interval subdivision `x` of `[a, b]`. -/
abbrev BrokenHs {N : ℕ} {a b : ℝ} {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) (s : ℝ) : Type := brokenHsSubmodule hx s

/-- Cellwise restriction linear map `H^s(ℰ_h) →ₗ[ℝ] H^s(x_i, x_{i+1})`. -/
noncomputable def brokenCell {N : ℕ} {a b : ℝ} {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) {s : ℝ} (i : Fin N) :
    BrokenHs hx s →ₗ[ℝ] IntervalHs (x i.castSucc) (x i.succ) s where
  toFun v := (v.2 i).choose
  map_add' v₁ v₂ := by
    refine intervalHs_witness_unique ((v₁ + v₂).2 i).choose_spec ?_
    rw [AddMemClass.coe_add, TauCeti.Wkp.value_add, AddMemClass.coe_add]
    exact (Lp.coeFn_add _ _).trans (((v₁.2 i).choose_spec.add (v₂.2 i).choose_spec).trans
      (EventuallyEq.symm
        (ae_restrict_of_ae_restrict_of_subset (cell_Ioo_subset hx i) (Lp.coeFn_add v₁.1 v₂.1))))
  map_smul' c v := by
    rw [RingHom.id_apply]
    refine intervalHs_witness_unique ((c • v).2 i).choose_spec ?_
    rw [SetLike.val_smul, TauCeti.Wkp.value_smul, SetLike.val_smul]
    exact (Lp.coeFn_smul c _).trans (((v.2 i).choose_spec.const_smul c).trans
      (EventuallyEq.symm
        (ae_restrict_of_ae_restrict_of_subset (cell_Ioo_subset hx i) (Lp.coeFn_smul c v.1))))

/-- Almost-everywhere agreement of `brokenCell hx i v` with `v` on `(x_i, x_{i+1})`. -/
theorem brokenCell_value_ae_eq {N : ℕ} {a b : ℝ} {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) {s : ℝ} (i : Fin N) (v : BrokenHs hx s) :
    (TauCeti.Wkp.value ⌊s⌋₊ (brokenCell hx i v).1 : ℝ → ℝ) =ᵐ[
      volume.restrict (Ioo (x i.castSucc) (x i.succ))] v.1 :=
  (v.2 i).choose_spec

/-- Squared broken Sobolev norm `|||v|||_{H^s(ℰ_h)}^2 = ∑ i, ‖v|_{I_i}‖_{H^s(I_i)}^2`. -/
noncomputable def brokenHsNormSq {N : ℕ} {a b : ℝ} {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) {s : ℝ} (v : BrokenHs hx s) : ℝ :=
  ∑ i : Fin N, intervalHsNormSq (brokenCell hx i v)

/-- Definitional formula for `brokenHsNormSq`. -/
theorem brokenHsNormSq_def {N : ℕ} {a b : ℝ} {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) {s : ℝ} (v : BrokenHs hx s) :
    brokenHsNormSq hx v = ∑ i : Fin N, intervalHsNormSq (brokenCell hx i v) := by
  simp [brokenHsNormSq]

/-- Broken Sobolev norm `|||v|||_{H^s(ℰ_h)} = (∑ i, ‖v|_{I_i}‖_{H^s(I_i)}^2)^{1/2}`. -/
noncomputable def brokenHsNorm {N : ℕ} {a b : ℝ} {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) {s : ℝ} (v : BrokenHs hx s) : ℝ :=
  Real.sqrt (brokenHsNormSq hx v)

/-- Definitional formula for `brokenHsNorm`. -/
theorem brokenHsNorm_def {N : ℕ} {a b : ℝ} {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) {s : ℝ} (v : BrokenHs hx s) :
    brokenHsNorm hx v = Real.sqrt (brokenHsNormSq hx v) := by
  simp [brokenHsNorm]

private lemma continuousMap_ext_of_projIcc_ae_eq {c d : ℝ} (hcd : c < d)
    {w₁ w₂ : C(Icc c d, ℝ)}
    (hae : (fun t ↦ w₁ (projIcc c d hcd.le t)) =ᵐ[volume.restrict (Ioo c d)]
      fun t ↦ w₂ (projIcc c d hcd.le t)) : w₁ = w₂ := by
  have heq_Ioo : EqOn (fun t ↦ w₁ (projIcc c d hcd.le t))
      (fun t ↦ w₂ (projIcc c d hcd.le t)) (Ioo c d) :=
    Measure.eqOn_open_of_ae_eq hae isOpen_Ioo
      (w₁.continuous.comp continuous_projIcc).continuousOn
      (w₂.continuous.comp continuous_projIcc).continuousOn
  have heq_cl := heq_Ioo.closure
    (w₁.continuous.comp continuous_projIcc) (w₂.continuous.comp continuous_projIcc)
  rw [closure_Ioo hcd.ne] at heq_cl
  ext p; simpa [projIcc_of_mem hcd.le p.2] using heq_cl p.2

private noncomputable def intervalHsTraceFun {a b : ℝ} (hab : a < b) {s : ℝ} (j : ℕ)
    (u : IntervalHs a b s) : C(Icc a b, ℝ) :=
  if _ : j < ⌊s⌋₊ then wkpIntervalTrace hab ⌊s⌋₊ j u.1
  else if hfr : j = ⌊s⌋₊ ∧ 1 / 2 < Int.fract s then
    (exists_holderRepresentative_of_slobodeckijEnergy1D hab hfr.2 (Lp.memLp _)
      ((show u.1 ∈ intervalHsSubmodule a b s from u.2).resolve_left (by linarith [hfr.2]))).choose
  else 0

/-- Continuous trace representative `C([a, b], ℝ)` of the `j`-th weak derivative of
`u ∈ IntervalHs a b s`. -/
noncomputable def intervalHsTrace {a b : ℝ} (hab : a < b) {s : ℝ} (j : ℕ) :
    IntervalHs a b s →ₗ[ℝ] C(Icc a b, ℝ) where
  toFun := intervalHsTraceFun hab j
  map_add' u₁ u₂ := by
    unfold intervalHsTraceFun; split_ifs with hj hfr
    · rw [AddMemClass.coe_add, ContinuousLinearMap.map_add]
    · have h0 : Int.fract s ≠ 0 := by linarith [hfr.2]
      have hae12 := (exists_holderRepresentative_of_slobodeckijEnergy1D hab hfr.2 (Lp.memLp _)
        ((show (u₁ + u₂).1 ∈ intervalHsSubmodule a b s from (u₁ + u₂).2).resolve_left
          h0)).choose_spec.1
      have hae1 := (exists_holderRepresentative_of_slobodeckijEnergy1D hab hfr.2 (Lp.memLp _)
        ((show u₁.1 ∈ intervalHsSubmodule a b s from u₁.2).resolve_left h0)).choose_spec.1
      have hae2 := (exists_holderRepresentative_of_slobodeckijEnergy1D hab hfr.2 (Lp.memLp _)
        ((show u₂.1 ∈ intervalHsSubmodule a b s from u₂.2).resolve_left h0)).choose_spec.1
      have hlin : (wkpIntervalDeriv a b ⌊s⌋₊ ⌊s⌋₊ (u₁ + u₂).1 : ℝ → ℝ) =ᵐ[
          volume.restrict (Ioo a b)]
          (wkpIntervalDeriv a b ⌊s⌋₊ ⌊s⌋₊ u₁.1 : ℝ → ℝ) +
          (wkpIntervalDeriv a b ⌊s⌋₊ ⌊s⌋₊ u₂.1 : ℝ → ℝ) := by
        rw [AddMemClass.coe_add, map_add]; exact Lp.coeFn_add _ _
      exact continuousMap_ext_of_projIcc_ae_eq hab
        (hae12.symm.trans (hlin.trans (hae1.add hae2)))
    · simp
  map_smul' c u := by
    rw [RingHom.id_apply]; unfold intervalHsTraceFun; split_ifs with hj hfr
    · rw [SetLike.val_smul, ContinuousLinearMap.map_smul]
    · have h0 : Int.fract s ≠ 0 := by linarith [hfr.2]
      have haecv := (exists_holderRepresentative_of_slobodeckijEnergy1D hab hfr.2 (Lp.memLp _)
        ((show (c • u).1 ∈ intervalHsSubmodule a b s from (c • u).2).resolve_left h0)).choose_spec.1
      have haev := (exists_holderRepresentative_of_slobodeckijEnergy1D hab hfr.2 (Lp.memLp _)
        ((show u.1 ∈ intervalHsSubmodule a b s from u.2).resolve_left h0)).choose_spec.1
      have hlin : (wkpIntervalDeriv a b ⌊s⌋₊ ⌊s⌋₊ (c • u).1 : ℝ → ℝ) =ᵐ[
          volume.restrict (Ioo a b)]
          c • (wkpIntervalDeriv a b ⌊s⌋₊ ⌊s⌋₊ u.1 : ℝ → ℝ) := by
        rw [SetLike.val_smul, map_smul]; exact Lp.coeFn_smul c _
      exact continuousMap_ext_of_projIcc_ae_eq hab
        (haecv.symm.trans (hlin.trans (haev.const_smul c)))
    · simp

theorem intervalHsTrace_of_lt {a b : ℝ} (hab : a < b) {s : ℝ} {j : ℕ} (hj : j < ⌊s⌋₊)
    (u : IntervalHs a b s) :
    intervalHsTrace hab j u = wkpIntervalTrace hab ⌊s⌋₊ j u.1 := by
  change intervalHsTraceFun hab j u = _; simp [intervalHsTraceFun, hj]

theorem intervalHsTrace_holder_bound {a b : ℝ} (hab : a < b) {s : ℝ}
    (hfr : 1 / 2 < Int.fract s) (u : IntervalHs a b s) :
    let w := intervalHsTrace hab ⌊s⌋₊ u
    let g : ℝ → ℝ := wkpIntervalDeriv a b ⌊s⌋₊ ⌊s⌋₊ u.1
    (∀ x y : Icc a b, |w x - w y| ≤
      fractionalMorreyConst1D (Int.fract s) *
        Real.sqrt (FiniteElement.slobodeckijEnergy1D (Int.fract s) a b g).toReal *
        |x.1 - y.1| ^ (Int.fract s - 1 / 2)) ∧
    (∀ x : Icc a b, |w x| ≤
      (b - a)⁻¹ ^ (1 / 2 : ℝ) * Real.sqrt (∫ t in Ioo a b, (g t) ^ 2) +
        fractionalMorreyConst1D (Int.fract s) * (b - a) ^ (Int.fract s - 1 / 2) *
          Real.sqrt (FiniteElement.slobodeckijEnergy1D (Int.fract s) a b g).toReal) := by
  have heq : intervalHsTrace hab ⌊s⌋₊ u =
      (exists_holderRepresentative_of_slobodeckijEnergy1D hab hfr (Lp.memLp _)
        ((show u.1 ∈ intervalHsSubmodule a b s from u.2).resolve_left (by linarith))).choose := by
    change intervalHsTraceFun hab ⌊s⌋₊ u = _
    unfold intervalHsTraceFun; split_ifs with hlt hfr'
    · exact absurd hlt (lt_irrefl _)
    · rfl
    · exact absurd ⟨rfl, hfr⟩ hfr'
  have hspec := (exists_holderRepresentative_of_slobodeckijEnergy1D hab hfr (Lp.memLp _)
    ((show u.1 ∈ intervalHsSubmodule a b s from u.2).resolve_left (by linarith))).choose_spec.2
  dsimp only; rwa [heq]

/-- Almost-everywhere agreement of `intervalHsTrace hab j u` with `wkpIntervalDeriv` whenever
`(j : ℝ) + 1 / 2 < s` and `0 ≤ s`. -/
theorem wkpIntervalDeriv_ae_eq_intervalHsTrace {a b : ℝ} (hab : a < b) {s : ℝ} (hs : 0 ≤ s)
    {j : ℕ} (hj : (j : ℝ) + 1 / 2 < s) (u : IntervalHs a b s) :
    (wkpIntervalDeriv a b ⌊s⌋₊ j u.1 : ℝ → ℝ) =ᵐ[volume.restrict (Ioo a b)]
      fun t ↦ intervalHsTrace hab j u (projIcc a b hab.le t) := by
  have hs_decomp : (⌊s⌋₊ : ℝ) + Int.fract s = s := by
    have hfl := Int.floor_add_fract s
    have hnat : (⌊s⌋ : ℝ) = (⌊s⌋₊ : ℝ) := by
      exact_mod_cast Int.natCast_floor_eq_floor hs |>.symm
    linarith
  change _ =ᵐ[_] fun t ↦ intervalHsTraceFun hab j u (projIcc a b hab.le t)
  unfold intervalHsTraceFun; split_ifs with hlt hfr
  · exact wkpIntervalDeriv_ae_eq_wkpIntervalTrace hab ⌊s⌋₊ j hlt u.1
  · rcases hfr with ⟨rfl, hfr_gt⟩
    exact (exists_holderRepresentative_of_slobodeckijEnergy1D hab hfr_gt (Lp.memLp _)
      ((show u.1 ∈ intervalHsSubmodule a b s from u.2).resolve_left
        (by linarith))).choose_spec.1
  · exfalso
    have hfr_lt : Int.fract s < 1 := Int.fract_lt_one s
    have hle : (j : ℝ) < (⌊s⌋₊ : ℝ) + 1 := by linarith
    have hjlt : j < ⌊s⌋₊ + 1 := by exact_mod_cast hle
    have hjeq : j = ⌊s⌋₊ := by omega
    have hjeq_r : (j : ℝ) = (⌊s⌋₊ : ℝ) := by exact_mod_cast hjeq
    exact hfr ⟨hjeq, by linarith⟩

/-- Cellwise continuous trace representative `C([x_i, x_{i+1}], ℝ)` of the `j`-th spatial weak
derivative of `v ∈ BrokenHs hx s`. -/
noncomputable def brokenCellTrace {N : ℕ} {a b : ℝ} {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) {s : ℝ} (j : ℕ) (i : Fin N) :
    BrokenHs hx s →ₗ[ℝ] C(Icc (x i.castSucc) (x i.succ), ℝ) :=
  (intervalHsTrace (s := s) (hx.apply_castSucc_lt_succ i) j).comp (brokenCell hx i)

/-- Definitional formula for `brokenCellTrace`. -/
theorem brokenCellTrace_def {N : ℕ} {a b : ℝ} {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) {s : ℝ} (j : ℕ) (i : Fin N) :
    brokenCellTrace hx (s := s) j i =
      (intervalHsTrace (s := s) (hx.apply_castSucc_lt_succ i) j).comp (brokenCell hx i) := by
  simp [brokenCellTrace]

/-- Left trace `∂^j v(x_n^-)` from cell `I_{n-1}` at node `n` (`0 < n`), linear in `v`. -/
noncomputable def brokenTraceLeft {N : ℕ} {a b : ℝ} {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) {s : ℝ} (j : ℕ)
    (n : Fin (N + 1)) (hn : 0 < n.1) : BrokenHs hx s →ₗ[ℝ] ℝ :=
  (ContinuousMap.evalCLM ℝ
    (⟨x (⟨n.1 - 1, by omega⟩ : Fin N).succ,
      right_mem_Icc.mpr (hx.apply_castSucc_lt_succ ⟨n.1 - 1, by omega⟩).le⟩ :
      Icc (x (⟨n.1 - 1, by omega⟩ : Fin N).castSucc)
        (x (⟨n.1 - 1, by omega⟩ : Fin N).succ))).toLinearMap.comp
    (brokenCellTrace hx j ⟨n.1 - 1, by omega⟩)

theorem brokenTraceLeft_apply {N : ℕ} {a b : ℝ} {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) {s : ℝ} (j : ℕ)
    (n : Fin (N + 1)) (hn : 0 < n.1) (v : BrokenHs hx s) :
    brokenTraceLeft hx j n hn v =
      brokenCellTrace hx j ⟨n.1 - 1, by omega⟩ v
        ⟨x (⟨n.1 - 1, by omega⟩ : Fin N).succ,
          right_mem_Icc.mpr (hx.apply_castSucc_lt_succ ⟨n.1 - 1, by omega⟩).le⟩ := by
  simp [brokenTraceLeft]

/-- Right trace `∂^j v(x_n^+)` from cell `I_n` at node `n` (`n < N`), linear in `v`. -/
noncomputable def brokenTraceRight {N : ℕ} {a b : ℝ} {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) {s : ℝ} (j : ℕ)
    (n : Fin (N + 1)) (hn : n.1 < N) : BrokenHs hx s →ₗ[ℝ] ℝ :=
  (ContinuousMap.evalCLM ℝ
    (⟨x (⟨n.1, hn⟩ : Fin N).castSucc,
      left_mem_Icc.mpr (hx.apply_castSucc_lt_succ ⟨n.1, hn⟩).le⟩ :
      Icc (x (⟨n.1, hn⟩ : Fin N).castSucc) (x (⟨n.1, hn⟩ : Fin N).succ))).toLinearMap.comp
    (brokenCellTrace hx j ⟨n.1, hn⟩)

theorem brokenTraceRight_apply {N : ℕ} {a b : ℝ} {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) {s : ℝ} (j : ℕ)
    (n : Fin (N + 1)) (hn : n.1 < N) (v : BrokenHs hx s) :
    brokenTraceRight hx j n hn v =
      brokenCellTrace hx j ⟨n.1, hn⟩ v
        ⟨x (⟨n.1, hn⟩ : Fin N).castSucc,
          left_mem_Icc.mpr (hx.apply_castSucc_lt_succ ⟨n.1, hn⟩).le⟩ := by
  simp [brokenTraceRight]

/-- Inter-element and boundary jump operator `[∂^j v(x_n)]` for `n : Fin (N + 1)` on `0 < N`. -/
noncomputable def nodeJump {N : ℕ} [NeZero N] {a b : ℝ} {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) {s : ℝ} (j : ℕ) (n : Fin (N + 1)) :
    BrokenHs hx s →ₗ[ℝ] ℝ :=
  if hn0 : n.1 = 0 then -brokenTraceRight hx j n (by have := NeZero.pos N; omega)
  else if hnN : n.1 < N then brokenTraceLeft hx j n (Nat.pos_of_ne_zero hn0) -
    brokenTraceRight hx j n hnN
  else brokenTraceLeft hx j n (Nat.pos_of_ne_zero hn0)

/-- Definitional formula for `nodeJump`. -/
theorem nodeJump_def {N : ℕ} [NeZero N] {a b : ℝ} {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) (s : ℝ) (j : ℕ) (n : Fin (N + 1)) :
    (nodeJump hx j n : BrokenHs hx s →ₗ[ℝ] ℝ) =
      if hn0 : n.1 = 0 then -brokenTraceRight hx j n (by have := NeZero.pos N; omega)
      else if hnN : n.1 < N then brokenTraceLeft hx j n (Nat.pos_of_ne_zero hn0) -
        brokenTraceRight hx j n hnN
      else brokenTraceLeft hx j n (Nat.pos_of_ne_zero hn0) := by simp [nodeJump]

/-- Inter-element and boundary average operator `{∂^j v(x_n)}` for `n : Fin (N + 1)` on `0 < N`. -/
noncomputable def nodeAvg {N : ℕ} [NeZero N] {a b : ℝ} {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) {s : ℝ} (j : ℕ) (n : Fin (N + 1)) :
    BrokenHs hx s →ₗ[ℝ] ℝ :=
  if hn0 : n.1 = 0 then brokenTraceRight hx j n (by have := NeZero.pos N; omega)
  else if hnN : n.1 < N then (1 / 2 : ℝ) • (brokenTraceLeft hx j n (Nat.pos_of_ne_zero hn0) +
    brokenTraceRight hx j n hnN)
  else brokenTraceLeft hx j n (Nat.pos_of_ne_zero hn0)

/-- Definitional formula for `nodeAvg`. -/
theorem nodeAvg_def {N : ℕ} [NeZero N] {a b : ℝ} {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) (s : ℝ) (j : ℕ) (n : Fin (N + 1)) :
    (nodeAvg hx j n : BrokenHs hx s →ₗ[ℝ] ℝ) =
      if hn0 : n.1 = 0 then brokenTraceRight hx j n (by have := NeZero.pos N; omega)
      else if hnN : n.1 < N then (1 / 2 : ℝ) • (brokenTraceLeft hx j n (Nat.pos_of_ne_zero hn0) +
        brokenTraceRight hx j n hnN)
      else brokenTraceLeft hx j n (Nat.pos_of_ne_zero hn0) := by simp [nodeAvg]

@[simp] theorem nodeJump_zero_node {N : ℕ} [NeZero N] {a b : ℝ} {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) {s : ℝ} (j : ℕ) (v : BrokenHs hx s) :
    nodeJump hx j 0 v = -brokenTraceRight hx j 0 (NeZero.pos N) v := by simp [nodeJump]

@[simp] theorem nodeJump_last_node {N : ℕ} [NeZero N] {a b : ℝ} {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) {s : ℝ} (j : ℕ) (v : BrokenHs hx s) :
    nodeJump hx j (Fin.last N) v = brokenTraceLeft hx j (Fin.last N) (NeZero.pos N) v := by
  simp [nodeJump, (NeZero.pos N).ne']

@[simp] theorem nodeAvg_zero_node {N : ℕ} [NeZero N] {a b : ℝ} {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) {s : ℝ} (j : ℕ) (v : BrokenHs hx s) :
    nodeAvg hx j 0 v = brokenTraceRight hx j 0 (NeZero.pos N) v := by simp [nodeAvg]

@[simp] theorem nodeAvg_last_node {N : ℕ} [NeZero N] {a b : ℝ} {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) {s : ℝ} (j : ℕ) (v : BrokenHs hx s) :
    nodeAvg hx j (Fin.last N) v = brokenTraceLeft hx j (Fin.last N) (NeZero.pos N) v := by
  simp [nodeAvg, (NeZero.pos N).ne']

/-- Exact element-boundary to mesh-interface summation identity: for left/right cell trace pairs
`(pL_i, pR_i)` and `(qL_i, qR_i)` on `N ≥ 1` cells, `∑_{i=0}^{N-1} (pR_i qR_i - pL_i qL_i)` splits
into interior and boundary average-jump pairings. -/
theorem sum_cell_boundary_eq_jump_avg {N : ℕ} [NeZero N] (pL pR qL qR : Fin N → ℝ) :
    (∑ i : Fin N, (pR i * qR i - pL i * qL i)) =
      ∑ n : Fin (N + 1),
        (if _ : n.1 = 0 then
          pL ⟨0, NeZero.pos N⟩ * (-qL ⟨0, NeZero.pos N⟩)
        else if hnN : n.1 < N then
          ((pR ⟨n.1 - 1, by omega⟩ + pL ⟨n.1, hnN⟩) / 2) *
              (qR ⟨n.1 - 1, by omega⟩ - qL ⟨n.1, hnN⟩) +
            ((qR ⟨n.1 - 1, by omega⟩ + qL ⟨n.1, hnN⟩) / 2) *
              (pR ⟨n.1 - 1, by omega⟩ - pL ⟨n.1, hnN⟩)
        else
          pR ⟨N - 1, by have := NeZero.pos N; omega⟩ *
            qR ⟨N - 1, by have := NeZero.pos N; omega⟩) := by
  have hsplit : ∑ n : Fin (N + 1),
        (if _ : n.1 = 0 then
          pL ⟨0, NeZero.pos N⟩ * (-qL ⟨0, NeZero.pos N⟩)
        else if hnN : n.1 < N then
          ((pR ⟨n.1 - 1, by omega⟩ + pL ⟨n.1, hnN⟩) / 2) *
              (qR ⟨n.1 - 1, by omega⟩ - qL ⟨n.1, hnN⟩) +
            ((qR ⟨n.1 - 1, by omega⟩ + qL ⟨n.1, hnN⟩) / 2) *
              (pR ⟨n.1 - 1, by omega⟩ - pL ⟨n.1, hnN⟩)
        else
          pR ⟨N - 1, by have := NeZero.pos N; omega⟩ *
            qR ⟨N - 1, by have := NeZero.pos N; omega⟩) =
      (∑ n : Fin (N + 1),
        if _ : n.1 = 0 then (0 : ℝ)
        else pR ⟨n.1 - 1, by omega⟩ * qR ⟨n.1 - 1, by omega⟩) -
      (∑ n : Fin (N + 1),
        if hnN : n.1 < N then pL ⟨n.1, hnN⟩ * qL ⟨n.1, hnN⟩ else 0) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hn_le : n.1 ≤ N := Nat.lt_succ_iff.mp n.2
    split_ifs with hn0 hnN
    · have h0eq : (⟨n.1, hnN⟩ : Fin N) = ⟨0, NeZero.pos N⟩ := Fin.ext hn0
      rw [h0eq]; ring
    · exfalso; exact hnN (hn0 ▸ NeZero.pos N)
    · ring
    · have hn_eq : n.1 = N := by omega
      have heq : (⟨n.1 - 1, by omega⟩ : Fin N) =
          ⟨N - 1, by have := NeZero.pos N; omega⟩ := Fin.ext (by simp [hn_eq])
      rw [heq]; ring
  rw [hsplit, Fin.sum_univ_succ fun n : Fin (N + 1) ↦
      if _ : n.1 = 0 then (0 : ℝ) else pR ⟨n.1 - 1, by omega⟩ * qR ⟨n.1 - 1, by omega⟩,
    Fin.sum_univ_castSucc fun n : Fin (N + 1) ↦
      if hnN : n.1 < N then pL ⟨n.1, hnN⟩ * qL ⟨n.1, hnN⟩ else 0]
  simp only [Fin.val_zero, ↓reduceDIte, zero_add, Fin.val_succ, Nat.succ_ne_zero,
    Nat.add_sub_cancel, Fin.eta, Fin.val_castSucc, Fin.is_lt, Fin.val_last, lt_self_iff_false,
    add_zero, Finset.sum_sub_distrib]

end NumericalAnalysis.DiscontinuousGalerkin
