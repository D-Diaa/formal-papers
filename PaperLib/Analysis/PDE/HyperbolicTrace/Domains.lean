/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.PDE.HyperbolicTrace.GreenIdentity
public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.Holder
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TauCeti.Analysis.Sobolev.TestFunctionLp.Basic

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.Algebra.Support
import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Operator Domains and Natural Boundary Traces

This module develops the functional-analytic domain theory for constant-coefficient fourth-order
strictly hyperbolic operators `HyperbolicTrace.planarFourthOrderOp`:

1. **Characteristic transport annihilation**:
   `HyperbolicTrace.transportDeriv_travelingWave_eq_zero`,
   `HyperbolicTrace.planarFourthOrderOp_travelingWave_eq_zero`.
2. **Coordinate bridges and $L^2(\Omega)$ operator domains**: `HyperbolicTrace.toPlane`,
   `HyperbolicTrace.fromPlane`, `HyperbolicTrace.planeCLE`, `HyperbolicTrace.planeMeasurableEquiv`,
   `HyperbolicTrace.HasWeakFourthOrderOp`,
   `HyperbolicTrace.InMaximalFourthOrderDomain`, `HyperbolicTrace.InMinimalFourthOrderDomain`,
   `HyperbolicTrace.InExtendedFourthOrderDomain`,
   `HyperbolicTrace.IsRegularFourthOrderOperator`, and
   `HyperbolicTrace.IsWeakFourthOrderBoundarySolution`.
-/

@[expose] public section

noncomputable section

namespace HyperbolicTrace

open PaperLib.HyperbolicTrace
open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions ENNReal InnerProductSpace Interval Topology

/-! ### 1. Characteristic Transport Annihilation -/

section TravelingWaveAnnihilation

/-- Every $C^1$ traveling wave $u(x_1, x_2) = g(x_1 + \mu x_2)$ is annihilated everywhere by
the transport derivative $D_\mu = \partial_2 - \mu \partial_1$. -/
theorem transportDeriv_travelingWave_eq_zero {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g)
    (μ : ℝ) (p : ℝ × ℝ) :
    transportDeriv μ (fun q : ℝ × ℝ ↦ g (q.1 + μ * q.2)) p = 0 := by
  have hdiff : DifferentiableAt ℝ g (p.1 + μ * p.2) :=
    hg.contDiffAt.differentiableAt one_ne_zero
  have h1 : HasDerivAt (fun x : ℝ ↦ g (x + μ * p.2)) (deriv g (p.1 + μ * p.2) * 1) p.1 :=
    hdiff.hasDerivAt.comp p.1 ((hasDerivAt_id p.1).add_const (μ * p.2))
  have h2 : HasDerivAt (fun y : ℝ ↦ g (p.1 + μ * y))
      (deriv g (p.1 + μ * p.2) * (0 + μ * 1)) p.2 :=
    hdiff.hasDerivAt.comp p.2 ((hasDerivAt_const p.2 p.1).add ((hasDerivAt_id p.2).const_mul μ))
  rw [transportDeriv_def, partialFst_def, partialSnd_def, h1.deriv, h2.deriv]
  ring

/-- Every $C^4$ traveling wave $u(x_1, x_2) = g(x_1 + \mu_m x_2)$ along a characteristic inverse
slope $\mu_m$ of `HyperbolicTrace.IsHyperbolicSymbol a μ` solves $L u = 0$ identically on
$\mathbb{R}^2$. -/
theorem planarFourthOrderOp_travelingWave_eq_zero {a : Fin 5 → ℝ} {μ : Fin 4 → ℝ}
    (h : IsHyperbolicSymbol a μ) {g : ℝ → ℝ} (hg : ContDiff ℝ 4 g)
    (m : Fin 4) (p : ℝ × ℝ) :
    planarFourthOrderOp a (fun q : ℝ × ℝ ↦ g (q.1 + μ m * q.2)) p = 0 := by
  let u : ℝ × ℝ → ℝ := fun q ↦ g (q.1 + μ m * q.2)
  have hu : ContDiff ℝ 4 u :=
    hg.comp (contDiff_fst.add (contDiff_const.mul contDiff_snd))
  let σ : Equiv.Perm (Fin 4) := Equiv.swap m 3
  have hσ3 : σ 3 = m := Equiv.swap_apply_right m 3
  have hzero : transportDeriv (μ (σ 3)) u = 0 := by
    ext q
    rw [hσ3]
    exact transportDeriv_travelingWave_eq_zero (hg.of_le (by norm_num)) (μ m) q
  have htd0 : ∀ c : ℝ, transportDeriv c (0 : ℝ × ℝ → ℝ) = 0 := by
    intro c
    ext q
    simp [transportDeriv_def, partialFst_def, partialSnd_def]
  rw [planarFourthOrderOp_eq_iterated_transport h isOpen_univ hu.contDiffOn (mem_univ p),
    ← transportDeriv_four_perm isOpen_univ hu.contDiffOn (mem_univ p) μ σ, hzero,
    htd0, htd0, htd0, Pi.zero_apply, mul_zero]

end TravelingWaveAnnihilation

/-! ### 2. Planar Coordinate Bridges and $L^2(\Omega)$ Operator Domains -/

section OperatorDomains

/-- Canonical coordinate projection from `EuclideanSpace ℝ (Fin 2)` to `ℝ × ℝ`. -/
def toPlane (x : EuclideanSpace ℝ (Fin 2)) : ℝ × ℝ := (x 0, x 1)

/-- Definitional unfolding of `HyperbolicTrace.toPlane`. -/
theorem toPlane_def (x : EuclideanSpace ℝ (Fin 2)) : toPlane x = (x 0, x 1) := rfl

/-- Evaluation formula for `HyperbolicTrace.toPlane`. -/
@[simp, grind =]
theorem toPlane_apply (x : EuclideanSpace ℝ (Fin 2)) : toPlane x = (x 0, x 1) := rfl

/-- Canonical coordinate embedding from `ℝ × ℝ` to `EuclideanSpace ℝ (Fin 2)`. -/
def fromPlane (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![p.1, p.2]

/-- Definitional unfolding of `HyperbolicTrace.fromPlane`. -/
theorem fromPlane_def (p : ℝ × ℝ) :
    fromPlane p = WithLp.toLp 2 ![p.1, p.2] := rfl

/-- Evaluation formula for `HyperbolicTrace.fromPlane`. -/
@[simp, grind =]
theorem fromPlane_apply (p : ℝ × ℝ) :
    fromPlane p = WithLp.toLp 2 ![p.1, p.2] := rfl

@[simp]
theorem fromPlane_zero_coord (p : ℝ × ℝ) : fromPlane p 0 = p.1 := rfl

@[simp]
theorem fromPlane_one_coord (p : ℝ × ℝ) : fromPlane p 1 = p.2 := rfl

theorem toPlane_fromPlane (p : ℝ × ℝ) : toPlane (fromPlane p) = p := rfl

theorem fromPlane_toPlane (x : EuclideanSpace ℝ (Fin 2)) : fromPlane (toPlane x) = x := by
  ext i
  fin_cases i <;> rfl

/-- Continuous linear equivalence between `EuclideanSpace ℝ (Fin 2)` and `ℝ × ℝ`. -/
def planeCLE : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℝ × ℝ where
  toFun := toPlane
  invFun := fromPlane
  left_inv := fromPlane_toPlane
  right_inv := toPlane_fromPlane
  map_add' x y := by ext <;> simp
  map_smul' c x := by ext <;> simp
  continuous_toFun :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).prodMk
      (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1)
  continuous_invFun :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp
      (continuous_pi fun i ↦ by fin_cases i <;> fun_prop)


theorem planeCLE_apply (x : EuclideanSpace ℝ (Fin 2)) :
    planeCLE x = toPlane x := rfl

theorem planeCLE_symm_apply (p : ℝ × ℝ) :
    planeCLE.symm p = fromPlane p := rfl

/-- Canonical measurable equivalence between `EuclideanSpace ℝ (Fin 2)` and `ℝ × ℝ`. -/
def planeMeasurableEquiv : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow

@[simp]
theorem planeMeasurableEquiv_apply (x : EuclideanSpace ℝ (Fin 2)) :
    planeMeasurableEquiv x = toPlane x := rfl

@[simp]
theorem planeMeasurableEquiv_symm_apply (p : ℝ × ℝ) :
    planeMeasurableEquiv.symm p = fromPlane p := rfl

/-- Lebesgue measure preservation between `EuclideanSpace ℝ (Fin 2)` and `ℝ × ℝ`. -/
theorem measurePreserving_planeMeasurableEquiv :
    MeasurePreserving planeMeasurableEquiv volume volume :=
  (volume_preserving_finTwoArrow ℝ).comp
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2))

private lemma contDiff_partialFst_top {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (partialFst f) := by
  have h1 : ContDiffOn ℝ ((∞ : WithTop ℕ∞) + 1) f univ := by
    simpa using contDiffOn_univ.mpr hf
  exact contDiffOn_univ.mp (h1.partialFst isOpen_univ)

private lemma contDiff_partialSnd_top {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (partialSnd f) := by
  have h1 : ContDiffOn ℝ ((∞ : WithTop ℕ∞) + 1) f univ := by
    simpa using contDiffOn_univ.mpr hf
  exact contDiffOn_univ.mp (h1.partialSnd isOpen_univ)

private lemma contDiff_planarFourthOrderOp_top (a : Fin 5 → ℝ) {f : ℝ × ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (planarFourthOrderOp a f) := by
  have hF := contDiff_partialFst_top hf
  have hS := contDiff_partialSnd_top hf
  have hF2 := contDiff_partialFst_top hF
  have hFS := contDiff_partialFst_top hS
  have hS2 := contDiff_partialSnd_top hS
  have hF3 := contDiff_partialFst_top hF2
  have hF2S := contDiff_partialFst_top hFS
  have hFS2 := contDiff_partialFst_top hS2
  have hS3 := contDiff_partialSnd_top hS2
  rw [funext fun p ↦ planarFourthOrderOp_def a f p]
  exact ((((contDiff_const.mul (contDiff_partialFst_top hF3)).add
    (contDiff_const.mul (contDiff_partialFst_top hF2S))).add
    (contDiff_const.mul (contDiff_partialFst_top hFS2))).add
    (contDiff_const.mul (contDiff_partialFst_top hS3))).add
    (contDiff_const.mul (contDiff_partialSnd_top hS3))

private lemma tsupport_partialFst_subset' {f : ℝ × ℝ → ℝ} :
    tsupport (partialFst f) ⊆ tsupport f := by
  rw [← compl_subset_compl]
  intro p hp
  have hopen : IsOpen (tsupport f)ᶜ := isOpen_compl_iff.mpr (isClosed_tsupport (f := f))
  have hzero : ∀ q ∈ (tsupport f)ᶜ, partialFst f q = 0 := fun q hq ↦ by
    have hnhds : {x : ℝ | (x, q.2) ∈ (tsupport f)ᶜ} ∈ 𝓝 q.1 :=
      (hopen.preimage (continuous_id.prodMk continuous_const)).mem_nhds hq
    rw [partialFst_congr_of_eventuallyEq (G := 0) (eventually_of_mem hnhds fun r hr ↦
      image_eq_zero_of_notMem_tsupport hr)]
    simp [partialFst_def]
  exact notMem_tsupport_iff_eventuallyEq.mpr (eventually_of_mem (hopen.mem_nhds hp) hzero)

private lemma tsupport_partialSnd_subset' {f : ℝ × ℝ → ℝ} :
    tsupport (partialSnd f) ⊆ tsupport f := by
  rw [← compl_subset_compl]
  intro p hp
  have hopen : IsOpen (tsupport f)ᶜ := isOpen_compl_iff.mpr (isClosed_tsupport (f := f))
  have hzero : ∀ q ∈ (tsupport f)ᶜ, partialSnd f q = 0 := fun q hq ↦ by
    have hnhds : {y : ℝ | (q.1, y) ∈ (tsupport f)ᶜ} ∈ 𝓝 q.2 :=
      (hopen.preimage (continuous_const.prodMk continuous_id)).mem_nhds hq
    rw [partialSnd_congr_of_eventuallyEq (G := 0) (eventually_of_mem hnhds fun r hr ↦
      image_eq_zero_of_notMem_tsupport hr)]
    simp [partialSnd_def]
  exact notMem_tsupport_iff_eventuallyEq.mpr (eventually_of_mem (hopen.mem_nhds hp) hzero)

private lemma tsupport_planarFourthOrderOp_subset (a : Fin 5 → ℝ) {f : ℝ × ℝ → ℝ} :
    tsupport (planarFourthOrderOp a f) ⊆ tsupport f := by
  rw [← compl_subset_compl]
  intro p hp
  have hopen : IsOpen (tsupport f)ᶜ := isOpen_compl_iff.mpr (isClosed_tsupport (f := f))
  have hzero : ∀ q ∈ (tsupport f)ᶜ, planarFourthOrderOp a f q = 0 := by
    intro q hq
    have hqF : q ∉ tsupport (partialFst f) := fun h ↦ hq (tsupport_partialFst_subset' h)
    have hqS : q ∉ tsupport (partialSnd f) := fun h ↦ hq (tsupport_partialSnd_subset' h)
    have hqF2 : q ∉ tsupport (partialFst (partialFst f)) :=
      fun h ↦ hqF (tsupport_partialFst_subset' h)
    have hqFS : q ∉ tsupport (partialFst (partialSnd f)) :=
      fun h ↦ hqS (tsupport_partialFst_subset' h)
    have hqS2 : q ∉ tsupport (partialSnd (partialSnd f)) :=
      fun h ↦ hqS (tsupport_partialSnd_subset' h)
    have hqF3 : q ∉ tsupport (partialFst (partialFst (partialFst f))) :=
      fun h ↦ hqF2 (tsupport_partialFst_subset' h)
    have hqF2S : q ∉ tsupport (partialFst (partialFst (partialSnd f))) :=
      fun h ↦ hqFS (tsupport_partialFst_subset' h)
    have hqFS2 : q ∉ tsupport (partialFst (partialSnd (partialSnd f))) :=
      fun h ↦ hqS2 (tsupport_partialFst_subset' h)
    have hqS3 : q ∉ tsupport (partialSnd (partialSnd (partialSnd f))) :=
      fun h ↦ hqS2 (tsupport_partialSnd_subset' h)
    simp only [planarFourthOrderOp_def]
    rw [image_eq_zero_of_notMem_tsupport (fun h ↦ hqF3 (tsupport_partialFst_subset' h)),
      image_eq_zero_of_notMem_tsupport (fun h ↦ hqF2S (tsupport_partialFst_subset' h)),
      image_eq_zero_of_notMem_tsupport (fun h ↦ hqFS2 (tsupport_partialFst_subset' h)),
      image_eq_zero_of_notMem_tsupport (fun h ↦ hqS3 (tsupport_partialFst_subset' h)),
      image_eq_zero_of_notMem_tsupport (fun h ↦ hqS3 (tsupport_partialSnd_subset' h))]
    ring
  exact notMem_tsupport_iff_eventuallyEq.mpr (eventually_of_mem (hopen.mem_nhds hp) hzero)

/-- Application of `HyperbolicTrace.planarFourthOrderOp a` to a test function `v : 𝓓(Ω, ℝ)`. -/
def fourthOrderTestFun (a : Fin 5 → ℝ)
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2)))
    (v : 𝓓(Ω, ℝ)) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  planarFourthOrderOp a (fun p ↦ v (fromPlane p)) (toPlane x)

private lemma contDiff_fourthOrderTestFun (a : Fin 5 → ℝ)
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2))) (v : 𝓓(Ω, ℝ)) :
    ContDiff ℝ ∞ (fourthOrderTestFun a Ω v) := by
  have hv_plane : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ v (fromPlane p)) :=
    v.contDiff.comp planeCLE.symm.contDiff
  exact (contDiff_planarFourthOrderOp_top a hv_plane).comp planeCLE.contDiff

private lemma tsupport_homeomorph_comp {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (f : Y → ℝ) : tsupport (fun x ↦ f (e x)) = e ⁻¹' tsupport f := by
  have hs : Function.support (fun x ↦ f (e x)) = e ⁻¹' Function.support f := rfl
  rw [tsupport, hs, ← e.preimage_closure, ← tsupport]

private lemma tsupport_fourthOrderTestFun_subset (a : Fin 5 → ℝ)
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2))) (v : 𝓓(Ω, ℝ)) :
    tsupport (fourthOrderTestFun a Ω v) ⊆ tsupport (v : EuclideanSpace ℝ (Fin 2) → ℝ) := by
  have h1 : tsupport (fun p : ℝ × ℝ ↦ v (fromPlane p)) =
      planeCLE.symm.toHomeomorph ⁻¹' tsupport (v : EuclideanSpace ℝ (Fin 2) → ℝ) :=
    tsupport_homeomorph_comp planeCLE.symm.toHomeomorph (v : EuclideanSpace ℝ (Fin 2) → ℝ)
  have h2 : tsupport (fourthOrderTestFun a Ω v) =
      planeCLE.toHomeomorph ⁻¹' tsupport (planarFourthOrderOp a (fun p ↦ v (fromPlane p))) :=
    tsupport_homeomorph_comp planeCLE.toHomeomorph
      (planarFourthOrderOp a (fun p ↦ v (fromPlane p)))
  rw [h2]
  intro x hx
  have hx1 := h1 ▸ tsupport_planarFourthOrderOp_subset a hx
  simpa only [mem_preimage, ContinuousLinearEquiv.coe_toHomeomorph,
    planeCLE.symm_apply_apply] using hx1

/-- Square-integrability of `HyperbolicTrace.fourthOrderTestFun a Ω v` on `Ω`. -/
theorem memLp_fourthOrderTestFun (a : Fin 5 → ℝ)
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2))) (v : 𝓓(Ω, ℝ)) :
    MemLp (fourthOrderTestFun a Ω v) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) := by
  have hcs : HasCompactSupport (fourthOrderTestFun a Ω v) :=
    v.hasCompactSupport.of_isClosed_subset
      (isClosed_tsupport (f := fourthOrderTestFun a Ω v))
      (tsupport_fourthOrderTestFun_subset a Ω v)
  exact (contDiff_fourthOrderTestFun a Ω v).continuous.memLp_of_hasCompactSupport hcs

/-- Distributional relation $L u = f$ in $L^2(\Omega)$ for `HyperbolicTrace.planarFourthOrderOp a`:
both $u$ and $f$ belong to $L^2(\Omega)$, and
$\int_\Omega u \, L \varphi = \int_\Omega f \, \varphi$
for every test function $\varphi \in \mathcal{D}(\Omega, \mathbb{R})$. -/
def HasWeakFourthOrderOp (a : Fin 5 → ℝ)
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2)))
    (u f : EuclideanSpace ℝ (Fin 2) → ℝ) : Prop :=
  MemLp u 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) ∧
    MemLp f 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) ∧
    ∀ v : 𝓓(Ω, ℝ),
      ∫ x in Ω, u x * planarFourthOrderOp a (fun p ↦ v (fromPlane p)) (toPlane x) =
        ∫ x in Ω, f x * v x

/-- Definitional unfolding of `HyperbolicTrace.HasWeakFourthOrderOp`. -/
theorem hasWeakFourthOrderOp_def (a : Fin 5 → ℝ)
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2)))
    (u f : EuclideanSpace ℝ (Fin 2) → ℝ) :
    HasWeakFourthOrderOp a Ω u f ↔
      MemLp u 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) ∧
        MemLp f 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) ∧
        ∀ v : 𝓓(Ω, ℝ),
          ∫ x in Ω, u x * planarFourthOrderOp a (fun p ↦ v (fromPlane p)) (toPlane x) =
            ∫ x in Ω, f x * v x :=
  Iff.rfl

/-- Characterization of `HyperbolicTrace.HasWeakFourthOrderOp`. -/
theorem hasWeakFourthOrderOp_iff (a : Fin 5 → ℝ)
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2)))
    (u f : EuclideanSpace ℝ (Fin 2) → ℝ) :
    HasWeakFourthOrderOp a Ω u f ↔
      MemLp u 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) ∧
        MemLp f 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) ∧
        ∀ v : 𝓓(Ω, ℝ),
          ∫ x in Ω, u x * planarFourthOrderOp a (fun p ↦ v (fromPlane p)) (toPlane x) =
            ∫ x in Ω, f x * v x :=
  Iff.rfl

/-- Almost-everywhere uniqueness of the weak image $f$ in `HyperbolicTrace.HasWeakFourthOrderOp`. -/
theorem HasWeakFourthOrderOp.ae_eq {a : Fin 5 → ℝ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2))}
    {u f₁ f₂ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (h₁ : HasWeakFourthOrderOp a Ω u f₁) (h₂ : HasWeakFourthOrderOp a Ω u f₂) :
    f₁ =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))] f₂ := by
  let g₁ : EuclideanSpace ℝ (Fin 2) → ℝ := h₁.2.1.toLp f₁
  let g₂ : EuclideanSpace ℝ (Fin 2) → ℝ := h₂.2.1.toLp f₂
  have hg₁_ae : f₁ =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))] g₁ :=
    h₁.2.1.coeFn_toLp.symm
  have hg₂_ae : f₂ =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))] g₂ :=
    h₂.2.1.coeFn_toLp.symm
  have hg₁ : LocallyIntegrableOn g₁ Ω volume :=
    MeasureTheory.Lp.locallyIntegrableOn (h₁.2.1.toLp f₁) (by norm_num)
  have hg₂ : LocallyIntegrableOn g₂ Ω volume :=
    MeasureTheory.Lp.locallyIntegrableOn (h₂.2.1.toLp f₂) (by norm_num)
  have key : ∀ φ : EuclideanSpace ℝ (Fin 2) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ (Ω : Set (EuclideanSpace ℝ (Fin 2))) →
      ∫ x, φ x • (g₁ - g₂) x ∂volume = 0 := by
    intro φ hφ hφc hφs
    let v : 𝓓(Ω, ℝ) := ⟨φ, hφ, hφc, hφs⟩
    have hi₁ : Integrable (fun x ↦ φ x • g₁ x) volume := by
      simpa [v] using v.integrable_smul hg₁
    have hi₂ : Integrable (fun x ↦ φ x • g₂ x) volume := by
      simpa [v] using v.integrable_smul hg₂
    have he₁ : ∫ x, φ x • g₁ x ∂volume = ∫ x in Ω, f₁ x * v x ∂volume := by
      have h := TauCeti.setIntegral_smul_eq_integral_smul (μ := volume) (w := g₁) v
      have hcongr : ∫ x in Ω, (v : EuclideanSpace ℝ (Fin 2) → ℝ) x • g₁ x ∂volume =
          ∫ x in Ω, f₁ x * v x ∂volume := by
        refine setIntegral_congr_ae Ω.isOpen.measurableSet ?_
        filter_upwards [ae_imp_of_ae_restrict hg₁_ae] with x hx hmem
        rw [smul_eq_mul, ← hx hmem, mul_comm]
      rw [← hcongr]
      exact h.symm
    have he₂ : ∫ x, φ x • g₂ x ∂volume = ∫ x in Ω, f₂ x * v x ∂volume := by
      have h := TauCeti.setIntegral_smul_eq_integral_smul (μ := volume) (w := g₂) v
      have hcongr : ∫ x in Ω, (v : EuclideanSpace ℝ (Fin 2) → ℝ) x • g₂ x ∂volume =
          ∫ x in Ω, f₂ x * v x ∂volume := by
        refine setIntegral_congr_ae Ω.isOpen.measurableSet ?_
        filter_upwards [ae_imp_of_ae_restrict hg₂_ae] with x hx hmem
        rw [smul_eq_mul, ← hx hmem, mul_comm]
      rw [← hcongr]
      exact h.symm
    simp only [Pi.sub_apply, smul_sub]
    rw [integral_sub hi₁ hi₂, he₁, he₂, ← h₁.2.2 v, ← h₂.2.2 v, sub_self]
  have hz := Ω.isOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero (hg₁.sub hg₂) key
  have hg_ae : g₁ =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))] g₂ := by
    rw [Filter.EventuallyEq, ae_restrict_iff' Ω.isOpen.measurableSet]
    filter_upwards [hz] with x hx hxΩ
    simpa [sub_eq_zero] using hx hxΩ
  exact hg₁_ae.trans (hg_ae.trans hg₂_ae.symm)

/-- Membership of `u` in the maximal ($L^2$ weak) domain $D(L_{\max})$ of
`HyperbolicTrace.planarFourthOrderOp a` on `Ω`. -/
def InMaximalFourthOrderDomain (a : Fin 5 → ℝ)
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2)))
    (u : EuclideanSpace ℝ (Fin 2) → ℝ) : Prop :=
  ∃ f : EuclideanSpace ℝ (Fin 2) → ℝ, HasWeakFourthOrderOp a Ω u f

/-- Definitional unfolding of `HyperbolicTrace.InMaximalFourthOrderDomain`. -/
theorem inMaximalFourthOrderDomain_def (a : Fin 5 → ℝ)
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2)))
    (u : EuclideanSpace ℝ (Fin 2) → ℝ) :
    InMaximalFourthOrderDomain a Ω u ↔
      ∃ f : EuclideanSpace ℝ (Fin 2) → ℝ, HasWeakFourthOrderOp a Ω u f :=
  Iff.rfl

/-- Characterization of `HyperbolicTrace.InMaximalFourthOrderDomain`. -/
theorem inMaximalFourthOrderDomain_iff (a : Fin 5 → ℝ)
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2)))
    (u : EuclideanSpace ℝ (Fin 2) → ℝ) :
    InMaximalFourthOrderDomain a Ω u ↔
      ∃ f : EuclideanSpace ℝ (Fin 2) → ℝ, HasWeakFourthOrderOp a Ω u f :=
  Iff.rfl

/-- Graph $\{(v, L v) : v \in \mathcal{D}(\Omega, \mathbb{R})\}$ in
$L^2(\Omega) \times L^2(\Omega)$ of `HyperbolicTrace.planarFourthOrderOp a` on test functions. -/
def minimalFourthOrderGraph (a : Fin 5 → ℝ)
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2))) :
    Set (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) ×
      Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))))) :=
  {pair | ∃ v : 𝓓(Ω, ℝ),
    pair = (TauCeti.testFunctionLp 2 v,
      (memLp_fourthOrderTestFun a Ω v).toLp (fourthOrderTestFun a Ω v))}

/-- Membership of `u` in the minimal domain $D(L_{\min})$ (closure in $L^2(\Omega)$ of
$L|_{\mathcal{D}(\Omega, \mathbb{R})}$). -/
def InMinimalFourthOrderDomain (a : Fin 5 → ℝ)
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2)))
    (u : EuclideanSpace ℝ (Fin 2) → ℝ) : Prop :=
  ∃ (hu : MemLp u 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))))
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))))),
    (hu.toLp u, f) ∈ closure (minimalFourthOrderGraph a Ω)

/-- Definitional unfolding of `HyperbolicTrace.InMinimalFourthOrderDomain`. -/
theorem inMinimalFourthOrderDomain_def (a : Fin 5 → ℝ)
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2)))
    (u : EuclideanSpace ℝ (Fin 2) → ℝ) :
    InMinimalFourthOrderDomain a Ω u ↔
      ∃ (hu : MemLp u 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))))
        (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))))),
        (hu.toLp u, f) ∈ closure (minimalFourthOrderGraph a Ω) :=
  Iff.rfl

/-- Characterization of `HyperbolicTrace.InMinimalFourthOrderDomain`. -/
theorem inMinimalFourthOrderDomain_iff (a : Fin 5 → ℝ)
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2)))
    (u : EuclideanSpace ℝ (Fin 2) → ℝ) :
    InMinimalFourthOrderDomain a Ω u ↔
      ∃ (hu : MemLp u 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))))
        (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))))),
        (hu.toLp u, f) ∈ closure (minimalFourthOrderGraph a Ω) :=
  Iff.rfl

/-- Graph $\{(v, L v) : v \in C^\infty(U)\}$ in $L^2(\Omega) \times L^2(\Omega)$ over open
neighborhoods $U \supseteq \overline{\Omega}$ for functions $v$ with $v, L v \in L^2(\Omega)$. -/
def extendedFourthOrderGraph (a : Fin 5 → ℝ)
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2))) :
    Set (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) ×
      Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))))) :=
  {pair | ∃ (U : Set (EuclideanSpace ℝ (Fin 2))) (v : EuclideanSpace ℝ (Fin 2) → ℝ),
    IsOpen U ∧ closure (Ω : Set (EuclideanSpace ℝ (Fin 2))) ⊆ U ∧
    ContDiffOn ℝ ∞ v U ∧
    ∃ (hv : MemLp v 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))))
      (hLv : MemLp (fun x ↦ planarFourthOrderOp a (fun p ↦ v (fromPlane p)) (toPlane x))
        2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))))),
      pair = (hv.toLp v, hLv.toLp _)}

/-- Membership of `u` in the extended (strong) domain $D(\overline{L})$ (closure in
$L^2(\Omega)$ of smooth functions on open neighborhoods of $\overline{\Omega}$). -/
def InExtendedFourthOrderDomain (a : Fin 5 → ℝ)
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2)))
    (u : EuclideanSpace ℝ (Fin 2) → ℝ) : Prop :=
  ∃ (hu : MemLp u 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))))
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))))),
    (hu.toLp u, f) ∈ closure (extendedFourthOrderGraph a Ω)

/-- Definitional unfolding of `HyperbolicTrace.InExtendedFourthOrderDomain`. -/
theorem inExtendedFourthOrderDomain_def (a : Fin 5 → ℝ)
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2)))
    (u : EuclideanSpace ℝ (Fin 2) → ℝ) :
    InExtendedFourthOrderDomain a Ω u ↔
      ∃ (hu : MemLp u 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))))
        (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))))),
        (hu.toLp u, f) ∈ closure (extendedFourthOrderGraph a Ω) :=
  Iff.rfl

/-- Characterization of `HyperbolicTrace.InExtendedFourthOrderDomain`. -/
theorem inExtendedFourthOrderDomain_iff (a : Fin 5 → ℝ)
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2)))
    (u : EuclideanSpace ℝ (Fin 2) → ℝ) :
    InExtendedFourthOrderDomain a Ω u ↔
      ∃ (hu : MemLp u 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))))
        (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))))),
        (hu.toLp u, f) ∈ closure (extendedFourthOrderGraph a Ω) :=
  Iff.rfl

/-- Every function in the minimal domain belongs to the extended domain:
$D(L_{\min}) \subseteq D(\overline{L})$. -/
theorem InMinimalFourthOrderDomain.inExtended {a : Fin 5 → ℝ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2))}
    {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hu : InMinimalFourthOrderDomain a Ω u) :
    InExtendedFourthOrderDomain a Ω u := by
  obtain ⟨hmem, f, hf⟩ := hu
  refine ⟨hmem, f, closure_mono ?_ hf⟩
  rintro pair ⟨v, rfl⟩
  have hv_lp : MemLp (v : EuclideanSpace ℝ (Fin 2) → ℝ) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :=
    TauCeti.memLp_testFunction 2 v
  have h_eq1 : TauCeti.testFunctionLp (mu := volume) 2 v = hv_lp.toLp v := by
    ext
    filter_upwards [TauCeti.testFunctionLp_apply_ae (mu := volume) 2 v, hv_lp.coeFn_toLp]
      with x h1 h2
    rw [h1, h2]
  refine ⟨univ, v, isOpen_univ, subset_univ _, v.contDiff.contDiffOn,
    hv_lp, memLp_fourthOrderTestFun a Ω v, Prod.ext h_eq1 rfl⟩

private lemma exists_contDiff_tsupport_subset_eq_one_nhds
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {K U : Set E} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ χ : E → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ U ∧
      ∃ W : Set E, IsOpen W ∧ K ⊆ W ∧ ∀ x ∈ W, χ x = 1 := by
  classical
  have hex : ∀ x : E, ∃ f : E → ℝ,
      (x ∈ K → tsupport f ⊆ U ∧ HasCompactSupport f ∧ ContDiff ℝ ∞ f ∧
        range f ⊆ Icc 0 1 ∧ f x = 1) := by
    intro x
    by_cases hx : x ∈ K
    · obtain ⟨f, hf1, hf2, hf3, hf4, hf5⟩ :=
        exists_contDiff_tsupport_subset (n := (⊤ : ℕ∞)) (hU.mem_nhds (hKU hx))
      exact ⟨f, fun _ ↦ ⟨hf1, hf2, hf3, hf4, hf5⟩⟩
    · exact ⟨0, fun h ↦ absurd h hx⟩
  choose f hf using hex
  let V : E → Set E := fun x ↦ {y | (1 : ℝ) / 2 < f x y}
  have hV_open : ∀ x ∈ K, IsOpen (V x) := fun x hx ↦
    isOpen_lt continuous_const (hf x hx).2.2.1.continuous
  have hK_cov : K ⊆ ⋃ x ∈ K, V x := fun x hx ↦
    mem_iUnion₂.mpr ⟨x, hx, by dsimp [V]; rw [(hf x hx).2.2.2.2]; norm_num⟩
  obtain ⟨t, htK, ht_cov⟩ := hK.elim_finite_subcover_image hV_open hK_cov
  obtain ⟨s, rfl⟩ := ht_cov.1.exists_finset_coe
  have hsK : ∀ x ∈ s, x ∈ K := fun x hx ↦ htK hx
  have hs_cov : K ⊆ ⋃ x ∈ s, V x := by simpa using ht_cov.2
  let h : E → ℝ := fun y ↦ 1 - ∏ x ∈ s, (1 - f x y)
  have hprod_bounds : ∀ t : Finset E, (∀ x ∈ t, x ∈ K) →
      ContDiff ℝ ∞ (fun y ↦ ∏ x ∈ t, (1 - f x y)) ∧
        ∀ y : E, 0 ≤ ∏ x ∈ t, (1 - f x y) ∧ ∏ x ∈ t, (1 - f x y) ≤ 1 := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      intro _
      simp [contDiff_const]
    | @insert a t ha ih =>
      intro ht
      have haK : a ∈ K := ht a (Finset.mem_insert_self a t)
      have htK : ∀ x ∈ t, x ∈ K := fun x hx ↦ ht x (Finset.mem_insert_of_mem hx)
      rcases ih htK with ⟨ih_cd, ih_bnd⟩
      refine ⟨?_, fun y ↦ ?_⟩
      · simpa [Finset.prod_insert ha] using (contDiff_const.sub (hf a haK).2.2.1).mul ih_cd
      · have hr := (hf a haK).2.2.2.1 (mem_range_self y)
        have ha01 : 0 ≤ 1 - f a y ∧ 1 - f a y ≤ 1 :=
          ⟨sub_nonneg.mpr hr.2, sub_le_self 1 hr.1⟩
        rw [Finset.prod_insert ha]
        exact ⟨mul_nonneg ha01.1 (ih_bnd y).1,
          (mul_le_of_le_one_left (ih_bnd y).1 ha01.2).trans (ih_bnd y).2⟩
  have hh_cd : ContDiff ℝ ∞ h := contDiff_const.sub (hprod_bounds s hsK).1
  have hh_le1 : ∀ y : E, h y ≤ 1 := fun y ↦
    sub_le_self 1 ((hprod_bounds s hsK).2 y).1
  let W : Set E := {y | (1 : ℝ) / 2 < h y}
  have hW_open : IsOpen W := isOpen_lt continuous_const hh_cd.continuous
  have hKW : K ⊆ W := by
    intro y hy
    obtain ⟨x₀, hx₀, hyV⟩ := mem_iUnion₂.mp (hs_cov hy)
    have hlt : 1 - f x₀ y < 1 / 2 := by dsimp [V] at hyV; linarith
    have hprod : ∏ x ∈ s, (1 - f x y) < 1 / 2 := by
      rw [← Finset.mul_prod_erase s (fun x ↦ 1 - f x y) hx₀]
      have hrest := (hprod_bounds (s.erase x₀)
        (fun x hx ↦ hsK x (Finset.mem_of_mem_erase hx))).2 y
      have h0 := ((hf x₀ (hsK x₀ hx₀)).2.2.2.1 (mem_range_self y)).2
      nlinarith [sub_nonneg.mpr h0, hrest.1, hrest.2]
    dsimp [W, h]
    linarith
  let S : Set E := ⋃ x ∈ s, tsupport (f x)
  have hS_comp : IsCompact S := s.isCompact_biUnion fun x hx ↦ (hf x (hsK x hx)).2.1
  have hS_sub : S ⊆ U := iUnion₂_subset fun x hx ↦ (hf x (hsK x hx)).1
  have hh_zero : ∀ y ∉ S, h y = 0 := by
    intro y hy
    have hprod : ∏ x ∈ s, (1 - f x y) = 1 := Finset.prod_eq_one fun x hx ↦ by
      have hyn : y ∉ tsupport (f x) := fun hmem ↦ hy (mem_iUnion₂.mpr ⟨x, hx, hmem⟩)
      rw [image_eq_zero_of_notMem_tsupport hyn, sub_zero]
    simp [h, hprod]
  let b : ContDiffBump (1 : ℝ) := ⟨1 / 2, 3 / 4, by norm_num, by norm_num⟩
  have hsupp_sub : Function.support (b ∘ h) ⊆ S := by
    intro y hy
    by_contra hyS
    have hhy : h y = 0 := hh_zero y hyS
    have hdist : b.rOut ≤ dist (h y) 1 := by
      rw [hhy, Real.dist_eq]
      dsimp [b]
      norm_num
    exact hy (b.zero_of_le_dist hdist)
  have htsupp_sub : tsupport (b ∘ h) ⊆ S :=
    hS_comp.isClosed.closure_subset_iff.mpr hsupp_sub
  refine ⟨b ∘ h, b.contDiff.comp hh_cd,
    hS_comp.of_isClosed_subset isClosed_closure htsupp_sub, htsupp_sub.trans hS_sub,
    W, hW_open, hKW, fun y hy ↦ ?_⟩
  apply b.one_of_mem_closedBall
  rw [Metric.mem_closedBall, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (hh_le1 y))]
  have hy' : (1 : ℝ) / 2 < h y := hy
  dsimp [b]
  linarith

private lemma contDiff_cutoff_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {χ v : E → ℝ} {U : Set E} (hU : IsOpen U) (hχ : ContDiff ℝ ∞ χ)
    (hχU : tsupport χ ⊆ U) (hv : ContDiffOn ℝ ∞ v U) :
    ContDiff ℝ ∞ (fun x ↦ χ x * v x) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ U
  · exact ((hχ.contDiffAt).mul (hv.contDiffAt (hU.mem_nhds hx)))
  · have hxn : x ∉ tsupport χ := fun hm ↦ hx (hχU hm)
    have hopen : IsOpen (tsupport χ)ᶜ := isOpen_compl_iff.mpr (isClosed_tsupport (f := χ))
    have hev : (fun y ↦ χ y * v y) =ᶠ[𝓝 x] 0 := by
      filter_upwards [hopen.mem_nhds hxn] with y hy
      rw [image_eq_zero_of_notMem_tsupport hy, zero_mul, Pi.zero_apply]
    exact contDiffAt_const.congr_of_eventuallyEq hev

private lemma eqOn_cutoff_mul {E : Type*}
    {χ v : E → ℝ} {W : Set E} (hW : ∀ x ∈ W, χ x = 1) :
    EqOn (fun x ↦ χ x * v x) v W := by
  intro x hx
  change χ x * v x = v x
  rw [hW x hx, one_mul]

private lemma eqOn_planarFourthOrderOp_of_eqOn (a : Fin 5 → ℝ)
    {W : Set (ℝ × ℝ)} (hW : IsOpen W) {f g : ℝ × ℝ → ℝ} (hfg : EqOn f g W) :
    EqOn (planarFourthOrderOp a f) (planarFourthOrderOp a g) W := by
  have hF : EqOn (partialFst f) (partialFst g) W :=
    fun p hp ↦ partialFst_congrOn hW hp hfg
  have hS : EqOn (partialSnd f) (partialSnd g) W :=
    fun p hp ↦ partialSnd_congrOn hW hp hfg
  have hF2 : EqOn (partialFst (partialFst f)) (partialFst (partialFst g)) W :=
    fun p hp ↦ partialFst_congrOn hW hp hF
  have hFS : EqOn (partialFst (partialSnd f)) (partialFst (partialSnd g)) W :=
    fun p hp ↦ partialFst_congrOn hW hp hS
  have hS2 : EqOn (partialSnd (partialSnd f)) (partialSnd (partialSnd g)) W :=
    fun p hp ↦ partialSnd_congrOn hW hp hS
  have hF3 : EqOn (partialFst (partialFst (partialFst f)))
      (partialFst (partialFst (partialFst g))) W :=
    fun p hp ↦ partialFst_congrOn hW hp hF2
  have hF2S : EqOn (partialFst (partialFst (partialSnd f)))
      (partialFst (partialFst (partialSnd g))) W :=
    fun p hp ↦ partialFst_congrOn hW hp hFS
  have hFS2 : EqOn (partialFst (partialSnd (partialSnd f)))
      (partialFst (partialSnd (partialSnd g))) W :=
    fun p hp ↦ partialFst_congrOn hW hp hS2
  have hS3 : EqOn (partialSnd (partialSnd (partialSnd f)))
      (partialSnd (partialSnd (partialSnd g))) W :=
    fun p hp ↦ partialSnd_congrOn hW hp hS2
  intro p hp
  simp only [planarFourthOrderOp_def]
  rw [partialFst_congrOn hW hp hF3, partialFst_congrOn hW hp hF2S,
    partialFst_congrOn hW hp hFS2, partialFst_congrOn hW hp hS3,
    partialSnd_congrOn hW hp hS3]

/-- Every function in the extended domain belongs to the maximal domain:
$D(\overline{L}) \subseteq D(L_{\max})$. -/
theorem InExtendedFourthOrderDomain.inMaximal {a : Fin 5 → ℝ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2))}
    {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hu : InExtendedFourthOrderDomain a Ω u) :
    InMaximalFourthOrderDomain a Ω u := by
  obtain ⟨hmem, fLp, hfLp⟩ := hu
  have hmΩ : MeasurableSet (Ω : Set (EuclideanSpace ℝ (Fin 2))) := Ω.isOpen.measurableSet
  refine ⟨(fLp : EuclideanSpace ℝ (Fin 2) → ℝ), hmem, Lp.memLp fLp, fun φ ↦ ?_⟩
  let Φ : EuclideanSpace ℝ (Fin 2) → ℝ := fourthOrderTestFun a Ω φ
  have hΦ_mem : MemLp Φ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :=
    memLp_fourthOrderTestFun a Ω φ
  let ΦLp : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) := hΦ_mem.toLp Φ
  let φLp : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :=
    TauCeti.testFunctionLp 2 φ
  let F : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) ×
      Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) → ℝ :=
    fun pair ↦ ⟪pair.1, ΦLp⟫_ℝ - ⟪pair.2, φLp⟫_ℝ
  have hF_cont : Continuous F :=
    (continuous_fst.inner continuous_const).sub (continuous_snd.inner continuous_const)
  have hF_closed : IsClosed (F ⁻¹' {0}) := isClosed_singleton.preimage hF_cont
  have hF_sub : extendedFourthOrderGraph a Ω ⊆ F ⁻¹' {0} := by
    rintro pair ⟨U, v, hU, hΩU, hv_cd, hv_mem, hLv_mem, rfl⟩
    simp only [mem_preimage, mem_singleton_iff, F, sub_eq_zero]
    have hK_sub : tsupport (φ : EuclideanSpace ℝ (Fin 2) → ℝ) ⊆ U :=
      φ.tsupport_subset.trans (subset_closure.trans hΩU)
    obtain ⟨χ, hχ_cd, hχ_supp, hχ_U, W, hW_open, hKW, hW_one⟩ :=
      exists_contDiff_tsupport_subset_eq_one_nhds φ.hasCompactSupport hU hK_sub
    let w : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ χ x * v x
    have hw_cd : ContDiff ℝ ∞ w := contDiff_cutoff_mul hU hχ_cd hχ_U hv_cd
    have hw_supp : HasCompactSupport w := hχ_supp.mul_right
    let wP : ℝ × ℝ → ℝ := fun p ↦ w (fromPlane p)
    let φP : ℝ × ℝ → ℝ := fun p ↦ φ (fromPlane p)
    have hwP_cd : ContDiff ℝ 4 wP := (hw_cd.comp planeCLE.symm.contDiff).of_le (by simp)
    have hwP_supp : HasCompactSupport wP := hw_supp.comp_homeomorph planeCLE.symm.toHomeomorph
    have hφP_cd : ContDiff ℝ 4 φP := (φ.contDiff.comp planeCLE.symm.contDiff).of_le (by simp)
    have hφP_supp : HasCompactSupport φP :=
      φ.hasCompactSupport.comp_homeomorph planeCLE.symm.toHomeomorph
    have hibp := integral_mul_planarFourthOrderOp_eq_integral_planarFourthOrderAdjoint_mul
      a hwP_cd hwP_supp hφP_cd hφP_supp
    rw [planarFourthOrderAdjoint_real] at hibp
    have hinner1 : ⟪hv_mem.toLp v, ΦLp⟫_ℝ = ∫ x in Ω, v x * Φ x ∂volume := by
      rw [L2.inner_def]
      refine setIntegral_congr_ae hmΩ ?_
      filter_upwards [ae_imp_of_ae_restrict hv_mem.coeFn_toLp,
        ae_imp_of_ae_restrict hΦ_mem.coeFn_toLp] with x hvx hΦx hx
      change ΦLp x * (hv_mem.toLp v) x = v x * Φ x
      rw [hvx hx, hΦx hx, mul_comm]
    have hinner2 : ⟪hLv_mem.toLp _, φLp⟫_ℝ =
        ∫ x in Ω, planarFourthOrderOp a (fun p ↦ v (fromPlane p)) (toPlane x) * φ x ∂volume := by
      rw [L2.inner_def]
      refine setIntegral_congr_ae hmΩ ?_
      filter_upwards [ae_imp_of_ae_restrict hLv_mem.coeFn_toLp,
        ae_imp_of_ae_restrict (TauCeti.testFunctionLp_apply_ae (mu := volume) 2 φ)]
        with x hLvx hφx hx
      change φLp x * (hLv_mem.toLp _) x =
        planarFourthOrderOp a (fun p ↦ v (fromPlane p)) (toPlane x) * φ x
      rw [hLvx hx, hφx hx, mul_comm]
    have hW_plane : IsOpen (planeCLE.toHomeomorph.symm ⁻¹' W) :=
      hW_open.preimage planeCLE.symm.continuous
    have h_eqW : EqOn wP (fun p ↦ v (fromPlane p)) (planeCLE.toHomeomorph.symm ⁻¹' W) :=
      fun p hp ↦ eqOn_cutoff_mul hW_one hp
    have h_opW := eqOn_planarFourthOrderOp_of_eqOn a hW_plane h_eqW
    have hLHS :
        ∫ x in Ω, v x * Φ x ∂volume = ∫ p : ℝ × ℝ, wP p * planarFourthOrderOp a φP p := by
      have hset :
          ∫ x in Ω, v x * Φ x ∂volume = ∫ x : EuclideanSpace ℝ (Fin 2), w x * Φ x ∂volume := by
        have hind : (Ω : Set (EuclideanSpace ℝ (Fin 2))).indicator (fun x ↦ v x * Φ x) =
            fun x ↦ w x * Φ x := by
          ext x
          by_cases hxK : x ∈ tsupport (φ : EuclideanSpace ℝ (Fin 2) → ℝ)
          · have hxΩ : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))) := φ.tsupport_subset hxK
            have hxW : x ∈ W := hKW hxK
            simp [hxΩ, w, hW_one x hxW]
          · have hxΦ : x ∉ tsupport Φ :=
              fun hm ↦ hxK (tsupport_fourthOrderTestFun_subset a Ω φ hm)
            simp [image_eq_zero_of_notMem_tsupport hxΦ]
        rw [← integral_indicator hmΩ, hind]
      rw [hset]
      have hcomp := measurePreserving_planeMeasurableEquiv.symm.integral_comp'
        (fun x : EuclideanSpace ℝ (Fin 2) ↦ w x * Φ x)
      simpa [planeMeasurableEquiv_symm_apply, wP, Φ, fourthOrderTestFun, φP] using hcomp.symm
    have hRHS :
        ∫ x in Ω, planarFourthOrderOp a (fun p ↦ v (fromPlane p)) (toPlane x) * φ x ∂volume =
          ∫ p : ℝ × ℝ, planarFourthOrderOp a wP p * φP p := by
      have hset :
          ∫ x in Ω, planarFourthOrderOp a (fun p ↦ v (fromPlane p)) (toPlane x) * φ x ∂volume =
            ∫ x : EuclideanSpace ℝ (Fin 2), planarFourthOrderOp a wP (toPlane x) * φ x ∂volume := by
        have hind : (Ω : Set (EuclideanSpace ℝ (Fin 2))).indicator
            (fun x ↦ planarFourthOrderOp a (fun p ↦ v (fromPlane p)) (toPlane x) * φ x) =
            fun x ↦ planarFourthOrderOp a wP (toPlane x) * φ x := by
          ext x
          by_cases hxK : x ∈ tsupport (φ : EuclideanSpace ℝ (Fin 2) → ℝ)
          · have hxΩ : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))) := φ.tsupport_subset hxK
            have hxW : toPlane x ∈ planeCLE.toHomeomorph.symm ⁻¹' W := by
              change fromPlane (toPlane x) ∈ W
              rw [fromPlane_toPlane]
              exact hKW hxK
            rw [indicator_of_mem hxΩ, h_opW hxW]
          · simp [image_eq_zero_of_notMem_tsupport hxK]
        rw [← integral_indicator hmΩ, hind]
      rw [hset]
      have hcomp := measurePreserving_planeMeasurableEquiv.symm.integral_comp'
        (fun x : EuclideanSpace ℝ (Fin 2) ↦ planarFourthOrderOp a wP (toPlane x) * φ x)
      simpa [planeMeasurableEquiv_symm_apply, wP, φP] using hcomp.symm
    rw [hinner1, hinner2, hLHS, hRHS, hibp]
  have hmem_cl : (hmem.toLp u, fLp) ∈ F ⁻¹' {0} :=
    closure_minimal hF_sub hF_closed hfLp
  simp only [mem_preimage, mem_singleton_iff, F, sub_eq_zero] at hmem_cl
  have hL : ⟪hmem.toLp u, ΦLp⟫_ℝ =
      ∫ x in Ω, u x * planarFourthOrderOp a (fun p ↦ φ (fromPlane p)) (toPlane x) ∂volume := by
    rw [L2.inner_def]
    refine setIntegral_congr_ae hmΩ ?_
    filter_upwards [ae_imp_of_ae_restrict hmem.coeFn_toLp,
      ae_imp_of_ae_restrict hΦ_mem.coeFn_toLp] with x hux hΦx hx
    change ΦLp x * (hmem.toLp u) x =
      u x * planarFourthOrderOp a (fun p ↦ φ (fromPlane p)) (toPlane x)
    rw [hux hx, hΦx hx, mul_comm]
    rfl
  have hR : ⟪fLp, φLp⟫_ℝ = ∫ x in Ω, fLp x * φ x ∂volume := by
    rw [L2.inner_def]
    refine setIntegral_congr_ae hmΩ ?_
    filter_upwards [ae_imp_of_ae_restrict (TauCeti.testFunctionLp_apply_ae (mu := volume) 2 φ)]
      with x hφx hx
    change φLp x * fLp x = fLp x * φ x
    rw [hφx hx, mul_comm]
  rw [← hL, ← hR, hmem_cl]

/-- Any function smooth on an open neighborhood of $\overline{\Omega}$ with $v, L v \in L^2(\Omega)$
belongs to `HyperbolicTrace.InExtendedFourthOrderDomain`. -/
theorem inExtendedFourthOrderDomain_of_contDiffOn {a : Fin 5 → ℝ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2))}
    {U : Set (EuclideanSpace ℝ (Fin 2))} {v : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hU : IsOpen U) (hΩU : closure (Ω : Set (EuclideanSpace ℝ (Fin 2))) ⊆ U)
    (hv_cd : ContDiffOn ℝ ∞ v U)
    (hv_mem : MemLp v 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))))
    (hLv_mem : MemLp (fun x ↦ planarFourthOrderOp a (fun p ↦ v (fromPlane p)) (toPlane x))
      2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))))) :
    InExtendedFourthOrderDomain a Ω v :=
  ⟨hv_mem, hLv_mem.toLp _, subset_closure ⟨U, v, hU, hΩU, hv_cd, hv_mem, hLv_mem, rfl⟩⟩

/-- Regularity (weak = strong extension identity $D(L_{\max}) = D(\overline{L})$) of
`HyperbolicTrace.planarFourthOrderOp a` on `Ω`. -/
def IsRegularFourthOrderOperator (a : Fin 5 → ℝ)
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ∀ u : EuclideanSpace ℝ (Fin 2) → ℝ,
    InMaximalFourthOrderDomain a Ω u → InExtendedFourthOrderDomain a Ω u

/-- Definitional unfolding of `HyperbolicTrace.IsRegularFourthOrderOperator`. -/
theorem isRegularFourthOrderOperator_def (a : Fin 5 → ℝ)
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2))) :
    IsRegularFourthOrderOperator a Ω ↔
      ∀ u : EuclideanSpace ℝ (Fin 2) → ℝ,
        InMaximalFourthOrderDomain a Ω u → InExtendedFourthOrderDomain a Ω u :=
  Iff.rfl

/-- Characterization of `HyperbolicTrace.IsRegularFourthOrderOperator` as domain equality
$D(\overline{L}) = D(L_{\max})$. -/
theorem isRegularFourthOrderOperator_iff (a : Fin 5 → ℝ)
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2))) :
    IsRegularFourthOrderOperator a Ω ↔
      ∀ u : EuclideanSpace ℝ (Fin 2) → ℝ,
        InExtendedFourthOrderDomain a Ω u ↔ InMaximalFourthOrderDomain a Ω u :=
  ⟨fun h u ↦ ⟨InExtendedFourthOrderDomain.inMaximal, h u⟩, fun h u hu ↦ (h u).mpr hu⟩

/-- Weak boundary-value formulation on an open domain $\Omega \subseteq \mathbb{R}^2 \setminus
(\mathbb{R} \times \{0\})$ meeting $\Gamma_0 = [a_0, b_0] \times \{0\}$:
$u \in L^2(\Omega)$ satisfies $L u = f \in L^2(\Omega)$ with natural boundary $L$-traces
$\Phi_0, \Phi_1, \Phi_2, \Phi_3 \in L^2(a_0, b_0)$ on $\Gamma_0$ if
$$\int_\Omega f v \, dx - \int_\Omega u \, L^+ v \, dx
  = \sum_{k=0}^3 \int_{a_0}^{b_0} \Phi_{3-k}(y) \, (-\partial_2)^k v(y, 0) \, dy$$
for every $v \in C^4(\mathbb{R}^2)$ whose support is compact in $\mathbb{R}^2$ and disjoint from
$\partial\Omega \setminus ([a_0, b_0] \times \{0\})$. -/
def IsWeakFourthOrderBoundarySolution (a : Fin 5 → ℝ)
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2)))
    (a₀ b₀ : ℝ) (u f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (Φ : Fin 4 → ℝ → ℝ) : Prop :=
  MemLp u 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) ∧
    MemLp f 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) ∧
    (∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))), x 1 ≠ 0) ∧
    (∀ p : Fin 4, MemLp (Φ p) 2 (volume.restrict (Ioo a₀ b₀))) ∧
    ∀ v : ℝ × ℝ → ℝ, ContDiff ℝ 4 v → HasCompactSupport v →
      (∀ p ∈ tsupport v, p ∈ frontier (toPlane '' (Ω : Set (EuclideanSpace ℝ (Fin 2)))) →
        p.2 = 0 ∧ p.1 ∈ Icc a₀ b₀) →
      (∫ x in Ω, f x * v (toPlane x)) -
          ∫ x in Ω, u x * planarFourthOrderAdjoint a v (toPlane x) =
        ∑ k : Fin 4, ∫ y in a₀..b₀,
          Φ ⟨3 - k.1, by omega⟩ y * ((-1 : ℝ) ^ k.1 * iteratedPartialSnd k.1 v (y, 0))

/-- Definitional unfolding of `HyperbolicTrace.IsWeakFourthOrderBoundarySolution`. -/
theorem isWeakFourthOrderBoundarySolution_def (a : Fin 5 → ℝ)
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2)))
    (a₀ b₀ : ℝ) (u f : EuclideanSpace ℝ (Fin 2) → ℝ) (Φ : Fin 4 → ℝ → ℝ) :
    IsWeakFourthOrderBoundarySolution a Ω a₀ b₀ u f Φ ↔
      MemLp u 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) ∧
        MemLp f 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) ∧
        (∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))), x 1 ≠ 0) ∧
        (∀ p : Fin 4, MemLp (Φ p) 2 (volume.restrict (Ioo a₀ b₀))) ∧
        ∀ v : ℝ × ℝ → ℝ, ContDiff ℝ 4 v → HasCompactSupport v →
          (∀ p ∈ tsupport v, p ∈ frontier (toPlane '' (Ω : Set (EuclideanSpace ℝ (Fin 2)))) →
            p.2 = 0 ∧ p.1 ∈ Icc a₀ b₀) →
          (∫ x in Ω, f x * v (toPlane x)) -
              ∫ x in Ω, u x * planarFourthOrderAdjoint a v (toPlane x) =
            ∑ k : Fin 4, ∫ y in a₀..b₀,
              Φ ⟨3 - k.1, by omega⟩ y * ((-1 : ℝ) ^ k.1 * iteratedPartialSnd k.1 v (y, 0)) :=
  Iff.rfl

private lemma iteratedPartialSnd_eq_zero_of_notMem_tsupport {v : ℝ × ℝ → ℝ} :
    ∀ (k : ℕ) (p : ℝ × ℝ), p ∉ tsupport v → iteratedPartialSnd k v p = 0
  | 0, p, hp => image_eq_zero_of_notMem_tsupport hp
  | k + 1, p, hp => by
    have hopen : IsOpen (tsupport v)ᶜ := isOpen_compl_iff.mpr (isClosed_tsupport (f := v))
    have hnhds : {z : ℝ | (p.1, z) ∈ (tsupport v)ᶜ} ∈ 𝓝 p.2 :=
      (hopen.preimage (continuous_const.prodMk continuous_id)).mem_nhds hp
    have hev : (fun z : ℝ ↦ iteratedPartialSnd k v (p.1, z)) =ᶠ[𝓝 p.2] 0 :=
      eventually_of_mem hnhds fun z hz ↦
        iteratedPartialSnd_eq_zero_of_notMem_tsupport k (p.1, z) hz
    have hd := hev.deriv_eq
    change deriv (fun z : ℝ ↦ iteratedPartialSnd k v (p.1, z)) p.2 = 0
    rw [hd]
    exact deriv_const p.2 (0 : ℝ)

/-- Every weak boundary solution in `HyperbolicTrace.IsWeakFourthOrderBoundarySolution` belongs to
the maximal domain `HyperbolicTrace.InMaximalFourthOrderDomain` with $L u = f$. -/
theorem IsWeakFourthOrderBoundarySolution.hasWeakFourthOrderOp {a : Fin 5 → ℝ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2))}
    {a₀ b₀ : ℝ} {u f : EuclideanSpace ℝ (Fin 2) → ℝ} {Φ : Fin 4 → ℝ → ℝ}
    (h : IsWeakFourthOrderBoundarySolution a Ω a₀ b₀ u f Φ) :
    HasWeakFourthOrderOp a Ω u f := by
  refine ⟨h.1, h.2.1, fun φ ↦ ?_⟩
  let v : ℝ × ℝ → ℝ := fun p ↦ φ (fromPlane p)
  have hv_cd : ContDiff ℝ 4 v := (φ.contDiff.comp planeCLE.symm.contDiff).of_le (by simp)
  have hv_supp : HasCompactSupport v :=
    φ.hasCompactSupport.comp_homeomorph planeCLE.symm.toHomeomorph
  have hts : tsupport v =
      planeCLE.symm.toHomeomorph ⁻¹' tsupport (φ : EuclideanSpace ℝ (Fin 2) → ℝ) :=
    tsupport_homeomorph_comp planeCLE.symm.toHomeomorph (φ : EuclideanSpace ℝ (Fin 2) → ℝ)
  have hOpen : IsOpen (toPlane '' (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :=
    planeCLE.toHomeomorph.isOpenMap _ Ω.isOpen
  have hv_disj : ∀ p ∈ tsupport v,
      p ∈ frontier (toPlane '' (Ω : Set (EuclideanSpace ℝ (Fin 2)))) →
      p.2 = 0 ∧ p.1 ∈ Icc a₀ b₀ := by
    intro p hp hfr
    rw [hts] at hp
    have hpΩ : p ∈ toPlane '' (Ω : Set (EuclideanSpace ℝ (Fin 2))) :=
      ⟨fromPlane p, φ.tsupport_subset hp, rfl⟩
    have hp_int : p ∈ interior (toPlane '' (Ω : Set (EuclideanSpace ℝ (Fin 2)))) := by
      rw [hOpen.interior_eq]
      exact hpΩ
    exact False.elim (hfr.2 hp_int)
  have hweak := h.2.2.2.2 v hv_cd hv_supp hv_disj
  have hv_zero_line : ∀ (k : ℕ) (y : ℝ), iteratedPartialSnd k v (y, 0) = 0 := by
    intro k y
    refine iteratedPartialSnd_eq_zero_of_notMem_tsupport k (y, 0) fun hm ↦ ?_
    rw [hts] at hm
    exact h.2.2.1 (fromPlane (y, 0)) (φ.tsupport_subset hm) rfl
  have hrhs0 : (∑ k : Fin 4, ∫ y in a₀..b₀,
      Φ ⟨3 - k.1, by omega⟩ y * ((-1 : ℝ) ^ k.1 * iteratedPartialSnd k.1 v (y, 0))) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by simp [hv_zero_line k.1]
  have hweak' := sub_eq_zero.mp (hweak.trans hrhs0)
  have hcongr : ∫ x in Ω,
      u x * planarFourthOrderOp a (fun p ↦ φ (fromPlane p)) (toPlane x) ∂volume =
      ∫ x in Ω, u x * planarFourthOrderAdjoint a v (toPlane x) ∂volume := by
    refine setIntegral_congr_fun Ω.isOpen.measurableSet fun x _ ↦ ?_
    dsimp [v]
    rw [planarFourthOrderAdjoint_real]
  rw [hcongr, ← hweak']
  refine setIntegral_congr_fun Ω.isOpen.measurableSet fun x _ ↦ ?_
  dsimp [v]
  congr 2
  ext i
  fin_cases i <;> rfl


end OperatorDomains

end HyperbolicTrace
