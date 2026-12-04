/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.AbelianVariety.ComplexTorus.Basic
public import PaperLib.AlgebraicGeometry.AbelianVariety.ComplexTorus.PeriodMatrix
public import PaperLib.Geometry.Kahler.KodairaHyperkahlerInterop.KodairaHyperkahlerBridge
public import PaperLib.Geometry.Kahler.KodairaHyperkahlerInterop.ParaKahlerBridge
public import PaperLib.Geometry.SymplecticFloer.ArnoldCorollaries
public import TauCeti.Geometry.Manifold.DifferentialForm.MapCoeff

import PaperLib.Geometry.Manifold.HolomorphicForms.CoordForms
import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import TauCeti.Geometry.Manifold.DeRham.ComplexCoefficients
import TauCeti.Geometry.Manifold.DeRham.SimplyConnected
import TauCeti.Geometry.Manifold.DeRham.Torus
import TauCeti.Geometry.Manifold.DifferentialForm.Dolbeault.Complex
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Path
import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Submersion
import TauCeti.Geometry.Manifold.Distribution.Diffeomorph
import TauCeti.Geometry.Manifold.Foliation.Basic
import TauCeti.Geometry.Manifold.Instances.AddCircle
import TauCeti.Geometry.Manifold.Instances.AddCircle.Torus
import TauCeti.Geometry.Manifold.IsManifold.Pi
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Pi
import TauCeti.Geometry.Manifold.Submersion.Split
import TauCeti.Geometry.Manifold.VectorBundle.Hom
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import TauCeti.Geometry.Symplectic.Lagrangian.Basic
import TauCeti.Geometry.Symplectic.Manifold.Nijenhuis
import TauCeti.Geometry.Symplectic.Manifold.TwoForm
import TauCeti.Geometry.Symplectic.StandardCompatible

/-!
# Symplectic Tori, Quaternionic Twistor Forms, and Holomorphic Symplectic Complex Tori

Under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), this module constructs
canonical para-Kähler, hyperhermitian, and holomorphic symplectic structures on tori and
quaternionic Euclidean spaces:

1. **Real symplectic `2n`-torus (`torusNSplitComplex`, `torusNParaKahlerMetric`)**: equips
   `(TauCeti.torusN n, TauCeti.torusSymplecticFormN n)` with a constant integrable split-complex
   structure and a para-Kähler neutral signature-`(n, n)` metric for every `n : ℕ`, and proves
   `¬ SimplyConnectedSpace (TauCeti.torusN n)` for every `n ≥ 1`.
2. **Hyperhermitian twistor forms and quaternionic spaces (`PiLp 2 (fun _ : ι ↦ ℍ)`)**: identifies
   `twistorAlmostComplex` on the three coordinate axes `twistorAxis 0, 1, 2` with `(I, J, K)`,
   establishes symplecticity, compatibility, and complex symplectic form components along the
   twistor two-sphere for any finite-dimensional hyperhermitian space, and specializes to
   `TauCeti.leftQuatHypercomplex ι` for any finite index type `ι`.
3. **Complex tori and the standard compact complex `2`-torus (`stdComplexTwoTorus`)**: proves that
   no positive-dimensional complex torus is simply connected and hence no complex torus satisfies
   `ComplexManifold.IsCompactHyperkahler`, while equipping `stdComplexTwoTorus = ℂ² / (ℤ² + i ℤ²)`
   with the descended holomorphic symplectic form `dz₀ ∧ dz₁`, real and imaginary symplectic forms,
   explicit bi-Lagrangian foliations for `Re(dz₀ ∧ dz₁)`, and a neutral signature-`(2, 2)`
   para-Kähler metric.

## Main definitions

* `PaperLib.Geometry.Kahler.KodairaHyperkahlerInterop.torusNSplitComplex`
* `PaperLib.Geometry.Kahler.KodairaHyperkahlerInterop.torusNParaKahlerMetric`
* `PaperLib.Geometry.Kahler.KodairaHyperkahlerInterop.stdComplexTwoTorusPeriodMatrix`
* `PaperLib.Geometry.Kahler.KodairaHyperkahlerInterop.stdComplexTwoTorus`
* `PaperLib.Geometry.Kahler.KodairaHyperkahlerInterop.stdComplexTwoTorusHolomorphicTwoForm`
* `PaperLib.Geometry.Kahler.KodairaHyperkahlerInterop.stdComplexTwoTorusLagFoliation₁`
* `PaperLib.Geometry.Kahler.KodairaHyperkahlerInterop.stdComplexTwoTorusLagFoliation₂`
* `PaperLib.Geometry.Kahler.KodairaHyperkahlerInterop.stdComplexTwoTorusParaKahlerMetric`

## Main results

* `PaperLib.Geometry.Kahler.KodairaHyperkahlerInterop.isParaKahler_torusN`
* `PaperLib.Geometry.Kahler.KodairaHyperkahlerInterop.isParaKahlerMetric_torusN`
* `PaperLib.Geometry.Kahler.KodairaHyperkahlerInterop.signature_torusNParaKahlerMetric`
* `PaperLib.Geometry.Kahler.KodairaHyperkahlerInterop.not_simplyConnectedSpace_torusN`
* `PaperLib.Geometry.Kahler.KodairaHyperkahlerInterop.compatible_twistorSymplecticForm_constSmooth`
* `PaperLib.Geometry.Kahler.KodairaHyperkahlerInterop.finrank_piLp_quaternion`
* `PaperLib.Geometry.Kahler.KodairaHyperkahlerInterop.not_simplyConnectedSpace_complexTorus`
* `PaperLib.Geometry.Kahler.KodairaHyperkahlerInterop.not_isCompactHyperkahler_complexTorus`
* `PaperLib.Geometry.Kahler.KodairaHyperkahlerInterop.stdComplexTwoTorusPeriodMatrix_apply`
* `PaperLib.Geometry.Kahler.KodairaHyperkahlerInterop.hasPeriodMatrix_stdComplexTwoTorus`
* `PaperLib.Geometry.Kahler.KodairaHyperkahlerInterop.stdComplexTwoTorusHolomorphicTwoForm_eval₂`
* `PaperLib.Geometry.Kahler.KodairaHyperkahlerInterop.isHolomorphicSymplectic_stdComplexTwoTorus`
* `PaperLib.Geometry.Kahler.KodairaHyperkahlerInterop.isSymplectic_re_im_stdComplexTwoTorus`
* `PaperLib.Geometry.Kahler.KodairaHyperkahlerInterop.isBiLagrangian_stdComplexTwoTorus_re`
* `PaperLib.Geometry.Kahler.KodairaHyperkahlerInterop.isParaKahlerMetric_stdComplexTwoTorus`
* `PaperLib.Geometry.Kahler.KodairaHyperkahlerInterop.signature_stdComplexTwoTorusParaKahlerMetric`
* `PaperLib.Geometry.Kahler.KodairaHyperkahlerInterop.not_isCompactHyperkahler_stdComplexTwoTorus`

## References

* A. Beauville, *Variétés Kähleriennes dont la première classe de Chern est nulle*, J. Differential
  Geom. 18 (1983), no. 4, 755–782.
* E. Calabi, *Métriques kählériennes et fibrés holomorphes*, Ann. Sci. École Norm. Sup. (4) 12
  (1979), no. 2, 269–294.
* V. Cruceanu, P. Fortuny, P. M. Gadea, *A survey on paracomplex geometry*, Rocky Mountain J. Math.
  26 (1996), no. 1, 83–115.
* D. Huybrechts, *Complex Geometry: An Introduction*, Universitext, Springer-Verlag, Berlin, 2005.
* D. McDuff, D. Salamon, *Introduction to Symplectic Topology*, 3rd ed., Oxford University Press,
  2017.
-/

noncomputable section

open AlgebraicTopology Bundle FiberBundle Filter Function Module Set TauCeti
open TauCeti.Manifold TauCeti.SmoothAlmostComplexStructure
open Geometry.FloerKodairaKahlerInterop
open scoped ContDiff Manifold InnerProductSpace Quaternion Topology TauCeti.ComplexManifold

namespace PaperLib.Geometry.Kahler.KodairaHyperkahlerInterop

/-! ### 1. Real symplectic `2n`-torus `(TauCeti.torusN n, TauCeti.torusSymplecticFormN n)` -/

section SymplecticTorusN

local instance instFactZeroLtOneTorusN : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private def torusNSplitEndo (n : ℕ) : (Fin (2 * n) → ℝ) →L[ℝ] (Fin (2 * n) → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun v := fun j ↦ if j.1 % 2 = 0 then v j else -v j
      map_add' u w := by ext j; by_cases hj : j.1 % 2 = 0 <;> simp [hj]; ring
      map_smul' c v := by ext j; by_cases hj : j.1 % 2 = 0 <;> simp [hj] }

private theorem torusNSplitEndo_apply (n : ℕ) (v : Fin (2 * n) → ℝ) (j : Fin (2 * n)) :
    torusNSplitEndo n v j = if j.1 % 2 = 0 then v j else -v j := rfl

private theorem torusNSplitEndo_comp_self (n : ℕ) (v : Fin (2 * n) → ℝ) :
    torusNSplitEndo n (torusNSplitEndo n v) = v := by
  ext j; simp only [torusNSplitEndo_apply]; split_ifs <;> simp

private theorem torusN_trivializationAt_symm_eq (n : ℕ) (x₀ : TauCeti.torusN n)
    {y : TauCeti.torusN n}
    (hy : y ∈ (trivializationAt (Fin (2 * n) → ℝ)
      (TangentSpace (ModelWithCorners.pi fun _ : Fin (2 * n) ↦ 𝓘(ℝ))) x₀).baseSet)
    (w : Fin (2 * n) → ℝ) :
    (trivializationAt (Fin (2 * n) → ℝ)
      (TangentSpace (ModelWithCorners.pi fun _ : Fin (2 * n) ↦ 𝓘(ℝ))) x₀).symm y w = w := by
  let I2n := ModelWithCorners.pi fun _ : Fin (2 * n) ↦ 𝓘(ℝ)
  have hy_chart : y ∈ (chartAt (ModelPi fun _ : Fin (2 * n) ↦ ℝ) x₀).source := by
    simpa only [TangentBundle.trivializationAt_baseSet] using hy
  have hy_ext : y ∈ (extChartAt I2n x₀).source := by
    simpa only [extChartAt_source] using hy_chart
  have hmd := mdifferentiableAt_extChartAt (I := I2n) hy_chart
  have hcoord : ∀ i : Fin (2 * n),
      (ContinuousLinearMap.proj (R := ℝ) i).comp
        (mfderiv I2n 𝓘(ℝ, Fin (2 * n) → ℝ) (extChartAt I2n x₀) y) =
        ContinuousLinearMap.proj (R := ℝ) i := by
    intro i
    have hyi : y i ∈ (chartAt ℝ (x₀ i)).source := by
      have h' := hy_ext; rw [TauCeti.extChartAt_pi] at h'
      have hi : y i ∈ (extChartAt 𝓘(ℝ) (x₀ i)).source := h' i trivial
      rwa [extChartAt_source] at hi
    have hc : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ) 1 (chartAt ℝ (x₀ i)) (y i) :=
      (contMDiffOn_of_mem_maximalAtlas (AddCircle.mem_maximalAtlas_of_coe_apply (n := 1)
        (fun _ hz ↦ AddCircle.coe_apply_of_mem_atlas (chart_mem_atlas ℝ _) hz))).contMDiffAt
        ((chartAt ℝ (x₀ i)).open_source.mem_nhds hyi)
    have hdc := (hc.mdifferentiableAt one_ne_zero).hasMFDerivAt
    rw [AddCircle.mfderiv_of_coe_apply
      (fun _ hz ↦ AddCircle.coe_apply_of_mem_atlas (chart_mem_atlas ℝ _) hz) hyi] at hdc
    have h1 : HasMFDerivAt I2n 𝓘(ℝ) (fun z : TauCeti.torusN n ↦ (extChartAt I2n x₀ z) i) y
        (ContinuousLinearMap.proj (R := ℝ) i) := by
      have hcomp := hdc.comp y (TauCeti.hasMFDerivAt_apply (I := fun _ : Fin (2 * n) ↦ 𝓘(ℝ)) i y)
      have hcomp' : HasMFDerivAt I2n 𝓘(ℝ) (chartAt ℝ (x₀ i) ∘ fun x ↦ x i) y
          (ContinuousLinearMap.proj (R := ℝ) i) := by
        change HasMFDerivAt I2n 𝓘(ℝ) (chartAt ℝ (x₀ i) ∘ fun x ↦ x i) y
          ((ContinuousLinearMap.id ℝ ℝ).comp (ContinuousLinearMap.proj (R := ℝ) i))
        exact hcomp
      exact hcomp'.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ by
        simp only [Function.comp_apply, I2n, TauCeti.extChartAt_pi_apply]; rfl)
    have h2 : HasMFDerivAt I2n 𝓘(ℝ) (fun z : TauCeti.torusN n ↦ (extChartAt I2n x₀ z) i) y
        ((ContinuousLinearMap.proj (R := ℝ) i).comp
          (mfderiv I2n 𝓘(ℝ, Fin (2 * n) → ℝ) (extChartAt I2n x₀) y)) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (2 * n) ↦ ℝ)
        i).hasFDerivAt.hasMFDerivAt.comp y hmd.hasMFDerivAt
    exact h2.mfderiv.symm.trans h1.mfderiv
  have hmf_ext : mfderiv I2n 𝓘(ℝ, Fin (2 * n) → ℝ) (extChartAt I2n x₀) y =
      ContinuousLinearMap.id ℝ (Fin (2 * n) → ℝ) := by
    ext v; funext i; exact congrArg (fun L : (Fin (2 * n) → ℝ) →L[ℝ] ℝ ↦ L v) (hcoord i)
  have hinv := TauCeti.Manifold.inverse_mfderiv_extChartAt x₀ hy_ext
  have hid : (mfderiv I2n 𝓘(ℝ, Fin (2 * n) → ℝ) (extChartAt I2n x₀) y).inverse =
      (ContinuousLinearMap.id ℝ (Fin (2 * n) → ℝ) :
        TangentSpace 𝓘(ℝ, Fin (2 * n) → ℝ) (extChartAt I2n x₀ y) →L[ℝ] TangentSpace I2n y) := by
    rw [show mfderiv I2n 𝓘(ℝ, Fin (2 * n) → ℝ) (extChartAt I2n x₀) y =
        (ContinuousLinearMap.id ℝ (Fin (2 * n) → ℝ) :
          TangentSpace I2n y →L[ℝ]
            TangentSpace 𝓘(ℝ, Fin (2 * n) → ℝ) (extChartAt I2n x₀ y)) from hmf_ext]
    exact ContinuousLinearMap.inverse_id
  rw [hid] at hinv
  have hsymm := congrArg (fun f : (Fin (2 * n) → ℝ) →L[ℝ] TangentSpace I2n y ↦ f w) hinv
  rw [← (trivializationAt (Fin (2 * n) → ℝ) (TangentSpace I2n) x₀).symmL_apply (R := ℝ) hy]
  exact hsymm.symm

private theorem torusNSplitEndo_contMDiff (n : ℕ) :
    ContMDiff (ModelWithCorners.pi fun _ : Fin (2 * n) ↦ 𝓘(ℝ))
      ((ModelWithCorners.pi fun _ : Fin (2 * n) ↦ 𝓘(ℝ)).prod
        𝓘(ℝ, (Fin (2 * n) → ℝ) →L[ℝ] (Fin (2 * n) → ℝ))) ∞
      (fun x : TauCeti.torusN n ↦
        TotalSpace.mk' ((Fin (2 * n) → ℝ) →L[ℝ] (Fin (2 * n) → ℝ))
          (E := fun y : TauCeti.torusN n ↦
            TangentSpace (ModelWithCorners.pi fun _ : Fin (2 * n) ↦ 𝓘(ℝ)) y →L[ℝ]
              TangentSpace (ModelWithCorners.pi fun _ : Fin (2 * n) ↦ 𝓘(ℝ)) y)
          x (torusNSplitEndo n)) := by
  let I2n := ModelWithCorners.pi fun _ : Fin (2 * n) ↦ 𝓘(ℝ)
  refine TauCeti.contMDiff_hom_bundle_of_inCoordinates_eq_const
    (V := TangentSpace I2n) (W := TangentSpace I2n)
    (c := fun _ ↦ torusNSplitEndo n) fun a x hx _ ↦ ?_
  set e := trivializationAt (Fin (2 * n) → ℝ) (TangentSpace I2n) a
  have hx' : x ∈ e.baseSet := hx
  rw [ContinuousLinearMap.inCoordinates_eq
    (ϕ := (torusNSplitEndo n : TangentSpace I2n x →L[ℝ] TangentSpace I2n x)) hx' hx']
  ext v j
  dsimp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
  have hsymm : (e.continuousLinearEquivAt ℝ x hx').symm v = v := by
    rw [e.continuousLinearEquivAt_symm_apply ℝ x hx']
    exact torusN_trivializationAt_symm_eq n a hx' v
  have hsymm2 : (e.continuousLinearEquivAt ℝ x hx').symm (torusNSplitEndo n v) =
      torusNSplitEndo n v := by
    rw [e.continuousLinearEquivAt_symm_apply ℝ x hx']
    exact torusN_trivializationAt_symm_eq n a hx' _
  have hstep : (e.continuousLinearEquivAt ℝ x hx')
      (torusNSplitEndo n ((e.continuousLinearEquivAt ℝ x hx').symm v)) =
      torusNSplitEndo n v := by
    rw [hsymm]
    exact (congrArg (e.continuousLinearEquivAt ℝ x hx') hsymm2.symm).trans
      ((e.continuousLinearEquivAt ℝ x hx').apply_symm_apply _)
  exact congrArg (fun f : Fin (2 * n) → ℝ ↦ f j) hstep

private theorem isLocalDiffeomorph_torusN_coe (n : ℕ) :
    IsLocalDiffeomorph 𝓘(ℝ, Fin (2 * n) → ℝ)
      (ModelWithCorners.pi fun _ : Fin (2 * n) ↦ 𝓘(ℝ)) ∞
      (fun (v : Fin (2 * n) → ℝ) (i : Fin (2 * n)) ↦ (v i : AddCircle (1 : ℝ))) := by
  intro p
  let hcoe : ∀ i : Fin (2 * n),
      IsLocalDiffeomorphAt 𝓘(ℝ) 𝓘(ℝ) ∞ ((↑) : ℝ → AddCircle (1 : ℝ)) (p i) :=
    fun i ↦ AddCircle.isLocalDiffeomorph_coe (1 : ℝ) ∞ (p i)
  let Φ : Fin (2 * n) → PartialDiffeomorph 𝓘(ℝ) 𝓘(ℝ) ℝ (AddCircle (1 : ℝ)) ∞ :=
    fun i ↦ (hcoe i).localInverse.symm
  let Ψ : PartialDiffeomorph 𝓘(ℝ, Fin (2 * n) → ℝ)
      (ModelWithCorners.pi fun _ : Fin (2 * n) ↦ 𝓘(ℝ))
      (Fin (2 * n) → ℝ) (TauCeti.torusN n) ∞ :=
    { toPartialEquiv := PartialEquiv.pi fun i ↦ (Φ i).toPartialEquiv
      open_source := isOpen_set_pi Set.finite_univ fun i _ ↦ (Φ i).open_source
      open_target := isOpen_set_pi Set.finite_univ fun i _ ↦ (Φ i).open_target
      contMDiffOn_toFun := fun v hv ↦ contMDiffWithinAt_pi_iff.2 fun i ↦
        ((Φ i).contMDiffOn _ (hv i trivial)).comp v
          (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (2 * n) ↦ ℝ) i).contMDiff
            v).contMDiffWithinAt)
          fun w hw ↦ hw i trivial
      contMDiffOn_invFun := fun y hy ↦ contMDiffWithinAt_pi_module_iff.2 fun i ↦
        ((Φ i).symm.contMDiffOn _ (hy i trivial)).comp y
          (contMDiffWithinAt_apply (Ii := fun _ : Fin (2 * n) ↦ 𝓘(ℝ))
            (Mi := fun _ : Fin (2 * n) ↦ AddCircle (1 : ℝ)) (i := i))
          fun z hz ↦ hz i trivial }
  refine TauCeti.isLocalDiffeomorphAt_of_eqOn (Φ := Ψ)
    (fun i _ ↦ (hcoe i).localInverse_mem_target) fun v hv ↦ funext fun i ↦ ?_
  have hy := (Φ i).map_source (hv i trivial)
  have hrv := (hcoe i).localInverse_right_inv hy
  have hlv : (hcoe i).localInverse (Φ i (v i)) = v i := (Φ i).left_inv (hv i trivial)
  rw [hlv] at hrv
  exact hrv

/-- Constant split-complex structure acting by `+1` on even coordinates and `-1` on odd coordinates
on the `2n`-torus `TauCeti.torusN n`. -/
public def torusNSplitComplex (n : ℕ) :
    SymplecticGeometry.SmoothSplitComplexStructure
      (ModelWithCorners.pi fun _ : Fin (2 * n) ↦ 𝓘(ℝ)) (TauCeti.torusN n) where
  toEndomorphism := ⟨fun _ ↦ torusNSplitEndo n, torusNSplitEndo_contMDiff n⟩
  square_eq_one _ := ContinuousLinearMap.ext (torusNSplitEndo_comp_self n)

/-- Evaluating `torusNSplitComplex n` on a tangent vector `v : Fin (2 * n) → ℝ`. -/
@[simp, grind =]
public theorem torusNSplitComplex_apply (n : ℕ) (x : TauCeti.torusN n)
    (v : Fin (2 * n) → ℝ) (j : Fin (2 * n)) :
    torusNSplitComplex n x v j = if j.1 % 2 = 0 then v j else -v j := by rfl

private theorem isInvolutive_torusNSplitComplex_distributions (n : ℕ) :
    IsInvolutiveDistribution (ModelWithCorners.pi fun _ : Fin (2 * n) ↦ 𝓘(ℝ))
        (torusNSplitComplex n).plusDistribution ∧
      IsInvolutiveDistribution (ModelWithCorners.pi fun _ : Fin (2 * n) ↦ 𝓘(ℝ))
        (torusNSplitComplex n).minusDistribution := by
  let q : (Fin (2 * n) → ℝ) → TauCeti.torusN n := fun v i ↦ (v i : AddCircle (1 : ℝ))
  have hsurj : Surjective q := fun x ↦
    ⟨fun i ↦ (QuotientAddGroup.mk_surjective (x i)).choose,
      funext fun i ↦ (QuotientAddGroup.mk_surjective (x i)).choose_spec⟩
  have hconst_inv (S : Submodule ℝ (Fin (2 * n) → ℝ))
      (D : Π x : TauCeti.torusN n,
        Submodule ℝ (TangentSpace (ModelWithCorners.pi fun _ : Fin (2 * n) ↦ 𝓘(ℝ)) x))
      (hDS : ∀ x, D x = S) :
      IsInvolutiveDistribution (ModelWithCorners.pi fun _ : Fin (2 * n) ↦ 𝓘(ℝ)) D := by
    have hS : IsInvolutiveDistribution 𝓘(ℝ, Fin (2 * n) → ℝ) (fun _ : Fin (2 * n) → ℝ ↦ S) := by
      have heq : (Foliation.ofSubmodule S (n := ∞) (by simp)).distribution = fun _ ↦ S :=
        funext fun z ↦ Foliation.ofSubmodule_distribution S (by simp) z
      rw [← heq]; exact (Foliation.ofSubmodule S (n := ∞) (by simp)).isInvolutiveDistribution
    rw [isInvolutiveDistribution_iff]
    intro U hU V W hV hW hVD hWD x hx
    obtain ⟨p, rfl⟩ := hsurj x
    let hloc := isLocalDiffeomorph_torusN_coe n p
    let Φ : PartialDiffeomorph 𝓘(ℝ, Fin (2 * n) → ℝ)
        (ModelWithCorners.pi fun _ : Fin (2 * n) ↦ 𝓘(ℝ))
        (Fin (2 * n) → ℝ) (TauCeti.torusN n) ∞ :=
      hloc.localInverse.symm
    have hpΦ : p ∈ Φ.source := hloc.localInverse_mem_target
    have hΦeq : EqOn Φ q Φ.source := fun z hz ↦ by
      have hrinv := hloc.localInverse_right_inv (hloc.localInverse.map_target hz)
      rwa [hloc.localInverse.right_inv hz, eq_comm] at hrinv
    have hOn := Φ.isInvolutiveDistributionOn (D' := D)
      (hS.isInvolutiveDistributionOn Φ.source) (by simp)
      fun z hz v ↦ by
        have hqeq : Φ =ᶠ[𝓝 z] q := by
          filter_upwards [Φ.open_source.mem_nhds hz] with w hw; exact hΦeq hw
        rw [hqeq.mfderiv_eq, hΦeq hz, AddCircle.mfderiv_coe_pi, hDS (q z)]
        rfl
    exact hOn.mlieBracket_mem (hU.inter Φ.open_target) Set.inter_subset_right
      (hV.mono Set.inter_subset_left) (hW.mono Set.inter_subset_left)
      (fun y hy ↦ hVD y hy.1) (fun y hy ↦ hWD y hy.1) ⟨hx, hΦeq hpΦ ▸ Φ.map_source hpΦ⟩
  refine ⟨hconst_inv (LinearMap.ker ((torusNSplitEndo n).toLinearMap - LinearMap.id)) _ fun x ↦ ?_,
    hconst_inv (LinearMap.ker ((torusNSplitEndo n).toLinearMap + LinearMap.id)) _ fun x ↦ ?_⟩
  · ext (v : TangentSpace (ModelWithCorners.pi fun _ : Fin (2 * n) ↦ 𝓘(ℝ)) x)
    rw [SymplecticGeometry.SmoothSplitComplexStructure.mem_plusDistribution_iff, ← sub_eq_zero]
    rfl
  · ext (v : TangentSpace (ModelWithCorners.pi fun _ : Fin (2 * n) ↦ 𝓘(ℝ)) x)
    rw [SymplecticGeometry.SmoothSplitComplexStructure.mem_minusDistribution_iff,
      ← add_eq_zero_iff_eq_neg]
    rfl

/-- `(TauCeti.torusN n, TauCeti.torusSymplecticFormN n, torusNSplitComplex n)` is para-Kähler for
every `n : ℕ`. -/
public theorem isParaKahler_torusN (n : ℕ) :
    SymplecticGeometry.IsParaKahler (TauCeti.torusSymplecticFormN n) (torusNSplitComplex n) where
  isSymplectic := TauCeti.isSymplectic_torusSymplecticFormN n
  isParaHermitian := (SymplecticGeometry.isParaHermitianForm_iff _ _).2 fun x v w ↦ by
    let v' : Fin (2 * n) → ℝ := v
    let w' : Fin (2 * n) → ℝ := w
    rw [TauCeti.eval₂_torusSymplecticFormN, TauCeti.eval₂_torusSymplecticFormN,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change torusNSplitEndo n v' ⟨2 * i.1, by omega⟩ *
          torusNSplitEndo n w' ⟨2 * i.1 + 1, by omega⟩ -
        torusNSplitEndo n w' ⟨2 * i.1, by omega⟩ *
          torusNSplitEndo n v' ⟨2 * i.1 + 1, by omega⟩ =
      -(v' ⟨2 * i.1, by omega⟩ * w' ⟨2 * i.1 + 1, by omega⟩ -
        w' ⟨2 * i.1, by omega⟩ * v' ⟨2 * i.1 + 1, by omega⟩)
    simp only [torusNSplitEndo_apply]
    have heven : (2 * i.1) % 2 = 0 := by omega
    have hodd : ¬ (2 * i.1 + 1) % 2 = 0 := by omega
    simp only [heven, hodd, ↓reduceIte]
    ring
  nijenhuis_eq_zero :=
    (SymplecticGeometry.SmoothSplitComplexStructure.splitNijenhuis_eq_zero_iff_isInvolutive _).2
      (isInvolutive_torusNSplitComplex_distributions n)

/-- The para-Kähler neutral signature-`(n, n)` metric on
`(TauCeti.torusN n, TauCeti.torusSymplecticFormN n)`. -/
public def torusNParaKahlerMetric (n : ℕ) :
    ContMDiffNondegenerateMetric
      (I := ModelWithCorners.pi fun _ : Fin (2 * n) ↦ 𝓘(ℝ)) (M := TauCeti.torusN n) :=
  paraKahlerMetricOfIsParaKahler (isParaKahler_torusN n)

/-- Evaluation of `torusNParaKahlerMetric n` on tangent vectors. -/
@[simp, grind =]
public theorem torusNParaKahlerMetric_apply (n : ℕ) (x : TauCeti.torusN n)
    (u v : TangentSpace (ModelWithCorners.pi fun _ : Fin (2 * n) ↦ 𝓘(ℝ)) x) :
    torusNParaKahlerMetric n x u v =
      SmoothBundleForm.eval₂ (TauCeti.torusSymplecticFormN n) x u (torusNSplitComplex n x v) :=
  paraKahlerMetricOfIsParaKahler_apply _ x u v

/-- `torusNParaKahlerMetric n` satisfies `IsParaKahlerMetric` with respect to
`torusNSplitComplex n`. -/
public theorem isParaKahlerMetric_torusN (n : ℕ) :
    IsParaKahlerMetric (torusNParaKahlerMetric n) (torusNSplitComplex n) :=
  isParaKahlerMetric_paraKahlerMetricOfIsParaKahler (isParaKahler_torusN n)

/-- `torusNParaKahlerMetric n` has neutral split signature `(n, n)` everywhere on
`TauCeti.torusN n`. -/
public theorem signature_torusNParaKahlerMetric (n : ℕ) (x : TauCeti.torusN n) :
    (torusNParaKahlerMetric n).signature x = (n, n) := by
  rw [(isParaKahlerMetric_torusN n).signature_eq x]
  simp [Nat.mul_div_cancel_left _ two_pos]

/-- For every `n ≥ 1`, the real `2n`-torus `TauCeti.torusN n` is not simply connected. -/
public theorem not_simplyConnectedSpace_torusN {n : ℕ} (hn : 1 ≤ n) :
    ¬ SimplyConnectedSpace (TauCeti.torusN n) := by
  intro hsc
  have : Nonempty (Fin (2 * n)) := ⟨⟨0, by omega⟩⟩
  have hsub := TauCeti.subsingleton_deRhamCohomology_one_of_simplyConnectedSpace
    (I := ModelWithCorners.pi fun _ : Fin (2 * n) ↦ 𝓘(ℝ)) (TauCeti.torusN n)
  have hnt : Nontrivial (deRhamCohomology (ModelWithCorners.pi fun _ : Fin (2 * n) ↦ 𝓘(ℝ))
      (TauCeti.torusN n) 1) :=
    TauCeti.nontrivial_deRhamCohomology_torus_one (fun _ : Fin (2 * n) ↦ (1 : ℝ))
  exact not_subsingleton_iff_nontrivial.mpr hnt hsub

end SymplecticTorusN

/-! ### 2. Hyperhermitian twistor forms and quaternionic spaces `PiLp 2 (fun _ : ι ↦ ℍ)` -/

section QuaternionicHyperhermitian

section LinearAxes

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Evaluating `H.twistorAlmostComplex` at `twistorAxis 0` recovers `H.structI`. -/
@[simp, grind =]
public theorem twistorAlmostComplex_twistorAxis_zero (H : LinearHypercomplexStructure V) :
    H.twistorAlmostComplex (twistorAxis 0) = H.structI := by
  refine AlmostComplexStructure.ext fun v ↦ ?_
  rw [LinearHypercomplexStructure.twistorAlmostComplex_apply,
    LinearHypercomplexStructure.twistorEndo_apply,
    twistorAxis_apply 0 0, twistorAxis_apply 0 1, twistorAxis_apply 0 2]
  simp

/-- Evaluating `H.twistorAlmostComplex` at `twistorAxis 1` recovers `H.structJ`. -/
@[simp, grind =]
public theorem twistorAlmostComplex_twistorAxis_one (H : LinearHypercomplexStructure V) :
    H.twistorAlmostComplex (twistorAxis 1) = H.structJ := by
  refine AlmostComplexStructure.ext fun v ↦ ?_
  rw [LinearHypercomplexStructure.twistorAlmostComplex_apply,
    LinearHypercomplexStructure.twistorEndo_apply,
    twistorAxis_apply 1 0, twistorAxis_apply 1 1, twistorAxis_apply 1 2]
  simp

/-- Evaluating `H.twistorAlmostComplex` at `twistorAxis 2` recovers `H.structK`. -/
@[simp, grind =]
public theorem twistorAlmostComplex_twistorAxis_two (H : LinearHypercomplexStructure V) :
    H.twistorAlmostComplex (twistorAxis 2) = H.structK := by
  refine AlmostComplexStructure.ext fun v ↦ ?_
  rw [LinearHypercomplexStructure.twistorAlmostComplex_apply,
    LinearHypercomplexStructure.twistorEndo_apply,
    twistorAxis_apply 2 0, twistorAxis_apply 2 1, twistorAxis_apply 2 2]
  simp

end LinearAxes

section HyperhermitianTwistor

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Every twistor direction `a` on the unit two-sphere yields a constant symplectic `2`-form on a
finite-dimensional hyperhermitian space. -/
public theorem isSymplectic_twistorSymplecticForm_constSmooth
    {H : LinearHypercomplexStructure V} (hH : H.IsHyperhermitian)
    (a : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    (hH.twistorSymplecticForm a).constSmooth.IsSymplectic :=
  (hH.twistorSymplecticForm a).isSymplectic_constSmooth

/-- Every constant twistor symplectic `2`-form is compatible with the corresponding constant
twistor almost complex structure. -/
public theorem compatible_twistorSymplecticForm_constSmooth
    {H : LinearHypercomplexStructure V} (hH : H.IsHyperhermitian)
    (a : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    (hH.twistorSymplecticForm a).constSmooth.Compatible
      (H.twistorAlmostComplex a).constSmooth := by
  rw [SymplecticForm.compatible_constSmooth_iff]
  exact hH.twistorSymplecticForm_compatible a

/-- The constant `I`-twistor symplectic form is compatible with `H.structI.constSmooth`. -/
public theorem compatible_twistorAxis_zero_structI
    {H : LinearHypercomplexStructure V} (hH : H.IsHyperhermitian) :
    (hH.twistorSymplecticForm (twistorAxis 0)).constSmooth.Compatible H.structI.constSmooth := by
  simpa [twistorAlmostComplex_twistorAxis_zero] using
    compatible_twistorSymplecticForm_constSmooth hH (twistorAxis 0)

/-- The constant `J`-twistor symplectic form is compatible with `H.structJ.constSmooth`. -/
public theorem compatible_twistorAxis_one_structJ
    {H : LinearHypercomplexStructure V} (hH : H.IsHyperhermitian) :
    (hH.twistorSymplecticForm (twistorAxis 1)).constSmooth.Compatible H.structJ.constSmooth := by
  simpa [twistorAlmostComplex_twistorAxis_one] using
    compatible_twistorSymplecticForm_constSmooth hH (twistorAxis 1)

/-- The constant `K`-twistor symplectic form is compatible with `H.structK.constSmooth`. -/
public theorem compatible_twistorAxis_two_structK
    {H : LinearHypercomplexStructure V} (hH : H.IsHyperhermitian) :
    (hH.twistorSymplecticForm (twistorAxis 2)).constSmooth.Compatible H.structK.constSmooth := by
  simpa [twistorAlmostComplex_twistorAxis_two] using
    compatible_twistorSymplecticForm_constSmooth hH (twistorAxis 2)

/-- The real part of `H.complexSymplecticForm` agrees with the constant `J`-twistor symplectic
form. -/
public theorem re_complexSymplecticForm_eq_twistorAxis_one
    {H : LinearHypercomplexStructure V} (hH : H.IsHyperhermitian) (x u v : V) :
    (H.complexSymplecticForm u v).re =
      (hH.twistorSymplecticForm (twistorAxis 1)).constSmooth.eval₂ x u v := by
  have hx := (linearHyperhermitian_symplecticTriple_and_complexSymplecticForm hH).2.2.2 x u v
  exact hx.2.2.2.1.trans hx.2.1.symm

/-- The imaginary part of `H.complexSymplecticForm` agrees with the constant `K`-twistor symplectic
form. -/
public theorem im_complexSymplecticForm_eq_twistorAxis_two
    {H : LinearHypercomplexStructure V} (hH : H.IsHyperhermitian) (x u v : V) :
    (H.complexSymplecticForm u v).im =
      (hH.twistorSymplecticForm (twistorAxis 2)).constSmooth.eval₂ x u v := by
  have hx := (linearHyperhermitian_symplecticTriple_and_complexSymplecticForm hH).2.2.2 x u v
  exact hx.2.2.2.2.1.trans hx.2.2.1.symm

end HyperhermitianTwistor

/-- The real dimension of `PiLp 2 (fun _ : ι ↦ ℍ)` equals `4 * Fintype.card ι`. -/
public theorem finrank_piLp_quaternion (ι : Type*) [Fintype ι] :
    Module.finrank ℝ (PiLp 2 (fun _ : ι ↦ ℍ)) = 4 * Fintype.card ι := by
  rw [(WithLp.linearEquiv 2 ℝ (ι → ℍ)).finrank_eq, Module.finrank_pi_fintype,
    Finset.sum_const, Finset.card_univ, Quaternion.finrank_eq_four, smul_eq_mul, mul_comm]

/-- For every finite index type `ι` and unit twistor direction `a`, the constant twistor two-form
of `TauCeti.leftQuatHypercomplex ι` is symplectic. -/
public theorem isSymplectic_leftQuatHypercomplex_twistorSymplecticForm
    (ι : Type*) [Fintype ι] (a : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ((TauCeti.leftQuatHypercomplex_isHyperhermitian ι).twistorSymplecticForm
      a).constSmooth.IsSymplectic :=
  isSymplectic_twistorSymplecticForm_constSmooth (TauCeti.leftQuatHypercomplex_isHyperhermitian ι) a

/-- For every finite index type `ι` and unit twistor direction `a`, the constant twistor two-form
of `TauCeti.leftQuatHypercomplex ι` is compatible with the corresponding constant twistor almost
complex structure. -/
public theorem compatible_leftQuatHypercomplex_twistorSymplecticForm
    (ι : Type*) [Fintype ι] (a : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ((TauCeti.leftQuatHypercomplex_isHyperhermitian ι).twistorSymplecticForm
        a).constSmooth.Compatible
      ((TauCeti.leftQuatHypercomplex ι).twistorAlmostComplex a).constSmooth :=
  compatible_twistorSymplecticForm_constSmooth (TauCeti.leftQuatHypercomplex_isHyperhermitian ι) a

/-- Every constant twistor almost complex structure of `TauCeti.leftQuatHypercomplex ι` has
vanishing Nijenhuis tensor. -/
public theorem nijenhuis_leftQuatHypercomplex_twistorAlmostComplex
    (ι : Type*) [Fintype ι] (a : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ((TauCeti.leftQuatHypercomplex ι).twistorAlmostComplex a).constSmooth.nijenhuis = 0 :=
  ((TauCeti.leftQuatHypercomplex ι).twistorAlmostComplex a).nijenhuis_constSmooth

end QuaternionicHyperhermitian

/-! ### 3. Complex tori and the standard compact complex `2`-torus -/

section ComplexTorusObstruction

universe u

private theorem isLocalDiffeomorph_complexTorus_mk_real
    (X : PaperLib.AlgebraicGeometry.ComplexTorus.{u}) :
    IsLocalDiffeomorph 𝓘(ℝ, X.space) 𝓘(ℝ, X.space) ∞ X.mk :=
  (X.isLocalDiffeomorph_mk ∞).restrictScalars ℝ

private theorem isSubmersion_complexTorus_mk_real
    (X : PaperLib.AlgebraicGeometry.ComplexTorus.{u}) :
    Manifold.IsSubmersion 𝓘(ℝ, X.space) 𝓘(ℝ, X.space) ∞ X.mk :=
  let hloc := isLocalDiffeomorph_complexTorus_mk_real X
  (hloc.contMDiff.isSubmersionOfComplement_of_surjective_mfderiv (by simp) fun z ↦
    (hloc.isInvertible_mfderiv (by simp) z).surjective).isSubmersion

private theorem complexTorus_mk_add_lattice (X : PaperLib.AlgebraicGeometry.ComplexTorus.{u})
    (z : X.space) (v : X.lattice) : X.mk (z + v.1) = X.mk z := by
  rw [map_add, X.mk_eq_zero.mpr v.2, add_zero]

private theorem complexTorus_mfderiv_mk_add (X : PaperLib.AlgebraicGeometry.ComplexTorus.{u})
    (z : X.space) (v : X.lattice) :
    mfderiv 𝓘(ℝ, X.space) 𝓘(ℝ, X.space) X.mk (z + v.1) =
      mfderiv 𝓘(ℝ, X.space) 𝓘(ℝ, X.space) X.mk z := by
  let tr : X.space → X.space := fun w ↦ w + v.1
  have hcomp : X.mk ∘ tr = X.mk := funext fun w ↦ complexTorus_mk_add_lattice X w v
  have htr : ContMDiff 𝓘(ℝ, X.space) 𝓘(ℝ, X.space) 1 tr := contMDiff_id.add contMDiff_const
  have hch := mfderiv_comp (I := 𝓘(ℝ, X.space)) (I' := 𝓘(ℝ, X.space)) (I'' := 𝓘(ℝ, X.space)) z
    (((isLocalDiffeomorph_complexTorus_mk_real X).contMDiff.mdifferentiable (by simp)) (tr z))
    (htr.mdifferentiableAt one_ne_zero)
  have hder : mfderiv 𝓘(ℝ, X.space) 𝓘(ℝ, X.space) tr z = ContinuousLinearMap.id ℝ X.space :=
    ((hasFDerivAt_id z).add_const v.1).hasMFDerivAt.mfderiv
  refine ContinuousLinearMap.ext fun w ↦ ?_
  have h1 : mfderiv 𝓘(ℝ, X.space) 𝓘(ℝ, X.space) (X.mk ∘ tr) z w =
      mfderiv 𝓘(ℝ, X.space) 𝓘(ℝ, X.space) X.mk z w := by rw [hcomp]
  have h2 := congrArg (fun L ↦ L w) hch
  change _ = mfderiv 𝓘(ℝ, X.space) 𝓘(ℝ, X.space) X.mk (tr z)
      (mfderiv 𝓘(ℝ, X.space) 𝓘(ℝ, X.space) tr z w) at h2
  rw [h1, hder] at h2
  change (mfderiv 𝓘(ℝ, X.space) 𝓘(ℝ, X.space) X.mk z) w =
    (mfderiv 𝓘(ℝ, X.space) 𝓘(ℝ, X.space) X.mk (tr z)) w at h2
  exact h2.symm

private theorem isBasic_const_complexTorus (X : PaperLib.AlgebraicGeometry.ComplexTorus.{u})
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {k : ℕ}
    (α : SmoothForm 𝓘(ℝ, X.space) X.space V k)
    (hconst : ∀ (z w : X.space) (u : Fin k → X.space), α.1 z u = α.1 w u) :
    RoughForm.IsBasic (V := V) 𝓘(ℝ, X.space) X.mk α.1 := by
  refine (isLocalDiffeomorph_complexTorus_mk_real X).isBasic_of_mpullback_eq (by simp)
    (σ := fun (v : X.lattice) (z : X.space) ↦ z + v.1)
    (fun v ↦ funext fun z ↦ complexTorus_mk_add_lattice X z v)
    (fun z w h ↦ Or.inr ⟨⟨w - z, X.mk_eq_mk_iff.mp h.symm⟩, add_sub_cancel _ _⟩)
    fun v ↦ by
      funext z; ext u
      rw [TauCeti.mpullback_apply]
      have hder : mfderiv 𝓘(ℝ, X.space) 𝓘(ℝ, X.space) (fun w : X.space ↦ w + v.1) z =
          ContinuousLinearMap.id ℝ X.space :=
        ((hasFDerivAt_id z).add_const v.1).hasMFDerivAt.mfderiv
      simp only [hder]
      exact hconst (z + v.1) z u

/-- Every positive-dimensional complex torus is not simply connected (exhibiting a closed
non-exact real `1`-form with unit period along a nonzero lattice loop). -/
public theorem not_simplyConnectedSpace_complexTorus
    (X : PaperLib.AlgebraicGeometry.ComplexTorus.{u}) (hdim : 0 < X.dim) :
    ¬ SimplyConnectedSpace X := by
  intro hsc
  have hlat_pos : 0 < Module.finrank ℤ X.lattice := by
    rw [X.finrank_lattice]; omega
  have hlat_nt : Nontrivial X.lattice := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    have h0 : Module.finrank ℤ X.lattice = 0 := Module.finrank_zero_of_subsingleton
    omega
  obtain ⟨v₀, hv₀_ne⟩ := exists_ne (0 : X.lattice)
  have hv₀_space : (v₀ : X.space) ≠ 0 := fun h ↦ hv₀_ne (Subtype.ext h)
  let b := Module.finBasis ℝ X.space
  have hex : ∃ i, b.repr (v₀ : X.space) i ≠ 0 := by
    by_contra h
    push Not at h
    exact hv₀_space (b.repr.injective (Finsupp.ext fun i ↦ by simpa using h i))
  obtain ⟨i₀, hi₀⟩ := hex
  let f : X.space →L[ℝ] ℝ :=
    ((b.repr (v₀ : X.space) i₀)⁻¹ • b.coord i₀).toContinuousLinearMap
  have hfv₀ : f (v₀ : X.space) = 1 := by
    change (b.repr (v₀ : X.space) i₀)⁻¹ * b.repr (v₀ : X.space) i₀ = 1
    exact inv_mul_cancel₀ hi₀
  let α₀ : SmoothForm 𝓘(ℝ, X.space) X.space ℝ 1 :=
    SmoothForm.mpullback f f.contMDiff SmoothForm.realLineCoordForm
  have hbasic : RoughForm.IsBasic (V := ℝ) 𝓘(ℝ, X.space) X.mk α₀.1 :=
    isBasic_const_complexTorus X α₀ fun z w u ↦ by
      have happ (x : X.space) (v : Fin 1 → TangentSpace 𝓘(ℝ, X.space) x) :
          α₀.1 x v = f (v 0) := by
        have hder : mfderiv 𝓘(ℝ, X.space) 𝓘(ℝ, ℝ) f x = f :=
          f.hasFDerivAt.hasMFDerivAt.mfderiv
        dsimp only [α₀]
        rw [SmoothForm.coe_mpullback, TauCeti.mpullback_apply, SmoothForm.realLineCoordForm_apply,
          hder]
        rfl
      exact (happ z u).trans (happ w u).symm
  let α : SmoothForm 𝓘(ℝ, X.space) X ℝ 1 :=
    SmoothForm.descendedForm (isSubmersion_complexTorus_mk_real X) X.mk_surjective α₀ hbasic
  have hα_closed : α.IsClosed := by
    rw [SmoothForm.isClosed_descendedForm_iff, SmoothForm.isClosed_def]
    dsimp only [α₀]
    rw [SmoothForm.coe_mpullback, SmoothForm.mpullback_realLineCoordForm]
    exact SmoothForm.mextDeriv_mextDeriv
      ⟨_, (isSmoothForm_ofFunction_iff.mpr f.contMDiff).mem_smoothBundleForms⟩
  have hα_exact : α ∈ exactForms 𝓘(ℝ, X.space) X 1 := by
    rw [TauCeti.exactForms_one_eq_closedForms_of_simplyConnectedSpace]
    exact (mem_closedForms _ _).2 ((SmoothForm.isClosed_def _).1 hα_closed)
  let γ₀ : ℝ → X.space := fun t ↦ t • (v₀ : X.space)
  let γ : ℝ → X := X.mk ∘ γ₀
  have hγ₀ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, X.space) 1 γ₀ :=
    (contMDiff_id.smul contMDiff_const).of_le le_top
  have hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, X.space) 1 γ :=
    ((isLocalDiffeomorph_complexTorus_mk_real X).contMDiff.of_le (by simp)).comp hγ₀
  have hloop : γ 0 = γ 1 := by
    change X.mk ((0 : ℝ) • (v₀ : X.space)) = X.mk ((1 : ℝ) • (v₀ : X.space))
    rw [zero_smul, one_smul, map_zero, X.mk_eq_zero.mpr v₀.2]
  have hint0 : TauCeti.pathIntegral α.1 γ 0 1 = 0 :=
    TauCeti.pathIntegral_eq_zero_of_mem_exactForms hα_exact hγ hloop
  have hpull_α : TauCeti.mpullback 𝓘(ℝ, X.space) 𝓘(ℝ, X.space) X.mk α.1 =
      mextDeriv (RoughForm.ofFunction 𝓘(ℝ, X.space) f) := by
    rw [← SmoothForm.coe_mpullback _ (isSubmersion_complexTorus_mk_real X).contMDiff,
      SmoothForm.mpullback_descendedForm, SmoothForm.coe_mpullback,
      SmoothForm.mpullback_realLineCoordForm]
  have hint1 : TauCeti.pathIntegral α.1 γ 0 1 = 1 := by
    rw [← TauCeti.pathIntegral_mpullback (φ := α.1)
        (fun _ _ ↦ (isLocalDiffeomorph_complexTorus_mk_real X).contMDiff.mdifferentiableAt
          (by simp))
        (fun _ _ ↦ hγ₀.mdifferentiableAt (by simp)),
      hpull_α, TauCeti.pathIntegral_mextDeriv_ofFunction f.contMDiff hγ₀]
    change f ((1 : ℝ) • (v₀ : X.space)) - f ((0 : ℝ) • (v₀ : X.space)) = 1
    rw [one_smul, zero_smul, map_zero, sub_zero, hfv₀]
  linarith

/-- No complex torus satisfies `ComplexManifold.IsCompactHyperkahler`, because positive complex
dimension precludes simple connectedness. -/
public theorem not_isCompactHyperkahler_complexTorus
    (X : PaperLib.AlgebraicGeometry.ComplexTorus.{u}) :
    ¬ ComplexManifold.IsCompactHyperkahler X.space X := by
  intro hHK
  have hsc := hHK.simplyConnectedSpace
  rw [ComplexManifold.isCompactHyperkahler_iff] at hHK
  exact not_simplyConnectedSpace_complexTorus X hHK.2.2.2.1 hsc

end ComplexTorusObstruction

section StandardComplexTwoTorus

/-- The diagonal period matrix `diag(i, i)` defining the standard compact complex `2`-torus. -/
@[expose] public def stdComplexTwoTorusPeriodMatrix : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal fun _ : Fin 2 ↦ Complex.I

/-- Entrywise evaluation of `stdComplexTwoTorusPeriodMatrix`. -/
@[simp, grind =]
public theorem stdComplexTwoTorusPeriodMatrix_apply (i j : Fin 2) :
    stdComplexTwoTorusPeriodMatrix i j = if i = j then Complex.I else 0 := by
  fin_cases i <;> fin_cases j <;> simp [stdComplexTwoTorusPeriodMatrix]

/-- `stdComplexTwoTorusPeriodMatrix` is a normalized period matrix (`det(Im τ) ≠ 0`). -/
public theorem isPeriodMatrix_stdComplexTwoTorus :
    PaperLib.AlgebraicGeometry.ComplexTorus.IsPeriodMatrix stdComplexTwoTorusPeriodMatrix := by
  rw [PaperLib.AlgebraicGeometry.ComplexTorus.isPeriodMatrix_iff]
  have him :
      PaperLib.AlgebraicGeometry.ComplexTorus.imMatrix stdComplexTwoTorusPeriodMatrix = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [PaperLib.AlgebraicGeometry.ComplexTorus.imMatrix_apply, stdComplexTwoTorusPeriodMatrix]
  rw [him, Matrix.det_one]; exact one_ne_zero

/-- The standard compact complex `2`-torus `ℂ² / (ℤ² + i ℤ²)`. -/
@[expose] public def stdComplexTwoTorus : PaperLib.AlgebraicGeometry.ComplexTorus.{0} :=
  PaperLib.AlgebraicGeometry.ComplexTorus.ofPeriodMatrix
    stdComplexTwoTorusPeriodMatrix isPeriodMatrix_stdComplexTwoTorus

/-- `stdComplexTwoTorus` has normalized period matrix `stdComplexTwoTorusPeriodMatrix`. -/
public theorem hasPeriodMatrix_stdComplexTwoTorus :
    stdComplexTwoTorus.HasPeriodMatrix 2 stdComplexTwoTorusPeriodMatrix :=
  PaperLib.AlgebraicGeometry.ComplexTorus.hasPeriodMatrix_ofPeriodMatrix _ _

/-- `stdComplexTwoTorus` has complex dimension `2`. -/
public theorem dim_stdComplexTwoTorus : stdComplexTwoTorus.dim = 2 :=
  PaperLib.AlgebraicGeometry.ComplexTorus.dim_ofPeriodMatrix _ _

private def stdComplexTwoTorusLiftCoordForm :
    SmoothForm 𝓘(ℝ, stdComplexTwoTorus.space) stdComplexTwoTorus.space ℂ 2 :=
  ComplexManifold.coordDiffForm 2 (RelEmbedding.refl (· ≤ ·))

private theorem isBasic_stdComplexTwoTorusLiftCoordForm :
    RoughForm.IsBasic (V := ℂ) 𝓘(ℝ, stdComplexTwoTorus.space) stdComplexTwoTorus.mk
      stdComplexTwoTorusLiftCoordForm.1 :=
  isBasic_const_complexTorus stdComplexTwoTorus _ fun z w u ↦ by
    simp [stdComplexTwoTorusLiftCoordForm, ComplexManifold.coordDiffForm_def]; rfl

private def stdComplexTwoTorusSmoothTwoForm :
    SmoothForm 𝓘(ℝ, stdComplexTwoTorus.space) stdComplexTwoTorus ℂ 2 :=
  SmoothForm.descendedForm (isSubmersion_complexTorus_mk_real stdComplexTwoTorus)
    stdComplexTwoTorus.mk_surjective stdComplexTwoTorusLiftCoordForm
    isBasic_stdComplexTwoTorusLiftCoordForm

private theorem stdComplexTwoTorusSmoothTwoForm_descend_eval (z : stdComplexTwoTorus.space)
    (u w : TangentSpace 𝓘(ℝ, stdComplexTwoTorus.space) z) :
    stdComplexTwoTorusSmoothTwoForm.1 (stdComplexTwoTorus.mk z)
      ![mfderiv 𝓘(ℝ, stdComplexTwoTorus.space) 𝓘(ℝ, stdComplexTwoTorus.space)
          stdComplexTwoTorus.mk z u,
        mfderiv 𝓘(ℝ, stdComplexTwoTorus.space) 𝓘(ℝ, stdComplexTwoTorus.space)
          stdComplexTwoTorus.mk z w] =
      (u : Fin 2 → ℂ) 0 * (w : Fin 2 → ℂ) 1 - (u : Fin 2 → ℂ) 1 * (w : Fin 2 → ℂ) 0 := by
  have hd := SmoothForm.descendedForm_apply_mfderiv
    (hf := isSubmersion_complexTorus_mk_real stdComplexTwoTorus)
    (hsurj := stdComplexTwoTorus.mk_surjective)
    (α := stdComplexTwoTorusLiftCoordForm) (hα := isBasic_stdComplexTwoTorusLiftCoordForm) z ![u, w]
  have hvec : (fun i : Fin 2 ↦
      mfderiv 𝓘(ℝ, stdComplexTwoTorus.space) 𝓘(ℝ, stdComplexTwoTorus.space)
        stdComplexTwoTorus.mk z (![u, w] i)) =
      ![mfderiv 𝓘(ℝ, stdComplexTwoTorus.space) 𝓘(ℝ, stdComplexTwoTorus.space)
          stdComplexTwoTorus.mk z u,
        mfderiv 𝓘(ℝ, stdComplexTwoTorus.space) 𝓘(ℝ, stdComplexTwoTorus.space)
          stdComplexTwoTorus.mk z w] := by ext i; fin_cases i <;> rfl
  rw [hvec] at hd
  have happ : stdComplexTwoTorusLiftCoordForm.1 z ![u, w] =
      (Matrix.of fun i j : Fin 2 ↦ (![u, w] j : Fin 2 → ℂ) ((RelEmbedding.refl (· ≤ ·)) i)).det :=
    ComplexManifold.coordDiffForm_apply 2 (RelEmbedding.refl (· ≤ ·)) z ![u, w]
  conv_lhs => dsimp only [stdComplexTwoTorusSmoothTwoForm]
  rw [hd, happ, Matrix.det_fin_two]
  simp only [Matrix.of_apply, RelEmbedding.refl_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

private theorem stdComplexTwoTorusSmoothTwoForm_isClosed :
    stdComplexTwoTorusSmoothTwoForm.IsClosed := by
  rw [stdComplexTwoTorusSmoothTwoForm, SmoothForm.isClosed_descendedForm_iff,
    SmoothForm.isClosed_def, stdComplexTwoTorusLiftCoordForm, ComplexManifold.coordDiffForm_def]
  exact TauCeti.mextDeriv_const _

private theorem stdComplexTwoTorusSmoothTwoForm_isOfType :
    stdComplexTwoTorusSmoothTwoForm.IsOfType
      (ofComplexManifold stdComplexTwoTorus.space stdComplexTwoTorus) 2 0 := by
  have htype_up : stdComplexTwoTorusLiftCoordForm.IsOfType
      (ofComplexManifold stdComplexTwoTorus.space stdComplexTwoTorus.space) 2 0 :=
    ((SmoothForm.isHolomorphic_def _).1
      (ComplexManifold.coordDiffForm_isHolomorphic 2 (RelEmbedding.refl (· ≤ ·)))).1
  have hmk_J : ∀ (z : stdComplexTwoTorus.space)
      (v : TangentSpace 𝓘(ℝ, stdComplexTwoTorus.space) z),
      mfderiv 𝓘(ℝ, stdComplexTwoTorus.space) 𝓘(ℝ, stdComplexTwoTorus.space)
          stdComplexTwoTorus.mk z
          (ofComplexManifold stdComplexTwoTorus.space stdComplexTwoTorus.space z v) =
        ofComplexManifold stdComplexTwoTorus.space stdComplexTwoTorus (stdComplexTwoTorus.mk z)
          (mfderiv 𝓘(ℝ, stdComplexTwoTorus.space) 𝓘(ℝ, stdComplexTwoTorus.space)
            stdComplexTwoTorus.mk z v) :=
    fun z v ↦ (TauCeti.isPseudoholomorphicAt_iff_mfderiv.1
      ((TauCeti.isPseudoholomorphic_ofComplexManifold_iff.2
        stdComplexTwoTorus.mdifferentiable_mk).isPseudoholomorphicAt z)).2 v
  rw [SmoothForm.isOfType_iff_forall]
  refine ⟨rfl, fun x ↦ ?_⟩
  obtain ⟨z, rfl⟩ := stdComplexTwoTorus.mk_surjective x
  have hinv := (isLocalDiffeomorph_complexTorus_mk_real stdComplexTwoTorus).isInvertible_mfderiv
    (by simp) z
  let dmk := mfderiv 𝓘(ℝ, stdComplexTwoTorus.space) 𝓘(ℝ, stdComplexTwoTorus.space)
    stdComplexTwoTorus.mk z
  rw [ContinuousAlternatingMap.isOfType_iff]
  refine ⟨rfl, ?_⟩
  ext u
  have hu : u = fun j ↦ dmk (dmk.inverse (u j)) :=
    funext fun j ↦ (hinv.self_apply_inverse _).symm
  rw [hu]
  have hup := (SmoothForm.isOfType_iff_forall.1 htype_up).2 z
  rw [ContinuousAlternatingMap.isOfType_iff] at hup
  have hup_val := congrArg
    (fun A : TangentSpace 𝓘(ℝ, stdComplexTwoTorus.space) z [⋀^Fin 2]→L[ℝ] ℂ ↦
      A (fun j ↦ dmk.inverse (u j))) hup.2
  have hdesc : ∀ w : Fin 2 → TangentSpace 𝓘(ℝ, stdComplexTwoTorus.space) z,
      stdComplexTwoTorusSmoothTwoForm.1 (stdComplexTwoTorus.mk z) (fun j ↦ dmk (w j)) =
        stdComplexTwoTorusLiftCoordForm.1 z w :=
    fun w ↦ SmoothForm.descendedForm_apply_mfderiv z w
  simp only [ContinuousLinearMap.alternatingDerivation_apply,
    ContinuousAlternatingMap.smul_apply] at hup_val ⊢
  rw [← hdesc] at hup_val
  convert hup_val using 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← hdesc]; congr 1; funext k
  by_cases hkj : k = j
  · subst hkj
    rw [Function.update_self, Function.update_self]
    exact (hmk_J z (dmk.inverse (u k))).symm
  · rw [Function.update_of_ne hkj, Function.update_of_ne hkj]

private theorem stdComplexTwoTorusSmoothTwoForm_delBar_eq_zero :
    (ofComplexManifold stdComplexTwoTorus.space stdComplexTwoTorus).delBar
      stdComplexTwoTorusSmoothTwoForm = 0 := by
  rw [stdComplexTwoTorusSmoothTwoForm_isOfType.delBar_eq,
    (SmoothForm.isClosed_iff_mextDerivₗ_eq_zero _).1 stdComplexTwoTorusSmoothTwoForm_isClosed,
    map_zero]

/-- The descended holomorphic symplectic `2`-form `dz₀ ∧ dz₁` on `stdComplexTwoTorus`. -/
public def stdComplexTwoTorusHolomorphicTwoForm :
    ComplexManifold.HolomorphicTwoForm stdComplexTwoTorus.space stdComplexTwoTorus :=
  ⟨⟨stdComplexTwoTorusSmoothTwoForm,
      ((ofComplexManifold stdComplexTwoTorus.space stdComplexTwoTorus).mem_typeForms 2 0 _).mpr
        stdComplexTwoTorusSmoothTwoForm_isOfType⟩,
    (TauCeti.Dolbeault.mem_closedForms 2 0 _).mpr stdComplexTwoTorusSmoothTwoForm_delBar_eq_zero⟩

/-- Evaluating the descended holomorphic `2`-form `dz₀ ∧ dz₁` on pushforward tangent vectors
from `stdComplexTwoTorus.space`. -/
public theorem stdComplexTwoTorusHolomorphicTwoForm_eval₂ (z : stdComplexTwoTorus.space)
    (u w : TangentSpace 𝓘(ℝ, stdComplexTwoTorus.space) z) :
    SmoothBundleForm.eval₂ stdComplexTwoTorusHolomorphicTwoForm.1.1 (stdComplexTwoTorus.mk z)
        (mfderiv 𝓘(ℝ, stdComplexTwoTorus.space) 𝓘(ℝ, stdComplexTwoTorus.space)
          stdComplexTwoTorus.mk z u)
        (mfderiv 𝓘(ℝ, stdComplexTwoTorus.space) 𝓘(ℝ, stdComplexTwoTorus.space)
          stdComplexTwoTorus.mk z w) =
      (u : Fin 2 → ℂ) 0 * (w : Fin 2 → ℂ) 1 - (u : Fin 2 → ℂ) 1 * (w : Fin 2 → ℂ) 0 := by
  rw [SmoothBundleForm.eval₂_apply]
  exact stdComplexTwoTorusSmoothTwoForm_descend_eval z u w

/-- `stdComplexTwoTorusHolomorphicTwoForm` is holomorphic symplectic on `stdComplexTwoTorus`. -/
public theorem isHolomorphicSymplectic_stdComplexTwoTorus :
    ComplexManifold.IsHolomorphicSymplectic stdComplexTwoTorusHolomorphicTwoForm := by
  rw [ComplexManifold.isHolomorphicSymplectic_iff]
  refine ⟨stdComplexTwoTorusSmoothTwoForm_isClosed, fun x v hv ↦ ?_⟩
  obtain ⟨z, rfl⟩ := stdComplexTwoTorus.mk_surjective x
  have hinv := (isLocalDiffeomorph_complexTorus_mk_real stdComplexTwoTorus).isInvertible_mfderiv
    (by simp) z
  let dmk := mfderiv 𝓘(ℝ, stdComplexTwoTorus.space) 𝓘(ℝ, stdComplexTwoTorus.space)
    stdComplexTwoTorus.mk z
  let u : TangentSpace 𝓘(ℝ, stdComplexTwoTorus.space) z := dmk.inverse v
  have huv : dmk u = v := hinv.self_apply_inverse v
  have h0 : (u : Fin 2 → ℂ) 0 = 0 := by
    have h := hv (dmk ((![0, 1] : Fin 2 → ℂ) : TangentSpace 𝓘(ℝ, stdComplexTwoTorus.space) z))
    rw [← huv] at h
    change stdComplexTwoTorusSmoothTwoForm.1 _ _ = 0 at h
    rw [stdComplexTwoTorusSmoothTwoForm_descend_eval z u
      ((![0, 1] : Fin 2 → ℂ) : TangentSpace 𝓘(ℝ, stdComplexTwoTorus.space) z)] at h
    simpa using h
  have h1 : (u : Fin 2 → ℂ) 1 = 0 := by
    have h := hv (dmk ((![1, 0] : Fin 2 → ℂ) : TangentSpace 𝓘(ℝ, stdComplexTwoTorus.space) z))
    rw [← huv] at h
    change stdComplexTwoTorusSmoothTwoForm.1 _ _ = 0 at h
    rw [stdComplexTwoTorusSmoothTwoForm_descend_eval z u
      ((![1, 0] : Fin 2 → ℂ) : TangentSpace 𝓘(ℝ, stdComplexTwoTorus.space) z)] at h
    simpa using h
  have hu0 : u = 0 := funext fun i ↦ by fin_cases i <;> assumption
  rw [← huv, hu0, map_zero]

/-- Both `Re σ` and `Im σ` for `σ = stdComplexTwoTorusHolomorphicTwoForm` are real symplectic
forms on `stdComplexTwoTorus`. -/
public theorem isSymplectic_re_im_stdComplexTwoTorus :
    SmoothTwoForm.IsSymplectic
        (SmoothForm.mapCoeff Complex.reCLM stdComplexTwoTorusHolomorphicTwoForm.1.1) ∧
      SmoothTwoForm.IsSymplectic
        (SmoothForm.mapCoeff Complex.imCLM stdComplexTwoTorusHolomorphicTwoForm.1.1) :=
  (isHolomorphicSymplectic_iff_re_im_isSymplectic
    stdComplexTwoTorusHolomorphicTwoForm
    stdComplexTwoTorusSmoothTwoForm_isClosed).1.mp isHolomorphicSymplectic_stdComplexTwoTorus

private def stdComplexTwoTorusFoliationOfSubmodule (S : Submodule ℝ stdComplexTwoTorus.space)
    (hS : Module.finrank ℝ S = 2) :
    Foliation 𝓘(ℝ, stdComplexTwoTorus.space) ∞ stdComplexTwoTorus 2 := by
  let D : Π x : stdComplexTwoTorus,
      Submodule ℝ (TangentSpace 𝓘(ℝ, stdComplexTwoTorus.space) x) :=
    fun x ↦ S.map (mfderiv 𝓘(ℝ, stdComplexTwoTorus.space) 𝓘(ℝ, stdComplexTwoTorus.space)
      stdComplexTwoTorus.mk (stdComplexTwoTorus.mk_surjective x).choose).toLinearMap
  have hD_mk : ∀ z : stdComplexTwoTorus.space,
      D (stdComplexTwoTorus.mk z) =
        S.map (mfderiv 𝓘(ℝ, stdComplexTwoTorus.space) 𝓘(ℝ, stdComplexTwoTorus.space)
          stdComplexTwoTorus.mk z).toLinearMap := fun z ↦ by
    dsimp only [D]
    set z₀ := (stdComplexTwoTorus.mk_surjective (stdComplexTwoTorus.mk z)).choose
    have hz₀ := (stdComplexTwoTorus.mk_surjective (stdComplexTwoTorus.mk z)).choose_spec
    have hmem : z₀ - z ∈ stdComplexTwoTorus.lattice := stdComplexTwoTorus.mk_eq_mk_iff.mp hz₀
    have heq : z₀ = z + (z₀ - z) := by abel
    rw [heq, complexTorus_mfderiv_mk_add stdComplexTwoTorus z ⟨z₀ - z, hmem⟩]; rfl
  let hF_up := Foliation.ofSubmodule S (n := ∞) (by simp)
  have hF_up_dist : ∀ z, hF_up.distribution z = S := fun z ↦
    Foliation.ofSubmodule_distribution S (by simp) z
  have hiff (z : stdComplexTwoTorus.space)
      (v : TangentSpace 𝓘(ℝ, stdComplexTwoTorus.space) z) :
      v ∈ hF_up.distribution z ↔
        mfderiv 𝓘(ℝ, stdComplexTwoTorus.space) 𝓘(ℝ, stdComplexTwoTorus.space)
          stdComplexTwoTorus.mk z v ∈ D (stdComplexTwoTorus.mk z) := by
    have hinv := (isLocalDiffeomorph_complexTorus_mk_real stdComplexTwoTorus).isInvertible_mfderiv
      (by simp) z
    rw [hF_up_dist z, hD_mk z]
    have hmap :
        (mfderiv 𝓘(ℝ, stdComplexTwoTorus.space) 𝓘(ℝ, stdComplexTwoTorus.space)
            stdComplexTwoTorus.mk z v ∈
          S.map (mfderiv 𝓘(ℝ, stdComplexTwoTorus.space) 𝓘(ℝ, stdComplexTwoTorus.space)
            stdComplexTwoTorus.mk z).toLinearMap) ↔
          ∃ u ∈ S,
            (mfderiv 𝓘(ℝ, stdComplexTwoTorus.space) 𝓘(ℝ, stdComplexTwoTorus.space)
                stdComplexTwoTorus.mk z) u =
              mfderiv 𝓘(ℝ, stdComplexTwoTorus.space) 𝓘(ℝ, stdComplexTwoTorus.space)
                stdComplexTwoTorus.mk z v :=
      Submodule.mem_map
    rw [hmap]
    exact ⟨fun hv ↦ ⟨v, hv, rfl⟩, fun ⟨_, hu, huv⟩ ↦ hinv.injective huv ▸ hu⟩
  have hlocal (z : stdComplexTwoTorus.space) :
      ∃ Φ : PartialDiffeomorph 𝓘(ℝ, stdComplexTwoTorus.space) 𝓘(ℝ, stdComplexTwoTorus.space)
          stdComplexTwoTorus.space stdComplexTwoTorus ∞,
        z ∈ Φ.source ∧ EqOn Φ stdComplexTwoTorus.mk Φ.source := by
    let hloc := isLocalDiffeomorph_complexTorus_mk_real stdComplexTwoTorus z
    refine ⟨hloc.localInverse.symm, hloc.localInverse_mem_target, fun w hw ↦ ?_⟩
    have hrinv := hloc.localInverse_right_inv (hloc.localInverse.map_target hw)
    rwa [hloc.localInverse.right_inv hw, eq_comm] at hrinv
  have hsmooth : IsContMDiffDistribution 𝓘(ℝ, stdComplexTwoTorus.space) ∞
      (Module.finrank ℝ S) D := by
    rw [isContMDiffDistribution_iff]; intro x
    obtain ⟨z, rfl⟩ := stdComplexTwoTorus.mk_surjective x
    obtain ⟨U, hU, hzU, X, hX⟩ := isContMDiffDistribution_iff.1 hF_up.isContMDiffDistribution z
    obtain ⟨Φ, hzΦ, hΦeq⟩ := hlocal z
    have hDeq : ∀ y ∈ Φ.target,
        D y = (hF_up.distribution (Φ.symm y)).comap
          (mfderivWithin 𝓘(ℝ, stdComplexTwoTorus.space) 𝓘(ℝ, stdComplexTwoTorus.space)
            Φ.symm Φ.symm.source y).toLinearMap := fun y hy ↦ by
      have hmkz : stdComplexTwoTorus.mk (Φ.symm y) = y :=
        (hΦeq (Φ.map_target hy)).symm.trans (Φ.right_inv hy)
      have hcomp_eq : stdComplexTwoTorus.mk ∘ Φ.symm =ᶠ[𝓝 y] id := by
        filter_upwards [Φ.open_target.mem_nhds hy] with w hw
        exact (hΦeq (Φ.map_target hw)).symm.trans (Φ.right_inv hw)
      have htot := (mfderiv_comp y
          ((isLocalDiffeomorph_complexTorus_mk_real
            stdComplexTwoTorus).contMDiff.mdifferentiableAt (by simp))
          (Φ.symm.mdifferentiableAt (by simp) hy)).symm.trans
        (hcomp_eq.mfderiv_eq.trans mfderiv_id)
      rw [Φ.symm.mfderivWithin_source hy]; ext w
      rw [Submodule.mem_comap, ContinuousLinearMap.coe_coe, hiff (Φ.symm y)]
      have hval : mfderiv 𝓘(ℝ, stdComplexTwoTorus.space) 𝓘(ℝ, stdComplexTwoTorus.space)
          stdComplexTwoTorus.mk (Φ.symm y)
          (mfderiv 𝓘(ℝ, stdComplexTwoTorus.space) 𝓘(ℝ, stdComplexTwoTorus.space) Φ.symm y w) =
          ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, stdComplexTwoTorus.space) y) w :=
        congrArg (fun L ↦ L w) htot
      set x₀ := Φ.symm y; clear_value x₀; subst hmkz; rw [hval]; rfl
    have hframe := hX.comap_mfderivWithin Φ.symm (by simp)
    refine ⟨Φ.target ∩ Φ.symm ⁻¹' U, Φ.toOpenPartialHomeomorph.symm.isOpen_inter_preimage hU,
      ⟨hΦeq hzΦ ▸ Φ.map_source hzΦ, by simpa [← hΦeq hzΦ, Φ.left_inv hzΦ] using hzU⟩,
      fun i ↦ VectorField.mpullbackWithin 𝓘(ℝ, stdComplexTwoTorus.space)
        𝓘(ℝ, stdComplexTwoTorus.space) Φ.symm (X i) Φ.symm.source,
      ⟨hframe.contMDiffOn, fun hy ↦ hframe.linearIndependent hy,
        fun {y} hy ↦ hDeq y hy.1 ▸ hframe.span_eq hy⟩⟩
  have hinv : IsInvolutiveDistribution 𝓘(ℝ, stdComplexTwoTorus.space) D := by
    rw [isInvolutiveDistribution_iff]; intro U hU V W hV hW hVD hWD x hx
    obtain ⟨z, rfl⟩ := stdComplexTwoTorus.mk_surjective x
    obtain ⟨Φ, hzΦ, hΦeq⟩ := hlocal z
    have hOn := Φ.isInvolutiveDistributionOn
      (hF_up.isInvolutiveDistribution.isInvolutiveDistributionOn Φ.source) (by simp)
      fun w hw v ↦ by
        have hfeq : Φ =ᶠ[𝓝 w] stdComplexTwoTorus.mk := by
          filter_upwards [Φ.open_source.mem_nhds hw] with a ha; exact hΦeq ha
        rw [hfeq.mfderiv_eq, hΦeq hw]
        exact hiff w v
    exact hOn.mlieBracket_mem (hU.inter Φ.open_target) Set.inter_subset_right
      (hV.mono Set.inter_subset_left) (hW.mono Set.inter_subset_left)
      (fun y hy ↦ hVD y hy.1) (fun y hy ↦ hWD y hy.1) ⟨hx, hΦeq hzΦ ▸ Φ.map_source hzΦ⟩
  exact ⟨by simp, D, hS ▸ hsmooth, hinv⟩

private def stdComplexTwoTorusCoordSub (j : Fin 2) : Submodule ℝ stdComplexTwoTorus.space :=
  LinearMap.ker (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℂ) j)

private theorem finrank_stdComplexTwoTorusCoordSub (j : Fin 2) :
    Module.finrank ℝ (stdComplexTwoTorusCoordSub j) = 2 := by
  fin_cases j
  · let e : stdComplexTwoTorusCoordSub 0 ≃ₗ[ℝ] ℂ :=
      { toFun v := (v.1 : Fin 2 → ℂ) 1
        invFun z := ⟨(![0, z] : Fin 2 → ℂ), rfl⟩
        left_inv v := Subtype.ext <| funext fun i ↦ by
          fin_cases i
          · exact (show (v.1 : Fin 2 → ℂ) 0 = 0 from LinearMap.mem_ker.1 v.2).symm
          · rfl
        right_inv _ := rfl
        map_add' _ _ := rfl
        map_smul' _ _ := rfl }
    change Module.finrank ℝ (stdComplexTwoTorusCoordSub 0) = 2
    rw [e.finrank_eq, Complex.finrank_real_complex]
  · let e : stdComplexTwoTorusCoordSub 1 ≃ₗ[ℝ] ℂ :=
      { toFun v := (v.1 : Fin 2 → ℂ) 0
        invFun z := ⟨(![z, 0] : Fin 2 → ℂ), rfl⟩
        left_inv v := Subtype.ext <| funext fun i ↦ by
          fin_cases i
          · rfl
          · exact (show (v.1 : Fin 2 → ℂ) 1 = 0 from LinearMap.mem_ker.1 v.2).symm
        right_inv _ := rfl
        map_add' _ _ := rfl
        map_smul' _ _ := rfl }
    change Module.finrank ℝ (stdComplexTwoTorusCoordSub 1) = 2
    rw [e.finrank_eq, Complex.finrank_real_complex]

/-- First descended Lagrangian foliation (`v 1 = 0`) on `stdComplexTwoTorus`. -/
public def stdComplexTwoTorusLagFoliation₁ :
    Foliation 𝓘(ℝ, stdComplexTwoTorus.space) ∞ stdComplexTwoTorus 2 :=
  stdComplexTwoTorusFoliationOfSubmodule (stdComplexTwoTorusCoordSub 1)
    (finrank_stdComplexTwoTorusCoordSub 1)

/-- Second descended Lagrangian foliation (`v 0 = 0`) on `stdComplexTwoTorus`. -/
public def stdComplexTwoTorusLagFoliation₂ :
    Foliation 𝓘(ℝ, stdComplexTwoTorus.space) ∞ stdComplexTwoTorus 2 :=
  stdComplexTwoTorusFoliationOfSubmodule (stdComplexTwoTorusCoordSub 0)
    (finrank_stdComplexTwoTorusCoordSub 0)

private theorem stdComplexTwoTorusFoliationOfSubmodule_distribution_mk
    (S : Submodule ℝ stdComplexTwoTorus.space) (hS : Module.finrank ℝ S = 2)
    (z : stdComplexTwoTorus.space) :
    (stdComplexTwoTorusFoliationOfSubmodule S hS).distribution (stdComplexTwoTorus.mk z) =
      S.map (mfderiv 𝓘(ℝ, stdComplexTwoTorus.space) 𝓘(ℝ, stdComplexTwoTorus.space)
        stdComplexTwoTorus.mk z).toLinearMap := by
  dsimp only [stdComplexTwoTorusFoliationOfSubmodule]
  set z₀ := (stdComplexTwoTorus.mk_surjective (stdComplexTwoTorus.mk z)).choose
  have hz₀ := (stdComplexTwoTorus.mk_surjective (stdComplexTwoTorus.mk z)).choose_spec
  have hmem : z₀ - z ∈ stdComplexTwoTorus.lattice := stdComplexTwoTorus.mk_eq_mk_iff.mp hz₀
  have heq : z₀ = z + (z₀ - z) := by abel
  rw [heq, complexTorus_mfderiv_mk_add stdComplexTwoTorus z ⟨z₀ - z, hmem⟩]; rfl

/-- Characterization of the tangent distribution of `stdComplexTwoTorusLagFoliation₁`
(`v 1 = 0`). -/
public theorem mem_stdComplexTwoTorusLagFoliation₁_distribution_mk (z : stdComplexTwoTorus.space)
    (v : TangentSpace 𝓘(ℝ, stdComplexTwoTorus.space) (stdComplexTwoTorus.mk z)) :
    v ∈ stdComplexTwoTorusLagFoliation₁.distribution (stdComplexTwoTorus.mk z) ↔
      ∃ u : stdComplexTwoTorus.space, (u : Fin 2 → ℂ) 1 = 0 ∧
        mfderiv 𝓘(ℝ, stdComplexTwoTorus.space) 𝓘(ℝ, stdComplexTwoTorus.space)
          stdComplexTwoTorus.mk z u = v := by
  rw [stdComplexTwoTorusLagFoliation₁, stdComplexTwoTorusFoliationOfSubmodule_distribution_mk]
  exact Submodule.mem_map

/-- Characterization of the tangent distribution of `stdComplexTwoTorusLagFoliation₂`
(`v 0 = 0`). -/
public theorem mem_stdComplexTwoTorusLagFoliation₂_distribution_mk (z : stdComplexTwoTorus.space)
    (v : TangentSpace 𝓘(ℝ, stdComplexTwoTorus.space) (stdComplexTwoTorus.mk z)) :
    v ∈ stdComplexTwoTorusLagFoliation₂.distribution (stdComplexTwoTorus.mk z) ↔
      ∃ u : stdComplexTwoTorus.space, (u : Fin 2 → ℂ) 0 = 0 ∧
        mfderiv 𝓘(ℝ, stdComplexTwoTorus.space) 𝓘(ℝ, stdComplexTwoTorus.space)
          stdComplexTwoTorus.mk z u = v := by
  rw [stdComplexTwoTorusLagFoliation₂, stdComplexTwoTorusFoliationOfSubmodule_distribution_mk]
  exact Submodule.mem_map

/-- `(stdComplexTwoTorusLagFoliation₁, stdComplexTwoTorusLagFoliation₂)` is an explicit
bi-Lagrangian pair for `Re(dz₀ ∧ dz₁)` on `stdComplexTwoTorus`. -/
public theorem isBiLagrangian_stdComplexTwoTorus_re :
    SymplecticGeometry.IsBiLagrangian
      isSymplectic_re_im_stdComplexTwoTorus.1.isNondegenerate
      stdComplexTwoTorusLagFoliation₁ stdComplexTwoTorusLagFoliation₂ := by
  refine SymplecticGeometry.IsBiLagrangian.of_isIsotropic_of_isCompl _ _ _
    (fun x ↦ ?_) (fun x ↦ ?_) (fun x ↦ ?_)
  · obtain ⟨z, rfl⟩ := stdComplexTwoTorus.mk_surjective x
    rw [SymplecticForm.isIsotropic_iff, stdComplexTwoTorusLagFoliation₁,
      stdComplexTwoTorusFoliationOfSubmodule_distribution_mk]
    rintro _ ⟨u, hu, rfl⟩ _ ⟨w, hw, rfl⟩
    rw [SmoothTwoForm.IsNondegenerate.symplecticFormAt_apply, SmoothBundleForm.eval₂_apply,
      SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply]
    change (stdComplexTwoTorusSmoothTwoForm.1 (stdComplexTwoTorus.mk z)
      ![mfderiv 𝓘(ℝ, stdComplexTwoTorus.space) 𝓘(ℝ, stdComplexTwoTorus.space)
          stdComplexTwoTorus.mk z u,
        mfderiv 𝓘(ℝ, stdComplexTwoTorus.space) 𝓘(ℝ, stdComplexTwoTorus.space)
          stdComplexTwoTorus.mk z w]).re = 0
    rw [stdComplexTwoTorusSmoothTwoForm_descend_eval z u w]
    simp [show (u : Fin 2 → ℂ) 1 = 0 from hu, show (w : Fin 2 → ℂ) 1 = 0 from hw]
  · obtain ⟨z, rfl⟩ := stdComplexTwoTorus.mk_surjective x
    rw [SymplecticForm.isIsotropic_iff, stdComplexTwoTorusLagFoliation₂,
      stdComplexTwoTorusFoliationOfSubmodule_distribution_mk]
    rintro _ ⟨u, hu, rfl⟩ _ ⟨w, hw, rfl⟩
    rw [SmoothTwoForm.IsNondegenerate.symplecticFormAt_apply, SmoothBundleForm.eval₂_apply,
      SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply]
    change (stdComplexTwoTorusSmoothTwoForm.1 (stdComplexTwoTorus.mk z)
      ![mfderiv 𝓘(ℝ, stdComplexTwoTorus.space) 𝓘(ℝ, stdComplexTwoTorus.space)
          stdComplexTwoTorus.mk z u,
        mfderiv 𝓘(ℝ, stdComplexTwoTorus.space) 𝓘(ℝ, stdComplexTwoTorus.space)
          stdComplexTwoTorus.mk z w]).re = 0
    rw [stdComplexTwoTorusSmoothTwoForm_descend_eval z u w]
    simp [show (u : Fin 2 → ℂ) 0 = 0 from hu, show (w : Fin 2 → ℂ) 0 = 0 from hw]
  · obtain ⟨z, rfl⟩ := stdComplexTwoTorus.mk_surjective x
    rw [stdComplexTwoTorusLagFoliation₁, stdComplexTwoTorusLagFoliation₂,
      stdComplexTwoTorusFoliationOfSubmodule_distribution_mk,
      stdComplexTwoTorusFoliationOfSubmodule_distribution_mk]
    have hinv := (isLocalDiffeomorph_complexTorus_mk_real stdComplexTwoTorus).isInvertible_mfderiv
      (by simp) z
    let e : stdComplexTwoTorus.space ≃ₗ[ℝ]
        TangentSpace 𝓘(ℝ, stdComplexTwoTorus.space) (stdComplexTwoTorus.mk z) :=
      LinearEquiv.ofBijective
        (mfderiv 𝓘(ℝ, stdComplexTwoTorus.space) 𝓘(ℝ, stdComplexTwoTorus.space)
          stdComplexTwoTorus.mk z).toLinearMap ⟨hinv.injective, hinv.surjective⟩
    have hc : IsCompl (stdComplexTwoTorusCoordSub 1) (stdComplexTwoTorusCoordSub 0) := by
      rw [isCompl_iff, disjoint_iff, codisjoint_iff]
      refine ⟨Submodule.ext fun v ↦ ?_, Submodule.ext fun v ↦ ?_⟩
      · simp only [Submodule.mem_inf, Submodule.mem_bot]
        refine ⟨fun ⟨h1, h0⟩ ↦ ?_, fun h ↦ by simp [h]⟩
        change (v : Fin 2 → ℂ) = 0; funext i; fin_cases i
        · exact h0
        · exact h1
      · simp only [Submodule.mem_top, iff_true]
        have hvsum : (![(v : Fin 2 → ℂ) 0, 0] : Fin 2 → ℂ) + ![0, (v : Fin 2 → ℂ) 1] = v :=
          funext fun i ↦ by fin_cases i <;> simp
        exact Submodule.mem_sup.mpr ⟨(![(v : Fin 2 → ℂ) 0, 0] : Fin 2 → ℂ), rfl,
          (![0, (v : Fin 2 → ℂ) 1] : Fin 2 → ℂ), rfl, hvsum⟩
    exact hc.map (Submodule.orderIsoMapComap e)

/-- Signature-`(2, 2)` para-Kähler metric on `(stdComplexTwoTorus, Re(dz₀ ∧ dz₁))`. -/
public def stdComplexTwoTorusParaKahlerMetric :
    ContMDiffNondegenerateMetric
      (I := 𝓘(ℝ, stdComplexTwoTorus.space)) (M := stdComplexTwoTorus) :=
  paraKahlerMetricOfBiLagrangian isBiLagrangian_stdComplexTwoTorus_re
    isSymplectic_re_im_stdComplexTwoTorus.1.isClosed

/-- Evaluation of `stdComplexTwoTorusParaKahlerMetric` on tangent vectors. -/
@[simp, grind =]
public theorem stdComplexTwoTorusParaKahlerMetric_apply (x : stdComplexTwoTorus)
    (u v : TangentSpace 𝓘(ℝ, stdComplexTwoTorus.space) x) :
    stdComplexTwoTorusParaKahlerMetric x u v =
      SmoothBundleForm.eval₂
        (SmoothForm.mapCoeff Complex.reCLM stdComplexTwoTorusHolomorphicTwoForm.1.1) x u
        (isBiLagrangian_stdComplexTwoTorus_re.toSmoothSplitComplexStructure x v) :=
  paraKahlerMetricOfBiLagrangian_apply _ _ x u v

/-- `stdComplexTwoTorusParaKahlerMetric` satisfies `IsParaKahlerMetric`. -/
public theorem isParaKahlerMetric_stdComplexTwoTorus :
    IsParaKahlerMetric stdComplexTwoTorusParaKahlerMetric
      isBiLagrangian_stdComplexTwoTorus_re.toSmoothSplitComplexStructure :=
  isParaKahlerMetric_paraKahlerMetricOfBiLagrangian _ _

/-- `stdComplexTwoTorusParaKahlerMetric` has neutral split signature `(2, 2)` everywhere. -/
public theorem signature_stdComplexTwoTorusParaKahlerMetric (x : stdComplexTwoTorus) :
    stdComplexTwoTorusParaKahlerMetric.signature x = (2, 2) := by
  rw [isParaKahlerMetric_stdComplexTwoTorus.signature_eq x]
  have hfin : Module.finrank ℝ stdComplexTwoTorus.space = 4 := by
    change Module.finrank ℝ (Fin 2 → ℂ) = 4
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_fin,
      Complex.finrank_real_complex]
    norm_num
  rw [hfin]

/-- `stdComplexTwoTorus` is not simply connected. -/
public theorem not_simplyConnectedSpace_stdComplexTwoTorus :
    ¬ SimplyConnectedSpace stdComplexTwoTorus :=
  not_simplyConnectedSpace_complexTorus stdComplexTwoTorus
    (by rw [dim_stdComplexTwoTorus]; decide)

/-- `stdComplexTwoTorus` fails `IsCompactHyperkahler` because it is not simply connected. -/
public theorem not_isCompactHyperkahler_stdComplexTwoTorus :
    ¬ ComplexManifold.IsCompactHyperkahler stdComplexTwoTorus.space stdComplexTwoTorus :=
  not_isCompactHyperkahler_complexTorus stdComplexTwoTorus

end StandardComplexTwoTorus

end PaperLib.Geometry.Kahler.KodairaHyperkahlerInterop
