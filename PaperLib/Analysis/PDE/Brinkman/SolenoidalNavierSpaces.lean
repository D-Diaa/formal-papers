/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.EllipticBoundarySystems.BoundaryTrace
public import PaperLib.Analysis.EllipticBoundarySystems.DomainRegularity
public import PaperLib.Analysis.EllipticBoundarySystems.VectorSobolev
public import PaperLib.Analysis.PDE.IncompressibleFluid
public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic

import PaperLib.Analysis.EllipticBoundarySystems.KornInequalityProof
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Distribution.TestFunction.Integral
import TauCeti.MeasureTheory.Function.L2Space

/-!
# Solenoidal Velocity Spaces, Helmholtz--Leray Projection, and Navier-Slip Bilinear Form

Canonical Hilbert-space infrastructure for incompressible viscous flow with Navier-slip boundary
conditions on open Euclidean domains `Ω ⊆ ℝ^d`, built directly over `TauCeti.PDE.SobolevH1Vec`,
`TauCeti.PDE.sobolevH1VecValueL`, `TauCeti.PDE.sobolevGradL`, `TauCeti.PDE.sobolevSymmStrainL`,
`TauCeti.PDE.vecFrontierTraceEuclidL`, `TauCeti.PDE.pointwiseDiv`, and `Mathlib`'s
`Submodule.orthogonalProjectionOnto`, proved entirely under standard Lean axioms.

## Main declarations

* Solenoidal `L²` space `H(Ω)`: `VecL2`, `SurfaceVecL2Comp`, `MatL2`, `testFieldToVecL2`,
  `vecL2ToFun`, `smoothCompactSolenoidalSet`, `smoothCompactSolenoidalSubmodule`,
  `solenoidalL2Submodule`, `SolenoidalL2`, `solenoidalL2SubtypeL`, and weak divergence-freeness
  `isWeakDivergenceFreeOn_of_mem_solenoidalL2Submodule`.
* Helmholtz--Leray projection: `helmholtzLerayProjL`, `norm_helmholtzLerayProjL_le`,
  `helmholtzLerayProjL_idempotent`, `inner_helmholtzLerayProjL_left`,
  `inner_sub_helmholtzLerayProjL_eq_zero`.
* Solenoidal `H¹` space `V(Ω)`: `solenoidalH1Submodule`, `SolenoidalH1`, `solenoidalH1InclL`,
  `solenoidalH1ToL2L`, `solenoidalH1GradL`, `solenoidalH1StrainL`, `solenoidalH1TraceL`,
  `norm_solenoidalH1_sq_eq`, and `korn_second_inequality_solenoidalH1`.
* Normal/tangential boundary decomposition: `normalComponent`, `tangentialComponent`,
  `normalComponentL`, `tangentialComponentL`, Pythagorean and idempotence identities.
* Navier-slip bilinear form: `navierSlipBilinForm`, symmetry, non-negativity, and coercivity
  `navierSlipBilinForm_add_l2_coercive`.
* Non-degenerate witnesses: `unitBallOpens2D`, `radialVortexTestField`,
  `radialVortexSolenoidalL2`, `helmholtzLerayProjL_radialVortex`, and
  `normal_tangential_witness_fin2`.
-/

public section

noncomputable section

namespace BrinkmanPDE

open MeasureTheory Metric Set TopologicalSpace Topology
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal

/-! ### Private Helpers -/

section PrivateHelpers

variable {d : ℕ}

private theorem testFieldComp_memLp {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (φ : 𝓓(Ω, EuclideanSpace ℝ (Fin d))) (i : Fin d) :
    MemLp (fun x ↦ (⇑φ x) i) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
  ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
      φ.contDiff.continuous).memLp_of_hasCompactSupport
    (φ.hasCompactSupport.comp_left (map_zero (EuclideanSpace.proj (𝕜 := ℝ) i)))

private theorem pointwiseDiv_add_testField {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (φ ψ : 𝓓(Ω, EuclideanSpace ℝ (Fin d))) (x : EuclideanSpace ℝ (Fin d)) :
    TauCeti.PDE.pointwiseDiv ⇑(φ + ψ) x =
      TauCeti.PDE.pointwiseDiv ⇑φ x + TauCeti.PDE.pointwiseDiv ⇑ψ x := by
  have hφ : DifferentiableAt ℝ ⇑φ x := φ.contDiff.differentiable (by simp) x
  have hψ : DifferentiableAt ℝ ⇑ψ x := ψ.contDiff.differentiable (by simp) x
  have hcoe : (⇑(φ + ψ) : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) = ⇑φ + ⇑ψ := rfl
  rw [TauCeti.PDE.pointwiseDiv_apply, TauCeti.PDE.pointwiseDiv_apply,
    TauCeti.PDE.pointwiseDiv_apply, hcoe, fderiv_add hφ hψ]
  exact map_add (LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))) _ _

private theorem pointwiseDiv_smul_testField {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (c : ℝ) (φ : 𝓓(Ω, EuclideanSpace ℝ (Fin d))) (x : EuclideanSpace ℝ (Fin d)) :
    TauCeti.PDE.pointwiseDiv ⇑(c • φ) x = c * TauCeti.PDE.pointwiseDiv ⇑φ x := by
  have hφ : DifferentiableAt ℝ ⇑φ x := φ.contDiff.differentiable (by simp) x
  have hcoe : (⇑(c • φ) : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) = c • ⇑φ := rfl
  rw [TauCeti.PDE.pointwiseDiv_apply, TauCeti.PDE.pointwiseDiv_apply, hcoe, fderiv_const_smul hφ c]
  exact map_smul (LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))) c _

private theorem gradTestComp_memLp {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (ψ : 𝓓(Ω, ℝ)) (i : Fin d) :
    MemLp (fun x ↦ (∇ ⇑ψ x) i) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
  have hgrad_cont : Continuous (∇ (⇑ψ : EuclideanSpace ℝ (Fin d) → ℝ)) := by
    have hgrad_eq : ∇ (⇑ψ : EuclideanSpace ℝ (Fin d) → ℝ) =
        fun x ↦ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm (fderiv ℝ ⇑ψ x) := by
      funext x; rw [gradient]
    rw [hgrad_eq]
    exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous.comp
      (ψ.contDiff.continuous_fderiv (by simp))
  have hgrad_supp : HasCompactSupport (∇ (⇑ψ : EuclideanSpace ℝ (Fin d) → ℝ)) := by
    refine HasCompactSupport.of_support_subset_isCompact ψ.hasCompactSupport fun x hx ↦ ?_
    by_contra hnot
    have hzero : (⇑ψ : EuclideanSpace ℝ (Fin d) → ℝ) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) :=
      notMem_tsupport_iff_eventuallyEq.mp hnot
    have hgx : ∇ (⇑ψ : EuclideanSpace ℝ (Fin d) → ℝ) x = 0 := by
      rw [gradient, hzero.fderiv_eq, fderiv_const_apply, map_zero]
    exact hx hgx
  exact ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp hgrad_cont).memLp_of_hasCompactSupport
    (hgrad_supp.comp_left (map_zero (EuclideanSpace.proj (𝕜 := ℝ) i)))

private theorem separableSpace_lp_volume_restrict (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    TopologicalSpace.SeparableSpace
      (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) := by
  have : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  infer_instance

private theorem separableSpace_w1p_volume_restrict (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    TopologicalSpace.SeparableSpace
      (TauCeti.W1p (volume : Measure (EuclideanSpace ℝ (Fin d))) Ω 2) := by
  have : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  have : TopologicalSpace.SeparableSpace
      (TauCeti.Sobolev1JetLp (volume : Measure (EuclideanSpace ℝ (Fin d))) Ω 2) := inferInstance
  have : SecondCountableTopology
      (TauCeti.Sobolev1JetLp (volume : Measure (EuclideanSpace ℝ (Fin d))) Ω 2) :=
    UniformSpace.secondCountable_of_separable _
  infer_instance

private def realInnerBilinL {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H] :
    H →L[ℝ] H →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂
    { toFun := fun x ↦
        { toFun := fun y ↦ ⟪x, y⟫_ℝ
          map_add' := fun y₁ y₂ ↦ inner_add_right x y₁ y₂
          map_smul' := fun c y ↦ by simp [inner_smul_right] }
      map_add' := fun x₁ x₂ ↦ LinearMap.ext fun y ↦ inner_add_left x₁ x₂ y
      map_smul' := fun c x ↦ LinearMap.ext fun y ↦ by simp [inner_smul_left] }
    1 fun x y ↦ by simpa [one_mul] using abs_real_inner_le_norm x y

private theorem sq_eq_add_of_eq {a b c a' b' c' : ℝ}
    (h : a' ^ 2 = b' ^ 2 + c' ^ 2) (ha : a' = a) (hb : b = b') (hc : c = c') :
    a ^ 2 = b ^ 2 + c ^ 2 := by
  rw [← ha, hb, hc]; exact h

private theorem korn_ineq_of_eq {C a b c a' b' c' : ℝ}
    (h : C * a' ^ 2 ≤ b' ^ 2 + c' ^ 2) (ha : a' = a) (hb : b = b') (hc : c = c') :
    C * a ^ 2 ≤ b ^ 2 + c ^ 2 := by
  rw [← ha, hb, hc]; exact h

private theorem exists_coercive_of_korn {α : Type*} {n s l a : α → ℝ}
    (hk : ∃ C : ℝ, 0 < C ∧ ∀ u, C * n u ^ 2 ≤ s u ^ 2 + l u ^ 2)
    (ha : ∀ u, s u ^ 2 ≤ a u) :
    ∃ C : ℝ, 0 < C ∧ ∀ u, C * n u ^ 2 ≤ a u + l u ^ 2 := by
  obtain ⟨C, hC, h⟩ := hk
  exact ⟨C, hC, fun u ↦ (h u).trans (add_le_add_left (ha u) _)⟩

private theorem integrable_finset_sum_aux {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    convert h1.add h2 using 1
    funext x; rw [Finset.sum_insert ha]; rfl

private theorem integral_finset_sum_aux {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := integrable_finset_sum_aux s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hsp : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      funext x; exact Finset.sum_insert ha
    rw [hsp, integral_add h1 h2, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi),
      Finset.sum_insert ha]

end PrivateHelpers

/-! ### Section 1: Vector `L²` Spaces and Solenoidal Subspace `H(Ω)` -/

section SolenoidalL2

variable {d : ℕ}

/-- Componentwise vector-valued `L²(Ω; ℝ^d)` Hilbert space matching the codomain of
`TauCeti.PDE.sobolevH1VecValueL`. -/
abbrev VecL2 (Ω : Opens (EuclideanSpace ℝ (Fin d))) :=
  PiLp 2 (fun _ : Fin d ↦
    Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict
      (Ω : Set (EuclideanSpace ℝ (Fin d)))))

/-- Componentwise matrix-valued `L²(Ω; ℝ^{d×d})` Hilbert space matching the codomain of
`TauCeti.PDE.sobolevGradL` and `TauCeti.PDE.sobolevSymmStrainL`. -/
abbrev MatL2 (Ω : Opens (EuclideanSpace ℝ (Fin d))) :=
  PiLp 2 (fun _ : Fin d ↦ VecL2 Ω)

/-- Componentwise surface `L²(∂Ω, σ_∂; ℝ^d)` Hilbert space matching the codomain of
`TauCeti.PDE.vecFrontierTraceEuclidL`. -/
abbrev SurfaceVecL2Comp (Ω : Opens (EuclideanSpace ℝ (Fin d))) :=
  PiLp 2 (fun _ : Fin d ↦
    Lp ℝ 2 (TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))))

/-- Canonical embedding of a smooth compactly supported test vector field
`φ : 𝓓(Ω, ℝ^d)` into `VecL2 Ω`. -/
def testFieldToVecL2 {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (φ : 𝓓(Ω, EuclideanSpace ℝ (Fin d))) : VecL2 Ω :=
  WithLp.toLp 2 fun i : Fin d ↦ (testFieldComp_memLp φ i).toLp (fun x ↦ (⇑φ x) i)

/-- Almost-everywhere evaluation formula for `testFieldToVecL2`. -/
theorem testFieldToVecL2_apply_ae {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (φ : 𝓓(Ω, EuclideanSpace ℝ (Fin d))) (i : Fin d) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      (testFieldToVecL2 φ i : EuclideanSpace ℝ (Fin d) → ℝ) x = (⇑φ x) i :=
  (testFieldComp_memLp φ i).coeFn_toLp

/-- `testFieldToVecL2` maps `0` to `0`. -/
@[simp]
theorem testFieldToVecL2_zero (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    testFieldToVecL2 (0 : 𝓓(Ω, EuclideanSpace ℝ (Fin d))) = 0 := by
  refine PiLp.ext fun i ↦ Lp.ext ?_
  filter_upwards [testFieldToVecL2_apply_ae (0 : 𝓓(Ω, EuclideanSpace ℝ (Fin d))) i,
    Lp.coeFn_zero ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))] with x hx h0
  rw [hx, PiLp.zero_apply, h0]; rfl

/-- `testFieldToVecL2` is additive. -/
@[simp]
theorem testFieldToVecL2_add {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (φ ψ : 𝓓(Ω, EuclideanSpace ℝ (Fin d))) :
    testFieldToVecL2 (φ + ψ) = testFieldToVecL2 φ + testFieldToVecL2 ψ := by
  refine PiLp.ext fun i ↦ Lp.ext ?_
  filter_upwards [testFieldToVecL2_apply_ae (φ + ψ) i, testFieldToVecL2_apply_ae φ i,
    testFieldToVecL2_apply_ae ψ i,
    Lp.coeFn_add (testFieldToVecL2 φ i) (testFieldToVecL2 ψ i)] with x hφψ hφ hψ hadd
  rw [hφψ, PiLp.add_apply, hadd, Pi.add_apply, hφ, hψ]; rfl

/-- `testFieldToVecL2` is homogeneous under real scalar multiplication. -/
@[simp]
theorem testFieldToVecL2_smul {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (c : ℝ) (φ : 𝓓(Ω, EuclideanSpace ℝ (Fin d))) :
    testFieldToVecL2 (c • φ) = c • testFieldToVecL2 φ := by
  refine PiLp.ext fun i ↦ Lp.ext ?_
  filter_upwards [testFieldToVecL2_apply_ae (c • φ) i, testFieldToVecL2_apply_ae φ i,
    Lp.coeFn_smul c (testFieldToVecL2 φ i)] with x hcφ hφ hsmul
  rw [hcφ, PiLp.smul_apply, hsmul, Pi.smul_apply, hφ]; rfl

/-- Pointwise vector-valued representative of an element `u : VecL2 Ω`. -/
def vecL2ToFun {Ω : Opens (EuclideanSpace ℝ (Fin d))} (u : VecL2 Ω)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i : Fin d ↦ (u i : EuclideanSpace ℝ (Fin d) → ℝ) x

/-- Definitional formula for `vecL2ToFun`. -/
theorem vecL2ToFun_def {Ω : Opens (EuclideanSpace ℝ (Fin d))} (u : VecL2 Ω) :
    vecL2ToFun u =
      fun x ↦ WithLp.toLp 2 (fun i : Fin d ↦ (u i : EuclideanSpace ℝ (Fin d) → ℝ) x) := by rfl

/-- Coordinate evaluation of `vecL2ToFun`. -/
@[simp]
theorem vecL2ToFun_apply {Ω : Opens (EuclideanSpace ℝ (Fin d))} (u : VecL2 Ω)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    vecL2ToFun u x i = (u i : EuclideanSpace ℝ (Fin d) → ℝ) x := by rfl

/-- The pointwise representative `vecL2ToFun u` belongs to `L²(Ω; ℝ^d)`. -/
theorem memLp_vecL2ToFun {Ω : Opens (EuclideanSpace ℝ (Fin d))} (u : VecL2 Ω) :
    MemLp (vecL2ToFun u) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
  have hsm : AEStronglyMeasurable (vecL2ToFun u)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by
    have hsum_eq : vecL2ToFun u = fun x ↦
        ∑ i : Fin d, (u i : EuclideanSpace ℝ (Fin d) → ℝ) x •
          EuclideanSpace.single i (1 : ℝ) := by
      funext x
      refine PiLp.ext fun j ↦ ?_
      rw [vecL2ToFun_apply]
      have hcoord := map_sum (EuclideanSpace.proj (𝕜 := ℝ) j)
        (fun i : Fin d ↦ (u i : EuclideanSpace ℝ (Fin d) → ℝ) x •
          EuclideanSpace.single i (1 : ℝ)) Finset.univ
      change _ = EuclideanSpace.proj (𝕜 := ℝ) j _
      rw [hcoord]
      simp [EuclideanSpace.single]
    rw [hsum_eq]
    convert Finset.aestronglyMeasurable_sum Finset.univ fun i _ ↦
      (Lp.aestronglyMeasurable (u i)).smul_const (EuclideanSpace.single i (1 : ℝ)) using 1
    funext x; rw [Finset.sum_apply]
  refine (memLp_two_iff_integrable_sq_norm hsm).mpr ?_
  have hsq : (fun x ↦ ‖vecL2ToFun u x‖ ^ 2) =
      fun x ↦ ∑ i : Fin d, ‖(u i : EuclideanSpace ℝ (Fin d) → ℝ) x‖ ^ 2 := by
    funext x; rw [PiLp.norm_sq_eq_of_L2]; rfl
  rw [hsq]
  exact integrable_finset_sum_aux Finset.univ fun i _ ↦ by
    simpa [Real.norm_eq_abs, sq_abs] using (Lp.memLp (u i)).integrable_sq

/-- `vecL2ToFun (testFieldToVecL2 φ)` agrees with `φ` almost everywhere on `Ω`. -/
theorem vecL2ToFun_testFieldToVecL2_ae {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (φ : 𝓓(Ω, EuclideanSpace ℝ (Fin d))) :
    vecL2ToFun (testFieldToVecL2 φ) =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
      ⇑φ := by
  filter_upwards [ae_all_iff.mpr fun i ↦ testFieldToVecL2_apply_ae φ i] with x hx
  exact PiLp.ext fun i ↦ hx i

/-- The set of `L²(Ω; ℝ^d)` classes represented by smooth compactly supported divergence-free
test vector fields on `Ω`. -/
def smoothCompactSolenoidalSet (Ω : Opens (EuclideanSpace ℝ (Fin d))) : Set (VecL2 Ω) :=
  { u : VecL2 Ω |
    ∃ φ : 𝓓(Ω, EuclideanSpace ℝ (Fin d)),
      (∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))), TauCeti.PDE.pointwiseDiv ⇑φ x = 0) ∧
      u = testFieldToVecL2 φ }

/-- Definitional formula for `smoothCompactSolenoidalSet`. -/
theorem smoothCompactSolenoidalSet_def (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    smoothCompactSolenoidalSet Ω =
      { u : VecL2 Ω |
        ∃ φ : 𝓓(Ω, EuclideanSpace ℝ (Fin d)),
          (∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))), TauCeti.PDE.pointwiseDiv ⇑φ x = 0) ∧
          u = testFieldToVecL2 φ } := by rfl

/-- Membership characterization for `smoothCompactSolenoidalSet`. -/
@[simp]
theorem mem_smoothCompactSolenoidalSet_iff (Ω : Opens (EuclideanSpace ℝ (Fin d))) (u : VecL2 Ω) :
    u ∈ smoothCompactSolenoidalSet Ω ↔
      ∃ φ : 𝓓(Ω, EuclideanSpace ℝ (Fin d)),
        (∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))), TauCeti.PDE.pointwiseDiv ⇑φ x = 0) ∧
        u = testFieldToVecL2 φ := by exact Iff.rfl

/-- Zero belongs to `smoothCompactSolenoidalSet Ω`. -/
theorem zero_mem_smoothCompactSolenoidalSet (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    (0 : VecL2 Ω) ∈ smoothCompactSolenoidalSet Ω :=
  ⟨0, fun x _ ↦ TauCeti.PDE.pointwiseDiv_zero x, (testFieldToVecL2_zero Ω).symm⟩

/-- `smoothCompactSolenoidalSet Ω` is closed under addition. -/
theorem add_mem_smoothCompactSolenoidalSet {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {u v : VecL2 Ω} (hu : u ∈ smoothCompactSolenoidalSet Ω)
    (hv : v ∈ smoothCompactSolenoidalSet Ω) :
    u + v ∈ smoothCompactSolenoidalSet Ω := by
  rcases hu with ⟨φ, hφ, rfl⟩; rcases hv with ⟨ψ, hψ, rfl⟩
  refine ⟨φ + ψ, fun x hx ↦ ?_, (testFieldToVecL2_add φ ψ).symm⟩
  rw [pointwiseDiv_add_testField, hφ x hx, hψ x hx, add_zero]

/-- `smoothCompactSolenoidalSet Ω` is closed under real scalar multiplication. -/
theorem smul_mem_smoothCompactSolenoidalSet {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (c : ℝ) {u : VecL2 Ω} (hu : u ∈ smoothCompactSolenoidalSet Ω) :
    c • u ∈ smoothCompactSolenoidalSet Ω := by
  rcases hu with ⟨φ, hφ, rfl⟩
  refine ⟨c • φ, fun x hx ↦ ?_, (testFieldToVecL2_smul c φ).symm⟩
  rw [pointwiseDiv_smul_testField, hφ x hx, mul_zero]

/-- The linear subspace of `VecL2 Ω` formed by smooth compactly supported divergence-free
test vector fields on `Ω`. -/
def smoothCompactSolenoidalSubmodule (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    Submodule ℝ (VecL2 Ω) where
  carrier := smoothCompactSolenoidalSet Ω
  zero_mem' := zero_mem_smoothCompactSolenoidalSet Ω
  add_mem' := add_mem_smoothCompactSolenoidalSet
  smul_mem' := smul_mem_smoothCompactSolenoidalSet

/-- Carrier equality for `smoothCompactSolenoidalSubmodule`. -/
theorem smoothCompactSolenoidalSubmodule_def (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    (smoothCompactSolenoidalSubmodule Ω : Set (VecL2 Ω)) = smoothCompactSolenoidalSet Ω := by rfl

/-- Membership characterization for `smoothCompactSolenoidalSubmodule`. -/
@[simp]
theorem mem_smoothCompactSolenoidalSubmodule_iff (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (u : VecL2 Ω) :
    u ∈ smoothCompactSolenoidalSubmodule Ω ↔ u ∈ smoothCompactSolenoidalSet Ω := by exact Iff.rfl

/-- The solenoidal `L²` subspace `H(Ω)` defined as the `L²(Ω; ℝ^d)` closure of smooth compactly
supported divergence-free vector fields. -/
def solenoidalL2Submodule (Ω : Opens (EuclideanSpace ℝ (Fin d))) : Submodule ℝ (VecL2 Ω) :=
  (smoothCompactSolenoidalSubmodule Ω).topologicalClosure

/-- Definitional formula for `solenoidalL2Submodule`. -/
theorem solenoidalL2Submodule_def (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    solenoidalL2Submodule Ω = (smoothCompactSolenoidalSubmodule Ω).topologicalClosure := by rfl

/-- `solenoidalL2Submodule Ω` is a closed subspace of `VecL2 Ω`. -/
theorem isClosed_solenoidalL2Submodule (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    IsClosed (solenoidalL2Submodule Ω : Set (VecL2 Ω)) :=
  Submodule.isClosed_topologicalClosure (smoothCompactSolenoidalSubmodule Ω)

/-- Every smooth compactly supported solenoidal field lies in `solenoidalL2Submodule Ω`. -/
theorem smoothCompactSolenoidalSubmodule_le_solenoidalL2Submodule
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    smoothCompactSolenoidalSubmodule Ω ≤ solenoidalL2Submodule Ω :=
  Submodule.le_topologicalClosure (smoothCompactSolenoidalSubmodule Ω)

/-- Every smooth compactly supported divergence-free test field embeds into
`solenoidalL2Submodule Ω`. -/
theorem testFieldToVecL2_mem_solenoidalL2Submodule {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (φ : 𝓓(Ω, EuclideanSpace ℝ (Fin d)))
    (hdiv : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))), TauCeti.PDE.pointwiseDiv ⇑φ x = 0) :
    testFieldToVecL2 φ ∈ solenoidalL2Submodule Ω :=
  smoothCompactSolenoidalSubmodule_le_solenoidalL2Submodule Ω ⟨φ, hdiv, rfl⟩

/-- The Hilbert space `H(Ω)` of `L²`-solenoidal velocity fields on `Ω`. -/
abbrev SolenoidalL2 (Ω : Opens (EuclideanSpace ℝ (Fin d))) := solenoidalL2Submodule Ω

/-- `SolenoidalL2 Ω` is a complete Hilbert space. -/
instance instCompleteSpaceSolenoidalL2 (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    CompleteSpace (SolenoidalL2 Ω) :=
  (isClosed_solenoidalL2Submodule Ω).completeSpace_coe

/-- `SolenoidalL2 Ω` is separable. -/
instance instSeparableSpaceSolenoidalL2 (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    TopologicalSpace.SeparableSpace (SolenoidalL2 Ω) := by
  have := separableSpace_lp_volume_restrict Ω
  have : TopologicalSpace.SeparableSpace (VecL2 Ω) := inferInstance
  have : SecondCountableTopology (VecL2 Ω) := UniformSpace.secondCountable_of_separable _
  infer_instance

/-- Canonical isometric inclusion `SolenoidalL2 Ω →L[ℝ] VecL2 Ω`. -/
def solenoidalL2SubtypeL (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    SolenoidalL2 Ω →L[ℝ] VecL2 Ω :=
  (solenoidalL2Submodule Ω).subtypeL

/-- Definitional formula for `solenoidalL2SubtypeL`. -/
theorem solenoidalL2SubtypeL_def (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    solenoidalL2SubtypeL Ω = (solenoidalL2Submodule Ω).subtypeL := by rfl

/-- Evaluation of `solenoidalL2SubtypeL`. -/
@[simp]
theorem solenoidalL2SubtypeL_apply (Ω : Opens (EuclideanSpace ℝ (Fin d))) (u : SolenoidalL2 Ω) :
    solenoidalL2SubtypeL Ω u = (u : VecL2 Ω) := by rfl

/-- `solenoidalL2SubtypeL` preserves norms. -/
theorem norm_solenoidalL2SubtypeL (Ω : Opens (EuclideanSpace ℝ (Fin d))) (u : SolenoidalL2 Ω) :
    ‖solenoidalL2SubtypeL Ω u‖ = ‖u‖ := by rfl

/-- `solenoidalL2SubtypeL` preserves inner products. -/
theorem inner_solenoidalL2SubtypeL (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (u v : SolenoidalL2 Ω) :
    ⟪solenoidalL2SubtypeL Ω u, solenoidalL2SubtypeL Ω v⟫_ℝ = ⟪u, v⟫_ℝ := by rfl

/-- Every smooth compactly supported divergence-free test field is weakly divergence-free on `Ω`. -/
theorem isWeakDivergenceFreeOn_of_smoothCompactSolenoidal {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (φ : 𝓓(Ω, EuclideanSpace ℝ (Fin d)))
    (hdiv : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))), TauCeti.PDE.pointwiseDiv ⇑φ x = 0) :
    TauCeti.PDE.IsWeakDivergenceFreeOn (volume : Measure (EuclideanSpace ℝ (Fin d))) Ω ⇑φ := by
  have hcl : TauCeti.PDE.IsClassicalDivergenceFreeOn (Ω : Set (EuclideanSpace ℝ (Fin d))) ⇑φ :=
    TauCeti.PDE.isClassicalDivergenceFreeOn_iff.mpr
      ⟨(φ.contDiff.differentiable (by simp)).differentiableOn, hdiv⟩
  exact hcl.isWeakDivergenceFreeOn (φ.contDiff.of_le (by simp)).contDiffOn

/-- Every element `u ∈ solenoidalL2Submodule Ω` is weakly divergence-free on `Ω`. -/
theorem isWeakDivergenceFreeOn_of_mem_solenoidalL2Submodule
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {u : VecL2 Ω} (hu : u ∈ solenoidalL2Submodule Ω) :
    TauCeti.PDE.IsWeakDivergenceFreeOn (volume : Measure (EuclideanSpace ℝ (Fin d))) Ω
      (vecL2ToFun u) := by
  rw [TauCeti.PDE.isWeakDivergenceFreeOn_iff]
  refine ⟨locallyIntegrableOn_of_locallyIntegrable_restrict
    ((memLp_vecL2ToFun u).locallyIntegrable (by norm_num)), fun ψ ↦ ?_⟩
  let g : VecL2 Ω := WithLp.toLp 2 fun i : Fin d ↦
    (gradTestComp_memLp ψ i).toLp (fun x ↦ (∇ ⇑ψ x) i)
  have hinner_eq : ∀ v : VecL2 Ω,
      ⟪v, g⟫_ℝ = ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        ⟪vecL2ToFun v x, ∇ ⇑ψ x⟫_ℝ ∂volume := by
    intro v
    rw [PiLp.inner_apply]
    have hterm : ∀ i : Fin d, ⟪v i, g i⟫_ℝ =
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          (v i : EuclideanSpace ℝ (Fin d) → ℝ) x * (∇ ⇑ψ x) i ∂volume := by
      intro i
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [(gradTestComp_memLp ψ i).coeFn_toLp] with x hx
      simp only [RCLike.inner_apply, conj_trivial]
      change (g i : EuclideanSpace ℝ (Fin d) → ℝ) x * (v i : EuclideanSpace ℝ (Fin d) → ℝ) x = _
      rw [hx, mul_comm]
    simp_rw [hterm]
    rw [← integral_finset_sum_aux Finset.univ]
    · refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [PiLp.inner_apply]
      exact Finset.sum_congr rfl fun i _ ↦ by
        simp only [RCLike.inner_apply, conj_trivial, vecL2ToFun_apply, mul_comm]
    · intro i _
      refine ((Lp.memLp (v i)).integrable_mul (Lp.memLp (g i))).congr ?_
      filter_upwards [(gradTestComp_memLp ψ i).coeFn_toLp] with x hx
      change (v i : EuclideanSpace ℝ (Fin d) → ℝ) x * (g i : EuclideanSpace ℝ (Fin d) → ℝ) x = _
      rw [hx]
  have hzero_on_smooth : ∀ v ∈ smoothCompactSolenoidalSubmodule Ω, ⟪v, g⟫_ℝ = 0 := by
    rintro v ⟨φ, hφ, rfl⟩
    rw [hinner_eq]
    have hcongr : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        ⟪vecL2ToFun (testFieldToVecL2 φ) x, ∇ ⇑ψ x⟫_ℝ ∂volume =
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), ⟪⇑φ x, ∇ ⇑ψ x⟫_ℝ ∂volume := by
      refine integral_congr_ae ?_
      filter_upwards [vecL2ToFun_testFieldToVecL2_ae φ] with x hx; rw [hx]
    rw [hcongr]
    exact (isWeakDivergenceFreeOn_of_smoothCompactSolenoidal φ hφ)
      |>.setIntegral_inner_gradient_eq_zero ψ
  have hclosed : IsClosed {v : VecL2 Ω | ⟪v, g⟫_ℝ = 0} :=
    isClosed_eq (continuous_id.inner continuous_const) continuous_const
  have hu_zero : ⟪u, g⟫_ℝ = 0 := hclosed.closure_subset_iff.mpr hzero_on_smooth hu
  rw [hinner_eq] at hu_zero
  have hswap : (fun x ↦ ⟪∇ ⇑ψ x, vecL2ToFun u x⟫_ℝ) = fun x ↦ ⟪vecL2ToFun u x, ∇ ⇑ψ x⟫_ℝ := by
    funext x; exact real_inner_comm _ _
  rw [hswap, ← ψ.setIntegral_inner_gradient_eq_integral_inner_gradient (vecL2ToFun u)
    ψ.tsupport_subset]
  exact hu_zero

/-- Every element of `SolenoidalL2 Ω` is weakly divergence-free on `Ω`. -/
theorem isWeakDivergenceFreeOn_solenoidalL2 {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (u : SolenoidalL2 Ω) :
    TauCeti.PDE.IsWeakDivergenceFreeOn (volume : Measure (EuclideanSpace ℝ (Fin d))) Ω
      (vecL2ToFun (solenoidalL2SubtypeL Ω u)) :=
  isWeakDivergenceFreeOn_of_mem_solenoidalL2Submodule u.property

end SolenoidalL2

/-! ### Section 2: Helmholtz--Leray Orthogonal Projection -/

section HelmholtzLeray

variable {d : ℕ}

/-- The Helmholtz--Leray orthogonal projection `P_Ω : VecL2 Ω →L[ℝ] SolenoidalL2 Ω` onto
the closed solenoidal subspace `H(Ω)`. -/
def helmholtzLerayProjL (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    VecL2 Ω →L[ℝ] SolenoidalL2 Ω :=
  (solenoidalL2Submodule Ω).orthogonalProjectionOnto

/-- Definitional formula for `helmholtzLerayProjL`. -/
theorem helmholtzLerayProjL_def (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    helmholtzLerayProjL Ω = (solenoidalL2Submodule Ω).orthogonalProjectionOnto := by rfl

/-- Evaluation of `helmholtzLerayProjL`. -/
@[simp]
theorem helmholtzLerayProjL_apply (Ω : Opens (EuclideanSpace ℝ (Fin d))) (u : VecL2 Ω) :
    helmholtzLerayProjL Ω u = (solenoidalL2Submodule Ω).orthogonalProjectionOnto u := by rfl

/-- The image of `helmholtzLerayProjL` lies in `solenoidalL2Submodule Ω`. -/
theorem helmholtzLerayProjL_mem (Ω : Opens (EuclideanSpace ℝ (Fin d))) (u : VecL2 Ω) :
    (helmholtzLerayProjL Ω u : VecL2 Ω) ∈ solenoidalL2Submodule Ω :=
  (helmholtzLerayProjL Ω u).property

/-- `helmholtzLerayProjL` fixes elements of `solenoidalL2Submodule Ω`. -/
theorem helmholtzLerayProjL_eq_self_of_mem {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {u : VecL2 Ω} (hu : u ∈ solenoidalL2Submodule Ω) :
    (helmholtzLerayProjL Ω u : VecL2 Ω) = u := by
  rw [helmholtzLerayProjL_apply]
  exact congrArg Subtype.val (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨u, hu⟩)

/-- `helmholtzLerayProjL` is a left inverse to `solenoidalL2SubtypeL`. -/
theorem helmholtzLerayProjL_subtypeL (Ω : Opens (EuclideanSpace ℝ (Fin d))) (u : SolenoidalL2 Ω) :
    helmholtzLerayProjL Ω (solenoidalL2SubtypeL Ω u) = u :=
  Submodule.orthogonalProjectionOnto_mem_subspace_eq_self u

/-- The Helmholtz--Leray projection is non-expansive (`‖P_Ω u‖ ≤ ‖u‖`). -/
theorem norm_helmholtzLerayProjL_le (Ω : Opens (EuclideanSpace ℝ (Fin d))) (u : VecL2 Ω) :
    ‖helmholtzLerayProjL Ω u‖ ≤ ‖u‖ := by
  rw [helmholtzLerayProjL_apply]
  exact ((solenoidalL2Submodule Ω).orthogonalProjectionOnto.le_opNorm u).trans
    ((mul_le_mul_of_nonneg_right (solenoidalL2Submodule Ω).orthogonalProjectionOnto_norm_le
      (norm_nonneg u)).trans_eq (one_mul _))

/-- Idempotence of the Helmholtz--Leray projection. -/
theorem helmholtzLerayProjL_idempotent (Ω : Opens (EuclideanSpace ℝ (Fin d))) (u : VecL2 Ω) :
    helmholtzLerayProjL Ω (solenoidalL2SubtypeL Ω (helmholtzLerayProjL Ω u)) =
      helmholtzLerayProjL Ω u :=
  helmholtzLerayProjL_subtypeL Ω (helmholtzLerayProjL Ω u)

/-- Orthogonality characterization: `⟪P_Ω u, v⟫ = ⟪u, v⟫` for all `v ∈ H(Ω)`. -/
theorem inner_helmholtzLerayProjL_left (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (u : VecL2 Ω) (v : SolenoidalL2 Ω) :
    ⟪helmholtzLerayProjL Ω u, v⟫_ℝ = ⟪u, solenoidalL2SubtypeL Ω v⟫_ℝ := by
  simp [helmholtzLerayProjL_apply, solenoidalL2SubtypeL_apply]

/-- The projection defect `u - P_Ω u` is orthogonal to every solenoidal field `v ∈ H(Ω)`. -/
theorem inner_sub_helmholtzLerayProjL_eq_zero (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (u : VecL2 Ω) (v : SolenoidalL2 Ω) :
    ⟪u - solenoidalL2SubtypeL Ω (helmholtzLerayProjL Ω u), solenoidalL2SubtypeL Ω v⟫_ℝ = 0 := by
  rw [inner_sub_left, inner_solenoidalL2SubtypeL, inner_helmholtzLerayProjL_left, sub_self]

end HelmholtzLeray

/-! ### Section 3: Solenoidal `H¹` Space `V(Ω)` and Bounded Operators -/

section SolenoidalH1

variable {d : ℕ}

/-- The closed submodule `V(Ω) ⊆ H¹(Ω; ℝ^d)` of Sobolev vector fields whose `L²` value lies in
the solenoidal space `H(Ω)`. -/
def solenoidalH1Submodule (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    Submodule ℝ (TauCeti.PDE.SobolevH1Vec Ω) :=
  (solenoidalL2Submodule Ω).comap TauCeti.PDE.sobolevH1VecValueL.toLinearMap

/-- Definitional formula for `solenoidalH1Submodule`. -/
theorem solenoidalH1Submodule_def (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    solenoidalH1Submodule Ω =
      (solenoidalL2Submodule Ω).comap TauCeti.PDE.sobolevH1VecValueL.toLinearMap := by rfl

/-- Membership characterization for `solenoidalH1Submodule`. -/
@[simp]
theorem mem_solenoidalH1Submodule_iff (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (u : TauCeti.PDE.SobolevH1Vec Ω) :
    u ∈ solenoidalH1Submodule Ω ↔
      TauCeti.PDE.sobolevH1VecValueL u ∈ solenoidalL2Submodule Ω := by exact Iff.rfl

/-- The Hilbert space `V(Ω)` of solenoidal `H¹(Ω; ℝ^d)` velocity fields. -/
abbrev SolenoidalH1 (Ω : Opens (EuclideanSpace ℝ (Fin d))) := solenoidalH1Submodule Ω

/-- `solenoidalH1Submodule Ω` is a closed subspace of `TauCeti.PDE.SobolevH1Vec Ω`. -/
theorem isClosed_solenoidalH1Submodule (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    IsClosed (solenoidalH1Submodule Ω : Set (TauCeti.PDE.SobolevH1Vec Ω)) :=
  (isClosed_solenoidalL2Submodule Ω).preimage TauCeti.PDE.sobolevH1VecValueL.continuous

/-- `SolenoidalH1 Ω` is a complete Hilbert space. -/
instance instCompleteSpaceSolenoidalH1 (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    CompleteSpace (SolenoidalH1 Ω) :=
  (isClosed_solenoidalH1Submodule Ω).completeSpace_coe

/-- `SolenoidalH1 Ω` is separable. -/
instance instSeparableSpaceSolenoidalH1 (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    TopologicalSpace.SeparableSpace (SolenoidalH1 Ω) := by
  have := separableSpace_w1p_volume_restrict Ω
  have : TopologicalSpace.SeparableSpace (TauCeti.PDE.SobolevH1Vec Ω) := inferInstance
  have : SecondCountableTopology (TauCeti.PDE.SobolevH1Vec Ω) :=
    UniformSpace.secondCountable_of_separable _
  infer_instance

/-- Canonical isometric inclusion `SolenoidalH1 Ω →L[ℝ] TauCeti.PDE.SobolevH1Vec Ω`. -/
def solenoidalH1InclL {Ω : Opens (EuclideanSpace ℝ (Fin d))} :
    SolenoidalH1 Ω →L[ℝ] TauCeti.PDE.SobolevH1Vec Ω :=
  (solenoidalH1Submodule Ω).subtypeL

/-- Definitional formula for `solenoidalH1InclL`. -/
theorem solenoidalH1InclL_def (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    solenoidalH1InclL (Ω := Ω) = (solenoidalH1Submodule Ω).subtypeL := by rfl

/-- Evaluation of `solenoidalH1InclL`. -/
@[simp]
theorem solenoidalH1InclL_apply {Ω : Opens (EuclideanSpace ℝ (Fin d))} (u : SolenoidalH1 Ω) :
    solenoidalH1InclL u = (u : TauCeti.PDE.SobolevH1Vec Ω) := by rfl

/-- `solenoidalH1InclL` preserves norms. -/
theorem norm_solenoidalH1InclL {Ω : Opens (EuclideanSpace ℝ (Fin d))} (u : SolenoidalH1 Ω) :
    ‖solenoidalH1InclL u‖ = ‖u‖ := by rfl

/-- `solenoidalH1InclL` preserves inner products. -/
theorem inner_solenoidalH1InclL {Ω : Opens (EuclideanSpace ℝ (Fin d))} (u v : SolenoidalH1 Ω) :
    ⟪solenoidalH1InclL u, solenoidalH1InclL v⟫_ℝ = ⟪u, v⟫_ℝ := by rfl

/-- Continuous embedding `V(Ω) →L[ℝ] H(Ω)` extracting the `L²`-solenoidal value of a field in
`SolenoidalH1 Ω`. -/
def solenoidalH1ToL2L {Ω : Opens (EuclideanSpace ℝ (Fin d))} :
    SolenoidalH1 Ω →L[ℝ] SolenoidalL2 Ω :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ⟨TauCeti.PDE.sobolevH1VecValueL (solenoidalH1InclL u), u.property⟩
      map_add' := fun u v ↦ Subtype.ext (map_add TauCeti.PDE.sobolevH1VecValueL _ _)
      map_smul' := fun c u ↦ Subtype.ext (map_smul TauCeti.PDE.sobolevH1VecValueL c _) }
    1 fun u ↦ by
      change ‖TauCeti.PDE.sobolevH1VecValueL (solenoidalH1InclL u)‖ ≤ 1 * ‖u‖
      rw [one_mul, ← norm_solenoidalH1InclL]
      exact TauCeti.PDE.norm_sobolevH1VecValueL_le (solenoidalH1InclL u)

/-- Coercion evaluation formula for `solenoidalH1ToL2L`. -/
@[simp]
theorem solenoidalH1ToL2L_coe_apply {Ω : Opens (EuclideanSpace ℝ (Fin d))} (u : SolenoidalH1 Ω) :
    (solenoidalH1ToL2L u : VecL2 Ω) = TauCeti.PDE.sobolevH1VecValueL (solenoidalH1InclL u) := by rfl

/-- Contraction bound `‖solenoidalH1ToL2L u‖ ≤ ‖u‖`. -/
theorem norm_solenoidalH1ToL2L_le {Ω : Opens (EuclideanSpace ℝ (Fin d))} (u : SolenoidalH1 Ω) :
    ‖solenoidalH1ToL2L u‖ ≤ ‖u‖ := by
  change ‖TauCeti.PDE.sobolevH1VecValueL (solenoidalH1InclL u)‖ ≤ ‖u‖
  rw [← norm_solenoidalH1InclL]
  exact TauCeti.PDE.norm_sobolevH1VecValueL_le (solenoidalH1InclL u)

/-- Weak Jacobian gradient operator on `SolenoidalH1 Ω`. -/
def solenoidalH1GradL {Ω : Opens (EuclideanSpace ℝ (Fin d))} : SolenoidalH1 Ω →L[ℝ] MatL2 Ω :=
  TauCeti.PDE.sobolevGradL.comp (solenoidalH1InclL (Ω := Ω))

/-- Definitional formula for `solenoidalH1GradL`. -/
theorem solenoidalH1GradL_def (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    solenoidalH1GradL (Ω := Ω) = TauCeti.PDE.sobolevGradL.comp (solenoidalH1InclL (Ω := Ω)) := by
  rfl

/-- Evaluation of `solenoidalH1GradL`. -/
@[simp]
theorem solenoidalH1GradL_apply {Ω : Opens (EuclideanSpace ℝ (Fin d))} (u : SolenoidalH1 Ω) :
    solenoidalH1GradL u = TauCeti.PDE.sobolevGradL (solenoidalH1InclL u) := by rfl

/-- Symmetric strain operator `D(u) = (∇u + (∇u)^T) / 2` on `SolenoidalH1 Ω`. -/
def solenoidalH1StrainL {Ω : Opens (EuclideanSpace ℝ (Fin d))} : SolenoidalH1 Ω →L[ℝ] MatL2 Ω :=
  TauCeti.PDE.sobolevSymmStrainL.comp (solenoidalH1InclL (Ω := Ω))

/-- Definitional formula for `solenoidalH1StrainL`. -/
theorem solenoidalH1StrainL_def (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    solenoidalH1StrainL (Ω := Ω) =
      TauCeti.PDE.sobolevSymmStrainL.comp (solenoidalH1InclL (Ω := Ω)) := by rfl

/-- Evaluation of `solenoidalH1StrainL`. -/
@[simp]
theorem solenoidalH1StrainL_apply {Ω : Opens (EuclideanSpace ℝ (Fin d))} (u : SolenoidalH1 Ω) :
    solenoidalH1StrainL u = TauCeti.PDE.sobolevSymmStrainL (solenoidalH1InclL u) := by rfl

/-- The `L²` norm of the symmetric strain is dominated by the `L²` norm of the full gradient. -/
theorem norm_solenoidalH1StrainL_le_grad {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (u : SolenoidalH1 Ω) :
    ‖solenoidalH1StrainL u‖ ≤ ‖solenoidalH1GradL u‖ :=
  TauCeti.PDE.norm_sobolevSymmStrainL_le_norm_sobolevGradL (solenoidalH1InclL u)

/-- Boundary trace operator `V(Ω) →L[ℝ] L²(∂Ω, σ_∂; ℝ^d)` on a bounded Lipschitz domain. -/
def solenoidalH1TraceL (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : MeasureTheory.IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    SolenoidalH1 Ω →L[ℝ] SurfaceVecL2Comp Ω :=
  (TauCeti.PDE.vecFrontierTraceEuclidL hd hΩ).comp (solenoidalH1InclL (Ω := Ω))

/-- Definitional formula for `solenoidalH1TraceL`. -/
theorem solenoidalH1TraceL_def (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : MeasureTheory.IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    solenoidalH1TraceL hd hΩ =
      (TauCeti.PDE.vecFrontierTraceEuclidL hd hΩ).comp (solenoidalH1InclL (Ω := Ω)) := by rfl

/-- Evaluation of `solenoidalH1TraceL`. -/
@[simp]
theorem solenoidalH1TraceL_apply (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : MeasureTheory.IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (u : SolenoidalH1 Ω) :
    solenoidalH1TraceL hd hΩ u = TauCeti.PDE.vecFrontierTraceEuclidL hd hΩ (solenoidalH1InclL u) :=
  by rfl

/-- Norm preservation between `solenoidalH1ToL2L u` and
`sobolevH1VecValueL (solenoidalH1InclL u)`. -/
theorem norm_solenoidalH1ToL2L {Ω : Opens (EuclideanSpace ℝ (Fin d))} (u : SolenoidalH1 Ω) :
    ‖solenoidalH1ToL2L u‖ = ‖TauCeti.PDE.sobolevH1VecValueL (solenoidalH1InclL u)‖ := by rfl

/-- Norm preservation between `solenoidalH1GradL u` and `sobolevGradL (solenoidalH1InclL u)`. -/
theorem norm_solenoidalH1GradL {Ω : Opens (EuclideanSpace ℝ (Fin d))} (u : SolenoidalH1 Ω) :
    ‖solenoidalH1GradL u‖ = ‖TauCeti.PDE.sobolevGradL (solenoidalH1InclL u)‖ := by rfl

/-- Norm preservation between `solenoidalH1StrainL u` and
`sobolevSymmStrainL (solenoidalH1InclL u)`. -/
theorem norm_solenoidalH1StrainL {Ω : Opens (EuclideanSpace ℝ (Fin d))} (u : SolenoidalH1 Ω) :
    ‖solenoidalH1StrainL u‖ = ‖TauCeti.PDE.sobolevSymmStrainL (solenoidalH1InclL u)‖ := by rfl

/-- Hilbert-norm decomposition `‖u‖² = ‖u‖_{L²}² + ‖∇u‖_{L²}²` on `SolenoidalH1 Ω`. -/
theorem norm_solenoidalH1_sq_eq {Ω : Opens (EuclideanSpace ℝ (Fin d))} (u : SolenoidalH1 Ω) :
    ‖u‖ ^ 2 = ‖solenoidalH1ToL2L u‖ ^ 2 + ‖solenoidalH1GradL u‖ ^ 2 :=
  sq_eq_add_of_eq (TauCeti.PDE.norm_sobolevH1Vec_sq_eq (solenoidalH1InclL u))
    (norm_solenoidalH1InclL u) (norm_solenoidalH1ToL2L u) (norm_solenoidalH1GradL u)

/-- **Korn's second inequality on `SolenoidalH1 Ω`.** On any bounded Lipschitz domain
`Ω ⊆ ℝ^d` (`0 < d`), there exists `C > 0` such that
`C * ‖u‖_{H¹}² ≤ ‖D(u)‖_{L²}² + ‖u‖_{L²}²` for every `u ∈ SolenoidalH1 Ω`. -/
theorem korn_second_inequality_solenoidalH1 (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : MeasureTheory.IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : SolenoidalH1 Ω,
      C * ‖u‖ ^ 2 ≤ ‖solenoidalH1StrainL u‖ ^ 2 + ‖solenoidalH1ToL2L u‖ ^ 2 := by
  obtain ⟨C, hC, hkorn⟩ := TauCeti.PDE.korn_second_inequality_proof hd hΩ
  exact ⟨C, hC, fun u ↦ korn_ineq_of_eq (hkorn (solenoidalH1InclL u))
    (norm_solenoidalH1InclL u) (norm_solenoidalH1StrainL u) (norm_solenoidalH1ToL2L u)⟩

end SolenoidalH1

/-! ### Section 4: Boundary Normal and Tangential Decomposition -/

section NormalTangential

variable {d : ℕ}

/-- Vector normal component `v_n = ⟪v, n⟫ n` of `v` along a direction `n ∈ ℝ^d`. -/
def normalComponent (n v : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ⟪v, n⟫_ℝ • n

/-- Definitional formula for `normalComponent`. -/
theorem normalComponent_def (n v : EuclideanSpace ℝ (Fin d)) :
    normalComponent n v = ⟪v, n⟫_ℝ • n := by rfl

/-- Vector tangential component `v_τ = v - ⟪v, n⟫ n` of `v` orthogonal to `n ∈ ℝ^d`. -/
def tangentialComponent (n v : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  v - normalComponent n v

/-- Definitional formula for `tangentialComponent`. -/
theorem tangentialComponent_def (n v : EuclideanSpace ℝ (Fin d)) :
    tangentialComponent n v = v - normalComponent n v := by rfl

/-- `normalComponent n 0 = 0`. -/
@[simp]
theorem normalComponent_zero_right (n : EuclideanSpace ℝ (Fin d)) :
    normalComponent n 0 = 0 := by simp [normalComponent_def]

/-- `normalComponent 0 v = 0`. -/
@[simp]
theorem normalComponent_zero_left (v : EuclideanSpace ℝ (Fin d)) :
    normalComponent 0 v = 0 := by simp [normalComponent_def]

/-- `tangentialComponent n 0 = 0`. -/
@[simp]
theorem tangentialComponent_zero_right (n : EuclideanSpace ℝ (Fin d)) :
    tangentialComponent n 0 = 0 := by simp [tangentialComponent_def]

/-- `tangentialComponent 0 v = v`. -/
@[simp]
theorem tangentialComponent_zero_left (v : EuclideanSpace ℝ (Fin d)) :
    tangentialComponent 0 v = v := by simp [tangentialComponent_def]

/-- Additivity of `normalComponent n` in its vector argument. -/
@[simp]
theorem normalComponent_add (n u v : EuclideanSpace ℝ (Fin d)) :
    normalComponent n (u + v) = normalComponent n u + normalComponent n v := by
  rw [normalComponent_def, normalComponent_def, normalComponent_def, inner_add_left, add_smul]

/-- Additivity of `tangentialComponent n` in its vector argument. -/
@[simp]
theorem tangentialComponent_add (n u v : EuclideanSpace ℝ (Fin d)) :
    tangentialComponent n (u + v) = tangentialComponent n u + tangentialComponent n v := by
  rw [tangentialComponent_def, tangentialComponent_def, tangentialComponent_def,
    normalComponent_add]
  abel

/-- Scalar homogeneity of `normalComponent n`. -/
@[simp]
theorem normalComponent_smul (n : EuclideanSpace ℝ (Fin d)) (c : ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    normalComponent n (c • v) = c • normalComponent n v := by
  rw [normalComponent_def, normalComponent_def, inner_smul_left, RCLike.conj_to_real, smul_smul]

/-- Scalar homogeneity of `tangentialComponent n`. -/
@[simp]
theorem tangentialComponent_smul (n : EuclideanSpace ℝ (Fin d)) (c : ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    tangentialComponent n (c • v) = c • tangentialComponent n v := by
  rw [tangentialComponent_def, tangentialComponent_def, normalComponent_smul, smul_sub]

/-- Additive reconstruction `v_n + v_τ = v`. -/
@[simp]
theorem normalComponent_add_tangentialComponent (n v : EuclideanSpace ℝ (Fin d)) :
    normalComponent n v + tangentialComponent n v = v := by
  rw [tangentialComponent_def, add_sub_cancel]

/-- For a unit normal `‖n‖ = 1`, the tangential component is orthogonal to `n`. -/
theorem inner_tangentialComponent_normal {n : EuclideanSpace ℝ (Fin d)} (hn : ‖n‖ = 1)
    (v : EuclideanSpace ℝ (Fin d)) :
    ⟪tangentialComponent n v, n⟫_ℝ = 0 := by
  rw [tangentialComponent_def, normalComponent_def, inner_sub_left, inner_smul_left,
    RCLike.conj_to_real, real_inner_self_eq_norm_sq, hn, one_pow, mul_one, sub_self]

/-- For a unit normal `‖n‖ = 1`, the normal and tangential components are orthogonal. -/
theorem inner_normalComponent_tangentialComponent {n : EuclideanSpace ℝ (Fin d)} (hn : ‖n‖ = 1)
    (v : EuclideanSpace ℝ (Fin d)) :
    ⟪normalComponent n v, tangentialComponent n v⟫_ℝ = 0 := by
  rw [normalComponent_def, inner_smul_left, RCLike.conj_to_real,
    real_inner_comm (tangentialComponent n v) n, inner_tangentialComponent_normal hn v, mul_zero]

/-- Pythagorean decomposition `‖v‖² = ‖v_n‖² + ‖v_τ‖²` for a unit normal `‖n‖ = 1`. -/
theorem norm_sq_eq_normal_add_tangential {n : EuclideanSpace ℝ (Fin d)} (hn : ‖n‖ = 1)
    (v : EuclideanSpace ℝ (Fin d)) :
    ‖v‖ ^ 2 = ‖normalComponent n v‖ ^ 2 + ‖tangentialComponent n v‖ ^ 2 := by
  conv_lhs => rw [← normalComponent_add_tangentialComponent n v]
  rw [norm_add_sq_real, inner_normalComponent_tangentialComponent hn, mul_zero, add_zero]

/-- Idempotence of the normal projection when `‖n‖ = 1`. -/
theorem normalComponent_idempotent {n : EuclideanSpace ℝ (Fin d)} (hn : ‖n‖ = 1)
    (v : EuclideanSpace ℝ (Fin d)) :
    normalComponent n (normalComponent n v) = normalComponent n v := by
  rw [normalComponent_def, normalComponent_def, inner_smul_left, RCLike.conj_to_real,
    real_inner_self_eq_norm_sq, hn, one_pow, mul_one]

/-- Idempotence of the tangential projection when `‖n‖ = 1`. -/
theorem tangentialComponent_idempotent {n : EuclideanSpace ℝ (Fin d)} (hn : ‖n‖ = 1)
    (v : EuclideanSpace ℝ (Fin d)) :
    tangentialComponent n (tangentialComponent n v) = tangentialComponent n v := by
  rw [tangentialComponent_def, normalComponent_def, inner_tangentialComponent_normal hn,
    zero_smul, sub_zero]

/-- Norm contraction for `normalComponent` when `‖n‖ = 1`. -/
theorem norm_normalComponent_le {n : EuclideanSpace ℝ (Fin d)} (hn : ‖n‖ = 1)
    (v : EuclideanSpace ℝ (Fin d)) :
    ‖normalComponent n v‖ ≤ ‖v‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg v)
  rw [norm_sq_eq_normal_add_tangential hn v]
  linarith [sq_nonneg ‖tangentialComponent n v‖]

/-- Norm contraction for `tangentialComponent` when `‖n‖ = 1`. -/
theorem norm_tangentialComponent_le {n : EuclideanSpace ℝ (Fin d)} (hn : ‖n‖ = 1)
    (v : EuclideanSpace ℝ (Fin d)) :
    ‖tangentialComponent n v‖ ≤ ‖v‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg v)
  rw [norm_sq_eq_normal_add_tangential hn v]
  linarith [sq_nonneg ‖normalComponent n v‖]

/-- Continuous linear map `v ↦ normalComponent n v`. -/
def normalComponentL (n : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  ((innerSL ℝ).flip n).smulRight n

/-- Definitional formula for `normalComponentL`. -/
theorem normalComponentL_def (n : EuclideanSpace ℝ (Fin d)) :
    normalComponentL n = ((innerSL ℝ).flip n).smulRight n := by rfl

/-- Evaluation of `normalComponentL`. -/
@[simp]
theorem normalComponentL_apply (n v : EuclideanSpace ℝ (Fin d)) :
    normalComponentL n v = normalComponent n v := by
  rw [normalComponentL_def, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.flip_apply, innerSL_apply_apply, normalComponent_def]

/-- Continuous linear map `v ↦ tangentialComponent n v`. -/
def tangentialComponentL (n : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) - normalComponentL n

/-- Definitional formula for `tangentialComponentL`. -/
theorem tangentialComponentL_def (n : EuclideanSpace ℝ (Fin d)) :
    tangentialComponentL n =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) - normalComponentL n := by rfl

/-- Evaluation of `tangentialComponentL`. -/
@[simp]
theorem tangentialComponentL_apply (n v : EuclideanSpace ℝ (Fin d)) :
    tangentialComponentL n v = tangentialComponent n v := by
  rw [tangentialComponentL_def, FunLike.coe_sub, Pi.sub_apply,
    ContinuousLinearMap.id_apply, normalComponentL_apply, tangentialComponent_def]

end NormalTangential

/-! ### Section 5: Navier-Slip Symmetric Bilinear Form -/

section NavierSlipBilinearForm

variable {d : ℕ}

/-- The continuous symmetric Navier-slip bilinear form on `SolenoidalH1 Ω`:
`a(u, v) = 2 ⟪D(u), D(v)⟫_{L²(Ω)} + ⟪γ(u), γ(v)⟫_{L²(∂Ω)}`. -/
def navierSlipBilinForm (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : MeasureTheory.IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    SolenoidalH1 Ω →L[ℝ] SolenoidalH1 Ω →L[ℝ] ℝ :=
  (2 : ℝ) •
      realInnerBilinL.bilinearComp (solenoidalH1StrainL (Ω := Ω)) (solenoidalH1StrainL (Ω := Ω)) +
    realInnerBilinL.bilinearComp (solenoidalH1TraceL hd hΩ) (solenoidalH1TraceL hd hΩ)

/-- Definitional pointwise formula for `navierSlipBilinForm`. -/
theorem navierSlipBilinForm_def (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : MeasureTheory.IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (u : SolenoidalH1 Ω) :
    (navierSlipBilinForm hd hΩ u : SolenoidalH1 Ω → ℝ) = fun v ↦
      2 * ⟪solenoidalH1StrainL u, solenoidalH1StrainL v⟫_ℝ +
        ⟪solenoidalH1TraceL hd hΩ u, solenoidalH1TraceL hd hΩ v⟫_ℝ := by rfl

/-- Evaluation of `navierSlipBilinForm`. -/
@[simp]
theorem navierSlipBilinForm_apply (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : MeasureTheory.IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (u v : SolenoidalH1 Ω) :
    navierSlipBilinForm hd hΩ u v =
      2 * ⟪solenoidalH1StrainL u, solenoidalH1StrainL v⟫_ℝ +
        ⟪solenoidalH1TraceL hd hΩ u, solenoidalH1TraceL hd hΩ v⟫_ℝ := by rfl

/-- Symmetry of the Navier-slip bilinear form. -/
theorem navierSlipBilinForm_symm (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : MeasureTheory.IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (u v : SolenoidalH1 Ω) :
    navierSlipBilinForm hd hΩ u v = navierSlipBilinForm hd hΩ v u :=
  congrArg₂ (· + ·)
    (congrArg (2 * ·) (real_inner_comm (solenoidalH1StrainL v) (solenoidalH1StrainL u)))
    (real_inner_comm (solenoidalH1TraceL hd hΩ v) (solenoidalH1TraceL hd hΩ u))

/-- Diagonal quadratic form formula for `navierSlipBilinForm`. -/
theorem navierSlipBilinForm_self (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : MeasureTheory.IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (u : SolenoidalH1 Ω) :
    navierSlipBilinForm hd hΩ u u =
      2 * ‖solenoidalH1StrainL u‖ ^ 2 + ‖solenoidalH1TraceL hd hΩ u‖ ^ 2 :=
  congrArg₂ (· + ·)
    (congrArg (2 * ·) (real_inner_self_eq_norm_sq (solenoidalH1StrainL u)))
    (real_inner_self_eq_norm_sq (solenoidalH1TraceL hd hΩ u))

/-- Non-negativity of the Navier-slip quadratic form. -/
theorem navierSlipBilinForm_nonneg (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : MeasureTheory.IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (u : SolenoidalH1 Ω) :
    0 ≤ navierSlipBilinForm hd hΩ u u := by
  rw [navierSlipBilinForm_self hd hΩ u]; positivity

/-- Vanishing of `navierSlipBilinForm` at `0` in the left slot. -/
theorem navierSlipBilinForm_zero_left (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : MeasureTheory.IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (v : SolenoidalH1 Ω) :
    navierSlipBilinForm hd hΩ 0 v = 0 := by simp

/-- Vanishing of `navierSlipBilinForm` at `0` in the right slot. -/
theorem navierSlipBilinForm_zero_right (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : MeasureTheory.IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (u : SolenoidalH1 Ω) :
    navierSlipBilinForm hd hΩ u 0 = 0 := by simp

private theorem sq_norm_strain_le_navierSlip (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : MeasureTheory.IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (u : SolenoidalH1 Ω) :
    ‖solenoidalH1StrainL u‖ ^ 2 ≤ navierSlipBilinForm hd hΩ u u := by
  rw [navierSlipBilinForm_self hd hΩ u]
  nlinarith [sq_nonneg ‖solenoidalH1StrainL u‖, sq_nonneg ‖solenoidalH1TraceL hd hΩ u‖]

/-- **Coercivity of the shifted Navier-slip bilinear form** on `SolenoidalH1 Ω`:
there exists `C > 0` such that `C * ‖u‖_{H¹}² ≤ a(u, u) + ‖u‖_{L²}²` for every
`u ∈ SolenoidalH1 Ω`. -/
theorem navierSlipBilinForm_add_l2_coercive (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : MeasureTheory.IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : SolenoidalH1 Ω,
      C * ‖u‖ ^ 2 ≤ navierSlipBilinForm hd hΩ u u + ‖solenoidalH1ToL2L u‖ ^ 2 :=
  exists_coercive_of_korn (korn_second_inequality_solenoidalH1 hd hΩ)
    (sq_norm_strain_le_navierSlip hd hΩ)

end NavierSlipBilinearForm

/-! ### Section 6: Non-Degenerate Witnesses -/

section Witnesses

/-- The open unit disk `B(0, 1) ⊆ ℝ²` as an element of `Opens (EuclideanSpace ℝ (Fin 2))`. -/
def unitBallOpens2D : Opens (EuclideanSpace ℝ (Fin 2)) :=
  ⟨Metric.ball 0 1, Metric.isOpen_ball⟩

/-- Definitional formula for `unitBallOpens2D`. -/
theorem unitBallOpens2D_def : unitBallOpens2D = ⟨Metric.ball 0 1, Metric.isOpen_ball⟩ := by rfl

/-- Underlying set of `unitBallOpens2D`. -/
@[simp]
theorem coe_unitBallOpens2D :
    (unitBallOpens2D : Set (EuclideanSpace ℝ (Fin 2))) = Metric.ball 0 1 := by rfl

private def radialBump2D : ContDiffBump (0 : ℝ) where
  rIn := 1 / 4
  rOut := 1 / 2
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

private def rot90L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) -
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight
      (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))

private theorem rot90L_apply_zero (x : EuclideanSpace ℝ (Fin 2)) : rot90L x 0 = -x 1 := by
  simp [rot90L]

private theorem rot90L_apply_one (x : EuclideanSpace ℝ (Fin 2)) : rot90L x 1 = x 0 := by
  simp [rot90L]

private theorem inner_self_rot90L (x : EuclideanSpace ℝ (Fin 2)) : ⟪x, rot90L x⟫_ℝ = 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial, rot90L_apply_zero, rot90L_apply_one]; ring

private theorem trace_rot90L :
    LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 2)) (rot90L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] _) = 0 :=
  by
  rw [LinearMap.trace_eq_matrix_trace ℝ (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis, Matrix.trace,
    Fin.sum_univ_two]
  simp [Matrix.diag, LinearMap.toMatrix_apply, EuclideanSpace.basisFun_apply,
    EuclideanSpace.basisFun_repr, rot90L_apply_zero, rot90L_apply_one]

private def radialVortexFun (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  radialBump2D (‖x‖ ^ 2) • rot90L x

private theorem contDiff_radialVortexFun : ContDiff ℝ (⊤ : ℕ∞) radialVortexFun := by
  have hnormSq : ContDiff ℝ (⊤ : ℕ∞) (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2) := by
    have : (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2) = fun x ↦ ⟪x, x⟫_ℝ := by
      funext x; exact (real_inner_self_eq_norm_sq x).symm
    rw [this]; exact contDiff_id.inner ℝ contDiff_id
  exact ((radialBump2D.contDiff (n := (⊤ : ℕ∞))).comp hnormSq).smul rot90L.contDiff

private theorem support_radialVortexFun_subset_closedBall :
    Function.support radialVortexFun ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (3 / 4) :=
  by
  intro x hx
  rw [Function.mem_support, radialVortexFun] at hx
  have hmem : ‖x‖ ^ 2 ∈ Function.support radialBump2D := fun h0 ↦ hx (by simp [h0])
  rw [radialBump2D.support_eq, Metric.mem_ball, dist_zero_right, Real.norm_eq_abs,
    abs_of_nonneg (sq_nonneg _)] at hmem
  change ‖x‖ ^ 2 < 1 / 2 at hmem
  rw [Metric.mem_closedBall, dist_zero_right]; nlinarith [norm_nonneg x]

private theorem tsupport_radialVortexFun_subset :
    tsupport radialVortexFun ⊆ (unitBallOpens2D : Set (EuclideanSpace ℝ (Fin 2))) := by
  refine (closure_minimal support_radialVortexFun_subset_closedBall
    Metric.isClosed_closedBall).trans fun x hx ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right] at hx
  rw [coe_unitBallOpens2D, Metric.mem_ball, dist_zero_right]; linarith

private theorem hasCompactSupport_radialVortexFun : HasCompactSupport radialVortexFun :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (3 / 4))
    support_radialVortexFun_subset_closedBall

/-- Smooth compactly supported radial vortex `v(x) = b(‖x‖²) (-x₁, x₀)` on the 2D unit disk. -/
def radialVortexTestField : 𝓓(unitBallOpens2D, EuclideanSpace ℝ (Fin 2)) where
  toFun := radialVortexFun
  contDiff' := contDiff_radialVortexFun
  hasCompactSupport' := hasCompactSupport_radialVortexFun
  tsupport_subset' := tsupport_radialVortexFun_subset

/-- Definitional evaluation formula for `radialVortexTestField` at `x ∈ ℝ²`. -/
theorem radialVortexTestField_def (x : EuclideanSpace ℝ (Fin 2)) :
    ⇑radialVortexTestField x =
      (⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩ : ContDiffBump (0 : ℝ)) (‖x‖ ^ 2) •
        (x 0 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) -
          x 1 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) := by
  change radialVortexFun x = _
  simp [radialVortexFun, radialBump2D, rot90L]

/-- The radial vortex test field has identically zero pointwise divergence on `ℝ²`. -/
theorem pointwiseDiv_radialVortexTestField (x : EuclideanSpace ℝ (Fin 2)) :
    TauCeti.PDE.pointwiseDiv ⇑radialVortexTestField x = 0 := by
  have hnormSq : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2)
      ((2 : ℝ) • innerSL ℝ x) x := by
    have h1 := (hasFDerivAt_id x).inner ℝ (hasFDerivAt_id x)
    have heq : (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2) = fun y ↦ ⟪y, y⟫_ℝ := by
      funext y; exact (real_inner_self_eq_norm_sq y).symm
    rw [heq]
    have hderiv_eq : fderivInnerCLM ℝ (x, x) ∘L
        ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))).prod
          (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))) = (2 : ℝ) • innerSL ℝ x := by
      ext y
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.id_apply, fderivInnerCLM_apply, smul_apply,
        innerSL_apply_apply, smul_eq_mul, real_inner_comm x y]; ring
    exact hderiv_eq ▸ h1
  let bFun : ℝ → ℝ := fun t ↦ radialBump2D t
  have hb : HasFDerivAt bFun
      ((ContinuousLinearMap.id ℝ ℝ).smulRight (deriv bFun (‖x‖ ^ 2))) (‖x‖ ^ 2) :=
    (((radialBump2D.contDiff (n := (1 : ℕ∞))).differentiable (by simp)
      (‖x‖ ^ 2)).hasDerivAt).hasFDerivAt
  have hcomp : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ bFun (‖y‖ ^ 2))
      (deriv bFun (‖x‖ ^ 2) • ((2 : ℝ) • innerSL ℝ x)) x := by
    have hc : HasFDerivAt (bFun ∘ fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2)
        (((ContinuousLinearMap.id ℝ ℝ).smulRight (deriv bFun (‖x‖ ^ 2))).comp
          ((2 : ℝ) • innerSL ℝ x)) x :=
      HasFDerivAt.comp x hb hnormSq
    have heqL : ((ContinuousLinearMap.id ℝ ℝ).smulRight (deriv bFun (‖x‖ ^ 2))).comp
        ((2 : ℝ) • innerSL ℝ x) = deriv bFun (‖x‖ ^ 2) • ((2 : ℝ) • innerSL ℝ x) := by
      ext y
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.id_apply, smul_apply, innerSL_apply_apply, smul_eq_mul]; ring
    exact heqL ▸ hc
  have hv : HasFDerivAt radialVortexFun
      ((deriv bFun (‖x‖ ^ 2) • ((2 : ℝ) • innerSL ℝ x)).smulRight (rot90L x) +
        bFun (‖x‖ ^ 2) • rot90L) x :=
    add_comm (bFun (‖x‖ ^ 2) • rot90L) _ ▸ hcomp.smul (rot90L.hasFDerivAt (x := x))
  have hcoe : (⇑radialVortexTestField : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) =
      radialVortexFun := rfl
  rw [TauCeti.PDE.pointwiseDiv_apply, hcoe, hv.fderiv]
  change LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 2))
      (((deriv bFun (‖x‖ ^ 2) • ((2 : ℝ) • innerSL ℝ x)).smulRight (rot90L x) :
          EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] _) +
        bFun (‖x‖ ^ 2) • (rot90L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] _)) = 0
  rw [map_add, map_smul, trace_rot90L, smul_zero, add_zero]
  have hrank1 : LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 2))
        (((deriv bFun (‖x‖ ^ 2) • ((2 : ℝ) • innerSL ℝ x)).smulRight (rot90L x) :
          EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] _)) =
        (deriv bFun (‖x‖ ^ 2) * 2) * ⟪x, rot90L x⟫_ℝ := by
    rw [LinearMap.trace_eq_matrix_trace ℝ (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis,
      Matrix.trace, Fin.sum_univ_two]
    simp only [Matrix.diag, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
      OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_apply,
      EuclideanSpace.basisFun_repr, ContinuousLinearMap.coe_coe,
      ContinuousLinearMap.smulRight_apply, smul_apply, innerSL_apply_apply, PiLp.smul_apply,
      smul_eq_mul, EuclideanSpace.inner_single_right, one_mul]
    rw [PiLp.inner_apply, Fin.sum_univ_two]; simp only [RCLike.inner_apply, conj_trivial]; ring
  rw [hrank1, inner_self_rot90L, mul_zero]

/-- The embedded radial vortex belongs to `solenoidalL2Submodule unitBallOpens2D`. -/
theorem radialVortexTestField_mem_solenoidalL2 :
    testFieldToVecL2 radialVortexTestField ∈ solenoidalL2Submodule unitBallOpens2D :=
  testFieldToVecL2_mem_solenoidalL2Submodule radialVortexTestField fun x _ ↦
    pointwiseDiv_radialVortexTestField x

/-- The embedded radial vortex is nonzero in `VecL2 unitBallOpens2D`. -/
theorem radialVortexTestField_toVecL2_ne_zero :
    testFieldToVecL2 radialVortexTestField ≠ 0 := by
  intro h0
  have h1 : testFieldToVecL2 radialVortexTestField (1 : Fin 2) = 0 := by
    simpa using congrArg (fun v : VecL2 unitBallOpens2D ↦ v (1 : Fin 2)) h0
  have hae : (fun x : EuclideanSpace ℝ (Fin 2) ↦ (⇑radialVortexTestField x) 1) =ᵐ[
      volume.restrict (unitBallOpens2D : Set (EuclideanSpace ℝ (Fin 2)))] 0 := by
    filter_upwards [testFieldToVecL2_apply_ae radialVortexTestField 1,
      Lp.coeFn_zero ℝ 2 (volume.restrict (unitBallOpens2D : Set (EuclideanSpace ℝ (Fin 2))))]
      with x hx hz
    rw [← hx, h1, hz]
  let x₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 / 4 : ℝ)
  have hx₀_ball : x₀ ∈ (unitBallOpens2D : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [coe_unitBallOpens2D, Metric.mem_ball, dist_zero_right]
    simp only [x₀, PiLp.norm_single, Real.norm_eq_abs]; norm_num
  have hx₀_val : (⇑radialVortexTestField x₀) 1 = 1 / 4 := by
    change radialVortexFun x₀ 1 = 1 / 4
    rw [radialVortexFun, PiLp.smul_apply, smul_eq_mul, rot90L_apply_one]
    have hnorm : ‖x₀‖ ^ 2 ∈ Metric.closedBall (0 : ℝ) radialBump2D.rIn := by
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      simp only [x₀, PiLp.norm_single, Real.norm_eq_abs, radialBump2D]; norm_num
    rw [radialBump2D.one_of_mem_closedBall hnorm, one_mul]; simp [x₀]
  have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ (⇑radialVortexTestField x) 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp
      radialVortexTestField.contDiff.continuous
  let U : Set (EuclideanSpace ℝ (Fin 2)) :=
    {x | (⇑radialVortexTestField x) 1 ≠ 0} ∩ (unitBallOpens2D : Set (EuclideanSpace ℝ (Fin 2)))
  have hU_open : IsOpen U := (isOpen_ne.preimage hcont).inter unitBallOpens2D.isOpen
  have hU_pos : 0 < volume.restrict (unitBallOpens2D : Set (EuclideanSpace ℝ (Fin 2))) U := by
    rw [Measure.restrict_apply hU_open.measurableSet, Set.inter_eq_left.mpr Set.inter_subset_right]
    exact hU_open.measure_pos volume ⟨x₀, by simp [hx₀_val], hx₀_ball⟩
  have hU_zero : volume.restrict (unitBallOpens2D : Set (EuclideanSpace ℝ (Fin 2))) U = 0 :=
    measure_mono_null (fun _ hx ↦ hx.1) (by simpa [Filter.EventuallyEq, ae_iff] using hae)
  exact hU_pos.ne' hU_zero

/-- Explicit nonzero element of `SolenoidalL2 unitBallOpens2D`. -/
def radialVortexSolenoidalL2 : SolenoidalL2 unitBallOpens2D :=
  ⟨testFieldToVecL2 radialVortexTestField, radialVortexTestField_mem_solenoidalL2⟩

/-- Definitional coercion formula for `radialVortexSolenoidalL2`. -/
theorem radialVortexSolenoidalL2_coe :
    (radialVortexSolenoidalL2 : VecL2 unitBallOpens2D) = testFieldToVecL2 radialVortexTestField :=
  by rfl

/-- `radialVortexSolenoidalL2` is nonzero. -/
theorem radialVortexSolenoidalL2_ne_zero : radialVortexSolenoidalL2 ≠ 0 := fun h0 ↦
  radialVortexTestField_toVecL2_ne_zero (congrArg Subtype.val h0)

/-- The Helmholtz--Leray projection fixes the nonzero radial vortex in `SolenoidalL2`. -/
theorem helmholtzLerayProjL_radialVortex :
    helmholtzLerayProjL unitBallOpens2D
        (solenoidalL2SubtypeL unitBallOpens2D radialVortexSolenoidalL2) =
      radialVortexSolenoidalL2 :=
  helmholtzLerayProjL_subtypeL unitBallOpens2D radialVortexSolenoidalL2

/-- Concrete non-trivial witness for `normalComponent` and `tangentialComponent` in `ℝ²`. -/
theorem normal_tangential_witness_fin2 :
    let n : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
    let v : EuclideanSpace ℝ (Fin 2) :=
      (3 : ℝ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        (4 : ℝ) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
    ‖n‖ = 1 ∧
      normalComponent n v = (3 : ℝ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ∧
      tangentialComponent n v = (4 : ℝ) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) ∧
      normalComponent n v ≠ 0 ∧
      tangentialComponent n v ≠ 0 ∧
      ⟪normalComponent n v, tangentialComponent n v⟫_ℝ = 0 ∧
      ‖v‖ ^ 2 = ‖normalComponent n v‖ ^ 2 + ‖tangentialComponent n v‖ ^ 2 := by
  intro n v
  have hn : ‖n‖ = 1 := by simp [n]
  have hinner : ⟪v, n⟫_ℝ = 3 := by
    simp [v, n, inner_add_left, inner_smul_left, EuclideanSpace.inner_single_right]
  have hnormC : normalComponent n v = (3 : ℝ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
    rw [normalComponent_def, hinner]
  have htangC : tangentialComponent n v = (4 : ℝ) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
    rw [tangentialComponent_def, hnormC]; simp [v]
  refine ⟨hn, hnormC, htangC, ?_, ?_, inner_normalComponent_tangentialComponent hn v,
    norm_sq_eq_normal_add_tangential hn v⟩
  · intro h0; have h0' := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) h0; simp [hnormC] at h0'
  · intro h0; have h0' := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1) h0; simp [htangC] at h0'

end Witnesses

end BrinkmanPDE
