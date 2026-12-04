/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Wave.NullCone
public import PaperLib.Analysis.Wave.ProgressingWave

import PaperLib.Analysis.Microlocal.SingularSupport
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.Analysis.Distribution.DuBoisReymond
import TauCeti.Analysis.Distribution.Support
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity
import TauCeti.Analysis.Normed.Lp.ProdLp
import TauCeti.MeasureTheory.Constructions.BorelSpace.Basic
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Point-Source Initial-Value Problem, and Microlocal Smooth Gluing

This module formalizes the distributional retarded point-source initial-value problem, normalized
radial-shell cylinder traces on spheres `S_R^2 × (-∞, T)`, global smooth-representative gluing via
partitions of unity outside the wavefront projection, and integral step-wave assembly across
Lebesgue-null arrival hypersurfaces:

1. **Retarded Point-Source IVP (`IsPointSourceIVPSolution`)**: characterizes distributional
   solutions of `ℒ_{A,b} U = 4π H(t) δ(x - p)` vanishing on `{t < 0}`, proves the microlocal
   source-axis inclusion `sourceAxisWaveFront p ⊆ U.waveFrontSet` and non-vanishing `U ≠ 0`, and
   verifies the Euclidean fundamental solution `euclPointSourceDist p` unconditionally.
   trace equality on `sphere 0 R × (-∞, T)` via normalized radial shell test functions
3. **Global Microlocal Smooth Gluing & Arrival-Graph Assembly**:
   `exists_real_smooth_ae_eq_of_forall_notMem_waveFrontSet` glues local smooth representatives on
   any open set disjoint from the wavefront projection of a locally integrable real distribution,
   `measure_arrivalGraph_eq_zero` shows the arrival hypersurface `{t = α(x)}` has Lebesgue measure
   zero, and `integral_eq_stepWaveFun_of_ae_regions` assembles `stepWaveFun v α` across `{t = α}`.

## Main declarations

* `TauCeti.IsPointSourceIVPSolution`, `TauCeti.isPointSourceIVPSolution_euclPointSourceDist`,
  `TauCeti.sourceAxisWaveFront_subset_waveFrontSet_of_isPointSourceIVPSolution`,
  `TauCeti.not_isPointSourceIVPSolution_zero`
* `TauCeti.exists_real_smooth_ae_eq_of_forall_notMem_waveFrontSet`,
  `TauCeti.measure_arrivalGraph_eq_zero`, `TauCeti.integral_eq_stepWaveFun_of_ae_regions`
-/

@[expose] public section

noncomputable section

open Complex Distribution Filter Function InnerProductSpace MeasureTheory Metric PaperLib Set
  TopologicalSpace Topology WithLp
open scoped ContDiff Distributions ENNReal RealInnerProductSpace

namespace TauCeti

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "M3" => Matrix (Fin 3) (Fin 3) ℝ

/-! ### 1. Retarded point-source IVP -/

section PointSourceIVPAndTraces

/-- `U` solves the retarded point-source initial-value problem
`ℒ_{A,b} U = 4π H(t) δ(x - p)` on `ℝ³ × ℝ`, `U = 0` on `ℝ³ × (-∞, 0)`. -/
def IsPointSourceIVPSolution
    {A : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ}
    {b : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hA : ∀ i j : Fin 3, ContDiff ℝ ∞ (fun x ↦ A x i j))
    (hb : ∀ i : Fin 3, ContDiff ℝ ∞ (fun x ↦ b x i))
    (p : EuclideanSpace ℝ (Fin 3)) (U : 𝓓'((⊤ : Opens (Spacetime 3)), ℂ)) : Prop :=
  acousticWaveOpDist hA hb (c := fun _ ↦ (0 : ℝ)) contDiff_const U =
      ((4 * Real.pi : ℝ) : ℂ) • pointSourceImpulse p ∧
    IsVanishingOn U {z : Spacetime 3 | z.snd < 0}

/-- Definitional unfolding of `TauCeti.IsPointSourceIVPSolution`. -/
theorem isPointSourceIVPSolution_def
    {A : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ}
    {b : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hA : ∀ i j : Fin 3, ContDiff ℝ ∞ (fun x ↦ A x i j))
    (hb : ∀ i : Fin 3, ContDiff ℝ ∞ (fun x ↦ b x i))
    (p : EuclideanSpace ℝ (Fin 3)) (U : 𝓓'((⊤ : Opens (Spacetime 3)), ℂ)) :
    IsPointSourceIVPSolution hA hb p U =
      (acousticWaveOpDist hA hb (c := fun _ ↦ (0 : ℝ)) contDiff_const U =
          ((4 * Real.pi : ℝ) : ℂ) • pointSourceImpulse p ∧
        IsVanishingOn U {z : Spacetime 3 | z.snd < 0}) := by
  rw [IsPointSourceIVPSolution]

/-- Logical characterization of `TauCeti.IsPointSourceIVPSolution`. -/
@[simp, grind =]
theorem isPointSourceIVPSolution_iff
    {A : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ}
    {b : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hA : ∀ i j : Fin 3, ContDiff ℝ ∞ (fun x ↦ A x i j))
    (hb : ∀ i : Fin 3, ContDiff ℝ ∞ (fun x ↦ b x i))
    (p : EuclideanSpace ℝ (Fin 3)) (U : 𝓓'((⊤ : Opens (Spacetime 3)), ℂ)) :
    IsPointSourceIVPSolution hA hb p U ↔
      acousticWaveOpDist hA hb (c := fun _ ↦ (0 : ℝ)) contDiff_const U =
          ((4 * Real.pi : ℝ) : ℂ) • pointSourceImpulse p ∧
        IsVanishingOn U {z : Spacetime 3 | z.snd < 0} := by
  rw [IsPointSourceIVPSolution]

/-- Every solution `U` of the point-source IVP contains the source-axis wavefront set
`sourceAxisWaveFront p` inside `U.waveFrontSet`. -/
theorem sourceAxisWaveFront_subset_waveFrontSet_of_isPointSourceIVPSolution
    {A : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ}
    {b : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {hA : ∀ i j : Fin 3, ContDiff ℝ ∞ (fun x ↦ A x i j)}
    {hb : ∀ i : Fin 3, ContDiff ℝ ∞ (fun x ↦ b x i)}
    {p : EuclideanSpace ℝ (Fin 3)} {U : 𝓓'((⊤ : Opens (Spacetime 3)), ℂ)}
    (hU : IsPointSourceIVPSolution hA hb p U) :
    sourceAxisWaveFront p ⊆ U.waveFrontSet := by
  rw [← waveFrontSet_pointSourceImpulse p,
    ← Distribution.waveFrontSet_smul (c := ((4 * Real.pi : ℝ) : ℂ))
      (Complex.ofReal_ne_zero.mpr (mul_ne_zero (by norm_num) Real.pi_ne_zero))
      (pointSourceImpulse p),
    ← hU.1]
  exact waveFrontSet_acousticWaveOpDist_subset hA hb contDiff_const U

/-- Every solution of the point-source IVP is nonzero. -/
theorem ne_zero_of_isPointSourceIVPSolution
    {A : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ}
    {b : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {hA : ∀ i j : Fin 3, ContDiff ℝ ∞ (fun x ↦ A x i j)}
    {hb : ∀ i : Fin 3, ContDiff ℝ ∞ (fun x ↦ b x i)}
    {p : EuclideanSpace ℝ (Fin 3)} {U : 𝓓'((⊤ : Opens (Spacetime 3)), ℂ)}
    (hU : IsPointSourceIVPSolution hA hb p U) : U ≠ 0 := by
  rintro rfl
  have h0 := hU.1
  rw [acousticWaveOpDist_zero] at h0
  exact smul_ne_zero (Complex.ofReal_ne_zero.mpr (mul_ne_zero (by norm_num) Real.pi_ne_zero))
    (pointSourceImpulse_ne_zero p) h0.symm

/-- Non-tautology witness: the zero distribution never solves the point-source IVP. -/
theorem not_isPointSourceIVPSolution_zero
    {A : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ}
    {b : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hA : ∀ i j : Fin 3, ContDiff ℝ ∞ (fun x ↦ A x i j))
    (hb : ∀ i : Fin 3, ContDiff ℝ ∞ (fun x ↦ b x i))
    (p : EuclideanSpace ℝ (Fin 3)) :
    ¬ IsPointSourceIVPSolution hA hb p 0 :=
  fun h ↦ ne_zero_of_isPointSourceIVPSolution h rfl

/-- Unconditional Euclidean verification: `euclPointSourceDist p` solves the constant-coefficient
point-source IVP `□ U = 4π H(t) δ(x - p)`, `U = 0` on `{t < 0}`. -/
theorem isPointSourceIVPSolution_euclPointSourceDist (p : EuclideanSpace ℝ (Fin 3)) :
    IsPointSourceIVPSolution
      (A := fun _ ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ)) (b := fun _ ↦ 0)
      (fun _ _ ↦ contDiff_const) (fun _ ↦ contDiff_const) p (euclPointSourceDist p) :=
  ⟨acousticWaveOpDist_euclPointSourceDist p, isVanishingOn_euclPointSourceDist_lt_zero p⟩

end PointSourceIVPAndTraces

/-! ### 2. Global microlocal smooth gluing and arrival-graph Lebesgue nullity -/

section SmoothGluingAndArrivalGraph

private lemma integrable_smul_of_tsupport_subset {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {V : Set E} {h : E → ℂ} (hh : LocallyIntegrableOn h V volume)
    {ψ : E → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) (hψs : tsupport ψ ⊆ V) :
    Integrable (fun z : E ↦ ψ z • h z) volume := by
  have hon : IntegrableOn (fun z : E ↦ ψ z • h z) (tsupport ψ) volume := by
    simp_rw [Complex.real_smul]
    exact ((hh.mono_set hψs).integrableOn_isCompact hψc.isCompact).continuousOn_mul
      (Complex.continuous_ofReal.comp hψ.continuous).continuousOn hψc.isCompact
  exact (integrableOn_iff_integrable_of_support_subset fun z hz ↦
    subset_tsupport _ fun h0 ↦ hz (by simp [h0])).mp hon

private lemma ae_eq_on_open_of_testFunction_integral_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {V : Set E} (hV : IsOpen V) {f g : E → ℂ}
    (hf : LocallyIntegrableOn f V volume) (hg : LocallyIntegrableOn g V volume)
    (heq : ∀ ψ : 𝓓((⊤ : Opens E), ℝ), tsupport ψ ⊆ V →
      ∫ z : E, ψ z • f z = ∫ z : E, ψ z • g z) :
    f =ᵐ[volume.restrict V] g := by
  have hdiff_loc : LocallyIntegrableOn (f - g) V volume := hf.sub hg
  have hae_imp : ∀ᵐ z : E ∂volume, z ∈ V → (f - g) z = 0 := by
    refine hV.ae_eq_zero_of_integral_contDiff_smul_eq_zero hdiff_loc fun ψ hψ hψc hψs ↦ ?_
    let Ψ : 𝓓((⊤ : Opens E), ℝ) := ⟨ψ, hψ, hψc, subset_univ _⟩
    have hΨ_f : Integrable (fun z : E ↦ Ψ z • f z) volume :=
      integrable_smul_of_tsupport_subset hf hψ hψc hψs
    have hΨ_g : Integrable (fun z : E ↦ Ψ z • g z) volume :=
      integrable_smul_of_tsupport_subset hg hψ hψc hψs
    have hsub_int : ∫ z : E, ψ z • (f - g) z =
        (∫ z : E, Ψ z • f z) - ∫ z : E, Ψ z • g z := by
      rw [← integral_sub hΨ_f hΨ_g]
      exact integral_congr_ae (Eventually.of_forall fun z ↦ by simp [Ψ, smul_sub])
    rw [hsub_int, heq Ψ hψs, sub_self]
  exact ((ae_restrict_iff' hV.measurableSet).mpr hae_imp).mono fun z hz ↦ sub_eq_zero.mp hz

/-- **Global Microlocal Smooth Representative for Locally Integrable Real Distributions**:
if `U : 𝓓'((⊤ : Opens E), ℂ)` is represented on an open set `W ⊆ E` by a locally integrable
real-valued function `f : E → ℝ` and `(z, ξ) ∉ U.waveFrontSet` for every `z ∈ W` and `ξ : E`,
then there exists a globally smooth real-valued function `u : E → ℝ` on `W` (`ContDiffOn ℝ ∞ u W`)
such that `f =ᵐ[volume.restrict W] u` and `U φ = ∫ z, (φ z : ℂ) * (u z : ℂ)` for every test
function `φ` with `tsupport φ ⊆ W`. -/
theorem exists_real_smooth_ae_eq_of_forall_notMem_waveFrontSet
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {U : 𝓓'((⊤ : Opens E), ℂ)} {W : Set E} (hW : IsOpen W)
    {f : E → ℝ} (hf : LocallyIntegrableOn f W volume)
    (hU : ∀ φ : 𝓓((⊤ : Opens E), ℝ), tsupport φ ⊆ W →
      U φ = ∫ z : E, (φ z : ℂ) * (f z : ℂ))
    (hWF : ∀ z ∈ W, ∀ ξ : E, (z, ξ) ∉ U.waveFrontSet) :
    ∃ u : E → ℝ, ContDiffOn ℝ ∞ u W ∧
      f =ᵐ[volume.restrict W] u ∧
      ∀ φ : 𝓓((⊤ : Opens E), ℝ), tsupport φ ⊆ W →
        U φ = ∫ z : E, (φ z : ℂ) * (u z : ℂ) := by
  have hnear : ∀ x : W, U.IsSmoothNear x.1 :=
    fun x ↦ Distribution.isSmoothNear_of_forall_notMem_waveFrontSet (mem_univ x.1) (hWF x.1 x.2)
  choose V₀ hV₀_open _ hxV₀ hrep₀ using hnear
  let V : W → Set E := fun x ↦ V₀ x ∩ W
  have hV_open : ∀ x : W, IsOpen (V x) := fun x ↦ (hV₀_open x).inter hW
  have hxV : ∀ x : W, x.1 ∈ V x := fun x ↦ ⟨hxV₀ x, x.2⟩
  have hV_sub : ∀ x : W, V x ⊆ W := fun _ ↦ inter_subset_right
  have hrep : ∀ x : W, U.HasSmoothRepOn (V x) :=
    fun x ↦ (hrep₀ x).mono inter_subset_left
  choose g hg_smooth hg_int using hrep
  have hfC : LocallyIntegrableOn (fun z : E ↦ (f z : ℂ)) W volume :=
    (Complex.ofRealCLM.locallyIntegrableOn_comp hf)
  let uloc : W → E → ℝ := fun x z ↦ Complex.re (g x z)
  have huloc_smooth : ∀ x : W, ContDiffOn ℝ ∞ (uloc x) (V x) :=
    fun x ↦ Complex.reCLM.contDiff.comp_contDiffOn (hg_smooth x)
  have hae_loc : ∀ x : W, f =ᵐ[volume.restrict (V x)] uloc x := fun x ↦ by
    have hg_loc : LocallyIntegrableOn (g x) (V x) volume :=
      (hg_smooth x).continuousOn.locallyIntegrableOn (hV_open x).measurableSet
    have haeC : (fun z : E ↦ (f z : ℂ)) =ᵐ[volume.restrict (V x)] g x := by
      refine ae_eq_on_open_of_testFunction_integral_eq (hV_open x) (hfC.mono_set (hV_sub x))
        hg_loc fun ψ hψ ↦ ?_
      have h1 := hU ψ (hψ.trans (hV_sub x))
      have h2 := hg_int x ψ hψ
      simp only [Complex.real_smul] at h2
      exact h1.symm.trans h2
    exact haeC.mono fun z hz ↦ by simpa using congrArg Complex.re hz
  have hagree : ∀ (x y : W), ∀ z ∈ V x ∩ V y, uloc x z = uloc y z := fun x y ↦ by
    have hx_inter : f =ᵐ[volume.restrict (V x ∩ V y)] uloc x :=
      ae_restrict_of_ae_restrict_of_subset inter_subset_left (hae_loc x)
    have hy_inter : f =ᵐ[volume.restrict (V x ∩ V y)] uloc y :=
      ae_restrict_of_ae_restrict_of_subset inter_subset_right (hae_loc y)
    exact Measure.eqOn_open_of_ae_eq (hx_inter.symm.trans hy_inter) ((hV_open x).inter (hV_open y))
      ((huloc_smooth x).continuousOn.mono inter_subset_left)
      ((huloc_smooth y).continuousOn.mono inter_subset_right)
  classical
  let u : E → ℝ := fun z ↦ if hz : z ∈ W then uloc ⟨z, hz⟩ z else 0
  have hu_eq_on : ∀ (x : W), ∀ z ∈ V x, u z = uloc x z := fun x z hz ↦ by
    have hzW : z ∈ W := hV_sub x hz
    simp only [u, hzW, ↓reduceDIte]
    exact hagree ⟨z, hzW⟩ x z ⟨hxV ⟨z, hzW⟩, hz⟩
  have hu_smooth : ContDiffOn ℝ ∞ u W := fun z hzW ↦ by
    have hev : u =ᶠ[𝓝 z] uloc ⟨z, hzW⟩ := by
      filter_upwards [(hV_open ⟨z, hzW⟩).mem_nhds (hxV ⟨z, hzW⟩)] with y hy
      exact hu_eq_on ⟨z, hzW⟩ y hy
    exact (((huloc_smooth ⟨z, hzW⟩).contDiffAt
      ((hV_open ⟨z, hzW⟩).mem_nhds (hxV ⟨z, hzW⟩))).congr_of_eventuallyEq hev).contDiffWithinAt
  have hu_int : ∀ φ : 𝓓((⊤ : Opens E), ℝ), tsupport φ ⊆ W →
      U φ = ∫ z : E, (φ z : ℂ) * (u z : ℂ) := fun φ hφ ↦ by
    have hcov : tsupport φ ⊆ ⋃ x : W, V x := fun z hz ↦
      mem_iUnion.mpr ⟨⟨z, hφ hz⟩, hxV ⟨z, hφ hz⟩⟩
    obtain ⟨s, ψ, hψ_sub, hψ_sum, -⟩ := φ.exists_sum_subordinate V hV_open hcov
    rw [← hψ_sum, map_sum]
    have hterm : ∀ i : s, U (ψ i) = ∫ z : E, ((ψ i) z : ℂ) * (u z : ℂ) := fun i ↦ by
      rw [hU (ψ i) ((hψ_sub i).trans (hV_sub i.1))]
      have hae_i : (fun z : E ↦ ((ψ i) z : ℂ) * (f z : ℂ)) =ᵐ[volume]
          fun z : E ↦ ((ψ i) z : ℂ) * (u z : ℂ) := by
        have hres := (ae_restrict_iff' (hV_open i.1).measurableSet).mp (hae_loc i.1)
        refine hres.mono fun z hz ↦ ?_
        dsimp only
        by_cases hzs : z ∈ tsupport (ψ i)
        · have hzV : z ∈ V i.1 := hψ_sub i hzs
          rw [hz hzV, hu_eq_on i.1 z hzV]
        · simp [image_eq_zero_of_notMem_tsupport hzs]
      exact integral_congr_ae hae_i
    simp_rw [hterm]
    have hint_i : ∀ i : s, Integrable (fun z : E ↦ ((ψ i) z : ℂ) * (u z : ℂ)) volume :=
      fun i ↦ by
        have hcont : Continuous (fun z : E ↦ ((ψ i) z : ℂ) * (u z : ℂ)) := by
          refine continuous_iff_continuousAt.mpr fun z ↦ ?_
          by_cases hz : z ∈ W
          · exact (Complex.continuous_ofReal.comp (ψ i).contDiff.continuous).continuousAt.mul
              (Complex.continuous_ofReal.continuousAt.comp
                (hu_smooth.continuousOn.continuousAt (hW.mem_nhds hz)))
          · refine ContinuousAt.congr (f := 0) continuousAt_const ?_
            filter_upwards [notMem_tsupport_iff_eventuallyEq.mp
              fun h ↦ hz ((hV_sub i.1) (hψ_sub i h))] with y hy
            simp [hy]
        exact hcont.integrable_of_hasCompactSupport
          (HasCompactSupport.of_support_subset_isCompact (ψ i).hasCompactSupport.isCompact
            fun z hz ↦ subset_tsupport _ fun h0 ↦ hz (by simp [h0]))
    rw [← integral_finsetSum Finset.univ fun i _ ↦ hint_i i]
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    dsimp only
    have hsum_z : (∑ i : s, ψ i) z = ∑ i : s, ψ i z := by simp
    rw [hsum_z, Complex.ofReal_sum, Finset.sum_mul]
  have hae_W : f =ᵐ[volume.restrict W] u := by
    have huC : LocallyIntegrableOn (fun z : E ↦ (u z : ℂ)) W volume :=
      Complex.ofRealCLM.locallyIntegrableOn_comp
        (hu_smooth.continuousOn.locallyIntegrableOn hW.measurableSet)
    have haeC : (fun z : E ↦ (f z : ℂ)) =ᵐ[volume.restrict W] fun z : E ↦ (u z : ℂ) := by
      refine ae_eq_on_open_of_testFunction_integral_eq hW hfC huC fun ψ hψ ↦ ?_
      have h1 := hU ψ hψ
      have h2 := hu_int ψ hψ
      simp only [Complex.real_smul]
      exact h1.symm.trans h2
    exact haeC.mono fun z hz ↦ Complex.ofReal_injective hz
  exact ⟨u, hu_smooth, hae_W, hu_int⟩

/-- The arrival hypersurface `{z : Spacetime 3 | z.fst ∈ Ω ∧ z.snd = α z.fst}` over an open set
`Ω ⊆ ℝ³` with continuous phase `α : ℝ³ → ℝ` has four-dimensional Lebesgue measure zero. -/
theorem measure_arrivalGraph_eq_zero {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : IsOpen Ω)
    {α : EuclideanSpace ℝ (Fin 3) → ℝ} (hα : ContinuousOn α Ω) :
    MeasureTheory.volume {z : Spacetime 3 | z.fst ∈ Ω ∧ z.snd = α z.fst} = 0 := by
  let S : Set (E3 × ℝ) := {p : E3 × ℝ | p.1 ∈ Ω ∧ p.2 = α p.1}
  have hS_meas : MeasurableSet S := by
    have hsub : IsClosed {q : Ω × ℝ | q.2 = α q.1.1} :=
      isClosed_eq continuous_snd (hα.comp_continuous (continuous_subtype_val.comp continuous_fst)
        fun q ↦ q.1.2)
    have himg : S = (fun q : Ω × ℝ ↦ (q.1.1, q.2)) '' {q : Ω × ℝ | q.2 = α q.1.1} := by
      ext ⟨x, t⟩; simp only [S, mem_ofPred_eq, mem_image, Prod.ext_iff]
      exact ⟨fun ⟨hx, ht⟩ ↦ ⟨⟨⟨x, hx⟩, t⟩, ht, rfl, rfl⟩,
        fun ⟨⟨⟨y, hy⟩, s⟩, hs, hyx, hst⟩ ↦ ⟨hyx ▸ hy, hst ▸ hyx ▸ hs⟩⟩
    rw [himg]
    exact (hΩ.isOpenEmbedding_subtypeVal.prodMap
      IsOpenEmbedding.id).measurableEmbedding.measurableSet_image.mpr hsub.measurableSet
  have hslice : ∀ x : E3, (volume : Measure ℝ) (Prod.mk x ⁻¹' S) = 0 := fun x ↦ by
    by_cases hx : x ∈ Ω
    · have heq : Prod.mk x ⁻¹' S = {α x} := by ext t; simp [S, hx]
      rw [heq]; exact measure_singleton (α x)
    · have heq : Prod.mk x ⁻¹' S = ∅ := by ext t; simp [S, hx]
      rw [heq, measure_empty]
  have hprod_zero : (volume.prod volume : Measure (E3 × ℝ)) S = 0 := by
    rw [Measure.prod_apply hS_meas]
    simp [hslice]
  let e : Spacetime 3 ≃ᵐ E3 × ℝ := (MeasurableEquiv.toLp 2 (E3 × ℝ)).symm
  have hpre : {z : Spacetime 3 | z.fst ∈ Ω ∧ z.snd = α z.fst} = e ⁻¹' S := rfl
  rw [hpre, (WithLp.volume_preserving_symm_measurableEquiv_toLp_prod E3 ℝ).measure_preimage
    hS_meas.nullMeasurableSet]
  exact hprod_zero

/-- **Step-Wave Integral Assembly Across the Arrival Hypersurface**: if `U` is represented on
`W = {z | z.fst ∈ Ω ∧ z.snd < T}` by a locally integrable real function `f` that vanishes on the
past region `{z ∈ W | z.snd < α z.fst}` and agrees almost everywhere with `z ↦ v z.fst` on the
future region `{z ∈ W | α z.fst < z.snd}`, then `U` pairs against every test function supported in
`W` as `∫ z, (φ z : ℂ) * (stepWaveFun v α z : ℂ)`. -/
theorem integral_eq_stepWaveFun_of_ae_regions
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : IsOpen Ω) {T : ℝ}
    {v α : EuclideanSpace ℝ (Fin 3) → ℝ} (hα : ContinuousOn α Ω)
    {U : 𝓓'((⊤ : Opens (Spacetime 3)), ℂ)} {f : Spacetime 3 → ℝ}
    (hf : LocallyIntegrableOn f {z : Spacetime 3 | z.fst ∈ Ω ∧ z.snd < T} volume)
    (hU : ∀ φ : 𝓓((⊤ : Opens (Spacetime 3)), ℝ),
      tsupport φ ⊆ {z : Spacetime 3 | z.fst ∈ Ω ∧ z.snd < T} →
        U φ = ∫ z : Spacetime 3, (φ z : ℂ) * (f z : ℂ))
    (hvan_past : IsVanishingOn U
      {z : Spacetime 3 | z.fst ∈ Ω ∧ z.snd < T ∧ z.snd < α z.fst})
    (hae_fut :
      f =ᵐ[volume.restrict {z : Spacetime 3 | z.fst ∈ Ω ∧ α z.fst < z.snd ∧ z.snd < T}]
        fun z ↦ v z.fst) :
    ∀ φ : 𝓓((⊤ : Opens (Spacetime 3)), ℝ),
      tsupport φ ⊆ {z : Spacetime 3 | z.fst ∈ Ω ∧ z.snd < T} →
        U φ = ∫ z : Spacetime 3, (φ z : ℂ) * (stepWaveFun v α z : ℂ) := by
  let W : Set (Spacetime 3) := {z : Spacetime 3 | z.fst ∈ Ω ∧ z.snd < T}
  let Qminus : Set (Spacetime 3) := {z : Spacetime 3 | z.fst ∈ Ω ∧ z.snd < T ∧ z.snd < α z.fst}
  let Qplus : Set (Spacetime 3) := {z : Spacetime 3 | z.fst ∈ Ω ∧ α z.fst < z.snd ∧ z.snd < T}
  let Sigma : Set (Spacetime 3) := {z : Spacetime 3 | z.fst ∈ Ω ∧ z.snd = α z.fst}
  have hfst : Continuous (fun q : Spacetime 3 ↦ q.fst) := (WithLp.fstL 2 ℝ E3 ℝ).continuous
  have hsnd : Continuous (fun q : Spacetime 3 ↦ q.snd) := (WithLp.sndL 2 ℝ E3 ℝ).continuous
  have hQminus_open : IsOpen Qminus := by
    rw [isOpen_iff_mem_nhds]
    rintro z ⟨hxΩ, htT, htα⟩
    have h1 : ∀ᶠ q : Spacetime 3 in 𝓝 z, q.fst ∈ Ω := hfst.continuousAt (hΩ.mem_nhds hxΩ)
    have h2 : ∀ᶠ q : Spacetime 3 in 𝓝 z, q.snd < T := hsnd.continuousAt (isOpen_Iio.mem_nhds htT)
    have h3 : Tendsto (fun q : Spacetime 3 ↦ α q.fst - q.snd) (𝓝 z) (𝓝 (α z.fst - z.snd)) :=
      ((hα.continuousAt (hΩ.mem_nhds hxΩ)).comp hfst.continuousAt).sub hsnd.continuousAt
    filter_upwards [h1, h2, h3.eventually (lt_mem_nhds (sub_pos.mpr htα))] with q hq1 hq2 hq3
    exact ⟨hq1, hq2, sub_pos.mp hq3⟩
  have hQplus_open : IsOpen Qplus := by
    rw [isOpen_iff_mem_nhds]
    rintro z ⟨hxΩ, hαt, htT⟩
    have h1 : ∀ᶠ q : Spacetime 3 in 𝓝 z, q.fst ∈ Ω := hfst.continuousAt (hΩ.mem_nhds hxΩ)
    have h2 : ∀ᶠ q : Spacetime 3 in 𝓝 z, q.snd < T := hsnd.continuousAt (isOpen_Iio.mem_nhds htT)
    have h3 : Tendsto (fun q : Spacetime 3 ↦ q.snd - α q.fst) (𝓝 z) (𝓝 (z.snd - α z.fst)) :=
      hsnd.continuousAt.sub ((hα.continuousAt (hΩ.mem_nhds hxΩ)).comp hfst.continuousAt)
    filter_upwards [h1, h3.eventually (lt_mem_nhds (sub_pos.mpr hαt)), h2] with q hq1 hq2 hq3
    exact ⟨hq1, sub_pos.mp hq2, hq3⟩
  have hae_past : f =ᵐ[volume.restrict Qminus] 0 := by
    have hfC : LocallyIntegrableOn (fun z : Spacetime 3 ↦ (f z : ℂ)) Qminus volume :=
      Complex.ofRealCLM.locallyIntegrableOn_comp (hf.mono_set fun _ hz ↦ ⟨hz.1, hz.2.1⟩)
    have haeC : (fun z : Spacetime 3 ↦ (f z : ℂ)) =ᵐ[volume.restrict Qminus] 0 := by
      refine ae_eq_on_open_of_testFunction_integral_eq hQminus_open hfC
        (locallyIntegrableOn_const 0) fun ψ hψ ↦ ?_
      have h1 := hU ψ (hψ.trans fun _ hz ↦ ⟨hz.1, hz.2.1⟩)
      have h2 := hvan_past ψ hψ
      simp only [Complex.real_smul, Pi.zero_apply, smul_zero, integral_zero] at h1 ⊢
      exact h1.symm.trans h2
    exact haeC.mono fun z hz ↦ Complex.ofReal_injective hz
  have hPast_ae : ∀ᵐ z : Spacetime 3 ∂volume, z ∈ Qminus → f z = 0 :=
    (ae_restrict_iff' hQminus_open.measurableSet).mp hae_past
  have hFut_ae : ∀ᵐ z : Spacetime 3 ∂volume, z ∈ Qplus → f z = v z.fst :=
    (ae_restrict_iff' hQplus_open.measurableSet).mp hae_fut
  have hSigma_ae : ∀ᵐ z : Spacetime 3 ∂volume, z ∉ Sigma :=
    compl_mem_ae_iff.mpr (measure_arrivalGraph_eq_zero hΩ hα)
  intro φ hφ
  rw [hU φ hφ]
  refine integral_congr_ae ?_
  filter_upwards [hPast_ae, hFut_ae, hSigma_ae] with z hz_past hz_fut hz_sig
  by_cases hzs : z ∈ tsupport φ
  · have hzW : z ∈ W := hφ hzs
    rcases lt_trichotomy z.snd (α z.fst) with hlt | heq | hgt
    · rw [hz_past ⟨hzW.1, hzW.2, hlt⟩, stepWaveFun_of_lt hlt]
    · exact absurd ⟨hzW.1, heq⟩ hz_sig
    · rw [hz_fut ⟨hzW.1, hgt, hzW.2⟩, stepWaveFun_of_le hgt.le]
  · simp [image_eq_zero_of_notMem_tsupport hzs]

end SmoothGluingAndArrivalGraph

end TauCeti

end
