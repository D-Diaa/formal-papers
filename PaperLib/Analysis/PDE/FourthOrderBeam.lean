module

public import PaperLib.Analysis.PDE.BoxSineBasis
public import PaperLib.Analysis.Sobolev.OneDimensionalHigher
public import TauCeti.Analysis.Sobolev.W1p.Interval.Representative
public import TauCeti.Analysis.Sobolev.Wkp.Interval

import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order
import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Map
import TauCeti.Analysis.Sobolev.W1p.Interval.Trace
import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreservingEquiv
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.MeasureTheory.Measure.Haar.Unique

/-!
# Fourth-Order Pinned Beam Spectral Space and Sobolev Isomorphism

This module develops the spectral Hilbert space and second-order Sobolev theory for the
fourth-order pinned Euler–Bernoulli beam operator $A \, \partial_\alpha^4$ on $(-1, 1)$ with
values in $\mathbb{R}^d$ under standard Lean axioms:

1. **One-dimensional Dirichlet sine Hilbert basis on `(-1, 1)`**:
   `PinnedBeam.intervalNegOneOneSineBasis` with explicit mode formula
   `φ_n(α) = Real.sqrt (2 / 2) * Real.sin ((n + 1) * π * (α + 1) / 2)`, integral Fourier
   coefficients, and $W^{2,2}(-1, 1) \cap W^{1,2}_0(-1, 1)$ lifting of every mode.
2. **Vector $L^2$ modal expansion and pinned $H^2$ Sobolev space**:
   `PinnedBeam.BeamL2Space d` with coordinate projections, Parseval identity, and modal
   reconstruction, together with `PinnedBeam.PinnedBeamSobolev d`
   ($H^2((-1, 1); \mathbb{R}^d) \cap H^1_0((-1, 1); \mathbb{R}^d)$) and its continuous embedding
   `PinnedBeam.pinnedBeamSobolevToC1L` into $C^1([-1, 1]; \mathbb{R}^d)$.
3. **Spectral bending-energy Hilbert space and Sobolev isomorphism**:
   `PinnedBeam.PinnedBeamEnergy A d` (`PinnedBeam.PinnedBeamSpace A d`) with modal frequencies
   `ω_n = Real.sqrt A * ((n + 1) * π / 2) ^ 2`, Poincaré inequality, isometric equivalence to
   $\ell^2(\mathbb{N}; \mathbb{R}^d)$, twofold integration by parts on $W^{2,2} \cap W^{1,2}_0$,
   the canonical continuous linear equivalence
   `PinnedBeam.pinnedBeamSobolevEquivEnergy : PinnedBeamSobolev d ≃L[ℝ] PinnedBeamEnergy A d`,
   and modal basis vectors `PinnedBeam.beamEnergyMode`.

## Main declarations

* `PinnedBeam.beamSineMode`, `PinnedBeam.intervalNegOneOneSineBasis`,
  `PinnedBeam.coeFn_intervalNegOneOneSineBasis`,
  `PinnedBeam.intervalNegOneOneSineBasis_repr_eq_integral`, `PinnedBeam.exists_wkp_beamSineMode`
* `PinnedBeam.BeamL2Space`, `PinnedBeam.beamL2CoordL`, `PinnedBeam.beamL2OfCoords`,
  `PinnedBeam.beamModeCoeff`, `PinnedBeam.beamL2OfModeSeq`
* `PinnedBeam.pinnedBeamTraceCLM`, `PinnedBeam.pinnedBeamSobolevSubmodule`,
  `PinnedBeam.PinnedBeamSobolev`, `PinnedBeam.BeamC1Space`, `PinnedBeam.pinnedBeamSobolevToC1L`,
  `PinnedBeam.pinnedBeamSobolev_apply_neg_one`, `PinnedBeam.pinnedBeamSobolev_apply_one`,
  `PinnedBeam.hasDerivAt_pinnedBeamSobolev`, `PinnedBeam.contDiffOn_pinnedBeamSobolev`
* `PinnedBeam.beamFreq`, `PinnedBeam.PinnedBeamEnergy`, `PinnedBeam.PinnedBeamSpace`,
  `PinnedBeam.PinnedBeamEnergy.toL2CLM`, `PinnedBeam.PinnedBeamEnergy.lpEquiv`,
  `PinnedBeam.integral_iteratedGradient_mul_beamSineMode`,
  `PinnedBeam.pinnedBeamSobolev_energy_data`, `PinnedBeam.pinnedBeamSobolevEquivEnergy`,
  `PinnedBeam.beamEnergyMode`, `PinnedBeam.inner_beamEnergyMode_eq`
-/

public section

noncomputable section

namespace PinnedBeam

open Filter InnerProductSpace _root_.MeasureTheory Set TauCeti TauCeti.PDE Topology
open scoped ContDiff ENNReal InnerProductSpace Real

/-! ### Section 1: 1D Dirichlet Sine Hilbert Basis on `(-1, 1)` -/

section SineBasisNegOneOne

/-- The `n`-th `L²(-1, 1)`-normalized Dirichlet sine mode
`φ_n(α) = Real.sqrt (2 / 2) * Real.sin ((n + 1) * π * (α + 1) / 2)`. -/
def beamSineMode (n : ℕ) (α : ℝ) : ℝ :=
  Real.sqrt (2 / 2) * Real.sin ((n + 1 : ℝ) * Real.pi * (α + 1) / 2)

/-- Unfolded formula for `beamSineMode`. -/
theorem beamSineMode_def (n : ℕ) (α : ℝ) :
    beamSineMode n α =
      Real.sqrt (2 / 2) * Real.sin ((n + 1 : ℝ) * Real.pi * (α + 1) / 2) := by rfl

@[simp, grind =]
theorem beamSineMode_eq_sin (n : ℕ) (α : ℝ) :
    beamSineMode n α = Real.sin ((n + 1 : ℝ) * Real.pi * (α + 1) / 2) := by
  simp [beamSineMode]

/-- Left-endpoint vanishing `beamSineMode n (-1) = 0`. -/
theorem beamSineMode_neg_one (n : ℕ) : beamSineMode n (-1) = 0 := by simp

/-- Right-endpoint vanishing `beamSineMode n 1 = 0`. -/
theorem beamSineMode_one (n : ℕ) : beamSineMode n 1 = 0 := by
  rw [beamSineMode_eq_sin]
  have harg : (n + 1 : ℝ) * Real.pi * ((1 : ℝ) + 1) / 2 = ((n + 1 : ℕ) : ℝ) * Real.pi := by
    push_cast; ring
  rw [harg]; exact Real.sin_nat_mul_pi (n + 1)

/-- Smoothness (`C^m`, including `C^∞` and `C^ω`) of `beamSineMode n` on `ℝ`. -/
theorem contDiff_beamSineMode (n : ℕ) (m : ℕ∞ω) : ContDiff ℝ m (beamSineMode n) := by
  rw [show beamSineMode n = fun α ↦ Real.sin ((n + 1 : ℝ) * Real.pi * (α + 1) / 2) from
    funext (beamSineMode_eq_sin n)]
  fun_prop

/-- First derivative of `beamSineMode n`. -/
theorem deriv_beamSineMode (n : ℕ) (α : ℝ) :
    deriv (beamSineMode n) α =
      ((n + 1 : ℝ) * Real.pi / 2) * Real.cos ((n + 1 : ℝ) * Real.pi * (α + 1) / 2) := by
  rw [show beamSineMode n = fun x ↦ Real.sin ((n + 1 : ℝ) * Real.pi * (x + 1) / 2) from
    funext (beamSineMode_eq_sin n)]
  have harg : HasDerivAt (fun x : ℝ ↦ (n + 1 : ℝ) * Real.pi * (x + 1) / 2)
      ((n + 1 : ℝ) * Real.pi / 2) α := by
    simpa using (((hasDerivAt_id α).add_const (1 : ℝ)).const_mul
      ((n + 1 : ℝ) * Real.pi)).div_const (2 : ℝ)
  simpa [mul_comm] using harg.sin.deriv

/-- Second derivative eigenfunction identity for `beamSineMode n`. -/
theorem iteratedDeriv_two_beamSineMode (n : ℕ) (α : ℝ) :
    iteratedDeriv 2 (beamSineMode n) α =
      -(((n + 1 : ℝ) * Real.pi / 2) ^ 2) * beamSineMode n α := by
  rw [iteratedDeriv_succ, iteratedDeriv_one,
    show deriv (beamSineMode n) = fun x ↦
      ((n + 1 : ℝ) * Real.pi / 2) * Real.cos ((n + 1 : ℝ) * Real.pi * (x + 1) / 2) from
    funext (deriv_beamSineMode n)]
  have harg : HasDerivAt (fun x : ℝ ↦ (n + 1 : ℝ) * Real.pi * (x + 1) / 2)
      ((n + 1 : ℝ) * Real.pi / 2) α := by
    simpa using (((hasDerivAt_id α).add_const (1 : ℝ)).const_mul
      ((n + 1 : ℝ) * Real.pi)).div_const (2 : ℝ)
  convert (harg.cos.const_mul ((n + 1 : ℝ) * Real.pi / 2)).deriv using 1
  rw [beamSineMode_eq_sin]; ring

private def euc1Equiv : EuclideanSpace ℝ (Fin 1) ≃ᵐ ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)

private lemma volume_preserving_euc1Equiv : MeasurePreserving euc1Equiv volume volume :=
  (MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ).comp
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1))

private lemma preimage_euc1Equiv_Ioo :
    euc1Equiv ⁻¹' Ioo (-1 : ℝ) 1 =
      (openBox (fun _ : Fin 1 ↦ (-1 : ℝ)) (fun _ : Fin 1 ↦ (1 : ℝ)) :
        Set (EuclideanSpace ℝ (Fin 1))) := by
  ext x; simp [euc1Equiv, Fin.forall_fin_one]

private lemma preimage_euc1Equiv_symm_openBox :
    euc1Equiv.symm ⁻¹'
        (openBox (fun _ : Fin 1 ↦ (-1 : ℝ)) (fun _ : Fin 1 ↦ (1 : ℝ)) :
          Set (EuclideanSpace ℝ (Fin 1))) = Ioo (-1 : ℝ) 1 := by
  rw [← preimage_euc1Equiv_Ioo, Set.preimage_preimage]; simp

private def boxToIntervalL2Equiv :
    Lp ℝ 2 (volume.restrict
        (openBox (fun _ : Fin 1 ↦ (-1 : ℝ)) (fun _ : Fin 1 ↦ (1 : ℝ)) :
          Set (EuclideanSpace ℝ (Fin 1)))) ≃ₗᵢ[ℝ]
      Lp ℝ 2 (volume.restrict (Ioo (-1 : ℝ) 1)) :=
  have hmp1 : MeasurePreserving euc1Equiv
      (volume.restrict (openBox (fun _ : Fin 1 ↦ (-1 : ℝ)) (fun _ : Fin 1 ↦ (1 : ℝ)) :
        Set (EuclideanSpace ℝ (Fin 1)))) (volume.restrict (Ioo (-1 : ℝ) 1)) := by
    have h := volume_preserving_euc1Equiv.restrict_preimage
      (measurableSet_Ioo (a := (-1 : ℝ)) (b := 1))
    rwa [preimage_euc1Equiv_Ioo] at h
  have hmp2 : MeasurePreserving euc1Equiv.symm (volume.restrict (Ioo (-1 : ℝ) 1))
      (volume.restrict (openBox (fun _ : Fin 1 ↦ (-1 : ℝ)) (fun _ : Fin 1 ↦ (1 : ℝ)) :
        Set (EuclideanSpace ℝ (Fin 1)))) := by
    have h := volume_preserving_euc1Equiv.symm.restrict_preimage
      (openBox (fun _ : Fin 1 ↦ (-1 : ℝ)) (fun _ : Fin 1 ↦ (1 : ℝ))).isOpen.measurableSet
    rwa [preimage_euc1Equiv_symm_openBox] at h
  Lp.compMeasurePreservingₗᵢEquiv ℝ hmp2 hmp1
    (Filter.Eventually.of_forall euc1Equiv.symm_apply_apply)

/-- The canonical $L^2$-orthonormal Dirichlet sine `HilbertBasis` on `(-1, 1)` indexed by
`n : ℕ`, with modes `φ_n(α) = Real.sqrt (2 / 2) * Real.sin ((n + 1) * π * (α + 1) / 2)`. -/
def intervalNegOneOneSineBasis :
    HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict (Ioo (-1 : ℝ) 1))) :=
  let Bbox :=
    (openBoxSineHilbertBasis (a := fun _ : Fin 1 ↦ (-1 : ℝ)) (b := fun _ : Fin 1 ↦ (1 : ℝ))
      (fun _ ↦ by norm_num)).mapₗᵢ boxToIntervalL2Equiv
  let eIdx : ℕ ≃ (Fin 1 → ℕ) := (Equiv.funUnique (Fin 1) ℕ).symm
  HilbertBasis.mk (Bbox.orthonormal.comp eIdx eIdx.injective)
    (by rw [eIdx.surjective.range_comp, Bbox.dense_span])

/-- Almost-everywhere agreement between `intervalNegOneOneSineBasis n` and `beamSineMode n`. -/
theorem coeFn_intervalNegOneOneSineBasis_eq_mode (n : ℕ) :
    ⇑(intervalNegOneOneSineBasis n) =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)] beamSineMode n := by
  let a₁ : Fin 1 → ℝ := fun _ ↦ -1
  let b₁ : Fin 1 → ℝ := fun _ ↦ 1
  have hab₁ : ∀ i : Fin 1, a₁ i < b₁ i := fun _ ↦ by norm_num
  let eIdx : ℕ ≃ (Fin 1 → ℕ) := (Equiv.funUnique (Fin 1) ℕ).symm
  have hmp1 : MeasurePreserving euc1Equiv
      (volume.restrict (openBox a₁ b₁ : Set (EuclideanSpace ℝ (Fin 1))))
      (volume.restrict (Ioo (-1 : ℝ) 1)) := by
    have h := volume_preserving_euc1Equiv.restrict_preimage
      (measurableSet_Ioo (a := (-1 : ℝ)) (b := 1))
    rwa [preimage_euc1Equiv_Ioo] at h
  have hmp2 : MeasurePreserving euc1Equiv.symm (volume.restrict (Ioo (-1 : ℝ) 1))
      (volume.restrict (openBox a₁ b₁ : Set (EuclideanSpace ℝ (Fin 1)))) := by
    have h := volume_preserving_euc1Equiv.symm.restrict_preimage
      (openBox a₁ b₁).isOpen.measurableSet
    rwa [preimage_euc1Equiv_symm_openBox] at h
  have hbasis : intervalNegOneOneSineBasis n =
      Lp.compMeasurePreservingₗᵢEquiv ℝ hmp2 hmp1
        (Filter.Eventually.of_forall euc1Equiv.symm_apply_apply)
        (openBoxSineHilbertBasis hab₁ (eIdx n)) := by
    simp [intervalNegOneOneSineBasis, boxToIntervalL2Equiv, eIdx, a₁, b₁]
  rw [hbasis]
  have hfn := Lp.coeFn_compMeasurePreservingₗᵢEquiv (p := (2 : ℝ≥0∞)) ℝ hmp2 hmp1
    (Filter.Eventually.of_forall euc1Equiv.symm_apply_apply)
    (openBoxSineHilbertBasis hab₁ (eIdx n))
  have hbox := hmp2.quasiMeasurePreserving.ae_eq_comp
    (coeFn_openBoxSineHilbertBasis hab₁ (eIdx n))
  filter_upwards [hfn, hbox] with α h1 h2
  rw [h1, h2, Function.comp_apply]
  simp [normalizedBoxSineMode_apply, boxSineMode_apply, euc1Equiv, a₁, b₁, eIdx]
  ring_nf
  rw [mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr two_pos), one_mul]

/-- Explicit almost-everywhere formula for `intervalNegOneOneSineBasis n` with normalization
factor `Real.sqrt (2 / 2)`. -/
theorem coeFn_intervalNegOneOneSineBasis_sqrt (n : ℕ) :
    ⇑(intervalNegOneOneSineBasis n) =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)]
      fun α ↦ Real.sqrt (2 / 2) * Real.sin ((n + 1 : ℝ) * Real.pi * (α + 1) / 2) :=
  coeFn_intervalNegOneOneSineBasis_eq_mode n

/-- Explicit almost-everywhere formula for `intervalNegOneOneSineBasis n` on `(-1, 1)`. -/
theorem coeFn_intervalNegOneOneSineBasis (n : ℕ) :
    ⇑(intervalNegOneOneSineBasis n) =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)]
      fun α ↦ Real.sin ((n + 1 : ℝ) * Real.pi * (α + 1) / 2) := by
  filter_upwards [coeFn_intervalNegOneOneSineBasis_eq_mode n] with α hα
  simpa [beamSineMode_eq_sin] using hα

/-- Interval-integral formula for the `n`-th Fourier sine coefficient in `L²(-1, 1)`. -/
theorem intervalNegOneOneSineBasis_repr_eq_integral
    (f : Lp ℝ 2 (volume.restrict (Ioo (-1 : ℝ) 1))) (n : ℕ) :
    intervalNegOneOneSineBasis.repr f n =
      ∫ α in (-1 : ℝ)..1, Real.sin ((n + 1 : ℝ) * Real.pi * (α + 1) / 2) * f α := by
  rw [HilbertBasis.repr_apply_apply, L2.inner_def,
    intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1), integral_Ioc_eq_integral_Ioo]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_intervalNegOneOneSineBasis n] with α hα
  rw [hα, RCLike.inner_apply, conj_trivial, mul_comm]

/-- Every Dirichlet sine mode `beamSineMode n` belongs to `W^{2,2}(-1, 1)` with zero boundary
trace at `α = -1` and `α = 1`. -/
theorem exists_wkp_beamSineMode (n : ℕ) :
    ∃ w : Wkp volume ⟨Ioo (-1 : ℝ) 1, isOpen_Ioo⟩ 2 2,
      Wkp.value 2 w = intervalNegOneOneSineBasis n ∧
      (W1p.gradient (Wkp.lowerOrder 1 w) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)]
        deriv (beamSineMode n) ∧
      (fun α ↦ Wkp.iteratedGradient 1 w α 1) =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)]
        iteratedDeriv 2 (beamSineMode n) ∧
      W1p.intervalTraceL (by norm_num : (-1 : ℝ) < 1) (Wkp.lowerOrder 1 w) = (0, 0) := by
  have h0 : MemLp (beamSineMode n) 2 (volume.restrict (Ioo (-1 : ℝ) 1)) :=
    MemLp.of_bound (contDiff_beamSineMode n 2).continuous.aestronglyMeasurable 1
      (ae_of_all _ fun α ↦ by
        rw [Real.norm_eq_abs, beamSineMode_eq_sin]; exact Real.abs_sin_le_one _)
  have h1 : MemLp (deriv (beamSineMode n)) 2 (volume.restrict (Ioo (-1 : ℝ) 1)) := by
    have hcont : Continuous (deriv (beamSineMode n)) := by
      rw [show deriv (beamSineMode n) = fun α ↦ ((n + 1 : ℝ) * Real.pi / 2) *
          Real.cos ((n + 1 : ℝ) * Real.pi * (α + 1) / 2) from funext (deriv_beamSineMode n)]
      fun_prop
    refine MemLp.of_bound hcont.aestronglyMeasurable ((n + 1 : ℝ) * Real.pi / 2)
      (ae_of_all _ fun α ↦ ?_)
    rw [deriv_beamSineMode, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ (n + 1 : ℝ) * Real.pi / 2)]
    exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
  have h2 : MemLp (iteratedDeriv 2 (beamSineMode n)) 2 (volume.restrict (Ioo (-1 : ℝ) 1)) := by
    have hcont : Continuous (iteratedDeriv 2 (beamSineMode n)) := by
      rw [show iteratedDeriv 2 (beamSineMode n) = fun α ↦
          -(((n + 1 : ℝ) * Real.pi / 2) ^ 2) * beamSineMode n α from
        funext (iteratedDeriv_two_beamSineMode n)]
      exact continuous_const.mul (contDiff_beamSineMode n 2).continuous
    refine MemLp.of_bound hcont.aestronglyMeasurable (((n + 1 : ℝ) * Real.pi / 2) ^ 2)
      (ae_of_all _ fun α ↦ ?_)
    rw [iteratedDeriv_two_beamSineMode, Real.norm_eq_abs, abs_mul, abs_neg,
      abs_of_nonneg (sq_nonneg _), beamSineMode_eq_sin]
    exact mul_le_of_le_one_right (sq_nonneg _) (Real.abs_sin_le_one _)
  obtain ⟨w, hw0, hw1, hw2⟩ :=
    Wkp.exists_two_of_contDiffOn (contDiff_beamSineMode n 2).contDiffOn h0 h1 h2
  have hrep : W1p.intervalRepresentativeL (by norm_num : (-1 : ℝ) < 1) (Wkp.firstOrder 1 w) =
      ⟨fun t : Icc (-1 : ℝ) 1 ↦ beamSineMode n t.1,
        (contDiff_beamSineMode n 2).continuous.continuousOn.comp_continuous
          continuous_subtype_val fun t ↦ t.2⟩ := by
    refine (W1p.intervalRepresentativeL_eq_iff (by norm_num : (-1 : ℝ) < 1) _ _).2 ?_
    filter_upwards [hw0, ae_restrict_mem measurableSet_Ioo] with t ht hmem
    simpa [projIcc_of_mem (by norm_num : (-1 : ℝ) ≤ 1) (Ioo_subset_Icc_self hmem)] using ht
  refine ⟨w, Lp.ext (hw0.trans (coeFn_intervalNegOneOneSineBasis_eq_mode n).symm), hw1, hw2, ?_⟩
  rw [← Wkp.firstOrder_one w, W1p.intervalTraceL_apply, hrep]
  exact Prod.ext (beamSineMode_neg_one n) (beamSineMode_one n)

end SineBasisNegOneOne

/-! ### Section 2: Pinned `H²` Sobolev Space, `C¹` Embedding, and Spectral Energy Space -/

section PinnedBeamSpaces

/-- The canonical Hilbert space `L²((-1, 1); ℝ^d)` of square-integrable `ℝ^d`-valued curves on
`(-1, 1)`. -/
abbrev BeamL2Space (d : ℕ) : Type :=
  Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ioo (-1 : ℝ) 1))

/-- Continuous linear map extracting the `i`-th scalar `L²(-1, 1)` component of `w : BeamL2Space d`.
-/
def beamL2CoordL (d : ℕ) (i : Fin d) :
    BeamL2Space d →L[ℝ] Lp ℝ 2 (volume.restrict (Ioo (-1 : ℝ) 1)) :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).compLpL 2 (volume.restrict (Ioo (-1 : ℝ) 1))

/-- Almost-everywhere coordinate evaluation formula for `beamL2CoordL`. -/
theorem beamL2CoordL_apply_ae (d : ℕ) (i : Fin d) (w : BeamL2Space d) :
    (beamL2CoordL d i w : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)] fun α ↦ w α i := by
  filter_upwards [(EuclideanSpace.proj (𝕜 := ℝ) i).coeFn_compLpL (p := 2)
    (μ := volume.restrict (Ioo (-1 : ℝ) 1)) w] with α hα
  simpa [beamL2CoordL] using hα

private lemma memLp_beamL2OfCoords {d : ℕ}
    (g : Fin d → Lp ℝ 2 (volume.restrict (Ioo (-1 : ℝ) 1))) :
    MemLp (fun α ↦ WithLp.toLp 2 (fun i ↦ g i α)) 2 (volume.restrict (Ioo (-1 : ℝ) 1)) := by
  have hsum : (fun α ↦ WithLp.toLp 2 (fun i ↦ g i α)) =
      ∑ i : Fin d, fun α ↦ g i α • EuclideanSpace.single i (1 : ℝ) := by
    ext α j; simp [Finset.sum_apply, Pi.single_apply]
  rw [hsum]
  refine Finset.sum_induction _ (fun f ↦ MemLp f 2 (volume.restrict (Ioo (-1 : ℝ) 1)))
    (fun _ _ ha hb ↦ ha.add hb) MemLp.zero fun i _ ↦ ?_
  exact (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
    (EuclideanSpace.single i (1 : ℝ))).comp_memLp' (Lp.memLp (g i))

/-- Assemble `d` scalar `L²(-1, 1)` components into a vector curve in `BeamL2Space d`. -/
def beamL2OfCoords (d : ℕ) (g : Fin d → Lp ℝ 2 (volume.restrict (Ioo (-1 : ℝ) 1))) :
    BeamL2Space d :=
  (memLp_beamL2OfCoords g).toLp (fun α ↦ WithLp.toLp 2 (fun i ↦ g i α))

/-- Almost-everywhere representative of `beamL2OfCoords d g`. -/
theorem coeFn_beamL2OfCoords (d : ℕ)
    (g : Fin d → Lp ℝ 2 (volume.restrict (Ioo (-1 : ℝ) 1))) :
    ⇑(beamL2OfCoords d g) =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)]
      fun α ↦ WithLp.toLp 2 (fun i ↦ g i α) :=
  (memLp_beamL2OfCoords g).coeFn_toLp

@[simp, grind =]
theorem beamL2CoordL_beamL2OfCoords (d : ℕ)
    (g : Fin d → Lp ℝ 2 (volume.restrict (Ioo (-1 : ℝ) 1))) (i : Fin d) :
    beamL2CoordL d i (beamL2OfCoords d g) = g i := by
  apply Lp.ext
  filter_upwards [beamL2CoordL_apply_ae d i (beamL2OfCoords d g),
    coeFn_beamL2OfCoords d g] with α h1 h2
  rw [h1]
  exact congrArg (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) h2

/-- Reassembling the scalar coordinate projections of `w : BeamL2Space d` recovers `w`. -/
theorem beamL2OfCoords_beamL2CoordL (d : ℕ) (w : BeamL2Space d) :
    beamL2OfCoords d (fun i ↦ beamL2CoordL d i w) = w := by
  apply Lp.ext
  filter_upwards [coeFn_beamL2OfCoords d (fun i ↦ beamL2CoordL d i w),
    (Filter.eventually_all_finset Finset.univ).2 fun i _ ↦
      beamL2CoordL_apply_ae d i w] with α h1 h2
  rw [h1]
  ext i
  exact h2 i (Finset.mem_univ i)

/-- Coordinatewise decomposition of the `L²((-1, 1); ℝ^d)` inner product. -/
theorem inner_beamL2Space_eq_sum (d : ℕ) (w₁ w₂ : BeamL2Space d) :
    ⟪w₁, w₂⟫_ℝ = ∑ i : Fin d, ⟪beamL2CoordL d i w₁, beamL2CoordL d i w₂⟫_ℝ := by
  rw [L2.inner_def]
  have hint : ∀ i : Fin d, Integrable (fun α ↦ w₁ α i * w₂ α i)
      (volume.restrict (Ioo (-1 : ℝ) 1)) := fun i ↦ by
    refine ((Lp.memLp (beamL2CoordL d i w₁)).integrable_mul
      (Lp.memLp (beamL2CoordL d i w₂))).congr ?_
    filter_upwards [beamL2CoordL_apply_ae d i w₁, beamL2CoordL_apply_ae d i w₂] with α ha hb
    exact congrArg₂ (· * ·) ha hb
  have hsum : ∀ s : Finset (Fin d),
      Integrable (fun α ↦ ∑ i ∈ s, w₁ α i * w₂ α i) (volume.restrict (Ioo (-1 : ℝ) 1)) ∧
        (∫ α in Ioo (-1 : ℝ) 1, ∑ i ∈ s, w₁ α i * w₂ α i) =
          ∑ i ∈ s, ∫ α in Ioo (-1 : ℝ) 1, w₁ α i * w₂ α i := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact ⟨(hint a).add ih.1, by rw [integral_add (hint a) ih.1, ih.2]⟩
  rw [show (fun α ↦ ⟪w₁ α, w₂ α⟫_ℝ) = fun α ↦ ∑ i : Fin d, w₁ α i * w₂ α i by
    ext α; simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _, (hsum Finset.univ).2]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [beamL2CoordL_apply_ae d i w₁, beamL2CoordL_apply_ae d i w₂] with α ha hb
  rw [ha, hb, RCLike.inner_apply, conj_trivial, mul_comm]

/-- The `n`-th vector Dirichlet sine Fourier coefficient of `w : BeamL2Space d` in
`EuclideanSpace ℝ (Fin d)`. -/
def beamModeCoeff (d : ℕ) (w : BeamL2Space d) (n : ℕ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i ↦ intervalNegOneOneSineBasis.repr (beamL2CoordL d i w) n)

@[simp, grind =] theorem beamModeCoeff_apply (d : ℕ) (w : BeamL2Space d) (n : ℕ) (i : Fin d) :
    beamModeCoeff d w n i = intervalNegOneOneSineBasis.repr (beamL2CoordL d i w) n := by rfl

@[simp, grind =] theorem beamModeCoeff_zero (d : ℕ) (n : ℕ) :
    beamModeCoeff d (0 : BeamL2Space d) n = 0 := by ext i; simp

@[simp, grind =] theorem beamModeCoeff_add (d : ℕ) (w₁ w₂ : BeamL2Space d) (n : ℕ) :
    beamModeCoeff d (w₁ + w₂) n = beamModeCoeff d w₁ n + beamModeCoeff d w₂ n := by ext i; simp

@[simp, grind =] theorem beamModeCoeff_neg (d : ℕ) (w : BeamL2Space d) (n : ℕ) :
    beamModeCoeff d (-w) n = -beamModeCoeff d w n := by ext i; simp

@[simp, grind =] theorem beamModeCoeff_sub (d : ℕ) (w₁ w₂ : BeamL2Space d) (n : ℕ) :
    beamModeCoeff d (w₁ - w₂) n = beamModeCoeff d w₁ n - beamModeCoeff d w₂ n := by ext i; simp

@[simp, grind =] theorem beamModeCoeff_smul (d : ℕ) (c : ℝ) (w : BeamL2Space d) (n : ℕ) :
    beamModeCoeff d (c • w) n = c • beamModeCoeff d w n := by ext i; simp

/-- Vector Dirichlet sine Fourier coefficients uniquely determine `w : BeamL2Space d`. -/
theorem beamModeCoeff_injective (d : ℕ) : Function.Injective (beamModeCoeff d) := by
  intro w₁ w₂ h
  rw [← beamL2OfCoords_beamL2CoordL d w₁, ← beamL2OfCoords_beamL2CoordL d w₂]
  congr 1; funext i; apply intervalNegOneOneSineBasis.repr.injective; ext n
  exact congrArg (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) (congrFun h n)

/-- Bessel bound `‖ŵ_n‖ ≤ ‖w‖_{L²}` for each vector sine mode coefficient. -/
theorem norm_beamModeCoeff_le (d : ℕ) (w : BeamL2Space d) (n : ℕ) :
    ‖beamModeCoeff d w n‖ ≤ ‖w‖ := by
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_iff.mpr ⟨norm_nonneg w, ?_⟩
  calc ∑ i : Fin d, ‖beamModeCoeff d w n i‖ ^ 2
      ≤ ∑ i : Fin d, ‖beamL2CoordL d i w‖ ^ 2 := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [beamModeCoeff_apply, Real.norm_eq_abs, sq_abs]
        have h2 := lp.norm_apply_le_norm (by norm_num : (2 : ENNReal) ≠ 0)
          (intervalNegOneOneSineBasis.repr (beamL2CoordL d i w)) n
        rw [Real.norm_eq_abs, intervalNegOneOneSineBasis.repr.norm_map] at h2
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h2 2
    _ = ‖w‖ ^ 2 := by simpa [real_inner_self_eq_norm_sq] using (inner_beamL2Space_eq_sum d w w).symm

/-- Parseval `HasSum` identity for the inner product on `BeamL2Space d`. -/
theorem hasSum_inner_beamModeCoeff (d : ℕ) (w₁ w₂ : BeamL2Space d) :
    HasSum (fun n : ℕ ↦ ⟪beamModeCoeff d w₁ n, beamModeCoeff d w₂ n⟫_ℝ) ⟪w₁, w₂⟫_ℝ := by
  have hpt : (fun n : ℕ ↦ ⟪beamModeCoeff d w₁ n, beamModeCoeff d w₂ n⟫_ℝ) =
      fun n : ℕ ↦ ∑ i : Fin d, intervalNegOneOneSineBasis.repr (beamL2CoordL d i w₁) n *
        intervalNegOneOneSineBasis.repr (beamL2CoordL d i w₂) n := by
    ext n
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, beamModeCoeff_apply]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  rw [hpt, inner_beamL2Space_eq_sum]
  refine hasSum_sum fun i _ ↦ ?_
  refine (intervalNegOneOneSineBasis.hasSum_inner_mul_inner
    (beamL2CoordL d i w₁) (beamL2CoordL d i w₂)).congr_fun fun n ↦ ?_
  rw [HilbertBasis.repr_apply_apply, HilbertBasis.repr_apply_apply,
    real_inner_comm (beamL2CoordL d i w₁), mul_comm]

/-- Parseval `tsum` identity for the inner product on `BeamL2Space d`. -/
theorem tsum_inner_beamModeCoeff (d : ℕ) (w₁ w₂ : BeamL2Space d) :
    ∑' n : ℕ, ⟪beamModeCoeff d w₁ n, beamModeCoeff d w₂ n⟫_ℝ = ⟪w₁, w₂⟫_ℝ :=
  (hasSum_inner_beamModeCoeff d w₁ w₂).tsum_eq

/-- Square-summability of vector Dirichlet sine coefficients of `w : BeamL2Space d`. -/
theorem summable_norm_sq_beamModeCoeff (d : ℕ) (w : BeamL2Space d) :
    Summable (fun n : ℕ ↦ ‖beamModeCoeff d w n‖ ^ 2) := by
  simpa [real_inner_self_eq_norm_sq] using (hasSum_inner_beamModeCoeff d w w).summable

/-- Parseval norm-squared identity `∑' n, ‖ŵ_n‖² = ‖w‖²` on `BeamL2Space d`. -/
theorem tsum_norm_sq_beamModeCoeff (d : ℕ) (w : BeamL2Space d) :
    ∑' n : ℕ, ‖beamModeCoeff d w n‖ ^ 2 = ‖w‖ ^ 2 := by
  simpa [real_inner_self_eq_norm_sq] using tsum_inner_beamModeCoeff d w w

/-- Reconstruct an element of `BeamL2Space d` from any square-summable sequence of modal vectors
in `EuclideanSpace ℝ (Fin d)`. -/
def beamL2OfModeSeq {d : ℕ} (c : ℕ → EuclideanSpace ℝ (Fin d))
    (hc : Summable (fun n : ℕ ↦ ‖c n‖ ^ 2)) : BeamL2Space d :=
  beamL2OfCoords d fun i ↦
    intervalNegOneOneSineBasis.repr.symm
      ⟨fun n ↦ c n i, memℓp_gen (by
        simpa [Real.norm_eq_abs] using hc.of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦
          pow_le_pow_left₀ (abs_nonneg _)
            (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (c n) i) 2)⟩

@[simp, grind =]
theorem beamModeCoeff_beamL2OfModeSeq {d : ℕ} (c : ℕ → EuclideanSpace ℝ (Fin d))
    (hc : Summable (fun n : ℕ ↦ ‖c n‖ ^ 2)) (n : ℕ) :
    beamModeCoeff d (beamL2OfModeSeq c hc) n = c n := by
  ext i
  rw [beamL2OfModeSeq, beamModeCoeff_apply, beamL2CoordL_beamL2OfCoords,
    LinearIsometryEquiv.apply_symm_apply]

/-- Norm-squared formula `‖beamL2OfModeSeq c hc‖² = ∑' n, ‖c n‖²`. -/
theorem norm_sq_beamL2OfModeSeq {d : ℕ} (c : ℕ → EuclideanSpace ℝ (Fin d))
    (hc : Summable (fun n : ℕ ↦ ‖c n‖ ^ 2)) :
    ‖beamL2OfModeSeq c hc‖ ^ 2 = ∑' n : ℕ, ‖c n‖ ^ 2 := by
  rw [← tsum_norm_sq_beamModeCoeff]
  exact tsum_congr fun n ↦ by rw [beamModeCoeff_beamL2OfModeSeq]

private lemma neg_one_lt_one : (-1 : ℝ) < 1 := by norm_num

/-- Boundary trace continuous linear map on `Fin d → W^{2,2}(-1, 1)` evaluating the trace of each
coordinate at `α = -1` and `α = 1`. -/
def pinnedBeamTraceCLM (d : ℕ) :
    (Fin d → Wkp volume ⟨Ioo (-1 : ℝ) 1, isOpen_Ioo⟩ 2 2) →L[ℝ] (Fin d → ℝ × ℝ) :=
  ContinuousLinearMap.pi fun i ↦
    (W1p.intervalTraceL (p := 2) neg_one_lt_one).comp
      ((Wkp.firstOrderL 1).comp (ContinuousLinearMap.proj (R := ℝ) i))

@[simp, grind =]
theorem pinnedBeamTraceCLM_apply (d : ℕ)
    (v : Fin d → Wkp volume ⟨Ioo (-1 : ℝ) 1, isOpen_Ioo⟩ 2 2) (i : Fin d) :
    pinnedBeamTraceCLM d v i =
      W1p.intervalTraceL (by norm_num : (-1 : ℝ) < 1) (Wkp.firstOrder 1 (v i)) := by
  simp only [pinnedBeamTraceCLM, ContinuousLinearMap.pi_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply]
  rw [Wkp.firstOrderL_apply 1 (v i)]

/-- The closed subspace of `Fin d → W^{2,2}(-1, 1)` of curves vanishing at both endpoints
`α = -1` and `α = 1`, i.e., `H²((-1, 1); ℝ^d) ∩ H¹₀((-1, 1); ℝ^d)`. -/
def pinnedBeamSobolevSubmodule (d : ℕ) :
    Submodule ℝ (Fin d → Wkp volume ⟨Ioo (-1 : ℝ) 1, isOpen_Ioo⟩ 2 2) :=
  (pinnedBeamTraceCLM d).ker

@[simp, grind =]
theorem mem_pinnedBeamSobolevSubmodule_iff (d : ℕ)
    (v : Fin d → Wkp volume ⟨Ioo (-1 : ℝ) 1, isOpen_Ioo⟩ 2 2) :
    v ∈ pinnedBeamSobolevSubmodule d ↔
      ∀ i, W1p.intervalTraceL (by norm_num : (-1 : ℝ) < 1) (Wkp.firstOrder 1 (v i)) = (0, 0) := by
  simp [pinnedBeamSobolevSubmodule, LinearMap.mem_ker, funext_iff]

/-- Closedness of `pinnedBeamSobolevSubmodule d` in `Fin d → W^{2,2}(-1, 1)`. -/
theorem isClosed_pinnedBeamSobolevSubmodule (d : ℕ) :
    IsClosed (pinnedBeamSobolevSubmodule d :
      Set (Fin d → Wkp volume ⟨Ioo (-1 : ℝ) 1, isOpen_Ioo⟩ 2 2)) :=
  (pinnedBeamTraceCLM d).isClosed_ker

/-- The concrete Sobolev space `H²((-1, 1); ℝ^d) ∩ H¹₀((-1, 1); ℝ^d)` of pinned `ℝ^d`-valued
curves on `(-1, 1)`. -/
abbrev PinnedBeamSobolev (d : ℕ) : Type :=
  pinnedBeamSobolevSubmodule d

/-- Completeness of `PinnedBeamSobolev d` as a closed subspace of `Fin d → W^{2,2}(-1, 1)`. -/
instance instCompleteSpacePinnedBeamSobolev (d : ℕ) :
    CompleteSpace (PinnedBeamSobolev d) :=
  (isClosed_pinnedBeamSobolevSubmodule d).completeSpace_coe

/-- The Banach space `C¹([-1, 1]; ℝ^d)` represented by pairs of continuous curves `(γ, γ')` on
`[-1, 1]`. -/
abbrev BeamC1Space (d : ℕ) : Type :=
  C(Icc (-1 : ℝ) 1, EuclideanSpace ℝ (Fin d)) × C(Icc (-1 : ℝ) 1, EuclideanSpace ℝ (Fin d))

private lemma norm_euclideanSpace_le_sum_abs {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    ‖x‖ ≤ ∑ i : Fin d, |x i| := by
  have hx : x = ∑ i : Fin d, x i • EuclideanSpace.single i (1 : ℝ) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hx]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs, PiLp.norm_single, norm_one, mul_one]

private def pinnedBeamSobolevToC1Fun (d : ℕ) (v : PinnedBeamSobolev d) : BeamC1Space d :=
  (⟨fun t ↦ WithLp.toLp 2 (fun i ↦
      W1p.intervalRepresentativeL neg_one_lt_one (Wkp.firstOrder 1 (v.1 i)) t),
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).symm.continuous.comp
      (continuous_pi fun i ↦
        (W1p.intervalRepresentativeL neg_one_lt_one (Wkp.firstOrder 1 (v.1 i))).continuous)⟩,
   ⟨fun t ↦ WithLp.toLp 2 (fun i ↦
      Wkp.derivIntervalRepresentativeL neg_one_lt_one (v.1 i) t),
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).symm.continuous.comp
      (continuous_pi fun i ↦
        (Wkp.derivIntervalRepresentativeL neg_one_lt_one (v.1 i)).continuous)⟩)

private lemma pinnedBeamSobolevToC1Fun_add (d : ℕ) (u v : PinnedBeamSobolev d) :
    pinnedBeamSobolevToC1Fun d (u + v) =
      pinnedBeamSobolevToC1Fun d u + pinnedBeamSobolevToC1Fun d v := by
  ext t i
  · simp [pinnedBeamSobolevToC1Fun, ← Wkp.firstOrderL_apply, map_add]
  · change (Wkp.derivIntervalRepresentativeL neg_one_lt_one (u.1 i + v.1 i)) t = _
    rw [map_add]; rfl

private lemma pinnedBeamSobolevToC1Fun_smul (d : ℕ) (c : ℝ) (u : PinnedBeamSobolev d) :
    pinnedBeamSobolevToC1Fun d (c • u) = c • pinnedBeamSobolevToC1Fun d u := by
  ext t i
  · simp [pinnedBeamSobolevToC1Fun, ← Wkp.firstOrderL_apply, map_smul]
  · change (Wkp.derivIntervalRepresentativeL neg_one_lt_one (c • u.1 i)) t = _
    rw [map_smul]; rfl

private lemma pinnedBeamSobolevToC1Fun_bound (d : ℕ) (v : PinnedBeamSobolev d) :
    ‖pinnedBeamSobolevToC1Fun d v‖ ≤
      (d * max ‖W1p.intervalRepresentativeL (p := 2) neg_one_lt_one‖
        (‖W1p.intervalRepresentativeL (p := 2) neg_one_lt_one‖ * 2)) * ‖v‖ := by
  set C₀ : ℝ := ‖W1p.intervalRepresentativeL (p := 2) neg_one_lt_one‖
  have hC₀ : 0 ≤ C₀ := norm_nonneg _
  have hM : 0 ≤ max C₀ (C₀ * 2) := le_max_of_le_left hC₀
  have hnonneg : 0 ≤ ↑d * max C₀ (C₀ * 2) * ‖v‖ :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg d) hM) (norm_nonneg v)
  rw [Prod.norm_def]
  refine max_le ?_ ?_
  · refine (ContinuousMap.norm_le _ hnonneg).mpr fun t ↦ ?_
    refine (norm_euclideanSpace_le_sum_abs _).trans ?_
    refine (Finset.sum_le_sum (g := fun _ : Fin d ↦ C₀ * ‖v‖) fun i _ ↦ ?_).trans ?_
    · have h1 := (W1p.intervalRepresentativeL neg_one_lt_one
        (Wkp.firstOrder 1 (v.1 i))).norm_coe_le_norm t
      have h2 := (W1p.intervalRepresentativeL (p := 2) neg_one_lt_one).le_opNorm
        (Wkp.firstOrder 1 (v.1 i))
      have h3 : ‖Wkp.firstOrder 1 (v.1 i)‖ ≤ ‖v.1 i‖ := by
        rw [Wkp.firstOrder_one]; exact Wkp.norm_lowerOrder_le 1 (v.1 i)
      exact (h1.trans h2).trans
        (mul_le_mul_of_nonneg_left (h3.trans (norm_le_pi_norm v.1 i)) hC₀)
    · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (le_max_left C₀ (C₀ * 2)) (Nat.cast_nonneg d)) (norm_nonneg v)
  · refine (ContinuousMap.norm_le _ hnonneg).mpr fun t ↦ ?_
    refine (norm_euclideanSpace_le_sum_abs _).trans ?_
    refine (Finset.sum_le_sum (g := fun _ : Fin d ↦ (C₀ * 2) * ‖v‖) fun i _ ↦ ?_).trans ?_
    · have h1 : |((pinnedBeamSobolevToC1Fun d v).2 t) i| ≤
          ‖Wkp.derivIntervalRepresentativeL neg_one_lt_one (v.1 i)‖ :=
        (Wkp.derivIntervalRepresentativeL neg_one_lt_one (v.1 i)).norm_coe_le_norm t
      rw [Wkp.derivIntervalRepresentativeL_def] at h1
      have h2 := (W1p.intervalRepresentativeL (p := 2) neg_one_lt_one).le_opNorm
        (Wkp.derivW1pL (-1) 1 2 (v.1 i))
      have h3 : ‖Wkp.derivW1pL (-1) 1 2 (v.1 i)‖ ≤ 2 * ‖v.1 i‖ :=
        (Wkp.derivW1pL (-1) 1 2).le_opNorm (v.1 i) |>.trans
          (mul_le_mul_of_nonneg_right Wkp.norm_derivW1pL_le (norm_nonneg _))
      have h5 : C₀ * ‖Wkp.derivW1pL (-1) 1 2 (v.1 i)‖ ≤ (C₀ * 2) * ‖v‖ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (h3.trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm v.1 i) zero_le_two)) hC₀
      exact (h1.trans h2).trans h5
    · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (le_max_right C₀ (C₀ * 2)) (Nat.cast_nonneg d)) (norm_nonneg v)

/-- Continuous embedding of `PinnedBeamSobolev d` into `C¹([-1, 1]; ℝ^d)`. -/
def pinnedBeamSobolevToC1L (d : ℕ) : PinnedBeamSobolev d →L[ℝ] BeamC1Space d :=
  LinearMap.mkContinuous
    { toFun := pinnedBeamSobolevToC1Fun d
      map_add' := pinnedBeamSobolevToC1Fun_add d
      map_smul' := pinnedBeamSobolevToC1Fun_smul d }
    (d * max ‖W1p.intervalRepresentativeL (p := 2) neg_one_lt_one‖
      (‖W1p.intervalRepresentativeL (p := 2) neg_one_lt_one‖ * 2))
    (pinnedBeamSobolevToC1Fun_bound d)

@[simp, grind =]
theorem pinnedBeamSobolevToC1L_fst_apply (d : ℕ) (v : PinnedBeamSobolev d)
    (t : Icc (-1 : ℝ) 1) (i : Fin d) :
    ((pinnedBeamSobolevToC1L d v).1 t) i =
      W1p.intervalRepresentativeL (by norm_num : (-1 : ℝ) < 1) (Wkp.firstOrder 1 (v.1 i)) t := by
  rfl

@[simp, grind =]
theorem pinnedBeamSobolevToC1L_snd_apply (d : ℕ) (v : PinnedBeamSobolev d)
    (t : Icc (-1 : ℝ) 1) (i : Fin d) :
    ((pinnedBeamSobolevToC1L d v).2 t) i =
      Wkp.derivIntervalRepresentativeL (by norm_num : (-1 : ℝ) < 1) (v.1 i) t := by
  rfl

/-- Zero left-endpoint boundary value `v(-1) = 0` for `v : PinnedBeamSobolev d`. -/
theorem pinnedBeamSobolev_apply_neg_one (d : ℕ) (v : PinnedBeamSobolev d) :
    (pinnedBeamSobolevToC1L d v).1 ⟨-1, left_mem_Icc.2 (by norm_num)⟩ = 0 := by
  ext i
  have htr := (mem_pinnedBeamSobolevSubmodule_iff d v.1).mp v.2 i
  rw [W1p.intervalTraceL_apply] at htr
  simpa using congrArg Prod.fst htr

/-- Zero right-endpoint boundary value `v(1) = 0` for `v : PinnedBeamSobolev d`. -/
theorem pinnedBeamSobolev_apply_one (d : ℕ) (v : PinnedBeamSobolev d) :
    (pinnedBeamSobolevToC1L d v).1 ⟨1, right_mem_Icc.2 (by norm_num)⟩ = 0 := by
  ext i
  have htr := (mem_pinnedBeamSobolevSubmodule_iff d v.1).mp v.2 i
  rw [W1p.intervalTraceL_apply] at htr
  simpa using congrArg Prod.snd htr

/-- Classical interior differentiability of the continuous representative of
`v : PinnedBeamSobolev d` on `(-1, 1)`. -/
theorem hasDerivAt_pinnedBeamSobolev (d : ℕ) (v : PinnedBeamSobolev d)
    {α : ℝ} (hα : α ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt
      (fun t ↦ (pinnedBeamSobolevToC1L d v).1 (projIcc (-1 : ℝ) 1 (by norm_num) t))
      ((pinnedBeamSobolevToC1L d v).2 ⟨α, Ioo_subset_Icc_self hα⟩) α := by
  have hcoord : ∀ i : Fin d, HasDerivAt
      (fun t ↦ ((pinnedBeamSobolevToC1L d v).1 (projIcc (-1 : ℝ) 1 (by norm_num) t)) i)
      (((pinnedBeamSobolevToC1L d v).2 ⟨α, Ioo_subset_Icc_self hα⟩) i) α := fun i ↦ by
    simp only [pinnedBeamSobolevToC1L_fst_apply, pinnedBeamSobolevToC1L_snd_apply]
    rw [Wkp.firstOrder_one (v.1 i)]
    exact Wkp.hasDerivAt_intervalRepresentativeL (by norm_num : (-1 : ℝ) < 1) (v.1 i) hα
  have hF := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).symm.hasFDerivAt.comp
    α (hasFDerivAt_pi.2 fun i ↦ (hcoord i).hasFDerivAt)
  exact hF.hasDerivAt.congr_deriv (by ext i; simp)

/-- Classical `C¹` regularity on `(-1, 1)` of the continuous representative of
`v : PinnedBeamSobolev d`. -/
theorem contDiffOn_pinnedBeamSobolev (d : ℕ) (v : PinnedBeamSobolev d) :
    ContDiffOn ℝ 1
      (fun t ↦ (pinnedBeamSobolevToC1L d v).1 (projIcc (-1 : ℝ) 1 (by norm_num) t))
      (Ioo (-1 : ℝ) 1) := by
  have hcomp : (fun t ↦ (pinnedBeamSobolevToC1L d v).1 (projIcc (-1 : ℝ) 1 (by norm_num) t)) =
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).symm ∘
        fun t i ↦ W1p.intervalRepresentativeL (by norm_num : (-1 : ℝ) < 1)
          (Wkp.firstOrder 1 (v.1 i)) (projIcc (-1 : ℝ) 1 (by norm_num) t) := by
    ext t i; simp
  rw [hcomp]
  refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).symm.contDiff.comp_contDiffOn ?_
  rw [contDiffOn_pi]
  intro i
  have h1 := Wkp.contDiffOn_intervalRepresentativeL (by norm_num : (-1 : ℝ) < 1) (v.1 i)
  rw [← Wkp.firstOrder_one (v.1 i)] at h1
  exact h1

/-- The `n`-th modal frequency `ω_n = Real.sqrt A * ((n + 1) * π / 2) ^ 2` of the pinned beam
operator `A ∂_α^4`. -/
def beamFreq (A : ℝ) (n : ℕ) : ℝ :=
  Real.sqrt A * ((n + 1 : ℝ) * Real.pi / 2) ^ 2

/-- Unfolded formula for `beamFreq A n`. -/
theorem beamFreq_def (A : ℝ) (n : ℕ) :
    beamFreq A n = Real.sqrt A * ((n + 1 : ℝ) * Real.pi / 2) ^ 2 := by rfl

/-- Non-negativity of `beamFreq A n`. -/
theorem beamFreq_nonneg (A : ℝ) (n : ℕ) : 0 ≤ beamFreq A n :=
  mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _)

/-- Strict positivity of `beamFreq A n` when `0 < A`. -/
theorem beamFreq_pos {A : ℝ} (hA : 0 < A) (n : ℕ) : 0 < beamFreq A n :=
  mul_pos (Real.sqrt_pos.mpr hA) (sq_pos_of_pos (by positivity))

/-- Monotonicity of `n ↦ beamFreq A n`. -/
theorem beamFreq_mono (A : ℝ) : Monotone (beamFreq A) := fun _ _ hmn ↦
  mul_le_mul_of_nonneg_left (by gcongr) (Real.sqrt_nonneg _)

/-- Lower bound `beamFreq A 0 ≤ beamFreq A n` for all `n : ℕ`. -/
theorem beamFreq_zero_le (A : ℝ) (n : ℕ) : beamFreq A 0 ≤ beamFreq A n :=
  beamFreq_mono A (Nat.zero_le n)

/-- The spectral beam energy Hilbert space `V = D(L^{1/2})` with frequencies
`ω_n = Real.sqrt A * ((n + 1) * π / 2) ^ 2`. -/
@[ext]
structure PinnedBeamEnergy (A : ℝ) (d : ℕ) : Type where
  /-- Underlying `L²((-1, 1); ℝ^d)` curve. -/
  toL2 : BeamL2Space d
  /-- Finite bending-energy summability `∑' n, (ω_n * ‖v̂_n‖)^2`. -/
  summable_energy :
    Summable (fun n : ℕ ↦ (beamFreq A n * ‖beamModeCoeff d toL2 n‖) ^ 2)
  /-- Non-degeneracy guard when stiffness `A ≤ 0`. -/
  eq_zero_of_nonpos : A ≤ 0 → toL2 = 0

/-- Alias for `PinnedBeam.PinnedBeamEnergy A d`. -/
abbrev PinnedBeamSpace (A : ℝ) (d : ℕ) : Type :=
  PinnedBeamEnergy A d

namespace PinnedBeamEnergy

variable {A : ℝ} {d : ℕ}

/-- Injectivity of the underlying `L²` inclusion `PinnedBeamEnergy.toL2`. -/
theorem toL2_injective : Function.Injective (toL2 (A := A) (d := d)) :=
  fun _ _ h ↦ PinnedBeamEnergy.ext h

private lemma summable_energy_smul (c : ℝ) {w : BeamL2Space d}
    (hw : Summable (fun n : ℕ ↦ (beamFreq A n * ‖beamModeCoeff d w n‖) ^ 2)) :
    Summable (fun n : ℕ ↦ (beamFreq A n * ‖beamModeCoeff d (c • w) n‖) ^ 2) := by
  have heq : (fun n : ℕ ↦ (beamFreq A n * ‖beamModeCoeff d (c • w) n‖) ^ 2) =
      fun n : ℕ ↦ c ^ 2 * (beamFreq A n * ‖beamModeCoeff d w n‖) ^ 2 := by
    ext n; rw [beamModeCoeff_smul, norm_smul, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs]; ring
  rw [heq]; exact hw.mul_left (c ^ 2)

private lemma summable_energy_add {w₁ w₂ : BeamL2Space d}
    (h₁ : Summable (fun n : ℕ ↦ (beamFreq A n * ‖beamModeCoeff d w₁ n‖) ^ 2))
    (h₂ : Summable (fun n : ℕ ↦ (beamFreq A n * ‖beamModeCoeff d w₂ n‖) ^ 2)) :
    Summable (fun n : ℕ ↦ (beamFreq A n * ‖beamModeCoeff d (w₁ + w₂) n‖) ^ 2) := by
  refine ((h₁.mul_left 2).add (h₂.mul_left 2)).of_nonneg_of_le (fun _ ↦ sq_nonneg _) fun n ↦ ?_
  rw [beamModeCoeff_add]
  have h1 : (beamFreq A n * ‖beamModeCoeff d w₁ n + beamModeCoeff d w₂ n‖) ^ 2 ≤
      (beamFreq A n * (‖beamModeCoeff d w₁ n‖ + ‖beamModeCoeff d w₂ n‖)) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg (beamFreq_nonneg A n) (norm_nonneg _))
      (mul_le_mul_of_nonneg_left (norm_add_le _ _) (beamFreq_nonneg A n)) 2
  nlinarith [sq_nonneg (beamFreq A n * ‖beamModeCoeff d w₁ n‖ -
    beamFreq A n * ‖beamModeCoeff d w₂ n‖)]

/-- Zero element of `PinnedBeamEnergy A d`. -/
instance instZero : Zero (PinnedBeamEnergy A d) :=
  ⟨⟨0, by simp, fun _ ↦ rfl⟩⟩

/-- Pointwise addition on `PinnedBeamEnergy A d`. -/
instance instAdd : Add (PinnedBeamEnergy A d) :=
  ⟨fun u v ↦ ⟨u.toL2 + v.toL2, by exact summable_energy_add u.summable_energy v.summable_energy,
    fun hA ↦ by rw [u.eq_zero_of_nonpos hA, v.eq_zero_of_nonpos hA, add_zero]⟩⟩

/-- Pointwise negation on `PinnedBeamEnergy A d`. -/
instance instNeg : Neg (PinnedBeamEnergy A d) :=
  ⟨fun u ↦ ⟨-u.toL2, by simpa using u.summable_energy,
    fun hA ↦ by rw [u.eq_zero_of_nonpos hA, neg_zero]⟩⟩

/-- Pointwise subtraction on `PinnedBeamEnergy A d`. -/
instance instSub : Sub (PinnedBeamEnergy A d) :=
  ⟨fun u v ↦ ⟨u.toL2 - v.toL2, by
    rw [sub_eq_add_neg]
    exact summable_energy_add u.summable_energy (by simpa using v.summable_energy),
    fun hA ↦ by rw [u.eq_zero_of_nonpos hA, v.eq_zero_of_nonpos hA, sub_zero]⟩⟩

/-- Natural-number scalar multiplication on `PinnedBeamEnergy A d`. -/
instance instSMulNat : SMul ℕ (PinnedBeamEnergy A d) :=
  ⟨fun k u ↦ ⟨k • u.toL2, by
    rw [← Nat.cast_smul_eq_nsmul ℝ k u.toL2]
    exact summable_energy_smul (k : ℝ) u.summable_energy,
    fun hA ↦ by rw [u.eq_zero_of_nonpos hA, smul_zero]⟩⟩

/-- Integer scalar multiplication on `PinnedBeamEnergy A d`. -/
instance instSMulInt : SMul ℤ (PinnedBeamEnergy A d) :=
  ⟨fun k u ↦ ⟨k • u.toL2, by
    rw [← Int.cast_smul_eq_zsmul ℝ k u.toL2]
    exact summable_energy_smul (k : ℝ) u.summable_energy,
    fun hA ↦ by rw [u.eq_zero_of_nonpos hA, smul_zero]⟩⟩

/-- Real scalar multiplication on `PinnedBeamEnergy A d`. -/
instance instSMulReal : SMul ℝ (PinnedBeamEnergy A d) :=
  ⟨fun c u ↦ ⟨c • u.toL2, by exact summable_energy_smul c u.summable_energy,
    fun hA ↦ by rw [u.eq_zero_of_nonpos hA, smul_zero]⟩⟩

@[simp, grind =] theorem toL2_zero : (0 : PinnedBeamEnergy A d).toL2 = 0 := by rfl

@[simp, grind =] theorem toL2_add (u v : PinnedBeamEnergy A d) :
    (u + v).toL2 = u.toL2 + v.toL2 := by rfl

@[simp, grind =] theorem toL2_neg (u : PinnedBeamEnergy A d) : (-u).toL2 = -u.toL2 := by rfl

@[simp, grind =] theorem toL2_sub (u v : PinnedBeamEnergy A d) :
    (u - v).toL2 = u.toL2 - v.toL2 := by rfl

@[simp, grind =] theorem toL2_smul (c : ℝ) (u : PinnedBeamEnergy A d) :
    (c • u).toL2 = c • u.toL2 := by rfl

/-- Additive commutative group structure on `PinnedBeamEnergy A d`. -/
instance instAddCommGroup : AddCommGroup (PinnedBeamEnergy A d) :=
  fast_instance% toL2_injective.addCommGroup _ toL2_zero toL2_add toL2_neg toL2_sub
    (fun _ _ ↦ by rfl) (fun _ _ ↦ by rfl)

/-- Real vector-space structure on `PinnedBeamEnergy A d`. -/
instance instModuleReal : Module ℝ (PinnedBeamEnergy A d) :=
  fast_instance% toL2_injective.module ℝ
    { toFun := toL2, map_zero' := toL2_zero, map_add' := toL2_add } toL2_smul

/-- Absolute summability of the spectral bending-energy inner product series. -/
theorem summable_inner_product (u v : PinnedBeamEnergy A d) :
    Summable (fun n : ℕ ↦
      beamFreq A n ^ 2 * ⟪beamModeCoeff d u.toL2 n, beamModeCoeff d v.toL2 n⟫_ℝ) := by
  refine Summable.of_norm_bounded
    ((u.summable_energy.mul_left (1 / 2)).add (v.summable_energy.mul_left (1 / 2))) fun n ↦ ?_
  have hcs := abs_real_inner_le_norm (beamModeCoeff d u.toL2 n) (beamModeCoeff d v.toL2 n)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (beamFreq A n))]
  have h1 : beamFreq A n ^ 2 * |⟪beamModeCoeff d u.toL2 n, beamModeCoeff d v.toL2 n⟫_ℝ| ≤
      (beamFreq A n * ‖beamModeCoeff d u.toL2 n‖) *
        (beamFreq A n * ‖beamModeCoeff d v.toL2 n‖) := by
    calc beamFreq A n ^ 2 * |⟪beamModeCoeff d u.toL2 n, beamModeCoeff d v.toL2 n⟫_ℝ|
        ≤ beamFreq A n ^ 2 * (‖beamModeCoeff d u.toL2 n‖ * ‖beamModeCoeff d v.toL2 n‖) :=
          mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
      _ = (beamFreq A n * ‖beamModeCoeff d u.toL2 n‖) *
            (beamFreq A n * ‖beamModeCoeff d v.toL2 n‖) := by ring
  nlinarith [sq_nonneg (beamFreq A n * ‖beamModeCoeff d u.toL2 n‖ -
    beamFreq A n * ‖beamModeCoeff d v.toL2 n‖)]

/-- Core real inner product structure on `PinnedBeamEnergy A d`. -/
abbrev innerCore (A : ℝ) (d : ℕ) : InnerProductSpace.Core ℝ (PinnedBeamEnergy A d) where
  inner u v :=
    ∑' n : ℕ, beamFreq A n ^ 2 * ⟪beamModeCoeff d u.toL2 n, beamModeCoeff d v.toL2 n⟫_ℝ
  conj_inner_symm u v := by
    simp only [conj_trivial]
    exact tsum_congr fun n ↦ by rw [real_inner_comm]
  re_inner_nonneg u := by
    simp only [RCLike.re_to_real]
    exact tsum_nonneg fun n ↦ mul_nonneg (sq_nonneg _) real_inner_self_nonneg
  definite u hu := by
    by_cases hA : 0 < A
    · have hnn : ∀ m : ℕ, 0 ≤
          beamFreq A m ^ 2 * ⟪beamModeCoeff d u.toL2 m, beamModeCoeff d u.toL2 m⟫_ℝ :=
        fun _ ↦ mul_nonneg (sq_nonneg _) real_inner_self_nonneg
      have hzero : ∀ n : ℕ,
          beamFreq A n ^ 2 * ⟪beamModeCoeff d u.toL2 n, beamModeCoeff d u.toL2 n⟫_ℝ = 0 :=
        fun n ↦ le_antisymm
          (((summable_inner_product u u).le_tsum n fun m _ ↦ hnn m).trans_eq hu) (hnn n)
      have hcoeff : ∀ n : ℕ, beamModeCoeff d u.toL2 n = 0 := fun n ↦ by
        rcases mul_eq_zero.mp (hzero n) with hfreq | hinn
        · exact absurd (sq_eq_zero_iff.mp hfreq) (beamFreq_pos hA n).ne'
        · exact inner_self_eq_zero.mp hinn
      apply PinnedBeamEnergy.ext; rw [toL2_zero]
      exact beamModeCoeff_injective d
        (funext fun n ↦ (hcoeff n).trans (beamModeCoeff_zero d n).symm)
    · exact PinnedBeamEnergy.ext (u.eq_zero_of_nonpos (le_of_not_gt hA))
  add_left u v w := by
    have heq : (fun n : ℕ ↦
        beamFreq A n ^ 2 * ⟪beamModeCoeff d (u + v).toL2 n, beamModeCoeff d w.toL2 n⟫_ℝ) =
        fun n : ℕ ↦
          beamFreq A n ^ 2 * ⟪beamModeCoeff d u.toL2 n, beamModeCoeff d w.toL2 n⟫_ℝ +
          beamFreq A n ^ 2 * ⟪beamModeCoeff d v.toL2 n, beamModeCoeff d w.toL2 n⟫_ℝ := by
      ext n; rw [toL2_add, beamModeCoeff_add, inner_add_left, mul_add]
    rw [heq, (summable_inner_product u w).tsum_add (summable_inner_product v w)]
  smul_left u v r := by
    have heq : (fun n : ℕ ↦
        beamFreq A n ^ 2 * ⟪beamModeCoeff d (r • u).toL2 n, beamModeCoeff d v.toL2 n⟫_ℝ) =
        fun n : ℕ ↦
          r * (beamFreq A n ^ 2 * ⟪beamModeCoeff d u.toL2 n, beamModeCoeff d v.toL2 n⟫_ℝ) := by
      ext n; simp only [toL2_smul, beamModeCoeff_smul, inner_smul_left, RCLike.conj_to_real]; ring
    simp only [heq, tsum_mul_left, RCLike.conj_to_real]

/-- Normed additive commutative group structure induced by the spectral bending-energy inner
product. -/
instance instNormedAddCommGroup : NormedAddCommGroup (PinnedBeamEnergy A d) :=
  fast_instance% InnerProductSpace.Core.toNormedAddCommGroup (cd := innerCore A d)

/-- Real inner-product space structure on `PinnedBeamEnergy A d`. -/
instance instInnerProductSpace : InnerProductSpace ℝ (PinnedBeamEnergy A d) :=
  fast_instance% InnerProductSpace.ofCore (innerCore A d).toCore

/-- Spectral series formula for the inner product on `PinnedBeamEnergy A d`. -/
theorem inner_eq_tsum (u v : PinnedBeamEnergy A d) :
    ⟪u, v⟫_ℝ =
      ∑' n : ℕ, beamFreq A n ^ 2 * ⟪beamModeCoeff d u.toL2 n, beamModeCoeff d v.toL2 n⟫_ℝ := by
  rfl

/-- Spectral series formula for the squared norm on `PinnedBeamEnergy A d`. -/
theorem norm_sq_eq_tsum (u : PinnedBeamEnergy A d) :
    ‖u‖ ^ 2 = ∑' n : ℕ, (beamFreq A n * ‖beamModeCoeff d u.toL2 n‖) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_tsum]
  exact tsum_congr fun n ↦ by rw [real_inner_self_eq_norm_sq, mul_pow]

/-- Spectral Poincaré inequality `‖u.toL2‖_{L²} ≤ ω₀⁻¹ ‖u‖_V` for `0 < A`. -/
theorem norm_toL2_le {A : ℝ} (hA : 0 < A) (d : ℕ) (u : PinnedBeamEnergy A d) :
    ‖u.toL2‖ ≤ (beamFreq A 0)⁻¹ * ‖u‖ := by
  have hω₀ : 0 < beamFreq A 0 := beamFreq_pos hA 0
  have hsq : ‖u.toL2‖ ^ 2 ≤ ((beamFreq A 0)⁻¹ * ‖u‖) ^ 2 := by
    rw [← tsum_norm_sq_beamModeCoeff, mul_pow, norm_sq_eq_tsum, ← tsum_mul_left]
    refine (summable_norm_sq_beamModeCoeff d u.toL2).tsum_le_tsum (fun n ↦ ?_)
      (u.summable_energy.mul_left _)
    have hdiv : 1 ≤ (beamFreq A 0)⁻¹ * beamFreq A n :=
      (one_le_inv_mul₀ hω₀).mpr (beamFreq_zero_le A n)
    calc ‖beamModeCoeff d u.toL2 n‖ ^ 2
        = 1 ^ 2 * ‖beamModeCoeff d u.toL2 n‖ ^ 2 := by ring
      _ ≤ ((beamFreq A 0)⁻¹ * beamFreq A n) ^ 2 * ‖beamModeCoeff d u.toL2 n‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ zero_le_one hdiv 2) (sq_nonneg _)
      _ = (beamFreq A 0)⁻¹ ^ 2 * (beamFreq A n * ‖beamModeCoeff d u.toL2 n‖) ^ 2 := by ring
  exact le_of_pow_le_pow_left₀ (by norm_num) (mul_nonneg (inv_nonneg.mpr hω₀.le) (norm_nonneg u))
    hsq

/-- Continuous inclusion `PinnedBeamEnergy A d →L[ℝ] BeamL2Space d`. -/
def toL2CLM (A : ℝ) (d : ℕ) : PinnedBeamEnergy A d →L[ℝ] BeamL2Space d :=
  LinearMap.mkContinuous
    { toFun := toL2
      map_add' := toL2_add
      map_smul' := toL2_smul }
    (if 0 < A then (beamFreq A 0)⁻¹ else 0)
    fun u ↦ by
      split_ifs with hA
      · exact norm_toL2_le hA d u
      · change ‖u.toL2‖ ≤ 0 * ‖u‖
        rw [u.eq_zero_of_nonpos (le_of_not_gt hA), norm_zero, zero_mul]

@[simp, grind =]
theorem toL2CLM_apply (A : ℝ) (d : ℕ) (u : PinnedBeamEnergy A d) :
    toL2CLM A d u = u.toL2 := by simp [toL2CLM]

/-- For `0 < A`, `PinnedBeamEnergy A d` is linearly isometrically equivalent to
`lp (fun _ : ℕ ↦ EuclideanSpace ℝ (Fin d)) 2`. -/
def lpEquiv {A : ℝ} (hA : 0 < A) (d : ℕ) :
    PinnedBeamEnergy A d ≃ₗᵢ[ℝ] lp (fun _ : ℕ ↦ EuclideanSpace ℝ (Fin d)) 2 :=
  let toFun : PinnedBeamEnergy A d →ₗ[ℝ] lp (fun _ : ℕ ↦ EuclideanSpace ℝ (Fin d)) 2 :=
    { toFun := fun u ↦ ⟨fun n ↦ beamFreq A n • beamModeCoeff d u.toL2 n, memℓp_gen (by
        simpa [norm_smul, Real.norm_eq_abs, abs_of_nonneg (beamFreq_nonneg A _)] using
          u.summable_energy)⟩
      map_add' := fun u v ↦ by
        apply lp.ext; funext n; simp only [toL2_add, beamModeCoeff_add, smul_add]; rfl
      map_smul' := fun c u ↦ by
        apply lp.ext; funext n; simp [Pi.smul_apply, smul_smul, mul_comm] }
  let invFun : lp (fun _ : ℕ ↦ EuclideanSpace ℝ (Fin d)) 2 → PinnedBeamEnergy A d := fun y ↦
    have hy : Summable (fun n : ℕ ↦ ‖y n‖ ^ 2) := by
      simpa using (lp.memℓp y).summable (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)
    have hc : Summable (fun n : ℕ ↦ ‖(beamFreq A n)⁻¹ • y n‖ ^ 2) := by
      refine (hy.mul_left ((beamFreq A 0)⁻¹ ^ 2)).of_nonneg_of_le (fun _ ↦ sq_nonneg _) fun n ↦ ?_
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (beamFreq_pos hA n), mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (inv_nonneg.mpr (beamFreq_nonneg A n))
        (inv_anti₀ (beamFreq_pos hA 0) (beamFreq_zero_le A n)) 2) (sq_nonneg _)
    ⟨beamL2OfModeSeq (fun n ↦ (beamFreq A n)⁻¹ • y n) hc, by
      have heq : (fun n : ℕ ↦
          (beamFreq A n * ‖beamModeCoeff d (beamL2OfModeSeq _ hc) n‖) ^ 2) =
          fun n : ℕ ↦ ‖y n‖ ^ 2 := by
        ext n
        rw [beamModeCoeff_beamL2OfModeSeq, norm_smul, Real.norm_eq_abs, abs_inv,
          abs_of_pos (beamFreq_pos hA n), mul_inv_cancel_left₀ (beamFreq_pos hA n).ne']
      rw [heq]; exact hy,
      fun h ↦ absurd h hA.not_ge⟩
  { toLinearEquiv :=
      { toFun := toFun
        invFun := invFun
        left_inv := fun u ↦ by
          apply PinnedBeamEnergy.ext; apply beamModeCoeff_injective d; ext n i
          simp [toFun, invFun, (beamFreq_pos hA n).ne']
        right_inv := fun y ↦ by
          apply lp.ext; ext n i
          simp [toFun, invFun, (beamFreq_pos hA n).ne']
        map_add' := toFun.map_add'
        map_smul' := toFun.map_smul' }
    norm_map' := fun u ↦ by
      have hsq : ‖toFun u‖ ^ 2 = ‖u‖ ^ 2 := by
        have hlp := lp.norm_rpow_eq_tsum (p := 2) (by norm_num : 0 < (2 : ENNReal).toReal) (toFun u)
        simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hlp
        rw [hlp, norm_sq_eq_tsum]
        exact tsum_congr fun n ↦ by
          simp [toFun, norm_smul, Real.norm_eq_abs, abs_of_nonneg (beamFreq_nonneg A n)]
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq }

@[simp, grind =]
theorem lpEquiv_apply {A : ℝ} (hA : 0 < A) (d : ℕ) (u : PinnedBeamEnergy A d) (n : ℕ) :
    lpEquiv hA d u n = beamFreq A n • beamModeCoeff d u.toL2 n := by rfl

/-- Completeness of `PinnedBeamEnergy A d` as a real Hilbert space. -/
instance instCompleteSpace : CompleteSpace (PinnedBeamEnergy A d) := by
  by_cases hA : 0 < A
  · refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
    obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete
      ((lpEquiv hA d).isometry.uniformContinuous.comp_cauchySeq hu)
    refine ⟨(lpEquiv hA d).symm y, ?_⟩
    convert ((lpEquiv hA d).symm.continuous.tendsto y).comp hy using 1
    ext k; simp
  · refine Metric.complete_of_cauchySeq_tendsto ?_
    intro u _
    refine ⟨0, Metric.tendsto_atTop.mpr fun ε hε ↦ ⟨0, fun k _ ↦ ?_⟩⟩
    have hk0 : u k = 0 := PinnedBeamEnergy.ext ((u k).eq_zero_of_nonpos (le_of_not_gt hA))
    simpa [hk0] using hε

end PinnedBeamEnergy

/-! #### Twofold Integration by Parts and Spectral Isomorphism -/

/-- Twofold integration by parts of a zero-trace function `w ∈ W^{2,2}(-1, 1) ∩ W^{1,2}_0(-1, 1)`
against the `n`-th Dirichlet sine mode `beamSineMode n`. -/
theorem integral_iteratedGradient_mul_beamSineMode
    (w : Wkp volume ⟨Ioo (-1 : ℝ) 1, isOpen_Ioo⟩ 2 2)
    (hw : W1p.intervalTraceL (by norm_num : (-1 : ℝ) < 1) (Wkp.firstOrder 1 w) = (0, 0))
    (n : ℕ) :
    ∫ α in (-1 : ℝ)..1, Wkp.iteratedGradient 1 w α 1 * beamSineMode n α =
      -(((n + 1 : ℝ) * Real.pi / 2) ^ 2) *
        ∫ α in (-1 : ℝ)..1, Wkp.value 2 w α * beamSineMode n α := by
  have hab : (-1 : ℝ) < 1 := by norm_num
  obtain ⟨φ, hφ_val, _, hφ_grad2, hφ_tr⟩ := exists_wkp_beamSineMode n
  let w₁ : W1p volume ⟨Ioo (-1 : ℝ) 1, isOpen_Ioo⟩ 2 := Wkp.firstOrder 1 w
  let w₂ : W1p volume ⟨Ioo (-1 : ℝ) 1, isOpen_Ioo⟩ 2 := Wkp.derivW1pL (-1) 1 2 w
  let φ₁ : W1p volume ⟨Ioo (-1 : ℝ) 1, isOpen_Ioo⟩ 2 := Wkp.firstOrder 1 φ
  let φ₂ : W1p volume ⟨Ioo (-1 : ℝ) 1, isOpen_Ioo⟩ 2 := Wkp.derivW1pL (-1) 1 2 φ
  have hφ_tr' : W1p.intervalTraceL hab φ₁ = (0, 0) :=
    (congrArg (W1p.intervalTraceL hab) (Wkp.firstOrder_one φ)).trans hφ_tr
  have hibp1 := W1p.integral_intervalRepresentativeL_mul_gradient_eq_sub hab w₁ φ₂
  have hibp2 := W1p.integral_intervalRepresentativeL_mul_gradient_eq_sub hab w₂ φ₁
  have h1L : ∫ α in (-1 : ℝ)..1,
      W1p.intervalRepresentativeL hab w₁ (projIcc (-1) 1 hab.le α) * W1p.gradient φ₂ α =
      -(((n + 1 : ℝ) * Real.pi / 2) ^ 2) *
        ∫ α in (-1 : ℝ)..1, Wkp.value 2 w α * beamSineMode n α := by
    rw [← intervalIntegral.integral_const_mul,
      intervalIntegral.integral_of_le hab.le, intervalIntegral.integral_of_le hab.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [W1p.value_ae_eq_intervalRepresentativeL hab w₁,
      Wkp.gradient_derivW1pL_ae φ, hφ_grad2] with α h1 h2 h3
    have hwval : W1p.value w₁ α = Wkp.value 2 w α := by rw [Wkp.value_firstOrder 1 w]
    rw [← h1, hwval, h2, h3, iteratedDeriv_two_beamSineMode]; ring
  have h1R : ∫ α in (-1 : ℝ)..1,
      W1p.gradient w₁ α * W1p.intervalRepresentativeL hab φ₂ (projIcc (-1) 1 hab.le α) =
      ∫ α in (-1 : ℝ)..1,
        W1p.intervalRepresentativeL hab w₂ (projIcc (-1) 1 hab.le α) * W1p.gradient φ₁ α := by
    rw [intervalIntegral.integral_of_le hab.le, intervalIntegral.integral_of_le hab.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    have hae1 := Wkp.gradient_lowerOrder_ae_eq_derivIntervalRepresentativeL hab w
    have hae2 := Wkp.gradient_lowerOrder_ae_eq_derivIntervalRepresentativeL hab φ
    rw [← Wkp.firstOrder_one w, Wkp.derivIntervalRepresentativeL_def] at hae1
    rw [← Wkp.firstOrder_one φ, Wkp.derivIntervalRepresentativeL_def] at hae2
    filter_upwards [hae1, hae2] with α h1 h2
    rw [h1, h2, mul_comm]
  have h2R : ∫ α in (-1 : ℝ)..1,
      W1p.gradient w₂ α * W1p.intervalRepresentativeL hab φ₁ (projIcc (-1) 1 hab.le α) =
      ∫ α in (-1 : ℝ)..1, Wkp.iteratedGradient 1 w α 1 * beamSineMode n α := by
    rw [intervalIntegral.integral_of_le hab.le, intervalIntegral.integral_of_le hab.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [Wkp.gradient_derivW1pL_ae w,
      W1p.value_ae_eq_intervalRepresentativeL hab φ₁,
      coeFn_intervalNegOneOneSineBasis_eq_mode n] with α h1 h2 h3
    have hφv : W1p.value φ₁ α = beamSineMode n α := by
      have h4 : W1p.value φ₁ = intervalNegOneOneSineBasis n := by
        rw [Wkp.value_firstOrder 1 φ, hφ_val]
      rw [h4]; exact h3
    rw [h1, ← h2, hφv]
  have hw' : W1p.intervalTraceL hab w₁ = (0, 0) := hw
  rw [hw'] at hibp1
  rw [hφ_tr'] at hibp2
  simp only [zero_mul, mul_zero, sub_self, zero_sub] at hibp1 hibp2
  linarith [hibp1, hibp2, h1L, h1R, h2R]

/-- Spectral bending-energy summability and Parseval identity
`∑' n, (ω_n ‖û_n‖)^2 = A ∑_i ‖∂_α² u_i‖_{L²}^2` for `u : PinnedBeamSobolev d` and `0 < A`. -/
theorem pinnedBeamSobolev_energy_data {A : ℝ} (hA : 0 < A) {d : ℕ}
    (u : PinnedBeamSobolev d) :
    let uL2 : BeamL2Space d := beamL2OfCoords d fun i ↦ Wkp.value 2 (u.1 i)
    Summable (fun n : ℕ ↦ (beamFreq A n * ‖beamModeCoeff d uL2 n‖) ^ 2) ∧
      ∑' n : ℕ, (beamFreq A n * ‖beamModeCoeff d uL2 n‖) ^ 2 =
        A * ∑ i : Fin d, ‖Wkp.iteratedGradient 1 (u.1 i)‖ ^ 2 := by
  intro uL2
  let eval1 : (ℝ →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)
  let D : Fin d → Lp ℝ 2 (volume.restrict (Ioo (-1 : ℝ) 1)) := fun i ↦
    eval1.compLpL 2 (volume.restrict (Ioo (-1 : ℝ) 1)) (Wkp.iteratedGradient 1 (u.1 i))
  have hnormD : ∀ i : Fin d, ‖D i‖ = ‖Wkp.iteratedGradient 1 (u.1 i)‖ := fun i ↦ by
    refine le_antisymm ?_ ?_
    · refine Lp.norm_le_norm_of_ae_le ?_
      filter_upwards [eval1.coeFn_compLpL (p := 2)
        (μ := volume.restrict (Ioo (-1 : ℝ) 1)) (Wkp.iteratedGradient 1 (u.1 i))] with α hα
      rw [hα]; simpa [eval1] using (Wkp.iteratedGradient 1 (u.1 i) α).le_opNorm (1 : ℝ)
    · refine Lp.norm_le_norm_of_ae_le ?_
      filter_upwards [eval1.coeFn_compLpL (p := 2)
        (μ := volume.restrict (Ioo (-1 : ℝ) 1)) (Wkp.iteratedGradient 1 (u.1 i))] with α hα
      rw [hα]
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
      have hx : Wkp.iteratedGradient 1 (u.1 i) α x =
          x * eval1 (Wkp.iteratedGradient 1 (u.1 i) α) := by
        conv_lhs => rw [show x = x • (1 : ℝ) by simp, map_smul, smul_eq_mul]
        rfl
      rw [hx, norm_mul, Real.norm_eq_abs, mul_comm]
  have hcoeff : ∀ (i : Fin d) (n : ℕ),
      beamFreq A n * beamModeCoeff d uL2 n i =
        -Real.sqrt A * intervalNegOneOneSineBasis.repr (D i) n := fun i n ↦ by
    rw [beamModeCoeff_apply, beamL2CoordL_beamL2OfCoords,
      intervalNegOneOneSineBasis_repr_eq_integral, intervalNegOneOneSineBasis_repr_eq_integral]
    have hintD : ∫ α in (-1 : ℝ)..1,
        Real.sin ((n + 1 : ℝ) * Real.pi * (α + 1) / 2) * D i α =
        ∫ α in (-1 : ℝ)..1, Wkp.iteratedGradient 1 (u.1 i) α 1 * beamSineMode n α := by
      rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
        intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      refine integral_congr_ae ?_
      filter_upwards [eval1.coeFn_compLpL (p := 2)
        (μ := volume.restrict (Ioo (-1 : ℝ) 1)) (Wkp.iteratedGradient 1 (u.1 i))] with α hα
      rw [hα, beamSineMode_eq_sin, mul_comm]; rfl
    have hintU : ∫ α in (-1 : ℝ)..1,
        Real.sin ((n + 1 : ℝ) * Real.pi * (α + 1) / 2) * Wkp.value 2 (u.1 i) α =
        ∫ α in (-1 : ℝ)..1, Wkp.value 2 (u.1 i) α * beamSineMode n α :=
      intervalIntegral.integral_congr fun α _ ↦ by rw [beamSineMode_eq_sin, mul_comm]
    have htr := (mem_pinnedBeamSobolevSubmodule_iff d u.1).mp u.2 i
    rw [hintD, hintU, integral_iteratedGradient_mul_beamSineMode (u.1 i) htr n, beamFreq_def]
    ring
  have hterm : (fun n : ℕ ↦ (beamFreq A n * ‖beamModeCoeff d uL2 n‖) ^ 2) =
      fun n : ℕ ↦ ∑ i : Fin d, A * (intervalNegOneOneSineBasis.repr (D i) n) ^ 2 := by
    ext n
    rw [mul_pow, EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs, ← mul_pow, hcoeff i n, mul_pow, neg_sq, Real.sq_sqrt hA.le]
  have hhasSum : HasSum (fun n : ℕ ↦ (beamFreq A n * ‖beamModeCoeff d uL2 n‖) ^ 2)
      (A * ∑ i : Fin d, ‖Wkp.iteratedGradient 1 (u.1 i)‖ ^ 2) := by
    rw [hterm, Finset.mul_sum]
    refine hasSum_sum fun i _ ↦ ?_
    have hparseval : HasSum (fun n : ℕ ↦ (intervalNegOneOneSineBasis.repr (D i) n) ^ 2)
        (‖Wkp.iteratedGradient 1 (u.1 i)‖ ^ 2) := by
      have hp := intervalNegOneOneSineBasis.hasSum_inner_mul_inner (D i) (D i)
      rw [real_inner_self_eq_norm_sq, hnormD i] at hp
      refine hp.congr_fun fun n ↦ ?_
      rw [HilbertBasis.repr_apply_apply, real_inner_comm, sq]
    exact hparseval.mul_left A
  exact ⟨hhasSum.summable, hhasSum.tsum_eq⟩

private def pinnedBeamToEnergyLM {A : ℝ} (hA : 0 < A) (d : ℕ) :
    PinnedBeamSobolev d →ₗ[ℝ] PinnedBeamEnergy A d where
  toFun u := ⟨beamL2OfCoords d fun i ↦ Wkp.value 2 (u.1 i),
    (pinnedBeamSobolev_energy_data hA u).1, fun h ↦ absurd h hA.not_ge⟩
  map_add' u v := by
    apply PinnedBeamEnergy.ext; apply beamModeCoeff_injective d; ext n i
    simp only [PinnedBeamEnergy.toL2_add, beamModeCoeff_add, PiLp.add_apply,
      beamModeCoeff_apply, beamL2CoordL_beamL2OfCoords]
    rw [Submodule.coe_add, Pi.add_apply, Wkp.value_add 2 (u.1 i) (v.1 i), map_add]; rfl
  map_smul' c u := by
    apply PinnedBeamEnergy.ext; apply beamModeCoeff_injective d; ext n i
    simp only [RingHom.id_apply, PinnedBeamEnergy.toL2_smul, beamModeCoeff_smul,
      PiLp.smul_apply, smul_eq_mul, beamModeCoeff_apply, beamL2CoordL_beamL2OfCoords]
    rw [SetLike.val_smul, Pi.smul_apply, Wkp.value_smul 2 c (u.1 i), map_smul]; rfl

private lemma pinnedBeamToEnergyLM_bijective {A : ℝ} (hA : 0 < A) (d : ℕ) :
    Function.Bijective (pinnedBeamToEnergyLM hA d) := by
  constructor
  · intro u v huv
    ext i
    exact Wkp.ext 2 (by
      have h1 := congrArg (fun z : PinnedBeamEnergy A d ↦ beamL2CoordL d i z.toL2) huv
      simpa [pinnedBeamToEnergyLM] using h1)
  · intro v
    have hab : (-1 : ℝ) < 1 := neg_one_lt_one
    have hg_mem : ∀ i : Fin d,
        ∃ g : Lp ℝ 2 (volume.restrict (Ioo (-1 : ℝ) 1)),
          ∀ n : ℕ, intervalNegOneOneSineBasis.repr g n =
            -(((n + 1 : ℝ) * Real.pi / 2) ^ 2) * beamModeCoeff d v.toL2 n i := fun i ↦ by
      have hsum : Summable (fun n : ℕ ↦
          (-(((n + 1 : ℝ) * Real.pi / 2) ^ 2) * beamModeCoeff d v.toL2 n i) ^ 2) := by
        refine (v.summable_energy.mul_left A⁻¹).of_nonneg_of_le (fun _ ↦ sq_nonneg _) fun n ↦ ?_
        have hsq : (beamModeCoeff d v.toL2 n i) ^ 2 ≤ ‖beamModeCoeff d v.toL2 n‖ ^ 2 := by
          simpa [Real.norm_eq_abs] using
            pow_le_pow_left₀ (abs_nonneg _) (PiLp.norm_apply_le (beamModeCoeff d v.toL2 n) i) 2
        have heq : (-(((n + 1 : ℝ) * Real.pi / 2) ^ 2) * beamModeCoeff d v.toL2 n i) ^ 2 =
            A⁻¹ * (beamFreq A n ^ 2 * (beamModeCoeff d v.toL2 n i) ^ 2) := by
          rw [beamFreq_def]; field_simp [hA.ne']; rw [Real.sq_sqrt hA.le]
        rw [heq, mul_pow]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hsq (sq_nonneg _)) (inv_nonneg.mpr hA.le)
      refine ⟨intervalNegOneOneSineBasis.repr.symm
        ⟨fun n ↦ -(((n + 1 : ℝ) * Real.pi / 2) ^ 2) * beamModeCoeff d v.toL2 n i,
          memℓp_gen (hsum.congr fun n ↦ by
            rw [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs])⟩, fun n ↦ ?_⟩
      rw [LinearIsometryEquiv.apply_symm_apply]
    choose g hg using hg_mem
    have hu_exists : ∀ i : Fin d,
        ∃ u : Wkp volume ⟨Ioo (-1 : ℝ) 1, isOpen_Ioo⟩ 2 2,
          W1p.intervalTraceL hab (Wkp.firstOrder 1 u) = (0, 0) ∧
          (fun α ↦ Wkp.iteratedGradient 1 u α 1) =ᵐ[volume.restrict (Ioo (-1 : ℝ) 1)] g i :=
      fun i ↦ by
        obtain ⟨u, hu0, hu2⟩ := Wkp.exists_firstOrder_mem_w1p0Submodule_and_iteratedGradient_ae_eq
          (by norm_num : (2 : ENNReal) ≠ ⊤) hab (Lp.memLp (g i))
        exact ⟨u, (W1p.mem_w1p0Submodule_iff_intervalTraceL_eq_zero
          (by norm_num : (2 : ENNReal) ≠ ⊤) hab (Wkp.firstOrder 1 u)).mp hu0, hu2⟩
    choose u hu_tr hu_grad2 using hu_exists
    refine ⟨⟨u, (mem_pinnedBeamSobolevSubmodule_iff d u).mpr hu_tr⟩, ?_⟩
    apply PinnedBeamEnergy.ext; apply beamModeCoeff_injective d; ext n i
    have hibp := integral_iteratedGradient_mul_beamSineMode (u i) (hu_tr i) n
    have hint_g : ∫ α in (-1 : ℝ)..1, Wkp.iteratedGradient 1 (u i) α 1 * beamSineMode n α =
        intervalNegOneOneSineBasis.repr (g i) n := by
      rw [intervalNegOneOneSineBasis_repr_eq_integral,
        intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
        intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      refine integral_congr_ae ?_
      filter_upwards [hu_grad2 i] with α hα
      rw [hα, beamSineMode_eq_sin, mul_comm]
    have hint_u : ∫ α in (-1 : ℝ)..1, Wkp.value 2 (u i) α * beamSineMode n α =
        beamModeCoeff d (pinnedBeamToEnergyLM hA d
          ⟨u, (mem_pinnedBeamSobolevSubmodule_iff d u).mpr hu_tr⟩).toL2 n i := by
      simp only [pinnedBeamToEnergyLM, LinearMap.coe_mk, AddHom.coe_mk, beamModeCoeff_apply,
        beamL2CoordL_beamL2OfCoords, intervalNegOneOneSineBasis_repr_eq_integral]
      exact intervalIntegral.integral_congr fun α _ ↦ by rw [beamSineMode_eq_sin, mul_comm]
    rw [hint_g, hg i n, hint_u] at hibp
    have hne : -(((n + 1 : ℝ) * Real.pi / 2) ^ 2) ≠ 0 :=
      neg_ne_zero.mpr (sq_pos_of_pos (by positivity)).ne'
    exact mul_left_cancel₀ hne hibp.symm

private lemma pinnedBeamToEnergyLM_upper {A : ℝ} (hA : 0 < A) (d : ℕ)
    (u : PinnedBeamSobolev d) :
    ‖pinnedBeamToEnergyLM hA d u‖ ≤ Real.sqrt (d * A) * ‖u‖ := by
  have hsq : ‖pinnedBeamToEnergyLM hA d u‖ ^ 2 ≤ (Real.sqrt (d * A) * ‖u‖) ^ 2 := by
    have h2 : ‖pinnedBeamToEnergyLM hA d u‖ ^ 2 =
        A * ∑ i : Fin d, ‖Wkp.iteratedGradient 1 (u.1 i)‖ ^ 2 :=
      (PinnedBeamEnergy.norm_sq_eq_tsum _).trans (pinnedBeamSobolev_energy_data hA u).2
    rw [h2, mul_pow, Real.sq_sqrt (by positivity)]
    have hsum : ∑ i : Fin d, ‖Wkp.iteratedGradient 1 (u.1 i)‖ ^ 2 ≤ d * ‖u‖ ^ 2 := by
      calc ∑ i : Fin d, ‖Wkp.iteratedGradient 1 (u.1 i)‖ ^ 2
          ≤ ∑ _i : Fin d, ‖u‖ ^ 2 := Finset.sum_le_sum fun i _ ↦
            pow_le_pow_left₀ (norm_nonneg _)
              ((Wkp.norm_iteratedGradient_le 1 (u.1 i)).trans (norm_le_pi_norm u.1 i)) 2
        _ = d * ‖u‖ ^ 2 := by simp
    nlinarith [hA.le]
  exact le_of_pow_le_pow_left₀ (by norm_num)
    (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg u)) hsq

private lemma pinnedBeamToEnergyLM_lower {A : ℝ} (hA : 0 < A) (d : ℕ)
    (u : PinnedBeamSobolev d) :
    ‖u‖ ≤ 13 * (Real.sqrt A)⁻¹ * ‖pinnedBeamToEnergyLM hA d u‖ := by
  have hab : (-1 : ℝ) < 1 := neg_one_lt_one
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg
    (mul_nonneg (by norm_num) (inv_nonneg.mpr (Real.sqrt_nonneg _)))
    (norm_nonneg (pinnedBeamToEnergyLM hA d u)))).mpr fun i ↦ ?_
  have htr := (mem_pinnedBeamSobolevSubmodule_iff d u.1).mp u.2 i
  have hmem : Wkp.lowerOrder 1 (u.1 i) ∈
      w1p0Submodule volume ⟨Ioo (-1 : ℝ) 1, isOpen_Ioo⟩ 2 := by
    rw [← Wkp.firstOrder_one (u.1 i)]
    exact (W1p.mem_w1p0Submodule_iff_intervalTraceL_eq_zero (by norm_num : (2 : ENNReal) ≠ ⊤) hab
      (Wkp.firstOrder 1 (u.1 i))).mpr htr
  have hlow1 := Wkp.norm_lowerOrder_le_of_mem_w1p0Submodule hab (u.1 i) hmem
  have htri := Wkp.norm_le_norm_lowerOrder_add_norm_iteratedGradient 1 (u.1 i)
  have h13 : ‖u.1 i‖ ≤ 13 * ‖Wkp.iteratedGradient 1 (u.1 i)‖ := by linarith
  have hgrad_sq : ‖Wkp.iteratedGradient 1 (u.1 i)‖ ^ 2 ≤
      ((Real.sqrt A)⁻¹ * ‖pinnedBeamToEnergyLM hA d u‖) ^ 2 := by
    have h1 : A * ‖Wkp.iteratedGradient 1 (u.1 i)‖ ^ 2 ≤
        A * ∑ j : Fin d, ‖Wkp.iteratedGradient 1 (u.1 j)‖ ^ 2 :=
      mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (f := fun j : Fin d ↦ ‖Wkp.iteratedGradient 1 (u.1 j)‖ ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)) hA.le
    have h2 : A * ∑ j : Fin d, ‖Wkp.iteratedGradient 1 (u.1 j)‖ ^ 2 =
        ‖pinnedBeamToEnergyLM hA d u‖ ^ 2 :=
      (pinnedBeamSobolev_energy_data hA u).2.symm.trans
        (PinnedBeamEnergy.norm_sq_eq_tsum (pinnedBeamToEnergyLM hA d u)).symm
    rw [mul_pow, inv_pow, Real.sq_sqrt hA.le, ← div_eq_inv_mul, le_div_iff₀ hA]
    linarith
  have hgrad : ‖Wkp.iteratedGradient 1 (u.1 i)‖ ≤
      (Real.sqrt A)⁻¹ * ‖pinnedBeamToEnergyLM hA d u‖ :=
    le_of_pow_le_pow_left₀ (by norm_num)
      (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (norm_nonneg _)) hgrad_sq
  change ‖u.1 i‖ ≤ _; linarith

/-- Canonical continuous linear equivalence `PinnedBeamSobolev d ≃L[ℝ] PinnedBeamEnergy A d` for
`0 < A`. -/
def pinnedBeamSobolevEquivEnergy {A : ℝ} (hA : 0 < A) (d : ℕ) :
    PinnedBeamSobolev d ≃L[ℝ] PinnedBeamEnergy A d :=
  LinearEquiv.toContinuousLinearEquivOfBounds
    (LinearEquiv.ofBijective (pinnedBeamToEnergyLM hA d) (pinnedBeamToEnergyLM_bijective hA d))
    (Real.sqrt (d * A)) (13 * (Real.sqrt A)⁻¹)
    (pinnedBeamToEnergyLM_upper hA d)
    (fun y ↦ by
      let e := LinearEquiv.ofBijective (pinnedBeamToEnergyLM hA d)
        (pinnedBeamToEnergyLM_bijective hA d)
      have h := pinnedBeamToEnergyLM_lower hA d (e.symm y)
      have he : pinnedBeamToEnergyLM hA d (e.symm y) = y := e.apply_symm_apply y
      rwa [he] at h)

@[simp, grind =]
theorem toL2_pinnedBeamSobolevEquivEnergy {A : ℝ} (hA : 0 < A) (d : ℕ)
    (u : PinnedBeamSobolev d) :
    (pinnedBeamSobolevEquivEnergy hA d u).toL2 =
      beamL2OfCoords d fun i ↦ Wkp.value 2 (u.1 i) := by rfl

/-- Bending-energy norm-squared identity
`‖pinnedBeamSobolevEquivEnergy hA d u‖² = A ∑_i ‖∂_α² u_i‖_{L²}²`. -/
theorem norm_sq_pinnedBeamSobolevEquivEnergy {A : ℝ} (hA : 0 < A) (d : ℕ)
    (u : PinnedBeamSobolev d) :
    ‖pinnedBeamSobolevEquivEnergy hA d u‖ ^ 2 =
      A * ∑ i : Fin d, ‖Wkp.iteratedGradient 1 (u.1 i)‖ ^ 2 := by
  rw [PinnedBeamEnergy.norm_sq_eq_tsum, toL2_pinnedBeamSobolevEquivEnergy]
  exact (pinnedBeamSobolev_energy_data hA u).2

/-- Canonical `n`-th modal basis vector in `PinnedBeamEnergy A d` along coordinate `i : Fin d`. -/
def beamEnergyMode {A : ℝ} (hA : 0 < A) (d : ℕ) (n : ℕ) (i : Fin d) :
    PinnedBeamEnergy A d :=
  ⟨beamL2OfModeSeq (fun m ↦ if m = n then EuclideanSpace.single i (1 : ℝ) else 0)
    (summable_of_ne_finset_zero (s := {n}) fun m hm ↦ by
      simp [Finset.notMem_singleton.mp hm]),
    summable_of_ne_finset_zero (s := {n}) fun m hm ↦ by
      simp [Finset.notMem_singleton.mp hm],
    fun h ↦ absurd h hA.not_ge⟩

@[simp, grind =]
theorem beamModeCoeff_beamEnergyMode {A : ℝ} (hA : 0 < A) (d : ℕ) (n m : ℕ) (i : Fin d) :
    beamModeCoeff d (beamEnergyMode hA d n i).toL2 m =
      if m = n then EuclideanSpace.single i (1 : ℝ) else 0 := by
  simp [beamEnergyMode]

/-- Modal integration-by-parts identity in `PinnedBeamEnergy A d`:
`⟪v, φ_{n, i}⟫_V = ω_n² ⟪v.toL2, φ_{n, i}.toL2⟫_{L²}`. -/
theorem inner_beamEnergyMode_eq {A : ℝ} (hA : 0 < A) (d : ℕ)
    (v : PinnedBeamEnergy A d) (n : ℕ) (i : Fin d) :
    ⟪v, beamEnergyMode hA d n i⟫_ℝ =
      beamFreq A n ^ 2 * ⟪v.toL2, (beamEnergyMode hA d n i).toL2⟫_ℝ := by
  rw [PinnedBeamEnergy.inner_eq_tsum, ← tsum_inner_beamModeCoeff, ← tsum_mul_left]
  refine tsum_congr fun m ↦ ?_
  rw [beamModeCoeff_beamEnergyMode]
  split_ifs with hmn
  · subst hmn; ring
  · simp

end PinnedBeamSpaces

end PinnedBeam

end
