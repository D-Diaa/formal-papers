/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyCompactQuantumGroups.FubiniTensor.Basic
public import PaperLib.Analysis.Spectral.CircleFourierDensity
public import PaperLib.Analysis.Spectral.LebesgueUnitarySpectrum
public import PaperLib.Analysis.SymmetricFock.Basic
public import PaperLib.Analysis.SymmetricFock.NumberOperator
public import PaperLib.Dynamics.Ergodic.FockMixing
public import Mathlib.MeasureTheory.Group.Circle
public import Mathlib.MeasureTheory.Group.Convolution
public import TauCeti.Analysis.Complex.Circle

import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Group.IntegralConvolution
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

/-!
# Unitary Tensor Spectrum, Circle Convolution Powers, and Symmetric Fock Sectors

Spectral theory of tensor powers `SymmetricFock.TensorPow` and symmetric Bosonic sectors
`SymmetricFock.SymSector` for unitary operators `U : H ≃ₗᵢ[ℂ] H` on a complex Hilbert space `H`:

1. **Circle convolution powers (`MeasureTheory.circleConvPow`)**: `n`-fold multiplicative
   convolution power of a Borel measure on `Metric.sphere (0 : ℂ) 1`, Fourier moments, and
   preservation of absolute continuity.
2. **Diagonal spectral measures and Lebesgue spectrum criterion**: identification of the diagonal
   spectral measure of `TensorPow.unitaryPow U n` and `SymmetricFock.symEquiv n U` with
   `circleConvPow ((unitaryEquivSpectralPVM U).diag ξ) n`, multiplication model `mulCirclePiEquiv`,
   and Lebesgue spectrum criteria on `SymSector H n`.
3. **Polarized symmetric tensors (`SymmetricFock.symPolarized`)**: polarization via
   inclusion-exclusion, permanent inner products, equivariance, multilinearity, continuity, and
   totality from any dense linear span.
4. **Tensor-square decomposition for simple continuous spectrum**: `tensorPowTwoEquivHilbertTensor`,
   `unitaryPow_two_intertwines_symSector_prod`, and non-vacuity / sharpness witnesses.

## References

* M. Reed and B. Simon, *Methods of Modern Mathematical Physics I: Functional Analysis*,
  Academic Press (1980), Sections II.4, VII.2.
* K. R. Parthasarathy, *An Introduction to Quantum Stochastic Calculus*, Birkhäuser (1992),
  Chapter II.
* I. P. Cornfeld, S. V. Fomin, and Ya. G. Sinai, *Ergodic Theory*, Springer (1982), Chapter 14.
-/

public section

noncomputable section

open Filter Function Set Topology TauCeti PaperLib PaperLib.SpectralMultiplicity
open scoped ComplexConjugate ENNReal InnerProductSpace Real TensorProduct

namespace MeasureTheory

/-! ### Private Circle and Hilbert Tensor Helpers -/

private local instance instFactTwoPiPosUTS : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

private lemma sphere_coe_ne_zero (z : Metric.sphere (0 : ℂ) 1) : (z : ℂ) ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [mem_sphere_zero_iff_norm.mp z.2]; exact one_ne_zero)

private lemma sphere_coe_norm (z : Metric.sphere (0 : ℂ) 1) : ‖(z : ℂ)‖ = 1 :=
  mem_sphere_zero_iff_norm.mp z.2

private def circleZPowCMap (k : ℤ) : C(Metric.sphere (0 : ℂ) 1, ℂ) :=
  ⟨fun z ↦ (z : ℂ) ^ k, continuous_subtype_val.zpow₀ k fun z ↦ Or.inl (sphere_coe_ne_zero z)⟩

private lemma homeomorphCircle'_zpow_eq_fourier (k : ℤ) (x : AddCircle (2 * π)) :
    ((AddCircle.homeomorphCircle' x : Circle) : ℂ) ^ k = fourier (T := 2 * π) k x := by
  induction x using QuotientAddGroup.induction_on with
  | H t =>
    rw [AddCircle.homeomorphCircle'_apply_mk, Circle.coe_exp, ← Complex.exp_int_mul,
      fourier_coe_apply]
    congr 1; push_cast; field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]

private lemma span_circleZPowCMap_closure_eq_top :
    (Submodule.span ℂ (Set.range circleZPowCMap)).topologicalClosure = ⊤ := by
  let h : AddCircle (2 * π) ≃ₜ Metric.sphere (0 : ℂ) 1 := AddCircle.homeomorphCircle'
  let Φ : C(Metric.sphere (0 : ℂ) 1, ℂ) ≃ₗᵢ[ℂ] C(AddCircle (2 * π), ℂ) :=
    { toFun := fun f ↦ f.comp ⟨h, h.continuous⟩,
      invFun := fun g ↦ g.comp ⟨h.symm, h.symm.continuous⟩,
      left_inv := fun _ ↦ by ext; simp, right_inv := fun _ ↦ by ext; simp,
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
      norm_map' := fun f ↦ by
        simp only [ContinuousMap.norm_eq_iSup_norm]; exact h.surjective.iSup_comp fun z ↦ ‖f z‖ }
  have hmap : (Submodule.span ℂ (Set.range circleZPowCMap)).map Φ.toLinearMap =
      Submodule.span ℂ (Set.range (fourier (T := 2 * π))) := by
    rw [Submodule.map_span]; congr 1; ext g
    simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and]
    exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, hk ▸ ContinuousMap.ext fun x ↦
        (homeomorphCircle'_zpow_eq_fourier k x).symm⟩,
      fun ⟨k, hk⟩ ↦ ⟨k, hk ▸ ContinuousMap.ext fun x ↦ homeomorphCircle'_zpow_eq_fourier k x⟩⟩
  rw [eq_top_iff]; intro f _
  have hmem : Φ f ∈ closure (Φ.toHomeomorph '' (Submodule.span ℂ (Set.range circleZPowCMap) :
      Set C(Metric.sphere (0 : ℂ) 1, ℂ))) := by
    change Φ f ∈ closure (Φ '' (Submodule.span ℂ (Set.range circleZPowCMap) : Set _))
    rw [show Φ '' (Submodule.span ℂ (Set.range circleZPowCMap) : Set _) = _ from
      congrArg SetLike.coe hmap, ← Submodule.topologicalClosure_coe, span_fourier_closure_eq_top]
    trivial
  rw [← Φ.toHomeomorph.image_closure] at hmem; rcases hmem with ⟨_, hf', hff'⟩
  rwa [← Φ.injective hff']

private def circleIntegralCLM (μ : Measure (Metric.sphere (0 : ℂ) 1)) [IsFiniteMeasure μ] :
    C(Metric.sphere (0 : ℂ) 1, ℂ) →L[ℂ] ℂ :=
  LinearMap.mkContinuous {
    toFun := fun f ↦ ∫ z, f z ∂μ,
    map_add' := fun f g ↦
      integral_add f.continuous.integrable_of_compactSpace g.continuous.integrable_of_compactSpace,
    map_smul' := fun c f ↦ integral_smul c _ } (μ.real Set.univ) fun f ↦
    (norm_integral_le_integral_norm _).trans <| by
      simpa [Measure.real, smul_eq_mul] using integral_mono_of_nonneg (Eventually.of_forall fun _ ↦
        norm_nonneg _) (integrable_const ‖f‖) (Eventually.of_forall fun z ↦ f.norm_coe_le_norm z)

private lemma measure_sphere_ext_of_integral_zpow_eq {μ ν : Measure (Metric.sphere (0 : ℂ) 1)}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (h : ∀ k : ℤ,
      ∫ z : Metric.sphere (0 : ℂ) 1, (z : ℂ) ^ k ∂μ =
        ∫ z : Metric.sphere (0 : ℂ) 1, (z : ℂ) ^ k ∂ν) : μ = ν := by
  have hclm : circleIntegralCLM μ = circleIntegralCLM ν := ContinuousLinearMap.ext fun f ↦
    closure_minimal (fun _ hg ↦ Submodule.span_induction
        (p := fun g _ ↦ circleIntegralCLM μ g = circleIntegralCLM ν g)
        (by rintro _ ⟨k, rfl⟩; exact h k) (by simp)
        (fun _ _ _ _ a b ↦ by simp only [map_add, a, b])
        (fun c _ _ a ↦ by simp only [map_smul, a]) hg)
      (isClosed_eq (circleIntegralCLM μ).continuous (circleIntegralCLM ν).continuous)
      (span_circleZPowCMap_closure_eq_top ▸ Submodule.mem_top)
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun φ ↦ ?_
  let φC : C(Metric.sphere (0 : ℂ) 1, ℂ) :=
    ⟨fun z ↦ (φ z : ℂ), Complex.continuous_ofReal.comp φ.continuous⟩
  have hμ := Complex.ofRealCLM.integral_comp_comm (φ.continuous.integrable_of_compactSpace (μ := μ))
  have hν := Complex.ofRealCLM.integral_comp_comm (φ.continuous.integrable_of_compactSpace (μ := ν))
  simp only [Complex.ofRealCLM_apply] at hμ hν
  exact Complex.ofReal_injective (hμ.symm.trans ((DFunLike.congr_fun hclm φC).trans hν))

/-! ### 1. Circle Convolution Powers -/

section CircleConvPow

/-- `n`-fold multiplicative convolution power of a Borel measure `σ` on the unit circle
`Metric.sphere (0 : ℂ) 1`. -/
def circleConvPow (σ : Measure (Metric.sphere (0 : ℂ) 1)) : ℕ → Measure (Metric.sphere (0 : ℂ) 1)
  | 0 => Measure.dirac ⟨1, mem_sphere_zero_iff_norm.mpr norm_one⟩
  | n + 1 => (σ.map Circle.homeomorphSphere.symm ∗ₘ
      (circleConvPow σ n).map Circle.homeomorphSphere.symm).map Circle.homeomorphSphere

/-- Definitional unfolding of `MeasureTheory.circleConvPow`. -/
lemma circleConvPow_def (σ : Measure (Metric.sphere (0 : ℂ) 1)) :
    circleConvPow σ = Nat.rec (Measure.dirac ⟨1, mem_sphere_zero_iff_norm.mpr norm_one⟩)
      (fun _ acc ↦ (σ.map Circle.homeomorphSphere.symm ∗ₘ
        acc.map Circle.homeomorphSphere.symm).map Circle.homeomorphSphere) := by
  funext n; induction n with | zero => rfl | succ n ih => simp only [circleConvPow, ih]

/-- Zero-th convolution power of any measure on the unit circle is the Dirac mass at `1`. -/
@[simp] theorem circleConvPow_zero (σ : Measure (Metric.sphere (0 : ℂ) 1)) :
    circleConvPow σ 0 = Measure.dirac ⟨1, mem_sphere_zero_iff_norm.mpr norm_one⟩ := by rfl

/-- Successor step of `MeasureTheory.circleConvPow`. -/
theorem circleConvPow_succ (σ : Measure (Metric.sphere (0 : ℂ) 1)) (n : ℕ) :
    circleConvPow σ (n + 1) = (σ.map Circle.homeomorphSphere.symm ∗ₘ
      (circleConvPow σ n).map Circle.homeomorphSphere.symm).map Circle.homeomorphSphere := by rfl

/-- First convolution power of an `s`-finite measure on the unit circle equals the measure itself.
-/
@[simp] theorem circleConvPow_one (σ : Measure (Metric.sphere (0 : ℂ) 1)) [SFinite σ] :
    circleConvPow σ 1 = σ := by
  rw [circleConvPow_succ, circleConvPow_zero, show (Measure.dirac
      ⟨(1 : ℂ), mem_sphere_zero_iff_norm.mpr norm_one⟩).map Circle.homeomorphSphere.symm =
      Measure.dirac (1 : Circle) from
    (Measure.map_dirac' Circle.homeomorphSphere.symm.measurable _).trans <| congrArg Measure.dirac
      (Circle.homeomorphSphere.symm_apply_eq.mpr (Subtype.ext (by simp))),
    Measure.mconv_dirac_one, Measure.map_map Circle.homeomorphSphere.measurable
      Circle.homeomorphSphere.symm.measurable,
    show (Circle.homeomorphSphere : Circle → Metric.sphere (0 : ℂ) 1) ∘
      Circle.homeomorphSphere.symm = id from funext Circle.homeomorphSphere.apply_symm_apply,
    Measure.map_id]

/-- Convolution powers of a finite Borel measure on `Metric.sphere (0 : ℂ) 1` are finite. -/
instance isFiniteMeasure_circleConvPow (σ : Measure (Metric.sphere (0 : ℂ) 1))
    [IsFiniteMeasure σ] (n : ℕ) : IsFiniteMeasure (circleConvPow σ n) := by
  induction n with
  | zero => rw [circleConvPow_zero]; infer_instance
  | succ _ _ => rw [circleConvPow_succ]; infer_instance

/-- Convolution powers of a Borel probability measure on `Metric.sphere (0 : ℂ) 1` are probability
measures. -/
instance isProbabilityMeasure_circleConvPow (σ : Measure (Metric.sphere (0 : ℂ) 1))
    [IsProbabilityMeasure σ] (n : ℕ) : IsProbabilityMeasure (circleConvPow σ n) := by
  induction n with
  | zero => rw [circleConvPow_zero]; infer_instance
  | succ _ _ => rw [circleConvPow_succ]; infer_instance

/-- Multiplicativity of Fourier moments under circle convolution powers:
`∫ z^k d(circleConvPow σ n) = (∫ z^k dσ)^n`. -/
theorem integral_zpow_circleConvPow (σ : Measure (Metric.sphere (0 : ℂ) 1)) [IsFiniteMeasure σ]
    (n : ℕ) (k : ℤ) : ∫ z : Metric.sphere (0 : ℂ) 1, (z : ℂ) ^ k ∂(circleConvPow σ n) =
      (∫ z : Metric.sphere (0 : ℂ) 1, (z : ℂ) ^ k ∂σ) ^ n := by
  induction n with
  | zero =>
    rw [circleConvPow_zero]; change ∫ z : Metric.sphere (0 : ℂ) 1, circleZPowCMap k z ∂_ = _
    rw [integral_dirac' _ _ (circleZPowCMap k).continuous.stronglyMeasurable, pow_zero]
    simp [circleZPowCMap]
  | succ n ih =>
    rw [circleConvPow_succ]
    have hcontC : Continuous fun w : Circle ↦ (w : ℂ) ^ k :=
      continuous_subtype_val.zpow₀ k fun w ↦ Or.inl (Circle.coe_ne_zero w)
    have hmap_eq (ρ : Measure (Metric.sphere (0 : ℂ) 1)) :
        (∫ w : Circle, (w : ℂ) ^ k ∂(ρ.map Circle.homeomorphSphere.symm)) =
          ∫ z : Metric.sphere (0 : ℂ) 1, (z : ℂ) ^ k ∂ρ := by
      rw [integral_map Circle.homeomorphSphere.symm.measurable.aemeasurable
        hcontC.aestronglyMeasurable]; simp [Circle.coe_homeomorphSphere_symm_apply]
    change ∫ z : Metric.sphere (0 : ℂ) 1, circleZPowCMap k z ∂_ = _
    rw [integral_map Circle.homeomorphSphere.measurable.aemeasurable
      (circleZPowCMap k).continuous.aestronglyMeasurable]
    simp_rw [show ∀ w : Circle, circleZPowCMap k (Circle.homeomorphSphere w) = (w : ℂ) ^ k from
      fun w ↦ by rw [circleZPowCMap, ContinuousMap.coe_mk, ← Circle.coe_homeomorphSphere_symm_apply
        (Circle.homeomorphSphere w), Circle.homeomorphSphere.symm_apply_apply]]
    rw [integral_mconv hcontC.integrable_of_compactSpace]
    simp_rw [Circle.coe_mul, mul_zpow, integral_const_mul, hmap_eq, integral_mul_const, hmap_eq, ih,
      pow_succ']

/-- Absolute continuity is preserved by taking `n`-fold circle convolution powers. -/
theorem circleConvPow_absolutelyContinuous {σ₁ σ₂ : Measure (Metric.sphere (0 : ℂ) 1)}
    [IsFiniteMeasure σ₂] (h : σ₁ ≪ σ₂) (n : ℕ) :
    circleConvPow σ₁ n ≪ circleConvPow σ₂ n := by
  induction n with
  | zero => rw [circleConvPow_zero, circleConvPow_zero]
  | succ n ih =>
    rw [circleConvPow_succ, circleConvPow_succ]
    exact (((h.map Circle.homeomorphSphere.symm.measurable).prod
      (ih.map Circle.homeomorphSphere.symm.measurable)).map measurable_mul).map
      Circle.homeomorphSphere.measurable

/-- Mutual absolute continuity is preserved by taking `n`-fold circle convolution powers. -/
theorem circleConvPow_equiv {σ₁ σ₂ : Measure (Metric.sphere (0 : ℂ) 1)}
    [IsFiniteMeasure σ₁] [IsFiniteMeasure σ₂] (h₁₂ : σ₁ ≪ σ₂) (h₂₁ : σ₂ ≪ σ₁) (n : ℕ) :
    circleConvPow σ₁ n ≪ circleConvPow σ₂ n ∧ circleConvPow σ₂ n ≪ circleConvPow σ₁ n :=
  ⟨circleConvPow_absolutelyContinuous h₁₂ n, circleConvPow_absolutelyContinuous h₂₁ n⟩

end CircleConvPow

/-! ### 2. Diagonal Spectral Measures and Lebesgue Spectrum Criterion -/

section TensorSpectralMeasures

section CongrHelpers
variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]

private def tensorPowCongrIsometry (W : H ≃ₗᵢ[ℂ] K) :
    ∀ n : ℕ, SymmetricFock.TensorPow H n ≃ₗᵢ[ℂ] SymmetricFock.TensorPow K n
  | 0 => SymmetricFock.TensorPow.zeroEquiv.trans SymmetricFock.TensorPow.zeroEquiv.symm
  | n + 1 => (PaperLib.SymmetricFock.TensorPow.succCompletionEquiv n).symm.trans
      ((PaperLib.SymmetricFock.completionTensorCongr W (tensorPowCongrIsometry W n)).trans
        (PaperLib.SymmetricFock.TensorPow.succCompletionEquiv n))

private lemma tensorPowCongrIsometry_succ_incl (W : H ≃ₗᵢ[ℂ] K) (n : ℕ)
    (x : H ⊗[ℂ] SymmetricFock.TensorPow H n) :
    tensorPowCongrIsometry W (n + 1) (SymmetricFock.TensorPow.succIncl n x) =
      SymmetricFock.TensorPow.succIncl n
        (TensorProduct.congrIsometry W (tensorPowCongrIsometry W n) x) := by
  simp only [tensorPowCongrIsometry, LinearIsometryEquiv.trans_apply]
  rw [← PaperLib.SymmetricFock.TensorPow.succCompletionEquiv_coe n x,
    LinearIsometryEquiv.symm_apply_apply, PaperLib.SymmetricFock.completionTensorCongr_coe,
    PaperLib.SymmetricFock.TensorPow.succCompletionEquiv_coe]

private lemma tensorPowCongrIsometry_purePow (W : H ≃ₗᵢ[ℂ] K) (n : ℕ) (f : H) :
    tensorPowCongrIsometry W n (SymmetricFock.TensorPow.purePow n f) =
      SymmetricFock.TensorPow.purePow n (W f) := by
  induction n with
  | zero => simp [tensorPowCongrIsometry, SymmetricFock.TensorPow.purePow_zero]
  | succ n ih =>
    rw [SymmetricFock.TensorPow.purePow_succ, tensorPowCongrIsometry_succ_incl,
      TensorProduct.congrIsometry_apply, TensorProduct.congr_tmul]
    exact congrArg (SymmetricFock.TensorPow.succIncl n) (congrArg (W f ⊗ₜ[ℂ] ·) ih)

private lemma tensorPowCongrIsometry_intertwines {U : H ≃ₗᵢ[ℂ] H} {V : K ≃ₗᵢ[ℂ] K}
    (W : H ≃ₗᵢ[ℂ] K) (hW : ∀ v, W (U v) = V (W v)) (n : ℕ) (ψ : SymmetricFock.TensorPow H n) :
    tensorPowCongrIsometry W n (PaperLib.SymmetricFock.TensorPow.unitaryPow U n ψ) =
      PaperLib.SymmetricFock.TensorPow.unitaryPow V n (tensorPowCongrIsometry W n ψ) := by
  induction n with
  | zero => simp only [PaperLib.SymmetricFock.TensorPow.unitaryPow_zero]
  | succ n ih =>
    refine (SymmetricFock.TensorPow.denseRange_succIncl n).induction_on ψ (isClosed_eq
      ((tensorPowCongrIsometry W (n + 1)).continuous.comp
        (PaperLib.SymmetricFock.TensorPow.unitaryPow U (n + 1)).continuous)
      ((PaperLib.SymmetricFock.TensorPow.unitaryPow V (n + 1)).continuous.comp
        (tensorPowCongrIsometry W (n + 1)).continuous)) fun x ↦ ?_
    induction x using TensorProduct.inductionOn with
    | tmul a b =>
      simp only [PaperLib.SymmetricFock.TensorPow.unitaryPow_succ_incl,
        tensorPowCongrIsometry_succ_incl, TensorProduct.congrIsometry_apply,
        TensorProduct.congr_tmul]
      exact congrArg (SymmetricFock.TensorPow.succIncl n) (congrArg₂ (· ⊗ₜ[ℂ] ·) (hW a) (ih b))
    | add _ _ hx hy => simp only [map_add, hx, hy]

private lemma tensorPowCongrIsometry_symm (W : H ≃ₗᵢ[ℂ] K) (n : ℕ) :
    (tensorPowCongrIsometry W n).symm = tensorPowCongrIsometry W.symm n := by
  induction n with | zero => ext x; rfl | succ n ih =>
    ext z; rw [LinearIsometryEquiv.symm_apply_eq]
    simp only [tensorPowCongrIsometry, LinearIsometryEquiv.trans_apply]
    rw [LinearIsometryEquiv.symm_apply_apply, ← ih,
      ← PaperLib.SymmetricFock.completionTensorCongr_symm,
      LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply]

private lemma mapsTo_symSubmodule_tensorPowCongr (W : H ≃ₗᵢ[ℂ] K) (n : ℕ) :
    ∀ x ∈ SymmetricFock.symSubmodule H n,
      tensorPowCongrIsometry W n x ∈ SymmetricFock.symSubmodule K n := fun x hx ↦ by
  rw [← SetLike.mem_coe, SymmetricFock.symSubmodule_def, Submodule.topologicalClosure_coe] at hx
  refine closure_minimal (fun _ h ↦ Submodule.span_induction
      (by rintro _ ⟨f, rfl⟩; simpa [tensorPowCongrIsometry_purePow] using
        SymmetricFock.purePow_mem_symSubmodule n (W f)) (by simp)
      (fun _ _ _ _ u v ↦ by simpa [map_add] using (SymmetricFock.symSubmodule K n).add_mem u v)
      (fun c _ _ u ↦ by simpa [map_smul] using (SymmetricFock.symSubmodule K n).smul_mem c u) h)
    ((SymmetricFock.instIsClosedSymSubmodule n).preimage (tensorPowCongrIsometry W n).continuous) hx

private def symSectorCongrIsometry (W : H ≃ₗᵢ[ℂ] K) (n : ℕ) :
    SymmetricFock.SymSector H n ≃ₗᵢ[ℂ] SymmetricFock.SymSector K n where
  toFun ψ := ⟨tensorPowCongrIsometry W n ψ.1, mapsTo_symSubmodule_tensorPowCongr W n ψ ψ.2⟩
  invFun ψ :=
    ⟨tensorPowCongrIsometry W.symm n ψ.1, mapsTo_symSubmodule_tensorPowCongr W.symm n ψ ψ.2⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _); map_smul' _ _ := Subtype.ext (map_smul _ _ _)
  left_inv ψ := Subtype.ext <| by simp [← tensorPowCongrIsometry_symm]
  right_inv ψ := Subtype.ext <| by simp [← tensorPowCongrIsometry_symm]
  norm_map' ψ := (tensorPowCongrIsometry W n).norm_map ψ.1

private lemma symSectorCongrIsometry_intertwines {U : H ≃ₗᵢ[ℂ] H} {V : K ≃ₗᵢ[ℂ] K}
    (W : H ≃ₗᵢ[ℂ] K) (hW : ∀ v, W (U v) = V (W v)) (n : ℕ) (ψ : SymmetricFock.SymSector H n) :
    symSectorCongrIsometry W n (_root_.SymmetricFock.symEquiv n U ψ) =
      _root_.SymmetricFock.symEquiv n V (symSectorCongrIsometry W n ψ) := by
  refine Subtype.ext ?_
  change tensorPowCongrIsometry W n (_root_.SymmetricFock.symEquiv n U ψ).1 =
    (_root_.SymmetricFock.symEquiv n V (symSectorCongrIsometry W n ψ)).1
  rw [PaperLib.SymmetricFock.coe_symEquiv, PaperLib.SymmetricFock.coe_symEquiv]
  exact tensorPowCongrIsometry_intertwines W hW n ψ.1

end CongrHelpers

private def lpFinZeroEquivComplex (σ : Measure (Metric.sphere (0 : ℂ) 1)) :
    Lp ℂ 2 (Measure.pi fun _ : Fin 0 ↦ σ) ≃ₗᵢ[ℂ] ℂ := by
  let μ₀ := Measure.pi fun _ : Fin 0 ↦ σ
  have : IsProbabilityMeasure μ₀ := by dsimp only [μ₀]; rw [Measure.pi_of_empty]; infer_instance
  let F : ℂ →ₗᵢ[ℂ] Lp ℂ 2 μ₀ :=
    { toFun := Lp.const 2 μ₀, norm_map' := fun c ↦ by simp [Lp.norm_const],
      map_add' := fun c₁ c₂ ↦ Lp.ext <| by
        filter_upwards [Lp.coeFn_const 2 μ₀ (c₁ + c₂), Lp.coeFn_add (Lp.const 2 μ₀ c₁)
          (Lp.const 2 μ₀ c₂), Lp.coeFn_const 2 μ₀ c₁, Lp.coeFn_const 2 μ₀ c₂] with _ a b c d
        rw [a, b, Pi.add_apply, c, d]; rfl,
      map_smul' := fun a c ↦ Lp.ext <| by
        filter_upwards [Lp.coeFn_const 2 μ₀ (a • c), Lp.coeFn_smul a (Lp.const 2 μ₀ c),
          Lp.coeFn_const 2 μ₀ c] with _ a b c
        rw [RingHom.id_apply, a, b, Pi.smul_apply, smul_eq_mul, c]; rfl }
  exact (LinearIsometryEquiv.ofSurjective F fun f ↦ ⟨(⇑f) default, Lp.ext <|
    (Lp.coeFn_const 2 μ₀ _).trans <| EventuallyEq.of_eq <| funext fun x ↦
      congrArg (⇑f) (Subsingleton.elim default x)⟩).symm

private noncomputable def lpProdFinPiEquiv (σ : Measure (Metric.sphere (0 : ℂ) 1))
    [IsFiniteMeasure σ] (n : ℕ) : Lp ℂ 2 (σ.prod (Measure.pi fun _ : Fin n ↦ σ)) ≃ₗᵢ[ℂ]
      Lp ℂ 2 (Measure.pi fun _ : Fin (n + 1) ↦ σ) :=
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ Metric.sphere (0 : ℂ) 1) 0
  have he := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ σ) 0
  Lp.compMeasurePreservingₗᵢEquiv ℂ he he.symm (EventuallyEq.of_eq (funext e.apply_symm_apply))

private lemma lpProdFinPiEquiv_prodMul (σ : Measure (Metric.sphere (0 : ℂ) 1))
    [IsFiniteMeasure σ] (n : ℕ) (a : Lp ℂ 2 σ) (g : Lp ℂ 2 (Measure.pi fun _ : Fin n ↦ σ)) :
    ⇑(lpProdFinPiEquiv σ n (Lp.prodMul a g)) =ᵐ[Measure.pi fun _ : Fin (n + 1) ↦ σ]
      fun z ↦ a (z 0) * g (Fin.tail z) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ Metric.sphere (0 : ℂ) 1) 0
  have he := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ σ) 0
  filter_upwards [Lp.coeFn_compMeasurePreservingₗᵢEquiv ℂ he he.symm (EventuallyEq.of_eq
      (funext e.apply_symm_apply)) (Lp.prodMul a g),
    he.quasiMeasurePreserving.tendsto_ae.eventually (Lp.coeFn_prodMul a g)] with z h1 h2
  dsimp only [lpProdFinPiEquiv]; rw [h1, Function.comp_apply, h2]
  simp [MeasurableEquiv.piFinSuccAbove_apply]

private def tensorPowLpEquivPi (σ : Measure (Metric.sphere (0 : ℂ) 1)) [IsFiniteMeasure σ] :
    ∀ n : ℕ, SymmetricFock.TensorPow (Lp ℂ 2 σ) n ≃ₗᵢ[ℂ] Lp ℂ 2 (Measure.pi fun _ : Fin n ↦ σ)
  | 0 => SymmetricFock.TensorPow.zeroEquiv.trans (lpFinZeroEquivComplex σ).symm
  | n + 1 => (PaperLib.SymmetricFock.TensorPow.succCompletionEquiv n).symm.trans
      ((PaperLib.SymmetricFock.completionTensorCongr (.refl ℂ _)
        (tensorPowLpEquivPi σ n)).trans
        ((HilbertTensor.fubiniIsometry ℂ σ _).trans (lpProdFinPiEquiv σ n)))

private lemma tensorPowLpEquivPi_succ_tmul (σ : Measure (Metric.sphere (0 : ℂ) 1))
    [IsFiniteMeasure σ] (n : ℕ) (a : Lp ℂ 2 σ) (b : SymmetricFock.TensorPow (Lp ℂ 2 σ) n) :
    tensorPowLpEquivPi σ (n + 1) (SymmetricFock.TensorPow.succIncl n (a ⊗ₜ[ℂ] b)) =
      lpProdFinPiEquiv σ n (Lp.prodMul a (tensorPowLpEquivPi σ n b)) := by
  simp only [tensorPowLpEquivPi, LinearIsometryEquiv.trans_apply]
  rw [← PaperLib.SymmetricFock.TensorPow.succCompletionEquiv_coe n,
    LinearIsometryEquiv.symm_apply_apply, PaperLib.SymmetricFock.completionTensorCongr_coe,
    TensorProduct.congrIsometry_apply, TensorProduct.congr_tmul, ← HilbertTensor.tmul_def]
  exact congrArg (lpProdFinPiEquiv σ n) (HilbertTensor.fubiniIsometry_tmul a _)

/-- The unitary multiplication operator `(M f)(z) = (∏ i, z i) * f(z)` on
`Lp ℂ 2 (Measure.pi fun _ : Fin n ↦ σ)`. -/
def mulCirclePiEquiv (σ : Measure (Metric.sphere (0 : ℂ) 1)) (n : ℕ) :
    Lp ℂ 2 (Measure.pi fun _ : Fin n ↦ σ) ≃ₗᵢ[ℂ] Lp ℂ 2 (Measure.pi fun _ : Fin n ↦ σ) :=
  mulUnitModulusEquiv (Measure.pi fun _ : Fin n ↦ σ) (fun z : Fin n → Metric.sphere (0 : ℂ) 1 ↦
      ∏ i : Fin n, (z i : ℂ)) (Finset.measurable_prod _ fun i _ ↦
      continuous_subtype_val.measurable.comp (measurable_pi_apply i)) fun z ↦ by
    rw [norm_prod]; exact Finset.prod_eq_one fun i _ ↦ sphere_coe_norm (z i)

/-- Almost-everywhere pointwise action of `MeasureTheory.mulCirclePiEquiv`. -/
theorem coeFn_mulCirclePiEquiv (σ : Measure (Metric.sphere (0 : ℂ) 1)) (n : ℕ)
    (f : Lp ℂ 2 (Measure.pi fun _ : Fin n ↦ σ)) : ⇑(mulCirclePiEquiv σ n f) =ᵐ[Measure.pi
      fun _ : Fin n ↦ σ] fun z ↦ (∏ i : Fin n, (z i : ℂ)) * f z :=
  coeFn_mulUnitModulusEquiv _ _ _ _ f

private lemma coeFn_mulCirclePiEquiv_zpow (σ : Measure (Metric.sphere (0 : ℂ) 1)) (n : ℕ) (k : ℤ)
    (f : Lp ℂ 2 (Measure.pi fun _ : Fin n ↦ σ)) : ⇑(unitaryEquivZPow (mulCirclePiEquiv σ n) k f)
      =ᵐ[Measure.pi fun _ : Fin n ↦ σ] fun z ↦ (∏ i : Fin n, (z i : ℂ)) ^ k * f z := by
  have hne (z : Fin n → Metric.sphere (0 : ℂ) 1) : (∏ i : Fin n, (z i : ℂ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ sphere_coe_ne_zero (z i)
  have hsymm (g : Lp ℂ 2 (Measure.pi fun _ : Fin n ↦ σ)) : ⇑((mulCirclePiEquiv σ n).symm g) =ᵐ[
      Measure.pi fun _ : Fin n ↦ σ] fun z ↦ (∏ i : Fin n, (z i : ℂ))⁻¹ * g z := by
    filter_upwards [coeFn_mulCirclePiEquiv σ n ((mulCirclePiEquiv σ n).symm g), EventuallyEq.of_eq
      (congrArg (fun u : Lp ℂ 2 _ ↦ (u : _ → ℂ)) ((mulCirclePiEquiv σ n).apply_symm_apply g))]
      with z h1 h2
    rw [← h2, h1, ← mul_assoc, inv_mul_cancel₀ (hne z), one_mul]
  induction k using Int.induction_on with
  | zero => rw [unitaryEquivZPow_zero]; filter_upwards with z; simp
  | succ m ih =>
    rw [show (m : ℤ) + 1 = 1 + (m : ℤ) by ring, unitaryEquivZPow_add, unitaryEquivZPow_one]
    filter_upwards [coeFn_mulCirclePiEquiv σ n (unitaryEquivZPow (mulCirclePiEquiv σ n) m f), ih]
      with z h1 h2; rw [h1, h2, zpow_add₀ (hne z), zpow_one, mul_assoc]
  | pred m ih =>
    rw [show -(m : ℤ) - 1 = (-1 : ℤ) + -(m : ℤ) by ring, unitaryEquivZPow_add,
      unitaryEquivZPow_neg_one]
    filter_upwards [hsymm (unitaryEquivZPow (mulCirclePiEquiv σ n) (-m) f), ih] with z h1 h2
    rw [h1, h2, zpow_add₀ (hne z), zpow_neg_one, mul_assoc]

private lemma tensorPowLpEquivPi_intertwines (σ : Measure (Metric.sphere (0 : ℂ) 1))
    [IsFiniteMeasure σ] (n : ℕ) (ψ : SymmetricFock.TensorPow (Lp ℂ 2 σ) n) :
    tensorPowLpEquivPi σ n
        (PaperLib.SymmetricFock.TensorPow.unitaryPow (mulCircleEquiv σ) n ψ) =
      mulCirclePiEquiv σ n (tensorPowLpEquivPi σ n ψ) := by
  induction n with
  | zero =>
    rw [PaperLib.SymmetricFock.TensorPow.unitaryPow_zero]; symm; refine Lp.ext ?_
    filter_upwards [coeFn_mulCirclePiEquiv σ 0 _] with z hz; rw [hz, Fin.prod_univ_zero, one_mul]
  | succ n ih =>
    refine (SymmetricFock.TensorPow.denseRange_succIncl n).induction_on ψ (isClosed_eq
      ((tensorPowLpEquivPi σ (n + 1)).continuous.comp
        (PaperLib.SymmetricFock.TensorPow.unitaryPow (mulCircleEquiv σ) (n + 1)).continuous)
      ((mulCirclePiEquiv σ (n + 1)).continuous.comp
        (tensorPowLpEquivPi σ (n + 1)).continuous)) fun x ↦ ?_
    induction x using TensorProduct.inductionOn with
    | tmul a b =>
      rw [PaperLib.SymmetricFock.TensorPow.unitaryPow_succ_incl, tensorPowLpEquivPi_succ_tmul,
        TensorProduct.congrIsometry_apply, TensorProduct.congr_tmul]
      change tensorPowLpEquivPi σ (n + 1) (SymmetricFock.TensorPow.succIncl n
        (mulCircleEquiv σ a ⊗ₜ[ℂ]
          PaperLib.SymmetricFock.TensorPow.unitaryPow (mulCircleEquiv σ) n b)) = _
      rw [tensorPowLpEquivPi_succ_tmul, ih b]
      set g := tensorPowLpEquivPi σ n b
      have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ σ) 0; refine Lp.ext ?_
      filter_upwards [lpProdFinPiEquiv_prodMul σ n (mulCircleEquiv σ a) (mulCirclePiEquiv σ n g),
        coeFn_mulCirclePiEquiv σ (n + 1) (lpProdFinPiEquiv σ n (Lp.prodMul a g)),
        lpProdFinPiEquiv_prodMul σ n a g, (Measure.quasiMeasurePreserving_eval
          (fun _ : Fin (n + 1) ↦ σ) 0).tendsto_ae.eventually (coeFn_mulCircleEquiv σ a),
        ((Measure.quasiMeasurePreserving_snd (α := Metric.sphere (0 : ℂ) 1) (μ := σ)).comp
          hmp.quasiMeasurePreserving).tendsto_ae.eventually (coeFn_mulCirclePiEquiv σ n g)]
        with z h1 h2 h3 hhead htail
      simp only [Function.comp_apply, MeasurableEquiv.piFinSuccAbove_apply] at htail
      change ⇑(mulCircleEquiv σ a) (z 0) = (z 0 : ℂ) * a (z 0) at hhead
      change ⇑(mulCirclePiEquiv σ n g) (Fin.tail z) =
        (∏ i : Fin n, (z i.succ : ℂ)) * g (Fin.tail z) at htail
      rw [h1, h2, h3, hhead, htail, Fin.prod_univ_succ]; ring
    | add _ _ hx hy => simp only [map_add, hx, hy]

private def piSphereProd (n : ℕ) (z : Fin n → Metric.sphere (0 : ℂ) 1) :
    Metric.sphere (0 : ℂ) 1 := ⟨∏ i : Fin n, (z i : ℂ), mem_sphere_zero_iff_norm.mpr (by
  rw [norm_prod]; exact Finset.prod_eq_one fun i _ ↦ sphere_coe_norm (z i))⟩

private lemma measurable_piSphereProd (n : ℕ) : Measurable (piSphereProd n) :=
  Measurable.subtype_mk (Finset.measurable_prod _ fun i _ ↦
    continuous_subtype_val.measurable.comp (measurable_pi_apply i))

private lemma map_piSphereProd (σ : Measure (Metric.sphere (0 : ℂ) 1)) [IsFiniteMeasure σ]
    (n : ℕ) : (Measure.pi fun _ : Fin n ↦ σ).map (piSphereProd n) = circleConvPow σ n := by
  induction n with
  | zero => rw [Measure.pi_of_empty, Measure.map_dirac' (measurable_piSphereProd 0),
      circleConvPow_zero]; congr 1
  | succ n ih =>
    have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ σ) 0
    let s : Metric.sphere (0 : ℂ) 1 → Circle := Circle.homeomorphSphere.symm
    have hm1 : Measurable s := Circle.homeomorphSphere.symm.measurable
    have hm2 := hm1.comp (measurable_piSphereProd n)
    have hcomp : piSphereProd (n + 1) = Circle.homeomorphSphere ∘ (fun p : Circle × Circle ↦
        p.1 * p.2) ∘ Prod.map s (s ∘ piSphereProd n) ∘ MeasurableEquiv.piFinSuccAbove
          (fun _ ↦ Metric.sphere (0 : ℂ) 1) 0 := funext fun z ↦ Subtype.ext <| by
      change ∏ i : Fin (n + 1), (z i : ℂ) = _; rw [Fin.prod_univ_succ]
      dsimp only [Function.comp_apply, Prod.map, MeasurableEquiv.piFinSuccAbove_apply, s]
      rw [← Circle.coe_homeomorphSphere_symm_apply (Circle.homeomorphSphere _),
        Circle.homeomorphSphere.symm_apply_apply, Circle.coe_mul,
        Circle.coe_homeomorphSphere_symm_apply, Circle.coe_homeomorphSphere_symm_apply]; rfl
    rw [hcomp, ← Measure.map_map Circle.homeomorphSphere.measurable (measurable_mul.comp
        ((hm1.prodMap hm2).comp hmp.measurable)), ← Measure.map_map measurable_mul
        ((hm1.prodMap hm2).comp hmp.measurable), ← Measure.map_map (hm1.prodMap hm2) hmp.measurable,
      hmp.map_eq, ← Measure.map_prod_map _ _ hm1 hm2, ← Measure.map_map hm1
        (measurable_piSphereProd n), ih, circleConvPow_succ]; rfl

private lemma diag_mulCirclePiEquiv (σ : Measure (Metric.sphere (0 : ℂ) 1))
    (n : ℕ) (f : Lp ℂ 2 (Measure.pi fun _ : Fin n ↦ σ)) :
    (unitaryEquivSpectralPVM (mulCirclePiEquiv σ n)).diag f = ((Measure.pi fun _ : Fin n ↦ σ)
      |>.withDensity fun z ↦ ENNReal.ofReal (‖f z‖ ^ 2)).map (piSphereProd n) := by
  let μ := Measure.pi fun _ : Fin n ↦ σ
  let ρ := μ.withDensity fun z ↦ ENNReal.ofReal (‖f z‖ ^ 2)
  have hρ_fin : IsFiniteMeasure ρ := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact (lintegral_congr fun z ↦ by rw [← ofReal_norm, Real.norm_of_nonneg (sq_nonneg _)])
      |>.trans_lt (Lp.memLp f).norm.integrable_sq.2⟩
  refine measure_sphere_ext_of_integral_zpow_eq fun k ↦ ?_
  rw [← inner_unitaryEquivZPow_right, L2.inner_def, show (∫ z : Fin n → Metric.sphere (0 : ℂ) 1,
      ⟪f z, (unitaryEquivZPow (mulCirclePiEquiv σ n) k f) z⟫_ℂ ∂μ) = ∫ z, (∏ i : Fin n,
      (z i : ℂ)) ^ k * ((‖f z‖ ^ 2 : ℝ) : ℂ) ∂μ from integral_congr_ae (by
    filter_upwards [coeFn_mulCirclePiEquiv_zpow σ n k f] with z hz
    rw [hz, RCLike.inner_apply', mul_left_comm, mul_comm (starRingEnd ℂ (f z)),
      Complex.mul_conj']; norm_cast)]
  change _ = ∫ z : Metric.sphere (0 : ℂ) 1, circleZPowCMap k z ∂(ρ.map (piSphereProd n))
  rw [integral_map (measurable_piSphereProd n).aemeasurable
    (circleZPowCMap k).continuous.aestronglyMeasurable, eq_comm]
  have hm : AEMeasurable (fun z ↦ ENNReal.ofReal (‖f z‖ ^ 2)) μ :=
    ((Lp.aestronglyMeasurable f).norm.pow 2).aemeasurable.ennreal_ofReal
  change ∫ z, (circleZPowCMap k) (piSphereProd n z) ∂(μ.withDensity fun z ↦
    ENNReal.ofReal (‖f z‖ ^ 2)) = _
  rw [integral_withDensity_eq_integral_toReal_smul₀ hm (Eventually.of_forall fun _ ↦
    ENNReal.ofReal_lt_top) (fun z ↦ (circleZPowCMap k) (piSphereProd n z))]
  exact integral_congr_ae (Eventually.of_forall fun z ↦ by
    simp only [circleZPowCMap, ContinuousMap.coe_mk, piSphereProd,
      ENNReal.toReal_ofReal (sq_nonneg _), Complex.real_smul]; ring)

private lemma diag_mulCirclePiEquiv_ac (σ : Measure (Metric.sphere (0 : ℂ) 1)) [IsFiniteMeasure σ]
    (n : ℕ) (f : Lp ℂ 2 (Measure.pi fun _ : Fin n ↦ σ)) :
    (unitaryEquivSpectralPVM (mulCirclePiEquiv σ n)).diag f ≪ circleConvPow σ n := by
  rw [diag_mulCirclePiEquiv, ← map_piSphereProd σ n]
  exact (withDensity_absolutelyContinuous _ _).map (measurable_piSphereProd n)

section CompleteSpaceSpectral
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma unitaryEquivZPow_comm_of_comm {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] (U : H ≃ₗᵢ[ℂ] H) (V : K ≃ₗᵢ[ℂ] K) (f : H → K)
    (hfU : ∀ x, f (U x) = V (f x)) (hfUs : ∀ x, f (U.symm x) = V.symm (f x)) (k : ℤ) (x : H) :
    f (unitaryEquivZPow U k x) = unitaryEquivZPow V k (f x) := by
  rcases Int.eq_nat_or_neg k with ⟨m, rfl | rfl⟩
  · rw [unitaryEquivZPow_natCast, unitaryEquivZPow_natCast]
    induction m with | zero => rfl | succ m ih => simp only [Function.iterate_succ_apply', hfU, ih]
  · rw [unitaryEquivZPow_neg_natCast, unitaryEquivZPow_neg_natCast]
    induction m with | zero => rfl | succ m ih => simp only [Function.iterate_succ_apply', hfUs, ih]

/-- Integer powers of `TensorPow.unitaryPow U n` act on `TensorPow.purePow n ξ` by applying
`unitaryEquivZPow U k` to `ξ`. -/
theorem unitaryEquivZPow_tensorPow_purePow (U : H ≃ₗᵢ[ℂ] H) (k : ℤ) (n : ℕ) (ξ : H) :
    unitaryEquivZPow (PaperLib.SymmetricFock.TensorPow.unitaryPow U n) k
        (SymmetricFock.TensorPow.purePow n ξ) =
      SymmetricFock.TensorPow.purePow n (unitaryEquivZPow U k ξ) :=
  (unitaryEquivZPow_comm_of_comm U _ (SymmetricFock.TensorPow.purePow n)
    (fun x ↦ (PaperLib.SymmetricFock.TensorPow.unitaryPow_purePow U n x).symm) (fun x ↦ by
      rw [PaperLib.SymmetricFock.TensorPow.unitaryPow_symm,
        PaperLib.SymmetricFock.TensorPow.unitaryPow_purePow]) k ξ).symm

/-- Integer powers of `SymmetricFock.symEquiv n U` act on `symPow n ξ` by applying
`unitaryEquivZPow U k` to `ξ`. -/
theorem unitaryEquivZPow_symSectorUnitary_symPow (U : H ≃ₗᵢ[ℂ] H) (k : ℤ) (n : ℕ) (ξ : H) :
    unitaryEquivZPow (_root_.SymmetricFock.symEquiv n U) k (SymmetricFock.symPow n ξ) =
      SymmetricFock.symPow n (unitaryEquivZPow U k ξ) :=
  (unitaryEquivZPow_comm_of_comm U _ (SymmetricFock.symPow n) (fun x ↦
    (_root_.SymmetricFock.symEquiv_symPow n U x).symm) (fun x ↦ by
    rw [_root_.SymmetricFock.symEquiv_symm, _root_.SymmetricFock.symEquiv_symPow]) k ξ).symm

/-- **Diagonal spectral measure of tensor powers**: the diagonal spectral measure of
`TensorPow.unitaryPow U n` at `TensorPow.purePow n ξ` equals
`circleConvPow ((unitaryEquivSpectralPVM U).diag ξ) n`. -/
theorem diag_tensorPow_purePow (U : H ≃ₗᵢ[ℂ] H) (n : ℕ) (ξ : H) : (unitaryEquivSpectralPVM
      (PaperLib.SymmetricFock.TensorPow.unitaryPow U n)).diag
      (SymmetricFock.TensorPow.purePow n ξ) =
    circleConvPow ((unitaryEquivSpectralPVM U).diag ξ) n :=
  measure_sphere_ext_of_integral_zpow_eq fun k ↦ by
    rw [← inner_unitaryEquivZPow_right, unitaryEquivZPow_tensorPow_purePow,
      SymmetricFock.TensorPow.inner_purePow, inner_unitaryEquivZPow_right,
      integral_zpow_circleConvPow]

omit [CompleteSpace H] in
/-- The diagonal spectral measure of `SymmetricFock.symEquiv n U` at any `ψ : SymSector H n`
agrees with the diagonal spectral measure of `TensorPow.unitaryPow U n` at
`(ψ : TensorPow H n)`. -/
theorem diag_symSectorUnitary (U : H ≃ₗᵢ[ℂ] H) (n : ℕ) (ψ : SymmetricFock.SymSector H n) :
    (unitaryEquivSpectralPVM (_root_.SymmetricFock.symEquiv n U)).diag ψ =
      (unitaryEquivSpectralPVM (PaperLib.SymmetricFock.TensorPow.unitaryPow U n)).diag
        (ψ : SymmetricFock.TensorPow H n) := measure_sphere_ext_of_integral_zpow_eq fun k ↦ by
  rw [← inner_unitaryEquivZPow_right, ← inner_unitaryEquivZPow_right]
  exact congrArg (⟪(ψ : SymmetricFock.TensorPow H n), ·⟫_ℂ) (unitaryEquivZPow_comm_of_comm _ _
    Subtype.val (PaperLib.SymmetricFock.coe_symEquiv n U) (fun x ↦ by
      rw [_root_.SymmetricFock.symEquiv_symm,
        PaperLib.SymmetricFock.TensorPow.unitaryPow_symm]
      exact PaperLib.SymmetricFock.coe_symEquiv n U.symm x) k ψ)

/-- **Diagonal spectral measure of symmetric powers**: the diagonal spectral measure of
`SymmetricFock.symEquiv n U` at `symPow n ξ` equals
`circleConvPow ((unitaryEquivSpectralPVM U).diag ξ) n`. -/
theorem diag_symSectorUnitary_symPow (U : H ≃ₗᵢ[ℂ] H) (n : ℕ) (ξ : H) :
    (unitaryEquivSpectralPVM (_root_.SymmetricFock.symEquiv n U)).diag
      (SymmetricFock.symPow n ξ) = circleConvPow ((unitaryEquivSpectralPVM U).diag ξ) n := by
  rw [diag_symSectorUnitary, SymmetricFock.coe_symPow, diag_tensorPow_purePow]

private noncomputable def cyclicCircleModel (U : H ≃ₗᵢ[ℂ] H) {ξ : H}
    (hξ : (unitaryEquivSpectralPVM U).IsCyclicVector ξ) :
    H ≃ₗᵢ[ℂ] Lp ℂ 2 ((unitaryEquivSpectralPVM U).diag ξ) := let P := unitaryEquivSpectralPVM U
  (LinearIsometryEquiv.ofSurjective (cyclicIsometry P ξ) fun w ↦ by
    change w ∈ LinearMap.range (cyclicIsometry P ξ).toLinearMap
    rw [range_cyclicIsometry P ξ, (isCyclicVector_iff_cyclicSubspace_eq_top P ξ).mp hξ]
    trivial).symm

private lemma cyclicCircleModel_intertwines (U : H ≃ₗᵢ[ℂ] H) {ξ : H}
    (hξ : (unitaryEquivSpectralPVM U).IsCyclicVector ξ) (v : H) : cyclicCircleModel U hξ (U v) =
      mulCircleEquiv ((unitaryEquivSpectralPVM U).diag ξ) (cyclicCircleModel U hξ v) := by
  set P := unitaryEquivSpectralPVM U; let W := cyclicCircleModel U hξ
  refine W.symm.injective ?_
  rw [W.symm_apply_apply, show U v = (U : H →L[ℂ] H) (cyclicIsometry P ξ (W v)) from
    congrArg U (W.symm_apply_apply v).symm, ← unitaryEquivSpectralPVM_integral_id U]
  exact integral_cyclicIsometry_of_ae_eq P ξ
    (BoundedBorelFunction.ofContinuousMap ⟨Subtype.val, continuous_subtype_val⟩)
    (by filter_upwards [coeFn_mulCircleEquiv (P.diag ξ) (W v)] with z hz
        rw [BoundedBorelFunction.ofContinuousMap_apply]; exact hz)

/-- Explicit unitary equivalence between `TensorPow H n` and
`Lp ℂ 2 (Measure.pi fun _ : Fin n ↦ (unitaryEquivSpectralPVM U).diag ξ)` when `ξ` is cyclic for
`unitaryEquivSpectralPVM U`. -/
def tensorPowEquivMulCirclePi (U : H ≃ₗᵢ[ℂ] H) {ξ : H}
    (hξ : (unitaryEquivSpectralPVM U).IsCyclicVector ξ) (n : ℕ) : SymmetricFock.TensorPow H n ≃ₗᵢ[ℂ]
      Lp ℂ 2 (Measure.pi fun _ : Fin n ↦ (unitaryEquivSpectralPVM U).diag ξ) :=
  (tensorPowCongrIsometry (cyclicCircleModel U hξ) n).trans
    (tensorPowLpEquivPi ((unitaryEquivSpectralPVM U).diag ξ) n)

/-- `tensorPowEquivMulCirclePi` intertwines `TensorPow.unitaryPow U n` with
`mulCirclePiEquiv ((unitaryEquivSpectralPVM U).diag ξ) n`. -/
theorem tensorPowEquivMulCirclePi_unitaryPow (U : H ≃ₗᵢ[ℂ] H) {ξ : H}
    (hξ : (unitaryEquivSpectralPVM U).IsCyclicVector ξ) (n : ℕ)
    (ψ : SymmetricFock.TensorPow H n) : tensorPowEquivMulCirclePi U hξ n
      (PaperLib.SymmetricFock.TensorPow.unitaryPow U n ψ) = mulCirclePiEquiv
      ((unitaryEquivSpectralPVM U).diag ξ) n (tensorPowEquivMulCirclePi U hξ n ψ) := by
  simp only [tensorPowEquivMulCirclePi, LinearIsometryEquiv.trans_apply]
  rw [tensorPowCongrIsometry_intertwines (cyclicCircleModel U hξ)
    (cyclicCircleModel_intertwines U hξ), tensorPowLpEquivPi_intertwines]

/-- When `ξ` is cyclic for `U`, every diagonal spectral measure of `TensorPow.unitaryPow U n`
is absolutely continuous with respect to `circleConvPow ((unitaryEquivSpectralPVM U).diag ξ) n`.
-/
theorem diag_tensorPow_ac_of_isCyclicVector {U : H ≃ₗᵢ[ℂ] H} {ξ : H}
    (hξ : (unitaryEquivSpectralPVM U).IsCyclicVector ξ) (n : ℕ) (ψ : SymmetricFock.TensorPow H n) :
    (unitaryEquivSpectralPVM (PaperLib.SymmetricFock.TensorPow.unitaryPow U n)).diag ψ ≪
      circleConvPow ((unitaryEquivSpectralPVM U).diag ξ) n := by
  rw [← unitaryEquivSpectralPVM_diag_of_intertwines (tensorPowEquivMulCirclePi U hξ n)
    (tensorPowEquivMulCirclePi_unitaryPow U hξ n)]; exact diag_mulCirclePiEquiv_ac _ n _

/-- When `ξ` is cyclic for `U`, every diagonal spectral measure of `SymmetricFock.symEquiv n U` is
absolutely continuous with respect to `circleConvPow ((unitaryEquivSpectralPVM U).diag ξ) n`. -/
theorem diag_symSectorUnitary_ac_of_isCyclicVector {U : H ≃ₗᵢ[ℂ] H} {ξ : H}
    (hξ : (unitaryEquivSpectralPVM U).IsCyclicVector ξ) (n : ℕ) (ψ : SymmetricFock.SymSector H n) :
    (unitaryEquivSpectralPVM (_root_.SymmetricFock.symEquiv n U)).diag ψ ≪
      circleConvPow ((unitaryEquivSpectralPVM U).diag ξ) n :=
  (diag_symSectorUnitary U n ψ).symm ▸ diag_tensorPow_ac_of_isCyclicVector hξ n ψ.1

/-- **Lebesgue spectrum criterion for symmetric tensor powers**: if `ξ` is cyclic for
`unitaryEquivSpectralPVM U` and `circleConvPow ((unitaryEquivSpectralPVM U).diag ξ) n` is
mutually absolutely continuous with `TauCeti.Probability.uniformSphereMeasure ℂ`, then
`SymmetricFock.symEquiv n U` has Lebesgue unitary spectrum. -/
theorem hasLebesgueUnitarySpectrum_symSectorUnitary_of_circleConvPow_equiv {U : H ≃ₗᵢ[ℂ] H}
    {ξ : H} (hξ : (unitaryEquivSpectralPVM U).IsCyclicVector ξ) (n : ℕ)
    (h1 : circleConvPow ((unitaryEquivSpectralPVM U).diag ξ) n ≪
      TauCeti.Probability.uniformSphereMeasure ℂ)
    (h2 : TauCeti.Probability.uniformSphereMeasure ℂ ≪
      circleConvPow ((unitaryEquivSpectralPVM U).diag ξ) n) :
    HasLebesgueUnitarySpectrum (_root_.SymmetricFock.symEquiv n U) :=
  (hasLebesgueUnitarySpectrum_iff _).mpr ⟨fun ψ ↦
    (diag_symSectorUnitary_ac_of_isCyclicVector hξ n ψ).trans h1,
    SymmetricFock.symPow n ξ, (diag_symSectorUnitary_symPow U n ξ).symm ▸ h2⟩

/-- **Sequential Fourier `L²` criterion for symmetric tensor powers**: if `ξ` is cyclic for `U`
and `circleConvPow ((unitaryEquivSpectralPVM U).diag ξ) n` is mutually absolutely continuous with
probability measures `ν J` whose nonzero Fourier moments tend to `0` in `ℓ²`, then
`SymmetricFock.symEquiv n U` has Lebesgue unitary spectrum. -/
theorem hasLebesgueUnitarySpectrum_symSectorUnitary_of_tendsto_fourier_sq {U : H ≃ₗᵢ[ℂ] H} {ξ : H}
    (hξ : (unitaryEquivSpectralPVM U).IsCyclicVector ξ) (n : ℕ)
    {ν : ℕ → Measure (Metric.sphere (0 : ℂ) 1)} [∀ J, IsFiniteMeasure (ν J)]
    (hmut : ∀ J, circleConvPow ((unitaryEquivSpectralPVM U).diag ξ) n ≪ ν J ∧
      ν J ≪ circleConvPow ((unitaryEquivSpectralPVM U).diag ξ) n) (hprob : ∀ J, ν J Set.univ = 1)
    (hsum : ∀ᶠ J in Filter.atTop,
      Summable fun k : ℤ ↦ ‖∫ z : Metric.sphere (0 : ℂ) 1, (z : ℂ) ^ k ∂(ν J)‖ ^ 2)
    (htend : Filter.Tendsto (fun J ↦ ∑' k : {k : ℤ // k ≠ 0},
        ‖∫ z : Metric.sphere (0 : ℂ) 1, (z : ℂ) ^ k.1 ∂(ν J)‖ ^ 2) Filter.atTop (𝓝 0)) :
    HasLebesgueUnitarySpectrum (_root_.SymmetricFock.symEquiv n U) :=
  let ⟨h1, h2⟩ := equiv_uniformSphereMeasure_of_tendsto_fourier_sq hmut hprob hsum htend
  hasLebesgueUnitarySpectrum_symSectorUnitary_of_circleConvPow_equiv hξ n h1 h2

end CompleteSpaceSpectral

end TensorSpectralMeasures

end MeasureTheory

/-! ### 3. Polarized Symmetric Tensors (`SymmetricFock.symPolarized`) -/

namespace SymmetricFock

open PaperLib.SymmetricFock

section SymPolarized

private lemma sum_neg_one_pow_card_sub_eq_ite {ι R : Type*} [DecidableEq ι] [CommRing R]
    (s : Finset ι) : ∑ t ∈ s.powerset, (-1 : R) ^ (s.card - t.card) = if s = ∅ then 1 else 0 := by
  by_cases hs : s = ∅
  · subst hs; simp
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hs]
    obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hs
    rw [← Finset.prod_eq_zero (f := fun _ : ι ↦ (1 : R) + (-1 : R)) hx (by ring), Finset.prod_add]
    exact Finset.sum_congr rfl fun t ht ↦ by rw [Finset.prod_const_one, one_mul, Finset.prod_const,
      Finset.card_sdiff_of_subset (Finset.mem_powerset.mp ht)]

private lemma sum_neg_one_pow_mul_prod_sum_eq_sum_perm {n : ℕ} {R : Type*} [CommRing R]
    (M : Fin n → Fin n → R) :
    ∑ S : Finset (Fin n), (-1 : R) ^ (n - S.card) * ∏ i : Fin n, ∑ j ∈ S, M i j =
      ∑ σ : Equiv.Perm (Fin n), ∏ i : Fin n, M i (σ i) := by
  classical
  have hexp (S : Finset (Fin n)) : (-1 : R) ^ (n - S.card) * ∏ i : Fin n, ∑ j ∈ S, M i j =
      ∑ f : Fin n → Fin n, (if Finset.image f Finset.univ ⊆ S then (-1 : R) ^ (n - S.card)
        else 0) * ∏ i : Fin n, M i (f i) := by
    rw [← Finset.sum_prod_piFinset, Finset.mul_sum]; simp_rw [ite_mul, zero_mul]
    rw [← Finset.sum_filter, show Finset.univ.filter (fun f : Fin n → Fin n ↦
        Finset.image f Finset.univ ⊆ S) = Fintype.piFinset fun _ : Fin n ↦ S from by
      ext f; simp [Fintype.mem_piFinset, Finset.image_subset_iff]]
  simp_rw [hexp]; rw [Finset.sum_comm]
  have hinner (f : Fin n → Fin n) : (∑ S : Finset (Fin n),
      (if Finset.image f Finset.univ ⊆ S then (-1 : R) ^ (n - S.card) else 0) *
        ∏ i : Fin n, M i (f i)) = if Function.Bijective f then ∏ i : Fin n, M i (f i) else 0 := by
    rw [← Finset.sum_mul]; set T := Finset.image f Finset.univ
    have hsum : (∑ S : Finset (Fin n), if T ⊆ S then (-1 : R) ^ (n - S.card) else 0) =
        ∑ U ∈ Tᶜ.powerset, (-1 : R) ^ (Tᶜ.card - U.card) := by
      rw [← Finset.sum_filter]; refine Finset.sum_bij (fun S _ ↦ S \ T) (fun _ _ ↦
          Finset.mem_powerset.mpr (Finset.subset_compl_iff_disjoint_left.mpr
            disjoint_sdiff_self_right))
        (fun _ h₁ _ h₂ heq ↦ by rw [← Finset.union_sdiff_of_subset (Finset.mem_filter.mp h₁).2,
          ← Finset.union_sdiff_of_subset (Finset.mem_filter.mp h₂).2, heq])
        (fun U hU ↦ ⟨T ∪ U, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.subset_union_left⟩,
          Finset.union_sdiff_cancel_left (Finset.subset_compl_iff_disjoint_left.mp
            (Finset.mem_powerset.mp hU))⟩)
        fun S hS ↦ by
          have := Finset.card_add_card_compl T
          have := Finset.card_sdiff_add_card_eq_card (Finset.mem_filter.mp hS).2
          simp only [Fintype.card_fin] at *; congr 1; omega
    have hbij : Tᶜ = ∅ ↔ Function.Bijective f := by
      simp only [Finset.compl_eq_empty_iff, Finset.eq_univ_iff_forall, T, Finset.mem_image,
        Finset.mem_univ, true_and]
      exact ((Fintype.bijective_iff_surjective_and_card f).trans (and_iff_left rfl)).symm
    rw [hsum, sum_neg_one_pow_card_sub_eq_ite]; simp only [hbij]; split_ifs <;> simp
  simp_rw [hinner, ← Finset.sum_filter]
  exact Finset.sum_bij (fun f hf ↦ Equiv.ofBijective f (Finset.mem_filter.mp hf).2)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ heq ↦ funext fun x ↦
      congrArg (fun σ : Equiv.Perm (Fin n) ↦ σ x) heq) (fun σ _ ↦ ⟨σ, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, σ.bijective⟩, Equiv.ofBijective_coe⟩) fun _ _ ↦ rfl

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- **Polarized symmetric $n$-particle tensor**:
$\sum_{S \subseteq \{0,\dots,n-1\}} (-1)^{n - |S|} \left(\sum_{i \in S} v_i\right)^{\otimes n}$.
-/
def symPolarized {n : ℕ} (v : Fin n → H) : SymSector H n :=
  ∑ S : Finset (Fin n), ((-1 : ℂ) ^ (n - S.card)) • symPow n (∑ i ∈ S, v i)

/-- Definitional unfolding of `SymmetricFock.symPolarized`. -/
lemma symPolarized_def {n : ℕ} (v : Fin n → H) : symPolarized v =
    ∑ S : Finset (Fin n), ((-1 : ℂ) ^ (n - S.card)) • symPow n (∑ i ∈ S, v i) := by rfl

/-- Inner product of `symPolarized v` with a pure symmetric tensor `symPow n w`:
`⟪symPolarized v, symPow n w⟫_ℂ = n! * ∏ i, ⟪v i, w⟫_ℂ`. -/
theorem inner_symPolarized_symPow {n : ℕ} (v : Fin n → H) (w : H) :
    ⟪symPolarized v, symPow n w⟫_ℂ = (n.factorial : ℂ) * ∏ i : Fin n, ⟪v i, w⟫_ℂ := by
  rw [symPolarized_def, sum_inner]
  simp_rw [show ∀ S : Finset (Fin n),
      ⟪((-1 : ℂ) ^ (n - S.card)) • symPow n (∑ i ∈ S, v i), symPow n w⟫_ℂ =
        (-1 : ℂ) ^ (n - S.card) * ∏ _i : Fin n, ∑ j ∈ S, ⟪v j, w⟫_ℂ from fun S ↦ by
    rw [inner_smul_left, map_pow, map_neg, map_one, inner_symPow, sum_inner, Finset.prod_const,
      Finset.card_fin]]
  rw [sum_neg_one_pow_mul_prod_sum_eq_sum_perm]
  simp_rw [fun σ : Equiv.Perm (Fin n) ↦ Equiv.prod_comp σ fun i ↦ ⟪v i, w⟫_ℂ,
    Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]

/-- Permanent inner-product formula for polarized symmetric tensors:
`⟪symPolarized u, symPolarized v⟫_ℂ = n! * ∑ σ : Equiv.Perm (Fin n), ∏ i, ⟪u i, v (σ i)⟫_ℂ`. -/
theorem inner_symPolarized {n : ℕ} (u v : Fin n → H) : ⟪symPolarized u, symPolarized v⟫_ℂ =
    (n.factorial : ℂ) * ∑ σ : Equiv.Perm (Fin n), ∏ i : Fin n, ⟪u i, v (σ i)⟫_ℂ := by
  conv_lhs => rw [symPolarized_def v]
  rw [inner_sum]; simp_rw [inner_smul_right, inner_symPolarized_symPow, inner_sum,
    mul_left_comm _ (n.factorial : ℂ)]
  rw [← Finset.mul_sum, sum_neg_one_pow_mul_prod_sum_eq_sum_perm]

/-- Equivariance of `symPolarized` under `SymmetricFock.symEquiv n U`. -/
@[simp] theorem symSectorUnitary_symPolarized (U : H ≃ₗᵢ[ℂ] H) {n : ℕ} (v : Fin n → H) :
    _root_.SymmetricFock.symEquiv n U (symPolarized v) = symPolarized (fun i ↦ U (v i)) := by
  simp only [symPolarized_def, map_sum, map_smul, _root_.SymmetricFock.symEquiv_symPow]

private lemma prod_inner_update_erase {n : ℕ} (v : Fin n → H) (i : Fin n) (w z : H) :
    ∏ j ∈ Finset.univ.erase i, ⟪Function.update v i z j, w⟫_ℂ =
      ∏ j ∈ Finset.univ.erase i, ⟪v j, w⟫_ℂ :=
  Finset.prod_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

/-- Slotwise additivity of `symPolarized`. -/
theorem symPolarized_add {n : ℕ} (v : Fin n → H) (i : Fin n) (x y : H) :
    symPolarized (Function.update v i (x + y)) =
      symPolarized (Function.update v i x) + symPolarized (Function.update v i y) :=
  eq_of_inner_symPow_right fun w ↦ by
    simp only [inner_add_left, inner_symPolarized_symPow, ← Finset.mul_prod_erase _ _
      (Finset.mem_univ i), Function.update_self, prod_inner_update_erase]; ring

/-- Slotwise complex homogeneity of `symPolarized`. -/
theorem symPolarized_smul {n : ℕ} (v : Fin n → H) (i : Fin n) (c : ℂ) (x : H) :
    symPolarized (Function.update v i (c • x)) = c • symPolarized (Function.update v i x) :=
  eq_of_inner_symPow_right fun w ↦ by
    simp only [inner_smul_left, inner_symPolarized_symPow, ← Finset.mul_prod_erase _ _
      (Finset.mem_univ i), Function.update_self, prod_inner_update_erase]; ring

/-- Permutation invariance of `symPolarized`. -/
theorem symPolarized_perm {n : ℕ} (v : Fin n → H) (σ : Equiv.Perm (Fin n)) :
    symPolarized (v ∘ σ) = symPolarized v := eq_of_inner_symPow_right fun w ↦ by
  rw [inner_symPolarized_symPow, inner_symPolarized_symPow]
  congr 1; exact Equiv.prod_comp σ fun i ↦ ⟪v i, w⟫_ℂ

private lemma continuous_purePow (n : ℕ) : Continuous (TensorPow.purePow (H := H) n) := by
  induction n with
  | zero => rw [show TensorPow.purePow (H := H) 0 = fun _ ↦ TensorPow.zeroEquiv.symm 1 from
      funext TensorPow.purePow_zero]; exact continuous_const
  | succ n ih =>
    exact (TensorPow.succIncl n).continuous.comp
      ((TensorProduct.mkL ℂ H (TensorPow H n)).continuous₂.comp (continuous_id.prodMk ih))

/-- Continuity of `symPolarized` in each individual vector slot. -/
theorem continuous_symPolarized_update {n : ℕ} (v : Fin n → H) (i : Fin n) :
    Continuous fun x : H ↦ symPolarized (Function.update v i x) := by
  classical
  simp_rw [symPolarized_def, symPow_def]
  refine continuous_finsetSum Finset.univ fun S _ ↦ Continuous.const_smul
    (c := (-1 : ℂ) ^ (n - S.card)) <| Continuous.subtype_mk ((continuous_purePow (H := H) n).comp
      (continuous_finsetSum S fun j _ ↦ ?_)) _
  by_cases hj : j = i
  · subst hj; simpa only [Function.update_self] using continuous_id'
  · simp [Function.update_of_ne hj, continuous_const]

/-- Diagonal evaluation of `symPolarized` recovers `n! • symPow n w`. -/
@[simp] theorem symPolarized_const (n : ℕ) (w : H) : symPolarized (fun _ : Fin n ↦ w) =
    (n.factorial : ℂ) • symPow n w := eq_of_inner_symPow_right fun u ↦ by
  rw [inner_symPolarized_symPow, inner_smul_left, inner_symPow, Finset.prod_const, Finset.card_fin,
    Complex.conj_natCast]

omit [NormedAddCommGroup H] [InnerProductSpace ℂ H] in
private lemma forall_update_notMem_insert {n : ℕ} (v : Fin n → H) {j : Fin n} {T : Finset (Fin n)}
    {P : H → Prop} (hv : ∀ i ∉ insert j T, P (v i)) {x : H} (hx : P x) :
    ∀ i ∉ T, P (Function.update v j x i) := fun i hi ↦ by
  by_cases hij : i = j
  · subst hij; rw [Function.update_self]; exact hx
  · rw [Function.update_of_ne hij]; exact hv i fun h ↦ (Finset.mem_insert.mp h).elim hij hi

/-- **Totality of polarized symmetric tensors**: if `span ℂ S` is dense in `H`, then the linear
span of `{symPolarized v | ∀ i, v i ∈ S}` is dense in `SymSector H n`. -/
theorem dense_span_symPolarized_of_dense_span (n : ℕ) (S : Set H)
    (hS : Dense (Submodule.span ℂ S : Set H)) :
    Dense (Submodule.span ℂ {ψ : SymSector H n |
      ∃ v : Fin n → H, (∀ i, v i ∈ S) ∧ symPolarized v = ψ} : Set (SymSector H n)) := by
  classical
  let M : Submodule ℂ (SymSector H n) := Submodule.span ℂ
    {ψ : SymSector H n | ∃ v : Fin n → H, (∀ i, v i ∈ S) ∧ symPolarized v = ψ}
  let K : Submodule ℂ (SymSector H n) := M.topologicalClosure
  have hspan_mem (T : Finset (Fin n)) (v : Fin n → H) (hv_out : ∀ i ∉ T, v i ∈ S)
      (hv_in : ∀ i ∈ T, v i ∈ Submodule.span ℂ S) : symPolarized v ∈ M := by
    induction T using Finset.induction generalizing v with
    | empty => exact Submodule.subset_span ⟨v, fun i ↦ hv_out i (Finset.notMem_empty i), rfl⟩
    | @insert j T hjT ih =>
      rw [← Function.update_eq_self j v]
      exact Submodule.span_induction (p := fun z _ ↦ symPolarized (Function.update v j z) ∈ M)
        (fun x hx ↦ ih _ (forall_update_notMem_insert v hv_out hx) fun i hi ↦ by
          rw [Function.update_of_ne (by rintro rfl; exact hjT hi)]
          exact hv_in i (Finset.mem_insert_of_mem hi))
        (by rw [show symPolarized (Function.update v j 0) = 0 by
            simpa using symPolarized_smul v j (0 : ℂ) 0]; exact M.zero_mem)
        (fun _ _ _ _ x y ↦ by rw [symPolarized_add]; exact M.add_mem x y)
        (fun c _ _ x ↦ by rw [symPolarized_smul]; exact M.smul_mem c x)
        (hv_in j (Finset.mem_insert_self j T))
  have hall_mem (T : Finset (Fin n)) (v : Fin n → H)
      (hv_out : ∀ i ∉ T, v i ∈ Submodule.span ℂ S) : symPolarized v ∈ K := by
    induction T using Finset.induction generalizing v with
    | empty => exact M.le_topologicalClosure (hspan_mem Finset.univ v
        (fun i h ↦ absurd (Finset.mem_univ i) h) fun i _ ↦ hv_out i (Finset.notMem_empty i))
    | @insert j T _ ih =>
      rw [← Function.update_eq_self j v]
      exact Set.mem_preimage.mp <| closure_minimal (fun x hx ↦ ih _
          (forall_update_notMem_insert v hv_out hx))
        ((Submodule.isClosed_topologicalClosure M).preimage (continuous_symPolarized_update v j))
        (hS (v j))
  refine Submodule.dense_iff_topologicalClosure_eq_top.mpr <| eq_top_iff.mpr ?_
  rw [← topologicalClosure_span_range_symPow (H := H) n]
  refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr fun _ ⟨w, hw⟩ ↦ ?_)
    (Submodule.isClosed_topologicalClosure M)
  have hmem := hall_mem Finset.univ (fun _ ↦ w) fun i h ↦ absurd (Finset.mem_univ i) h
  rw [symPolarized_const] at hmem; rw [← hw]
  have hsmul := K.smul_mem (n.factorial : ℂ)⁻¹ hmem
  rwa [smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr n.factorial_ne_zero), one_smul] at hsmul

end SymPolarized

end SymmetricFock

/-! ### 4. Tensor-Square Decomposition for Simple Continuous Spectrum and Witnesses -/

namespace MeasureTheory

section TensorSquareDecomposition

section TensorPowTwo
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private def tensorPowOneEquivCompletion :
    SymmetricFock.TensorPow H 1 ≃ₗᵢ[ℂ] UniformSpace.Completion H :=
  (PaperLib.SymmetricFock.TensorPow.succCompletionEquiv 0).symm.trans
    ((PaperLib.SymmetricFock.completionTensorCongr (.refl ℂ H)
      SymmetricFock.TensorPow.zeroEquiv).trans (HilbertTensor.ridCompletionIsometry ℂ H))

private lemma tensorPowOneEquivCompletion_coe (x : H) :
    tensorPowOneEquivCompletion (SymmetricFock.TensorPow.succIncl 0
      (x ⊗ₜ[ℂ] SymmetricFock.TensorPow.zeroEquiv.symm 1)) = (x : UniformSpace.Completion H) := by
  simp only [tensorPowOneEquivCompletion, LinearIsometryEquiv.trans_apply]
  rw [← PaperLib.SymmetricFock.TensorPow.succCompletionEquiv_coe 0,
    LinearIsometryEquiv.symm_apply_apply, PaperLib.SymmetricFock.completionTensorCongr_coe,
    TensorProduct.congrIsometry_apply, TensorProduct.congr_tmul, ← HilbertTensor.tmul_def]
  change (HilbertTensor.ridCompletionIsometry ℂ H) (HilbertTensor.tmul ℂ x
    (SymmetricFock.TensorPow.zeroEquiv (SymmetricFock.TensorPow.zeroEquiv.symm 1))) = _
  rw [LinearIsometryEquiv.apply_symm_apply]
  exact (HilbertTensor.ridCompletionIsometry_tmul x 1).trans (one_smul _ _)

private def hilbertTensorRightComplMap :
    H ⊗[ℂ] H →ₗᵢ[ℂ] HilbertTensor ℂ H (UniformSpace.Completion H) :=
  UniformSpace.Completion.toComplₗᵢ.comp
    (TensorProduct.mapIsometry (.id : H →ₗᵢ[ℂ] H) UniformSpace.Completion.toComplₗᵢ)

private def hilbertTensorRightCompletionEquiv :
    HilbertTensor ℂ H (UniformSpace.Completion H) ≃ₗᵢ[ℂ] HilbertTensor ℂ H H :=
  (LinearEquiv.refl ℂ (H ⊗[ℂ] H)).extendOfIsometry
    (hilbertTensorRightComplMap (H := H)).toLinearMap
    UniformSpace.Completion.toComplₗᵢ.toLinearMap
    (HilbertTensor.denseRange_mapIsometry denseRange_id UniformSpace.Completion.denseRange_coe)
    UniformSpace.Completion.denseRange_coe fun t ↦ by
      change ‖UniformSpace.Completion.toComplₗᵢ t‖ = ‖hilbertTensorRightComplMap (H := H) t‖
      rw [UniformSpace.Completion.toComplₗᵢ.norm_map,
        (hilbertTensorRightComplMap (H := H)).norm_map]

private lemma hilbertTensorRightCompletionEquiv_tmul (x y : H) :
    hilbertTensorRightCompletionEquiv (HilbertTensor.tmul ℂ x (y : UniformSpace.Completion H)) =
      HilbertTensor.tmul ℂ x y := by
  rw [HilbertTensor.tmul_def, HilbertTensor.tmul_def, show (x ⊗ₜ[ℂ]
      (y : UniformSpace.Completion H)) = TensorProduct.mapIsometry (.id : H →ₗᵢ[ℂ] H)
      UniformSpace.Completion.toComplₗᵢ (x ⊗ₜ[ℂ] y) by
    simp [TensorProduct.mapIsometry_apply, TensorProduct.map_tmul]]
  exact LinearEquiv.extendOfIsometry_eq (LinearEquiv.refl ℂ (H ⊗[ℂ] H)) _ _ _ _ (fun t ↦ by
    change ‖UniformSpace.Completion.toComplₗᵢ t‖ = ‖hilbertTensorRightComplMap (H := H) t‖
    rw [UniformSpace.Completion.toComplₗᵢ.norm_map,
      (hilbertTensorRightComplMap (H := H)).norm_map]) _

/-- Canonical unitary identification of `SymmetricFock.TensorPow H 2` with the completed
Hilbert tensor product `HilbertTensor ℂ H H`. -/
def tensorPowTwoEquivHilbertTensor : SymmetricFock.TensorPow H 2 ≃ₗᵢ[ℂ] HilbertTensor ℂ H H :=
  (PaperLib.SymmetricFock.TensorPow.succCompletionEquiv 1).symm.trans
    ((PaperLib.SymmetricFock.completionTensorCongr (.refl ℂ H) tensorPowOneEquivCompletion).trans
      hilbertTensorRightCompletionEquiv)

private lemma tensorPowTwoEquivHilbertTensor_succ_succ (v z : H) :
    tensorPowTwoEquivHilbertTensor (SymmetricFock.TensorPow.succIncl 1 (v ⊗ₜ[ℂ]
      SymmetricFock.TensorPow.succIncl 0 (z ⊗ₜ[ℂ] SymmetricFock.TensorPow.zeroEquiv.symm 1))) =
      HilbertTensor.tmul ℂ v z := by
  simp only [tensorPowTwoEquivHilbertTensor, LinearIsometryEquiv.trans_apply]
  rw [← PaperLib.SymmetricFock.TensorPow.succCompletionEquiv_coe 1,
    LinearIsometryEquiv.symm_apply_apply, PaperLib.SymmetricFock.completionTensorCongr_coe,
    TensorProduct.congrIsometry_apply, TensorProduct.congr_tmul, ← HilbertTensor.tmul_def]
  change hilbertTensorRightCompletionEquiv
    (HilbertTensor.tmul ℂ v (tensorPowOneEquivCompletion _)) = _
  rw [tensorPowOneEquivCompletion_coe, hilbertTensorRightCompletionEquiv_tmul]

/-- `tensorPowTwoEquivHilbertTensor` sends `TensorPow.purePow 2 x` to
`HilbertTensor.tmul ℂ x x`. -/
@[simp] theorem tensorPowTwoEquivHilbertTensor_purePow (x : H) :
    tensorPowTwoEquivHilbertTensor (SymmetricFock.TensorPow.purePow 2 x) =
      HilbertTensor.tmul ℂ x x := by
  rw [SymmetricFock.TensorPow.purePow_succ, SymmetricFock.TensorPow.purePow_succ,
    SymmetricFock.TensorPow.purePow_zero]; exact tensorPowTwoEquivHilbertTensor_succ_succ x x

/-- `tensorPowTwoEquivHilbertTensor` intertwines `TensorPow.unitaryPow U 2` with
`HilbertTensor.congrIsometry U U`. -/
theorem tensorPowTwoEquivHilbertTensor_unitaryPow (U : H ≃ₗᵢ[ℂ] H)
    (ψ : SymmetricFock.TensorPow H 2) :
    tensorPowTwoEquivHilbertTensor (PaperLib.SymmetricFock.TensorPow.unitaryPow U 2 ψ) =
      HilbertTensor.congrIsometry U U (tensorPowTwoEquivHilbertTensor ψ) := by
  let Φ₂ := tensorPowTwoEquivHilbertTensor (H := H)
  let U₂ := PaperLib.SymmetricFock.TensorPow.unitaryPow U 2
  refine (SymmetricFock.TensorPow.denseRange_succIncl 1).induction_on ψ
    (isClosed_eq (Φ₂.continuous.comp U₂.continuous)
      ((HilbertTensor.congrIsometry U U).continuous.comp Φ₂.continuous)) fun x ↦ ?_
  induction x using TensorProduct.inductionOn with
  | tmul a b =>
    have hι : Continuous fun z ↦ SymmetricFock.TensorPow.succIncl 1 (a ⊗ₜ[ℂ] z) :=
      (SymmetricFock.TensorPow.succIncl 1).continuous.comp (TensorProduct.mkL ℂ H _ a).continuous
    refine (SymmetricFock.TensorPow.denseRange_succIncl 0).induction_on b
      (isClosed_eq (Φ₂.continuous.comp (U₂.continuous.comp hι))
        ((HilbertTensor.congrIsometry U U).continuous.comp (Φ₂.continuous.comp hι))) fun y ↦ ?_
    induction y using TensorProduct.inductionOn with
    | tmul c d =>
      rw [show d = (SymmetricFock.TensorPow.zeroEquiv d) • SymmetricFock.TensorPow.zeroEquiv.symm 1
          from SymmetricFock.TensorPow.zeroEquiv.injective (by simp),
        TensorProduct.tmul_smul, map_smul, TensorProduct.tmul_smul]
      simp only [map_smul, tensorPowTwoEquivHilbertTensor_succ_succ a c,
        HilbertTensor.congrIsometry_tmul]; congr 1
      change tensorPowTwoEquivHilbertTensor (PaperLib.SymmetricFock.TensorPow.unitaryPow U 2
        (SymmetricFock.TensorPow.succIncl 1 _)) = _
      rw [PaperLib.SymmetricFock.TensorPow.unitaryPow_succ_incl, TensorProduct.congrIsometry_apply,
        TensorProduct.congr_tmul]
      change tensorPowTwoEquivHilbertTensor (SymmetricFock.TensorPow.succIncl 1
        (U a ⊗ₜ[ℂ] PaperLib.SymmetricFock.TensorPow.unitaryPow U 1 _)) = _
      rw [PaperLib.SymmetricFock.TensorPow.unitaryPow_succ_incl, TensorProduct.congrIsometry_apply,
        TensorProduct.congr_tmul]
      change tensorPowTwoEquivHilbertTensor (SymmetricFock.TensorPow.succIncl 1 (U a ⊗ₜ[ℂ]
        SymmetricFock.TensorPow.succIncl 0
          (U c ⊗ₜ[ℂ] PaperLib.SymmetricFock.TensorPow.unitaryPow U 0 _))) = _
      rw [PaperLib.SymmetricFock.TensorPow.unitaryPow_zero]
      exact tensorPowTwoEquivHilbertTensor_succ_succ (U a) (U c)
    | add _ _ h₁ h₂ => simp only [map_add, TensorProduct.tmul_add] at h₁ h₂ ⊢; rw [h₁, h₂]
  | add _ _ h₁ h₂ => simp only [map_add] at h₁ h₂ ⊢; rw [h₁, h₂]

end TensorPowTwo

private lemma sphere_prod_diagonal_null (σ : Measure (Metric.sphere (0 : ℂ) 1))
    [IsFiniteMeasure σ] (hσ : ∀ z : Metric.sphere (0 : ℂ) 1, σ {z} = 0) :
    (σ.prod σ) {p : Metric.sphere (0 : ℂ) 1 × Metric.sphere (0 : ℂ) 1 | p.1 = p.2} = 0 := by
  rw [Measure.prod_apply (isClosed_eq continuous_fst continuous_snd).measurableSet]
  simp [Set.preimage, hσ]

private def symSectorFromImageEquiv {H K : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [NormedAddCommGroup K] [InnerProductSpace ℂ K] (e : H ≃ₗᵢ[ℂ] K)
    (S : Submodule ℂ H) : S ≃ₗᵢ[ℂ] S.map e.toLinearMap where
  toFun x := ⟨e x.1, Submodule.mem_map_of_mem x.2⟩
  invFun y :=
    ⟨e.symm y.1, by rcases Submodule.mem_map.mp y.2 with ⟨x, hx, hxy⟩; simpa [← hxy] using hx⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _); map_smul' _ _ := Subtype.ext (map_smul _ _ _)
  left_inv x := Subtype.ext (e.symm_apply_apply x.1)
  right_inv y := Subtype.ext (e.apply_symm_apply y.1); norm_map' x := e.norm_map x.1

private def restrictUnitaryEquivOfMapsTo {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (U : H ≃ₗᵢ[ℂ] H) (S : Submodule ℂ H)
    (h1 : ∀ x ∈ S, U x ∈ S) (h2 : ∀ x ∈ S, U.symm x ∈ S) : S ≃ₗᵢ[ℂ] S where
  toFun x := ⟨U x.1, h1 x.1 x.2⟩; invFun x := ⟨U.symm x.1, h2 x.1 x.2⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _); map_smul' _ _ := Subtype.ext (map_smul _ _ _)
  left_inv x := Subtype.ext (U.symm_apply_apply x.1)
  right_inv x := Subtype.ext (U.apply_symm_apply x.1); norm_map' x := U.norm_map x.1

private lemma orthogonalDecomposition_intertwines {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (U : H ≃ₗᵢ[ℂ] H) (S : Submodule ℂ H)
    [CompleteSpace S] (h1 : ∀ x ∈ S, U x ∈ S) (h2 : ∀ x ∈ S, U.symm x ∈ S)
    (h3 : ∀ x ∈ Sᗮ, U x ∈ Sᗮ) (h4 : ∀ x ∈ Sᗮ, U.symm x ∈ Sᗮ) (h : H) :
    S.orthogonalDecomposition (U h) = ((restrictUnitaryEquivOfMapsTo U S h1 h2).withLpProdCongr 2
      (restrictUnitaryEquivOfMapsTo U Sᗮ h3 h4)) (S.orthogonalDecomposition h) := by
  apply S.orthogonalDecomposition.symm.injective
  rw [S.orthogonalDecomposition.symm_apply_apply, Submodule.orthogonalDecomposition_symm_apply,
    LinearIsometryEquiv.withLpProdCongr_apply, Submodule.orthogonalDecomposition_apply,
    WithLp.toLp_fst, WithLp.toLp_snd]
  change U h = U (S.orthogonalProjectionOnto h : H) + U (Sᗮ.orthogonalProjectionOnto h : H)
  rw [← map_add]; congr 1; simp

private noncomputable def tensorSquareFubini (σ : Measure (Metric.sphere (0 : ℂ) 1))
    [IsFiniteMeasure σ] : SymmetricFock.TensorPow (Lp ℂ 2 σ) 2 ≃ₗᵢ[ℂ] Lp ℂ 2 (σ.prod σ) :=
  tensorPowTwoEquivHilbertTensor.trans (HilbertTensor.fubiniIsometry ℂ σ σ)

private noncomputable def swapL2Equiv (σ : Measure (Metric.sphere (0 : ℂ) 1))
    [IsFiniteMeasure σ] : Lp ℂ 2 (σ.prod σ) ≃ₗᵢ[ℂ] Lp ℂ 2 (σ.prod σ) :=
  let hmp := Measure.measurePreserving_swap (μ := σ) (ν := σ)
  Lp.compMeasurePreservingₗᵢEquiv ℂ hmp hmp (EventuallyEq.of_eq rfl)

private def symFubiniSubmodule (σ : Measure (Metric.sphere (0 : ℂ) 1)) [IsFiniteMeasure σ] :
    Submodule ℂ (Lp ℂ 2 (σ.prod σ)) :=
  (SymmetricFock.symSubmodule (Lp ℂ 2 σ) 2).map (tensorSquareFubini σ).toLinearMap

private lemma symSubmodule_fubini_iff (σ : Measure (Metric.sphere (0 : ℂ) 1))
    [IsFiniteMeasure σ] : IsClosed (symFubiniSubmodule σ : Set (Lp ℂ 2 (σ.prod σ))) ∧
      (∀ h, h ∈ symFubiniSubmodule σ ↔ swapL2Equiv σ h = h) ∧
      (∀ h, h ∈ (symFubiniSubmodule σ)ᗮ ↔ swapL2Equiv σ h = -h) := by
  let Φ := tensorSquareFubini σ; let Spos := symFubiniSubmodule σ; let swapL2 := swapL2Equiv σ
  have hSpos_closed : IsClosed (Spos : Set (Lp ℂ 2 (σ.prod σ))) := by
    change IsClosed (Φ.toHomeomorph '' (SymmetricFock.symSubmodule (Lp ℂ 2 σ) 2 : Set _))
    rw [Φ.toHomeomorph.isClosed_image]; exact SymmetricFock.instIsClosedSymSubmodule 2
  have : CompleteSpace Spos := hSpos_closed.completeSpace_coe
  have hswap_prodMul : ∀ f g : Lp ℂ 2 σ, swapL2 (Lp.prodMul f g) = Lp.prodMul g f := fun f g ↦
    (Lp.compMeasurePreservingₗᵢEquiv_apply _ _ _ _ _).trans
      (L2.compMeasurePreserving_swap_prodMul f g)
  let Ppos : Lp ℂ 2 (σ.prod σ) →L[ℂ] Lp ℂ 2 (σ.prod σ) := ((1 / 2 : ℂ)) •
    (ContinuousLinearMap.id ℂ _ + (swapL2 : Lp ℂ 2 (σ.prod σ) →L[ℂ] Lp ℂ 2 (σ.prod σ)))
  have hp_mem : ∀ u : Lp ℂ 2 σ, Lp.prodMul u u ∈ Spos := fun u ↦ Submodule.mem_map.mpr
    ⟨SymmetricFock.TensorPow.purePow 2 u, SymmetricFock.purePow_mem_symSubmodule 2 u, by
      change HilbertTensor.fubiniIsometry ℂ σ σ (tensorPowTwoEquivHilbertTensor _) = _
      rw [tensorPowTwoEquivHilbertTensor_purePow, HilbertTensor.fubiniIsometry_tmul]⟩
  have hPpos_mem : ∀ h : Lp ℂ 2 (σ.prod σ), Ppos h ∈ Spos := fun h ↦
    closure_minimal (fun u hu ↦ Submodule.span_induction (p := fun v _ ↦ Ppos v ∈ Spos)
      (by rintro _ ⟨f, g, rfl⟩
          rw [show Ppos (Lp.prodMul f g) = (1 / 2 : ℂ) • (Lp.prodMul (f + g) (f + g) -
              Lp.prodMul f f - Lp.prodMul g g) by
            change (1 / 2 : ℂ) • (Lp.prodMul f g + swapL2 (Lp.prodMul f g)) = _
            rw [hswap_prodMul]; simp only [Lp.prodMul_add_left, Lp.prodMul_add_right]; abel_nf]
          exact Spos.smul_mem _
            (Spos.sub_mem (Spos.sub_mem (hp_mem (f + g)) (hp_mem f)) (hp_mem g)))
      (by simp) (fun _ _ _ _ x y ↦ by rw [map_add]; exact Spos.add_mem x y)
      (fun c _ _ x ↦ by rw [map_smul]; exact Spos.smul_mem c x) hu)
      (hSpos_closed.preimage Ppos.continuous) (L2.dense_span_range_prodMul h)
  have hiff : ∀ h : Lp ℂ 2 (σ.prod σ), h ∈ Spos ↔ swapL2 h = h := fun h ↦ ⟨by
    rintro ⟨ψ, hψ, rfl⟩
    rw [SymmetricFock.symSubmodule_def, Submodule.topologicalClosure_coe] at hψ
    refine closure_minimal (fun x hx ↦ Submodule.span_induction (p := fun z _ ↦ swapL2 (Φ z) = Φ z)
      (by rintro _ ⟨f, rfl⟩
          dsimp only [Φ, tensorSquareFubini, LinearIsometryEquiv.trans_apply]
          rw [tensorPowTwoEquivHilbertTensor_purePow, HilbertTensor.fubiniIsometry_tmul,
            hswap_prodMul]) (by simp) (fun _ _ _ _ a b ↦ by simp only [map_add, a, b])
      (fun c _ _ a ↦ by simp only [map_smul, a]) hx)
      (isClosed_eq (swapL2.continuous.comp Φ.continuous) Φ.continuous) hψ, fun hsw ↦ by
    rw [← show Ppos h = h by
      change (1 / 2 : ℂ) • (h + swapL2 h) = h; rw [hsw, ← two_smul ℂ h, smul_smul]; norm_num]
    exact hPpos_mem h⟩
  refine ⟨hSpos_closed, hiff, fun h ↦ ⟨fun hh ↦ ?_, fun hsw ↦ ?_⟩⟩
  · have h0 : ⟪Ppos h, h⟫_ℂ = 0 := (Submodule.mem_orthogonal Spos h).mp hh _ (hPpos_mem h)
    have h1 : ⟪Ppos h, swapL2 h⟫_ℂ = 0 := by
      simpa only [(hiff (Ppos h)).mp (hPpos_mem h), h0] using swapL2.inner_map_map (Ppos h) h
    have hhs := congrArg ((2 : ℂ) • ·) (show (1 / 2 : ℂ) • (h + swapL2 h) = 0 from
      inner_self_eq_zero.mp <| by
        change ⟪Ppos h, (1 / 2 : ℂ) • (h + swapL2 h)⟫_ℂ = 0
        rw [inner_smul_right, inner_add_right, h0, h1, add_zero, mul_zero])
    rw [smul_smul, show (2 : ℂ) * (1 / 2 : ℂ) = 1 by norm_num, one_smul, smul_zero] at hhs
    exact eq_neg_of_add_eq_zero_right hhs
  · rw [Submodule.mem_orthogonal]; intro x hx
    have heq : ⟪x, h⟫_ℂ = -⟪x, h⟫_ℂ :=
      (swapL2.inner_map_map x h).symm.trans (by rw [(hiff x).mp hx, hsw, inner_neg_right])
    exact (mul_eq_zero.mp (by linear_combination heq : (2 : ℂ) * ⟪x, h⟫_ℂ = 0)).resolve_left
      two_ne_zero

private noncomputable def mulCircleProdEquiv (σ : Measure (Metric.sphere (0 : ℂ) 1)) :
    Lp ℂ 2 (σ.prod σ) ≃ₗᵢ[ℂ] Lp ℂ 2 (σ.prod σ) :=
  mulUnitModulusEquiv (σ.prod σ) (fun p ↦ (p.1 : ℂ) * p.2)
    ((continuous_subtype_val.comp continuous_fst).measurable.mul
      (continuous_subtype_val.comp continuous_snd).measurable)
    fun p ↦ by rw [norm_mul, sphere_coe_norm p.1, sphere_coe_norm p.2, one_mul]

private lemma coeFn_mulCircleProdEquiv (σ : Measure (Metric.sphere (0 : ℂ) 1))
    (f : Lp ℂ 2 (σ.prod σ)) : ⇑(mulCircleProdEquiv σ f) =ᵐ[σ.prod σ] fun p ↦
      (p.1 : ℂ) * p.2 * f p := coeFn_mulUnitModulusEquiv _ _ _ _ f

private lemma tensorSquareFubini_intertwines (σ : Measure (Metric.sphere (0 : ℂ) 1))
    [IsFiniteMeasure σ] (ψ : SymmetricFock.TensorPow (Lp ℂ 2 σ) 2) :
    tensorSquareFubini σ
        (PaperLib.SymmetricFock.TensorPow.unitaryPow (mulCircleEquiv σ) 2 ψ) =
      mulCircleProdEquiv σ (tensorSquareFubini σ ψ) := by
  let V := mulCircleEquiv σ
  let fI := (HilbertTensor.fubiniIsometry ℂ σ σ).toLinearIsometry.toContinuousLinearMap
  have hL : fI ∘L (HilbertTensor.congrIsometry V V).toLinearIsometry.toContinuousLinearMap =
      (mulCircleProdEquiv σ).toLinearIsometry.toContinuousLinearMap ∘L fI :=
    HilbertTensor.hom_ext fun f g ↦ Lp.ext <| by
      simp only [fI, ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
        LinearIsometryEquiv.coe_toLinearIsometry, HilbertTensor.congrIsometry_tmul,
        HilbertTensor.fubiniIsometry_tmul]
      filter_upwards [Lp.coeFn_prodMul (V f) (V g), coeFn_mulCircleProdEquiv σ (Lp.prodMul f g),
        Lp.coeFn_prodMul f g, (Measure.quasiMeasurePreserving_fst (β := Metric.sphere (0 : ℂ) 1)
          (ν := σ)).tendsto_ae.eventually (coeFn_mulCircleEquiv σ f),
        (Measure.quasiMeasurePreserving_snd (α := Metric.sphere (0 : ℂ) 1)
          (μ := σ)).tendsto_ae.eventually (coeFn_mulCircleEquiv σ g)] with p h1 h2 h3 hf hg
      rw [h1, h2, h3, hf, hg]; change (p.1 : ℂ) * f p.1 * ((p.2 : ℂ) * g p.2) = _; ring
  simp only [tensorSquareFubini, LinearIsometryEquiv.trans_apply,
    tensorPowTwoEquivHilbertTensor_unitaryPow]
  exact DFunLike.congr_fun hL (tensorPowTwoEquivHilbertTensor ψ)

private lemma mulCircleProdEquiv_swap (σ : Measure (Metric.sphere (0 : ℂ) 1)) [IsFiniteMeasure σ]
    (h : Lp ℂ 2 (σ.prod σ)) :
    swapL2Equiv σ (mulCircleProdEquiv σ h) = mulCircleProdEquiv σ (swapL2Equiv σ h) := Lp.ext <| by
  let hmp := Measure.measurePreserving_swap (μ := σ) (ν := σ)
  have hsw : ∀ u : Lp ℂ 2 (σ.prod σ), ⇑(swapL2Equiv σ u) =ᵐ[σ.prod σ] ⇑u ∘ Prod.swap :=
    Lp.coeFn_compMeasurePreservingₗᵢEquiv ℂ hmp hmp (EventuallyEq.of_eq rfl)
  filter_upwards [hsw (mulCircleProdEquiv σ h), hmp.quasiMeasurePreserving.ae_eq_comp
    (coeFn_mulCircleProdEquiv σ h), coeFn_mulCircleProdEquiv σ (swapL2Equiv σ h), hsw h] with
    p h1 h2 h3 h4; rw [h1, h2, Function.comp_apply, h3, h4]; simp [Prod.swap, mul_comm]

private def sphereAntisymSign (p : Metric.sphere (0 : ℂ) 1 × Metric.sphere (0 : ℂ) 1) : ℂ :=
  if Complex.arg (p.1 : ℂ) < Complex.arg (p.2 : ℂ) then 1 else -1

private noncomputable def antisymSignEquiv (σ : Measure (Metric.sphere (0 : ℂ) 1)) :
    Lp ℂ 2 (σ.prod σ) ≃ₗᵢ[ℂ] Lp ℂ 2 (σ.prod σ) :=
  mulUnitModulusEquiv (σ.prod σ) sphereAntisymSign (Measurable.ite (measurableSet_lt
      (Complex.measurable_arg.comp (continuous_subtype_val.comp continuous_fst).measurable)
      (Complex.measurable_arg.comp (continuous_subtype_val.comp continuous_snd).measurable))
    measurable_const measurable_const) fun p ↦ by dsimp only [sphereAntisymSign]; split_ifs <;> simp

private lemma coeFn_antisymSignEquiv (σ : Measure (Metric.sphere (0 : ℂ) 1))
    (f : Lp ℂ 2 (σ.prod σ)) : ⇑(antisymSignEquiv σ f) =ᵐ[σ.prod σ] fun p ↦
      sphereAntisymSign p * f p := coeFn_mulUnitModulusEquiv _ _ _ _ f

private lemma antisymSignEquiv_invol (σ : Measure (Metric.sphere (0 : ℂ) 1))
    (h : Lp ℂ 2 (σ.prod σ)) : antisymSignEquiv σ (antisymSignEquiv σ h) = h := Lp.ext <| by
  filter_upwards [coeFn_antisymSignEquiv σ (antisymSignEquiv σ h), coeFn_antisymSignEquiv σ h] with
    p h1 h2; rw [h1, h2, ← mul_assoc]; dsimp only [sphereAntisymSign]; split_ifs <;> simp

private lemma antisymSignEquiv_comm (σ : Measure (Metric.sphere (0 : ℂ) 1))
    (h : Lp ℂ 2 (σ.prod σ)) :
    antisymSignEquiv σ (mulCircleProdEquiv σ h) = mulCircleProdEquiv σ (antisymSignEquiv σ h) :=
  Lp.ext <| by filter_upwards [coeFn_antisymSignEquiv σ (mulCircleProdEquiv σ h),
    coeFn_mulCircleProdEquiv σ h, coeFn_mulCircleProdEquiv σ (antisymSignEquiv σ h),
    coeFn_antisymSignEquiv σ h] with p h1 h2 h3 h4; rw [h1, h2, h3, h4]; ring

private lemma antisymSignEquiv_swap (σ : Measure (Metric.sphere (0 : ℂ) 1)) [IsFiniteMeasure σ]
    (hσ : ∀ z : Metric.sphere (0 : ℂ) 1, σ {z} = 0) (h : Lp ℂ 2 (σ.prod σ)) :
    swapL2Equiv σ (antisymSignEquiv σ h) = -antisymSignEquiv σ (swapL2Equiv σ h) := Lp.ext <| by
  let hmp := Measure.measurePreserving_swap (μ := σ) (ν := σ)
  have hsw : ∀ u : Lp ℂ 2 (σ.prod σ), ⇑(swapL2Equiv σ u) =ᵐ[σ.prod σ] ⇑u ∘ Prod.swap :=
    Lp.coeFn_compMeasurePreservingₗᵢEquiv ℂ hmp hmp (EventuallyEq.of_eq rfl)
  have hdiag : ∀ᵐ p ∂(σ.prod σ), p.1 ≠ p.2 :=
    ae_iff.mpr (by simpa only [ne_eq, not_not] using sphere_prod_diagonal_null σ hσ)
  have hanti : ∀ᵐ p ∂(σ.prod σ), sphereAntisymSign p.swap = -sphereAntisymSign p := by
    filter_upwards [hdiag] with p hp
    have hne : Complex.arg (p.1 : ℂ) ≠ Complex.arg (p.2 : ℂ) := fun heq ↦ hp <| Subtype.ext <| by
      simpa [sphere_coe_norm] using (Complex.arg_eq_arg_iff
        (sphere_coe_ne_zero p.1) (sphere_coe_ne_zero p.2)).mp heq
    rcases lt_or_gt_of_ne hne with h | h <;> simp [sphereAntisymSign, Prod.swap, h, not_lt.mpr h.le]
  filter_upwards [hsw (antisymSignEquiv σ h), hmp.quasiMeasurePreserving.ae_eq_comp
    (coeFn_antisymSignEquiv σ h), Lp.coeFn_neg (antisymSignEquiv σ (swapL2Equiv σ h)),
    coeFn_antisymSignEquiv σ (swapL2Equiv σ h), hsw h, hanti] with p h1 h2 h3 h4 h5 ha
  rw [h1, h2, Function.comp_apply, h3, Pi.neg_apply, h4, h5, Function.comp_apply, ha]; ring

private noncomputable def symFubiniOrthEquiv (σ : Measure (Metric.sphere (0 : ℂ) 1))
    [IsFiniteMeasure σ] (hσ : ∀ z : Metric.sphere (0 : ℂ) 1, σ {z} = 0) :
    (symFubiniSubmodule σ)ᗮ ≃ₗᵢ[ℂ] symFubiniSubmodule σ :=
  have ⟨_, hiff, horth⟩ := symSubmodule_fubini_iff σ
  { toFun := fun h ↦ ⟨antisymSignEquiv σ h.1, (hiff _).mpr <| by
      rw [antisymSignEquiv_swap σ hσ h.1, (horth h.1).mp h.2, map_neg, neg_neg]⟩,
    invFun := fun h ↦ ⟨antisymSignEquiv σ h.1, (horth _).mpr <| by
      rw [antisymSignEquiv_swap σ hσ h.1, (hiff h.1).mp h.2]⟩,
    map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _),
    map_smul' := fun _ _ ↦ Subtype.ext (map_smul _ _ _),
    left_inv := fun h ↦ Subtype.ext (antisymSignEquiv_invol σ h.1),
    right_inv := fun h ↦ Subtype.ext (antisymSignEquiv_invol σ h.1),
    norm_map' := fun h ↦ (antisymSignEquiv σ).norm_map h.1 }

private noncomputable def symFubiniPosEquiv (σ : Measure (Metric.sphere (0 : ℂ) 1))
    [IsFiniteMeasure σ] : symFubiniSubmodule σ ≃ₗᵢ[ℂ] SymmetricFock.SymSector (Lp ℂ 2 σ) 2 :=
  (symSectorFromImageEquiv (tensorSquareFubini σ) (SymmetricFock.symSubmodule (Lp ℂ 2 σ) 2)).symm

private lemma symFubiniPosEquiv_intertwines (σ : Measure (Metric.sphere (0 : ℂ) 1))
    [IsFiniteMeasure σ] (h₁ h₂) (x : symFubiniSubmodule σ) :
    symFubiniPosEquiv σ (restrictUnitaryEquivOfMapsTo (mulCircleProdEquiv σ) _ h₁ h₂ x) =
      _root_.SymmetricFock.symEquiv 2 (mulCircleEquiv σ) (symFubiniPosEquiv σ x) := by
  apply (symFubiniPosEquiv σ).symm.injective; rw [LinearIsometryEquiv.symm_apply_apply]
  refine Subtype.ext ?_
  have hcoe : ∀ z : SymmetricFock.SymSector (Lp ℂ 2 σ) 2,
      ((symFubiniPosEquiv σ).symm z).1 = tensorSquareFubini σ z.1 := fun _ ↦ rfl
  rw [hcoe, PaperLib.SymmetricFock.coe_symEquiv, tensorSquareFubini_intertwines]
  exact congrArg (fun y : symFubiniSubmodule σ ↦ mulCircleProdEquiv σ y.1)
    ((symFubiniPosEquiv σ).symm_apply_apply x).symm

private noncomputable def symFubiniNegEquiv (σ : Measure (Metric.sphere (0 : ℂ) 1))
    [IsFiniteMeasure σ] (hσ : ∀ z : Metric.sphere (0 : ℂ) 1, σ {z} = 0) :
    (symFubiniSubmodule σ)ᗮ ≃ₗᵢ[ℂ] SymmetricFock.SymSector (Lp ℂ 2 σ) 2 :=
  (symFubiniOrthEquiv σ hσ).trans (symFubiniPosEquiv σ)

private lemma symFubiniNegEquiv_intertwines (σ : Measure (Metric.sphere (0 : ℂ) 1))
    [IsFiniteMeasure σ] (hσ : ∀ z : Metric.sphere (0 : ℂ) 1, σ {z} = 0)
    (hS₁ : ∀ h ∈ symFubiniSubmodule σ, mulCircleProdEquiv σ h ∈ symFubiniSubmodule σ)
    (hS₂ : ∀ h ∈ symFubiniSubmodule σ, (mulCircleProdEquiv σ).symm h ∈ symFubiniSubmodule σ)
    (hO₁ hO₂) (y : (symFubiniSubmodule σ)ᗮ) :
    symFubiniNegEquiv σ hσ (restrictUnitaryEquivOfMapsTo (mulCircleProdEquiv σ) _ hO₁ hO₂ y) =
      _root_.SymmetricFock.symEquiv 2 (mulCircleEquiv σ) (symFubiniNegEquiv σ hσ y) := by
  change symFubiniPosEquiv σ ((symFubiniOrthEquiv σ hσ)
    (restrictUnitaryEquivOfMapsTo (mulCircleProdEquiv σ) _ hO₁ hO₂ y)) = _
  rw [show (symFubiniOrthEquiv σ hσ) (restrictUnitaryEquivOfMapsTo (mulCircleProdEquiv σ) _
      hO₁ hO₂ y) = restrictUnitaryEquivOfMapsTo (mulCircleProdEquiv σ) _ hS₁ hS₂
      (symFubiniOrthEquiv σ hσ y) from Subtype.ext (antisymSignEquiv_comm σ y.1),
    symFubiniPosEquiv_intertwines]; rfl

private lemma withLpProdCongr_intertwines {E₁ E₂ F₁ F₂ : Type*} [SeminormedAddCommGroup E₁]
    [SeminormedAddCommGroup E₂] [SeminormedAddCommGroup F₁] [SeminormedAddCommGroup F₂]
    [Module ℂ E₁] [Module ℂ E₂] [Module ℂ F₁] [Module ℂ F₂] (e₁ : E₁ ≃ₗᵢ[ℂ] F₁)
    (e₂ : E₂ ≃ₗᵢ[ℂ] F₂) (T₁ : E₁ ≃ₗᵢ[ℂ] E₁) (T₂ : E₂ ≃ₗᵢ[ℂ] E₂) (S₁ : F₁ ≃ₗᵢ[ℂ] F₁)
    (S₂ : F₂ ≃ₗᵢ[ℂ] F₂) (h₁ : ∀ x, e₁ (T₁ x) = S₁ (e₁ x)) (h₂ : ∀ y, e₂ (T₂ y) = S₂ (e₂ y))
    (z : WithLp 2 (E₁ × E₂)) : (e₁.withLpProdCongr 2 e₂) ((T₁.withLpProdCongr 2 T₂) z) =
      (S₁.withLpProdCongr 2 S₂) ((e₁.withLpProdCongr 2 e₂) z) := WithLp.ofLp_injective 2 <| by
  simp only [LinearIsometryEquiv.withLpProdCongr_apply, WithLp.ofLp_toLp, WithLp.toLp_fst,
    WithLp.toLp_snd, h₁, h₂]

private lemma mulCircleEquiv_tensorPow_two_intertwines (σ : Measure (Metric.sphere (0 : ℂ) 1))
    [IsFiniteMeasure σ] (hσ : ∀ z : Metric.sphere (0 : ℂ) 1, σ {z} = 0) :
    ∃ W : SymmetricFock.TensorPow (Lp ℂ 2 σ) 2 ≃ₗᵢ[ℂ] WithLp 2
        (SymmetricFock.SymSector (Lp ℂ 2 σ) 2 × SymmetricFock.SymSector (Lp ℂ 2 σ) 2),
      ∀ ψ, W (PaperLib.SymmetricFock.TensorPow.unitaryPow (mulCircleEquiv σ) 2 ψ) =
        ((_root_.SymmetricFock.symEquiv 2 (mulCircleEquiv σ)).withLpProdCongr 2
          (_root_.SymmetricFock.symEquiv 2 (mulCircleEquiv σ))) (W ψ) := by
  obtain ⟨hSpos_closed, hSpos_iff, hSpos_orth_iff⟩ := symSubmodule_fubini_iff σ
  have : CompleteSpace (symFubiniSubmodule σ) := hSpos_closed.completeSpace_coe
  have hM_pres : ∀ T : Lp ℂ 2 (σ.prod σ) ≃ₗᵢ[ℂ] Lp ℂ 2 (σ.prod σ),
      (∀ h, swapL2Equiv σ (T h) = T (swapL2Equiv σ h)) →
      (∀ h ∈ symFubiniSubmodule σ, T h ∈ symFubiniSubmodule σ) ∧
      (∀ h ∈ (symFubiniSubmodule σ)ᗮ, T h ∈ (symFubiniSubmodule σ)ᗮ) := fun T hT ↦
    ⟨fun h hh ↦ (hSpos_iff _).mpr (by rw [hT, (hSpos_iff h).mp hh]),
     fun h hh ↦ (hSpos_orth_iff _).mpr (by rw [hT, (hSpos_orth_iff h).mp hh, map_neg])⟩
  obtain ⟨hM₂_S, hM₂_O⟩ := hM_pres (mulCircleProdEquiv σ) (mulCircleProdEquiv_swap σ)
  obtain ⟨hM₂_Ss, hM₂_Os⟩ := hM_pres (mulCircleProdEquiv σ).symm fun h ↦
    (mulCircleProdEquiv σ).injective <| by rw [LinearIsometryEquiv.apply_symm_apply,
      ← mulCircleProdEquiv_swap σ, LinearIsometryEquiv.apply_symm_apply]
  refine ⟨(tensorSquareFubini σ).trans ((symFubiniSubmodule σ).orthogonalDecomposition.trans
    ((symFubiniPosEquiv σ).withLpProdCongr 2 (symFubiniNegEquiv σ hσ))), fun ψ ↦ ?_⟩
  simp only [LinearIsometryEquiv.trans_apply]; rw [tensorSquareFubini_intertwines]
  exact (congrArg ((symFubiniPosEquiv σ).withLpProdCongr 2 (symFubiniNegEquiv σ hσ))
    (orthogonalDecomposition_intertwines (mulCircleProdEquiv σ) (symFubiniSubmodule σ)
      hM₂_S hM₂_Ss hM₂_O hM₂_Os (tensorSquareFubini σ ψ))).trans
    (withLpProdCongr_intertwines (symFubiniPosEquiv σ) (symFubiniNegEquiv σ hσ)
      (restrictUnitaryEquivOfMapsTo (mulCircleProdEquiv σ) (symFubiniSubmodule σ) hM₂_S hM₂_Ss)
      (restrictUnitaryEquivOfMapsTo (mulCircleProdEquiv σ) (symFubiniSubmodule σ)ᗮ hM₂_O hM₂_Os)
      (_root_.SymmetricFock.symEquiv 2 (mulCircleEquiv σ)) (_root_.SymmetricFock.symEquiv 2
        (mulCircleEquiv σ)) (symFubiniPosEquiv_intertwines σ hM₂_S hM₂_Ss)
      (symFubiniNegEquiv_intertwines σ hσ hM₂_S hM₂_Ss hM₂_O hM₂_Os) _)

/-- **Tensor-square decomposition for simple continuous unitary spectrum**: if `U : H ≃ₗᵢ[ℂ] H`
has simple and continuous unitary spectrum, then `TensorPow.unitaryPow U 2` on `TensorPow H 2`
is unitarily equivalent to the direct sum
`(SymmetricFock.symEquiv 2 U) ⊕ (SymmetricFock.symEquiv 2 U)` on
`WithLp 2 (SymSector H 2 × SymSector H 2)`. -/
theorem unitaryPow_two_intertwines_symSector_prod {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (U : H ≃ₗᵢ[ℂ] H)
    (hsimple : HasSimpleUnitarySpectrum U) (hcont : HasContinuousUnitarySpectrum U) :
    ∃ W : SymmetricFock.TensorPow H 2 ≃ₗᵢ[ℂ]
        WithLp 2 (SymmetricFock.SymSector H 2 × SymmetricFock.SymSector H 2),
      ∀ v, W (PaperLib.SymmetricFock.TensorPow.unitaryPow U 2 v) =
        ((_root_.SymmetricFock.symEquiv 2 U).withLpProdCongr 2
          (_root_.SymmetricFock.symEquiv 2 U)) (W v) := by
  rw [hasSimpleUnitarySpectrum_iff_exists_mulCircleEquiv] at hsimple
  obtain ⟨σ, hfin, W₀, hW₀⟩ := hsimple
  have hcont_mul := (hasContinuousUnitarySpectrum_iff_of_intertwines W₀ hW₀).mp hcont
  have hσ_atomless (z : Metric.sphere (0 : ℂ) 1) : σ {z} = 0 := by
    simpa [unitaryEquivSpectralPVM_mulCircleEquiv_diag_const_one] using
      (hasContinuousUnitarySpectrum_iff (mulCircleEquiv σ)).mp hcont_mul (Lp.const 2 σ (1 : ℂ)) z
  obtain ⟨W_mul, hW_mul⟩ := mulCircleEquiv_tensorPow_two_intertwines σ hσ_atomless
  let S := (symSectorCongrIsometry W₀ 2).symm
  refine ⟨(tensorPowCongrIsometry W₀ 2).trans (W_mul.trans (S.withLpProdCongr 2 S)), fun v ↦ ?_⟩
  simp only [LinearIsometryEquiv.trans_apply]
  rw [tensorPowCongrIsometry_intertwines W₀ hW₀ 2 v, hW_mul]
  have hS : ∀ x, S (_root_.SymmetricFock.symEquiv 2 (mulCircleEquiv σ) x) =
      _root_.SymmetricFock.symEquiv 2 U (S x) := fun x ↦ (symSectorCongrIsometry W₀ 2).injective
    (by simp only [S, LinearIsometryEquiv.apply_symm_apply]
        rw [symSectorCongrIsometry_intertwines W₀ hW₀ 2]; simp)
  exact withLpProdCongr_intertwines S S _ _ _ _ hS hS _

end TensorSquareDecomposition

/-! ### 5. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Every positive convolution power (`n + 1`) of `TauCeti.Probability.uniformSphereMeasure ℂ`
equals `TauCeti.Probability.uniformSphereMeasure ℂ`. -/
@[simp] theorem circleConvPow_uniformSphereMeasure_succ (n : ℕ) :
    circleConvPow (TauCeti.Probability.uniformSphereMeasure ℂ) (n + 1) =
      TauCeti.Probability.uniformSphereMeasure ℂ :=
  measure_sphere_ext_of_integral_zpow_eq fun k ↦ by
    rw [integral_zpow_circleConvPow, integral_zpow_uniformSphereMeasure]
    by_cases hk : k = 0 <;> simp [hk, zero_pow (Nat.succ_ne_zero n)]

/-- Non-vacuity witness: for every `n > 0`, the symmetric `n`-particle sector of
`mulCircleEquiv (TauCeti.Probability.uniformSphereMeasure ℂ)` has Lebesgue unitary spectrum. -/
theorem hasLebesgueUnitarySpectrum_symSectorUnitary_mulCircleEquiv_uniformSphere
    (n : ℕ) (hn : 0 < n) : HasLebesgueUnitarySpectrum (_root_.SymmetricFock.symEquiv n
      (mulCircleEquiv (TauCeti.Probability.uniformSphereMeasure ℂ))) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  set μS := TauCeti.Probability.uniformSphereMeasure ℂ
  have hcyc : (unitaryEquivSpectralPVM (mulCircleEquiv μS)).IsCyclicVector
      (Lp.const 2 μS (1 : ℂ)) := by
    rw [isCyclicVector_iff_cyclicSubspace_eq_top,
      unitaryEquivSpectralPVM_mulCircleEquiv, eq_top_iff]
    refine fun u _ ↦ (BoundedBorel.denseRange_toLpLinearMap (p := 2) (by norm_num)
      μS).induction_on u (isClosed_cyclicSubspace _ _) fun f ↦ ?_
    rw [show BoundedBorel.toLpLinearMap 2 μS f =
        (ProjValMeasure.mulIndicator μS).integral f (Lp.const 2 μS (1 : ℂ)) from
      (BoundedBorel.toLpLinearMap_apply _ _ _).trans <| Lp.ext <| by
        filter_upwards [BoundedBorel.coeFn_toLp f 2 μS, coeFn_mulIndicator_integral μS f
          (Lp.const 2 μS (1 : ℂ)), Lp.coeFn_const 2 μS (1 : ℂ)] with z h1 h2 h3
        rw [h1, h2, h3, Function.const_apply, mul_one]]
    exact mem_cyclicSubspace_integral _ _ f
  have heq : circleConvPow ((unitaryEquivSpectralPVM (mulCircleEquiv μS)).diag
      (Lp.const 2 μS (1 : ℂ))) (m + 1) = μS := by
    rw [unitaryEquivSpectralPVM_mulCircleEquiv_diag_const_one,
      circleConvPow_uniformSphereMeasure_succ]
  exact hasLebesgueUnitarySpectrum_symSectorUnitary_of_circleConvPow_equiv hcyc (m + 1)
    (by rw [heq]) (by rw [heq])

/-- Non-vacuity witness: for every `n > 0`, the symmetric `n`-particle sector of
`JacobiOperator.bilateralShift` on `ℓ²(ℤ, ℂ)` has Lebesgue unitary spectrum. -/
theorem hasLebesgueUnitarySpectrum_symSectorUnitary_bilateralShift (n : ℕ) (hn : 0 < n) :
    HasLebesgueUnitarySpectrum
      (_root_.SymmetricFock.symEquiv n JacobiOperator.bilateralShift) := by
  let E := symSectorCongrIsometry mulCircleHaarEquivBilateralShift n
  rw [← hasLebesgueUnitarySpectrum_iff_of_intertwines E
    (symSectorCongrIsometry_intertwines _ mulCircleHaarEquivBilateralShift_mulCircleEquiv n)]
  exact hasLebesgueUnitarySpectrum_symSectorUnitary_mulCircleEquiv_uniformSphere n hn

/-- Sharpness witness (`n = 0` boundary): the `0`-particle symmetric sector unitary
`SymmetricFock.symEquiv 0 U` never has Lebesgue unitary spectrum. -/
theorem not_hasLebesgueUnitarySpectrum_symSectorUnitary_zero {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (U : H ≃ₗᵢ[ℂ] H) :
    ¬ HasLebesgueUnitarySpectrum (_root_.SymmetricFock.symEquiv 0 U) := by
  rw [hasLebesgueUnitarySpectrum_iff_of_intertwines SymmetricFock.symSectorZeroEquiv fun ψ ↦ by
    rw [PaperLib.SymmetricFock.symEquiv_zero, LinearIsometryEquiv.coe_refl, id_eq]]
  exact not_hasLebesgueUnitarySpectrum_refl_complex

/-- Non-vacuity witness for `unitaryPow_two_intertwines_symSector_prod`:
`TensorPow.unitaryPow mulExpUnitIntervalEquiv 2` decomposes as two copies of
`SymmetricFock.symEquiv 2 mulExpUnitIntervalEquiv`. -/
theorem exists_unitaryPow_two_intertwines_symSector_prod_mulExpUnitIntervalEquiv :
    ∃ W : SymmetricFock.TensorPow (Lp ℂ 2 (volume.restrict (Set.Icc (0 : ℝ) 1))) 2 ≃ₗᵢ[ℂ]
        WithLp 2 (SymmetricFock.SymSector (Lp ℂ 2 (volume.restrict (Set.Icc (0 : ℝ) 1))) 2 ×
          SymmetricFock.SymSector (Lp ℂ 2 (volume.restrict (Set.Icc (0 : ℝ) 1))) 2),
      ∀ v, W (PaperLib.SymmetricFock.TensorPow.unitaryPow mulExpUnitIntervalEquiv 2 v) =
        ((_root_.SymmetricFock.symEquiv 2 mulExpUnitIntervalEquiv).withLpProdCongr 2
          (_root_.SymmetricFock.symEquiv 2 mulExpUnitIntervalEquiv)) (W v) :=
  unitaryPow_two_intertwines_symSector_prod mulExpUnitIntervalEquiv
    hasSimpleLebesgueUnitarySpectrum_mulExpUnitIntervalEquiv.hasSimpleUnitarySpectrum
    hasSimpleLebesgueUnitarySpectrum_mulExpUnitIntervalEquiv.hasContinuousUnitarySpectrum

/-- Sharpness counterexample (`HasContinuousUnitarySpectrum` is essential): on `H = ℂ`,
`LinearIsometryEquiv.refl ℂ ℂ` has simple unitary spectrum without continuous spectrum, and
`TensorPow ℂ 2` (dimension `1`) cannot be linearly isometrically equivalent to
`WithLp 2 (SymSector ℂ 2 × SymSector ℂ 2)` (dimension `2`). -/
theorem not_exists_equiv_tensorPow_two_symSector_prod_complex :
    ¬ Nonempty (SymmetricFock.TensorPow ℂ 2 ≃ₗᵢ[ℂ]
      WithLp 2 (SymmetricFock.SymSector ℂ 2 × SymmetricFock.SymSector ℂ 2)) := by
  rintro ⟨W⟩
  let Φ := W.symm.trans (tensorPowTwoEquivHilbertTensor.trans (HilbertTensor.lidIsometry ℂ ℂ))
  let x₁ : WithLp 2 (SymmetricFock.SymSector ℂ 2 × SymmetricFock.SymSector ℂ 2) :=
    WithLp.toLp 2 (SymmetricFock.symPow 2 (1 : ℂ), 0)
  let x₂ := WithLp.toLp 2 ((0 : SymmetricFock.SymSector ℂ 2), SymmetricFock.symPow 2 (1 : ℂ))
  have hnorm (x) (hx : x = x₁ ∨ x = x₂) : ‖Φ x‖ = 1 := by
    rw [Φ.norm_map, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, WithLp.prod_norm_sq_eq_of_L2]
    rcases hx with rfl | rfl <;> simp [x₁, x₂]
  have horth : ⟪Φ x₁, Φ x₂⟫_ℂ = 0 := by
    rw [Φ.inner_map_map, WithLp.prod_inner_apply]; simp [x₁, x₂]
  rw [RCLike.inner_apply', mul_eq_zero, starRingEnd_apply, star_eq_zero] at horth
  rcases horth with h | h
  · exact absurd (hnorm x₁ (Or.inl rfl)) (by simp [h])
  · exact absurd (hnorm x₂ (Or.inr rfl)) (by simp [h])

end Witnesses

end MeasureTheory

end
