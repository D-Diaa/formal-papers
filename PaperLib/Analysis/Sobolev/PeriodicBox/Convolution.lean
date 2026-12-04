module

public import PaperLib.Analysis.Sobolev.PeriodicBox.Embedding
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

import Mathlib.Analysis.PSeries
import TauCeti.Analysis.Convolution.Young
import TauCeti.Analysis.Distribution.SchwartzSpace.ZLattice
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.Analysis.Fourier.PoissonSummation
import TauCeti.Topology.Instances.AddCircle.UnitAddTorus

/-!
# Multidimensional Poisson Summation and Periodic Young Convolution Inequality

This module develops periodic Schwartz kernels, multidimensional box Poisson summation,
dyadic kernel scaling bounds, and Young's convolution inequality on periodic boxes
`boxDomain 0 L` under standard Lean axioms:

1. **Schwartz periodization, Poisson summation, and dyadic kernel bounds**: `perKernelOfSchwartz`
   satisfies continuity, periodicity, box Poisson summation, uniform `L¹` bound `≤ ∫ ‖g‖`, and
   isotropic `L∞` bound `≤ C(d, g, c₀) * (2^j)^d` for `c₀ ≤ 2^j * L₀`.
2. **Periodic box convolution and Young's inequality**: `boxConv L K f` satisfies periodicity,
   continuity, translation invariance, Fourier coefficient multiplication, `Lʳ` interpolation, and
   `eLpNorm_boxConv_le` (`1 ≤ p ≤ q ≤ ∞`, `1 ≤ r`, `p⁻¹ + r⁻¹ = 1 + q⁻¹`).

## Main declarations

* `PeriodicBox.perKernelOfSchwartz`, `PeriodicBox.perKernelOfSchwartz_def`,
  `PeriodicBox.perKernelOfSchwartz_periodic`, `PeriodicBox.summable_norm_perKernelOfSchwartz`,
  `PeriodicBox.continuous_perKernelOfSchwartz`, `PeriodicBox.perKernelOfSchwartz_eq_tsum_fourier`,
  `PeriodicBox.boxFourierCoeff_perKernelOfSchwartz`, `PeriodicBox.schwartzRescale`,
  `PeriodicBox.schwartzRescale_apply`, `PeriodicBox.fourier_schwartzRescale`,
  `PeriodicBox.integral_norm_perKernelOfSchwartz_le`,
  `PeriodicBox.integral_norm_perKernelOfSchwartz_rescale_le`,
  `PeriodicBox.eLpNorm_perKernelOfSchwartz_rescale_one_le`,
  `PeriodicBox.exists_norm_perKernelOfSchwartz_rescale_le`,
  `PeriodicBox.exists_eLpNorm_perKernelOfSchwartz_rescale_top_le`.
* `PeriodicBox.boxConv`, `PeriodicBox.boxConv_def`, `PeriodicBox.boxConv_periodic`,
  `PeriodicBox.continuous_boxConv`, `PeriodicBox.setIntegral_boxDomain_periodic_sub`,
  `PeriodicBox.boxFourierCoeff_boxConv`, `PeriodicBox.boxFourierCoeff_boxConv_eval`,
  `PeriodicBox.eLpNorm_le_top_rpow_mul_one_rpow`, `PeriodicBox.eLpNorm_boxConv_le`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Module Set Submodule Topology
open scoped ContDiff ENNReal FourierTransform InnerProductSpace RealInnerProductSpace SchwartzMap

namespace PeriodicBox

/-! ### 1. Multidimensional Schwartz Periodization, Poisson Summation, and Dyadic Bounds -/

section PoissonAndKernelBounds

variable {d : ℕ}

/-- Periodization of a Schwartz function `g : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)` over the
rectangular lattice `∏ i, L i ℤ`. -/
def perKernelOfSchwartz (L : Fin d → ℝ) (g : 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
    (x : Fin d → ℝ) : ℂ :=
  ∑' n : Fin d → ℤ, g ((WithLp.equiv 2 (Fin d → ℝ)).symm fun i ↦ x i + (n i : ℝ) * L i)

theorem perKernelOfSchwartz_def (L : Fin d → ℝ) (g : 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
    (x : Fin d → ℝ) : perKernelOfSchwartz L g x = ∑' n : Fin d → ℤ,
      g ((WithLp.equiv 2 (Fin d → ℝ)).symm fun i ↦ x i + (n i : ℝ) * L i) := by rfl

/-- Periodicity of `perKernelOfSchwartz L g` with respect to `∏ i, L i ℤ`. -/
theorem perKernelOfSchwartz_periodic (L : Fin d → ℝ) (g : 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
    (x : Fin d → ℝ) (m : Fin d → ℤ) :
    perKernelOfSchwartz L g (fun i ↦ x i + (m i : ℝ) * L i) = perKernelOfSchwartz L g x := by
  rw [perKernelOfSchwartz_def, perKernelOfSchwartz_def, ← (Equiv.addRight (-m)).tsum_eq]
  refine tsum_congr fun n ↦ ?_; congr 1; ext i
  change x i + (m i : ℝ) * L i + ((n + -m) i : ℝ) * L i = x i + (n i : ℝ) * L i
  simp only [Pi.add_apply, Pi.neg_apply, Int.cast_add, Int.cast_neg]; ring

private theorem integrableOn_boxDomain_of_continuous (L : Fin d → ℝ) {F : (Fin d → ℝ) → ℂ}
    (hF : Continuous F) : Integrable F (volume.restrict (boxDomain 0 L)) :=
  (hF.continuousOn.integrableOn_compact (isCompact_univ_pi fun _ ↦ isCompact_Icc)).mono_set
    fun _ hx _ _ ↦ ⟨(mem_boxDomain.1 hx _).1.le, (mem_boxDomain.1 hx _).2.le⟩

private def diagBoxCLE (L : Fin d → ℝ) (hL : ∀ i, 0 < L i) :
    EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun y ↦ (WithLp.equiv 2 (Fin d → ℝ)).symm fun i ↦ L i * y i
      invFun := fun y ↦ (WithLp.equiv 2 (Fin d → ℝ)).symm fun i ↦ (L i)⁻¹ * y i
      map_add' := fun _ _ ↦ by ext i; simp [_root_.mul_add]
      map_smul' := fun _ _ ↦ by ext i; simp; ring
      left_inv := fun _ ↦ by ext i; simp [(hL i).ne']
      right_inv := fun _ ↦ by ext i; simp [(hL i).ne'] }

private theorem diagBoxCLE_symm_adjoint (L : Fin d → ℝ) (hL : ∀ i, 0 < L i) :
    ContinuousLinearMap.adjoint ((diagBoxCLE L hL).symm : EuclideanSpace ℝ (Fin d) →L[ℝ]
      EuclideanSpace ℝ (Fin d)) = (diagBoxCLE L hL).symm := by
  ext x : 1; apply ext_inner_left ℝ; intro y; rw [ContinuousLinearMap.adjoint_inner_right]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  exact Finset.sum_congr rfl fun i _ ↦ by
    change x.ofLp i * ((L i)⁻¹ * y.ofLp i) = ((L i)⁻¹ * x.ofLp i) * y.ofLp i; ring

private theorem abs_det_diagBoxCLE (L : Fin d → ℝ) (hL : ∀ i, 0 < L i) :
    |(diagBoxCLE L hL).toLinearEquiv.toLinearMap.det| = boxVol L := by
  let b := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
  have hlin : (diagBoxCLE L hL).toLinearEquiv.toLinearMap =
      Matrix.toLin b b (Matrix.diagonal L) := by
    apply b.ext; intro i; rw [Matrix.toLin_self]; ext j
    change L j * (b i) j = (∑ k, Matrix.diagonal L k i • b k) j
    rw [Finset.sum_eq_single i (fun _ _ h ↦ by simp [h]) (by simp),
      show b i = EuclideanSpace.single i 1 by simp [b, EuclideanSpace.basisFun_toBasis]]
    by_cases hij : j = i <;> simp [EuclideanSpace.single, hij]
  rw [hlin, LinearMap.det_toLin, Matrix.det_diagonal, boxVol_eq_prod hL]
  exact abs_of_pos (Finset.prod_pos fun i _ ↦ hL i)

private noncomputable def latEquiv (d : ℕ) :
    (Fin d → ℤ) ≃ span ℤ (Set.range (EuclideanSpace.basisFun (Fin d) ℝ)) :=
  (((EuclideanSpace.basisFun (Fin d) ℝ).toBasis.restrictScalars ℤ).equivFun.symm).toEquiv.trans
    (Equiv.subtypeEquiv (Equiv.refl _) fun _ ↦ by
      simp [(EuclideanSpace.basisFun (Fin d) ℝ).coe_toBasis])

private theorem latEquiv_apply (d : ℕ) (n : Fin d → ℤ) (i : Fin d) :
    ((latEquiv d n : span ℤ (Set.range (EuclideanSpace.basisFun (Fin d) ℝ))) :
      EuclideanSpace ℝ (Fin d)) i = (n i : ℝ) := by
  let o := EuclideanSpace.basisFun (Fin d) ℝ; let e := (o.toBasis.restrictScalars ℤ).equivFun
  change ((latEquiv d n : span ℤ (Set.range o)) : EuclideanSpace ℝ (Fin d)).ofLp i = (n i : ℝ)
  rw [show ((latEquiv d n : span ℤ (Set.range o)) : EuclideanSpace ℝ (Fin d)) =
      (e.symm n : EuclideanSpace ℝ (Fin d)) from rfl, ← EuclideanSpace.basisFun_repr,
    ← o.coe_toBasis_repr_apply, ← o.toBasis.restrictScalars_repr_apply ℤ]
  change ((e (e.symm n) i : ℤ) : ℝ) = (n i : ℝ); rw [e.apply_symm_apply]

private theorem diagBoxCLE_add_lat {L : Fin d → ℝ} (hL : ∀ i, 0 < L i) (x : Fin d → ℝ)
    (n : Fin d → ℤ) :
    diagBoxCLE L hL ((diagBoxCLE L hL).symm ((WithLp.equiv 2 (Fin d → ℝ)).symm x) +
        ((latEquiv d n : span ℤ (Set.range (EuclideanSpace.basisFun (Fin d) ℝ))) :
          EuclideanSpace ℝ (Fin d))) =
      (WithLp.equiv 2 (Fin d → ℝ)).symm fun i ↦ x i + (n i : ℝ) * L i := by
  ext i; change L i * ((L i)⁻¹ * x i + ((latEquiv d n : _) : EuclideanSpace ℝ (Fin d)) i) =
    x i + (n i : ℝ) * L i
  rw [latEquiv_apply d n i, _root_.mul_add, mul_inv_cancel_left₀ (hL i).ne']; ring

private theorem perKernelOfSchwartz_eq_poisson_left {L : Fin d → ℝ} (hL : ∀ i, 0 < L i)
    (g : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) (x : Fin d → ℝ) : perKernelOfSchwartz L g x =
      ∑' ℓ : span ℤ (Set.range (EuclideanSpace.basisFun (Fin d) ℝ)),
        SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (diagBoxCLE L hL) g
          ((diagBoxCLE L hL).symm ((WithLp.equiv 2 (Fin d → ℝ)).symm x) + ℓ) := by
  rw [perKernelOfSchwartz_def, ← (latEquiv d).tsum_eq]
  exact tsum_congr fun n ↦ by
    simp only [SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
      diagBoxCLE_add_lat hL x n]

/-- Absolute convergence of the periodization series `perKernelOfSchwartz L g x`. -/
theorem summable_norm_perKernelOfSchwartz {L : Fin d → ℝ} (hL : ∀ i, 0 < L i)
    (g : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) (x : Fin d → ℝ) : Summable fun n : Fin d → ℤ ↦
      ‖g ((WithLp.equiv 2 (Fin d → ℝ)).symm fun i ↦ x i + (n i : ℝ) * L i)‖ := by
  let gL := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (diagBoxCLE L hL) g
  exact ((latEquiv d).summable_iff.2 (ZLattice.summable_norm_poisson_left
    (span ℤ (Set.range (EuclideanSpace.basisFun (Fin d) ℝ))) gL
    ((diagBoxCLE L hL).symm ((WithLp.equiv 2 (Fin d → ℝ)).symm x)))).congr fun n ↦ by
      simp only [gL, SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
        diagBoxCLE_add_lat hL x n]

/-- Continuity of the periodic Schwartz kernel `perKernelOfSchwartz L g`. -/
theorem continuous_perKernelOfSchwartz {L : Fin d → ℝ} (hL : ∀ i, 0 < L i)
    (g : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) : Continuous (perKernelOfSchwartz L g) := by
  let o := EuclideanSpace.basisFun (Fin d) ℝ
  let gL := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (diagBoxCLE L hL) g
  rw [show perKernelOfSchwartz L g = fun x ↦ ∑' ℓ : span ℤ (Set.range o),
      gL ((diagBoxCLE L hL).symm ((WithLp.equiv 2 (Fin d → ℝ)).symm x) + ℓ) from
    funext (perKernelOfSchwartz_eq_poisson_left hL g)]
  exact (ZLattice.continuous_tsum_poisson_left (span ℤ (Set.range o)) gL).comp
    ((diagBoxCLE L hL).symm.continuous.comp (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous)

private theorem diagBoxCLE_symm_latEquiv {L : Fin d → ℝ} (hL : ∀ i, 0 < L i) (k : Fin d → ℤ) :
    (diagBoxCLE L hL).symm ((latEquiv d k : _) : EuclideanSpace ℝ (Fin d)) =
      (WithLp.equiv 2 (Fin d → ℝ)).symm fun i ↦ (k i : ℝ) / L i := by
  ext i; change (L i)⁻¹ * ((latEquiv d k : _) : EuclideanSpace ℝ (Fin d)) i = (k i : ℝ) / L i
  rw [latEquiv_apply d k i, inv_mul_eq_div]

/-- **Multidimensional box Poisson summation formula**:
`perKernelOfSchwartz L g x = ∑' k, (boxVol L)⁻¹ * (𝓕 g) (k / L) * boxChar 0 L k x`. -/
theorem perKernelOfSchwartz_eq_tsum_fourier {L : Fin d → ℝ} (hL : ∀ i, 0 < L i)
    (g : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) (x : Fin d → ℝ) : perKernelOfSchwartz L g x =
      ∑' k : Fin d → ℤ, ((boxVol L : ℝ) : ℂ)⁻¹ * (𝓕 (g : EuclideanSpace ℝ (Fin d) → ℂ))
        ((WithLp.equiv 2 (Fin d → ℝ)).symm fun i ↦ (k i : ℝ) / L i) * boxChar 0 L k x := by
  let o := EuclideanSpace.basisFun (Fin d) ℝ
  let gL := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (diagBoxCLE L hL) g
  let v := (diagBoxCLE L hL).symm ((WithLp.equiv 2 (Fin d → ℝ)).symm x)
  rw [perKernelOfSchwartz_eq_poisson_left hL g x,
    SchwartzMap.tsum_eq_tsum_fourier_span_orthonormalBasis gL o v, ← (latEquiv d).tsum_eq]
  refine tsum_congr fun k ↦ ?_
  rw [show 𝓕 (gL : EuclideanSpace ℝ (Fin d) → ℂ) (latEquiv d k) = ((boxVol L : ℝ) : ℂ)⁻¹ *
      (𝓕 (g : EuclideanSpace ℝ (Fin d) → ℂ))
        ((WithLp.equiv 2 (Fin d → ℝ)).symm fun i ↦ (k i : ℝ) / L i) from by
    rw [show (gL : _ → ℂ) = (g : _ → ℂ) ∘ (diagBoxCLE L hL) from rfl,
      (diagBoxCLE L hL).fourier_comp, abs_det_diagBoxCLE L hL, diagBoxCLE_symm_adjoint L hL,
      ContinuousLinearEquiv.coe_coe, diagBoxCLE_symm_latEquiv hL k,
      Complex.real_smul, Complex.ofReal_inv],
    show cexp (2 * Real.pi * Complex.I *
      ⟪v, ((latEquiv d k : span ℤ (Set.range o)) : EuclideanSpace ℝ (Fin d))⟫) =
      boxChar 0 L k x from by
    rw [boxChar_def]; congr 1
    have hinn : 2 * Real.pi * ⟪v, ((latEquiv d k : _) : EuclideanSpace ℝ (Fin d))⟫ =
        ∑ i : Fin d, freq (fun j ↦ L j - (0 : Fin d → ℝ) j) k i *
          (x i - (0 : Fin d → ℝ) i) := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Finset.mul_sum,
        Pi.zero_apply, sub_zero]
      exact Finset.sum_congr rfl fun i _ ↦ by
        change 2 * Real.pi * (((latEquiv d k : _) : EuclideanSpace ℝ (Fin d)) i *
          ((L i)⁻¹ * x i)) = freq (fun j ↦ L j) k i * x i
        rw [latEquiv_apply d k i, freq_of_pos (hL i)]; field_simp [(hL i).ne']
    rw [← hinn]; push_cast; ring]

private theorem summable_norm_fourier_div_len {L : Fin d → ℝ} (hL : ∀ i, 0 < L i)
    (g : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) : Summable fun k : Fin d → ℤ ↦
      ‖(𝓕 (g : EuclideanSpace ℝ (Fin d) → ℂ))
        ((WithLp.equiv 2 (Fin d → ℝ)).symm fun i ↦ (k i : ℝ) / L i)‖ := by
  let fL := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (diagBoxCLE L hL).symm (𝓕 g)
  refine ((latEquiv d).summable_iff.2 (ZLattice.summable_norm_poisson_left
    (span ℤ (Set.range (EuclideanSpace.basisFun (Fin d) ℝ))) fL 0)).congr fun k ↦ ?_
  simp only [fL, SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
    zero_add, SchwartzMap.fourier_coe, diagBoxCLE_symm_latEquiv hL k]

private theorem boxFourierCoeff_tsum_boxChar {L : Fin d → ℝ} (hL : ∀ i, 0 < L i)
    {c : (Fin d → ℤ) → ℂ} (hc : Summable fun k ↦ ‖c k‖) (k : Fin d → ℤ) :
    boxFourierCoeff 0 L (fun x ↦ ∑' m : Fin d → ℤ, c m * boxChar 0 L m x) k = c k := by
  let μ := volume.restrict (boxDomain 0 L)
  have : IsFiniteMeasure μ := isFiniteMeasure_boxDomain hL
  let F : (Fin d → ℤ) → (Fin d → ℝ) → ℂ := fun m x ↦
    c m * boxChar 0 L m x * starRingEnd ℂ (boxChar 0 L k x)
  have hF_int (m) : Integrable (F m) μ := Integrable.of_bound ((continuous_const.mul
    (continuous_boxChar 0 L m)).mul (Complex.continuous_conj.comp
      (continuous_boxChar 0 L k))).aestronglyMeasurable ‖c m‖
      (Eventually.of_forall fun _ ↦ by simp [F])
  have hF_sum : Summable fun m ↦ ∫ x, ‖F m x‖ ∂μ := by
    simpa only [show ∀ m, ∫ x, ‖F m x‖ ∂μ = ‖c m‖ * μ.real Set.univ from fun m ↦ by
      simp_rw [show ∀ x, ‖F m x‖ = ‖c m‖ from fun _ ↦ by simp [F], integral_const,
        smul_eq_mul, _root_.mul_comm]] using hc.mul_right (μ.real Set.univ)
  have hLsub : (fun i ↦ L i - (0 : Fin d → ℝ) i) = L := funext fun i ↦ sub_zero (L i)
  have hterm (m) : ((boxVol L : ℝ) : ℂ)⁻¹ * ∫ x, F m x ∂μ = c m * if k = m then 1 else 0 := by
    have hmul : ∫ x, F m x ∂μ =
        c m * ∫ x, boxChar 0 L m x * starRingEnd ℂ (boxChar 0 L k x) ∂μ := by
      rw [← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun _ ↦ by simp [F, _root_.mul_assoc])
    have hbc := boxFourierCoeff_boxChar (0 : Fin d → ℝ) L hL m k
    rw [boxFourierCoeff_def, hLsub] at hbc; rw [hmul, mul_left_comm, hbc]
  rw [boxFourierCoeff_def, hLsub, show (fun x ↦ (∑' m, c m * boxChar 0 L m x) *
      starRingEnd ℂ (boxChar 0 L k x)) = fun x ↦ ∑' m, F m x from funext fun _ ↦ by
        rw [← tsum_mul_right],
    ← integral_tsum_of_summable_integral_norm hF_int hF_sum, ← tsum_mul_left,
    tsum_congr hterm, tsum_eq_single k fun m hm ↦ by simp [Ne.symm hm]]; simp

/-- Exact box Fourier coefficients of `perKernelOfSchwartz L g`. -/
@[simp] theorem boxFourierCoeff_perKernelOfSchwartz {L : Fin d → ℝ} (hL : ∀ i, 0 < L i)
    (g : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) (k : Fin d → ℤ) :
    boxFourierCoeff 0 L (perKernelOfSchwartz L g) k = ((boxVol L : ℝ) : ℂ)⁻¹ *
      (𝓕 (g : EuclideanSpace ℝ (Fin d) → ℂ))
        ((WithLp.equiv 2 (Fin d → ℝ)).symm fun i ↦ (k i : ℝ) / L i) := by
  rw [show perKernelOfSchwartz L g = fun x ↦ ∑' m : Fin d → ℤ,
      (((boxVol L : ℝ) : ℂ)⁻¹ * (𝓕 (g : EuclideanSpace ℝ (Fin d) → ℂ))
        ((WithLp.equiv 2 (Fin d → ℝ)).symm fun i ↦ (m i : ℝ) / L i)) * boxChar 0 L m x from
    funext (perKernelOfSchwartz_eq_tsum_fourier hL g)]
  exact boxFourierCoeff_tsum_boxChar hL
    (by simpa only [norm_mul] using (summable_norm_fourier_div_len hL g).mul_left _) k

/-- `L¹`-normalized dyadic rescaling `((2 : ℝ) ^ j) ^ d • g ((2 ^ j : ℝ) • y)` of a Schwartz
function `g : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)`. -/
def schwartzRescale (j : ℤ) (g : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
  (((2 : ℝ) ^ j) ^ d) • SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (LinearEquiv.toContinuousLinearEquiv
      { toFun := fun x : EuclideanSpace ℝ (Fin d) ↦ ((2 : ℝ) ^ j) • x
        invFun := fun x : EuclideanSpace ℝ (Fin d) ↦ (((2 : ℝ) ^ j)⁻¹) • x
        map_add' := fun _ _ ↦ smul_add _ _ _
        map_smul' := fun _ _ ↦ smul_comm _ _ _
        left_inv := fun x ↦ inv_smul_smul₀ (zpow_ne_zero j two_ne_zero) x
        right_inv := fun x ↦ smul_inv_smul₀ (zpow_ne_zero j two_ne_zero) x }) g

@[simp] theorem schwartzRescale_apply (j : ℤ) (g : 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
    (y : EuclideanSpace ℝ (Fin d)) :
    schwartzRescale j g y = (((2 : ℝ) ^ j) ^ d : ℝ) • g (((2 : ℝ) ^ j) • y) := by
  rfl

/-- Fourier transform of a dyadic rescaling: `𝓕 (schwartzRescale j g) ξ = 𝓕 g ((2^j)⁻¹ • ξ)`. -/
theorem fourier_schwartzRescale (j : ℤ) (g : 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
    (ξ : EuclideanSpace ℝ (Fin d)) : 𝓕 (schwartzRescale j g : EuclideanSpace ℝ (Fin d) → ℂ) ξ =
      𝓕 (g : EuclideanSpace ℝ (Fin d) → ℂ) (((2 : ℝ) ^ j)⁻¹ • ξ) := by
  have h2j : (0 : ℝ) < (2 : ℝ) ^ j := zpow_pos two_pos j
  rw [show (schwartzRescale j g : _ → ℂ) = fun y ↦ (((2 : ℝ) ^ j) ^ d : ℝ) • g (((2 : ℝ) ^ j) • y)
      from funext (schwartzRescale_apply j g), Real.fourier_eq,
    show (∫ x : EuclideanSpace ℝ (Fin d),
        𝐞 (-⟪x, ξ⟫) • ((((2 : ℝ) ^ j) ^ d : ℝ) • g (((2 : ℝ) ^ j) • x))) =
      (((2 : ℝ) ^ j) ^ d : ℝ) • ∫ x, 𝐞 (-⟪x, ξ⟫) • g (((2 : ℝ) ^ j) • x) by
        rw [← integral_smul]
        exact integral_congr_ae (Eventually.of_forall fun _ ↦ smul_comm _ _ _),
    ← Real.fourier_eq, TauCeti.fourier_comp_smul, finrank_euclideanSpace_fin,
    abs_of_pos (pow_pos h2j d), smul_smul, mul_inv_cancel₀ (pow_pos h2j d).ne', one_smul]

/-- Scale- and box-independent `L¹` bound for any periodized Schwartz function:
`∫ x in boxDomain 0 L, ‖perKernelOfSchwartz L h x‖ ≤ ∫ y, ‖h y‖`. -/
theorem integral_norm_perKernelOfSchwartz_le {L : Fin d → ℝ} (hL : ∀ i, 0 < L i)
    (h : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    ∫ x in boxDomain 0 L, ‖perKernelOfSchwartz L h x‖ ≤ ∫ y : EuclideanSpace ℝ (Fin d), ‖h y‖ := by
  rw [← ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _),
    ofReal_integral_norm_eq_lintegral_eNorm
      (integrableOn_boxDomain_of_continuous L (continuous_perKernelOfSchwartz hL h)),
    ← ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _),
    ofReal_integral_norm_eq_lintegral_eNorm h.integrable]
  refine ENNReal.toReal_mono (by
    rw [← ofReal_integral_norm_eq_lintegral_eNorm h.integrable]; exact ENNReal.ofReal_ne_top) ?_
  let B : (Fin d → ℤ) → Set (Fin d → ℝ) := fun n ↦
    boxDomain (fun i ↦ (n i : ℝ) * L i) (fun i ↦ ((n i : ℝ) + 1) * L i)
  have hBm (n : Fin d → ℤ) : MeasurableSet (B n) := measurableSet_boxDomain _ _
  have hdisj : Pairwise fun m n ↦ Disjoint (B m) (B n) := fun m n hmn ↦
    Set.disjoint_left.2 fun y hym hyn ↦ hmn <| funext fun i ↦ by
      have hm := mem_boxDomain.1 hym i; have hn := mem_boxDomain.1 hyn i
      suffices m i < n i + 1 ∧ n i < m i + 1 by omega
      exact ⟨by exact_mod_cast (mul_lt_mul_iff_left₀ (hL i)).1 (hm.1.trans hn.2),
        by exact_mod_cast (mul_lt_mul_iff_left₀ (hL i)).1 (hn.1.trans hm.2)⟩
  let toLpCont : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d) := WithLp.toLp 2
  have hm_h : Measurable fun y : Fin d → ℝ ↦ ‖h (toLpCont y)‖ₑ :=
    (h.continuous.comp (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous).measurable.eNorm
  have hm_shift (n : Fin d → ℤ) :
      Measurable fun x : Fin d → ℝ ↦ ‖h (toLpCont fun i ↦ x i + (n i : ℝ) * L i)‖ₑ :=
    hm_h.comp (continuous_pi fun i ↦ (continuous_apply i).add continuous_const).measurable
  have hterm (n : Fin d → ℤ) :
      ∫⁻ x in boxDomain 0 L, ‖h (toLpCont fun i ↦ x i + (n i : ℝ) * L i)‖ₑ =
        ∫⁻ y in B n, ‖h (toLpCont y)‖ₑ := by
    let shift : (Fin d → ℝ) → (Fin d → ℝ) := fun x i ↦ x i + (n i : ℝ) * L i
    have hmp : MeasurePreserving shift volume volume :=
      measurePreserving_add_right (volume : Measure (Fin d → ℝ)) (fun i ↦ (n i : ℝ) * L i)
    have hpre : shift ⁻¹' B n = boxDomain 0 L := by
      ext x; simp only [Set.mem_preimage, B, mem_boxDomain, shift, Pi.zero_apply]
      exact forall_congr' fun i ↦ by
        constructor <;> rintro ⟨a, b⟩ <;> exact ⟨by linarith, by linarith⟩
    rw [← hpre, ← setLIntegral_map (hBm n) hm_h hmp.measurable, hmp.map_eq]
  refine (lintegral_mono (g := fun x ↦ ∑' n : Fin d → ℤ,
      ‖h (toLpCont fun i ↦ x i + (n i : ℝ) * L i)‖ₑ) fun x ↦ by
    rw [perKernelOfSchwartz_def]; exact eNorm_tsum_le_tsum_eNorm).trans ?_
  have hts : (∫⁻ x in boxDomain 0 L, ∑' n : Fin d → ℤ,
      ‖h (toLpCont fun i ↦ x i + (n i : ℝ) * L i)‖ₑ) = ∑' n : Fin d → ℤ,
      ∫⁻ x in boxDomain 0 L, ‖h (toLpCont fun i ↦ x i + (n i : ℝ) * L i)‖ₑ :=
    lintegral_tsum fun n ↦ (hm_shift n).aemeasurable
  rw [hts, tsum_congr hterm, ← lintegral_iUnion hBm hdisj]
  exact (setLIntegral_le_lintegral _ _).trans_eq <|
    (PiLp.volume_preserving_toLp (Fin d)).lintegral_comp_emb
      (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding (fun y ↦ ‖h y‖ₑ)

/-- Scale- and box-independent `L¹` bound for dyadically rescaled kernels:
`∫ x in boxDomain 0 L, ‖perKernelOfSchwartz L (schwartzRescale j g) x‖ ≤ ∫ y, ‖g y‖`. -/
theorem integral_norm_perKernelOfSchwartz_rescale_le {L : Fin d → ℝ} (hL : ∀ i, 0 < L i)
    (j : ℤ) (g : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    ∫ x in boxDomain 0 L, ‖perKernelOfSchwartz L (schwartzRescale j g) x‖ ≤
      ∫ y : EuclideanSpace ℝ (Fin d), ‖g y‖ := by
  refine (integral_norm_perKernelOfSchwartz_le hL (schwartzRescale j g)).trans_eq ?_
  have h2j : (0 : ℝ) < (2 : ℝ) ^ j := zpow_pos two_pos j
  rw [show (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖schwartzRescale j g y‖) =
      fun y ↦ ((2 : ℝ) ^ j) ^ d * ‖g (((2 : ℝ) ^ j) • y)‖ from funext fun y ↦ by
        rw [schwartzRescale_apply, norm_smul, Real.norm_of_nonneg (pow_pos h2j d).le],
    integral_const_mul, Measure.integral_comp_smul volume (fun y ↦ ‖g y‖) ((2 : ℝ) ^ j),
    finrank_euclideanSpace_fin, smul_eq_mul, abs_inv, abs_of_pos (pow_pos h2j d),
    ← _root_.mul_assoc, mul_inv_cancel₀ (pow_pos h2j d).ne', one_mul]

/-- Scale- and box-independent `L¹(boxDomain 0 L)` bound in `ℝ≥0∞` for dyadically rescaled
kernels. -/
theorem eLpNorm_perKernelOfSchwartz_rescale_one_le {L : Fin d → ℝ} (hL : ∀ i, 0 < L i)
    (j : ℤ) (g : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    eLpNorm (perKernelOfSchwartz L (schwartzRescale j g)) 1 (volume.restrict (boxDomain 0 L)) ≤
      ENNReal.ofReal (∫ y : EuclideanSpace ℝ (Fin d), ‖g y‖) := by
  have hcont := continuous_perKernelOfSchwartz hL (schwartzRescale j g)
  rw [eLpNorm_one_eq_lintegral_eNorm hcont.aestronglyMeasurable,
    ← ofReal_integral_norm_eq_lintegral_eNorm (integrableOn_boxDomain_of_continuous L hcont)]
  exact ENNReal.ofReal_le_ofReal (integral_norm_perKernelOfSchwartz_rescale_le hL j g)

private theorem summable_inv_one_add_mul_abs_sq {a : ℝ} (ha : 0 < a) :
    Summable fun m : ℤ ↦ ((1 + a * |(m : ℝ)|) ^ 2)⁻¹ := by
  refine Summable.of_norm_bounded_eventually
    ((Real.summable_abs_int_rpow (b := 2) one_lt_two).mul_left (a ^ 2)⁻¹) ?_
  filter_upwards [eventually_cofinite_ne (0 : ℤ)] with m hm
  have hm0 : 0 < |(m : ℝ)| := abs_pos.2 (Int.cast_ne_zero.2 hm)
  rw [Real.norm_of_nonneg (by positivity)]
  refine (inv_anti₀ (by positivity) (by nlinarith [mul_pos ha hm0] :
    a ^ 2 * |(m : ℝ)| ^ 2 ≤ (1 + a * |(m : ℝ)|) ^ 2)).trans_eq ?_
  rw [mul_inv, ← Real.rpow_natCast |(m : ℝ)| 2, ← Real.rpow_neg hm0.le]; push_cast; rfl

private theorem summable_fin_prod_nonneg :
    ∀ {m : ℕ} {f : Fin m → ℤ → ℝ}, (∀ i n, 0 ≤ f i n) → (∀ i, Summable (f i)) →
      Summable fun n : Fin m → ℤ ↦ ∏ i : Fin m, f i (n i)
  | 0, _, _, _ => Summable.of_finite
  | m + 1, f, hnn, hf => by
    have ih := summable_fin_prod_nonneg (f := fun i : Fin m ↦ f i.succ)
      (fun i n ↦ hnn i.succ n) (fun i ↦ hf i.succ)
    rw [← (Fin.consEquiv (fun _ : Fin (m + 1) ↦ ℤ)).summable_iff]
    exact ((hf 0).mul_of_nonneg ih (fun n ↦ hnn 0 n)
      (fun k ↦ Finset.prod_nonneg fun i _ ↦ hnn i.succ (k i))).congr fun p ↦ by
      simp [Fin.prod_univ_succ]

/-- Isotropic `L∞` kernel bound for dyadically rescaled kernels: for `L = fun _ ↦ L₀` (`L₀ > 0`)
and `c₀ ≤ 2^j * L₀` (`c₀ > 0`), `‖perKernelOfSchwartz L (schwartzRescale j g) x‖ ≤ C * (2^j)^d`
with `C > 0` depending only on `d, g, c₀`. -/
theorem exists_norm_perKernelOfSchwartz_rescale_le (d : ℕ)
    (g : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) {c₀ : ℝ} (hc₀ : 0 < c₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ {L₀ : ℝ}, 0 < L₀ → ∀ {j : ℤ}, c₀ ≤ (2 : ℝ) ^ j * L₀ →
      ∀ x : Fin d → ℝ,
        ‖perKernelOfSchwartz (fun _ : Fin d ↦ L₀) (schwartzRescale j g) x‖ ≤
          C * ((2 : ℝ) ^ j) ^ d := by
  let M : ℝ := 2 ^ (2 * d) *
    (Finset.Iic (2 * d, 0)).sup (fun m ↦ SchwartzMap.seminorm ℝ m.1 m.2) g
  have hM (z : EuclideanSpace ℝ (Fin d)) : (1 + ‖z‖) ^ (2 * d) * ‖g z‖ ≤ M := by
    simpa using SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ)
      (m := (2 * d, 0)) (k := 2 * d) (n := 0) le_rfl le_rfl g z
  let f1d : ℤ → ℝ := fun m ↦ ((1 + (c₀ / 2) * |(m : ℝ)|) ^ 2)⁻¹
  let S : ℝ := ∑' n : Fin d → ℤ, ∏ i : Fin d, f1d (n i)
  have hS_sum : Summable fun n : Fin d → ℤ ↦ ∏ i : Fin d, f1d (n i) :=
    summable_fin_prod_nonneg (fun _ _ ↦ by positivity) fun _ ↦
      summable_inv_one_add_mul_abs_sq (half_pos hc₀)
  have hM_nn : 0 ≤ M := (norm_nonneg (g 0)).trans (by simpa using hM 0)
  have hS_nn : 0 ≤ S := tsum_nonneg fun _ ↦ Finset.prod_nonneg fun _ _ ↦ by positivity
  refine ⟨M * S + 1, by positivity, fun {L₀} hL₀ {j} hjL x ↦ ?_⟩
  have h2j : (0 : ℝ) < (2 : ℝ) ^ j := zpow_pos two_pos j
  let m : Fin d → ℤ := fun i ↦ round (x i / L₀); let y : Fin d → ℝ := fun i ↦ x i - (m i : ℝ) * L₀
  have hy (i : Fin d) : |y i| ≤ L₀ / 2 := by
    rw [show y i = (x i / L₀ - (m i : ℝ)) * L₀ by simp only [y]; field_simp [hL₀.ne'],
      abs_mul, abs_of_pos hL₀]; nlinarith [abs_sub_round (x i / L₀)]
  rw [show perKernelOfSchwartz (fun _ : Fin d ↦ L₀) (schwartzRescale j g) x =
      perKernelOfSchwartz (fun _ : Fin d ↦ L₀) (schwartzRescale j g) y by
    conv_lhs => rw [show x = fun i ↦ y i + (m i : ℝ) * L₀ from funext fun i ↦ by simp [y]]
    exact perKernelOfSchwartz_periodic _ _ y m, perKernelOfSchwartz_def]
  have hsumm := summable_norm_perKernelOfSchwartz (fun _ ↦ hL₀) (schwartzRescale j g) y
  have hterm (n : Fin d → ℤ) :
      ‖schwartzRescale j g ((WithLp.equiv 2 (Fin d → ℝ)).symm fun i ↦ y i + (n i : ℝ) * L₀)‖ ≤
        ((2 : ℝ) ^ j) ^ d * (M * ∏ i : Fin d, f1d (n i)) := by
    let z : EuclideanSpace ℝ (Fin d) :=
      ((2 : ℝ) ^ j) • (WithLp.equiv 2 (Fin d → ℝ)).symm fun i ↦ y i + (n i : ℝ) * L₀
    have hcoord (i : Fin d) : (c₀ / 2) * |(n i : ℝ)| ≤ ‖z‖ := by
      refine le_trans ?_ (PiLp.norm_apply_le z i)
      change _ ≤ |(2 : ℝ) ^ j * (y i + (n i : ℝ) * L₀)|; rw [abs_mul, abs_of_pos h2j]
      rcases eq_or_ne (n i) 0 with hni | hni
      · rw [hni, Int.cast_zero, abs_zero, MulZeroClass.mul_zero]; positivity
      · have h1 : (1 : ℝ) ≤ |(n i : ℝ)| := by exact_mod_cast (Int.one_le_abs hni : 1 ≤ |n i|)
        have hrev := abs_sub_abs_le_abs_sub ((n i : ℝ) * L₀) (-y i)
        rw [sub_neg_eq_add, add_comm ((n i : ℝ) * L₀) (y i), abs_neg, abs_mul,
          abs_of_pos hL₀] at hrev
        have hyi := hy i
        calc c₀ / 2 * |(n i : ℝ)| ≤ ((2 : ℝ) ^ j * L₀) / 2 * |(n i : ℝ)| := by gcongr
          _ = (2 : ℝ) ^ j * (|(n i : ℝ)| * L₀ / 2) := by ring
          _ ≤ (2 : ℝ) ^ j * |y i + (n i : ℝ) * L₀| := by gcongr; nlinarith
    have hprod_le : (∏ i : Fin d, (1 + (c₀ / 2) * |(n i : ℝ)|) ^ 2) ≤ (1 + ‖z‖) ^ (2 * d) :=
      (Finset.prod_le_prod₀ (g := fun _ ↦ (1 + ‖z‖) ^ 2)
        (fun _ _ ↦ by positivity) fun i _ ↦ by gcongr; exact hcoord i).trans_eq
        (by rw [Finset.prod_const, Finset.card_fin, ← pow_mul, _root_.mul_comm 2 d])
    have hgz : ‖g z‖ ≤ M * ∏ i : Fin d, f1d (n i) := by
      have hgm : ‖g z‖ * (∏ i : Fin d, (1 + (c₀ / 2) * |(n i : ℝ)|) ^ 2) ≤ M := by
        rw [_root_.mul_comm]
        exact (mul_le_mul_of_nonneg_right hprod_le (norm_nonneg _)).trans (hM z)
      refine ((le_mul_inv_iff₀ (Finset.prod_pos fun _ _ ↦ by positivity)).2 hgm).trans_eq ?_
      congr 1; rw [← Finset.prod_inv_distrib]
    rw [schwartzRescale_apply, norm_smul, Real.norm_of_nonneg (pow_pos h2j d).le]
    exact mul_le_mul_of_nonneg_left hgz (pow_pos h2j d).le
  refine (norm_tsum_le_tsum_norm hsumm).trans <|
    (hsumm.tsum_le_tsum hterm ((hS_sum.mul_left M).mul_left (((2 : ℝ) ^ j) ^ d))).trans ?_
  rw [tsum_mul_left, tsum_mul_left, _root_.mul_comm]; gcongr; linarith

/-- Isotropic `L∞(boxDomain 0 L)` bound in `ℝ≥0∞` for dyadically rescaled kernels. -/
theorem exists_eLpNorm_perKernelOfSchwartz_rescale_top_le (d : ℕ)
    (g : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) {c₀ : ℝ} (hc₀ : 0 < c₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ {L₀ : ℝ}, 0 < L₀ → ∀ {j : ℤ}, c₀ ≤ (2 : ℝ) ^ j * L₀ →
      eLpNorm (perKernelOfSchwartz (fun _ : Fin d ↦ L₀) (schwartzRescale j g)) ⊤
          (volume.restrict (boxDomain 0 (fun _ : Fin d ↦ L₀))) ≤
        ENNReal.ofReal (C * ((2 : ℝ) ^ j) ^ d) := by
  obtain ⟨C, hC, hbd⟩ := exists_norm_perKernelOfSchwartz_rescale_le d g hc₀
  refine ⟨C, hC, fun {L₀} hL₀ {j} hjL ↦ ?_⟩
  rw [eLpNorm_exponent_top (continuous_perKernelOfSchwartz (fun _ ↦ hL₀) _).aestronglyMeasurable]
  exact eLpNormEssSup_le_of_ae_bound (Eventually.of_forall (hbd hL₀ hjL))

end PoissonAndKernelBounds

/-! ### 2. Periodic Box Convolution, Translation Invariance, and Young's Inequality -/

section ConvolutionAndYoung

open scoped Convolution

variable {d : ℕ}

/-- Periodic box convolution `(K * f)(x) = ∫ y in boxDomain 0 L, K (x - y) * f y`. -/
def boxConv (L : Fin d → ℝ) (K f : (Fin d → ℝ) → ℂ) (x : Fin d → ℝ) : ℂ :=
  ∫ y in boxDomain 0 L, K (fun i ↦ x i - y i) * f y

theorem boxConv_def (L : Fin d → ℝ) (K f : (Fin d → ℝ) → ℂ) (x : Fin d → ℝ) :
    boxConv L K f x = ∫ y in boxDomain 0 L, K (fun i ↦ x i - y i) * f y := by rfl

/-- Periodicity of `boxConv L K f` when `K` is `∏ i, L i ℤ`-periodic. -/
theorem boxConv_periodic (L : Fin d → ℝ) {K : (Fin d → ℝ) → ℂ}
    (hK : ∀ z (m : Fin d → ℤ), K (fun i ↦ z i + (m i : ℝ) * L i) = K z)
    (f : (Fin d → ℝ) → ℂ) (x : Fin d → ℝ) (m : Fin d → ℤ) :
    boxConv L K f (fun i ↦ x i + (m i : ℝ) * L i) = boxConv L K f x := by
  simp only [boxConv_def]
  refine setIntegral_congr_fun (measurableSet_boxDomain 0 L) fun y _ ↦ ?_
  rw [show (fun i ↦ x i + (m i : ℝ) * L i - y i) =
      fun i ↦ (x i - y i) + (m i : ℝ) * L i from funext fun i ↦ by ring, hK]

/-- Continuity of `boxConv L K f` when `K` is continuous and `f` is integrable on
`boxDomain 0 L`. -/
theorem continuous_boxConv {L : Fin d → ℝ} {K f : (Fin d → ℝ) → ℂ} (hK : Continuous K)
    (hf : Integrable f (volume.restrict (boxDomain 0 L))) : Continuous (boxConv L K f) := by
  let μ := volume.restrict (boxDomain 0 L); rw [continuous_iff_continuousAt]; intro x₀
  obtain ⟨M, hM⟩ := (isCompact_univ_pi fun _ ↦ isCompact_Icc).exists_bound_of_continuousOn
    (s := Set.univ.pi fun i ↦ Set.Icc (x₀ i - 1 - L i) (x₀ i + 1)) hK.continuousOn
  refine continuousAt_of_dominated (μ := μ) (bound := fun y ↦ M * ‖f y‖)
    (Eventually.of_forall fun _ ↦ (hK.comp (continuous_const.sub continuous_id)
      ).aestronglyMeasurable.mul hf.aestronglyMeasurable) ?_ (hf.norm.const_mul M)
    (Eventually.of_forall fun y ↦
      ((hK.comp (continuous_id.sub continuous_const)).mul_const (f y)).continuousAt)
  filter_upwards [Metric.ball_mem_nhds x₀ zero_lt_one] with x hx
  refine (ae_restrict_mem (measurableSet_boxDomain 0 L)).mono fun y hy ↦ ?_
  rw [norm_mul]; refine mul_le_mul_of_nonneg_right (hM _ fun i _ ↦ ?_) (norm_nonneg _)
  have hxi := abs_lt.1 ((norm_le_pi_norm (x - x₀) i).trans_lt (mem_ball_iff_norm.1 hx))
  have hyi := mem_boxDomain.1 hy i; simp only [Pi.sub_apply, Pi.zero_apply] at hxi hyi
  exact ⟨by linarith, by linarith⟩

private def boxToTorus0 (L : Fin d → ℝ) (x : Fin d → ℝ) : UnitAddTorus (Fin d) :=
  fun j ↦ ((x j / L j : ℝ) : UnitAddCircle)

private def torusToBox0 (L : Fin d → ℝ) (z : UnitAddTorus (Fin d)) : Fin d → ℝ :=
  fun j ↦ L j * (AddCircle.equivIoc (1 : ℝ) 0 (z j) : ℝ)

private theorem boxToTorus0_sub (L x y : Fin d → ℝ) :
    boxToTorus0 L (fun i ↦ x i - y i) = boxToTorus0 L x - boxToTorus0 L y := by
  ext j; simp [boxToTorus0, sub_div, QuotientAddGroup.mk_sub]

private theorem boxToTorus0_torusToBox0 {L : Fin d → ℝ} (hL : ∀ j, 0 < L j)
    (z : UnitAddTorus (Fin d)) : boxToTorus0 L (torusToBox0 L z) = z := by
  ext j; simp only [boxToTorus0, torusToBox0, mul_div_cancel_left₀ _ (hL j).ne']
  exact AddCircle.coe_equivIoc

private theorem torusToBox0_boxToTorus0_of_mem {L x : Fin d → ℝ} (hL : ∀ j, 0 < L j)
    (hx : x ∈ boxDomain 0 L) : torusToBox0 L (boxToTorus0 L x) = x := by
  ext j; have hx' := mem_boxDomain.1 hx j
  have ht : x j / L j ∈ Set.Ioc (0 : ℝ) (0 + 1) := by
    rw [zero_add]; exact ⟨div_pos hx'.1 (hL j), ((div_lt_one (hL j)).2 hx'.2).le⟩
  simp only [torusToBox0, boxToTorus0]
  rw [AddCircle.equivIoc_coe_of_mem ht, mul_div_cancel₀ _ (hL j).ne']

private theorem apply_torusToBox0_boxToTorus0_of_periodic {E : Type*} {L : Fin d → ℝ}
    (hL : ∀ j, 0 < L j) {g : (Fin d → ℝ) → E}
    (hg : ∀ z (m : Fin d → ℤ), g (fun i ↦ z i + (m i : ℝ) * L i) = g z) (x : Fin d → ℝ) :
    g (torusToBox0 L (boxToTorus0 L x)) = g x := by
  let y := torusToBox0 L (boxToTorus0 L x)
  obtain ⟨m, hm⟩ := TauCeti.UnitAddTorus.coe_eq_coe_iff.1
    (boxToTorus0_torusToBox0 hL (boxToTorus0 L x))
  conv_rhs => rw [show x = fun j ↦ y j + (m j : ℝ) * L j from funext fun j ↦ by
    have hmj := congrFun hm j; simp only [Pi.add_apply] at hmj
    rw [← div_mul_cancel₀ (x j) (hL j).ne', hmj, _root_.add_mul, div_mul_cancel₀ _ (hL j).ne'],
    hg y m]

private theorem isFiniteMeasure_coord0 {L₀ : ℝ} (hL₀ : 0 < L₀) :
    IsFiniteMeasure ((ENNReal.ofReal L₀)⁻¹ • (volume.restrict (Set.Ioo 0 L₀) : Measure ℝ)) :=
  ⟨by simp only [smul_apply, Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero, smul_eq_mul]
      rw [ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 hL₀).ne' ENNReal.ofReal_ne_top]
      exact ENNReal.one_lt_top⟩

private theorem measurePreserving_coord0 {L₀ : ℝ} (hL₀ : 0 < L₀) :
    MeasurePreserving (fun t : ℝ ↦ ((t / L₀ : ℝ) : UnitAddCircle))
      ((ENNReal.ofReal L₀)⁻¹ • volume.restrict (Set.Ioo 0 L₀))
      (volume : Measure UnitAddCircle) := by
  have hm : Measurable (fun t : ℝ ↦ L₀⁻¹ * t) := measurable_const.mul measurable_id
  have h1 : MeasurePreserving (fun t : ℝ ↦ L₀⁻¹ * t)
      ((ENNReal.ofReal L₀)⁻¹ • volume.restrict (Set.Ioo 0 L₀))
      (volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc]; refine ⟨hm, ?_⟩
    have hpre : (fun t : ℝ ↦ L₀⁻¹ * t) ⁻¹' Set.Ioc (0 : ℝ) 1 = Set.Ioc 0 L₀ := by
      ext t; simp only [Set.mem_preimage, Set.mem_Ioc]
      exact ⟨fun ⟨a, b⟩ ↦ ⟨by nlinarith [inv_pos.2 hL₀],
          by simpa [mul_inv_cancel_left₀ hL₀.ne'] using mul_le_mul_of_nonneg_left b hL₀.le⟩,
        fun ⟨a, b⟩ ↦ ⟨mul_pos (inv_pos.2 hL₀) a, (inv_mul_le_iff₀ hL₀).2 (by simpa using b)⟩⟩
    rw [Measure.map_smul (hf := hm.aemeasurable), ← hpre,
      ← Measure.restrict_map hm measurableSet_Ioc, Real.map_volume_mul_left (inv_ne_zero hL₀.ne'),
      inv_inv, abs_of_pos hL₀, Measure.restrict_smul, smul_smul,
      ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 hL₀).ne' ENNReal.ofReal_ne_top, one_smul]
  have h2 := UnitAddCircle.measurePreserving_mk (0 : ℝ); rw [zero_add] at h2
  convert h2.comp h1 using 1; ext t; simp [div_eq_inv_mul]

private theorem measurePreserving_boxToTorus0 {L : Fin d → ℝ} (hL : ∀ j, 0 < L j) :
    MeasurePreserving (boxToTorus0 L)
      ((ENNReal.ofReal (boxVol L))⁻¹ • volume.restrict (boxDomain 0 L))
      (volume : Measure (UnitAddTorus (Fin d))) := by
  have := fun j ↦ isFiniteMeasure_coord0 (hL j)
  have hpi : (ENNReal.ofReal (boxVol L))⁻¹ • volume.restrict (boxDomain 0 L) =
      Measure.pi fun j ↦ (ENNReal.ofReal (L j))⁻¹ • volume.restrict (Set.Ioo 0 (L j)) := by
    symm; refine Measure.pi_eq fun s hs ↦ ?_
    rw [smul_apply, Measure.restrict_apply (MeasurableSet.univ_pi hs), boxDomain_def,
      ← Set.pi_inter_distrib, volume_pi_pi, boxVol_eq_prod hL,
      ENNReal.ofReal_prod_of_nonneg fun j _ ↦ (hL j).le,
      ENNReal.prod_inv_distrib fun _ _ _ _ _ ↦ Or.inr ENNReal.ofReal_ne_top, smul_eq_mul,
      ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ ↦ by
      simp only [smul_apply, Measure.restrict_apply (hs j), smul_eq_mul, Pi.zero_apply]
  rw [hpi, volume_pi]
  exact measurePreserving_pi _ (fun _ : Fin d ↦ (volume : Measure UnitAddCircle))
    (fun j ↦ measurePreserving_coord0 (hL j))

private theorem measurePreserving_torusToBox0 {L : Fin d → ℝ} (hL : ∀ j, 0 < L j) :
    MeasurePreserving (torusToBox0 L) (volume : Measure (UnitAddTorus (Fin d)))
      ((ENNReal.ofReal (boxVol L))⁻¹ • volume.restrict (boxDomain 0 L)) := by
  let μ₀ := (ENNReal.ofReal (boxVol L))⁻¹ • volume.restrict (boxDomain 0 L)
  have hm_bt : Measurable (boxToTorus0 L) :=
    Measurable.of_eval fun j ↦ AddCircle.measurable_mk'.comp ((measurable_pi_apply j).div_const _)
  have hm_tb : Measurable (torusToBox0 L) := Measurable.of_eval fun j ↦ measurable_const.mul <|
    measurable_subtype_coe.comp <| (AddCircle.measurableEquivIoc (1 : ℝ) 0).measurable.comp
      (measurable_pi_apply j)
  have hae : (torusToBox0 L ∘ boxToTorus0 L) =ᵐ[μ₀] id :=
    ((Measure.ae_ennreal_smul_measure_iff (ENNReal.inv_ne_zero.2 ENNReal.ofReal_ne_top)).2
      (ae_restrict_mem (measurableSet_boxDomain 0 L))).mono fun _ hx ↦
        torusToBox0_boxToTorus0_of_mem hL hx
  refine ⟨hm_tb, ?_⟩
  rw [← (measurePreserving_boxToTorus0 hL).map_eq, Measure.map_map hm_tb hm_bt,
    Measure.map_congr hae, Measure.map_id]

private theorem integral_comp_measurePreserving {α β G : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [NormedAddCommGroup G] [NormedSpace ℝ G] {μ : Measure α} {ν : Measure β}
    {φ : α → β} (hmp : MeasurePreserving φ μ ν) {f : β → G} (hf : AEStronglyMeasurable f ν) :
    ∫ x, f (φ x) ∂μ = ∫ y, f y ∂ν := by
  rw [← hmp.map_eq, ← integral_map hmp.measurable.aemeasurable (hmp.map_eq ▸ hf)]

private theorem measurePreserving_wrap_of_torus {L : Fin d → ℝ} (hL : ∀ j, 0 < L j)
    {ψ : UnitAddTorus (Fin d) → UnitAddTorus (Fin d)} (hψ : MeasurePreserving ψ volume volume) :
    MeasurePreserving (fun y ↦ torusToBox0 L (ψ (boxToTorus0 L y)))
      (volume.restrict (boxDomain 0 L)) (volume.restrict (boxDomain 0 L)) := by
  have hsmul := ((measurePreserving_torusToBox0 hL).comp
    (hψ.comp (measurePreserving_boxToTorus0 hL))).smul_measure (ENNReal.ofReal (boxVol L))
  rwa [smul_smul, ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.2 (boxVol_pos L)).ne'
    ENNReal.ofReal_ne_top, one_smul] at hsmul

/-- Periodicity-preserving translation invariance of box integrals on `boxDomain 0 L`:
`∫ y in boxDomain 0 L, g (x - y) = ∫ z in boxDomain 0 L, g z`. -/
theorem setIntegral_boxDomain_periodic_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : Fin d → ℝ} (hL : ∀ i, 0 < L i) {g : (Fin d → ℝ) → E}
    (hg_per : ∀ z (m : Fin d → ℤ), g (fun i ↦ z i + (m i : ℝ) * L i) = g z)
    (hg_meas : AEStronglyMeasurable g (volume.restrict (boxDomain 0 L))) (x : Fin d → ℝ) :
    ∫ y in boxDomain 0 L, g (fun i ↦ x i - y i) = ∫ z in boxDomain 0 L, g z := by
  rw [show (fun y ↦ g (fun i ↦ x i - y i)) =
      fun y ↦ g (torusToBox0 L (boxToTorus0 L x - boxToTorus0 L y)) from funext fun y ↦ by
        rw [← boxToTorus0_sub, apply_torusToBox0_boxToTorus0_of_periodic hL hg_per]]
  exact integral_comp_measurePreserving (measurePreserving_wrap_of_torus hL
    (Measure.measurePreserving_sub_left (volume : Measure (UnitAddTorus (Fin d)))
      (boxToTorus0 L x))) hg_meas

private theorem exists_norm_le_of_continuous_periodic {L : Fin d → ℝ} (hL : ∀ i, 0 < L i)
    {K : (Fin d → ℝ) → ℂ} (hK_cont : Continuous K)
    (hK_per : ∀ z (m : Fin d → ℤ), K (fun i ↦ z i + (m i : ℝ) * L i) = K z) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z : Fin d → ℝ, ‖K z‖ ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_univ_pi fun _ ↦ isCompact_Icc).exists_bound_of_continuousOn
    (s := Set.univ.pi fun i ↦ Set.Icc (0 : ℝ) (L i)) hK_cont.continuousOn
  refine ⟨max M 0, le_max_right _ _, fun z ↦ ?_⟩
  rw [← apply_torusToBox0_boxToTorus0_of_periodic hL hK_per z]
  refine (hM _ fun i _ ↦ ?_).trans (le_max_left _ _)
  have hIoc := (AddCircle.equivIoc (1 : ℝ) 0 (boxToTorus0 L z i)).2
  simp only [Set.mem_Ioc, zero_add] at hIoc
  exact ⟨mul_nonneg (hL i).le hIoc.1.le, mul_le_of_le_one_right (hL i).le hIoc.2⟩

/-- Fourier coefficient multiplication law for periodic convolution:
`boxFourierCoeff 0 L (boxConv L K f) k =
boxVol L * boxFourierCoeff 0 L K k * boxFourierCoeff 0 L f k`. -/
theorem boxFourierCoeff_boxConv {L : Fin d → ℝ} (hL : ∀ i, 0 < L i) {K f : (Fin d → ℝ) → ℂ}
    (hK_cont : Continuous K)
    (hK_per : ∀ z (m : Fin d → ℤ), K (fun i ↦ z i + (m i : ℝ) * L i) = K z)
    (hf_int : Integrable f (volume.restrict (boxDomain 0 L))) (k : Fin d → ℤ) :
    boxFourierCoeff 0 L (boxConv L K f) k =
      ((boxVol L : ℝ) : ℂ) * boxFourierCoeff 0 L K k * boxFourierCoeff 0 L f k := by
  let μ := volume.restrict (boxDomain 0 L)
  have : IsFiniteMeasure μ := isFiniteMeasure_boxDomain hL
  obtain ⟨M, _, hM⟩ := exists_norm_le_of_continuous_periodic hL hK_cont hK_per
  let F : (Fin d → ℝ) × (Fin d → ℝ) → ℂ := fun p ↦
    K (fun i ↦ p.1 i - p.2 i) * f p.2 * starRingEnd ℂ (boxChar 0 L k p.1)
  have hF_int : Integrable F (μ.prod μ) :=
    ((integrable_const M : Integrable (fun _ : Fin d → ℝ ↦ M) μ).mul_prod hf_int.norm).mono'
      (((hK_cont.comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable.mul
        (hf_int.aestronglyMeasurable.comp_quasiMeasurePreserving
          Measure.quasiMeasurePreserving_snd)).mul (Complex.continuous_conj.comp
            ((continuous_boxChar 0 L k).comp continuous_fst)).aestronglyMeasurable)
      (Eventually.of_forall fun p ↦ by
        simp only [F, norm_mul, Complex.norm_conj, norm_boxChar, mul_one]
        exact mul_le_mul_of_nonneg_right (hM _) (norm_nonneg _))
  rw [boxFourierCoeff_def, show (∫ x, boxConv L K f x * starRingEnd ℂ (boxChar 0 L k x) ∂μ) =
      ∫ x, ∫ y, F (x, y) ∂μ ∂μ from integral_congr_ae (Eventually.of_forall fun _ ↦ by
        dsimp only [boxConv, F]; rw [← integral_mul_const]),
    integral_integral_swap (f := fun x y ↦ F (x, y)) hF_int]
  have hsub_char (x y : Fin d → ℝ) : starRingEnd ℂ (boxChar 0 L k x) =
      starRingEnd ℂ (boxChar 0 L k (fun i ↦ x i - y i)) * starRingEnd ℂ (boxChar 0 L k y) := by
    rw [boxChar_def, boxChar_def, boxChar_def, ← map_mul, ← Complex.exp_add]; congr 2
    rw [← _root_.mul_add, ← Complex.ofReal_add]; congr 2; rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by simp only [Pi.zero_apply, sub_zero]; ring
  have hinner_y (y : Fin d → ℝ) : (∫ x, F (x, y) ∂μ) =
      (f y * starRingEnd ℂ (boxChar 0 L k y)) *
        ∫ z, K z * starRingEnd ℂ (boxChar 0 L k z) ∂μ := by
    rw [show (fun x ↦ F (x, y)) = fun x ↦ (f y * starRingEnd ℂ (boxChar 0 L k y)) *
          (K (fun i ↦ x i - y i) * starRingEnd ℂ (boxChar 0 L k (fun i ↦ x i - y i))) from
        funext fun x ↦ by dsimp only [F]; rw [hsub_char x y]; ring, integral_const_mul]
    congr 1; let G : (Fin d → ℝ) → ℂ := fun z ↦ K z * starRingEnd ℂ (boxChar 0 L k z)
    have hG_per : ∀ z (m : Fin d → ℤ), G (fun i ↦ z i + (m i : ℝ) * L i) = G z := fun z m ↦ by
      dsimp only [G]; rw [hK_per z m]; congr 2; simpa only [Pi.zero_apply, sub_zero] using
        boxChar_periodic (a := (0 : Fin d → ℝ)) (b := L) (fun j ↦ by simpa using hL j) k z m
    rw [show (fun x ↦ G (fun i ↦ x i - y i)) = fun x ↦
        G (torusToBox0 L (boxToTorus0 L x - boxToTorus0 L y)) from funext fun x ↦ by
          rw [← boxToTorus0_sub, apply_torusToBox0_boxToTorus0_of_periodic hL hG_per]]
    exact integral_comp_measurePreserving (measurePreserving_wrap_of_torus hL
      (measurePreserving_sub_right (volume : Measure (UnitAddTorus (Fin d))) (boxToTorus0 L y)))
      (hK_cont.mul (Complex.continuous_conj.comp (continuous_boxChar 0 L k))).aestronglyMeasurable
  have hL0 : (fun i ↦ L i - (0 : Fin d → ℝ) i) = L := funext fun i ↦ sub_zero (L i)
  have hV : ((boxVol L : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (boxVol_pos L).ne'
  simp_rw [hinner_y, integral_mul_const]; rw [boxFourierCoeff_def, boxFourierCoeff_def, hL0]
  dsimp only [μ]
  rw [_root_.mul_comm (∫ y in boxDomain 0 L, f y * starRingEnd ℂ (boxChar 0 L k y))]
  field_simp [hV]

/-- Fourier coefficient multiplication law for `boxConv L K (eval 0 L u)` (`s > d / 2`). -/
theorem boxFourierCoeff_boxConv_eval {L : Fin d → ℝ} (hL : ∀ i, 0 < L i) {K : (Fin d → ℝ) → ℂ}
    (hK_cont : Continuous K)
    (hK_per : ∀ z (m : Fin d → ℤ), K (fun i ↦ z i + (m i : ℝ) * L i) = K z)
    {s : ℝ} (hs : (d : ℝ) / 2 < s) (u : PeriodicBoxSobolev (fun j ↦ L j - (0 : Fin d → ℝ) j) s)
    (k : Fin d → ℤ) :
    boxFourierCoeff 0 L (boxConv L K (eval 0 L u)) k =
      ((boxVol L : ℝ) : ℂ) * boxFourierCoeff 0 L K k * u.coeff k := by
  have : IsFiniteMeasure (volume.restrict (boxDomain 0 L)) := isFiniteMeasure_boxDomain hL
  have hf_int : Integrable (eval 0 L u) (volume.restrict (boxDomain 0 L)) :=
    Integrable.of_bound (continuous_eval 0 L hs u).aestronglyMeasurable
      (embeddingConst (fun j ↦ L j - (0 : Fin d → ℝ) j) s * ‖u‖)
      (Eventually.of_forall fun x ↦ by simpa using norm_eval_le 0 L hs u x)
  rw [boxFourierCoeff_boxConv hL hK_cont hK_per hf_int k, boxFourierCoeff_eval 0 L hL hs u k]

/-- `Lʳ` interpolation between `L¹` and `L∞` for `1 ≤ r ≤ ∞`. -/
theorem eLpNorm_le_top_rpow_mul_one_rpow {α E : Type*} {mα : MeasurableSpace α} {μ : Measure α}
    [TopologicalSpace E] [ContinuousENorm E] (f : α → E) {r : ℝ≥0∞} (hr : 1 ≤ r) :
    eLpNorm f r μ ≤ eLpNorm f ⊤ μ ^ (1 - r.toReal⁻¹) * eLpNorm f 1 μ ^ r.toReal⁻¹ := by
  by_cases hf : AEStronglyMeasurable f μ
  swap
  · simp only [eLpNorm_of_not_aestronglyMeasurable hf]
    rcases eq_or_ne r ⊤ with rfl | hr_top
    · simp
    · rcases eq_or_lt_of_le hr with rfl | hr_lt1
      · simp
      · have hr_gt1 : 1 < r.toReal := by simpa using ENNReal.toReal_strict_mono hr_top hr_lt1
        have h1 : 0 < 1 - r.toReal⁻¹ := sub_pos.2 (inv_lt_one_of_one_lt₀ hr_gt1)
        have h2 : 0 < r.toReal⁻¹ := inv_pos.2 (zero_lt_one.trans hr_gt1)
        simp [ENNReal.top_rpow_of_pos h1, ENNReal.top_rpow_of_pos h2]
  rcases eq_or_ne r ⊤ with rfl | hr_top
  · simp
  rcases eq_or_lt_of_le hr with rfl | hr_lt1
  · simp
  have hr_gt1 : 1 < r.toReal := by simpa using ENNReal.toReal_strict_mono hr_top hr_lt1
  have hr_pos : 0 < r.toReal := zero_lt_one.trans hr_gt1
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (zero_lt_one.trans hr_lt1).ne' hr_top hf,
    eLpNorm_one_eq_lintegral_eNorm hf, eLpNorm_exponent_top hf, one_div]
  have hint : ∫⁻ x, ‖f x‖ₑ ^ r.toReal ∂μ ≤
      eLpNormEssSup f μ ^ (r.toReal - 1) * ∫⁻ x, ‖f x‖ₑ ∂μ := by
    rw [← lintegral_const_mul'' _ hf.eNorm]
    refine lintegral_mono_ae ((eNorm_ae_le_eLpNormEssSup f μ).mono fun x hx ↦ ?_)
    calc ‖f x‖ₑ ^ r.toReal
        = ‖f x‖ₑ ^ (r.toReal - 1 + 1) := by ring_nf
      _ = ‖f x‖ₑ ^ (r.toReal - 1) * ‖f x‖ₑ := by
          rw [ENNReal.rpow_add_of_nonneg _ _ (sub_nonneg.2 hr_gt1.le) zero_le_one, ENNReal.rpow_one]
      _ ≤ eLpNormEssSup f μ ^ (r.toReal - 1) * ‖f x‖ₑ :=
          mul_le_mul_of_nonneg_right (ENNReal.rpow_le_rpow hx (sub_nonneg.2 hr_gt1.le)) zero_le
  refine (ENNReal.rpow_le_rpow hint (inv_nonneg.2 hr_pos.le)).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.2 hr_pos.le), ← ENNReal.rpow_mul,
    show (r.toReal - 1) * r.toReal⁻¹ = 1 - r.toReal⁻¹ by field_simp [hr_pos.ne']]

/-- **Periodic Young's Convolution Inequality** on `boxDomain 0 L`:
for `1 ≤ p, r ≤ ∞` with `p⁻¹ + r⁻¹ = 1 + q⁻¹`, `eLpNorm (boxConv L K f) q μ ≤ eLpNorm K r μ *`
`eLpNorm f p μ` (`μ = volume.restrict (boxDomain 0 L)`). -/
theorem eLpNorm_boxConv_le {L : Fin d → ℝ} (hL : ∀ i, 0 < L i) {K f : (Fin d → ℝ) → ℂ}
    (hK_per : ∀ z (m : Fin d → ℤ), K (fun i ↦ z i + (m i : ℝ) * L i) = K z)
    (hK_meas : AEStronglyMeasurable K (volume.restrict (boxDomain 0 L)))
    (hf_meas : AEStronglyMeasurable f (volume.restrict (boxDomain 0 L)))
    {p q r : ℝ≥0∞} (hp : 1 ≤ p) (hr : 1 ≤ r) (hpqr : p⁻¹ + r⁻¹ = 1 + q⁻¹) :
    eLpNorm (boxConv L K f) q (volume.restrict (boxDomain 0 L)) ≤
      eLpNorm K r (volume.restrict (boxDomain 0 L)) *
        eLpNorm f p (volume.restrict (boxDomain 0 L)) := by
  let μ := volume.restrict (boxDomain 0 L); let V := boxVol L; have hV_pos : 0 < V := boxVol_pos L
  let V_enn := ENNReal.ofReal V; have hV_ne0 : V_enn ≠ 0 := (ENNReal.ofReal_pos.2 hV_pos).ne'
  let μ₀ : Measure (UnitAddTorus (Fin d)) := volume
  let Kt := K ∘ torusToBox0 L; let ft := f ∘ torusToBox0 L
  have hmp_to := measurePreserving_boxToTorus0 hL
  have hmp_from := measurePreserving_torusToBox0 hL
  have hKt_meas : AEStronglyMeasurable Kt μ₀ :=
    (hK_meas.smul_measure _).comp_quasiMeasurePreserving hmp_from.quasiMeasurePreserving
  have hft_meas : AEStronglyMeasurable ft μ₀ :=
    (hf_meas.smul_measure _).comp_quasiMeasurePreserving hmp_from.quasiMeasurePreserving
  let mulCLM : ℂ →L[ℂ] ℂ →L[ℂ] ℂ := ContinuousLinearMap.mul ℂ ℂ
  have hconv_eq : boxConv L K f = V • ((ft ⋆[mulCLM, μ₀] Kt) ∘ boxToTorus0 L) := by
    ext x
    have heq_on : (fun y ↦ K (fun i ↦ x i - y i) * f y) =ᵐ[μ]
        fun y ↦ ft (boxToTorus0 L y) * Kt (boxToTorus0 L x - boxToTorus0 L y) :=
      (ae_restrict_mem (measurableSet_boxDomain 0 L)).mono fun y hy ↦ by
        dsimp only [ft, Kt, Function.comp_apply]
        rw [torusToBox0_boxToTorus0_of_mem hL hy, ← boxToTorus0_sub,
          apply_torusToBox0_boxToTorus0_of_periodic hL hK_per, _root_.mul_comm]
    calc boxConv L K f x
        = ∫ y, ft (boxToTorus0 L y) * Kt (boxToTorus0 L x - boxToTorus0 L y) ∂μ :=
          integral_congr_ae heq_on
      _ = V • ∫ y, ft (boxToTorus0 L y) * Kt (boxToTorus0 L x - boxToTorus0 L y) ∂(V_enn⁻¹ • μ) :=
          by rw [integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofReal hV_pos.le,
            smul_inv_smul₀ hV_pos.ne']
      _ = V • ∫ z, ft z * Kt (boxToTorus0 L x - z) ∂μ₀ := by
          congr 1; exact integral_comp_measurePreserving hmp_to (hft_meas.mul
            (hKt_meas.comp_quasiMeasurePreserving
              (Measure.measurePreserving_sub_left μ₀ (boxToTorus0 L x)).quasiMeasurePreserving))
  have hscale (h : UnitAddTorus (Fin d) → ℂ) (hh : AEStronglyMeasurable h μ₀) (t : ℝ≥0∞) :
      eLpNorm (h ∘ boxToTorus0 L) t μ = V_enn ^ t.toReal⁻¹ * eLpNorm h t μ₀ := by
    conv_lhs => rw [show μ = V_enn • (V_enn⁻¹ • μ) by
      rw [smul_smul, ENNReal.mul_inv_cancel hV_ne0 ENNReal.ofReal_ne_top, one_smul]]
    rw [eLpNorm_smul_measure_of_ne_zero hV_ne0, one_div, ENNReal.toReal_inv, smul_eq_mul,
      eLpNorm_comp_measurePreserving hh hmp_to]
  have hLHS : eLpNorm (boxConv L K f) q μ =
      V_enn * V_enn ^ q.toReal⁻¹ * eLpNorm (ft ⋆[mulCLM, μ₀] Kt) q μ₀ := by
    rw [hconv_eq, eLpNorm_const_smul, Real.eNorm_eq_ofReal hV_pos.le,
      hscale _ (hft_meas.convolution mulCLM hKt_meas) q, ← _root_.mul_assoc]
  have hK_eq : eLpNorm K r μ = V_enn ^ r.toReal⁻¹ * eLpNorm Kt r μ₀ := by
    conv_lhs => rw [show K = Kt ∘ boxToTorus0 L from funext fun z ↦
      (apply_torusToBox0_boxToTorus0_of_periodic hL hK_per z).symm]
    exact hscale Kt hKt_meas r
  have hf_eq : eLpNorm f p μ = V_enn ^ p.toReal⁻¹ * eLpNorm ft p μ₀ := by
    rw [eLpNorm_congr_ae (show f =ᵐ[μ] ft ∘ boxToTorus0 L from
      (ae_restrict_mem (measurableSet_boxDomain 0 L)).mono fun y hy ↦ by
        dsimp only [ft, Function.comp_apply]; rw [torusToBox0_boxToTorus0_of_mem hL hy])]
    exact hscale ft hft_meas p
  have hyoung' : eLpNorm (ft ⋆[mulCLM, μ₀] Kt) q μ₀ ≤ eLpNorm Kt r μ₀ * eLpNorm ft p μ₀ := by
    have hmul_le_one : ‖mulCLM‖ₑ ≤ 1 := by
      rw [← eNorm_one (G := ℝ)]
      exact eNorm_le_iff_norm_le.2 (by rw [norm_one]; exact ContinuousLinearMap.opNorm_mul_le ℂ ℂ)
    refine (eLpNorm_convolution_le_of_inv_add_inv_eq mulCLM hp hr hpqr hft_meas hKt_meas).trans ?_
    rw [_root_.mul_comm (‖mulCLM‖ₑ * eLpNorm ft p μ₀) (eLpNorm Kt r μ₀)]
    exact mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_right hmul_le_one zero_le).trans_eq (one_mul _)) zero_le
  have hexp : 1 + q.toReal⁻¹ = p.toReal⁻¹ + r.toReal⁻¹ := by
    have hp1 : p⁻¹ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (ENNReal.inv_le_one.2 hp)
    have hr1 : r⁻¹ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (ENNReal.inv_le_one.2 hr)
    have hq1 : q⁻¹ ≠ ⊤ := fun hq ↦ by
      simp only [hq, add_top] at hpqr; exact absurd hpqr (ENNReal.add_ne_top.2 ⟨hp1, hr1⟩)
    have htr := congrArg ENNReal.toReal hpqr
    rw [ENNReal.toReal_add hp1 hr1, ENNReal.toReal_add ENNReal.one_ne_top hq1,
      ENNReal.toReal_one, ENNReal.toReal_inv, ENNReal.toReal_inv, ENNReal.toReal_inv] at htr
    exact htr.symm
  have hV_eq : V_enn * V_enn ^ q.toReal⁻¹ = V_enn ^ r.toReal⁻¹ * V_enn ^ p.toReal⁻¹ := by
    nth_rw 1 [← ENNReal.rpow_one V_enn]
    rw [← ENNReal.rpow_add_of_nonneg _ _ zero_le_one (by positivity), hexp,
      ENNReal.rpow_add_of_nonneg _ _ (by positivity) (by positivity), _root_.mul_comm]
  rw [hLHS, hV_eq]
  refine (mul_le_mul_of_nonneg_left hyoung' zero_le).trans_eq ?_
  dsimp only [μ] at hK_eq hf_eq; rw [hK_eq, hf_eq]; ring

end ConvolutionAndYoung

end PeriodicBox
