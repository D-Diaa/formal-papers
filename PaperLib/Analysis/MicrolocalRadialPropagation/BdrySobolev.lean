module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import PaperLib.Analysis.MicrolocalRadialPropagation.AgmonFourier
public import PaperLib.Analysis.MicrolocalRadialPropagation.DiffeoSobolev
public import PaperLib.Analysis.MicrolocalRadialPropagation.OperatorAlgebra

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Geometry.Manifold.PartitionOfUnity
import PaperLib.Analysis.MicrolocalRadialPropagation.CoordDiffOp
import TauCeti.Analysis.Distribution.TemperedDistribution.SmulLeft
import TauCeti.Analysis.Sobolev.BesselPotential.Rellich
import TauCeti.Geometry.Manifold.PartitionOfUnity.Square
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Volume

/-!
# Boundary Sobolev Spaces, Rellich Compactness, and Hilbert-Adjoint Duality

Sobolev spaces $H^r(M)$ on a compact smooth boundaryless Riemannian $n$-manifold $M$ (specialized
to $M = \partial X$ for Melrose's $\mathrm{b}$-calculus), constructed via a finite quadratic smooth
partition of unity weighted by the square root of the Riemannian chart volume density:

1. **Bessel sesquilinear duality**: complex conjugation `conjSchwartz` / `conjBessel`, exact
   sesquilinear pairing `besselPairing s : H^{-s}(E, ℂ) → H^s(E, ℂ) → ℂ`, and the
   $\mathbb{C}$-linear Riesz-duality equivalence `besselRieszEquiv s : H^{-s}(E, ℂ) ≃ₗᵢ[ℂ] H^s`.
2. **Closed-manifold chart covers and localization**: `ClosedChartCover` (finite quadratic smooth
   partition of unity $\sum_i \psi_i^2 = 1$ subordinate to charts), volume-weighted localization
   `closedLocSchwartz`, reconstruction `closedReconSmooth`, exact $L^2$-pairing identity, and
   bounded transition operators via `compLocalDiffeoCLM`.
3. **Closed-manifold Sobolev spaces $H^r(M)$**: `ClosedSobolevSpace`, dense injective smooth
   embedding `embedClosedSmooth`, compact Rellich inclusions `isCompactOperator_closedSobolevIncl`,
   continuous reconstruction `closedReconCLM`, Hilbert-adjoint intertwiner `closedDualIntertwiner`,
   and the exact formal-adjoint intertwining theorem `adjoint_eq_closedDualIntertwiner_comp`.
-/

@[expose] public section

open scoped ContDiff FourierTransform InnerProductSpace Manifold Topology SchwartzMap
  BesselPotentialSpace
open Bundle MeasureTheory Set

noncomputable section

namespace Microlocal

/-! ### Section 1: Haar Scaling Factor, `PiLp` Coordinate Inclusion, and Sesquilinear Duality -/

section BesselSesqui

/-- Isometric coordinate inclusion `E i →L[ℂ] PiLp 2 E` for a finite family of normed spaces. -/
def piLpSingleCLM {ι : Type*} [Fintype ι] [DecidableEq ι]
    (E : ι → Type*) [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℂ (E i)] (i : ι) :
    E i →L[ℂ] PiLp 2 E :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ WithLp.toLp 2 fun j ↦ if h : j = i then h ▸ x else 0
      map_add' := fun x y ↦ by
        ext j
        by_cases h : j = i
        · subst h; simp
        · simp [h]
      map_smul' := fun c x ↦ by
        ext j
        by_cases h : j = i
        · subst h; simp
        · simp [h] }
    1
    (fun x ↦ by
      rw [one_mul]
      have hsq : ‖WithLp.toLp 2 (fun j ↦ if h : j = i then h ▸ x else (0 : E j))‖ ^ 2 =
          ‖x‖ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2, Finset.sum_eq_single i]
        · simp
        · intro j _ hj; simp [hj]
        · intro hi; exact (hi (Finset.mem_univ i)).elim
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      nlinarith [norm_nonneg (WithLp.toLp 2 (fun j ↦ if h : j = i then h ▸ x else (0 : E j))),
        norm_nonneg x])

@[simp] lemma piLpSingleCLM_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (E : ι → Type*) [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℂ (E i)]
    (i j : ι) (x : E i) :
    piLpSingleCLM E i x j = if h : j = i then h ▸ x else 0 := rfl

/-- Positive real scaling factor relating `(Module.finBasis ℝ (CoordinateSpace d)).addHaar` to
`volume` on `TauCeti.CoordinateSpace d`. -/
def finBasisVolumeFactor (d : ℕ) : ℝ :=
  (Measure.addHaarScalarFactor
    (Module.finBasis ℝ (TauCeti.CoordinateSpace d)).addHaar
    (volume : Measure (TauCeti.CoordinateSpace d)) : ℝ)

lemma finBasisVolumeFactor_pos (d : ℕ) : 0 < finBasisVolumeFactor d := by
  let μ := (Module.finBasis ℝ (TauCeti.CoordinateSpace d)).addHaar
  have hnn : 0 ≤ finBasisVolumeFactor d := NNReal.coe_nonneg _
  refine lt_of_le_of_ne hnn fun h0 ↦ ?_
  have hfac : Measure.addHaarScalarFactor μ (volume : Measure (TauCeti.CoordinateSpace d)) = 0 :=
    NNReal.coe_injective h0.symm
  have hμ0 : μ = 0 := by
    rw [Measure.isAddLeftInvariant_eq_smul μ volume, hfac, zero_smul]
  have hpos : 0 < μ Set.univ := isOpen_univ.measure_pos μ Set.univ_nonempty
  rw [hμ0] at hpos
  exact lt_irrefl 0 hpos

private lemma setIntegral_finBasis_addHaar_aux {d : ℕ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (m₁ m₂ : MeasurableSpace (EuclideanSpace ℝ (Fin d)))
    (hb₁ : @BorelSpace (EuclideanSpace ℝ (Fin d)) _ m₁)
    (hb₂ : @BorelSpace (EuclideanSpace ℝ (Fin d)) _ m₂)
    (s : Set (EuclideanSpace ℝ (Fin d))) (f : EuclideanSpace ℝ (Fin d) → E) :
    (let _ : MeasurableSpace (EuclideanSpace ℝ (Fin d)) := m₁
     let _ : BorelSpace (EuclideanSpace ℝ (Fin d)) := hb₁
     ∫ z in s, f z ∂(Module.finBasis ℝ (EuclideanSpace ℝ (Fin d))).addHaar) =
    (let _ : MeasurableSpace (EuclideanSpace ℝ (Fin d)) := m₂
     let _ : BorelSpace (EuclideanSpace ℝ (Fin d)) := hb₂
     ∫ z in s, f z ∂(Module.finBasis ℝ (EuclideanSpace ℝ (Fin d))).addHaar) := by
  have heq : m₁ = m₂ := hb₁.measurable_eq.trans hb₂.measurable_eq.symm
  subst heq
  have hbm : hb₁ = hb₂ := Subsingleton.elim _ _
  subst hbm
  rfl

lemma setIntegral_finBasis_addHaar {d : ℕ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Set (EuclideanSpace ℝ (Fin d))) (f : EuclideanSpace ℝ (Fin d) → E) :
    (let _ : MeasurableSpace (EuclideanSpace ℝ (Fin d)) := TauCeti.extChartAtMeasurableSpaceE
     let _ : BorelSpace (EuclideanSpace ℝ (Fin d)) := TauCeti.extChartAtBorelSpaceE
     ∫ z in s, f z ∂(Module.finBasis ℝ (EuclideanSpace ℝ (Fin d))).addHaar) =
      ∫ z : TauCeti.CoordinateSpace d in s, finBasisVolumeFactor d • f z := by
  rw [setIntegral_finBasis_addHaar_aux TauCeti.extChartAtMeasurableSpaceE inferInstance
      TauCeti.extChartAtBorelSpaceE inferInstance]
  dsimp only
  rw [Measure.isAddLeftInvariant_eq_smul
      (Module.finBasis ℝ (EuclideanSpace ℝ (Fin d))).addHaar
      (volume : Measure (TauCeti.CoordinateSpace d)),
    Measure.restrict_smul, integral_smul_nnreal_measure, NNReal.smul_def, ← integral_smul]
  rfl

section ConjSchwartz

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Pointwise complex conjugation on complex-valued Schwartz functions. -/
def conjSchwartz : 𝓢(E, ℂ) →L[ℝ] 𝓢(E, ℂ) :=
  SchwartzMap.postcompCLM (𝕜 := ℝ) Complex.conjCLE.toContinuousLinearMap

@[simp] lemma conjSchwartz_apply (f : 𝓢(E, ℂ)) (x : E) :
    conjSchwartz f x = starRingEnd ℂ (f x) := rfl

lemma conjSchwartz_conjSchwartz (f : 𝓢(E, ℂ)) : conjSchwartz (conjSchwartz f) = f := by
  ext x
  simp

lemma conjSchwartz_smul (c : ℂ) (f : 𝓢(E, ℂ)) :
    conjSchwartz (c • f) = starRingEnd ℂ c • conjSchwartz f := by
  ext x
  simp

end ConjSchwartz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

lemma fourier_conjSchwartz (f : 𝓢(E, ℂ)) (ξ : E) :
    𝓕 (conjSchwartz f) ξ = starRingEnd ℂ (𝓕 f (-ξ)) := by
  rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe, Real.fourier_eq,
    Real.fourier_eq, ← integral_conj]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  simp only [conjSchwartz_apply, inner_neg_right, neg_neg, Circle.smul_def, smul_eq_mul, map_mul]
  congr 1
  rw [AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj]

lemma norm_toBessel_conjSchwartz (s : ℝ) (f : 𝓢(E, ℂ)) :
    ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 (conjSchwartz f)‖ =
      ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 f‖ := by
  have hsq : ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 (conjSchwartz f)‖ ^ 2 =
      ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 f‖ ^ 2 := by
    rw [norm_toBessel_sq_eq_integral, norm_toBessel_sq_eq_integral]
    have hchg : ∫ ξ : E, (1 + ‖ξ‖ ^ 2) ^ s * ‖𝓕 (conjSchwartz f) ξ‖ ^ 2 =
        ∫ ξ : E, (1 + ‖-ξ‖ ^ 2) ^ s * ‖𝓕 f (-ξ)‖ ^ 2 := by
      refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
      dsimp only
      rw [norm_neg, fourier_conjSchwartz, Complex.norm_conj]
    rw [hchg]
    exact MeasureTheory.integral_neg_eq_self (fun ξ : E ↦ (1 + ‖ξ‖ ^ 2) ^ s * ‖𝓕 f ξ‖ ^ 2) volume
  nlinarith [norm_nonneg (SchwartzMap.toBesselPotentialSpaceCLM s 2 (conjSchwartz f)),
    norm_nonneg (SchwartzMap.toBesselPotentialSpaceCLM s 2 f)]

/-- Real-linear isometric complex conjugation on $H^s(E, \mathbb{C})$. -/
def conjBessel (s : ℝ) : H^{s}(E, ℂ) →L[ℝ] H^{s}(E, ℂ) :=
  LinearMap.extendOfNorm
    (((SchwartzMap.toBesselPotentialSpaceCLM s 2).restrictScalars ℝ).toLinearMap.comp
      (conjSchwartz (E := E)).toLinearMap)
    ((SchwartzMap.toBesselPotentialSpaceCLM s 2).restrictScalars ℝ).toLinearMap

lemma conjBessel_toBessel (s : ℝ) (f : 𝓢(E, ℂ)) :
    conjBessel s (SchwartzMap.toBesselPotentialSpaceCLM s 2 f) =
      SchwartzMap.toBesselPotentialSpaceCLM s 2 (conjSchwartz f) := by
  unfold conjBessel
  exact LinearMap.extendOfNorm_eq
    (f := (((SchwartzMap.toBesselPotentialSpaceCLM s 2).restrictScalars ℝ).toLinearMap.comp
      (conjSchwartz (E := E)).toLinearMap))
    (e := ((SchwartzMap.toBesselPotentialSpaceCLM s 2).restrictScalars ℝ).toLinearMap)
    (SchwartzMap.denseRange_toBesselPotentialSpaceCLM (p := 2) s ENNReal.ofNat_ne_top)
    ⟨1, fun g ↦ by rw [one_mul]; exact (norm_toBessel_conjSchwartz s g).le⟩ f

lemma norm_conjBessel (s : ℝ) (u : H^{s}(E, ℂ)) : ‖conjBessel s u‖ = ‖u‖ := by
  have hdense := SchwartzMap.denseRange_toBesselPotentialSpaceCLM (E := E) (F := ℂ) (p := 2) s
    ENNReal.ofNat_ne_top
  exact congrFun (hdense.equalizer (conjBessel s).continuous.norm continuous_norm
    (funext fun f ↦ by
      simp only [Function.comp_apply, conjBessel_toBessel, norm_toBessel_conjSchwartz])) u

lemma conjBessel_smul (s : ℝ) (c : ℂ) (u : H^{s}(E, ℂ)) :
    conjBessel s (c • u) = starRingEnd ℂ c • conjBessel s u := by
  have hdense := SchwartzMap.denseRange_toBesselPotentialSpaceCLM (E := E) (F := ℂ) (p := 2) s
    ENNReal.ofNat_ne_top
  refine congrFun (hdense.equalizer
    ((conjBessel s).continuous.comp (continuous_const_smul c))
    ((conjBessel s).continuous.const_smul (starRingEnd ℂ c))
    (funext fun f ↦ ?_)) u
  simp only [Function.comp_apply, Pi.smul_apply, ← map_smul, conjBessel_toBessel, conjSchwartz_smul]

lemma conjBessel_conjBessel (s : ℝ) (u : H^{s}(E, ℂ)) : conjBessel s (conjBessel s u) = u := by
  have hdense := SchwartzMap.denseRange_toBesselPotentialSpaceCLM (E := E) (F := ℂ) (p := 2) s
    ENNReal.ofNat_ne_top
  refine congrFun (hdense.equalizer ((conjBessel s).continuous.comp (conjBessel s).continuous)
    continuous_id (funext fun f ↦ ?_)) u
  simp only [Function.comp_apply, id_eq, conjBessel_toBessel, conjSchwartz_conjSchwartz]

/-- Sesquilinear duality pairing $\langle w, u \rangle_{H^{-s}, H^s} = \int_E \overline{w}\, u$
extending the $L^2$ inner product, conjugate-linear in $w$ and linear in $u$. -/
def besselPairing (s : ℝ) (w : H^{-s}(E, ℂ)) (u : H^{s}(E, ℂ)) : ℂ :=
  scalarDualEquiv s (conjBessel (-s) w) u

lemma besselPairing_toBessel (s : ℝ) (w φ : 𝓢(E, ℂ)) :
    besselPairing s (SchwartzMap.toBesselPotentialSpaceCLM (-s) 2 w)
      (SchwartzMap.toBesselPotentialSpaceCLM s 2 φ) =
      ∫ x : E, starRingEnd ℂ (w x) * φ x := by
  rw [besselPairing, conjBessel_toBessel, scalarDualEquiv_toBesselPotentialSpaceCLM]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  exact mul_comm _ _

/-- Injectivity of `SchwartzMap.toBesselPotentialSpaceCLM s 2` on `𝓢(E, ℂ)`. -/
lemma toBesselPotentialSpaceCLM_injective (s : ℝ) :
    Function.Injective (SchwartzMap.toBesselPotentialSpaceCLM (E := E) (F := ℂ) s 2) := by
  intro f₁ f₂ h
  apply sub_eq_zero.mp
  let g : 𝓢(E, ℂ) := f₁ - f₂
  have h0 : SchwartzMap.toBesselPotentialSpaceCLM s 2 g = 0 := by
    change SchwartzMap.toBesselPotentialSpaceCLM s 2 (f₁ - f₂) = 0
    rw [map_sub, h, sub_self]
  have hint_c : ∫ x : E, starRingEnd ℂ (g x) * g x = 0 := by
    rw [← besselPairing_toBessel s g g, h0, besselPairing, map_zero]
  have h2 : Integrable (fun x : E ↦ ‖g x‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm (g.memLp 2 volume).aestronglyMeasurable).mp (g.memLp 2 volume)
  have hint_c_int : Integrable (fun x : E ↦ starRingEnd ℂ (g x) * g x) volume :=
    h2.mono' (g.continuous.star.mul g.continuous).aestronglyMeasurable
      (.of_forall fun x ↦ by simp [sq])
  have hint_r : ∫ x : E, ‖g x‖ ^ 2 = 0 := by
    have hre := congrArg Complex.reCLM hint_c
    rw [map_zero, ← Complex.reCLM.integral_comp_comm hint_c_int] at hre
    refine Eq.trans (integral_congr_ae (.of_forall fun x ↦ ?_)) hre
    simp only [Complex.reCLM_apply, Complex.sq_norm, Complex.normSq_apply, Complex.mul_re,
      Complex.conj_re, Complex.conj_im, neg_mul, sub_neg_eq_add]
  have hae : (fun x : E ↦ ‖g x‖ ^ 2) =ᵐ[volume] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun x ↦ sq_nonneg _) h2).mp hint_r
  have heq : (fun x : E ↦ ‖g x‖ ^ 2) = 0 :=
    ((g.continuous.norm.pow 2).ae_eq_iff_eq volume continuous_const).mp hae
  ext x
  have hx : ‖g x‖ ^ 2 = 0 := congrFun heq x
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hx)

lemma besselPairing_add_left (s : ℝ) (w₁ w₂ : H^{-s}(E, ℂ)) (u : H^{s}(E, ℂ)) :
    besselPairing s (w₁ + w₂) u = besselPairing s w₁ u + besselPairing s w₂ u := by
  simp only [besselPairing, map_add, add_apply]

lemma besselPairing_add_right (s : ℝ) (w : H^{-s}(E, ℂ)) (u₁ u₂ : H^{s}(E, ℂ)) :
    besselPairing s w (u₁ + u₂) = besselPairing s w u₁ + besselPairing s w u₂ := by
  simp only [besselPairing, map_add]

lemma besselPairing_smul_left (s : ℝ) (c : ℂ) (w : H^{-s}(E, ℂ)) (u : H^{s}(E, ℂ)) :
    besselPairing s (c • w) u = starRingEnd ℂ c * besselPairing s w u := by
  simp only [besselPairing, conjBessel_smul, map_smul, smul_apply, smul_eq_mul]

lemma besselPairing_smul_right (s : ℝ) (c : ℂ) (w : H^{-s}(E, ℂ)) (u : H^{s}(E, ℂ)) :
    besselPairing s w (c • u) = c * besselPairing s w u := by
  simp only [besselPairing, map_smul, smul_eq_mul]

lemma norm_besselPairing_le (s : ℝ) (w : H^{-s}(E, ℂ)) (u : H^{s}(E, ℂ)) :
    ‖besselPairing s w u‖ ≤ ‖w‖ * ‖u‖ := by
  calc ‖besselPairing s w u‖
      ≤ ‖scalarDualEquiv s (conjBessel (-s) w)‖ * ‖u‖ :=
        (scalarDualEquiv s (conjBessel (-s) w)).le_opNorm u
    _ = ‖w‖ * ‖u‖ := by rw [LinearIsometryEquiv.norm_map, norm_conjBessel]

lemma continuous_besselPairing_left (s : ℝ) (u : H^{s}(E, ℂ)) :
    Continuous fun w : H^{-s}(E, ℂ) ↦ besselPairing s w u :=
  ((ContinuousLinearMap.apply ℂ ℂ u).continuous.comp
    (scalarDualEquiv s).continuous).comp (conjBessel (-s)).continuous

lemma continuous_besselPairing_right (s : ℝ) (w : H^{-s}(E, ℂ)) :
    Continuous fun u : H^{s}(E, ℂ) ↦ besselPairing s w u :=
  (scalarDualEquiv s (conjBessel (-s) w)).continuous

/-- Complex-linear Riesz-duality isometry $H^{-s}(E, \mathbb{C}) \simeq_{\mathrm{li}}
H^s(E, \mathbb{C})$ realizing `besselPairing s` via the Hilbert inner product of $H^s$. -/
def besselRieszEquiv (s : ℝ) : H^{-s}(E, ℂ) ≃ₗᵢ[ℂ] H^{s}(E, ℂ) :=
  { toFun := fun w ↦ (InnerProductSpace.toDual ℂ H^{s}(E, ℂ)).symm
      (scalarDualEquiv s (conjBessel (-s) w))
    invFun := fun u ↦ conjBessel (-s)
      ((scalarDualEquiv s).symm (InnerProductSpace.toDual ℂ H^{s}(E, ℂ) u))
    left_inv := fun w ↦ by
      simp only [LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.symm_apply_apply,
        conjBessel_conjBessel]
    right_inv := fun u ↦ by
      simp only [conjBessel_conjBessel, LinearIsometryEquiv.apply_symm_apply,
        LinearIsometryEquiv.symm_apply_apply]
    map_add' := fun w₁ w₂ ↦ by simp only [map_add]
    map_smul' := fun c w ↦ by
      simp only [conjBessel_smul, map_smul, map_smulₛₗ, RingHom.id_apply, starRingEnd_self_apply]
    norm_map' := fun w ↦ by
      change ‖(InnerProductSpace.toDual ℂ H^{s}(E, ℂ)).symm
        (scalarDualEquiv s (conjBessel (-s) w))‖ = ‖w‖
      rw [LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map, norm_conjBessel] }

lemma inner_besselRieszEquiv (s : ℝ) (w : H^{-s}(E, ℂ)) (u : H^{s}(E, ℂ)) :
    ⟪besselRieszEquiv s w, u⟫_ℂ = besselPairing s w u := by
  change (InnerProductSpace.toDual ℂ H^{s}(E, ℂ))
      ((InnerProductSpace.toDual ℂ H^{s}(E, ℂ)).symm (scalarDualEquiv s (conjBessel (-s) w))) u = _
  rw [LinearIsometryEquiv.apply_symm_apply]
  rfl

lemma besselPairing_symm_toBessel (s : ℝ) (u : H^{s}(E, ℂ)) (w : H^{s}(E, ℂ)) :
    besselPairing s ((besselRieszEquiv s).symm u) w = ⟪u, w⟫_ℂ := by
  rw [← inner_besselRieszEquiv, LinearIsometryEquiv.apply_symm_apply]

end BesselSesqui

/-! ### Section 2: Finite Quadratic Chart Cover and Localization on a Closed Manifold -/

section ClosedManifold

universe u

/-- A finite quadratic smooth partition of unity $\sum_i \psi_i^2 = 1$ subordinate to coordinate
charts on a smooth $n$-manifold without boundary $M$. -/
structure ClosedChartCover (n : ℕ) (M : Type u) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] where
  /-- Number of charts in the finite cover. -/
  count : ℕ
  /-- Chart basepoints covering $M$. -/
  center : Fin count → M
  /-- Smooth nonnegative partition cutoffs whose squares sum to $1$. -/
  cutoff : Fin count → C^∞⟮𝓡 n, M; ℝ⟯
  /-- Nonnegativity of each cutoff. -/
  cutoff_nonneg : ∀ i y, 0 ≤ cutoff i y
  /-- Support subordination: $\mathrm{tsupport}(\psi_i) \subseteq U_{\alpha_i}$. -/
  tsupport_cutoff_subset : ∀ i,
    tsupport (cutoff i : M → ℝ) ⊆ (chartAt (EuclideanSpace ℝ (Fin n)) (center i)).source
  /-- Quadratic partition of unity: $\sum_i \psi_i(y)^2 = 1$. -/
  sum_cutoff_sq : ∀ y : M, ∑ i : Fin count, (cutoff i y) ^ 2 = 1

/-- Every compact Hausdorff smooth $n$-manifold admits a finite quadratic smooth chart cover. -/
theorem exists_closedChartCover {n : ℕ} (M : Type u) [TopologicalSpace M] [T2Space M]
    [CompactSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] : Nonempty (ClosedChartCover n M) := by
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover
    (fun x : M ↦ (chartAt (EuclideanSpace ℝ (Fin n)) x).source)
    (fun x ↦ (chartAt (EuclideanSpace ℝ (Fin n)) x).open_source)
    (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, mem_chart_source _ x⟩)
  let eFin : s ≃ Fin s.card := s.equivFin
  let ctr : Fin s.card → M := fun i ↦ (eFin.symm i).1
  have hcov : Set.univ ⊆ ⋃ i : Fin s.card, (chartAt (EuclideanSpace ℝ (Fin n)) (ctr i)).source := by
    intro x hx
    have hx' := hs hx
    simp only [Set.mem_iUnion] at hx' ⊢
    rcases hx' with ⟨y, hy, hxy⟩
    exact ⟨eFin ⟨y, hy⟩, by simpa [ctr] using hxy⟩
  obtain ⟨ρ, hρ_sub⟩ := SmoothPartitionOfUnity.exists_isSubordinate (𝓡 n) isClosed_univ
    (fun i : Fin s.card ↦ (chartAt (EuclideanSpace ℝ (Fin n)) (ctr i)).source)
    (fun i ↦ (chartAt (EuclideanSpace ℝ (Fin n)) (ctr i)).open_source) hcov
  refine ⟨{
    count := s.card
    center := ctr
    cutoff := fun i ↦ ρ.sqrtNormalized i
    cutoff_nonneg := fun i y ↦ ρ.sqrtNormalized_nonneg i y
    tsupport_cutoff_subset := fun i ↦ hρ_sub.tsupport_sqrtNormalized_subset i
    sum_cutoff_sq := fun y ↦ by
      have h := ρ.sum_sq_sqrtNormalized_eq_one (Set.mem_univ y)
      rwa [finsum_eq_sum_of_fintype] at h }⟩

section ClosedInner

variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [RiemannianBundle (fun y : M ↦ TangentSpace (𝓡 n) y)]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) (fun y : M ↦ TangentSpace (𝓡 n) y)]

/-- $L^2$ inner product $\int_M \overline{g}\, h\, dV_M$ on $C^\infty(M; \mathbb{C})$. -/
def closedInner (g h : C^∞⟮𝓡 n, M; 𝓘(ℝ, ℂ), ℂ⟯) : ℂ :=
  let _ : IsManifold (𝓡 n) 1 M := IsManifold.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
  ∫ y : M, starRingEnd ℂ (g y) * h y ∂TauCeti.riemannianVolume (𝓡 n) M

lemma closedInner_conj_symm (g h : C^∞⟮𝓡 n, M; 𝓘(ℝ, ℂ), ℂ⟯) :
    starRingEnd ℂ (closedInner g h) = closedInner h g := by
  simp only [closedInner, ← integral_conj, map_mul, starRingEnd_self_apply, mul_comm]

end ClosedInner

section ClosedCharts

variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]

/-- Compact image of `tsupport (cov.cutoff i)` inside the target of chart `i`. -/
def closedChartCompact (cov : ClosedChartCover n M) (i : Fin cov.count) :
    Set (TauCeti.CoordinateSpace n) :=
  chartAt (EuclideanSpace ℝ (Fin n)) (cov.center i) '' tsupport (cov.cutoff i : M → ℝ)

lemma closedChartCompact_subset_target (cov : ClosedChartCover n M) (i : Fin cov.count) :
    closedChartCompact cov i ⊆ (chartAt (EuclideanSpace ℝ (Fin n)) (cov.center i)).target := by
  rintro _ ⟨y, hy, rfl⟩
  exact (chartAt (EuclideanSpace ℝ (Fin n)) (cov.center i)).map_source
    (cov.tsupport_cutoff_subset i hy)

lemma isCompact_closedChartCompact [CompactSpace M] (cov : ClosedChartCover n M)
    (i : Fin cov.count) : IsCompact (closedChartCompact cov i) :=
  (isClosed_tsupport _).isCompact.image_of_continuousOn
    ((chartAt (EuclideanSpace ℝ (Fin n)) (cov.center i)).continuousOn.mono
      (cov.tsupport_cutoff_subset i))

variable [RiemannianBundle (fun y : M ↦ TangentSpace (𝓡 n) y)]

/-- Positive smooth volume density in chart `i` normalized to `volume` on `CoordinateSpace n`. -/
def closedChartDensity (cov : ClosedChartCover n M) (i : Fin cov.count)
    (z : TauCeti.CoordinateSpace n) : ℝ :=
  let _ : IsManifold (𝓡 n) 1 M := IsManifold.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
  finBasisVolumeFactor n *
    TauCeti.chartVolumeDensity (I := 𝓡 n) (cov.center i)
      ((chartAt (EuclideanSpace ℝ (Fin n)) (cov.center i)).symm z)

lemma closedChartDensity_pos (cov : ClosedChartCover n M) (i : Fin cov.count)
    {z : TauCeti.CoordinateSpace n}
    (hz : z ∈ (chartAt (EuclideanSpace ℝ (Fin n)) (cov.center i)).target) :
    0 < closedChartDensity cov i z := by
  let _ : IsManifold (𝓡 n) 1 M := IsManifold.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
  refine mul_pos (finBasisVolumeFactor_pos n) ?_
  refine TauCeti.chartVolumeDensity_pos (I := 𝓡 n) (cov.center i) ?_
  simpa using (chartAt (EuclideanSpace ℝ (Fin n)) (cov.center i)).map_target hz

/-- Volume-weighted chart localization of $g \in C^\infty(M; \mathbb{C})$ in chart `i`. -/
def closedLocFun (cov : ClosedChartCover n M) (i : Fin cov.count)
    (g : C^∞⟮𝓡 n, M; 𝓘(ℝ, ℂ), ℂ⟯) : TauCeti.CoordinateSpace n → ℂ :=
  (chartAt (EuclideanSpace ℝ (Fin n)) (cov.center i)).target.indicator fun z ↦
    ((cov.cutoff i ((chartAt (EuclideanSpace ℝ (Fin n)) (cov.center i)).symm z) *
      √(closedChartDensity cov i z) : ℝ) : ℂ) *
      g ((chartAt (EuclideanSpace ℝ (Fin n)) (cov.center i)).symm z)

lemma closedLocFun_apply_of_mem (cov : ClosedChartCover n M) (i : Fin cov.count)
    (g : C^∞⟮𝓡 n, M; 𝓘(ℝ, ℂ), ℂ⟯) {z : TauCeti.CoordinateSpace n}
    (hz : z ∈ (chartAt (EuclideanSpace ℝ (Fin n)) (cov.center i)).target) :
    closedLocFun cov i g z = ((cov.cutoff i ((chartAt (EuclideanSpace ℝ (Fin n))
      (cov.center i)).symm z) * √(closedChartDensity cov i z) : ℝ) : ℂ) *
      g ((chartAt (EuclideanSpace ℝ (Fin n)) (cov.center i)).symm z) := Set.indicator_of_mem hz _

lemma closedLocFun_apply_of_notMem (cov : ClosedChartCover n M) (i : Fin cov.count)
    (g : C^∞⟮𝓡 n, M; 𝓘(ℝ, ℂ), ℂ⟯) {z : TauCeti.CoordinateSpace n}
    (hz : z ∉ (chartAt (EuclideanSpace ℝ (Fin n)) (cov.center i)).target) :
    closedLocFun cov i g z = 0 := Set.indicator_of_notMem hz _

lemma closedLocFun_eq_zero_of_notMem (cov : ClosedChartCover n M) (i : Fin cov.count)
    (g : C^∞⟮𝓡 n, M; 𝓘(ℝ, ℂ), ℂ⟯) {z : TauCeti.CoordinateSpace n}
    (hz : z ∉ closedChartCompact cov i) : closedLocFun cov i g z = 0 := by
  by_cases ht : z ∈ (chartAt (EuclideanSpace ℝ (Fin n)) (cov.center i)).target
  · have hy : (chartAt (EuclideanSpace ℝ (Fin n)) (cov.center i)).symm z ∉
        tsupport (cov.cutoff i : M → ℝ) := fun hmem ↦
      hz ⟨_, hmem, (chartAt (EuclideanSpace ℝ (Fin n)) (cov.center i)).right_inv ht⟩
    simp [closedLocFun, Set.indicator_of_mem ht, image_eq_zero_of_notMem_tsupport hy]
  · exact Set.indicator_of_notMem ht _

/-- Reconstruction of a smooth function on $M$ from a chart Schwartz function $w$ in chart `i`. -/
def closedReconFunVal (cov : ClosedChartCover n M) (i : Fin cov.count)
    (w : 𝓢(TauCeti.CoordinateSpace n, ℂ)) : M → ℂ :=
  (chartAt (EuclideanSpace ℝ (Fin n)) (cov.center i)).source.indicator fun y ↦
    ((cov.cutoff i y * (√(closedChartDensity cov i
      (chartAt (EuclideanSpace ℝ (Fin n)) (cov.center i) y)))⁻¹ : ℝ) : ℂ) *
      w (chartAt (EuclideanSpace ℝ (Fin n)) (cov.center i) y)

lemma closedReconFunVal_apply_of_mem (cov : ClosedChartCover n M) (i : Fin cov.count)
    (w : 𝓢(TauCeti.CoordinateSpace n, ℂ)) {y : M}
    (hy : y ∈ (chartAt (EuclideanSpace ℝ (Fin n)) (cov.center i)).source) :
    closedReconFunVal cov i w y = ((cov.cutoff i y * (√(closedChartDensity cov i
      (chartAt (EuclideanSpace ℝ (Fin n)) (cov.center i) y)))⁻¹ : ℝ) : ℂ) *
      w (chartAt (EuclideanSpace ℝ (Fin n)) (cov.center i) y) := Set.indicator_of_mem hy _

lemma closedReconFunVal_apply_of_notMem (cov : ClosedChartCover n M) (i : Fin cov.count)
    (w : 𝓢(TauCeti.CoordinateSpace n, ℂ)) {y : M}
    (hy : y ∉ (chartAt (EuclideanSpace ℝ (Fin n)) (cov.center i)).source) :
    closedReconFunVal cov i w y = 0 := Set.indicator_of_notMem hy _

lemma hasCompactSupport_closedLocFun [CompactSpace M] (cov : ClosedChartCover n M)
    (i : Fin cov.count) (g : C^∞⟮𝓡 n, M; 𝓘(ℝ, ℂ), ℂ⟯) :
    HasCompactSupport (closedLocFun cov i g) :=
  HasCompactSupport.intro (isCompact_closedChartCompact cov i) fun _ hz ↦
    closedLocFun_eq_zero_of_notMem cov i g hz

lemma tsupport_closedLocFun_subset [CompactSpace M] (cov : ClosedChartCover n M)
    (i : Fin cov.count) (g : C^∞⟮𝓡 n, M; 𝓘(ℝ, ℂ), ℂ⟯) :
    tsupport (closedLocFun cov i g) ⊆ closedChartCompact cov i :=
  closure_minimal (fun _ hz ↦ by
    by_contra hnot; exact hz (closedLocFun_eq_zero_of_notMem cov i g hnot))
    (isCompact_closedChartCompact cov i).isClosed

variable [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
  (fun y : M ↦ TangentSpace (𝓡 n) y)]

lemma contDiffOn_closedChartDensity (cov : ClosedChartCover n M) (i : Fin cov.count) :
    ContDiffOn ℝ ∞ (closedChartDensity cov i)
      (chartAt (EuclideanSpace ℝ (Fin n)) (cov.center i)).target := by
  let _ : IsManifold (𝓡 n) (∞ + 1) M := by simpa using ‹IsManifold (𝓡 n) ∞ M›
  have hvol := TauCeti.contMDiffOn_chartVolumeDensity (I := 𝓡 n) (n := ∞) (cov.center i)
  have hbase : (trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n))
      (cov.center i)).baseSet = (chartAt (EuclideanSpace ℝ (Fin n)) (cov.center i)).source := by
    simp
  rw [hbase] at hvol
  have hsymm : ContMDiffOn (𝓡 n) (𝓡 n) ∞ (chartAt (EuclideanSpace ℝ (Fin n)) (cov.center i)).symm
      (chartAt (EuclideanSpace ℝ (Fin n)) (cov.center i)).target := by
    simpa [extChartAt] using contMDiffOn_extChartAt_symm (I := 𝓡 n) (n := ∞) (cov.center i)
  exact contDiffOn_const.mul (contMDiffOn_iff_contDiffOn.mp <| hvol.comp hsymm fun z hz ↦
    (chartAt (EuclideanSpace ℝ (Fin n)) (cov.center i)).map_target hz)

lemma contDiffOn_sqrt_closedChartDensity (cov : ClosedChartCover n M) (i : Fin cov.count) :
    ContDiffOn ℝ ∞ (fun z ↦ √(closedChartDensity cov i z))
      (chartAt (EuclideanSpace ℝ (Fin n)) (cov.center i)).target := fun z hz ↦
  (Real.contDiffAt_sqrt (closedChartDensity_pos cov i hz).ne').comp_contDiffWithinAt z
    (contDiffOn_closedChartDensity cov i z hz)

lemma contDiffOn_inv_sqrt_closedChartDensity (cov : ClosedChartCover n M) (i : Fin cov.count) :
    ContDiffOn ℝ ∞ (fun z ↦ (√(closedChartDensity cov i z))⁻¹)
      (chartAt (EuclideanSpace ℝ (Fin n)) (cov.center i)).target :=
  (contDiffOn_sqrt_closedChartDensity cov i).inv fun _z hz ↦
    (Real.sqrt_pos.mpr (closedChartDensity_pos cov i hz)).ne'

lemma contMDiff_closedReconFunVal (cov : ClosedChartCover n M) (i : Fin cov.count)
    (w : 𝓢(TauCeti.CoordinateSpace n, ℂ)) :
    ContMDiff (𝓡 n) 𝓘(ℝ, ℂ) ∞ (closedReconFunVal cov i w) := by
  let e := chartAt (EuclideanSpace ℝ (Fin n)) (cov.center i)
  have he : ContMDiffOn (𝓡 n) (𝓡 n) ∞ e e.source := by
    simpa [extChartAt] using contMDiffOn_extChartAt (I := 𝓡 n) (n := ∞) (x := cov.center i)
  have hinv : ContMDiffOn (𝓡 n) 𝓘(ℝ) ∞ (fun y ↦ (√(closedChartDensity cov i (e y)))⁻¹) e.source :=
    (contMDiffOn_iff_contDiffOn.mpr (contDiffOn_inv_sqrt_closedChartDensity cov i)).comp he
      fun y hy ↦ e.map_source hy
  have hmul : ContMDiffOn (𝓡 n) 𝓘(ℝ, ℂ) ∞ (closedReconFunVal cov i w) e.source :=
    (((Complex.ofRealCLM.contDiff.contMDiff.comp_contMDiffOn
        ((cov.cutoff i).contMDiff.contMDiffOn.mul hinv)).mul
        (w.smooth'.contMDiff.comp_contMDiffOn he)).congr fun y hy ↦ Set.indicator_of_mem hy _)
  intro y
  by_cases hy : y ∈ e.source
  · exact hmul.contMDiffAt (e.open_source.mem_nhds hy)
  · refine (contMDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq <| Filter.eventually_of_mem
      ((isClosed_tsupport (cov.cutoff i : M → ℝ)).isOpen_compl.mem_nhds fun hmem ↦
        hy (cov.tsupport_cutoff_subset i hmem)) fun y' hy' ↦ ?_
    by_cases hy's : y' ∈ e.source
    · simp [closedReconFunVal, image_eq_zero_of_notMem_tsupport hy']
    · exact Set.indicator_of_notMem hy's _

/-- Smooth chart reconstruction map $R_i w \in C^\infty(M; \mathbb{C})$. -/
def closedReconFunMap (cov : ClosedChartCover n M) (i : Fin cov.count)
    (w : 𝓢(TauCeti.CoordinateSpace n, ℂ)) : C^∞⟮𝓡 n, M; 𝓘(ℝ, ℂ), ℂ⟯ :=
  ⟨closedReconFunVal cov i w, contMDiff_closedReconFunVal cov i w⟩

/-- Chart reconstruction as a $\mathbb{C}$-linear map
$\mathcal{S}(\mathbb{R}^n, \mathbb{C}) \to C^\infty(M; \mathbb{C})$. -/
def closedReconFun (cov : ClosedChartCover n M) (i : Fin cov.count) :
    𝓢(TauCeti.CoordinateSpace n, ℂ) →ₗ[ℂ] C^∞⟮𝓡 n, M; 𝓘(ℝ, ℂ), ℂ⟯ where
  toFun := closedReconFunMap cov i
  map_add' w₁ w₂ := DFunLike.ext _ _ fun y ↦ by
    change closedReconFunVal cov i (w₁ + w₂) y =
      closedReconFunVal cov i w₁ y + closedReconFunVal cov i w₂ y
    by_cases hy : y ∈ (chartAt (EuclideanSpace ℝ (Fin n)) (cov.center i)).source
    · simp only [closedReconFunVal, Set.indicator_of_mem hy, add_apply, mul_add]
    · simp only [closedReconFunVal, Set.indicator_of_notMem hy, add_zero]
  map_smul' c w := DFunLike.ext _ _ fun y ↦ by
    rw [RingHom.id_apply, ContMDiffMap.complex_smul_apply]
    change closedReconFunVal cov i (c • w) y = c * closedReconFunVal cov i w y
    by_cases hy : y ∈ (chartAt (EuclideanSpace ℝ (Fin n)) (cov.center i)).source
    · simp only [closedReconFunVal, Set.indicator_of_mem hy, smul_apply, smul_eq_mul]; ring
    · simp only [closedReconFunVal, Set.indicator_of_notMem hy, mul_zero]

/-- Global smooth reconstruction $\sum_i R_i w_i \in C^\infty(M; \mathbb{C})$. -/
def closedReconSmooth (cov : ClosedChartCover n M)
    (w : Fin cov.count → 𝓢(TauCeti.CoordinateSpace n, ℂ)) : C^∞⟮𝓡 n, M; 𝓘(ℝ, ℂ), ℂ⟯ :=
  ∑ i : Fin cov.count, closedReconFun cov i (w i)

variable [CompactSpace M]

lemma contDiff_closedLocFun (cov : ClosedChartCover n M) (i : Fin cov.count)
    (g : C^∞⟮𝓡 n, M; 𝓘(ℝ, ℂ), ℂ⟯) : ContDiff ℝ ∞ (closedLocFun cov i g) := by
  let e := chartAt (EuclideanSpace ℝ (Fin n)) (cov.center i)
  have hsymm : ContMDiffOn (𝓡 n) (𝓡 n) ∞ e.symm e.target := by
    simpa [extChartAt] using contMDiffOn_extChartAt_symm (I := 𝓡 n) (n := ∞) (cov.center i)
  have hcut : ContDiffOn ℝ ∞ (fun z ↦ cov.cutoff i (e.symm z)) e.target :=
    contMDiffOn_iff_contDiffOn.mp ((cov.cutoff i).contMDiff.comp_contMDiffOn hsymm)
  have hg : ContDiffOn ℝ ∞ (fun z ↦ g (e.symm z)) e.target :=
    contMDiffOn_iff_contDiffOn.mp (g.contMDiff.comp_contMDiffOn hsymm)
  have hon : ContDiffOn ℝ ∞ (closedLocFun cov i g) e.target := by
    have hmul : ContDiffOn ℝ ∞ (fun z ↦
        ((cov.cutoff i (e.symm z) * √(closedChartDensity cov i z) : ℝ) : ℂ) * g (e.symm z))
        e.target :=
      (Complex.ofRealCLM.contDiff.comp_contDiffOn
        (hcut.mul (contDiffOn_sqrt_closedChartDensity cov i))).mul hg
    exact hmul.congr fun z hz ↦ Set.indicator_of_mem hz _
  refine contDiff_iff_contDiffAt.mpr fun z ↦ ?_
  by_cases hz : z ∈ e.target
  · exact hon.contDiffAt (e.open_target.mem_nhds hz)
  · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
    exact Filter.eventually_of_mem
      ((isCompact_closedChartCompact cov i).isClosed.isOpen_compl.mem_nhds fun hmem ↦
        hz (closedChartCompact_subset_target cov i hmem))
      fun _ hw ↦ closedLocFun_eq_zero_of_notMem cov i g hw

/-- Volume-weighted chart localization as a $\mathbb{C}$-linear map into Schwartz space. -/
def closedLocSchwartz (cov : ClosedChartCover n M) (i : Fin cov.count) :
    C^∞⟮𝓡 n, M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ] 𝓢(TauCeti.CoordinateSpace n, ℂ) where
  toFun g := (hasCompactSupport_closedLocFun cov i g).toSchwartzMap (contDiff_closedLocFun cov i g)
  map_add' g₁ g₂ := by
    ext z
    simp only [HasCompactSupport.toSchwartzMap_toFun, add_apply, closedLocFun]
    by_cases hz : z ∈ (chartAt (EuclideanSpace ℝ (Fin n)) (cov.center i)).target
    · simp only [Set.indicator_of_mem hz, ContMDiffMap.coe_add, Pi.add_apply, mul_add]
    · simp only [Set.indicator_of_notMem hz, add_zero]
  map_smul' c g := by
    ext z
    simp only [HasCompactSupport.toSchwartzMap_toFun, RingHom.id_apply, smul_apply,
      smul_eq_mul, closedLocFun]
    by_cases hz : z ∈ (chartAt (EuclideanSpace ℝ (Fin n)) (cov.center i)).target
    · simp only [Set.indicator_of_mem hz, ContMDiffMap.complex_smul_apply]
      ring
    · simp only [Set.indicator_of_notMem hz, mul_zero]

lemma closedLocSchwartz_apply (cov : ClosedChartCover n M) (i : Fin cov.count)
    (g : C^∞⟮𝓡 n, M; 𝓘(ℝ, ℂ), ℂ⟯) (z : TauCeti.CoordinateSpace n) :
    closedLocSchwartz cov i g z = closedLocFun cov i g z := rfl

lemma closedReconSmooth_closedLocSchwartz (cov : ClosedChartCover n M)
    (g : C^∞⟮𝓡 n, M; 𝓘(ℝ, ℂ), ℂ⟯) :
    closedReconSmooth cov (fun i ↦ closedLocSchwartz cov i g) = g := by
  ext y
  simp only [closedReconSmooth, ContMDiffMap.coe_sum, Finset.sum_apply]
  have hterm : ∀ i : Fin cov.count,
      closedReconFun cov i (closedLocSchwartz cov i g) y = (((cov.cutoff i y) ^ 2 : ℝ) : ℂ) * g y :=
    fun i ↦ by
      change closedReconFunVal cov i (closedLocSchwartz cov i g) y = _
      by_cases hy : y ∈ (chartAt (EuclideanSpace ℝ (Fin n)) (cov.center i)).source
      · have hyt := (chartAt (EuclideanSpace ℝ (Fin n)) (cov.center i)).map_source hy
        have hli := (chartAt (EuclideanSpace ℝ (Fin n)) (cov.center i)).left_inv hy
        have hpos : 0 < closedChartDensity cov i
            (chartAt (EuclideanSpace ℝ (Fin n)) (cov.center i) y) :=
          closedChartDensity_pos cov i hyt
        have hsqne : √(closedChartDensity cov i
            (chartAt (EuclideanSpace ℝ (Fin n)) (cov.center i) y)) ≠ 0 :=
          (Real.sqrt_pos.mpr hpos).ne'
        simp only [closedReconFunVal, Set.indicator_of_mem hy, closedLocSchwartz_apply,
          closedLocFun, Set.indicator_of_mem hyt, hli]
        push_cast
        have hmul : (√(closedChartDensity cov i
            (chartAt (EuclideanSpace ℝ (Fin n)) (cov.center i) y)) : ℂ)⁻¹ *
            (√(closedChartDensity cov i
              (chartAt (EuclideanSpace ℝ (Fin n)) (cov.center i) y)) : ℂ) = 1 :=
          inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hsqne)
        calc ((cov.cutoff i y : ℂ) * (√(closedChartDensity cov i _) : ℂ)⁻¹) *
              (((cov.cutoff i y : ℂ) * (√(closedChartDensity cov i _) : ℂ)) * g y)
            = (cov.cutoff i y : ℂ) ^ 2 *
                ((√(closedChartDensity cov i _) : ℂ)⁻¹ * (√(closedChartDensity cov i _) : ℂ)) *
                g y := by ring
          _ = (cov.cutoff i y : ℂ) ^ 2 * g y := by rw [hmul, mul_one]
      · have hzero : cov.cutoff i y = 0 :=
          image_eq_zero_of_notMem_tsupport fun hmem ↦ hy (cov.tsupport_cutoff_subset i hmem)
        simp [closedReconFunVal, Set.indicator_of_notMem hy, hzero]
  simp_rw [hterm, ← Finset.sum_mul, ← Complex.ofReal_sum, cov.sum_cutoff_sq y,
    Complex.ofReal_one, one_mul]

/-- Exact $L^2$ localization formula for `closedInner`. -/
lemma closedInner_eq_sum_integral [MeasurableSpace M] [BorelSpace M]
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) (fun y : M ↦ TangentSpace (𝓡 n) y)]
    (cov : ClosedChartCover n M) (g h : C^∞⟮𝓡 n, M; 𝓘(ℝ, ℂ), ℂ⟯) :
    closedInner g h = ∑ i : Fin cov.count,
      ∫ z : TauCeti.CoordinateSpace n,
        starRingEnd ℂ (closedLocSchwartz cov i g z) * closedLocSchwartz cov i h z := by
  let _ : IsManifold (𝓡 n) 1 M := IsManifold.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
  let _ : IsLocallyFiniteMeasure (TauCeti.riemannianVolume (𝓡 n) M) :=
    TauCeti.isLocallyFiniteMeasure_riemannianVolume (I := 𝓡 n)
  have hsum : (fun y : M ↦ starRingEnd ℂ (g y) * h y) =
      fun y : M ↦ ∑ i : Fin cov.count,
        (((cov.cutoff i y) ^ 2 : ℝ) : ℂ) * (starRingEnd ℂ (g y) * h y) := by
    ext y
    rw [← Finset.sum_mul, ← Complex.ofReal_sum, cov.sum_cutoff_sq y, Complex.ofReal_one, one_mul]
  rw [closedInner, hsum, integral_finsetSum]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    let e := chartAt (EuclideanSpace ℝ (Fin n)) (cov.center i)
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := e.source) fun y hy ↦ by
          have h0 : cov.cutoff i y = 0 :=
            image_eq_zero_of_notMem_tsupport fun hm ↦ hy (cov.tsupport_cutoff_subset i hm)
          simp [h0],
      TauCeti.setIntegral_riemannianVolume_of_subset (I := 𝓡 n) subset_rfl
        e.open_source.measurableSet]
    have himg : extChartAt (𝓡 n) (cov.center i) '' e.source = e.target := by
      simpa [extChartAt] using e.image_source_eq_target
    rw [himg, setIntegral_finBasis_addHaar]
    symm
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := e.target) fun z hz ↦ by
      dsimp only [e] at hz
      simp [closedLocSchwartz_apply, closedLocFun, Set.indicator_of_notMem hz]]
    symm
    refine setIntegral_congr_fun (E := ℂ) e.open_target.measurableSet fun z hz ↦ ?_
    have hnn : 0 ≤ closedChartDensity cov i z := (closedChartDensity_pos cov i hz).le
    have hsymm_eq : (extChartAt (𝓡 n) (cov.center i)).symm z = e.symm z := by
      simp [extChartAt, e]
    dsimp only [e] at hz
    rw [hsymm_eq]
    simp only [closedLocSchwartz_apply, closedLocFun, Set.indicator_of_mem hz, Complex.real_smul,
      map_mul, Complex.conj_ofReal]
    have hsq : (√(closedChartDensity cov i z) : ℂ) * (√(closedChartDensity cov i z) : ℂ) =
        (closedChartDensity cov i z : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hnn]
    have hdens : (finBasisVolumeFactor n : ℂ) *
        (TauCeti.chartVolumeDensity (I := 𝓡 n) (cov.center i) (e.symm z) : ℂ) =
        (closedChartDensity cov i z : ℂ) := by
      rw [← Complex.ofReal_mul]; rfl
    rw [← mul_assoc, hdens, ← hsq]
    push_cast
    ring
  · intro i _
    exact (((Complex.continuous_ofReal.comp ((cov.cutoff i).contMDiff.continuous.pow 2)).mul
      (g.contMDiff.continuous.star.mul h.contMDiff.continuous)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))

/-- Exact adjointness between `closedLocSchwartz` and `closedReconSmooth` under `closedInner`. -/
lemma closedInner_closedReconSmooth [MeasurableSpace M] [BorelSpace M]
    [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) (fun y : M ↦ TangentSpace (𝓡 n) y)]
    (cov : ClosedChartCover n M) (g : C^∞⟮𝓡 n, M; 𝓘(ℝ, ℂ), ℂ⟯)
    (w : Fin cov.count → 𝓢(TauCeti.CoordinateSpace n, ℂ)) :
    closedInner g (closedReconSmooth cov w) =
      ∑ i : Fin cov.count,
        ∫ z : TauCeti.CoordinateSpace n, starRingEnd ℂ (closedLocSchwartz cov i g z) * w i z := by
  let _ : IsManifold (𝓡 n) 1 M := IsManifold.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
  let _ : IsLocallyFiniteMeasure (TauCeti.riemannianVolume (𝓡 n) M) :=
    TauCeti.isLocallyFiniteMeasure_riemannianVolume (I := 𝓡 n)
  have hsum : (fun y : M ↦ starRingEnd ℂ (g y) * closedReconSmooth cov w y) =
      fun y : M ↦ ∑ i : Fin cov.count, starRingEnd ℂ (g y) * closedReconFun cov i (w i) y := by
    ext y
    simp [closedReconSmooth, Finset.mul_sum]
  rw [closedInner, hsum, integral_finsetSum]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    let e := chartAt (EuclideanSpace ℝ (Fin n)) (cov.center i)
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := e.source) fun y hy ↦ by
          dsimp only [e] at hy
          change starRingEnd ℂ (g y) * closedReconFunVal cov i (w i) y = 0
          simp [closedReconFunVal, Set.indicator_of_notMem hy],
      TauCeti.setIntegral_riemannianVolume_of_subset (I := 𝓡 n) subset_rfl
        e.open_source.measurableSet]
    have himg : extChartAt (𝓡 n) (cov.center i) '' e.source = e.target := by
      simpa [extChartAt] using e.image_source_eq_target
    rw [himg, setIntegral_finBasis_addHaar]
    symm
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := e.target) fun z hz ↦ by
      dsimp only [e] at hz
      simp [closedLocSchwartz_apply, closedLocFun, Set.indicator_of_notMem hz]]
    symm
    refine setIntegral_congr_fun (E := ℂ) e.open_target.measurableSet fun z hz ↦ ?_
    have hsrc := e.map_target hz
    have hri := e.right_inv hz
    have hpos := closedChartDensity_pos cov i hz
    have hsymm_eq : (extChartAt (𝓡 n) (cov.center i)).symm z = e.symm z := by
      simp [extChartAt, e]
    have hsqne : (√(closedChartDensity cov i z) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hpos).ne'
    have hsq : (√(closedChartDensity cov i z) : ℂ) * (√(closedChartDensity cov i z) : ℂ) =
        (closedChartDensity cov i z : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hpos.le]
    have hdens : (finBasisVolumeFactor n : ℂ) *
        (TauCeti.chartVolumeDensity (I := 𝓡 n) (cov.center i) (e.symm z) : ℂ) =
        (closedChartDensity cov i z : ℂ) := by
      rw [← Complex.ofReal_mul]; rfl
    dsimp only [e] at hz hsrc hri
    rw [hsymm_eq]
    simp only [closedLocSchwartz_apply, closedLocFun, Set.indicator_of_mem hz, Complex.real_smul,
      map_mul, Complex.conj_ofReal]
    change (finBasisVolumeFactor n : ℂ) *
        ((TauCeti.chartVolumeDensity (I := 𝓡 n) (cov.center i) (e.symm z) : ℂ) *
          (starRingEnd ℂ (g (e.symm z)) * closedReconFunVal cov i (w i) (e.symm z))) = _
    dsimp only [closedReconFunVal, e]
    rw [Set.indicator_of_mem hsrc, hri, ← mul_assoc, hdens, ← hsq]
    push_cast
    have hmul : (√(closedChartDensity cov i z) : ℂ) *
        (√(closedChartDensity cov i z) : ℂ)⁻¹ = 1 := mul_inv_cancel₀ hsqne
    calc ((√(closedChartDensity cov i z) : ℂ) * (√(closedChartDensity cov i z) : ℂ)) *
          (starRingEnd ℂ (g (e.symm z)) *
            ((cov.cutoff i (e.symm z) : ℂ) * (√(closedChartDensity cov i z) : ℂ)⁻¹ * w i z))
        = ((√(closedChartDensity cov i z) : ℂ) * (√(closedChartDensity cov i z) : ℂ)⁻¹) *
            (((cov.cutoff i (e.symm z) : ℂ) * (√(closedChartDensity cov i z) : ℂ)) *
              starRingEnd ℂ (g (e.symm z)) * w i z) := by ring
      _ = ((cov.cutoff i (e.symm z) : ℂ) * (√(closedChartDensity cov i z) : ℂ)) *
            starRingEnd ℂ (g (e.symm z)) * w i z := by rw [hmul, one_mul]
  · intro i _
    exact (g.contMDiff.continuous.star.mul (closedReconFun cov i (w i)).contMDiff.continuous)
      |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- Boundedness of the chart-to-chart transition operator $L_j \circ R_i$ on $H^r(\mathbb{R}^n)$. -/
lemma exists_closedLoc_recon_CLM (cov : ClosedChartCover n M) (r : ℝ) (j i : Fin cov.count) :
    ∃ T : H^{r}(TauCeti.CoordinateSpace n, ℂ) →L[ℂ] H^{r}(TauCeti.CoordinateSpace n, ℂ),
      ∀ w : 𝓢(TauCeti.CoordinateSpace n, ℂ),
        T (SchwartzMap.toBesselPotentialSpaceCLM r 2 w) =
          SchwartzMap.toBesselPotentialSpaceCLM r 2
            (closedLocSchwartz cov j (closedReconFun cov i w)) := by
  let ej := chartAt (EuclideanSpace ℝ (Fin n)) (cov.center j)
  let ei := chartAt (EuclideanSpace ℝ (Fin n)) (cov.center i)
  let U : Set (TauCeti.CoordinateSpace n) := ej.target ∩ ej.symm ⁻¹' ei.source
  let V : Set (TauCeti.CoordinateSpace n) := ei.target ∩ ei.symm ⁻¹' ej.source
  have hU : IsOpen U := ej.continuousOn_symm.isOpen_inter_preimage ej.open_target ei.open_source
  have hV : IsOpen V := ei.continuousOn_symm.isOpen_inter_preimage ei.open_target ej.open_source
  let Φ : TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace n := ei ∘ ej.symm
  let Ψ : TauCeti.CoordinateSpace n → TauCeti.CoordinateSpace n := ej ∘ ei.symm
  have hΦ : ContDiffOn ℝ ∞ Φ U := by
    have h1 : ContMDiffOn (𝓡 n) (𝓡 n) ∞ ej.symm ej.target := by
      simpa [extChartAt] using contMDiffOn_extChartAt_symm (I := 𝓡 n) (n := ∞) (cov.center j)
    have h2 : ContMDiffOn (𝓡 n) (𝓡 n) ∞ ei ei.source := by
      simpa [extChartAt] using contMDiffOn_extChartAt (I := 𝓡 n) (n := ∞) (x := cov.center i)
    exact contMDiffOn_iff_contDiffOn.mp (h2.comp (h1.mono inter_subset_left) fun z hz ↦ hz.2)
  have hΨ : ContDiffOn ℝ ∞ Ψ V := by
    have h1 : ContMDiffOn (𝓡 n) (𝓡 n) ∞ ei.symm ei.target := by
      simpa [extChartAt] using contMDiffOn_extChartAt_symm (I := 𝓡 n) (n := ∞) (cov.center i)
    have h2 : ContMDiffOn (𝓡 n) (𝓡 n) ∞ ej ej.source := by
      simpa [extChartAt] using contMDiffOn_extChartAt (I := 𝓡 n) (n := ∞) (x := cov.center j)
    exact contMDiffOn_iff_contDiffOn.mp (h2.comp (h1.mono inter_subset_left) fun z hz ↦ hz.2)
  have hΦ_maps : MapsTo Φ U V := fun z hz ↦
    ⟨ei.map_source hz.2, (by
      simp only [Set.mem_preimage, Φ, Function.comp_apply, ei.left_inv hz.2]
      exact ej.map_target hz.1)⟩
  have hΨ_maps : MapsTo Ψ V U := fun z hz ↦
    ⟨ej.map_source hz.2, (by
      simp only [Set.mem_preimage, Ψ, Function.comp_apply, ej.left_inv hz.2]
      exact ei.map_target hz.1)⟩
  have hΨΦ : LeftInvOn Ψ Φ U := fun z hz ↦ by
    simp only [Ψ, Φ, Function.comp_apply, ei.left_inv hz.2, ej.right_inv hz.1]
  have hΦΨ : LeftInvOn Φ Ψ V := fun z hz ↦ by
    simp only [Ψ, Φ, Function.comp_apply, ej.left_inv hz.2, ei.right_inv hz.1]
  let K : Set (TauCeti.CoordinateSpace n) :=
    ej '' (tsupport (cov.cutoff j : M → ℝ) ∩ tsupport (cov.cutoff i : M → ℝ))
  have hK_comp : IsCompact K :=
    ((isClosed_tsupport _).inter (isClosed_tsupport _)).isCompact.image_of_continuousOn
      (ej.continuousOn.mono (inter_subset_left.trans (cov.tsupport_cutoff_subset j)))
  have hK_U : K ⊆ U := by
    rintro _ ⟨y, ⟨hyj, hyi⟩, rfl⟩
    refine ⟨ej.map_source (cov.tsupport_cutoff_subset j hyj), ?_⟩
    simp only [Set.mem_preimage, ej.left_inv (cov.tsupport_cutoff_subset j hyj)]
    exact cov.tsupport_cutoff_subset i hyi
  let ηFun : TauCeti.CoordinateSpace n → ℂ := U.indicator fun z ↦
    ((cov.cutoff j (ej.symm z) * cov.cutoff i (ej.symm z) *
      √(closedChartDensity cov j z) * (√(closedChartDensity cov i (Φ z)))⁻¹ : ℝ) : ℂ)
  have hη_zero : ∀ z ∉ K, ηFun z = 0 := fun z hz ↦ by
    by_cases hzU : z ∈ U
    · have hnot : ej.symm z ∉ tsupport (cov.cutoff j : M → ℝ) ∩
          tsupport (cov.cutoff i : M → ℝ) := fun hm ↦ hz ⟨_, hm, ej.right_inv hzU.1⟩
      rcases not_and_or.mp hnot with hj | hi
      · simp [ηFun, Set.indicator_of_mem hzU, image_eq_zero_of_notMem_tsupport hj]
      · simp [ηFun, Set.indicator_of_mem hzU, image_eq_zero_of_notMem_tsupport hi]
    · exact Set.indicator_of_notMem hzU _
  have hη_cs : HasCompactSupport ηFun := HasCompactSupport.intro hK_comp hη_zero
  have hη_tsub : tsupport ηFun ⊆ U :=
    (closure_minimal (fun _ hz ↦ by by_contra hm; exact hz (hη_zero _ hm)) hK_comp.isClosed).trans
      hK_U
  have hη_cd : ContDiff ℝ ∞ ηFun := by
    have hsymm : ContMDiffOn (𝓡 n) (𝓡 n) ∞ ej.symm U := by
      have h1 : ContMDiffOn (𝓡 n) (𝓡 n) ∞ ej.symm ej.target := by
        simpa [extChartAt] using contMDiffOn_extChartAt_symm (I := 𝓡 n) (n := ∞) (cov.center j)
      exact h1.mono inter_subset_left
    have hon : ContDiffOn ℝ ∞ ηFun U := by
      have hc1 : ContDiffOn ℝ ∞ (fun z ↦ cov.cutoff j (ej.symm z)) U :=
        contMDiffOn_iff_contDiffOn.mp ((cov.cutoff j).contMDiff.comp_contMDiffOn hsymm)
      have hc2 : ContDiffOn ℝ ∞ (fun z ↦ cov.cutoff i (ej.symm z)) U :=
        contMDiffOn_iff_contDiffOn.mp ((cov.cutoff i).contMDiff.comp_contMDiffOn hsymm)
      have hd1 : ContDiffOn ℝ ∞ (fun z ↦ √(closedChartDensity cov j z)) U :=
        (contDiffOn_sqrt_closedChartDensity cov j).mono inter_subset_left
      have hd2 : ContDiffOn ℝ ∞ (fun z ↦ (√(closedChartDensity cov i (Φ z)))⁻¹) U :=
        ((contDiffOn_inv_sqrt_closedChartDensity cov i).mono inter_subset_left).comp hΦ hΦ_maps
      exact (Complex.ofRealCLM.contDiff.comp_contDiffOn
        (((hc1.mul hc2).mul hd1).mul hd2)).congr fun z hz ↦ Set.indicator_of_mem hz _
    refine contDiff_iff_contDiffAt.mpr fun z ↦ ?_
    by_cases hz : z ∈ U
    · exact hon.contDiffAt (hU.mem_nhds hz)
    · exact (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
        (Filter.eventually_of_mem (hK_comp.isClosed.isOpen_compl.mem_nhds fun hm ↦ hz (hK_U hm))
          fun _ hw ↦ hη_zero _ hw)
  let η : 𝓢(TauCeti.CoordinateSpace n, ℂ) := hη_cs.toSchwartzMap hη_cd
  have hη_cs' : HasCompactSupport (η : TauCeti.CoordinateSpace n → ℂ) := hη_cs
  have hη_U' : tsupport (η : TauCeti.CoordinateSpace n → ℂ) ⊆ U := hη_tsub
  refine ⟨compLocalDiffeoCLM r hU hΦ η hη_cs' hη_U', fun w ↦ ?_⟩
  rw [compLocalDiffeoCLM_toBessel r hU hV hΦ hΨ hΦ_maps hΨ_maps hΨΦ hΦΨ η hη_cs' hη_U' w]
  congr 1
  ext z
  rw [pullbackSchwartz_apply, closedLocSchwartz_apply, closedLocFun]
  by_cases hzU : z ∈ U
  · have hzt : z ∈ (chartAt (EuclideanSpace ℝ (Fin n)) (cov.center j)).target := hzU.1
    have hzs : ej.symm z ∈ (chartAt (EuclideanSpace ℝ (Fin n)) (cov.center i)).source := hzU.2
    simp only [Set.indicator_of_mem hzU, Set.indicator_of_mem hzt]
    change ηFun z * w (Φ z) =
      ((cov.cutoff j (ej.symm z) * √(closedChartDensity cov j z) : ℝ) : ℂ) *
        closedReconFunVal cov i w (ej.symm z)
    simp only [ηFun, Set.indicator_of_mem hzU, closedReconFunVal, Set.indicator_of_mem hzs,
      Φ, Function.comp_apply]
    push_cast
    ring
  · simp only [Set.indicator_of_notMem hzU]
    by_cases hzt : z ∈ (chartAt (EuclideanSpace ℝ (Fin n)) (cov.center j)).target
    · have hns : ej.symm z ∉ (chartAt (EuclideanSpace ℝ (Fin n)) (cov.center i)).source :=
        fun hs ↦ hzU ⟨hzt, hs⟩
      simp only [Set.indicator_of_mem hzt]
      change 0 = ((cov.cutoff j (ej.symm z) * √(closedChartDensity cov j z) : ℝ) : ℂ) *
        closedReconFunVal cov i w (ej.symm z)
      simp [closedReconFunVal, Set.indicator_of_notMem hns]
    · simp only [Set.indicator_of_notMem hzt]

end ClosedCharts

/-! ### Section 3: Closed-Manifold Sobolev Spaces, Rellich, and Adjoint Intertwiner -/

section ClosedSobolev

variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]

/-- Ambient product Hilbert space $\bigoplus_{i} H^r(\mathbb{R}^n, \mathbb{C})$. -/
abbrev ClosedAmbient (cov : ClosedChartCover n M) (r : ℝ) : Type :=
  PiLp 2 (fun _ : Fin cov.count ↦ H^{r}(TauCeti.CoordinateSpace n, ℂ))

/-- Coordinatewise Bessel inclusion on `ClosedAmbient cov`. -/
def closedAmbientIncl (cov : ClosedChartCover n M) {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) :
    ClosedAmbient cov r₂ →L[ℂ] ClosedAmbient cov r₁ :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ WithLp.toLp 2 fun i ↦ BesselPotentialSpace.inclusion hr (v i)
      map_add' := fun v₁ v₂ ↦ by ext i; simp
      map_smul' := fun c v ↦ by ext i; simp }
    1
    (fun v ↦ by
      rw [one_mul]
      have hsq : ‖WithLp.toLp 2 (fun i ↦ BesselPotentialSpace.inclusion hr (v i))‖ ^ 2 ≤
          ‖v‖ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hle := BesselPotentialSpace.norm_inclusion_apply_le hr (v i)
        nlinarith [norm_nonneg (BesselPotentialSpace.inclusion hr (v i)), norm_nonneg (v i)]
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      nlinarith [norm_nonneg (WithLp.toLp 2 (fun i ↦ BesselPotentialSpace.inclusion hr (v i))),
        norm_nonneg v])

/-- Density of Schwartz tuples inside `ClosedAmbient cov r`. -/
lemma denseRange_schwartzTuple (cov : ClosedChartCover n M) (r : ℝ) :
    DenseRange (fun w : Fin cov.count → 𝓢(TauCeti.CoordinateSpace n, ℂ) ↦
      (WithLp.toLp 2 fun i ↦ SchwartzMap.toBesselPotentialSpaceCLM r 2 (w i) :
        ClosedAmbient cov r)) := by
  rw [DenseRange, dense_iff_closure_eq]
  ext v
  simp only [Set.mem_univ, iff_true, Metric.mem_closure_iff]
  intro ε hε
  have hstep : ∀ i : Fin cov.count,
      ∃ φ : 𝓢(TauCeti.CoordinateSpace n, ℂ),
        ‖v i - SchwartzMap.toBesselPotentialSpaceCLM r 2 φ‖ <
          ε / (cov.count + 1 : ℝ) := fun i ↦ by
    have hpos : 0 < ε / (cov.count + 1 : ℝ) := by positivity
    have hmem := Metric.mem_closure_iff.mp
      ((SchwartzMap.denseRange_toBesselPotentialSpaceCLM (E := TauCeti.CoordinateSpace n) (F := ℂ)
        (p := 2) r ENNReal.ofNat_ne_top) (v i)) (ε / (cov.count + 1 : ℝ)) hpos
    rcases hmem with ⟨_, ⟨φ, rfl⟩, hdist⟩
    exact ⟨φ, by rwa [dist_eq_norm] at hdist⟩
  choose w hw using hstep
  refine ⟨WithLp.toLp 2 fun i ↦ SchwartzMap.toBesselPotentialSpaceCLM r 2 (w i), ⟨w, rfl⟩, ?_⟩
  rw [dist_eq_norm]
  have hsq : ‖v - WithLp.toLp 2 (fun i ↦ SchwartzMap.toBesselPotentialSpaceCLM r 2 (w i))‖ ^ 2 <
      ε ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    calc ∑ i : Fin cov.count, ‖v i - SchwartzMap.toBesselPotentialSpaceCLM r 2 (w i)‖ ^ 2
        ≤ ∑ _i : Fin cov.count, (ε / (cov.count + 1 : ℝ)) ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ by
            have hi := (hw i).le
            nlinarith [norm_nonneg (v i - SchwartzMap.toBesselPotentialSpaceCLM r 2 (w i))]
      _ = (cov.count : ℝ) * (ε / (cov.count + 1 : ℝ)) ^ 2 := by simp
      _ < ε ^ 2 := by
          have hpos : (0 : ℝ) < (cov.count + 1 : ℝ) ^ 2 := by positivity
          rw [div_pow, mul_div_assoc', div_lt_iff₀ hpos]
          have hlt : (cov.count : ℝ) < (cov.count + 1 : ℝ) ^ 2 := by nlinarith
          nlinarith [sq_pos_of_pos hε]
  nlinarith [norm_nonneg (v - WithLp.toLp 2
    (fun i ↦ SchwartzMap.toBesselPotentialSpaceCLM r 2 (w i)))]

variable [CompactSpace M] [RiemannianBundle (fun y : M ↦ TangentSpace (𝓡 n) y)]
  [IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun y : M ↦ TangentSpace (𝓡 n) y)]

/-- Localization embedding $C^\infty(M; \mathbb{C}) \to \bigoplus_i H^r(\mathbb{R}^n, \mathbb{C})$.
-/
def closedLocAmbient (cov : ClosedChartCover n M) (r : ℝ) :
    C^∞⟮𝓡 n, M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ] ClosedAmbient cov r where
  toFun g := WithLp.toLp 2 fun i ↦
    SchwartzMap.toBesselPotentialSpaceCLM r 2 (closedLocSchwartz cov i g)
  map_add' g₁ g₂ := by ext i; simp
  map_smul' c g := by ext i; simp

/-- Closed Sobolev submodule inside `ClosedAmbient cov r`. -/
def closedSobolevSubmodule (cov : ClosedChartCover n M) (r : ℝ) :
    Submodule ℂ (ClosedAmbient cov r) :=
  (LinearMap.range (closedLocAmbient cov r)).topologicalClosure

/-- Complete Hilbert Sobolev space $H^r(M)$ defined as the closure of $C^\infty(M; \mathbb{C})$
under the chart-localized Bessel norm. -/
abbrev ClosedSobolevSpace (cov : ClosedChartCover n M) (r : ℝ) : Type :=
  ↥(closedSobolevSubmodule cov r)

instance completeSpace_closedSobolevSpace (cov : ClosedChartCover n M) (r : ℝ) :
    CompleteSpace (ClosedSobolevSpace cov r) :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

instance hasOrthogonalProjection_closedSobolevSubmodule (cov : ClosedChartCover n M) (r : ℝ) :
    (closedSobolevSubmodule cov r).HasOrthogonalProjection :=
  Submodule.HasOrthogonalProjection.ofCompleteSpace (closedSobolevSubmodule cov r)

/-- Cast equivalence between `ClosedSobolevSpace cov r₁` and `ClosedSobolevSpace cov r₂` when
`r₁ = r₂`. -/
def closedSobolevCast (cov : ClosedChartCover n M) {r₁ r₂ : ℝ} (h : r₁ = r₂) :
    ClosedSobolevSpace cov r₁ ≃ₗᵢ[ℂ] ClosedSobolevSpace cov r₂ :=
  h ▸ LinearIsometryEquiv.refl ℂ (ClosedSobolevSpace cov r₁)

/-- Dense injective embedding $C^\infty(M; \mathbb{C}) \hookrightarrow H^r(M)$. -/
def embedClosedSmooth (cov : ClosedChartCover n M) (r : ℝ) :
    C^∞⟮𝓡 n, M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ] ClosedSobolevSpace cov r where
  toFun g := ⟨closedLocAmbient cov r g,
    Submodule.le_topologicalClosure _ (LinearMap.mem_range_self _ g)⟩
  map_add' g₁ g₂ := Subtype.ext (map_add (closedLocAmbient cov r) g₁ g₂)
  map_smul' c g := Subtype.ext (map_smul (closedLocAmbient cov r) c g)

@[simp] lemma embedClosedSmooth_val_apply (cov : ClosedChartCover n M) (r : ℝ)
    (g : C^∞⟮𝓡 n, M; 𝓘(ℝ, ℂ), ℂ⟯) (i : Fin cov.count) :
    (embedClosedSmooth cov r g).1 i =
      SchwartzMap.toBesselPotentialSpaceCLM r 2 (closedLocSchwartz cov i g) := rfl

lemma closedSobolevCast_embedClosedSmooth (cov : ClosedChartCover n M) {r₁ r₂ : ℝ}
    (h : r₁ = r₂) (g : C^∞⟮𝓡 n, M; 𝓘(ℝ, ℂ), ℂ⟯) :
    closedSobolevCast cov h (embedClosedSmooth cov r₁ g) = embedClosedSmooth cov r₂ g := by
  subst h; rfl

lemma embedClosedSmooth_injective (cov : ClosedChartCover n M) (r : ℝ) :
    Function.Injective (embedClosedSmooth cov r) := by
  intro g₁ g₂ h
  have hloc : ∀ i : Fin cov.count, closedLocSchwartz cov i g₁ = closedLocSchwartz cov i g₂ := by
    intro i
    have hi : (embedClosedSmooth cov r g₁).1 i = (embedClosedSmooth cov r g₂).1 i :=
      congrArg (fun u : ClosedSobolevSpace cov r ↦ u.1 i) h
    exact toBesselPotentialSpaceCLM_injective r hi
  rw [← closedReconSmooth_closedLocSchwartz cov g₁, ← closedReconSmooth_closedLocSchwartz cov g₂]
  exact congrArg (closedReconSmooth cov) (funext hloc)

lemma denseRange_embedClosedSmooth (cov : ClosedChartCover n M) (r : ℝ) :
    DenseRange (embedClosedSmooth cov r) := by
  rw [DenseRange, dense_iff_closure_eq]
  ext ⟨x, hx⟩
  simp only [Set.mem_univ, iff_true, mem_closure_iff]
  intro U hU hxU
  rw [isOpen_induced_iff] at hU
  rcases hU with ⟨V, hV, rfl⟩
  have hxcl : x ∈ closure (LinearMap.range (closedLocAmbient cov r) : Set (ClosedAmbient cov r)) :=
    hx
  rcases mem_closure_iff.mp hxcl V hV hxU with ⟨y, hyV, ⟨g, rfl⟩⟩
  exact ⟨embedClosedSmooth cov r g, hyV, ⟨g, rfl⟩⟩

lemma closedSobolev_clm_ext {cov : ClosedChartCover n M} {r : ℝ} {F : Type*}
    [TopologicalSpace F] [T2Space F] [AddCommMonoid F] [Module ℂ F]
    {T₁ T₂ : ClosedSobolevSpace cov r →L[ℂ] F}
    (h : ∀ g : C^∞⟮𝓡 n, M; 𝓘(ℝ, ℂ), ℂ⟯,
      T₁ (embedClosedSmooth cov r g) = T₂ (embedClosedSmooth cov r g)) : T₁ = T₂ :=
  ContinuousLinearMap.ext fun u ↦
    congrFun ((denseRange_embedClosedSmooth cov r).equalizer T₁.continuous T₂.continuous
      (funext h)) u

/-- Continuous injective Sobolev inclusion $H^{r_2}(M) \hookrightarrow H^{r_1}(M)$ for
$r_1 \le r_2$. -/
def closedSobolevIncl (cov : ClosedChartCover n M) {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) :
    ClosedSobolevSpace cov r₂ →L[ℂ] ClosedSobolevSpace cov r₁ :=
  (closedAmbientIncl cov hr ∘L (closedSobolevSubmodule cov r₂).subtypeL).codRestrict
    (closedSobolevSubmodule cov r₁) (by
      rintro ⟨v, hv⟩
      have hcl : closedAmbientIncl cov hr ''
          (LinearMap.range (closedLocAmbient cov r₂) : Set (ClosedAmbient cov r₂)) ⊆
          (closedSobolevSubmodule cov r₁ : Set (ClosedAmbient cov r₁)) := by
        rintro _ ⟨_, ⟨g, rfl⟩, rfl⟩
        refine Submodule.le_topologicalClosure _ ⟨g, ?_⟩
        refine PiLp.ext fun i ↦ ?_
        exact (BesselPotentialSpace.inclusion_toBesselPotentialSpaceCLM hr
          (closedLocSchwartz cov i g)).symm
      have himg := image_closure_subset_closure_image
        (s := (LinearMap.range (closedLocAmbient cov r₂) : Set (ClosedAmbient cov r₂)))
        (closedAmbientIncl cov hr).continuous
      have hv_mem : closedAmbientIncl cov hr v ∈
          closure (closedAmbientIncl cov hr ''
            (LinearMap.range (closedLocAmbient cov r₂) : Set (ClosedAmbient cov r₂))) :=
        himg ⟨v, hv, rfl⟩
      exact (closure_minimal hcl
        (Submodule.isClosed_topologicalClosure (LinearMap.range (closedLocAmbient cov r₁)))) hv_mem)

lemma closedSobolevIncl_embedClosedSmooth (cov : ClosedChartCover n M) {r₁ r₂ : ℝ}
    (hr : r₁ ≤ r₂) (g : C^∞⟮𝓡 n, M; 𝓘(ℝ, ℂ), ℂ⟯) :
    closedSobolevIncl cov hr (embedClosedSmooth cov r₂ g) = embedClosedSmooth cov r₁ g := by
  apply Subtype.ext
  refine PiLp.ext fun i ↦ ?_
  exact BesselPotentialSpace.inclusion_toBesselPotentialSpaceCLM hr (closedLocSchwartz cov i g)

lemma closedSobolevIncl_injective (cov : ClosedChartCover n M) {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) :
    Function.Injective (closedSobolevIncl cov hr) := by
  intro u₁ u₂ h
  apply Subtype.ext
  refine PiLp.ext fun i ↦ ?_
  have hi : BesselPotentialSpace.inclusion hr (u₁.1 i) =
      BesselPotentialSpace.inclusion hr (u₂.1 i) :=
    congrArg (fun u : ClosedSobolevSpace cov r₁ ↦ u.1 i) h
  exact BesselPotentialSpace.ext
    (by rw [← BesselPotentialSpace.toDistr_inclusion hr, hi,
      BesselPotentialSpace.toDistr_inclusion hr])

lemma norm_closedSobolevIncl_le_one (cov : ClosedChartCover n M) {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂)
    (u : ClosedSobolevSpace cov r₂) : ‖closedSobolevIncl cov hr u‖ ≤ ‖u‖ := by
  change ‖closedAmbientIncl cov hr u.1‖ ≤ ‖u.1‖
  have hsq : ‖closedAmbientIncl cov hr u.1‖ ^ 2 ≤ ‖u.1‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hle := BesselPotentialSpace.norm_inclusion_apply_le hr (u.1 i)
    change ‖BesselPotentialSpace.inclusion hr (u.1 i)‖ ^ 2 ≤ ‖u.1 i‖ ^ 2
    nlinarith [norm_nonneg (BesselPotentialSpace.inclusion hr (u.1 i)), norm_nonneg (u.1 i)]
  nlinarith [norm_nonneg (closedAmbientIncl cov hr u.1), norm_nonneg u.1]

/-- **Closed-manifold Rellich compactness**: the Sobolev inclusion $H^{r_2}(M) \hookrightarrow
H^{r_1}(M)$ is compact whenever $r_1 < r_2$. -/
theorem isCompactOperator_closedSobolevIncl (cov : ClosedChartCover n M) {r₁ r₂ : ℝ}
    (hr : r₁ < r₂) : IsCompactOperator (closedSobolevIncl cov hr.le) := by
  let F₁ : Fin cov.count → Type := fun _ ↦ H^{r₁}(TauCeti.CoordinateSpace n, ℂ)
  let F₂ : Fin cov.count → Type := fun _ ↦ H^{r₂}(TauCeti.CoordinateSpace n, ℂ)
  have hsingle_cpt : ∀ i : Fin cov.count,
      ∃ η : 𝓢(TauCeti.CoordinateSpace n, ℂ),
        (∀ u : ClosedSobolevSpace cov r₂,
          BesselPotentialSpace.smulLeftCLM r₂ η (u.1 i) = u.1 i) := fun i ↦ by
    obtain ⟨η, -, -, hη1⟩ := exists_complex_schwartz_cutoff_between
      (isCompact_closedChartCompact cov i) isOpen_univ (subset_univ _)
    refine ⟨η, fun u ↦ ?_⟩
    let T₁ : ClosedSobolevSpace cov r₂ →L[ℂ] H^{r₂}(TauCeti.CoordinateSpace n, ℂ) :=
      BesselPotentialSpace.smulLeftCLM r₂ η ∘L (PiLp.proj (𝕜 := ℂ) 2 F₂ i) ∘L
        (closedSobolevSubmodule cov r₂).subtypeL
    let T₂ : ClosedSobolevSpace cov r₂ →L[ℂ] H^{r₂}(TauCeti.CoordinateSpace n, ℂ) :=
      (PiLp.proj (𝕜 := ℂ) 2 F₂ i) ∘L (closedSobolevSubmodule cov r₂).subtypeL
    have heq : T₁ = T₂ := closedSobolev_clm_ext fun g ↦ by
      apply BesselPotentialSpace.ext
      dsimp only [T₁, T₂]
      simp only [ContinuousLinearMap.comp_apply, Submodule.coe_subtypeL, Submodule.subtype_apply,
        PiLp.proj_apply, embedClosedSmooth_val_apply]
      rw [BesselPotentialSpace.toDistr_smulLeftCLM,
        SchwartzMap.toDistr_toBesselPotentialSpaceCLM,
        TemperedDistribution.smulLeftCLM_toTemperedDistributionCLM_eq]
      congr 1
      ext z
      rw [SchwartzMap.smulLeftCLM_apply_apply η.hasTemperateGrowth, smul_eq_mul]
      by_cases hz : z ∈ closedChartCompact cov i
      · rw [hη1.self_of_nhdsSet z hz, one_mul]
      · rw [closedLocSchwartz_apply, closedLocFun_eq_zero_of_notMem cov i g hz, mul_zero]
    exact congrArg (fun T ↦ T u) heq
  choose η hη using hsingle_cpt
  let term : Fin cov.count → (ClosedSobolevSpace cov r₂ →L[ℂ] ClosedAmbient cov r₁) := fun i ↦
    piLpSingleCLM F₁ i ∘L
      (BesselPotentialSpace.inclusion hr.le ∘L BesselPotentialSpace.smulLeftCLM r₂ (η i)) ∘L
        (PiLp.proj (𝕜 := ℂ) 2 F₂ i) ∘L (closedSobolevSubmodule cov r₂).subtypeL
  have hterm_cpt : ∀ i : Fin cov.count, IsCompactOperator (term i) := fun i ↦
    ((BesselPotentialSpace.isCompactOperator_inclusion_comp_smulLeftCLM (F := ℂ) (η i) hr)
      |>.comp_clm ((PiLp.proj (𝕜 := ℂ) 2 F₂ i) ∘L
        (closedSobolevSubmodule cov r₂).subtypeL)).clm_comp (piLpSingleCLM F₁ i)
  have hsum_cpt : ∀ s : Finset (Fin cov.count), IsCompactOperator (⇑(∑ i ∈ s, term i)) := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simpa using isCompactOperator_zero
    | cons a s ha ih =>
      rw [Finset.sum_cons, FunLike.coe_add]
      exact (hterm_cpt a).add ih
  have htot_eq : (closedSobolevSubmodule cov r₁).subtypeL ∘L closedSobolevIncl cov hr.le =
      ∑ i : Fin cov.count, term i := by
    refine ContinuousLinearMap.ext fun u ↦ PiLp.ext fun j ↦ ?_
    rw [ContinuousLinearMap.comp_apply, FunLike.coe_sum, Finset.sum_apply, WithLp.ofLp_sum,
      Finset.sum_apply, Finset.sum_eq_single j]
    · change BesselPotentialSpace.inclusion hr.le (u.1 j) =
        piLpSingleCLM F₁ j
          (BesselPotentialSpace.inclusion hr.le
            (BesselPotentialSpace.smulLeftCLM r₂ (η j) (u.1 j))) j
      rw [piLpSingleCLM_apply]
      simp only [↓reduceDIte, hη j u]
    · intro i _ hij
      change piLpSingleCLM F₁ i _ j = 0
      rw [piLpSingleCLM_apply]
      simp only [hij.symm, ↓reduceDIte]
    · intro hj; exact (hj (Finset.mem_univ j)).elim
  have htot_cpt : IsCompactOperator
      ⇑((closedSobolevSubmodule cov r₁).subtypeL ∘L closedSobolevIncl cov hr.le) := by
    rw [htot_eq]
    exact hsum_cpt Finset.univ
  exact htot_cpt.codRestrict (V := closedSobolevSubmodule cov r₁)
    (fun u ↦ (closedSobolevIncl cov hr.le u).2)
    (Submodule.isClosed_topologicalClosure (LinearMap.range (closedLocAmbient cov r₁)))

/-- Bounded global reconstruction $\bigoplus_i H^r(\mathbb{R}^n) \to H^r(M)$ extending
`closedReconSmooth`. -/
def closedReconAmbientCLM (cov : ClosedChartCover n M) (r : ℝ) :
    ClosedAmbient cov r →L[ℂ] ClosedAmbient cov r :=
  ∑ j : Fin cov.count, ∑ i : Fin cov.count,
    piLpSingleCLM (fun _ : Fin cov.count ↦ H^{r}(TauCeti.CoordinateSpace n, ℂ)) j ∘L
      (exists_closedLoc_recon_CLM cov r j i).choose ∘L
        (PiLp.proj (𝕜 := ℂ) 2 (fun _ : Fin cov.count ↦ H^{r}(TauCeti.CoordinateSpace n, ℂ)) i)

lemma closedReconAmbientCLM_toBessel (cov : ClosedChartCover n M) (r : ℝ)
    (w : Fin cov.count → 𝓢(TauCeti.CoordinateSpace n, ℂ)) :
    closedReconAmbientCLM cov r
        (WithLp.toLp 2 fun i ↦ SchwartzMap.toBesselPotentialSpaceCLM r 2 (w i)) =
      (embedClosedSmooth cov r (closedReconSmooth cov w)).1 := by
  refine PiLp.ext fun j ↦ ?_
  change (closedReconAmbientCLM cov r
      (WithLp.toLp 2 fun i ↦ SchwartzMap.toBesselPotentialSpaceCLM r 2 (w i))) j =
    SchwartzMap.toBesselPotentialSpaceCLM r 2 (closedLocSchwartz cov j (closedReconSmooth cov w))
  simp only [closedReconAmbientCLM, FunLike.coe_sum, Finset.sum_apply, WithLp.ofLp_sum,
    ContinuousLinearMap.comp_apply, PiLp.proj_apply, piLpSingleCLM_apply, closedReconSmooth,
    map_sum]
  rw [Finset.sum_eq_single j]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [↓reduceDIte]
    exact (exists_closedLoc_recon_CLM cov r j i).choose_spec (w i)
  · intro j' _ hj'
    simp [hj'.symm]
  · intro hj; exact (hj (Finset.mem_univ j)).elim

/-- Continuous linear reconstruction $R_r : \bigoplus_i H^r(\mathbb{R}^n) \to H^r(M)$. -/
def closedReconCLM (cov : ClosedChartCover n M) (r : ℝ) :
    ClosedAmbient cov r →L[ℂ] ClosedSobolevSpace cov r :=
  (closedReconAmbientCLM cov r).codRestrict (closedSobolevSubmodule cov r) fun v ↦ by
    have hcl : closedReconAmbientCLM cov r '' Set.range
        (fun w : Fin cov.count → 𝓢(TauCeti.CoordinateSpace n, ℂ) ↦
          (WithLp.toLp 2 fun i ↦ SchwartzMap.toBesselPotentialSpaceCLM r 2 (w i) :
            ClosedAmbient cov r)) ⊆
        (closedSobolevSubmodule cov r : Set (ClosedAmbient cov r)) := by
      rintro _ ⟨_, ⟨w, rfl⟩, rfl⟩
      rw [closedReconAmbientCLM_toBessel]
      exact (embedClosedSmooth cov r (closedReconSmooth cov w)).2
    have hv : v ∈ closure (Set.range
        (fun w : Fin cov.count → 𝓢(TauCeti.CoordinateSpace n, ℂ) ↦
          (WithLp.toLp 2 fun i ↦ SchwartzMap.toBesselPotentialSpaceCLM r 2 (w i) :
            ClosedAmbient cov r))) := (denseRange_schwartzTuple cov r) v
    exact closure_minimal hcl
      (Submodule.isClosed_topologicalClosure (LinearMap.range (closedLocAmbient cov r)))
      (image_closure_subset_closure_image (closedReconAmbientCLM cov r).continuous ⟨v, hv, rfl⟩)

lemma closedReconCLM_toBessel (cov : ClosedChartCover n M) (r : ℝ)
    (w : Fin cov.count → 𝓢(TauCeti.CoordinateSpace n, ℂ)) :
    closedReconCLM cov r
        (WithLp.toLp 2 fun i ↦ SchwartzMap.toBesselPotentialSpaceCLM r 2 (w i)) =
      embedClosedSmooth cov r (closedReconSmooth cov w) :=
  Subtype.ext (closedReconAmbientCLM_toBessel cov r w)

/-- Sesquilinear Sobolev duality pairing $H^{-r}(M) \times H^r(M) \to \mathbb{C}$. -/
def closedPairing (cov : ClosedChartCover n M) (r : ℝ)
    (w : ClosedSobolevSpace cov (-r)) (u : ClosedSobolevSpace cov r) : ℂ :=
  ∑ i : Fin cov.count, besselPairing r (w.1 i) (u.1 i)

/-- Ambient Riesz-duality map sending `w : H^{-r}(M)` into `H^r(M)` via coordinatewise
`besselRieszEquiv r` followed by orthogonal projection onto `H^r(M)`. -/
def closedDualFwd (cov : ClosedChartCover n M) (r : ℝ) :
    ClosedSobolevSpace cov (-r) →L[ℂ] ClosedSobolevSpace cov r :=
  (closedSobolevSubmodule cov r).orthogonalProjectionOnto ∘L
    (∑ i : Fin cov.count,
      piLpSingleCLM (fun _ : Fin cov.count ↦ H^{r}(TauCeti.CoordinateSpace n, ℂ)) i ∘L
        (besselRieszEquiv r).toContinuousLinearEquiv.toContinuousLinearMap ∘L
          (PiLp.proj (𝕜 := ℂ) 2
            (fun _ : Fin cov.count ↦ H^{-r}(TauCeti.CoordinateSpace n, ℂ)) i)) ∘L
    (closedSobolevSubmodule cov (-r)).subtypeL

lemma inner_closedDualFwd (cov : ClosedChartCover n M) (r : ℝ)
    (w : ClosedSobolevSpace cov (-r)) (u : ClosedSobolevSpace cov r) :
    ⟪closedDualFwd cov r w, u⟫_ℂ = closedPairing cov r w u := by
  let v : ClosedAmbient cov r := WithLp.toLp 2 fun i ↦ besselRieszEquiv r (w.1 i)
  have hv_eq : closedDualFwd cov r w =
      (closedSobolevSubmodule cov r).orthogonalProjectionOnto v := by
    dsimp only [closedDualFwd, ContinuousLinearMap.comp_apply]
    congr 1
    refine PiLp.ext fun j ↦ ?_
    simp only [FunLike.coe_sum, Finset.sum_apply, WithLp.ofLp_sum, ContinuousLinearMap.comp_apply,
      Submodule.coe_subtypeL, Submodule.subtype_apply, PiLp.proj_apply, piLpSingleCLM_apply, v]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij; simp [hij.symm]
    · intro hj; exact (hj (Finset.mem_univ j)).elim
  rw [hv_eq, Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact inner_besselRieszEquiv r (w.1 i) (u.1 i)

/-- Explicit continuous inverse to `closedDualFwd cov r`, defined by coordinatewise
`(besselRieszEquiv r).symm` followed by `closedReconCLM cov (-r)`. -/
def closedDualInv (cov : ClosedChartCover n M) (r : ℝ) :
    ClosedSobolevSpace cov r →L[ℂ] ClosedSobolevSpace cov (-r) :=
  closedReconCLM cov (-r) ∘L
    (∑ i : Fin cov.count,
      piLpSingleCLM (fun _ : Fin cov.count ↦ H^{-r}(TauCeti.CoordinateSpace n, ℂ)) i ∘L
        (besselRieszEquiv r).symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
          (PiLp.proj (𝕜 := ℂ) 2
            (fun _ : Fin cov.count ↦ H^{r}(TauCeti.CoordinateSpace n, ℂ)) i)) ∘L
    (closedSobolevSubmodule cov r).subtypeL

variable [MeasurableSpace M] [BorelSpace M]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) (fun y : M ↦ TangentSpace (𝓡 n) y)]

lemma closedPairing_embedClosedSmooth (cov : ClosedChartCover n M) (r : ℝ)
    (g h : C^∞⟮𝓡 n, M; 𝓘(ℝ, ℂ), ℂ⟯) :
    closedPairing cov r (embedClosedSmooth cov (-r) g) (embedClosedSmooth cov r h) =
      closedInner g h := by
  rw [closedInner_eq_sum_integral cov g h]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact besselPairing_toBessel r (closedLocSchwartz cov i g) (closedLocSchwartz cov i h)

lemma closedPairing_recon_left (cov : ClosedChartCover n M) (r : ℝ)
    (v : ClosedAmbient cov (-r)) (g : C^∞⟮𝓡 n, M; 𝓘(ℝ, ℂ), ℂ⟯) :
    closedPairing cov r (closedReconCLM cov (-r) v) (embedClosedSmooth cov r g) =
      ∑ i : Fin cov.count, besselPairing r (v i)
        (SchwartzMap.toBesselPotentialSpaceCLM r 2 (closedLocSchwartz cov i g)) := by
  let F : Fin cov.count → Type := fun _ ↦ H^{-r}(TauCeti.CoordinateSpace n, ℂ)
  have hc1 : Continuous fun z : ClosedAmbient cov (-r) ↦
      closedPairing cov r (closedReconCLM cov (-r) z) (embedClosedSmooth cov r g) :=
    continuous_finsetSum _ fun i _ ↦
      (continuous_besselPairing_left r _).comp
        (((PiLp.proj (𝕜 := ℂ) 2 F i).continuous.comp continuous_subtype_val).comp
          (closedReconCLM cov (-r)).continuous)
  have hc2 : Continuous fun z : ClosedAmbient cov (-r) ↦
      ∑ i : Fin cov.count, besselPairing r (z i)
        (SchwartzMap.toBesselPotentialSpaceCLM r 2 (closedLocSchwartz cov i g)) :=
    continuous_finsetSum _ fun i _ ↦
      (continuous_besselPairing_left r _).comp (PiLp.proj (𝕜 := ℂ) 2 F i).continuous
  refine congrFun ((denseRange_schwartzTuple cov (-r)).equalizer hc1 hc2 (funext fun w ↦ ?_)) v
  dsimp only [Function.comp_apply]
  rw [closedReconCLM_toBessel, closedPairing_embedClosedSmooth, ← closedInner_conj_symm,
    closedInner_closedReconSmooth cov g w, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [besselPairing_toBessel, ← integral_conj]
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  simp [mul_comm]

lemma closedPairing_recon_right (cov : ClosedChartCover n M) (r : ℝ)
    (w : ClosedSobolevSpace cov (-r)) (φ : Fin cov.count → 𝓢(TauCeti.CoordinateSpace n, ℂ)) :
    closedPairing cov r w (embedClosedSmooth cov r (closedReconSmooth cov φ)) =
      ∑ i : Fin cov.count, besselPairing r (w.1 i)
        (SchwartzMap.toBesselPotentialSpaceCLM r 2 (φ i)) := by
  let F : Fin cov.count → Type := fun _ ↦ H^{-r}(TauCeti.CoordinateSpace n, ℂ)
  have hc1 : Continuous fun z : ClosedSobolevSpace cov (-r) ↦
      closedPairing cov r z (embedClosedSmooth cov r (closedReconSmooth cov φ)) :=
    continuous_finsetSum _ fun i _ ↦
      (continuous_besselPairing_left r _).comp
        ((PiLp.proj (𝕜 := ℂ) 2 F i).continuous.comp continuous_subtype_val)
  have hc2 : Continuous fun z : ClosedSobolevSpace cov (-r) ↦
      ∑ i : Fin cov.count, besselPairing r (z.1 i)
        (SchwartzMap.toBesselPotentialSpaceCLM r 2 (φ i)) :=
    continuous_finsetSum _ fun i _ ↦
      (continuous_besselPairing_left r _).comp
        ((PiLp.proj (𝕜 := ℂ) 2 F i).continuous.comp continuous_subtype_val)
  refine congrFun ((denseRange_embedClosedSmooth cov (-r)).equalizer hc1 hc2 (funext fun g ↦ ?_)) w
  simp only [Function.comp_apply, closedPairing_embedClosedSmooth,
    closedInner_closedReconSmooth cov g φ, embedClosedSmooth_val_apply]
  exact Finset.sum_congr rfl fun i _ ↦ (besselPairing_toBessel r _ _).symm

lemma closedDualFwd_closedDualInv (cov : ClosedChartCover n M) (r : ℝ)
    (u : ClosedSobolevSpace cov r) : closedDualFwd cov r (closedDualInv cov r u) = u := by
  refine ext_inner_right ℂ fun z ↦ ?_
  have hc1 : Continuous fun z' : ClosedSobolevSpace cov r ↦
      ⟪closedDualFwd cov r (closedDualInv cov r u), z'⟫_ℂ :=
    continuous_const.inner continuous_id
  have hc2 : Continuous fun z' : ClosedSobolevSpace cov r ↦ ⟪u, z'⟫_ℂ :=
    continuous_const.inner continuous_id
  refine congrFun ((denseRange_embedClosedSmooth cov r).equalizer hc1 hc2 (funext fun g ↦ ?_)) z
  simp only [Function.comp_apply, inner_closedDualFwd]
  let v : ClosedAmbient cov (-r) := WithLp.toLp 2 fun i ↦ (besselRieszEquiv r).symm (u.1 i)
  have hinv : closedDualInv cov r u = closedReconCLM cov (-r) v := by
    dsimp only [closedDualInv, ContinuousLinearMap.comp_apply]
    congr 1
    refine PiLp.ext fun j ↦ ?_
    simp only [FunLike.coe_sum, Finset.sum_apply, WithLp.ofLp_sum, ContinuousLinearMap.comp_apply,
      Submodule.coe_subtypeL, Submodule.subtype_apply, PiLp.proj_apply, piLpSingleCLM_apply, v]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij; simp [hij.symm]
    · intro hj; exact (hj (Finset.mem_univ j)).elim
  rw [hinv, closedPairing_recon_left cov r v g]
  change ∑ i : Fin cov.count, besselPairing r ((besselRieszEquiv r).symm (u.1 i))
      ((embedClosedSmooth cov r g).1 i) = ⟪u, embedClosedSmooth cov r g⟫_ℂ
  rw [Submodule.coe_inner, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ besselPairing_symm_toBessel r (u.1 i) _

lemma closedDualFwd_injective (cov : ClosedChartCover n M) (r : ℝ) :
    Function.Injective (closedDualFwd cov r) := by
  intro w₁ w₂ h
  have h0 : closedDualFwd cov r (w₁ - w₂) = 0 := by rw [map_sub, h, sub_self]
  have hpair : ∀ u : ClosedSobolevSpace cov r, closedPairing cov r (w₁ - w₂) u = 0 := fun u ↦ by
    rw [← inner_closedDualFwd, h0, inner_zero_left]
  apply sub_eq_zero.mp
  apply Subtype.ext
  refine PiLp.ext fun i ↦ ?_
  have hbi : ∀ φ : 𝓢(TauCeti.CoordinateSpace n, ℂ),
      besselPairing r ((w₁ - w₂).1 i) (SchwartzMap.toBesselPotentialSpaceCLM r 2 φ) = 0 := by
    intro φ
    let ψ : Fin cov.count → 𝓢(TauCeti.CoordinateSpace n, ℂ) :=
      fun j ↦ if hj : j = i then φ else 0
    have hp := hpair (embedClosedSmooth cov r (closedReconSmooth cov ψ))
    rw [closedPairing_recon_right cov r (w₁ - w₂) ψ, Finset.sum_eq_single i] at hp
    · simpa [ψ] using hp
    · intro j _ hji
      simp only [ψ, hji, ↓reduceDIte, map_zero, besselPairing, map_zero]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  have hriesz : besselRieszEquiv r ((w₁ - w₂).1 i) = 0 := by
    refine ext_inner_right ℂ fun z ↦ ?_
    rw [inner_zero_left]
    exact congrFun ((SchwartzMap.denseRange_toBesselPotentialSpaceCLM (p := 2) r
      ENNReal.ofNat_ne_top).equalizer (continuous_const.inner continuous_id) continuous_const
        (funext fun φ ↦ by
          simp only [Function.comp_apply, id_eq, inner_besselRieszEquiv, hbi φ])) z
  exact (besselRieszEquiv r).injective (by rw [hriesz]; simp)

/-- Complex-linear Hilbert-duality equivalence $I_r : H^{-r}(M) \simeq_L H^r(M)$ satisfying
$\langle I_r w, u \rangle_{H^r(M)} = \text{closedPairing}_r(w, u)$. -/
def closedDualIntertwiner (cov : ClosedChartCover n M) (r : ℝ) :
    ClosedSobolevSpace cov (-r) ≃L[ℂ] ClosedSobolevSpace cov r where
  toLinearMap := (closedDualFwd cov r).toLinearMap
  invFun := closedDualInv cov r
  left_inv _ := closedDualFwd_injective cov r (closedDualFwd_closedDualInv cov r _)
  right_inv := closedDualFwd_closedDualInv cov r
  continuous_toFun := (closedDualFwd cov r).continuous
  continuous_invFun := (closedDualInv cov r).continuous

lemma inner_closedDualIntertwiner (cov : ClosedChartCover n M) (r : ℝ)
    (w : ClosedSobolevSpace cov (-r)) (u : ClosedSobolevSpace cov r) :
    ⟪closedDualIntertwiner cov r w, u⟫_ℂ = closedPairing cov r w u :=
  inner_closedDualFwd cov r w u

/-- **Hilbert-Adjoint Intertwining Theorem** on $H^r(M)$: if $T : H^r(M) \to H^s(M)$ and
$T_{\mathrm{adj}} : H^{-s}(M) \to H^{-r}(M)$ extend formally adjoint operators $L, L^\dagger$ on
$C^\infty(M; \mathbb{C})$, then $T^* = I_r \circ T_{\mathrm{adj}} \circ I_s^{-1}$. -/
theorem adjoint_eq_closedDualIntertwiner_comp (cov : ClosedChartCover n M) {r s : ℝ}
    {L Ladj : C^∞⟮𝓡 n, M; 𝓘(ℝ, ℂ), ℂ⟯ →ₗ[ℂ] C^∞⟮𝓡 n, M; 𝓘(ℝ, ℂ), ℂ⟯}
    (hadj : HasFormalAdjoint closedInner L Ladj)
    (T : ClosedSobolevSpace cov r →L[ℂ] ClosedSobolevSpace cov s)
    (Tadj : ClosedSobolevSpace cov (-s) →L[ℂ] ClosedSobolevSpace cov (-r))
    (hT : ∀ g, T (embedClosedSmooth cov r g) = embedClosedSmooth cov s (L g))
    (hTadj : ∀ h, Tadj (embedClosedSmooth cov (-s) h) = embedClosedSmooth cov (-r) (Ladj h)) :
    ContinuousLinearMap.adjoint T =
      (closedDualIntertwiner cov r).toContinuousLinearMap ∘L Tadj ∘L
        (closedDualIntertwiner cov s).symm.toContinuousLinearMap := by
  refine ContinuousLinearMap.ext fun y ↦ ?_
  have hdense_y : DenseRange (fun h : C^∞⟮𝓡 n, M; 𝓘(ℝ, ℂ), ℂ⟯ ↦
      closedDualIntertwiner cov s (embedClosedSmooth cov (-s) h)) :=
    (closedDualIntertwiner cov s).toHomeomorph.surjective.denseRange.comp
      (denseRange_embedClosedSmooth cov (-s)) (closedDualIntertwiner cov s).continuous
  refine congrFun (hdense_y.equalizer (ContinuousLinearMap.adjoint T).continuous
    ((closedDualIntertwiner cov r).continuous.comp
      (Tadj.continuous.comp (closedDualIntertwiner cov s).symm.continuous))
    (funext fun h ↦ ?_)) y
  refine ext_inner_right ℂ fun x ↦ ?_
  refine congrFun ((denseRange_embedClosedSmooth cov r).equalizer
    (continuous_const.inner continuous_id) (continuous_const.inner continuous_id)
    (funext fun g ↦ ?_)) x
  simp only [Function.comp_apply, id_eq, ContinuousLinearEquiv.symm_apply_apply,
    ContinuousLinearMap.adjoint_inner_left, hT g, hTadj h,
    inner_closedDualIntertwiner, closedPairing_embedClosedSmooth]
  exact hadj h g

end ClosedSobolev

end ClosedManifold

end Microlocal
