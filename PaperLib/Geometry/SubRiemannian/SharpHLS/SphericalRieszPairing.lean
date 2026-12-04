module

public import PaperLib.Analysis.MvPolynomial.SphericalRieszKernel
public import PaperLib.Geometry.SubRiemannian.SharpHLS.Defs

import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import PaperLib.Analysis.MetricMeasure.RieszPotential

/-!
# Cayley $L^p$ Transfer and Strict Positive-Definiteness of the Spherical Riesz Pairing

This module establishes the isometric CR Cayley $L^{p_{n, d}}$ transfer between `CRHeisenberg n`
and the unit sphere $S^{2n+1} \subset \mathbb{C}^{n+1}$, the exact intertwining identity and
$L^p \times L^p$ boundedness of `sphericalRieszPairing`, the general weighted spectral lower bound
on folded real biharmonic modes, and strict positive-definiteness and Cauchy–Schwarz rigidity on
$L^{p_{n, d}}(S^{2n+1}; \mathbb{R})$.

## Main definitions

* `PaperLib.SharpHLS.cayleyToSphere`, `PaperLib.SharpHLS.sphereToCayley`: isometric $L^p$ transfer
  operators between `CRHeisenberg n` and $S^{2n+1} \subset \mathbb{C}^{n+1}$.
* `PaperLib.SharpHLS.sphericalRieszPairing`, `PaperLib.SharpHLS.sphericalCayleyScale`: the
  symmetric spherical Riesz bilinear form on $S^{2n+1}$ and its Cayley scaling factor.

## Main results

* `PaperLib.SharpHLS.eLpNorm_sphereToCayley`, `PaperLib.SharpHLS.eLpNorm_cayleyToSphere`,
  `PaperLib.SharpHLS.integrable_sphericalRieszPairing_prod`,
  `PaperLib.SharpHLS.sphericalRieszPairing_eq_heisenberg`,
  `PaperLib.SharpHLS.exists_abs_sphericalRieszPairing_le`: isometric $L^p$ equivalence, product
  integrability, exact Cayley intertwining, and $L^p \times L^p$ boundedness.
* `PaperLib.SharpHLS.weightedSphericalRiesz_ge_realFolded_proj`,
  `PaperLib.SharpHLS.sphericalRieszPairing_ge_realFolded_proj`,
  `PaperLib.SharpHLS.ae_eq_zero_of_forall_integral_realFolded_eq_zero`: spectral lower bounds for
  weighted spherical Riesz quadratic forms and completeness of folded real biharmonics in
  $L^p(S^{2n+1}; \mathbb{R})$.
* `PaperLib.SharpHLS.sphericalRieszPairing_nonneg`,
  `PaperLib.SharpHLS.sphericalRieszPairing_eq_zero_iff`,
  `PaperLib.SharpHLS.sphericalRieszPairing_cauchySchwarz`,
  `PaperLib.SharpHLS.sphericalRieszPairing_cauchySchwarz_eq_iff`: strict positive-definiteness and
  Cauchy–Schwarz equality characterization on $L^p(S^{2n+1}; \mathbb{R})$.

## References

* R. L. Frank and E. H. Lieb, *Sharp constants in several inequalities on the Heisenberg group*,
  Ann. of Math. (2) **176** (2012), no. 1, 349–381.
* E. H. Lieb, *Sharp constants in the Hardy–Littlewood–Sobolev and related inequalities*,
  Ann. of Math. (2) **118** (1983), no. 2, 349–374.
* T. P. Branson, L. Fontana, and C. Morpurgo, *Moser–Trudinger and Beckner–Onofri's inequalities on
  the CR sphere*, Ann. of Math. (2) **177** (2013), no. 1, 1–52.
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal Nat NNReal ComplexConjugate

namespace PaperLib.SharpHLS

local notation "CSp " m:max => Metric.sphere (0 : EuclideanSpace ℂ (Fin m)) 1
local notation "CVol " m:max =>
  Measure.toSphere (volume : Measure (EuclideanSpace ℂ (Fin m)))

/-! ### Section 1: Cayley-to-Sphere Isometric $L^p$ Transfer and Spherical Riesz Pairing -/

section CayleyTransfer

/-- Isometric $L^p$ transfer from `CRHeisenberg n` to $S^{2n+1} \subset \mathbb{C}^{n+1}$ via the
inverse CR Cayley transform, vanishing at the south pole. -/
noncomputable def cayleyToSphere (n : ℕ) (d : ℝ) (f : CRHeisenberg n → ℝ)
    (ζ : CSp (n + 1)) : ℝ :=
  if ζ = CRHeisenberg.southPole n then 0
  else CRHeisenberg.cayleyJacobian (CRHeisenberg.cayleyInv ζ) ^
      (-(1 / CRHeisenberg.hlsExp n d)) * f (CRHeisenberg.cayleyInv ζ)

/-- Definitional unfolding of `cayleyToSphere`. -/
theorem cayleyToSphere_def (n : ℕ) (d : ℝ) (f : CRHeisenberg n → ℝ) (ζ : CSp (n + 1)) :
    cayleyToSphere n d f ζ =
      if ζ = CRHeisenberg.southPole n then 0
      else CRHeisenberg.cayleyJacobian (CRHeisenberg.cayleyInv ζ) ^
          (-(1 / CRHeisenberg.hlsExp n d)) * f (CRHeisenberg.cayleyInv ζ) := by
  unfold cayleyToSphere; rfl

/-- Isometric $L^p$ transfer from $S^{2n+1} \subset \mathbb{C}^{n+1}$ to `CRHeisenberg n` via the
CR Cayley transform. -/
noncomputable def sphereToCayley (n : ℕ) (d : ℝ) (F : CSp (n + 1) → ℝ)
    (η : CRHeisenberg n) : ℝ :=
  CRHeisenberg.cayleyJacobian η ^ (1 / CRHeisenberg.hlsExp n d) *
    F (CRHeisenberg.cayleyTransform η)

/-- Definitional unfolding of `sphereToCayley`. -/
theorem sphereToCayley_def (n : ℕ) (d : ℝ) (F : CSp (n + 1) → ℝ) (η : CRHeisenberg n) :
    sphereToCayley n d F η =
      CRHeisenberg.cayleyJacobian η ^ (1 / CRHeisenberg.hlsExp n d) *
        F (CRHeisenberg.cayleyTransform η) := by
  unfold sphereToCayley; rfl

/-- The spherical Riesz bilinear pairing on $S^{2n+1} \subset \mathbb{C}^{n+1}$ for parameter
$\gamma = (Q_n - d) / 2$. -/
noncomputable def sphericalRieszPairing (n : ℕ) (d : ℝ) (F G : CSp (n + 1) → ℝ) : ℝ :=
  ∫ ζ, (∫ ζ', MvPolynomial.sphericalRieszKernel n (((CRHeisenberg.homogDim n : ℝ) - d) / 2)
      ζ ζ' * F ζ * G ζ' ∂CVol (n + 1)) ∂CVol (n + 1)

/-- Definitional unfolding of `sphericalRieszPairing`. -/
theorem sphericalRieszPairing_def (n : ℕ) (d : ℝ) (F G : CSp (n + 1) → ℝ) :
    sphericalRieszPairing n d F G =
      ∫ ζ, (∫ ζ', MvPolynomial.sphericalRieszKernel n
          (((CRHeisenberg.homogDim n : ℝ) - d) / 2) ζ ζ' * F ζ * G ζ'
        ∂CVol (n + 1)) ∂CVol (n + 1) := by
  unfold sphericalRieszPairing; rfl

/-- The Cayley-to-sphere scaling constant $2^{d n / (2(n + 1))}$ intertwining
`sphericalRieszPairing` with the Heisenberg Korányi Riesz integral. -/
noncomputable def sphericalCayleyScale (n : ℕ) (d : ℝ) : ℝ :=
  (2 : ℝ) ^ (d * (n : ℝ) / (2 * ((n : ℝ) + 1)))

/-- Definitional unfolding of `sphericalCayleyScale`. -/
theorem sphericalCayleyScale_def (n : ℕ) (d : ℝ) :
    sphericalCayleyScale n d = (2 : ℝ) ^ (d * (n : ℝ) / (2 * ((n : ℝ) + 1))) := by
  unfold sphericalCayleyScale; rfl

private lemma homogDim_eq (n : ℕ) : (CRHeisenberg.homogDim n : ℝ) = 2 * ((n : ℝ) + 1) := by
  rw [CRHeisenberg.homogDim_def]; push_cast; ring

private lemma continuous_cayleyJacobian_aux (n : ℕ) :
    Continuous (CRHeisenberg.cayleyJacobian (n := n)) := by
  rw [show CRHeisenberg.cayleyJacobian (n := n) = fun p ↦
      (2 : ℝ) ^ (2 * n + 1) / ((1 + ‖p.horiz‖ ^ 2) ^ 2 + p.vert ^ 2) ^ (n + 1) from
    funext fun p ↦ by rw [CRHeisenberg.cayleyJacobian_def, CRHeisenberg.cayleyRho_def]]
  exact continuous_const.div
    ((((continuous_const.add (CRHeisenberg.continuous_horiz.norm.pow 2)).pow 2).add
      (CRHeisenberg.continuous_vert.pow 2)).pow (n + 1))
    fun p ↦ pow_ne_zero _ (CRHeisenberg.cayleyRho_pos p).ne'

private lemma continuous_cayleyTransform_aux (n : ℕ) :
    Continuous (CRHeisenberg.cayleyTransform (n := n)) := by
  have hD : Continuous (CRHeisenberg.cayleyDenom (n := n)) := by
    rw [show CRHeisenberg.cayleyDenom (n := n) = fun p ↦
        ((1 + ‖p.horiz‖ ^ 2 : ℝ) : ℂ) - Complex.I * (p.vert : ℂ) from
      funext CRHeisenberg.cayleyDenom_def]
    exact (Complex.continuous_ofReal.comp
      (continuous_const.add (CRHeisenberg.continuous_horiz.norm.pow 2))).sub
      (continuous_const.mul (Complex.continuous_ofReal.comp CRHeisenberg.continuous_vert))
  have hpi : Continuous (fun p : CRHeisenberg n ↦ WithLp.ofLp (CRHeisenberg.cayleyAmbient p)) := by
    refine continuous_pi fun i ↦ Fin.lastCases ?_ (fun j ↦ ?_) i
    · rw [show (fun p : CRHeisenberg n ↦ CRHeisenberg.cayleyAmbient p (Fin.last n)) =
          fun p ↦ (2 : ℂ) / CRHeisenberg.cayleyDenom p - 1 from
        funext CRHeisenberg.cayleyAmbient_last_eq]
      exact (continuous_const.div hD CRHeisenberg.cayleyDenom_ne_zero).sub continuous_const
    · rw [show (fun p : CRHeisenberg n ↦ CRHeisenberg.cayleyAmbient p j.castSucc) =
          fun p ↦ 2 * p.horiz j / CRHeisenberg.cayleyDenom p from
        funext fun p ↦ CRHeisenberg.cayleyAmbient_castSucc p j]
      exact (continuous_const.mul ((EuclideanSpace.proj j).continuous.comp
        CRHeisenberg.continuous_horiz)).div hD CRHeisenberg.cayleyDenom_ne_zero
  exact ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (n + 1) ↦ ℂ)).symm.continuous.comp
    hpi).subtype_mk fun p ↦ mem_sphere_zero_iff_norm.mpr (CRHeisenberg.norm_cayleyAmbient p)

private lemma measurableEmbedding_cayleyTransform_aux (n : ℕ) :
    MeasurableEmbedding (CRHeisenberg.cayleyTransform (n := n)) := by
  have h_emb : MeasurableEmbedding
      (CRHeisenberg.cayleyTransform (n := n) ∘ (CRHeisenberg.euclidCoords n).symm) :=
    ((continuous_cayleyTransform_aux n).comp (CRHeisenberg.euclidCoords n).symm.continuous)
      |>.measurableEmbedding
        (CRHeisenberg.cayleyTransform_injective.comp (CRHeisenberg.euclidCoords n).symm.injective)
  rw [show CRHeisenberg.cayleyTransform (n := n) =
      (CRHeisenberg.cayleyTransform (n := n) ∘ (CRHeisenberg.euclidCoords n).symm) ∘
        CRHeisenberg.euclidCoords n by funext p; simp]
  exact h_emb.comp (CRHeisenberg.euclidCoords n).measurableEmbedding

private lemma toSphere_singleton_southPole (n : ℕ) :
    (CVol (n + 1)) ({CRHeisenberg.southPole n} : Set (CSp (n + 1))) = 0 := by
  have h := CRHeisenberg.lintegral_sphere_eq_lintegral_cayley (n := n)
    (Set.indicator {CRHeisenberg.southPole n} 1)
  rw [lintegral_indicator_one (measurableSet_singleton _)] at h
  rw [h, show (fun p : CRHeisenberg n ↦ ENNReal.ofReal (CRHeisenberg.cayleyJacobian p) *
      Set.indicator {CRHeisenberg.southPole n} 1 (CRHeisenberg.cayleyTransform p)) =
      fun _ ↦ (0 : ℝ≥0∞) from funext fun p ↦ by
        rw [Set.indicator_of_notMem (Set.notMem_singleton_iff.mpr
          (CRHeisenberg.cayleyTransform_ne_southPole p)), mul_zero], lintegral_zero]

/-- Left inverse identity `sphereToCayley n d (cayleyToSphere n d f) η = f η`. -/
@[simp]
theorem sphereToCayley_cayleyToSphere (n : ℕ) (d : ℝ) (f : CRHeisenberg n → ℝ)
    (η : CRHeisenberg n) :
    sphereToCayley n d (cayleyToSphere n d f) η = f η := by
  rw [sphereToCayley_def, cayleyToSphere_def]
  simp only [CRHeisenberg.cayleyTransform_ne_southPole η, ↓reduceIte,
    CRHeisenberg.cayleyInv_cayleyTransform, ← mul_assoc,
    ← Real.rpow_add (CRHeisenberg.cayleyJacobian_pos η), add_neg_cancel, Real.rpow_zero, one_mul]

/-- Almost-everywhere right inverse identity
`cayleyToSphere n d (sphereToCayley n d F) =ᵐ[CVol (n + 1)] F`. -/
theorem cayleyToSphere_sphereToCayley_ae (n : ℕ) (d : ℝ) (F : CSp (n + 1) → ℝ) :
    cayleyToSphere n d (sphereToCayley n d F) =ᵐ[CVol (n + 1)] F := by
  have hne : ∀ᵐ ζ ∂CVol (n + 1), ζ ≠ CRHeisenberg.southPole n := by
    rw [ae_iff]; simpa using toSphere_singleton_southPole n
  filter_upwards [hne] with ζ hζ
  rw [cayleyToSphere_def]
  simp only [hζ, ↓reduceIte, sphereToCayley_def, CRHeisenberg.cayleyTransform_cayleyInv hζ,
    ← mul_assoc, ← Real.rpow_add (CRHeisenberg.cayleyJacobian_pos _), neg_add_cancel,
    Real.rpow_zero, one_mul]

private lemma aestronglyMeasurable_sphereToCayley_iff (n : ℕ) (d : ℝ) (F : CSp (n + 1) → ℝ) :
    AEStronglyMeasurable (sphereToCayley n d F) (HomogeneousGroup.haarMeasure (CRHeisenberg n)) ↔
      AEStronglyMeasurable F (CVol (n + 1)) := by
  let μ := HomogeneousGroup.haarMeasure (CRHeisenberg n)
  let w : CRHeisenberg n → ℝ≥0 := fun p ↦ Real.toNNReal (CRHeisenberg.cayleyJacobian p)
  have hw_meas : Measurable w := (continuous_cayleyJacobian_aux n).measurable.real_toNNReal
  have hJ_meas : Measurable (fun p : CRHeisenberg n ↦ CRHeisenberg.cayleyJacobian p) :=
    (continuous_cayleyJacobian_aux n).measurable
  have hdens : μ.withDensity (fun p ↦ ENNReal.ofReal (CRHeisenberg.cayleyJacobian p)) =
      μ.withDensity (fun p ↦ (w p : ℝ≥0∞)) := rfl
  have hmap : AEStronglyMeasurable F (CVol (n + 1)) ↔
      AEStronglyMeasurable (fun η ↦ (w η : ℝ) • F (CRHeisenberg.cayleyTransform η)) μ := by
    rw [← CRHeisenberg.map_cayleyTransform_withDensity_haarMeasure n, hdens,
      (measurableEmbedding_cayleyTransform_aux n).aestronglyMeasurable_map_iff,
      aestronglyMeasurable_withDensity_iff hw_meas]; rfl
  rw [hmap]
  have hw_eq (η : CRHeisenberg n) : (w η : ℝ) = CRHeisenberg.cayleyJacobian η :=
    Real.coe_toNNReal _ (CRHeisenberg.cayleyJacobian_pos η).le
  constructor
  · intro h
    have heq : (fun η ↦ (w η : ℝ) • F (CRHeisenberg.cayleyTransform η)) = fun η ↦
        CRHeisenberg.cayleyJacobian η ^ (1 - 1 / CRHeisenberg.hlsExp n d) *
          sphereToCayley n d F η := funext fun η ↦ by
      rw [hw_eq, smul_eq_mul, sphereToCayley_def, ← mul_assoc,
        ← Real.rpow_add (CRHeisenberg.cayleyJacobian_pos η), sub_add_cancel, Real.rpow_one]
    rw [heq]; exact (hJ_meas.pow_const _).aestronglyMeasurable.mul h
  · intro h
    have heq : sphereToCayley n d F = fun η ↦
        CRHeisenberg.cayleyJacobian η ^ (1 / CRHeisenberg.hlsExp n d - 1) *
          ((w η : ℝ) • F (CRHeisenberg.cayleyTransform η)) := funext fun η ↦ by
      rw [hw_eq, smul_eq_mul, sphereToCayley_def, ← mul_assoc,
        ← Real.rpow_add_one (CRHeisenberg.cayleyJacobian_pos η).ne', sub_add_cancel]
    rw [heq]; exact (hJ_meas.pow_const _).aestronglyMeasurable.mul h

/-- **Isometric $L^p$ transfer from sphere to Heisenberg group** ($d < Q_n$). -/
theorem eLpNorm_sphereToCayley {n : ℕ} {d : ℝ} (hdQ : d < (CRHeisenberg.homogDim n : ℝ))
    (F : CSp (n + 1) → ℝ) :
    eLpNorm (sphereToCayley n d F) (ENNReal.ofReal (CRHeisenberg.hlsExp n d))
        (HomogeneousGroup.haarMeasure (CRHeisenberg n)) =
      eLpNorm F (ENNReal.ofReal (CRHeisenberg.hlsExp n d)) (CVol (n + 1)) := by
  let μ := HomogeneousGroup.haarMeasure (CRHeisenberg n)
  let p := CRHeisenberg.hlsExp n d
  have hp : 0 < p := CRHeisenberg.hlsExp_pos hdQ
  have hp_ne0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  by_cases hF : AEStronglyMeasurable F (CVol (n + 1))
  · have hS := (aestronglyMeasurable_sphereToCayley_iff n d F).mpr hF
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 ENNReal.ofReal_ne_top hS,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 ENNReal.ofReal_ne_top hF,
      ENNReal.toReal_ofReal hp.le, CRHeisenberg.lintegral_sphere_eq_lintegral_cayley]
    congr 1; refine lintegral_congr fun η ↦ ?_
    have hJ := CRHeisenberg.cayleyJacobian_pos η
    have hJr := Real.rpow_pos_of_pos hJ (1 / p)
    rw [sphereToCayley_def, Real.eNorm_eq_ofReal_abs, abs_mul, abs_of_pos hJr,
      ENNReal.ofReal_mul hJr.le, ENNReal.mul_rpow_of_nonneg _ _ hp.le,
      ENNReal.ofReal_rpow_of_pos hJr, ← Real.rpow_mul hJ.le, one_div_mul_cancel hp.ne',
      Real.rpow_one, ← Real.eNorm_eq_ofReal_abs]
  · rw [eLpNorm_of_not_aestronglyMeasurable (fun h ↦
        hF ((aestronglyMeasurable_sphereToCayley_iff n d F).mp h)),
      eLpNorm_of_not_aestronglyMeasurable hF]

/-- **Isometric $L^p$ transfer from Heisenberg group to sphere** ($d < Q_n$). -/
theorem eLpNorm_cayleyToSphere {n : ℕ} {d : ℝ} (hdQ : d < (CRHeisenberg.homogDim n : ℝ))
    (f : CRHeisenberg n → ℝ) :
    eLpNorm (cayleyToSphere n d f) (ENNReal.ofReal (CRHeisenberg.hlsExp n d)) (CVol (n + 1)) =
      eLpNorm f (ENNReal.ofReal (CRHeisenberg.hlsExp n d))
        (HomogeneousGroup.haarMeasure (CRHeisenberg n)) := by
  rw [← eLpNorm_sphereToCayley hdQ (cayleyToSphere n d f)]
  exact congrArg (fun g ↦ eLpNorm g _ _) (funext (sphereToCayley_cayleyToSphere n d f))

/-- `MemLp` equivalence for `sphereToCayley` ($d < Q_n$). -/
theorem memLp_sphereToCayley_iff {n : ℕ} {d : ℝ} (hdQ : d < (CRHeisenberg.homogDim n : ℝ))
    {F : CSp (n + 1) → ℝ} :
    MemLp (sphereToCayley n d F) (ENNReal.ofReal (CRHeisenberg.hlsExp n d))
        (HomogeneousGroup.haarMeasure (CRHeisenberg n)) ↔
      MemLp F (ENNReal.ofReal (CRHeisenberg.hlsExp n d)) (CVol (n + 1)) := by
  simp only [memLp_iff, eLpNorm_sphereToCayley hdQ]

/-- `MemLp` equivalence for `cayleyToSphere` ($d < Q_n$). -/
theorem memLp_cayleyToSphere_iff {n : ℕ} {d : ℝ} (hdQ : d < (CRHeisenberg.homogDim n : ℝ))
    {f : CRHeisenberg n → ℝ} :
    MemLp (cayleyToSphere n d f) (ENNReal.ofReal (CRHeisenberg.hlsExp n d)) (CVol (n + 1)) ↔
      MemLp f (ENNReal.ofReal (CRHeisenberg.hlsExp n d))
        (HomogeneousGroup.haarMeasure (CRHeisenberg n)) := by
  simp only [memLp_iff, eLpNorm_cayleyToSphere hdQ]

private lemma cayleyJacobian_rpow_mul_sphericalRieszKernel {n : ℕ} {d : ℝ}
    (hd0 : 0 < d) (hdQ : d < (CRHeisenberg.homogDim n : ℝ)) (η ξ : CRHeisenberg n) :
    CRHeisenberg.cayleyJacobian η * CRHeisenberg.cayleyJacobian ξ *
        MvPolynomial.sphericalRieszKernel n (((CRHeisenberg.homogDim n : ℝ) - d) / 2)
          (CRHeisenberg.cayleyTransform η) (CRHeisenberg.cayleyTransform ξ) =
      sphericalCayleyScale n d *
        (CRHeisenberg.cayleyJacobian η ^ (1 / CRHeisenberg.hlsExp n d) *
          CRHeisenberg.cayleyJacobian ξ ^ (1 / CRHeisenberg.hlsExp n d) /
          CRHeisenberg.koranyiNorm (η⁻¹ * ξ) ^ d) := by
  set γ : ℝ := ((CRHeisenberg.homogDim n : ℝ) - d) / 2
  set p : ℝ := CRHeisenberg.hlsExp n d
  have hQ_eq := homogDim_eq n
  have hγ_sub : γ - ((n : ℝ) + 1) = -d / 2 := by dsimp [γ]; rw [hQ_eq]; ring
  have h1p : 1 / p = 1 - d / (4 * ((n : ℝ) + 1)) := by
    dsimp [p]; rw [CRHeisenberg.hlsExp_def, hQ_eq]
    have hne : 2 * (2 * ((n : ℝ) + 1)) - d ≠ 0 := by linarith
    field_simp [hne]; ring
  by_cases hηξ : η = ξ
  · subst hηξ
    have hin : inner ℂ (CRHeisenberg.cayleyAmbient η) (CRHeisenberg.cayleyAmbient η) = 1 := by
      rw [inner_self_eq_norm_sq_to_K, CRHeisenberg.norm_cayleyAmbient]; simp
    rw [MvPolynomial.sphericalRieszKernel_def, CRHeisenberg.coe_cayleyTransform, hin, sub_self,
      norm_zero, hγ_sub, Real.zero_rpow (by linarith), inv_mul_cancel, CRHeisenberg.koranyiNorm_one,
      Real.zero_rpow hd0.ne', div_zero, mul_zero, mul_zero]
  · have hk_pos : 0 < CRHeisenberg.koranyiNorm (η⁻¹ * ξ) :=
      lt_of_le_of_ne (CRHeisenberg.koranyiNorm_nonneg _)
        (Ne.symm (CRHeisenberg.koranyiNorm_eq_zero_iff.not.mpr fun h ↦ hηξ (inv_mul_eq_one.mp h)))
    have hρη := CRHeisenberg.cayleyRho_pos η; have hρξ := CRHeisenberg.cayleyRho_pos ξ
    have hker : MvPolynomial.sphericalRieszKernel n γ
          (CRHeisenberg.cayleyTransform η) (CRHeisenberg.cayleyTransform ξ) =
        (2 : ℝ) ^ (-d / 2) * (CRHeisenberg.koranyiNorm (η⁻¹ * ξ) ^ d)⁻¹ *
          CRHeisenberg.cayleyRho η ^ (d / 4) * CRHeisenberg.cayleyRho ξ ^ (d / 4) := by
      rw [MvPolynomial.sphericalRieszKernel_def, CRHeisenberg.coe_cayleyTransform,
        CRHeisenberg.coe_cayleyTransform, CRHeisenberg.norm_one_sub_inner_cayleyAmbient ξ η,
        hγ_sub, Real.div_rpow (by positivity) (Real.sqrt_nonneg _),
        Real.mul_rpow zero_le_two (sq_nonneg _), ← Real.rpow_natCast (CRHeisenberg.koranyiNorm _),
        ← Real.rpow_mul hk_pos.le, show ((2 : ℕ) : ℝ) * (-d / 2) = -d by push_cast; ring,
        Real.rpow_neg hk_pos.le, Real.sqrt_mul hρξ.le,
        Real.mul_rpow (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), Real.sqrt_eq_rpow,
        Real.sqrt_eq_rpow, ← Real.rpow_mul hρξ.le, ← Real.rpow_mul hρη.le,
        show (1 / 2 : ℝ) * (-d / 2) = -(d / 4) by ring, Real.rpow_neg hρξ.le, Real.rpow_neg hρη.le]
      field_simp [(Real.rpow_pos_of_pos hρη (d / 4)).ne', (Real.rpow_pos_of_pos hρξ (d / 4)).ne']
    have hJr (q : CRHeisenberg n) : CRHeisenberg.cayleyJacobian q ^ (1 / p) =
        (2 : ℝ) ^ (((2 * n + 1 : ℕ) : ℝ) * (1 / p)) *
          CRHeisenberg.cayleyRho q ^ (-(((n + 1 : ℕ) : ℝ) * (1 / p))) := by
      have hρ := CRHeisenberg.cayleyRho_pos q
      rw [CRHeisenberg.cayleyJacobian_def, Real.div_rpow (by positivity) (by positivity),
        ← Real.rpow_natCast (2 : ℝ), ← Real.rpow_mul zero_le_two,
        ← Real.rpow_natCast (CRHeisenberg.cayleyRho q), ← Real.rpow_mul hρ.le,
        div_eq_mul_inv, ← Real.rpow_neg hρ.le]
    have hρ_eq (q : CRHeisenberg n) :
        (CRHeisenberg.cayleyRho q ^ (n + 1))⁻¹ * CRHeisenberg.cayleyRho q ^ (d / 4) =
          CRHeisenberg.cayleyRho q ^ (-(((n + 1 : ℕ) : ℝ) * (1 / p))) := by
      have hρ := CRHeisenberg.cayleyRho_pos q
      rw [← Real.rpow_natCast (CRHeisenberg.cayleyRho q), ← Real.rpow_neg hρ.le, ← Real.rpow_add hρ]
      congr 1; rw [h1p]; push_cast; field_simp [(by positivity : (n : ℝ) + 1 ≠ 0)]; ring
    have h2_eq : (2 : ℝ) ^ (2 * n + 1) * (2 : ℝ) ^ (2 * n + 1) * (2 : ℝ) ^ (-d / 2) =
        sphericalCayleyScale n d * ((2 : ℝ) ^ (((2 * n + 1 : ℕ) : ℝ) * (1 / p)) *
          (2 : ℝ) ^ (((2 * n + 1 : ℕ) : ℝ) * (1 / p))) := by
      rw [sphericalCayleyScale_def, ← Real.rpow_natCast (2 : ℝ), ← Real.rpow_add zero_lt_two,
        ← Real.rpow_add zero_lt_two, ← Real.rpow_add zero_lt_two, ← Real.rpow_add zero_lt_two]
      congr 1; rw [h1p]; push_cast; field_simp [(by positivity : (n : ℝ) + 1 ≠ 0)]; ring
    rw [hker, hJr η, hJr ξ, CRHeisenberg.cayleyJacobian_def, CRHeisenberg.cayleyJacobian_def]
    calc (2 : ℝ) ^ (2 * n + 1) / CRHeisenberg.cayleyRho η ^ (n + 1) *
            ((2 : ℝ) ^ (2 * n + 1) / CRHeisenberg.cayleyRho ξ ^ (n + 1)) *
            ((2 : ℝ) ^ (-d / 2) * (CRHeisenberg.koranyiNorm (η⁻¹ * ξ) ^ d)⁻¹ *
              CRHeisenberg.cayleyRho η ^ (d / 4) * CRHeisenberg.cayleyRho ξ ^ (d / 4))
        = ((2 : ℝ) ^ (2 * n + 1) * (2 : ℝ) ^ (2 * n + 1) * (2 : ℝ) ^ (-d / 2)) *
            (((CRHeisenberg.cayleyRho η ^ (n + 1))⁻¹ * CRHeisenberg.cayleyRho η ^ (d / 4)) *
              ((CRHeisenberg.cayleyRho ξ ^ (n + 1))⁻¹ * CRHeisenberg.cayleyRho ξ ^ (d / 4)) *
              (CRHeisenberg.koranyiNorm (η⁻¹ * ξ) ^ d)⁻¹) := by ring
      _ = _ := by rw [h2_eq, hρ_eq η, hρ_eq ξ, div_eq_mul_inv]; ring

/-- **Product-measure integrability of the spherical Riesz pairing** ($0 < d < Q_n$). -/
theorem integrable_sphericalRieszPairing_prod {n : ℕ} {d : ℝ}
    (hd0 : 0 < d) (hdQ : d < (CRHeisenberg.homogDim n : ℝ))
    {F G : CSp (n + 1) → ℝ}
    (hF : MemLp F (ENNReal.ofReal (CRHeisenberg.hlsExp n d)) (CVol (n + 1)))
    (hG : MemLp G (ENNReal.ofReal (CRHeisenberg.hlsExp n d)) (CVol (n + 1))) :
    Integrable
      (fun x : CSp (n + 1) × CSp (n + 1) ↦
        MvPolynomial.sphericalRieszKernel n (((CRHeisenberg.homogDim n : ℝ) - d) / 2) x.1 x.2 *
          F x.1 * G x.2)
      ((CVol (n + 1)).prod (CVol (n + 1))) := by
  let σ := CVol (n + 1); let μ := HomogeneousGroup.haarMeasure (CRHeisenberg n)
  let γ : ℝ := ((CRHeisenberg.homogDim n : ℝ) - d) / 2
  let Φ : CSp (n + 1) × CSp (n + 1) → ℝ := fun x ↦
    MvPolynomial.sphericalRieszKernel n γ x.1 x.2 * F x.1 * G x.2
  have hK_meas : Measurable (fun x : CSp (n + 1) × CSp (n + 1) ↦
      MvPolynomial.sphericalRieszKernel n γ x.1 x.2) :=
    ((by fun_prop : Continuous fun x : CSp (n + 1) × CSp (n + 1) ↦
      ‖(1 : ℂ) - inner ℂ x.1.1 x.2.1‖).measurable).pow_const _
  have hΦ_meas : AEStronglyMeasurable Φ (σ.prod σ) :=
    (hK_meas.aestronglyMeasurable.mul hF.aestronglyMeasurable.comp_fst).mul
      hG.aestronglyMeasurable.comp_snd
  refine ⟨hΦ_meas, hasFiniteIntegral_iff_eNorm.mpr ?_⟩
  have hprod := CRHeisenberg.integrable_frankLiebKernel_prod hd0 hdQ
    ((memLp_sphereToCayley_iff hdQ).mpr hF).ofReal ((memLp_sphereToCayley_iff hdQ).mpr hG).ofReal
  have hsc : 0 < sphericalCayleyScale n d := by
    rw [sphericalCayleyScale_def]; exact Real.rpow_pos_of_pos zero_lt_two _
  have hlin : ∫⁻ x, ‖Φ x‖ₑ ∂(σ.prod σ) = ENNReal.ofReal (sphericalCayleyScale n d) *
      ∫⁻ η, ∫⁻ ξ, ‖starRingEnd ℂ (sphereToCayley n d F η : ℂ) * (sphereToCayley n d G ξ : ℂ) /
        ((CRHeisenberg.koranyiNorm (η⁻¹ * ξ) ^ d : ℝ) : ℂ)‖ₑ ∂μ ∂μ := by
    rw [lintegral_prod _ hΦ_meas.eNorm, CRHeisenberg.lintegral_sphere_eq_lintegral_cayley]
    dsimp only [σ, μ]; simp_rw [CRHeisenberg.lintegral_sphere_eq_lintegral_cayley]
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun η ↦ ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun ξ ↦ ?_
    have hJη := CRHeisenberg.cayleyJacobian_pos η; have hJξ := CRHeisenberg.cayleyJacobian_pos ξ
    have hpt : CRHeisenberg.cayleyJacobian η * CRHeisenberg.cayleyJacobian ξ *
        Φ (CRHeisenberg.cayleyTransform η, CRHeisenberg.cayleyTransform ξ) =
        sphericalCayleyScale n d * (sphereToCayley n d F η * sphereToCayley n d G ξ /
          CRHeisenberg.koranyiNorm (η⁻¹ * ξ) ^ d) := by
      dsimp only [Φ, sphereToCayley]
      calc _ = (CRHeisenberg.cayleyJacobian η * CRHeisenberg.cayleyJacobian ξ *
                MvPolynomial.sphericalRieszKernel n γ (CRHeisenberg.cayleyTransform η)
                  (CRHeisenberg.cayleyTransform ξ)) *
                F (CRHeisenberg.cayleyTransform η) * G (CRHeisenberg.cayleyTransform ξ) := by ring
        _ = _ := by rw [cayleyJacobian_rpow_mul_sphericalRieszKernel hd0 hdQ η ξ]; ring
    rw [← mul_assoc, ← ENNReal.ofReal_mul hJη.le, Real.eNorm_eq_ofReal_abs,
      ← ENNReal.ofReal_mul (mul_nonneg hJη.le hJξ.le), ← abs_of_pos (mul_pos hJη hJξ), ← abs_mul,
      hpt, abs_mul, abs_of_pos hsc, ENNReal.ofReal_mul hsc.le]
    congr 1
    rw [← ofReal_norm, norm_div, norm_mul, RCLike.norm_conj, Complex.norm_real, Complex.norm_real,
      Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, ← abs_mul,
      ← abs_div]
  have hprod_lin : ∫⁻ z : CRHeisenberg n × CRHeisenberg n,
      ‖starRingEnd ℂ (sphereToCayley n d F z.1 : ℂ) * (sphereToCayley n d G z.2 : ℂ) /
        ((CRHeisenberg.koranyiNorm (z.1⁻¹ * z.2) ^ d : ℝ) : ℂ)‖ₑ ∂(μ.prod μ) =
      ∫⁻ η, ∫⁻ ξ, ‖starRingEnd ℂ (sphereToCayley n d F η : ℂ) * (sphereToCayley n d G ξ : ℂ) /
        ((CRHeisenberg.koranyiNorm (η⁻¹ * ξ) ^ d : ℝ) : ℂ)‖ₑ ∂μ ∂μ :=
    lintegral_prod _ hprod.aestronglyMeasurable.eNorm
  rw [hlin, ← hprod_lin]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hasFiniteIntegral_iff_eNorm.mp hprod.2)

/-- Symmetry of the spherical Riesz pairing on $L^{p_{n, d}}(S^{2n+1}; \mathbb{R})$. -/
theorem sphericalRieszPairing_symm {n : ℕ} {d : ℝ}
    (hd0 : 0 < d) (hdQ : d < (CRHeisenberg.homogDim n : ℝ)) {F G : CSp (n + 1) → ℝ}
    (hF : MemLp F (ENNReal.ofReal (CRHeisenberg.hlsExp n d)) (CVol (n + 1)))
    (hG : MemLp G (ENNReal.ofReal (CRHeisenberg.hlsExp n d)) (CVol (n + 1))) :
    sphericalRieszPairing n d F G = sphericalRieszPairing n d G F := by
  rw [sphericalRieszPairing_def, sphericalRieszPairing_def,
    ← integral_prod _ (integrable_sphericalRieszPairing_prod hd0 hdQ hF hG),
    integral_prod_symm _ (integrable_sphericalRieszPairing_prod hd0 hdQ hF hG)]
  exact integral_congr_ae (.of_forall fun _ ↦ integral_congr_ae (.of_forall fun _ ↦ by
    dsimp only []; rw [MvPolynomial.sphericalRieszKernel_symm]; ring))

/-- **Exact Cayley intertwining identity** between `sphericalRieszPairing` and the iterated
Korányi Riesz integral on `CRHeisenberg n`. -/
theorem sphericalRieszPairing_eq_heisenberg {n : ℕ} {d : ℝ}
    (hd0 : 0 < d) (hdQ : d < (CRHeisenberg.homogDim n : ℝ)) {F G : CSp (n + 1) → ℝ} :
    sphericalRieszPairing n d F G =
      sphericalCayleyScale n d *
        ∫ η, (∫ ξ, sphereToCayley n d F η * sphereToCayley n d G ξ /
              CRHeisenberg.koranyiNorm (η⁻¹ * ξ) ^ d
            ∂HomogeneousGroup.haarMeasure (CRHeisenberg n))
          ∂HomogeneousGroup.haarMeasure (CRHeisenberg n) := by
  rw [sphericalRieszPairing_def, CRHeisenberg.integral_sphere_eq_integral_cayley]
  simp_rw [CRHeisenberg.integral_sphere_eq_integral_cayley, smul_eq_mul, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun η ↦ integral_congr_ae (.of_forall fun ξ ↦ ?_))
  dsimp only [sphereToCayley]
  rw [← mul_assoc (CRHeisenberg.cayleyJacobian η), ← mul_assoc (CRHeisenberg.cayleyJacobian η * _),
    ← mul_assoc (CRHeisenberg.cayleyJacobian η * _),
    cayleyJacobian_rpow_mul_sphericalRieszKernel hd0 hdQ η ξ]; ring

/-- **Boundedness of `sphericalRieszPairing`** on $L^{p_{n, d}}(S^{2n+1}; \mathbb{R})$. -/
theorem exists_abs_sphericalRieszPairing_le {n : ℕ} {d : ℝ}
    (hd0 : 0 < d) (hdQ : d < (CRHeisenberg.homogDim n : ℝ)) :
    ∃ C > 0, ∀ F G : CSp (n + 1) → ℝ,
      MemLp F (ENNReal.ofReal (CRHeisenberg.hlsExp n d)) (CVol (n + 1)) →
      MemLp G (ENNReal.ofReal (CRHeisenberg.hlsExp n d)) (CVol (n + 1)) →
      |sphericalRieszPairing n d F G| ≤
        C * (eLpNorm F (ENNReal.ofReal (CRHeisenberg.hlsExp n d)) (CVol (n + 1))).toReal *
          (eLpNorm G (ENNReal.ofReal (CRHeisenberg.hlsExp n d)) (CVol (n + 1))).toReal := by
  let μ := HomogeneousGroup.haarMeasure (CRHeisenberg n)
  have : SecondCountableTopology (CRHeisenberg n) :=
    HomogeneousGroup.secondCountableTopology (CRHeisenberg n)
  let Q : ℝ := (CRHeisenberg.homogDim n : ℝ); let α : ℝ := Q - d
  let p : ℝ := CRHeisenberg.hlsExp n d; let q : ℝ := 2 * Q / d
  have hQ : 0 < Q := by dsimp [Q]; rw [homogDim_eq]; positivity
  have hα : 0 < α := sub_pos.mpr hdQ
  have hp1 := CRHeisenberg.one_lt_hlsExp hd0 hdQ; have hp0 := zero_lt_one.trans hp1
  have hq0 : 0 < q := div_pos (by positivity) hd0
  have h2Qd : 0 < 2 * Q - d := by dsimp [Q]; linarith
  have hp_eq := CRHeisenberg.hlsExp_def n d
  have hαp : α * p < Q := by
    dsimp [p, α, Q] at h2Qd ⊢; rw [hp_eq, mul_div_assoc', div_lt_iff₀ h2Qd]; nlinarith
  have hpq : 1 / q = 1 / p - α / Q := by
    dsimp [p, α, q, Q] at hQ h2Qd ⊢; rw [hp_eq]; field_simp [hQ.ne', hd0.ne', h2Qd.ne']; ring
  have hconj : p.HolderConjugate q := Real.holderConjugate_iff.mpr ⟨hp1, by
    dsimp [p, q, Q] at hQ h2Qd ⊢; rw [hp_eq]; field_simp [hQ.ne', hd0.ne', h2Qd.ne']; ring⟩
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := MeasureTheory.exists_eLpNorm_metricRieszPotential_ennreal_le
    (E := ℝ) (MeasureTheory.isAhlforsRegularWith_constants Q μ) hα hp1 hαp hpq
  have hsc : 0 < sphericalCayleyScale n d := by
    rw [sphericalCayleyScale_def]; exact Real.rpow_pos_of_pos zero_lt_two _
  refine ⟨sphericalCayleyScale n d * C₀, mul_pos hsc hC₀_pos, fun F G hF hG ↦ ?_⟩
  let f := sphereToCayley n d F; let g := sphereToCayley n d G
  have hf := (memLp_sphereToCayley_iff hdQ).mpr hF; have hg := (memLp_sphereToCayley_iff hdQ).mpr hG
  have hpot_meas := (MeasureTheory.aemeasurable_metricRieszPotential (Q := Q) (α := α)
    hg.aestronglyMeasurable.eNorm).aestronglyMeasurable
  have hholder : ∫⁻ η, ‖f η‖ₑ * ‖MeasureTheory.metricRieszPotential μ Q α g η‖ₑ ∂μ ≤
      eLpNorm f (ENNReal.ofReal p) μ *
        eLpNorm (MeasureTheory.metricRieszPotential μ Q α g) (ENNReal.ofReal q) μ := by
    have hmul := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hconj hf.aestronglyMeasurable.eNorm
      hpot_meas.eNorm
    rwa [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp0).ne'
        ENNReal.ofReal_ne_top hf.aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hq0).ne'
        ENNReal.ofReal_ne_top hpot_meas, ENNReal.toReal_ofReal hq0.le]
  let K : CRHeisenberg n × CRHeisenberg n → ℝ := fun z ↦
    f z.1 * g z.2 / CRHeisenberg.koranyiNorm (z.1⁻¹ * z.2) ^ d
  have hK_int : Integrable K (μ.prod μ) :=
    (CRHeisenberg.integrable_frankLiebKernel_prod hd0 hdQ hf.ofReal hg.ofReal).re.congr
      (.of_forall fun z ↦ by
        dsimp only [K, f, g, Function.comp_apply, RCLike.re_eq_complex_re]
        simp [← Complex.ofReal_mul, ← Complex.ofReal_div])
  have hlin_K : ∫⁻ z, ‖K z‖ₑ ∂(μ.prod μ) ≤
      ENNReal.ofReal C₀ * eLpNorm f (ENNReal.ofReal p) μ * eLpNorm g (ENNReal.ofReal p) μ := by
    calc ∫⁻ z, ‖K z‖ₑ ∂(μ.prod μ)
        = ∫⁻ η, ∫⁻ ξ, ‖K (η, ξ)‖ₑ ∂μ ∂μ := lintegral_prod _ hK_int.aestronglyMeasurable.eNorm
      _ ≤ ∫⁻ η, ‖f η‖ₑ * ‖MeasureTheory.metricRieszPotential μ Q α g η‖ₑ ∂μ := by
        refine lintegral_mono fun η ↦ ?_
        rw [eNorm_eq_self, MeasureTheory.metricRieszPotential_apply,
          ← lintegral_const_mul' _ _ eNorm_ne_top]
        refine lintegral_mono fun ξ ↦ ?_
        dsimp only [K]; rw [← CRHeisenberg.dist_def η ξ]
        rcases (dist_nonneg (x := η) (y := ξ)).eq_or_lt with h0 | hpos
        · rw [← h0, Real.zero_rpow hd0.ne', div_zero, eNorm_zero]; exact zero_le
        · have hn : ‖f η * g ξ / dist η ξ ^ d‖ = ‖f η‖ * (dist η ξ ^ (α - Q) * ‖g ξ‖) := by
            rw [norm_div, norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg dist_nonneg d),
              div_eq_mul_inv, show α - Q = -d by dsimp [α]; ring, Real.rpow_neg dist_nonneg]; ring
          rw [← ofReal_norm, hn, ENNReal.ofReal_mul (norm_nonneg _),
            ENNReal.ofReal_mul (Real.rpow_nonneg dist_nonneg _), ofReal_norm, ofReal_norm,
            ENNReal.ofReal_rpow_of_pos hpos]
      _ ≤ eLpNorm f (ENNReal.ofReal p) μ *
            (ENNReal.ofReal C₀ * eLpNorm g (ENNReal.ofReal p) μ) :=
        hholder.trans (by gcongr; exact hC₀ g)
      _ = _ := by ring
  have habs_int : |∫ η, (∫ ξ, K (η, ξ) ∂μ) ∂μ| ≤
      C₀ * (eLpNorm f (ENNReal.ofReal p) μ).toReal * (eLpNorm g (ENNReal.ofReal p) μ).toReal := by
    rw [← integral_prod K hK_int]
    calc |∫ z, K z ∂(μ.prod μ)| ≤ ∫ z, ‖K z‖ ∂(μ.prod μ) := abs_integral_le_integral_abs
      _ = (∫⁻ z, ‖K z‖ₑ ∂(μ.prod μ)).toReal :=
        (integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ norm_nonneg _)
          hK_int.norm.aestronglyMeasurable).trans (by simp [Real.eNorm_eq_ofReal_abs])
      _ ≤ (ENNReal.ofReal C₀ * eLpNorm f (ENNReal.ofReal p) μ *
            eLpNorm g (ENNReal.ofReal p) μ).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf.eLpNorm_lt_top.ne)
          hg.eLpNorm_lt_top.ne) hlin_K
      _ = _ := by rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hC₀_pos.le]
  rw [sphericalRieszPairing_eq_heisenberg hd0 hdQ, abs_mul, abs_of_pos hsc,
    ← eLpNorm_sphereToCayley hdQ F, ← eLpNorm_sphereToCayley hdQ G]
  exact (mul_le_mul_of_nonneg_left habs_int hsc.le).trans_eq (by ring)

end CayleyTransfer

/-! ### Section 2: Strict Positive-Definiteness and Cauchy–Schwarz on $L^p(S^{2n+1}; \mathbb{R})$ -/

section PositiveDefiniteness

private lemma sphericalRieszPairing_add_left {n : ℕ} {d : ℝ}
    (hd0 : 0 < d) (hdQ : d < (CRHeisenberg.homogDim n : ℝ))
    {F₁ F₂ G : CSp (n + 1) → ℝ}
    (hF₁ : MemLp F₁ (ENNReal.ofReal (CRHeisenberg.hlsExp n d)) (CVol (n + 1)))
    (hF₂ : MemLp F₂ (ENNReal.ofReal (CRHeisenberg.hlsExp n d)) (CVol (n + 1)))
    (hG : MemLp G (ENNReal.ofReal (CRHeisenberg.hlsExp n d)) (CVol (n + 1))) :
    sphericalRieszPairing n d (F₁ + F₂) G =
      sphericalRieszPairing n d F₁ G + sphericalRieszPairing n d F₂ G := by
  have h1 := integrable_sphericalRieszPairing_prod hd0 hdQ hF₁ hG
  have h2 := integrable_sphericalRieszPairing_prod hd0 hdQ hF₂ hG
  have h12 := integrable_sphericalRieszPairing_prod hd0 hdQ (hF₁.add hF₂) hG
  rw [sphericalRieszPairing_def, sphericalRieszPairing_def, sphericalRieszPairing_def,
    ← integral_prod _ h12, ← integral_prod _ h1, ← integral_prod _ h2, ← integral_add h1 h2]
  exact integral_congr_ae (.of_forall fun x ↦ by simp [Pi.add_apply]; ring)

private lemma sphericalRieszPairing_smul_left {n : ℕ} {d : ℝ} (c : ℝ)
    (F G : CSp (n + 1) → ℝ) :
    sphericalRieszPairing n d (fun ζ ↦ c * F ζ) G = c * sphericalRieszPairing n d F G := by
  rw [sphericalRieszPairing_def, sphericalRieszPairing_def, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun ζ ↦ ?_)
  dsimp only []; rw [← integral_const_mul]
  exact integral_congr_ae (.of_forall fun ζ' ↦ by ring)

private lemma sphericalRieszPairing_congr_ae {n : ℕ} {d : ℝ}
    (hd0 : 0 < d) (hdQ : d < (CRHeisenberg.homogDim n : ℝ))
    {F₁ F₂ G₁ G₂ : CSp (n + 1) → ℝ}
    (hF₁ : MemLp F₁ (ENNReal.ofReal (CRHeisenberg.hlsExp n d)) (CVol (n + 1)))
    (hG₁ : MemLp G₁ (ENNReal.ofReal (CRHeisenberg.hlsExp n d)) (CVol (n + 1)))
    (hF : F₁ =ᵐ[CVol (n + 1)] F₂) (hG : G₁ =ᵐ[CVol (n + 1)] G₂) :
    sphericalRieszPairing n d F₁ G₁ = sphericalRieszPairing n d F₂ G₂ := by
  rw [sphericalRieszPairing_def, sphericalRieszPairing_def,
    ← integral_prod _ (integrable_sphericalRieszPairing_prod hd0 hdQ hF₁ hG₁),
    ← integral_prod _ (integrable_sphericalRieszPairing_prod hd0 hdQ (hF₁.ae_eq hF) (hG₁.ae_eq hG))]
  refine integral_congr_ae ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae_eq_comp hF,
    Measure.quasiMeasurePreserving_snd.ae_eq_comp hG] with x hx1 hx2
  simp only [Function.comp_apply] at hx1 hx2; rw [hx1, hx2]

private lemma sphericalRieszPairing_sub_self_le {n : ℕ} {d : ℝ}
    (hd0 : 0 < d) (hdQ : d < (CRHeisenberg.homogDim n : ℝ)) {C : ℝ}
    (hC : ∀ F G : CSp (n + 1) → ℝ,
      MemLp F (ENNReal.ofReal (CRHeisenberg.hlsExp n d)) (CVol (n + 1)) →
      MemLp G (ENNReal.ofReal (CRHeisenberg.hlsExp n d)) (CVol (n + 1)) →
      |sphericalRieszPairing n d F G| ≤
        C * (eLpNorm F (ENNReal.ofReal (CRHeisenberg.hlsExp n d)) (CVol (n + 1))).toReal *
          (eLpNorm G (ENNReal.ofReal (CRHeisenberg.hlsExp n d)) (CVol (n + 1))).toReal)
    {F G : CSp (n + 1) → ℝ}
    (hF : MemLp F (ENNReal.ofReal (CRHeisenberg.hlsExp n d)) (CVol (n + 1)))
    (hG : MemLp G (ENNReal.ofReal (CRHeisenberg.hlsExp n d)) (CVol (n + 1))) :
    |sphericalRieszPairing n d F F - sphericalRieszPairing n d G G| ≤
      C * (eLpNorm (F - G) (ENNReal.ofReal (CRHeisenberg.hlsExp n d)) (CVol (n + 1))).toReal *
        ((eLpNorm F (ENNReal.ofReal (CRHeisenberg.hlsExp n d)) (CVol (n + 1))).toReal +
          (eLpNorm G (ENNReal.ofReal (CRHeisenberg.hlsExp n d)) (CVol (n + 1))).toReal) := by
  have hsub (H : CSp (n + 1) → ℝ)
      (hH : MemLp H (ENNReal.ofReal (CRHeisenberg.hlsExp n d)) (CVol (n + 1))) :
      sphericalRieszPairing n d (F - G) H =
        sphericalRieszPairing n d F H - sphericalRieszPairing n d G H := by
    have h := sphericalRieszPairing_add_left hd0 hdQ hF hG.neg hH
    have heq : F + -G = F - G := sub_eq_add_neg F G |>.symm
    have hneg : -G = fun ζ ↦ (-1 : ℝ) * G ζ := funext fun ζ ↦ by simp
    rw [heq, hneg, sphericalRieszPairing_smul_left] at h; linarith
  rw [show sphericalRieszPairing n d F F - sphericalRieszPairing n d G G =
      sphericalRieszPairing n d (F - G) F + sphericalRieszPairing n d (F - G) G by
    rw [hsub F hF, hsub G hG, sphericalRieszPairing_symm hd0 hdQ hG hF]; ring]
  calc |sphericalRieszPairing n d (F - G) F + sphericalRieszPairing n d (F - G) G|
      ≤ |sphericalRieszPairing n d (F - G) F| + |sphericalRieszPairing n d (F - G) G| :=
        abs_add_le _ _
    _ ≤ _ := by
      have h1 := hC _ _ (hF.sub hG) hF; have h2 := hC _ _ (hF.sub hG) hG; linarith

/-- Continuity of the diagonal spherical Riesz quadratic form in the $L^{p_{n, d}}$ norm. -/
theorem tendsto_sphericalRieszPairing_self {ι : Type*} {l : Filter ι} {n : ℕ} {d : ℝ}
    (hd0 : 0 < d) (hdQ : d < (CRHeisenberg.homogDim n : ℝ))
    {F : ι → CSp (n + 1) → ℝ} {G : CSp (n + 1) → ℝ}
    (hF : ∀ i, MemLp (F i) (ENNReal.ofReal (CRHeisenberg.hlsExp n d)) (CVol (n + 1)))
    (hG : MemLp G (ENNReal.ofReal (CRHeisenberg.hlsExp n d)) (CVol (n + 1)))
    (ht : Tendsto (fun i ↦ (eLpNorm (F i - G) (ENNReal.ofReal (CRHeisenberg.hlsExp n d))
      (CVol (n + 1))).toReal) l (𝓝 0)) :
    Tendsto (fun i ↦ sphericalRieszPairing n d (F i) (F i)) l
      (𝓝 (sphericalRieszPairing n d G G)) := by
  let σ := CVol (n + 1); let p := ENNReal.ofReal (CRHeisenberg.hlsExp n d)
  have hp1 : (1 : ℝ≥0∞) ≤ p := by
    rw [show (1 : ℝ≥0∞) = ENNReal.ofReal 1 by norm_num]
    exact ENNReal.ofReal_le_ofReal (CRHeisenberg.one_lt_hlsExp hd0 hdQ).le
  obtain ⟨C, hC_pos, hC⟩ := exists_abs_sphericalRieszPairing_le (n := n) hd0 hdQ
  let M : ℝ := 2 * (eLpNorm G p σ).toReal + 1
  have hM0 : 0 < M := by have : 0 ≤ (eLpNorm G p σ).toReal := ENNReal.toReal_nonneg; positivity
  have hbd : ∀ᶠ i in l, (eLpNorm (F i) p σ).toReal ≤ (eLpNorm G p σ).toReal + 1 := by
    filter_upwards [(Metric.tendsto_nhds.mp ht) 1 zero_lt_one] with i hi
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg] at hi
    have htri : eLpNorm (F i) p σ ≤ eLpNorm (F i - G) p σ + eLpNorm G p σ := by
      have hadd := eLpNorm_add_le (f := F i - G) (g := G) (p := p) (μ := σ) hp1
      simpa [sub_add_cancel] using hadd
    have htr := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨((hF i).sub hG).eLpNorm_lt_top.ne, hG.eLpNorm_lt_top.ne⟩) htri
    rw [ENNReal.toReal_add ((hF i).sub hG).eLpNorm_lt_top.ne hG.eLpNorm_lt_top.ne] at htr; linarith
  rw [Metric.tendsto_nhds]; intro ε hε
  filter_upwards [hbd, (Metric.tendsto_nhds.mp ht) (ε / (C * M))
    (div_pos hε (mul_pos hC_pos hM0))] with i hi1 hi2
  rw [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg] at hi2
  rw [Real.dist_eq]
  have hsub := sphericalRieszPairing_sub_self_le hd0 hdQ hC (hF i) hG
  change (eLpNorm (F i - G) p σ).toReal < ε / (C * M) at hi2
  calc |sphericalRieszPairing n d (F i) (F i) - sphericalRieszPairing n d G G|
      ≤ C * (eLpNorm (F i - G) p σ).toReal *
          ((eLpNorm (F i) p σ).toReal + (eLpNorm G p σ).toReal) := hsub
    _ ≤ C * (eLpNorm (F i - G) p σ).toReal * M := by gcongr; dsimp [M]; linarith
    _ < C * (ε / (C * M)) * M :=
        mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hi2 hC_pos) hM0
    _ = ε := by field_simp [hC_pos.ne', hM0.ne']

private lemma eLpNorm_hlsExp_le_two {n : ℕ} {d : ℝ} (hdQ : d < (CRHeisenberg.homogDim n : ℝ))
    {F : CSp (n + 1) → ℝ} (hF : MemLp F 2 (CVol (n + 1))) :
    (eLpNorm F (ENNReal.ofReal (CRHeisenberg.hlsExp n d)) (CVol (n + 1))).toReal ≤
      (eLpNorm F 2 (CVol (n + 1))).toReal *
        ((CVol (n + 1)) Set.univ).toReal ^ (1 / CRHeisenberg.hlsExp n d - 1 / 2) := by
  let p := CRHeisenberg.hlsExp n d
  have hp0 := CRHeisenberg.hlsExp_pos hdQ; have hp2 := CRHeisenberg.hlsExp_lt_two hdQ
  have hle : ENNReal.ofReal p ≤ 2 := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]; exact ENNReal.ofReal_le_ofReal hp2.le
  have h1 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hle hF.aestronglyMeasurable
  rw [ENNReal.toReal_ofReal hp0.le, show (2 : ℝ≥0∞).toReal = 2 by norm_num] at h1
  have hfin : eLpNorm F 2 (CVol (n + 1)) * (CVol (n + 1)) Set.univ ^ (1 / p - 1 / 2) ≠ ⊤ :=
    ENNReal.mul_ne_top hF.eLpNorm_lt_top.ne (ENNReal.rpow_ne_top_of_nonneg
      (sub_nonneg.mpr (one_div_le_one_div_of_le hp0 hp2.le)) (measure_ne_top _ _))
  exact (ENNReal.toReal_mono hfin h1).trans_eq (by rw [ENNReal.toReal_mul, ENNReal.toReal_rpow])

private lemma memLp_hlsExp_of_memLp_two {n : ℕ} {d : ℝ} (hdQ : d < (CRHeisenberg.homogDim n : ℝ))
    {F : CSp (n + 1) → ℝ} (hF : MemLp F 2 (CVol (n + 1))) :
    MemLp F (ENNReal.ofReal (CRHeisenberg.hlsExp n d)) (CVol (n + 1)) :=
  hF.mono_exponent (by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
    exact ENNReal.ofReal_le_ofReal (CRHeisenberg.hlsExp_lt_two hdQ).le)

private lemma memLp_of_continuous {n : ℕ} {f : CSp (n + 1) → ℝ} (hf : Continuous f) (p : ℝ≥0∞) :
    MemLp f p (CVol (n + 1)) := by
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  exact MemLp.of_bound hf.aestronglyMeasurable B (.of_forall fun ζ ↦ hB ζ (Set.mem_univ _))

private def truncFn {n : ℕ} (F : CSp (n + 1) → ℝ) (M : ℕ) (ζ : CSp (n + 1)) : ℝ :=
  max (-(M : ℝ)) (min (M : ℝ) (F ζ))

private lemma abs_truncFn_le_self {n : ℕ} (F : CSp (n + 1) → ℝ) (M : ℕ) (ζ : CSp (n + 1)) :
    |truncFn F M ζ| ≤ |F ζ| := by
  have hM : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  rw [truncFn, abs_le]
  exact ⟨le_max_of_le_right (le_min (by linarith [abs_nonneg (F ζ)]) (neg_abs_le _)),
    max_le (by linarith [abs_nonneg (F ζ)]) ((min_le_right _ _).trans (le_abs_self _))⟩

private lemma memLp_two_truncFn {n : ℕ} {F : CSp (n + 1) → ℝ}
    (hF : AEStronglyMeasurable F (CVol (n + 1))) (M : ℕ) :
    MemLp (truncFn F M) 2 (CVol (n + 1)) :=
  MemLp.of_bound (aestronglyMeasurable_const.sup (aestronglyMeasurable_const.inf hF)) M
    (.of_forall fun ζ ↦ by
      rw [Real.norm_eq_abs, truncFn, abs_le]
      exact ⟨le_max_left _ _, max_le (by linarith [Nat.cast_nonneg (α := ℝ) M]) (min_le_left _ _)⟩)

private lemma tendsto_eLpNorm_truncFn_sub {n : ℕ} {d : ℝ}
    (hdQ : d < (CRHeisenberg.homogDim n : ℝ))
    {F : CSp (n + 1) → ℝ}
    (hF : MemLp F (ENNReal.ofReal (CRHeisenberg.hlsExp n d)) (CVol (n + 1))) :
    Tendsto (fun M : ℕ ↦
      (eLpNorm (truncFn F M - F) (ENNReal.ofReal (CRHeisenberg.hlsExp n d))
        (CVol (n + 1))).toReal) atTop (𝓝 0) := by
  let σ := CVol (n + 1); let p := CRHeisenberg.hlsExp n d
  have hp0 := CRHeisenberg.hlsExp_pos hdQ
  have hp_ne0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  have hintF : Integrable (fun ζ ↦ ‖F ζ‖ ^ p) σ := by
    simpa [ENNReal.toReal_ofReal hp0.le] using hF.integrable_norm_rpow hp_ne0 ENNReal.ofReal_ne_top
  have hint_sub : Tendsto (fun M : ℕ ↦ ∫ ζ, ‖truncFn F M ζ - F ζ‖ ^ p ∂σ) atTop (𝓝 0) := by
    rw [show (0 : ℝ) = ∫ _ : CSp (n + 1), (0 : ℝ) ∂σ by simp]
    refine tendsto_integral_of_dominated_convergence (fun ζ ↦ (2 : ℝ) ^ p * ‖F ζ‖ ^ p)
      (fun M ↦ ((((memLp_two_truncFn hF.aestronglyMeasurable M).aestronglyMeasurable.sub
        hF.aestronglyMeasurable).norm.aemeasurable.pow_const p).aestronglyMeasurable))
      (hintF.const_mul _) (fun M ↦ .of_forall fun ζ ↦ ?_) (.of_forall fun ζ ↦ ?_)
    · rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
        ← Real.mul_rpow zero_le_two (norm_nonneg _)]
      refine Real.rpow_le_rpow (norm_nonneg _) ?_ hp0.le
      rw [Real.norm_eq_abs, Real.norm_eq_abs]
      linarith [abs_sub (truncFn F M ζ) (F ζ), abs_truncFn_le_self F M ζ]
    · obtain ⟨N, hN⟩ := exists_nat_ge |F ζ|
      refine tendsto_const_nhds.congr' ((eventually_ge_atTop N).mono fun M hM ↦ ?_)
      have hFM : |F ζ| ≤ (M : ℝ) := hN.trans (Nat.cast_le.mpr hM)
      have htr : truncFn F M ζ = F ζ := by
        dsimp only [truncFn]
        rw [min_eq_right ((le_abs_self _).trans hFM),
          max_eq_right ((neg_le_neg hFM).trans (neg_abs_le _))]
      dsimp only []; rw [htr, sub_self, norm_zero, Real.zero_rpow hp0.ne']
  have hpow : Tendsto (fun M : ℕ ↦ (∫ ζ, ‖truncFn F M ζ - F ζ‖ ^ p ∂σ) ^ (1 / p)) atTop (𝓝 0) := by
    have h0 : (0 : ℝ) ^ (1 / p) = 0 := Real.zero_rpow (one_div_pos.mpr hp0).ne'
    rw [← h0]
    exact (Real.continuousAt_rpow_const 0 (1 / p) (Or.inr (one_div_pos.mpr hp0).le)).tendsto.comp
      hint_sub
  refine hpow.congr fun M ↦ ?_
  have hmem := (memLp_hlsExp_of_memLp_two hdQ (memLp_two_truncFn hF.aestronglyMeasurable M)).sub hF
  have hintM : Integrable (fun ζ ↦ ‖(truncFn F M - F) ζ‖ ^ p) σ := by
    simpa [ENNReal.toReal_ofReal hp0.le] using
      hmem.integrable_norm_rpow hp_ne0 ENNReal.ofReal_ne_top
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 ENNReal.ofReal_ne_top hmem.aestronglyMeasurable,
    ENNReal.toReal_ofReal hp0.le, ← ENNReal.toReal_rpow]
  congr 1
  change (∫ x, ‖(truncFn F M - F) x‖ ^ p ∂σ) = _
  rw [← ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
    ofReal_integral_eq_lintegral_ofReal hintM
      (.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
  congr 1; refine lintegral_congr fun ζ ↦ ?_
  rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le]

private lemma tendsto_integral_truncFn_mul {n : ℕ} {d : ℝ}
    (hd0 : 0 < d) (hdQ : d < (CRHeisenberg.homogDim n : ℝ))
    {F : CSp (n + 1) → ℝ}
    (hF : MemLp F (ENNReal.ofReal (CRHeisenberg.hlsExp n d)) (CVol (n + 1)))
    (e : C(CSp (n + 1), ℝ)) :
    Tendsto (fun M : ℕ ↦ ∫ ζ, truncFn F M ζ * e ζ ∂CVol (n + 1))
      atTop (𝓝 (∫ ζ, F ζ * e ζ ∂CVol (n + 1))) := by
  let σ := CVol (n + 1)
  have hF1 : Integrable F σ := (hF.mono_exponent (by
    rw [show (1 : ℝ≥0∞) = ENNReal.ofReal 1 by norm_num]
    exact ENNReal.ofReal_le_ofReal (CRHeisenberg.one_lt_hlsExp hd0 hdQ).le)).integrable le_rfl
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn e.continuous.continuousOn
  refine tendsto_integral_of_dominated_convergence (fun ζ ↦ ‖F ζ‖ * B)
    (fun M ↦ (memLp_two_truncFn hF.aestronglyMeasurable M).aestronglyMeasurable.mul
      e.continuous.aestronglyMeasurable) (hF1.norm.mul_const B)
    (fun M ↦ .of_forall fun ζ ↦ ?_) (.of_forall fun ζ ↦ ?_)
  · rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    exact mul_le_mul (abs_truncFn_le_self F M ζ) (hB ζ (Set.mem_univ _))
      (abs_nonneg _) (abs_nonneg _)
  · obtain ⟨N, hN⟩ := exists_nat_ge |F ζ|
    refine tendsto_const_nhds.congr' ((eventually_ge_atTop N).mono fun M hM ↦ ?_)
    have hFM : |F ζ| ≤ (M : ℝ) := hN.trans (Nat.cast_le.mpr hM)
    dsimp only [truncFn]
    rw [min_eq_right ((le_abs_self _).trans hFM),
      max_eq_right ((neg_le_neg hFM).trans (neg_abs_le _))]

private abbrev BasisIdx (n : ℕ) :=
  Σ q : {r : ℕ × ℕ // r.1 ≤ r.2},
    Fin (Module.finrank ℝ (MvPolynomial.realFoldedBiharmonicLpSubmodule (n + 1) q))

private noncomputable def basisContFun (n : ℕ) (i : BasisIdx n) : C(CSp (n + 1), ℝ) :=
  ((MvPolynomial.realFoldedBiharmonicEquivLp (n + 1) i.1).symm
    ⟨MvPolynomial.realBiharmonicHilbertBasis (n + 1) i,
      MvPolynomial.realBiharmonicHilbertBasis_mem i⟩).1

private lemma basisContFun_mem (n : ℕ) (i : BasisIdx n) :
    basisContFun n i ∈ MvPolynomial.realFoldedBiharmonicSubmodule (n + 1) i.1 :=
  ((MvPolynomial.realFoldedBiharmonicEquivLp (n + 1) i.1).symm _).2

private lemma toLp_basisContFun (n : ℕ) (i : BasisIdx n) :
    ContinuousMap.toLp 2 (CVol (n + 1)) ℝ (basisContFun n i) =
      MvPolynomial.realBiharmonicHilbertBasis (n + 1) i :=
  congrArg Subtype.val ((MvPolynomial.realFoldedBiharmonicEquivLp (n + 1) i.1).apply_symm_apply
    ⟨MvPolynomial.realBiharmonicHilbertBasis (n + 1) i,
      MvPolynomial.realBiharmonicHilbertBasis_mem i⟩)

private lemma integral_basisContFun_mul (n : ℕ) (i j : BasisIdx n) :
    ∫ ζ, basisContFun n i ζ * basisContFun n j ζ ∂CVol (n + 1) = if i = j then 1 else 0 := by
  have hin : inner ℝ (MvPolynomial.realBiharmonicHilbertBasis (n + 1) i)
      (MvPolynomial.realBiharmonicHilbertBasis (n + 1) j) = if i = j then 1 else 0 :=
    orthonormal_iff_ite.mp (MvPolynomial.realBiharmonicHilbertBasis (n + 1)).orthonormal i j
  rw [← hin, ← toLp_basisContFun n i, ← toLp_basisContFun n j, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(basisContFun n i).coeFn_toAEEqFun (CVol (n + 1)),
    (basisContFun n j).coeFn_toAEEqFun (CVol (n + 1))] with ζ hi hj
  simp [hi, hj, mul_comm]

private noncomputable def basisCoeff (n : ℕ) (G : CSp (n + 1) → ℝ) (i : BasisIdx n) : ℝ :=
  ∫ ζ, G ζ * basisContFun n i ζ ∂CVol (n + 1)

private lemma basisCoeff_eq_repr {n : ℕ} {G : CSp (n + 1) → ℝ}
    (hG : MemLp G 2 (CVol (n + 1))) (i : BasisIdx n) :
    basisCoeff n G i = (MvPolynomial.realBiharmonicHilbertBasis (n + 1)).repr (hG.toLp G) i := by
  rw [(MvPolynomial.realBiharmonicHilbertBasis (n + 1)).repr_apply_apply, ← toLp_basisContFun n i,
    L2.inner_def, basisCoeff]
  refine integral_congr_ae ?_
  filter_upwards [(basisContFun n i).coeFn_toAEEqFun (CVol (n + 1)), hG.coeFn_toLp] with ζ h1 h2
  simp [h1, h2]

private lemma tendsto_eLpNorm_basis_partialSum {n : ℕ} {d : ℝ}
    (hdQ : d < (CRHeisenberg.homogDim n : ℝ))
    {G : CSp (n + 1) → ℝ} (hG : MemLp G 2 (CVol (n + 1))) :
    Tendsto (fun S : Finset (BasisIdx n) ↦
      (eLpNorm ((fun ζ ↦ ∑ i ∈ S, basisCoeff n G i * basisContFun n i ζ) - G)
        (ENNReal.ofReal (CRHeisenberg.hlsExp n d)) (CVol (n + 1))).toReal) atTop (𝓝 0) := by
  let b := MvPolynomial.realBiharmonicHilbertBasis (n + 1)
  let gLp : Lp ℝ 2 (CVol (n + 1)) := hG.toLp G
  have ht2 : Tendsto (fun S : Finset (BasisIdx n) ↦
      (eLpNorm ((fun ζ ↦ ∑ i ∈ S, basisCoeff n G i * basisContFun n i ζ) - G) 2
        (CVol (n + 1))).toReal) atTop (𝓝 0) := by
    have hnorm : Tendsto (fun S : Finset (BasisIdx n) ↦ ‖(∑ i ∈ S, basisCoeff n G i • b i) - gLp‖)
        atTop (𝓝 0) := by
      have hhs : HasSum (fun i ↦ basisCoeff n G i • b i) gLp := by
        simpa only [basisCoeff_eq_repr hG] using b.hasSum_repr gLp
      simpa using tendsto_iff_norm_sub_tendsto_zero.mp hhs
    refine hnorm.congr fun S ↦ ?_
    let fS : C(CSp (n + 1), ℝ) := ∑ i ∈ S, basisCoeff n G i • basisContFun n i
    have hsum_toLp : ContinuousMap.toLp 2 (CVol (n + 1)) ℝ fS =
        ∑ i ∈ S, basisCoeff n G i • b i := by
      dsimp only [fS]; rw [map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, toLp_basisContFun]
    rw [← hsum_toLp, Lp.norm_def]
    congr 1; refine eLpNorm_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (ContinuousMap.toLp 2 (CVol (n + 1)) ℝ fS) gLp,
      ContinuousMap.coeFn_toLp (p := 2) (μ := CVol (n + 1)) (𝕜 := ℝ) fS, hG.coeFn_toLp]
      with ζ h1 h2 h3
    dsimp only [gLp] at h1 ⊢
    rw [Pi.sub_apply, h1, Pi.sub_apply, h2, h3]
    simp only [fS, ContinuousMap.coe_sum, Finset.sum_apply, ContinuousMap.smul_apply, smul_eq_mul]
  refine squeeze_zero (fun _ ↦ ENNReal.toReal_nonneg) (fun S ↦ ?_)
    (by simpa only [zero_mul] using ht2.mul_const (((CVol (n + 1)) Set.univ).toReal ^
      (1 / CRHeisenberg.hlsExp n d - 1 / 2)))
  exact eLpNorm_hlsExp_le_two hdQ ((memLp_of_continuous
    (show Continuous fun ζ ↦ ∑ i ∈ S, basisCoeff n G i * basisContFun n i ζ from
      (∑ i ∈ S, basisCoeff n G i • basisContFun n i).continuous.congr fun ζ ↦ by
        simp [ContinuousMap.coe_sum, Finset.sum_apply]) 2).sub hG)

private lemma weightedPairing_finset_sum_basis {n : ℕ} {d : ℝ}
    (hd0 : 0 < d) (hdQ : d < (CRHeisenberg.homogDim n : ℝ))
    (W : CSp (n + 1) → CSp (n + 1) → ℝ) (hW_cont : Continuous (Function.uncurry W))
    (w : {r : ℕ × ℕ // r.1 ≤ r.2} → ℝ)
    (hW_eig : ∀ (i : BasisIdx n) (ζ : CSp (n + 1)),
      ∫ ζ', W ζ ζ' * MvPolynomial.sphericalRieszKernel n
          (((CRHeisenberg.homogDim n : ℝ) - d) / 2) ζ ζ' * basisContFun n i ζ'
        ∂CVol (n + 1) = w i.1 * basisContFun n i ζ)
    (S : Finset (BasisIdx n)) (c : BasisIdx n → ℝ) :
    ∫ ζ, (∫ ζ', W ζ ζ' * MvPolynomial.sphericalRieszKernel n
        (((CRHeisenberg.homogDim n : ℝ) - d) / 2) ζ ζ' *
        (∑ i ∈ S, c i * basisContFun n i ζ) * (∑ i ∈ S, c i * basisContFun n i ζ')
      ∂CVol (n + 1)) ∂CVol (n + 1) = ∑ i ∈ S, w i.1 * c i ^ 2 := by
  let γ : ℝ := ((CRHeisenberg.homogDim n : ℝ) - d) / 2
  let Φ : C(CSp (n + 1), ℝ) := ∑ i ∈ S, c i • basisContFun n i
  have hΦ_pt (ζ : CSp (n + 1)) : Φ ζ = ∑ i ∈ S, c i * basisContFun n i ζ := by
    simp [Φ, ContinuousMap.coe_sum, Finset.sum_apply]
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hW_cont.continuousOn
  have hint_W (F G : CSp (n + 1) → ℝ)
      (hF : MemLp F (ENNReal.ofReal (CRHeisenberg.hlsExp n d)) (CVol (n + 1)))
      (hG : MemLp G (ENNReal.ofReal (CRHeisenberg.hlsExp n d)) (CVol (n + 1))) :
      Integrable (fun x : CSp (n + 1) × CSp (n + 1) ↦
        W x.1 x.2 * MvPolynomial.sphericalRieszKernel n γ x.1 x.2 * F x.1 * G x.2)
        ((CVol (n + 1)).prod (CVol (n + 1))) := by
    have hK := integrable_sphericalRieszPairing_prod hd0 hdQ hF hG
    refine (hK.norm.const_mul B).mono'
      ((hW_cont.aestronglyMeasurable.mul hK.aestronglyMeasurable).congr
        (.of_forall fun x ↦ by dsimp [Function.uncurry]; ring)) (.of_forall fun x ↦ ?_)
    rw [show W x.1 x.2 * MvPolynomial.sphericalRieszKernel n γ x.1 x.2 * F x.1 * G x.2 =
        W x.1 x.2 * (MvPolynomial.sphericalRieszKernel n γ x.1 x.2 * F x.1 * G x.2) by ring,
      norm_mul]
    exact mul_le_mul_of_nonneg_right (hB x trivial) (norm_nonneg _)
  have hmem (f : C(CSp (n + 1), ℝ)) :=
    memLp_of_continuous f.continuous (ENNReal.ofReal (CRHeisenberg.hlsExp n d))
  rw [← integral_prod _ (hint_W _ _ (memLp_of_continuous (Φ.continuous.congr hΦ_pt) _)
      (memLp_of_continuous (Φ.continuous.congr hΦ_pt) _))]
  have hsum_eq : (∫ x : CSp (n + 1) × CSp (n + 1),
        W x.1 x.2 * MvPolynomial.sphericalRieszKernel n γ x.1 x.2 *
          (∑ i ∈ S, c i * basisContFun n i x.1) * (∑ i ∈ S, c i * basisContFun n i x.2)
        ∂((CVol (n + 1)).prod (CVol (n + 1)))) =
      ∫ x : CSp (n + 1) × CSp (n + 1), ∑ j ∈ S,
        c j * (W x.1 x.2 * MvPolynomial.sphericalRieszKernel n γ x.1 x.2 *
          Φ x.1 * basisContFun n j x.2)
        ∂((CVol (n + 1)).prod (CVol (n + 1))) :=
    integral_congr_ae (.of_forall fun x ↦ by
      dsimp only []; rw [← hΦ_pt x.1, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring)
  rw [hsum_eq, integral_finsetSum (f := fun j (x : CSp (n + 1) × CSp (n + 1)) ↦
      c j * (W x.1 x.2 * MvPolynomial.sphericalRieszKernel n γ x.1 x.2 *
        Φ x.1 * basisContFun n j x.2)) S
      fun j _ ↦ (hint_W _ _ (hmem Φ) (hmem (basisContFun n j))).const_mul (c j)]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [integral_const_mul, integral_prod _ (hint_W _ _ (hmem Φ) (hmem (basisContFun n j)))]
  have hinner : ∫ ζ, (∫ ζ', W ζ ζ' * MvPolynomial.sphericalRieszKernel n γ ζ ζ' *
        Φ ζ * basisContFun n j ζ' ∂CVol (n + 1)) ∂CVol (n + 1) =
      w j.1 * ∫ ζ, Φ ζ * basisContFun n j ζ ∂CVol (n + 1) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun ζ ↦ ?_)
    dsimp only []
    rw [show (fun ζ' ↦ W ζ ζ' * MvPolynomial.sphericalRieszKernel n γ ζ ζ' *
        Φ ζ * basisContFun n j ζ') = fun ζ' ↦ Φ ζ * (W ζ ζ' *
        MvPolynomial.sphericalRieszKernel n γ ζ ζ' * basisContFun n j ζ') from
      funext fun _ ↦ by ring, integral_const_mul, hW_eig j ζ]; ring
  have hint : ∫ ζ, Φ ζ * basisContFun n j ζ ∂CVol (n + 1) = c j := by
    rw [show (fun ζ ↦ Φ ζ * basisContFun n j ζ) =
        fun ζ ↦ ∑ i ∈ S, c i * (basisContFun n i ζ * basisContFun n j ζ) from funext fun ζ ↦ by
      rw [hΦ_pt ζ, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
      integral_finsetSum (f := fun i ζ ↦ c i * (basisContFun n i ζ * basisContFun n j ζ)) S
        fun i _ ↦ (by fun_prop : Continuous fun ζ ↦ c i * (basisContFun n i ζ *
          basisContFun n j ζ)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)]
    simp_rw [integral_const_mul, integral_basisContFun_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq']; simp [hj]
  rw [hinner, hint]; ring

private lemma sq_integral_le_sum_basisCoeff_sq {n : ℕ} {G : CSp (n + 1) → ℝ}
    (hG : MemLp G 2 (CVol (n + 1))) {q : {r : ℕ × ℕ // r.1 ≤ r.2}} {e : C(CSp (n + 1), ℝ)}
    (he : e ∈ MvPolynomial.realFoldedBiharmonicSubmodule (n + 1) q)
    (he_norm : ∫ ζ, e ζ ^ 2 ∂CVol (n + 1) = 1) :
    (∫ ζ, G ζ * e ζ ∂CVol (n + 1)) ^ 2 ≤
      ∑ k : Fin (Module.finrank ℝ (MvPolynomial.realFoldedBiharmonicLpSubmodule (n + 1) q)),
        basisCoeff n G ⟨q, k⟩ ^ 2 := by
  let eLp : Lp ℝ 2 (CVol (n + 1)) := ContinuousMap.toLp 2 (CVol (n + 1)) ℝ e
  let Sq : Finset (BasisIdx n) := Finset.univ.image (fun k ↦ ⟨q, k⟩)
  have hce (i : BasisIdx n) : basisCoeff n (fun ζ ↦ e ζ) i =
      inner ℝ (MvPolynomial.realBiharmonicHilbertBasis (n + 1) i) eLp := by
    rw [basisCoeff, ← toLp_basisContFun n i, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (μ := CVol (n + 1)) (𝕜 := ℝ)
      (basisContFun n i), ContinuousMap.coeFn_toLp (p := 2) (μ := CVol (n + 1)) (𝕜 := ℝ) e]
      with ζ h1 h2; dsimp only [eLp]; rw [h1, h2]; simp
  have he0 (i : BasisIdx n) (hi : i.1 ≠ q) : basisCoeff n (fun ζ ↦ e ζ) i = 0 := by
    rw [hce i]
    exact MvPolynomial.orthogonalFamily_realFoldedBiharmonicLpSubmodule (n + 1) hi
      ⟨_, MvPolynomial.realBiharmonicHilbertBasis_mem i⟩ ⟨eLp, ⟨e, he, rfl⟩⟩
  have hinner (H : CSp (n + 1) → ℝ) (hH : MemLp H 2 (CVol (n + 1))) :
      ∫ ζ, H ζ * e ζ ∂CVol (n + 1) = ∑ i ∈ Sq, basisCoeff n H i * basisCoeff n (fun ζ ↦ e ζ) i := by
    have hhs0 : HasSum (fun i ↦ basisCoeff n H i •
        MvPolynomial.realBiharmonicHilbertBasis (n + 1) i) (hH.toLp H) := by
      simpa only [basisCoeff_eq_repr hH] using
        (MvPolynomial.realBiharmonicHilbertBasis (n + 1)).hasSum_repr (hH.toLp H)
    have hhs : HasSum (fun i ↦ basisCoeff n H i * basisCoeff n (fun ζ ↦ e ζ) i)
        (inner ℝ eLp (hH.toLp H)) := ((innerSL ℝ eLp).hasSum hhs0).congr_fun fun i ↦ by
      rw [innerSL_apply_apply, inner_smul_right, real_inner_comm, hce i]
    have hfin : HasSum (fun i ↦ basisCoeff n H i * basisCoeff n (fun ζ ↦ e ζ) i)
        (∑ i ∈ Sq, basisCoeff n H i * basisCoeff n (fun ζ ↦ e ζ) i) :=
      hasSum_sum_of_ne_finset_zero fun i hi ↦ by
        rw [he0 i fun h ↦ hi (by
          rcases i with ⟨r, k⟩; dsimp only at h; subst h
          exact Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩), mul_zero]
    rw [show ∫ ζ, H ζ * e ζ ∂CVol (n + 1) = inner ℝ eLp (hH.toLp H) by
      rw [L2.inner_def]; refine integral_congr_ae ?_
      filter_upwards [hH.coeFn_toLp,
        ContinuousMap.coeFn_toLp (p := 2) (μ := CVol (n + 1)) (𝕜 := ℝ) e] with ζ h1 h2
      dsimp only [eLp]; rw [h1, h2]; simp]
    exact hhs.unique hfin
  have he_sq : ∑ i ∈ Sq, basisCoeff n (fun ζ ↦ e ζ) i ^ 2 = 1 := by
    simpa [pow_two] using (hinner (fun ζ ↦ e ζ) (memLp_of_continuous e.continuous 2)).symm.trans
      (by simpa [pow_two] using he_norm)
  rw [hinner G hG]
  calc (∑ i ∈ Sq, basisCoeff n G i * basisCoeff n (fun ζ ↦ e ζ) i) ^ 2
      ≤ (∑ i ∈ Sq, basisCoeff n G i ^ 2) * (∑ i ∈ Sq, basisCoeff n (fun ζ ↦ e ζ) i ^ 2) :=
        Finset.sum_mul_sq_le_sq_mul_sq Sq _ _
    _ = ∑ i ∈ Sq, basisCoeff n G i ^ 2 := by rw [he_sq, mul_one]
    _ = _ := Finset.sum_image fun _ _ _ _ h ↦ by cases h; rfl

/-- **Weighted spectral lower bound** on $L^{p_{n, d}}(S^{2n+1}; \mathbb{R})$ ($0 < d < Q_n$):
for any continuous weight `W` whose Riesz integral operator acts diagonally on folded real
biharmonic modes with nonnegative eigenvalues `w`, the quadratic form dominates
`w q * (∫ F e)^2` for every unit-$L^2$-norm $e \in \mathcal{H}_q^{\mathbb{R}}(n + 1)$. -/
theorem weightedSphericalRiesz_ge_realFolded_proj {n : ℕ} {d : ℝ}
    (hd0 : 0 < d) (hdQ : d < (CRHeisenberg.homogDim n : ℝ))
    {W : CSp (n + 1) → CSp (n + 1) → ℝ} (hW_cont : Continuous (Function.uncurry W))
    {Q : (CSp (n + 1) → ℝ) → ℝ}
    (hQ_eq : ∀ F : CSp (n + 1) → ℝ,
      MemLp F (ENNReal.ofReal (CRHeisenberg.hlsExp n d)) (CVol (n + 1)) →
      Q F = ∫ ζ, (∫ ζ', W ζ ζ' * MvPolynomial.sphericalRieszKernel n
        (((CRHeisenberg.homogDim n : ℝ) - d) / 2) ζ ζ' * F ζ * F ζ' ∂CVol (n + 1))
        ∂CVol (n + 1))
    (hQ_cont : ∀ {ι : Type} {l : Filter ι} (F : ι → CSp (n + 1) → ℝ) (G : CSp (n + 1) → ℝ),
      (∀ i, MemLp (F i) (ENNReal.ofReal (CRHeisenberg.hlsExp n d)) (CVol (n + 1))) →
      MemLp G (ENNReal.ofReal (CRHeisenberg.hlsExp n d)) (CVol (n + 1)) →
      Tendsto (fun i ↦ (eLpNorm (F i - G) (ENNReal.ofReal (CRHeisenberg.hlsExp n d))
        (CVol (n + 1))).toReal) l (𝓝 0) →
      Tendsto (fun i ↦ Q (F i)) l (𝓝 (Q G)))
    {w : {r : ℕ × ℕ // r.1 ≤ r.2} → ℝ} (hw : ∀ r, 0 ≤ w r)
    (hW_eig : ∀ (r : {r : ℕ × ℕ // r.1 ≤ r.2}) (e : C(CSp (n + 1), ℝ)),
      e ∈ MvPolynomial.realFoldedBiharmonicSubmodule (n + 1) r →
      ∀ ζ : CSp (n + 1),
        ∫ ζ', W ζ ζ' * MvPolynomial.sphericalRieszKernel n
          (((CRHeisenberg.homogDim n : ℝ) - d) / 2) ζ ζ' * e ζ' ∂CVol (n + 1) = w r * e ζ)
    {F : CSp (n + 1) → ℝ}
    (hF : MemLp F (ENNReal.ofReal (CRHeisenberg.hlsExp n d)) (CVol (n + 1)))
    {q : {r : ℕ × ℕ // r.1 ≤ r.2}} {e : C(CSp (n + 1), ℝ)}
    (he : e ∈ MvPolynomial.realFoldedBiharmonicSubmodule (n + 1) q)
    (he_norm : ∫ ζ, e ζ ^ 2 ∂CVol (n + 1) = 1) :
    w q * (∫ ζ, F ζ * e ζ ∂CVol (n + 1)) ^ 2 ≤ Q F := by
  have hL2 (G : CSp (n + 1) → ℝ) (hG : MemLp G 2 (CVol (n + 1))) :
      w q * (∫ ζ, G ζ * e ζ ∂CVol (n + 1)) ^ 2 ≤ Q G := by
    let Sq : Finset (BasisIdx n) := Finset.univ.image (fun k ↦ ⟨q, k⟩)
    let psum : Finset (BasisIdx n) → CSp (n + 1) → ℝ := fun S ζ ↦
      ∑ i ∈ S, basisCoeff n G i * basisContFun n i ζ
    have hpsum_mem (S : Finset (BasisIdx n)) :
        MemLp (psum S) (ENNReal.ofReal (CRHeisenberg.hlsExp n d)) (CVol (n + 1)) :=
      memLp_of_continuous (by fun_prop) _
    refine ge_of_tendsto (hQ_cont psum G hpsum_mem (memLp_hlsExp_of_memLp_two hdQ hG)
        (tendsto_eLpNorm_basis_partialSum hdQ hG))
      (Filter.eventually_atTop.mpr ⟨Sq, fun S hS ↦ ?_⟩)
    rw [hQ_eq (psum S) (hpsum_mem S),
      weightedPairing_finset_sum_basis hd0 hdQ W hW_cont w
        (fun i ζ ↦ hW_eig i.1 (basisContFun n i) (basisContFun_mem n i) ζ) S (basisCoeff n G)]
    calc w q * (∫ ζ, G ζ * e ζ ∂CVol (n + 1)) ^ 2
        ≤ w q * ∑ k, basisCoeff n G ⟨q, k⟩ ^ 2 :=
          mul_le_mul_of_nonneg_left (sq_integral_le_sum_basisCoeff_sq hG he he_norm) (hw q)
      _ = ∑ i ∈ Sq, w i.1 * basisCoeff n G i ^ 2 := by
          rw [Finset.mul_sum, Finset.sum_image (fun _ _ _ _ h ↦ by cases h; rfl)]
      _ ≤ ∑ i ∈ S, w i.1 * basisCoeff n G i ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hS fun i _ _ ↦ mul_nonneg (hw i.1) (sq_nonneg _)
  exact le_of_tendsto_of_tendsto
    (((tendsto_integral_truncFn_mul hd0 hdQ hF e).pow 2).const_mul (w q))
    (hQ_cont (truncFn F) F
      (fun M ↦ memLp_hlsExp_of_memLp_two hdQ (memLp_two_truncFn hF.aestronglyMeasurable M)) hF
      (tendsto_eLpNorm_truncFn_sub hdQ hF))
    (.of_forall fun M ↦ hL2 (truncFn F M) (memLp_two_truncFn hF.aestronglyMeasurable M))

/-- **Spectral lower bound on $L^{p_{n, d}}(S^{2n+1}; \mathbb{R})$** ($0 < d < Q_n$). -/
theorem sphericalRieszPairing_ge_realFolded_proj {n : ℕ} {d : ℝ}
    (hd0 : 0 < d) (hdQ : d < (CRHeisenberg.homogDim n : ℝ))
    {F : CSp (n + 1) → ℝ}
    (hF : MemLp F (ENNReal.ofReal (CRHeisenberg.hlsExp n d)) (CVol (n + 1)))
    {q : {r : ℕ × ℕ // r.1 ≤ r.2}} {e : C(CSp (n + 1), ℝ)}
    (he : e ∈ MvPolynomial.realFoldedBiharmonicSubmodule (n + 1) q)
    (he_norm : ∫ ζ, e ζ ^ 2 ∂CVol (n + 1) = 1) :
    (MvPolynomial.sphericalRieszConst n (((CRHeisenberg.homogDim n : ℝ) - d) / 2) /
        Real.bigradedGammaEigenvalue
          (((n + 1 : ℝ) + ((CRHeisenberg.homogDim n : ℝ) - d) / 2) / 2)
          (((n + 1 : ℝ) - ((CRHeisenberg.homogDim n : ℝ) - d) / 2) / 2) q.1.1 q.1.2) *
        (∫ ζ, F ζ * e ζ ∂CVol (n + 1)) ^ 2 ≤
      sphericalRieszPairing n d F F := by
  let γ : ℝ := ((CRHeisenberg.homogDim n : ℝ) - d) / 2
  have hγ0 : 0 < γ := by dsimp [γ]; linarith
  have hγ1 : γ < (n + 1 : ℝ) := by dsimp [γ]; rw [homogDim_eq]; linarith
  refine weightedSphericalRiesz_ge_realFolded_proj hd0 hdQ
    (W := fun _ _ ↦ (1 : ℝ)) continuous_const
    (Q := fun G ↦ sphericalRieszPairing n d G G)
    (fun G _ ↦ by simp only [sphericalRieszPairing_def, one_mul])
    (fun F G hF' hG' ht ↦ tendsto_sphericalRieszPairing_self hd0 hdQ hF' hG' ht)
    (w := fun r ↦ MvPolynomial.sphericalRieszConst n γ /
      Real.bigradedGammaEigenvalue (((n + 1 : ℝ) + γ) / 2) (((n + 1 : ℝ) - γ) / 2) r.1.1 r.1.2)
    (fun r ↦ (div_pos (MvPolynomial.sphericalRieszConst_pos hγ0 hγ1)
      (Real.bigradedGammaEigenvalue_pos (by linarith) (by linarith) _ _)).le)
    (fun r e' he' ζ ↦ by
      simpa only [one_mul] using MvPolynomial.integral_sphericalRieszKernel_realFolded
        hγ0 hγ1 he' ζ)
    hF he he_norm

/-- **Nonnegativity of the spherical Riesz quadratic form** on $L^{p_{n, d}}(S^{2n+1}; \mathbb{R})$
for $0 < d < Q_n$. -/
theorem sphericalRieszPairing_nonneg {n : ℕ} {d : ℝ}
    (hd0 : 0 < d) (hdQ : d < (CRHeisenberg.homogDim n : ℝ))
    {F : CSp (n + 1) → ℝ}
    (hF : MemLp F (ENNReal.ofReal (CRHeisenberg.hlsExp n d)) (CVol (n + 1))) :
    0 ≤ sphericalRieszPairing n d F F := by
  let q0 : {r : ℕ × ℕ // r.1 ≤ r.2} := ⟨(0, 0), le_rfl⟩
  have hpos : 0 < Module.finrank ℝ (MvPolynomial.realFoldedBiharmonicLpSubmodule (n + 1) q0) := by
    rw [MvPolynomial.finrank_realFoldedBiharmonicLpSubmodule,
      MvPolynomial.finrank_realFoldedBiharmonicSubmodule_zero_zero]; exact zero_lt_one
  let i0 : BasisIdx n := ⟨q0, ⟨0, hpos⟩⟩
  have hge := sphericalRieszPairing_ge_realFolded_proj hd0 hdQ hF (basisContFun_mem n i0)
    (by simpa [pow_two] using integral_basisContFun_mul n i0 i0)
  have hγ0 : 0 < ((CRHeisenberg.homogDim n : ℝ) - d) / 2 := by linarith
  have hγ1 : ((CRHeisenberg.homogDim n : ℝ) - d) / 2 < (n + 1 : ℝ) := by rw [homogDim_eq]; linarith
  exact (mul_nonneg (div_pos (MvPolynomial.sphericalRieszConst_pos hγ0 hγ1)
    (Real.bigradedGammaEigenvalue_pos (by linarith) (by linarith) 0 0)).le (sq_nonneg _)).trans hge

private lemma integral_mul_eq_zero_of_unit_norm {n : ℕ} {F : CSp (n + 1) → ℝ}
    {q : {r : ℕ × ℕ // r.1 ≤ r.2}}
    (hunit : ∀ e : C(CSp (n + 1), ℝ), e ∈ MvPolynomial.realFoldedBiharmonicSubmodule (n + 1) q →
      ∫ ζ, e ζ ^ 2 ∂CVol (n + 1) = 1 → ∫ ζ, F ζ * e ζ ∂CVol (n + 1) = 0)
    {e : C(CSp (n + 1), ℝ)} (he : e ∈ MvPolynomial.realFoldedBiharmonicSubmodule (n + 1) q) :
    ∫ ζ, F ζ * e ζ ∂CVol (n + 1) = 0 := by
  by_cases he0 : e = 0
  · subst he0; simp
  · have hnp : 0 < ∫ ζ, e ζ ^ 2 ∂CVol (n + 1) :=
      lt_of_le_of_ne (integral_nonneg fun _ ↦ sq_nonneg _)
        (Ne.symm fun hz ↦ he0 <| by
          have hEq := ((e.continuous.pow 2).ae_eq_iff_eq (CVol (n + 1)) continuous_const).mp
            ((integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _)
              ((e.continuous.pow 2).integrable_of_hasCompactSupport
                (HasCompactSupport.of_compactSpace _))).mp hz)
          ext ζ; exact sq_eq_zero_iff.mp (congrFun hEq ζ))
    let c := Real.sqrt (∫ ζ, e ζ ^ 2 ∂CVol (n + 1))
    have hc := Real.sqrt_pos.mpr hnp
    have h1 := hunit (c⁻¹ • e) (Submodule.smul_mem _ _ he) (by
      rw [show (fun ζ ↦ (c⁻¹ • e) ζ ^ 2) = fun ζ ↦ (c ^ 2)⁻¹ * e ζ ^ 2 from funext fun ζ ↦ by
        simp [mul_pow, inv_pow], integral_const_mul, Real.sq_sqrt hnp.le, inv_mul_cancel₀ hnp.ne'])
    rw [show ∫ ζ, F ζ * (c⁻¹ • e) ζ ∂CVol (n + 1) = c⁻¹ * ∫ ζ, F ζ * e ζ ∂CVol (n + 1) by
      rw [← integral_const_mul]; refine integral_congr_ae (.of_forall fun ζ ↦ by simp; ring)] at h1
    exact (mul_eq_zero.mp h1).resolve_left (inv_ne_zero hc.ne')

/-- **Completeness of folded real biharmonic polynomials** in $L^{p_{n, d}}(S^{2n+1}; \mathbb{R})$
($0 < d < Q_n$): if $F \in L^{p_{n, d}}$ is orthogonal to every folded real biharmonic subspace
$\mathcal{H}_q^{\mathbb{R}}(n + 1)$, then $F = 0$ almost everywhere. -/
theorem ae_eq_zero_of_forall_integral_realFolded_eq_zero {n : ℕ} {d : ℝ}
    (hd0 : 0 < d) (hdQ : d < (CRHeisenberg.homogDim n : ℝ)) {F : CSp (n + 1) → ℝ}
    (hF : MemLp F (ENNReal.ofReal (CRHeisenberg.hlsExp n d)) (CVol (n + 1)))
    (hzero : ∀ (q : {r : ℕ × ℕ // r.1 ≤ r.2}) (e : C(CSp (n + 1), ℝ)),
      e ∈ MvPolynomial.realFoldedBiharmonicSubmodule (n + 1) q →
      ∫ ζ, F ζ * e ζ ∂CVol (n + 1) = 0) :
    F =ᵐ[CVol (n + 1)] 0 := by
  let σ := CVol (n + 1); let p := CRHeisenberg.hlsExp n d
  have hp1 := CRHeisenberg.one_lt_hlsExp hd0 hdQ; have hp0 := zero_lt_one.trans hp1
  have hF1 : Integrable F σ := (hF.mono_exponent (by
    rw [show (1 : ℝ≥0∞) = ENNReal.ofReal 1 by norm_num]
    exact ENNReal.ofReal_le_ofReal hp1.le)).integrable le_rfl
  let S_sup : Submodule ℝ C(CSp (n + 1), ℝ) :=
    ⨆ q : {r : ℕ × ℕ // r.1 ≤ r.2}, MvPolynomial.realFoldedBiharmonicSubmodule (n + 1) q
  have hpoly_mem : ∀ P : MvPolynomial (Fin (n + 1) ⊕ Fin (n + 1)) ℂ,
      MvPolynomial.reComplexSphereEval (n + 1) P ∈ S_sup := fun P ↦ by
    rw [P.as_sum, map_sum]; refine Submodule.sum_mem _ fun s _ ↦ ?_
    have hbi := MvPolynomial.mem_bihomogeneousSubmodule_iff.mpr
      (MvPolynomial.isBihomogeneous_monomial s (P.coeff s))
    have hsub : (MvPolynomial.bihomogeneousSubmodule (n + 1) (MvPolynomial.holoDeg s)
          (MvPolynomial.antiHoloDeg s)).restrictScalars ℝ ≤
        S_sup.comap (MvPolynomial.reComplexSphereEval (n + 1)) := by
      rw [MvPolynomial.bihomogeneousSubmodule_eq_biSup_biharmonicSubmodule]
      have hleR : (⨆ t : ℕ, ⨆ _ : t ≤ min (MvPolynomial.holoDeg s) (MvPolynomial.antiHoloDeg s),
          ((MvPolynomial.biharmonicSubmodule (n + 1) (MvPolynomial.holoDeg s - t)
            (MvPolynomial.antiHoloDeg s - t)).map
            (LinearMap.mulLeft ℂ (MvPolynomial.normSqPoly (n + 1) ^ t))).restrictScalars ℝ) ≤
          S_sup.comap (MvPolynomial.reComplexSphereEval (n + 1)) := by
        refine iSup_le fun t ↦ iSup_le fun _ ↦ ?_; rintro _ ⟨H, hH, rfl⟩
        change MvPolynomial.reComplexSphereEval (n + 1)
          (MvPolynomial.normSqPoly (n + 1) ^ t * H) ∈ S_sup
        rw [show MvPolynomial.reComplexSphereEval (n + 1)
            (MvPolynomial.normSqPoly (n + 1) ^ t * H) = MvPolynomial.reComplexSphereEval (n + 1) H
          by ext ζ; simp [MvPolynomial.evalComplexConj_normSqPoly, norm_eq_of_mem_sphere ζ]]
        by_cases hord : MvPolynomial.holoDeg s - t ≤ MvPolynomial.antiHoloDeg s - t
        · exact Submodule.mem_iSup_of_mem ⟨(_, _), hord⟩ ⟨H, hH, rfl⟩
        · rw [← MvPolynomial.reComplexSphereEval_conjPoly]
          exact Submodule.mem_iSup_of_mem ⟨(_, _), by omega⟩
            ⟨MvPolynomial.conjPoly (n + 1) H, MvPolynomial.conjPoly_mem_biharmonicSubmodule hH, rfl⟩
      simpa [Submodule.restrictScalars_iSup] using hleR
    exact hsub hbi
  let A : Subalgebra ℝ C(CSp (n + 1), ℝ) :=
    { carrier := Set.range (MvPolynomial.reComplexSphereEval (n + 1))
      mul_mem' := by
        rintro _ _ ⟨P₁, rfl⟩ ⟨P₂, rfl⟩
        refine ⟨P₁ * ((2⁻¹ : ℂ) • (P₂ + MvPolynomial.conjPoly (n + 1) P₂)), by
          ext ζ; simp only [MvPolynomial.reComplexSphereEval_apply, ContinuousMap.mul_apply,
            map_mul, map_smul, map_add, MvPolynomial.evalComplexConj_conjPoly, Complex.star_def,
            Complex.add_conj, smul_eq_mul]
          rw [show (2⁻¹ : ℂ) * ((2 * (MvPolynomial.evalComplexConj ζ.1 P₂).re : ℝ) : ℂ) =
              ((MvPolynomial.evalComplexConj ζ.1 P₂).re : ℂ) by push_cast; ring,
            Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]⟩
      one_mem' := ⟨1, by ext ζ; simp⟩
      add_mem' := by rintro _ _ ⟨P₁, rfl⟩ ⟨P₂, rfl⟩; exact ⟨P₁ + P₂, map_add _ _ _⟩
      zero_mem' := ⟨0, map_zero _⟩
      algebraMap_mem' := fun r ↦ ⟨MvPolynomial.C (r : ℂ), by
        ext ζ; simp [Algebra.algebraMap_eq_smul_one]⟩ }
  have hsep : A.SeparatesPoints := fun ζ₁ ζ₂ hne ↦ by
    obtain ⟨r, hr⟩ : ∃ r : Fin (n + 1), ζ₁.1 r ≠ ζ₂.1 r := by
      by_contra h; push Not at h; exact hne (Subtype.ext (PiLp.ext h))
    by_cases hre : (ζ₁.1 r).re ≠ (ζ₂.1 r).re
    · exact ⟨_, ⟨_, ⟨MvPolynomial.X (Sum.inl r), rfl⟩, rfl⟩, by simpa using hre⟩
    · push Not at hre
      exact ⟨_, ⟨_, ⟨MvPolynomial.C (-Complex.I) * MvPolynomial.X (Sum.inl r), rfl⟩, rfl⟩,
        by simpa [Complex.mul_re] using fun h ↦ hr (Complex.ext hre h)⟩
  have hdense := ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints A hsep
  have hmul_int (g : CSp (n + 1) → ℝ) (hg : Continuous g) : Integrable (fun ζ ↦ F ζ * g ζ) σ := by
    obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hg.continuousOn
    exact (hF1.norm.mul_const B).mono' (hF.aestronglyMeasurable.mul hg.aestronglyMeasurable)
      (.of_forall fun ζ ↦ by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hB ζ trivial) (norm_nonneg _))
  let K_sub : Submodule ℝ C(CSp (n + 1), ℝ) :=
    { carrier := {f | ∫ ζ, F ζ * f ζ ∂σ = 0}
      zero_mem' := by simp
      add_mem' := fun {f₁ f₂} h1 h2 ↦ by
        change ∫ ζ, F ζ * (f₁ + f₂) ζ ∂σ = 0
        rw [show (fun ζ ↦ F ζ * (f₁ + f₂) ζ) = fun ζ ↦ F ζ * f₁ ζ + F ζ * f₂ ζ from
          funext fun ζ ↦ by simp [mul_add],
          integral_add (hmul_int _ f₁.continuous) (hmul_int _ f₂.continuous), h1, h2, add_zero]
      smul_mem' := fun c {f} hf ↦ by
        change ∫ ζ, F ζ * (c • f) ζ ∂σ = 0
        rw [show (fun ζ ↦ F ζ * (c • f) ζ) = fun ζ ↦ c * (F ζ * f ζ) from
          funext fun ζ ↦ by simp; ring, integral_const_mul, hf, mul_zero] }
  have hzero_S : S_sup ≤ K_sub := iSup_le fun q e he ↦ hzero q e he
  have hzero_cont (ψ : C(CSp (n + 1), ℝ)) : ∫ ζ, F ζ * ψ ζ ∂σ = 0 := by
    by_contra hne
    have hpos : 0 < |∫ ζ, F ζ * ψ ζ ∂σ| := abs_pos.mpr hne
    let N1 : ℝ := ∫ ζ, |F ζ| ∂σ; have hN1 : 0 ≤ N1 := integral_nonneg fun _ ↦ abs_nonneg _
    obtain ⟨g, ⟨P, rfl⟩, hdist⟩ := Metric.mem_closure_iff.mp
      (show ψ ∈ (A.topologicalClosure : Set C(CSp (n + 1), ℝ)) by rw [hdense]; trivial)
      (|∫ ζ, F ζ * ψ ζ ∂σ| / (N1 + 1)) (div_pos hpos (by linarith))
    have hdiff : ∫ ζ, F ζ * ψ ζ ∂σ =
        ∫ ζ, F ζ * (ψ ζ - MvPolynomial.reComplexSphereEval (n + 1) P ζ) ∂σ := by
      rw [show (fun ζ ↦ F ζ * (ψ ζ - MvPolynomial.reComplexSphereEval (n + 1) P ζ)) =
          fun ζ ↦ F ζ * ψ ζ - F ζ * MvPolynomial.reComplexSphereEval (n + 1) P ζ from
        funext fun ζ ↦ by ring,
        integral_sub (hmul_int _ ψ.continuous)
          (hmul_int _ (MvPolynomial.reComplexSphereEval (n + 1) P).continuous),
        hzero_S (hpoly_mem P), sub_zero]
    have hle : |∫ ζ, F ζ * ψ ζ ∂σ| ≤ (|∫ ζ, F ζ * ψ ζ ∂σ| / (N1 + 1)) * N1 := by
      conv_lhs => rw [hdiff]
      calc |∫ ζ, F ζ * (ψ ζ - MvPolynomial.reComplexSphereEval (n + 1) P ζ) ∂σ|
          ≤ ∫ ζ, |F ζ * (ψ ζ - MvPolynomial.reComplexSphereEval (n + 1) P ζ)| ∂σ :=
            abs_integral_le_integral_abs
        _ ≤ ∫ ζ, |F ζ| * (|∫ ζ, F ζ * ψ ζ ∂σ| / (N1 + 1)) ∂σ :=
            integral_mono_of_nonneg (.of_forall fun _ ↦ abs_nonneg _)
              (hF1.abs.mul_const _) (.of_forall fun ζ ↦ by
                dsimp only []; rw [abs_mul]; refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
                have hpt := ContinuousMap.norm_coe_le_norm
                  (ψ - MvPolynomial.reComplexSphereEval (n + 1) P) ζ
                exact (by simpa [Real.norm_eq_abs, dist_eq_norm] using hpt :
                  |ψ ζ - MvPolynomial.reComplexSphereEval (n + 1) P ζ| ≤ _).trans hdist.le)
        _ = (|∫ ζ, F ζ * ψ ζ ∂σ| / (N1 + 1)) * N1 := by rw [integral_mul_const, mul_comm]
    have hlt : (|∫ ζ, F ζ * ψ ζ ∂σ| / (N1 + 1)) * N1 < |∫ ζ, F ζ * ψ ζ ∂σ| := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]; nlinarith
    linarith
  let q : ℝ := p / (p - 1)
  have hconj : p.HolderConjugate q := Real.holderConjugate_iff.mpr ⟨hp1, by
    dsimp [p, q]; field_simp [hp0.ne', (sub_pos.mpr hp1).ne']; ring⟩
  have hq0 := hconj.symm.pos
  let F' := hF.aestronglyMeasurable.mk F
  let sgn : CSp (n + 1) → ℝ := fun ζ ↦ if 0 ≤ F' ζ then 1 else -1
  have hsgn_meas : Measurable sgn := Measurable.ite
    (measurableSet_Ici.preimage hF.aestronglyMeasurable.stronglyMeasurable_mk.measurable)
    measurable_const measurable_const
  have hsgn_mem : MemLp sgn (ENNReal.ofReal q) σ := MemLp.of_bound hsgn_meas.aestronglyMeasurable 1
    (.of_forall fun ζ ↦ by dsimp only [sgn]; split_ifs <;> norm_num)
  have hint_abs : ∫ ζ, |F ζ| ∂σ = 0 := by
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_)
      (integral_nonneg fun _ ↦ abs_nonneg _)
    rw [zero_add]
    let Np := (eLpNorm F (ENNReal.ofReal p) σ).toReal
    have hNp0 : 0 ≤ Np := ENNReal.toReal_nonneg
    obtain ⟨ψ, _, hψ_dist, hψ_cont, hψ_mem⟩ := hsgn_mem.exists_hasCompactSupport_eLpNorm_sub_le
      ENNReal.ofReal_ne_top (ε := ENNReal.ofReal (ε / (Np + 1)))
      (ENNReal.ofReal_pos.mpr (div_pos hε (by linarith))).ne'
    have hFsgn_int : Integrable (fun ζ ↦ F ζ * sgn ζ) σ :=
      hF1.abs.mono' (hF.aestronglyMeasurable.mul hsgn_meas.aestronglyMeasurable)
        (.of_forall fun ζ ↦ by
          rw [Real.norm_eq_abs, abs_mul,
            show |sgn ζ| = 1 by dsimp only [sgn]; split_ifs <;> norm_num, mul_one])
    have heq_abs : ∫ ζ, |F ζ| ∂σ = ∫ ζ, F ζ * (sgn ζ - ψ ζ) ∂σ := by
      have h1 : ∫ ζ, |F ζ| ∂σ = ∫ ζ, F ζ * sgn ζ ∂σ := integral_congr_ae <| by
        filter_upwards [hF.aestronglyMeasurable.ae_eq_mk] with ζ hζ
        rw [hζ]; dsimp only [sgn]; split_ifs with h
        · rw [abs_of_nonneg h, mul_one]
        · rw [abs_of_neg (not_le.mp h), mul_neg_one]
      have hψ0 : ∫ ζ, F ζ * ψ ζ ∂σ = 0 := hzero_cont ⟨ψ, hψ_cont⟩
      rw [h1, show (fun ζ ↦ F ζ * (sgn ζ - ψ ζ)) = fun ζ ↦ F ζ * sgn ζ - F ζ * ψ ζ from
        funext fun ζ ↦ by ring, integral_sub hFsgn_int (hmul_int ψ hψ_cont), hψ0, sub_zero]
    have hholder : ∫⁻ ζ, ‖F ζ‖ₑ * ‖(sgn - ψ) ζ‖ₑ ∂σ ≤
        eLpNorm F (ENNReal.ofReal p) σ * eLpNorm (sgn - ψ) (ENNReal.ofReal q) σ := by
      have hmul := ENNReal.lintegral_mul_le_Lp_mul_Lq σ hconj hF.aestronglyMeasurable.eNorm
        (hsgn_mem.sub hψ_mem).aestronglyMeasurable.eNorm
      rwa [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp0).ne'
          ENNReal.ofReal_ne_top hF.aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le,
        eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hq0).ne'
          ENNReal.ofReal_ne_top (hsgn_mem.sub hψ_mem).aestronglyMeasurable,
        ENNReal.toReal_ofReal hq0.le]
    have hFdiff_int : Integrable (fun ζ ↦ F ζ * (sgn ζ - ψ ζ)) σ :=
      (hFsgn_int.sub (hmul_int ψ hψ_cont)).congr
        (.of_forall fun ζ ↦ by dsimp only [Pi.sub_apply]; ring)
    rw [heq_abs]
    calc ∫ ζ, F ζ * (sgn ζ - ψ ζ) ∂σ ≤ ∫ ζ, ‖F ζ * (sgn ζ - ψ ζ)‖ ∂σ :=
          le_trans (le_abs_self _) abs_integral_le_integral_abs
      _ = (∫⁻ ζ, ‖F ζ‖ₑ * ‖(sgn - ψ) ζ‖ₑ ∂σ).toReal := by
          rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ norm_nonneg _)
            hFdiff_int.norm.aestronglyMeasurable]
          congr 1; refine lintegral_congr fun ζ ↦ ?_
          rw [norm_mul, ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, ofReal_norm]; rfl
      _ ≤ (eLpNorm F (ENNReal.ofReal p) σ * eLpNorm (sgn - ψ) (ENNReal.ofReal q) σ).toReal :=
          ENNReal.toReal_mono (ENNReal.mul_ne_top hF.eLpNorm_lt_top.ne
            (hsgn_mem.sub hψ_mem).eLpNorm_lt_top.ne) hholder
      _ = Np * (eLpNorm (sgn - ψ) (ENNReal.ofReal q) σ).toReal := by rw [ENNReal.toReal_mul]
      _ ≤ Np * (ε / (Np + 1)) := by
          gcongr; exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hψ_dist).trans_eq
            (ENNReal.toReal_ofReal (div_pos hε (by linarith)).le)
      _ ≤ ε := by rw [mul_div_assoc', div_le_iff₀ (by linarith)]; nlinarith
  filter_upwards [(integral_eq_zero_iff_of_nonneg (fun _ ↦ abs_nonneg _) hF1.abs).mp hint_abs]
    with ζ hζ; exact abs_eq_zero.mp hζ

/-- **Strict positive-definiteness of `sphericalRieszPairing`** on $L^{p_{n, d}}(S^{2n+1};
\mathbb{R})$ for $0 < d < Q_n$. -/
theorem sphericalRieszPairing_eq_zero_iff {n : ℕ} {d : ℝ}
    (hd0 : 0 < d) (hdQ : d < (CRHeisenberg.homogDim n : ℝ)) {F : CSp (n + 1) → ℝ}
    (hF : MemLp F (ENNReal.ofReal (CRHeisenberg.hlsExp n d)) (CVol (n + 1))) :
    sphericalRieszPairing n d F F = 0 ↔ F =ᵐ[CVol (n + 1)] 0 := by
  let γ : ℝ := ((CRHeisenberg.homogDim n : ℝ) - d) / 2
  have hγ0 : 0 < γ := by dsimp [γ]; linarith
  have hγ1 : γ < (n + 1 : ℝ) := by dsimp [γ]; rw [homogDim_eq]; linarith
  refine ⟨fun h0 ↦ ae_eq_zero_of_forall_integral_realFolded_eq_zero hd0 hdQ hF fun q e he ↦
      integral_mul_eq_zero_of_unit_norm (fun e₁ he₁ hnorm ↦ ?_) he,
    fun hF0 ↦ by
      rw [sphericalRieszPairing_congr_ae hd0 hdQ hF hF hF0 hF0]; simp [sphericalRieszPairing_def]⟩
  have hge := sphericalRieszPairing_ge_realFolded_proj hd0 hdQ hF he₁ hnorm
  rw [h0] at hge
  exact sq_eq_zero_iff.mp (le_antisymm (nonpos_of_mul_nonpos_right hge
    (div_pos (MvPolynomial.sphericalRieszConst_pos hγ0 hγ1)
      (Real.bigradedGammaEigenvalue_pos (by dsimp [γ] at hγ0 ⊢; linarith)
        (by dsimp [γ] at hγ1 ⊢; linarith) _ _))) (sq_nonneg _))

/-- Quadratic expansion of `sphericalRieszPairing n d (F - t G) (F - t G)` on
$L^{p_{n, d}}(S^{2n+1}; \mathbb{R})$ ($0 < d < Q_n$). -/
theorem sphericalRieszPairing_sub_smul_expand {n : ℕ} {d : ℝ}
    (hd0 : 0 < d) (hdQ : d < (CRHeisenberg.homogDim n : ℝ)) {F G : CSp (n + 1) → ℝ}
    (hF : MemLp F (ENNReal.ofReal (CRHeisenberg.hlsExp n d)) (CVol (n + 1)))
    (hG : MemLp G (ENNReal.ofReal (CRHeisenberg.hlsExp n d)) (CVol (n + 1))) (t : ℝ) :
    sphericalRieszPairing n d (fun ζ ↦ F ζ - t * G ζ) (fun ζ ↦ F ζ - t * G ζ) =
      sphericalRieszPairing n d F F - 2 * t * sphericalRieszPairing n d F G +
        t ^ 2 * sphericalRieszPairing n d G G := by
  let H : CSp (n + 1) → ℝ := fun ζ ↦ (-t) * G ζ
  have hH := hG.const_mul (-t)
  rw [show (fun ζ ↦ F ζ - t * G ζ) = F + H from funext fun ζ ↦ by simp [H]; ring,
    sphericalRieszPairing_add_left hd0 hdQ hF hH (hF.add hH),
    sphericalRieszPairing_symm hd0 hdQ hF (hF.add hH),
    sphericalRieszPairing_add_left hd0 hdQ hF hH hF,
    sphericalRieszPairing_symm hd0 hdQ hH (hF.add hH),
    sphericalRieszPairing_add_left hd0 hdQ hF hH hH,
    sphericalRieszPairing_smul_left (-t) G F, sphericalRieszPairing_symm hd0 hdQ hG hF,
    sphericalRieszPairing_symm hd0 hdQ hF hH, sphericalRieszPairing_smul_left (-t) G F,
    sphericalRieszPairing_symm hd0 hdQ hG hF,
    sphericalRieszPairing_smul_left (-t) G H, sphericalRieszPairing_symm hd0 hdQ hG hH,
    sphericalRieszPairing_smul_left (-t) G G]; ring

/-- **Cauchy–Schwarz inequality for `sphericalRieszPairing`** on $L^{p_{n, d}}(S^{2n+1};
\mathbb{R})$ for $0 < d < Q_n$. -/
theorem sphericalRieszPairing_cauchySchwarz {n : ℕ} {d : ℝ}
    (hd0 : 0 < d) (hdQ : d < (CRHeisenberg.homogDim n : ℝ)) {F G : CSp (n + 1) → ℝ}
    (hF : MemLp F (ENNReal.ofReal (CRHeisenberg.hlsExp n d)) (CVol (n + 1)))
    (hG : MemLp G (ENNReal.ofReal (CRHeisenberg.hlsExp n d)) (CVol (n + 1))) :
    |sphericalRieszPairing n d F G| ≤
      Real.sqrt (sphericalRieszPairing n d F F) * Real.sqrt (sphericalRieszPairing n d G G) := by
  have hFF := sphericalRieszPairing_nonneg hd0 hdQ hF
  have hGG := sphericalRieszPairing_nonneg hd0 hdQ hG
  have hsq : sphericalRieszPairing n d F G ^ 2 ≤
      sphericalRieszPairing n d F F * sphericalRieszPairing n d G G := by
    rcases hGG.eq_or_lt with hGG0 | hGG_pos
    · rw [sphericalRieszPairing_congr_ae hd0 hdQ hF hG .rfl
        ((sphericalRieszPairing_eq_zero_iff hd0 hdQ hG).mp hGG0.symm), ← hGG0]
      simp [sphericalRieszPairing_def]
    · set c := sphericalRieszPairing n d F G / sphericalRieszPairing n d G G
      have h0 := sphericalRieszPairing_nonneg hd0 hdQ (hF.sub (hG.const_mul c))
      rw [show F - (fun ζ ↦ c * G ζ) = fun ζ ↦ F ζ - c * G ζ from rfl,
        sphericalRieszPairing_sub_smul_expand hd0 hdQ hF hG c] at h0
      have hmul := mul_nonneg h0 hGG_pos.le
      have hsimp : (sphericalRieszPairing n d F F - 2 * c * sphericalRieszPairing n d F G +
            c ^ 2 * sphericalRieszPairing n d G G) * sphericalRieszPairing n d G G =
          sphericalRieszPairing n d F F * sphericalRieszPairing n d G G -
            sphericalRieszPairing n d F G ^ 2 := by dsimp [c]; field_simp [hGG_pos.ne']; ring
      linarith
  rw [← Real.sqrt_mul hFF, ← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hsq

/-- **Cauchy–Schwarz equality characterization** for `sphericalRieszPairing` on
$L^{p_{n, d}}(S^{2n+1}; \mathbb{R})$ for $0 < d < Q_n$. -/
theorem sphericalRieszPairing_cauchySchwarz_eq_iff {n : ℕ} {d : ℝ}
    (hd0 : 0 < d) (hdQ : d < (CRHeisenberg.homogDim n : ℝ)) {F G : CSp (n + 1) → ℝ}
    (hF : MemLp F (ENNReal.ofReal (CRHeisenberg.hlsExp n d)) (CVol (n + 1)))
    (hG : MemLp G (ENNReal.ofReal (CRHeisenberg.hlsExp n d)) (CVol (n + 1))) :
    sphericalRieszPairing n d F G ^ 2 =
        sphericalRieszPairing n d F F * sphericalRieszPairing n d G G ↔
      (F =ᵐ[CVol (n + 1)] 0) ∨ (G =ᵐ[CVol (n + 1)] 0) ∨
        ∃ c : ℝ, F =ᵐ[CVol (n + 1)] fun ζ ↦ c * G ζ := by
  constructor
  · intro heq
    rcases (sphericalRieszPairing_nonneg hd0 hdQ hG).eq_or_lt with hGG0 | hGG_pos
    · exact Or.inr (Or.inl ((sphericalRieszPairing_eq_zero_iff hd0 hdQ hG).mp hGG0.symm))
    · set c := sphericalRieszPairing n d F G / sphericalRieszPairing n d G G
      refine Or.inr (Or.inr ⟨c, ?_⟩)
      have h0 : sphericalRieszPairing n d (fun ζ ↦ F ζ - c * G ζ) (fun ζ ↦ F ζ - c * G ζ) = 0 := by
        rw [sphericalRieszPairing_sub_smul_expand hd0 hdQ hF hG c,
          show sphericalRieszPairing n d F F - 2 * c * sphericalRieszPairing n d F G +
              c ^ 2 * sphericalRieszPairing n d G G =
              (sphericalRieszPairing n d F F * sphericalRieszPairing n d G G -
                sphericalRieszPairing n d F G ^ 2) / sphericalRieszPairing n d G G by
            dsimp [c]; field_simp [hGG_pos.ne']; ring, heq, sub_self, zero_div]
      filter_upwards [(sphericalRieszPairing_eq_zero_iff hd0 hdQ (hF.sub (hG.const_mul c))).mp h0]
        with ζ hζ; exact sub_eq_zero.mp hζ
  · rintro (hF0 | hG0 | ⟨c, hFcG⟩)
    · rw [sphericalRieszPairing_congr_ae hd0 hdQ hF hG hF0 .rfl,
        sphericalRieszPairing_congr_ae hd0 hdQ hF hF hF0 hF0]; simp [sphericalRieszPairing_def]
    · rw [sphericalRieszPairing_congr_ae hd0 hdQ hF hG .rfl hG0,
        sphericalRieszPairing_congr_ae hd0 hdQ hG hG hG0 hG0]; simp [sphericalRieszPairing_def]
    · rw [sphericalRieszPairing_congr_ae hd0 hdQ hF hG hFcG .rfl,
        sphericalRieszPairing_congr_ae hd0 hdQ hF hF hFcG hFcG,
        sphericalRieszPairing_smul_left c G G, sphericalRieszPairing_smul_left c G _,
        sphericalRieszPairing_symm hd0 hdQ hG (hG.const_mul c),
        sphericalRieszPairing_smul_left c G G]; ring

end PositiveDefiniteness

end PaperLib.SharpHLS
