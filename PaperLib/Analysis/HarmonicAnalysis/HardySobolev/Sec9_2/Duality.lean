/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.HarmonicAnalysis.HardySobolev.Sec9_2.Modulated
public import Mathlib.Analysis.InnerProductSpace.Dual

import Mathlib.MeasureTheory.Function.ContinuousMapDense
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Hardy–Sobolev Weights, Duality Pairing, and Riesz–Weight Isomorphism

This module develops the continuous bilinear duality pairing and Riesz–weight linear isometric
isomorphisms for weighted Hardy–Sobolev Hilbert spaces $W_{[a,b]}^s(G)$ and their dual spaces
$W_{[a,b]}^{-s}(G)$, both on general $\mathbb{R}_{>0}$-modulated locally compact abelian groups
$(G, |\cdot|_G, \tau)$ and on the positive half-line $(\mathbb{R}_{>0}, dt/t)$. All results are
proved under standard Lean axioms.

## Main definitions

* `PaperLib.HarmonicAnalysis.conjLpEquiv`: pointwise complex conjugation as a conjugate-linear
  isometric involution on `Lp ℂ 2 ν` for any measure space.
* `PaperLib.HarmonicAnalysis.hardySobolevPairing`: continuous $\mathbb{C}$-bilinear duality pairing
  $W_{[a,b]}^s(G) \toL[\mathbb{C}] W_{[a,b]}^{-s}(G) \toL[\mathbb{C}] \mathbb{C}$ given by
  $\int_G \phi(g)\psi(g)\,d\mu(g)$.
* `PaperLib.HarmonicAnalysis.hardySobolevWeightMulEquiv`: isometric multiplication equivalence
  $W_{[a,b]}^s(G) \simeqₗᵢ[\mathbb{C}] W_{[a,b]}^{-s}(G)$ sending $\phi \mapsto w_{[a,b],s}\phi$.
* `PaperLib.HarmonicAnalysis.hardySobolevDualEquiv`,
  `PaperLib.HarmonicAnalysis.hardySobolevDualInvEquiv`: canonical $\mathbb{C}$-linear isometric
  duality isomorphisms between $W_{[a,b]}^{-s}(G)$ and $\mathrm{StrongDual}\,\mathbb{C}\,
  W_{[a,b]}^s(G)$.
* `PaperLib.HardySobolevPosReal.hardySobolevWeight`,
  `PaperLib.HardySobolevPosReal.hardySobolevSmoothWeight`,
  `PaperLib.HardySobolevPosReal.hardySobolevDualWeight`: canonical max-type, smooth, and
  reciprocal Hardy–Sobolev weights on `(0, ∞)`.
* `PaperLib.HardySobolevPosReal.hardySobolevMeasure`,
  `PaperLib.HardySobolevPosReal.hardySobolevDualMeasure`,
  `PaperLib.HardySobolevPosReal.hardySobolevSmoothMeasure`,
  `PaperLib.HardySobolevPosReal.HardySobolevL2`, `PaperLib.HardySobolevPosReal.HardySobolevDualL2`,
  `PaperLib.HardySobolevPosReal.HardySobolevSmoothL2`: weighted multiplicative Haar measures
  and Hilbert spaces on `(0, ∞)`.
* `PaperLib.HardySobolevPosReal.hardySobolevWeightIsometry`,
  `PaperLib.HardySobolevPosReal.hardySobolevDualWeightIsometry`,
  `PaperLib.HardySobolevPosReal.hardySobolevWeightMulIsometry`,
  `PaperLib.MeasureTheory.lpStarEquiv`, `PaperLib.HardySobolevPosReal.hardySobolevPairing`,
  `PaperLib.HardySobolevPosReal.hardySobolevDualEquiv`: weight-removal isometries, bilinear
  pairing, and strong-dual isomorphism on `(0, ∞)`.

## Main results

* `PaperLib.HarmonicAnalysis.integrable_mul_of_hardySobolev`,
  `PaperLib.HarmonicAnalysis.norm_hardySobolevPairing_le`,
  `PaperLib.HarmonicAnalysis.opNorm_hardySobolevPairing_le_one`: integrability of paired elements
  and operator norm bound `≤ 1`.
* `PaperLib.HarmonicAnalysis.hardySobolevDualEquiv_apply`,
  `PaperLib.HarmonicAnalysis.hardySobolevDualInvEquiv_spec`,
  `PaperLib.HarmonicAnalysis.coeFn_hardySobolevDualInvEquiv_toDual`: pairing characterization and
  Riesz representative formula on modulated groups.
* `PaperLib.HardySobolevPosReal.hardySobolevWeight_le_smooth`,
  `PaperLib.HardySobolevPosReal.hardySobolevSmoothWeight_le_two_mul`,
  `PaperLib.HardySobolevPosReal.eLpNorm_hardySobolevMeasure_le_smooth`,
  `PaperLib.HardySobolevPosReal.eLpNorm_hardySobolevSmoothMeasure_le`: two-sided equivalence
  between max-type and smooth Hardy–Sobolev weights and $L^2$ seminorms on `(0, ∞)`.
* `PaperLib.HardySobolevPosReal.hardySobolevPairing_hardySobolevDualEquiv`,
  `PaperLib.HardySobolevPosReal.coeFn_hardySobolevDualEquiv_eq_weight_mul_conj`,
  `PaperLib.HardySobolevPosReal.eq_hardySobolevDualEquiv_of_pairing`: duality
  characterization and uniqueness on `(0, ∞)`.
* `PaperLib.HardySobolevPosReal.memLp_hardySobolevMeasure_of_hasCompactSupport`,
  `PaperLib.HardySobolevPosReal.memLp_hardySobolevDualMeasure_of_hasCompactSupport`,
  `PaperLib.HardySobolevPosReal.exists_hardySobolevPairing_eq_one`: compact-support inclusion
  and non-vacuity witnesses on `[1, e]`.

## References

* [R. Meyer, *On a representation of the idele class group related to primes and zeros of
  L-functions*][meyer2005] (2005), Duke Math. J. **127**, no. 3, 519–595,
  doi:10.1215/s0012-7094-04-12734-4.
* [G. B. Folland, *A Course in Abstract Harmonic Analysis*][folland2015] (2015), 2nd ed.,
  CRC Press, doi:10.1201/b19172.
* [H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential
  Equations*][brezis2010] (2010), Springer, doi:10.1007/978-0-387-70914-7.

## Tags

hardy-sobolev space, duality, modulated group, weighted L2 space, riesz representation
-/

public section

noncomputable section

namespace PaperLib

/-! ### Modulated-group Hardy–Sobolev duality -/

section HarmonicAnalysisPart

open MeasureTheory Set Topology Filter
open _root_.HarmonicAnalysis
open scoped NNReal ENNReal InnerProductSpace

namespace HarmonicAnalysis

section ConjLpEquiv

/-- Pointwise complex conjugation as a conjugate-linear isometric equivalence on `Lp ℂ 2 ν`. -/
@[expose]
def conjLpEquiv {α : Type*} [MeasurableSpace α] {ν : Measure α} :
    Lp ℂ 2 ν ≃ₗᵢ⋆[ℂ] Lp ℂ 2 ν where
  toFun f := Complex.conjCLE.toContinuousLinearMap.compLp f
  invFun f := Complex.conjCLE.toContinuousLinearMap.compLp f
  map_add' f g := by
    apply Lp.ext
    filter_upwards
      [ContinuousLinearMap.coeFn_compLp Complex.conjCLE.toContinuousLinearMap (f + g),
        Lp.coeFn_add f g,
        ContinuousLinearMap.coeFn_compLp Complex.conjCLE.toContinuousLinearMap f,
        ContinuousLinearMap.coeFn_compLp Complex.conjCLE.toContinuousLinearMap g,
        Lp.coeFn_add (Complex.conjCLE.toContinuousLinearMap.compLp f)
          (Complex.conjCLE.toContinuousLinearMap.compLp g)] with x h1 h2 h3 h4 h5
    rw [h1, h2, Pi.add_apply, h5, Pi.add_apply, h3, h4, map_add]
  map_smul' c f := by
    apply Lp.ext
    filter_upwards
      [ContinuousLinearMap.coeFn_compLp Complex.conjCLE.toContinuousLinearMap (c • f),
        Lp.coeFn_smul c f,
        ContinuousLinearMap.coeFn_compLp Complex.conjCLE.toContinuousLinearMap f,
        Lp.coeFn_smul ((starRingEnd ℂ) c)
          (Complex.conjCLE.toContinuousLinearMap.compLp f)] with x h1 h2 h3 h4
    rw [h1, h2, Pi.smul_apply, h4, Pi.smul_apply, h3]
    simp [smul_eq_mul]
  left_inv f := by
    apply Lp.ext
    filter_upwards [ContinuousLinearMap.coeFn_compLp Complex.conjCLE.toContinuousLinearMap
        (Complex.conjCLE.toContinuousLinearMap.compLp f),
      ContinuousLinearMap.coeFn_compLp Complex.conjCLE.toContinuousLinearMap f] with x h1 h2
    rw [h1, h2]; simp
  right_inv f := by
    apply Lp.ext
    filter_upwards [ContinuousLinearMap.coeFn_compLp Complex.conjCLE.toContinuousLinearMap
        (Complex.conjCLE.toContinuousLinearMap.compLp f),
      ContinuousLinearMap.coeFn_compLp Complex.conjCLE.toContinuousLinearMap f] with x h1 h2
    rw [h1, h2]; simp
  norm_map' f := by
    change ‖Complex.conjCLE.toContinuousLinearMap.compLp f‖ = ‖f‖
    rw [Lp.norm_def, Lp.norm_def,
      eLpNorm_congr_ae
        (ContinuousLinearMap.coeFn_compLp Complex.conjCLE.toContinuousLinearMap f)]
    congr 1
    exact eLpNorm_congr_norm_ae
      (Complex.conjCLE.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable f))
      (Lp.aestronglyMeasurable f) (ae_of_all _ fun _ ↦ by simp)

/-- Almost-everywhere evaluation of `conjLpEquiv`. -/
theorem coeFn_conjLpEquiv {α : Type*} [MeasurableSpace α] {ν : Measure α} (f : Lp ℂ 2 ν) :
    (conjLpEquiv f : α → ℂ) =ᵐ[ν] fun x ↦ star (f x) :=
  ContinuousLinearMap.coeFn_compLp Complex.conjCLE.toContinuousLinearMap f

/-- Involution property of `conjLpEquiv`. -/
@[simp, grind =]
theorem conjLpEquiv_conjLpEquiv {α : Type*} [MeasurableSpace α] {ν : Measure α}
    (f : Lp ℂ 2 ν) :
    conjLpEquiv (conjLpEquiv f) = f := by
  apply Lp.ext
  filter_upwards [coeFn_conjLpEquiv (conjLpEquiv f), coeFn_conjLpEquiv f] with x h1 h2
  rw [h1, h2, star_star]

end ConjLpEquiv

section Duality

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G]
  (M : ModulatedGroup G) (μ : Measure G)

/-- Pointwise product of $\phi \in W_{[a,b]}^s(G)$ and $\psi \in W_{[a,b]}^{-s}(G)$ equals the
pointwise product of their unweighted $L^2(G, \mu)$ images under `hardySobolevWeightEquiv` and
`hardySobolevDualWeightEquiv` almost everywhere. -/
theorem ae_mul_eq_weightEquiv_mul {a b s : ℝ}
    (φ : HardySobolevSpace M μ a b s) (ψ : HardySobolevDualSpace M μ a b s) :
    (fun g : G ↦ (φ : G → ℂ) g * (ψ : G → ℂ) g) =ᵐ[μ]
      fun g : G ↦
        (hardySobolevWeightEquiv M μ a b s φ : G → ℂ) g *
          (hardySobolevDualWeightEquiv M μ a b s ψ : G → ℂ) g := by
  filter_upwards [coeFn_hardySobolevWeightEquiv M μ a b s φ,
    coeFn_hardySobolevDualWeightEquiv M μ a b s ψ] with g hφ hψ
  rw [hφ, hψ, Complex.real_smul, Complex.real_smul, hardySobolevInvWeight_def, Real.sqrt_inv]
  have hwpos : 0 < Real.sqrt (hardySobolevWeight M a b s g) :=
    Real.sqrt_pos.mpr (hardySobolevWeight_pos M a b s g)
  have hne : ((Real.sqrt (hardySobolevWeight M a b s g) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hwpos.ne'
  rw [Complex.ofReal_inv]
  calc (φ : G → ℂ) g * (ψ : G → ℂ) g
      = (((Real.sqrt (hardySobolevWeight M a b s g) : ℝ) : ℂ) *
          ((Real.sqrt (hardySobolevWeight M a b s g) : ℝ) : ℂ)⁻¹) *
          ((φ : G → ℂ) g * (ψ : G → ℂ) g) := by
        rw [mul_inv_cancel₀ hne, one_mul]
    _ = (((Real.sqrt (hardySobolevWeight M a b s g) : ℝ) : ℂ) * (φ : G → ℂ) g) *
          (((Real.sqrt (hardySobolevWeight M a b s g) : ℝ) : ℂ)⁻¹ * (ψ : G → ℂ) g) := by ring

/-- Integrability of the Hardy–Sobolev duality product: for $\phi \in W_{[a,b]}^s(G)$ and
$\psi \in W_{[a,b]}^{-s}(G)$, $g \mapsto \phi(g)\psi(g)$ is $\mu$-integrable. -/
theorem integrable_mul_of_hardySobolev {a b s : ℝ}
    (φ : HardySobolevSpace M μ a b s) (ψ : HardySobolevDualSpace M μ a b s) :
    Integrable (fun g : G ↦ (φ : G → ℂ) g * (ψ : G → ℂ) g) μ := by
  have hint : Integrable (fun g : G ↦
      (hardySobolevWeightEquiv M μ a b s φ : G → ℂ) g *
        (hardySobolevDualWeightEquiv M μ a b s ψ : G → ℂ) g) μ :=
    (Lp.memLp (hardySobolevWeightEquiv M μ a b s φ)).integrable_mul
      (Lp.memLp (hardySobolevDualWeightEquiv M μ a b s ψ))
  exact hint.congr (ae_mul_eq_weightEquiv_mul M μ φ ψ).symm

/-- Integral identity identifying $\int_G \phi(g)\psi(g)\,d\mu(g)$ with the Hilbert inner product
$\langle \overline{w^{-1/2}\psi},\, w^{1/2}\phi \rangle_{L^2(\mu)}$. -/
theorem integral_mul_hardySobolev_eq_inner {a b s : ℝ}
    (φ : HardySobolevSpace M μ a b s) (ψ : HardySobolevDualSpace M μ a b s) :
    (∫ g : G, (φ : G → ℂ) g * (ψ : G → ℂ) g ∂μ) =
      ⟪Complex.conjCLE.toContinuousLinearMap.compLp
          (hardySobolevDualWeightEquiv M μ a b s ψ),
        hardySobolevWeightEquiv M μ a b s φ⟫_ℂ := by
  rw [integral_congr_ae (ae_mul_eq_weightEquiv_mul M μ φ ψ), L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [ContinuousLinearMap.coeFn_compLp
    Complex.conjCLE.toContinuousLinearMap
    (hardySobolevDualWeightEquiv M μ a b s ψ)] with g hg
  simp [RCLike.inner_apply, hg, mul_comm]

/-- Cauchy–Schwarz bound for the Hardy–Sobolev duality integral:
$\left|\int_G \phi(g)\psi(g)\,d\mu(g)\right| \le \|\phi\|_{[a,b],s}\,\|\psi\|_{[a,b],-s}$. -/
theorem norm_integral_mul_hardySobolev_le {a b s : ℝ}
    (φ : HardySobolevSpace M μ a b s) (ψ : HardySobolevDualSpace M μ a b s) :
    ‖∫ g : G, (φ : G → ℂ) g * (ψ : G → ℂ) g ∂μ‖ ≤ ‖φ‖ * ‖ψ‖ := by
  rw [integral_mul_hardySobolev_eq_inner M μ φ ψ]
  refine (norm_inner_le_norm _ _).trans ?_
  have h1 : ‖Complex.conjCLE.toContinuousLinearMap.compLp
      (hardySobolevDualWeightEquiv M μ a b s ψ)‖ ≤ ‖ψ‖ := by
    have hnorm : ‖hardySobolevDualWeightEquiv M μ a b s ψ‖ = ‖ψ‖ :=
      (hardySobolevDualWeightEquiv M μ a b s).norm_map ψ
    rw [← hnorm, Lp.norm_def, Lp.norm_def]
    refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top _) ?_
    rw [eLpNorm_congr_ae (ContinuousLinearMap.coeFn_compLp _ _)]
    exact eLpNorm_mono
      (Complex.conjCLE.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _))
      fun _ ↦ by simp
  have h2 : ‖hardySobolevWeightEquiv M μ a b s φ‖ = ‖φ‖ :=
    (hardySobolevWeightEquiv M μ a b s).norm_map φ
  rw [h2, mul_comm]
  exact mul_le_mul_of_nonneg_left h1 (norm_nonneg φ)

/-- The Hardy–Sobolev duality pairing: the continuous $\mathbb{C}$-bilinear pairing
$$\langle \cdot, \cdot \rangle_{[a,b],s} : W_{[a,b]}^s(G) \times W_{[a,b]}^{-s}(G) \to \mathbb{C},
  \qquad \langle \phi, \psi \rangle_{[a,b],s} = \int_G \phi(g)\,\psi(g)\,d\mu(g).$$ -/
def hardySobolevPairing (a b s : ℝ) :
    HardySobolevSpace M μ a b s →L[ℂ] HardySobolevDualSpace M μ a b s →L[ℂ] ℂ :=
  LinearMap.mkContinuous₂
    { toFun := fun φ ↦
        { toFun := fun ψ ↦ ∫ g : G, (φ : G → ℂ) g * (ψ : G → ℂ) g ∂μ
          map_add' := fun ψ₁ ψ₂ ↦ by
            have h1 := integrable_mul_of_hardySobolev M μ φ ψ₁
            have h2 := integrable_mul_of_hardySobolev M μ φ ψ₂
            rw [← integral_add h1 h2]
            refine integral_congr_ae ?_
            filter_upwards [(ae_hardySobolevDualMeasure_iff M μ).mp (Lp.coeFn_add ψ₁ ψ₂)] with
              g hg
            rw [hg, Pi.add_apply, mul_add]
          map_smul' := fun c ψ ↦ by
            simp only [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
            refine integral_congr_ae ?_
            filter_upwards [(ae_hardySobolevDualMeasure_iff M μ).mp (Lp.coeFn_smul c ψ)] with
              g hg
            rw [hg, Pi.smul_apply, smul_eq_mul, mul_left_comm] }
      map_add' := fun φ₁ φ₂ ↦ by
        ext ψ
        have h1 := integrable_mul_of_hardySobolev M μ φ₁ ψ
        have h2 := integrable_mul_of_hardySobolev M μ φ₂ ψ
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
        rw [← integral_add h1 h2]
        refine integral_congr_ae ?_
        filter_upwards [(ae_hardySobolevMeasure_iff M μ).mp (Lp.coeFn_add φ₁ φ₂)] with g hg
        rw [hg, Pi.add_apply, add_mul]
      map_smul' := fun c φ ↦ by
        ext ψ
        simp only [LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply, LinearMap.smul_apply,
          smul_eq_mul, ← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [(ae_hardySobolevMeasure_iff M μ).mp (Lp.coeFn_smul c φ)] with g hg
        rw [hg, Pi.smul_apply, smul_eq_mul, mul_assoc] }
    1 (fun φ ψ ↦ by simpa [one_mul] using norm_integral_mul_hardySobolev_le M μ φ ψ)

/-- Evaluation formula for `hardySobolevPairing`. -/
theorem hardySobolevPairing_apply (a b s : ℝ)
    (φ : HardySobolevSpace M μ a b s) (ψ : HardySobolevDualSpace M μ a b s) :
    hardySobolevPairing M μ a b s φ ψ = ∫ g : G, (φ : G → ℂ) g * (ψ : G → ℂ) g ∂μ :=
  LinearMap.mkContinuous₂_apply _ _ φ ψ

/-- Norm bound for `hardySobolevPairing`: `‖⟨φ, ψ⟩‖ ≤ ‖φ‖ * ‖ψ‖`. -/
theorem norm_hardySobolevPairing_le (a b s : ℝ)
    (φ : HardySobolevSpace M μ a b s) (ψ : HardySobolevDualSpace M μ a b s) :
    ‖hardySobolevPairing M μ a b s φ ψ‖ ≤ ‖φ‖ * ‖ψ‖ := by
  rw [hardySobolevPairing_apply]
  exact norm_integral_mul_hardySobolev_le M μ φ ψ

/-- The operator norm of `hardySobolevPairing` is at most $1$. -/
theorem opNorm_hardySobolevPairing_le_one (a b s : ℝ) :
    ‖hardySobolevPairing M μ a b s‖ ≤ 1 :=
  LinearMap.mkContinuous₂_norm_le _ zero_le_one _

/-- Explicit weight-multiplication isometric equivalence
$W_{[a,b]}^s(G) \simeqₗᵢ[\mathbb{C}] W_{[a,b]}^{-s}(G)$ sending
$\phi \mapsto w_{[a,b],s} \cdot \phi$ (with inverse $\psi \mapsto w_{[a,b],s}^{-1} \cdot \psi$). -/
@[expose]
def hardySobolevWeightMulEquiv (a b s : ℝ) :
    HardySobolevSpace M μ a b s ≃ₗᵢ[ℂ] HardySobolevDualSpace M μ a b s :=
  (hardySobolevWeightEquiv M μ a b s).trans (hardySobolevDualWeightEquiv M μ a b s).symm

/-- Almost-everywhere evaluation of `hardySobolevWeightMulEquiv`: multiplication by
$w_{[a,b],s}(g)$. -/
theorem coeFn_hardySobolevWeightMulEquiv (a b s : ℝ) (φ : HardySobolevSpace M μ a b s) :
    (hardySobolevWeightMulEquiv M μ a b s φ : G → ℂ) =ᵐ[μ]
      fun g : G ↦ (hardySobolevWeight M a b s g : ℂ) * (φ : G → ℂ) g := by
  have h1 : ((hardySobolevDualWeightEquiv M μ a b s).symm
      (hardySobolevWeightEquiv M μ a b s φ) : G → ℂ) =ᵐ[μ]
      fun g : G ↦ (Real.sqrt (hardySobolevInvWeight M a b s g))⁻¹ •
        (hardySobolevWeightEquiv M μ a b s φ : G → ℂ) g :=
    TauCeti.coeFn_weightL2Isometry_symm ℂ μ (hardySobolevInvWeight M a b s)
      (ae_of_all _ (hardySobolevInvWeight_pos M a b s))
      (measurable_hardySobolevInvWeight M a b s).aemeasurable
      (hardySobolevWeightEquiv M μ a b s φ)
  have h2 := coeFn_hardySobolevWeightEquiv M μ a b s φ
  filter_upwards [h1, h2] with g hg1 hg2
  change ((hardySobolevDualWeightEquiv M μ a b s).symm
    (hardySobolevWeightEquiv M μ a b s φ) : G → ℂ) g = _
  rw [hg1, hg2, hardySobolevInvWeight_def, Real.sqrt_inv, inv_inv, smul_smul,
    Real.mul_self_sqrt (hardySobolevWeight_nonneg M a b s g), Complex.real_smul]

/-- Almost-everywhere evaluation of `(hardySobolevWeightMulEquiv).symm`: multiplication by
$w_{[a,b],s}(g)^{-1}$. -/
theorem coeFn_hardySobolevWeightMulEquiv_symm (a b s : ℝ) (ψ : HardySobolevDualSpace M μ a b s) :
    ((hardySobolevWeightMulEquiv M μ a b s).symm ψ : G → ℂ) =ᵐ[μ]
      fun g : G ↦ (hardySobolevInvWeight M a b s g : ℂ) * (ψ : G → ℂ) g := by
  have h1 : ((hardySobolevWeightEquiv M μ a b s).symm
      (hardySobolevDualWeightEquiv M μ a b s ψ) : G → ℂ) =ᵐ[μ]
      fun g : G ↦ (Real.sqrt (hardySobolevWeight M a b s g))⁻¹ •
        (hardySobolevDualWeightEquiv M μ a b s ψ : G → ℂ) g :=
    TauCeti.coeFn_weightL2Isometry_symm ℂ μ (hardySobolevWeight M a b s)
      (ae_of_all _ (hardySobolevWeight_pos M a b s))
      (measurable_hardySobolevWeight M a b s).aemeasurable
      (hardySobolevDualWeightEquiv M μ a b s ψ)
  have h2 := coeFn_hardySobolevDualWeightEquiv M μ a b s ψ
  filter_upwards [h1, h2] with g hg1 hg2
  change ((hardySobolevWeightEquiv M μ a b s).symm
    (hardySobolevDualWeightEquiv M μ a b s ψ) : G → ℂ) g = _
  rw [hg1, hg2, smul_smul, hardySobolevInvWeight_def, Real.sqrt_inv,
    ← mul_inv, Real.mul_self_sqrt (hardySobolevWeight_nonneg M a b s g), Complex.real_smul]

/-- Hardy–Sobolev duality isomorphism: the bilinear pairing
$\langle \phi, \psi \rangle_{[a,b],s} = \int_G \phi(g)\psi(g)\,d\mu(g)$ induces a
$\mathbb{C}$-linear isometric isomorphism
$$W_{[a,b]}^{-s}(G) \simeqₗᵢ[\mathbb{C}] \mathrm{StrongDual}\,\mathbb{C}\,W_{[a,b]}^s(G).$$ -/
def hardySobolevDualEquiv (a b s : ℝ) :
    HardySobolevDualSpace M μ a b s ≃ₗᵢ[ℂ] StrongDual ℂ (HardySobolevSpace M μ a b s) :=
  let e1 : HardySobolevDualSpace M μ a b s ≃ₗᵢ⋆[ℂ] HardySobolevSpace M μ a b s :=
    (hardySobolevWeightMulEquiv M μ a b s).symm.trans conjLpEquiv
  let e2 : HardySobolevSpace M μ a b s ≃ₗᵢ⋆[ℂ] StrongDual ℂ (HardySobolevSpace M μ a b s) :=
    InnerProductSpace.toDual ℂ (HardySobolevSpace M μ a b s)
  e1.trans e2

/-- The duality isomorphism `hardySobolevDualEquiv` acts by the integral pairing
$\phi \mapsto \int_G \phi(g)\,\psi(g)\,d\mu(g)$. -/
@[simp]
theorem hardySobolevDualEquiv_apply (a b s : ℝ)
    (ψ : HardySobolevDualSpace M μ a b s) (φ : HardySobolevSpace M μ a b s) :
    hardySobolevDualEquiv M μ a b s ψ φ = hardySobolevPairing M μ a b s φ ψ := by
  change ⟪conjLpEquiv ((hardySobolevWeightMulEquiv M μ a b s).symm ψ), φ⟫_ℂ =
    hardySobolevPairing M μ a b s φ ψ
  rw [hardySobolevPairing_apply, L2.inner_def]
  have hwd : (∫ g : G, ⟪(conjLpEquiv ((hardySobolevWeightMulEquiv M μ a b s).symm ψ) : G → ℂ) g,
      (φ : G → ℂ) g⟫_ℂ ∂hardySobolevMeasure M μ a b s) =
      ∫ g : G, ENNReal.toReal (ENNReal.ofReal (hardySobolevWeight M a b s g)) •
        ⟪(conjLpEquiv ((hardySobolevWeightMulEquiv M μ a b s).symm ψ) : G → ℂ) g,
          (φ : G → ℂ) g⟫_ℂ ∂μ :=
    integral_withDensity_eq_integral_toReal_smul
      (measurable_hardySobolevWeight M a b s).ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top) _
  rw [hwd]
  refine integral_congr_ae ?_
  have hconj := (ae_hardySobolevMeasure_iff M μ).mp
    (coeFn_conjLpEquiv ((hardySobolevWeightMulEquiv M μ a b s).symm ψ))
  have hmul := coeFn_hardySobolevWeightMulEquiv_symm M μ a b s ψ
  filter_upwards [hconj, hmul] with g hgc hgm
  rw [ENNReal.toReal_ofReal (hardySobolevWeight_nonneg M a b s g), hgc, hgm,
    RCLike.inner_apply, Complex.real_smul, starRingEnd_apply, star_star]
  calc ((hardySobolevWeight M a b s g : ℝ) : ℂ) *
        ((φ : G → ℂ) g * (((hardySobolevInvWeight M a b s g : ℝ) : ℂ) * (ψ : G → ℂ) g))
      = (((hardySobolevWeight M a b s g * hardySobolevInvWeight M a b s g : ℝ) : ℂ)) *
          ((φ : G → ℂ) g * (ψ : G → ℂ) g) := by push_cast; ring
    _ = (φ : G → ℂ) g * (ψ : G → ℂ) g := by
        rw [hardySobolevWeight_mul_invWeight M a b s g, Complex.ofReal_one, one_mul]

/-- Inverse Hardy–Sobolev duality isomorphism
$T_{[a,b],s} : (W_{[a,b]}^s(G))'_\beta \simeqₗᵢ[\mathbb{C}] W_{[a,b]}^{-s}(G)$. -/
@[expose]
def hardySobolevDualInvEquiv (a b s : ℝ) :
    StrongDual ℂ (HardySobolevSpace M μ a b s) ≃ₗᵢ[ℂ] HardySobolevDualSpace M μ a b s :=
  (hardySobolevDualEquiv M μ a b s).symm

/-- Defining pairing characterization of $T_{[a,b],s}$: for every continuous functional
$T \in (W_{[a,b]}^s(G))'_\beta$ and every $\phi \in W_{[a,b]}^s(G)$,
$$T(\phi) = \int_G \phi(g)\,(T_{[a,b],s}(T))(g)\,d\mu(g).$$ -/
theorem hardySobolevDualInvEquiv_spec (a b s : ℝ)
    (T : StrongDual ℂ (HardySobolevSpace M μ a b s)) (φ : HardySobolevSpace M μ a b s) :
    hardySobolevPairing M μ a b s φ (hardySobolevDualInvEquiv M μ a b s T) = T φ := by
  rw [← hardySobolevDualEquiv_apply]
  change (hardySobolevDualEquiv M μ a b s ((hardySobolevDualEquiv M μ a b s).symm T)) φ = T φ
  rw [(hardySobolevDualEquiv M μ a b s).apply_symm_apply]

/-- Explicit representation of $T_{[a,b],s}$ on a Riesz functional
$T = \langle h, \cdot \rangle_{W^s}$: $T_{[a,b],s}(T)(g) = w_{[a,b],s}(g)\,\overline{h(g)}$
almost everywhere. -/
theorem coeFn_hardySobolevDualInvEquiv_toDual (a b s : ℝ)
    (h : HardySobolevSpace M μ a b s) :
    (hardySobolevDualInvEquiv M μ a b s
        (InnerProductSpace.toDual ℂ (HardySobolevSpace M μ a b s) h) : G → ℂ) =ᵐ[μ]
      fun g : G ↦ (hardySobolevWeight M a b s g : ℂ) * star ((h : G → ℂ) g) := by
  have heq : hardySobolevDualInvEquiv M μ a b s
      (InnerProductSpace.toDual ℂ (HardySobolevSpace M μ a b s) h) =
      hardySobolevWeightMulEquiv M μ a b s (conjLpEquiv h) := by
    apply (hardySobolevDualEquiv M μ a b s).injective
    ext φ
    rw [hardySobolevDualEquiv_apply, hardySobolevDualInvEquiv_spec,
      hardySobolevDualEquiv_apply, hardySobolevPairing_apply,
      InnerProductSpace.toDual_apply_apply, L2.inner_def]
    have hwd : (∫ g : G, ⟪(h : G → ℂ) g, (φ : G → ℂ) g⟫_ℂ ∂hardySobolevMeasure M μ a b s) =
        ∫ g : G, ENNReal.toReal (ENNReal.ofReal (hardySobolevWeight M a b s g)) •
          ⟪(h : G → ℂ) g, (φ : G → ℂ) g⟫_ℂ ∂μ :=
      integral_withDensity_eq_integral_toReal_smul
        (measurable_hardySobolevWeight M a b s).ennreal_ofReal
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top) _
    rw [hwd]
    refine integral_congr_ae ?_
    have hmul := coeFn_hardySobolevWeightMulEquiv M μ a b s (conjLpEquiv h)
    have hconj := (ae_hardySobolevMeasure_iff M μ).mp (coeFn_conjLpEquiv h)
    filter_upwards [hmul, hconj] with g hgm hgc
    rw [ENNReal.toReal_ofReal (hardySobolevWeight_nonneg M a b s g), hgm, hgc,
      RCLike.inner_apply, Complex.real_smul, starRingEnd_apply]
    ring
  rw [heq]
  have hmul := coeFn_hardySobolevWeightMulEquiv M μ a b s (conjLpEquiv h)
  have hconj := (ae_hardySobolevMeasure_iff M μ).mp (coeFn_conjLpEquiv h)
  filter_upwards [hmul, hconj] with g hgm hgc
  rw [hgm, hgc]

end Duality

end HarmonicAnalysis

end HarmonicAnalysisPart

/-! ### Complex conjugation on `Lp ℂ 2 μ` -/

section MeasureTheoryPart

open _root_.MeasureTheory

namespace MeasureTheory

/-- The complex-conjugation involutive conjugate-linear isometry on `Lp ℂ 2 μ`. -/
abbrev lpStarEquiv {α : Type*} [MeasurableSpace α] (μ : Measure α) :
    Lp ℂ 2 μ ≃ₗᵢ⋆[ℂ] Lp ℂ 2 μ :=
  PaperLib.HarmonicAnalysis.conjLpEquiv (ν := μ)

/-- Almost-everywhere evaluation of `lpStarEquiv μ f`. -/
theorem coeFn_lpStarEquiv {α : Type*} [MeasurableSpace α] (μ : Measure α) (f : Lp ℂ 2 μ) :
    (lpStarEquiv μ f : α → ℂ) =ᵐ[μ] fun x ↦ starRingEnd ℂ (f x) :=
  (PaperLib.HarmonicAnalysis.coeFn_conjLpEquiv f).mono fun _ hx ↦ by
    rw [Complex.star_def] at hx
    exact hx

/-- Involution property of `lpStarEquiv`. -/
@[grind =]
theorem lpStarEquiv_lpStarEquiv {α : Type*} [MeasurableSpace α] (μ : Measure α) (f : Lp ℂ 2 μ) :
    lpStarEquiv μ (lpStarEquiv μ f) = f :=
  PaperLib.HarmonicAnalysis.conjLpEquiv_conjLpEquiv f

end MeasureTheory

end MeasureTheoryPart

/-! ### One-dimensional `(ℝ, TauCeti.multHaar)` Hardy–Sobolev duality -/

section HardySobolevPosRealPart

open Filter _root_.MeasureTheory Set Real Topology
open PaperLib.MeasureTheory
open scoped ENNReal InnerProductSpace

namespace HardySobolevPosReal

/-! #### Hardy–Sobolev weights on `(0, ∞)` -/

section Weights

/-- The canonical Hardy–Sobolev weight on `(0, ∞)` for interval `[a, b]` and Sobolev index `s`:
`w_{[a,b], s}(t) = max (t ^ (2 * a)) (t ^ (2 * b)) * (1 + (Real.log t) ^ 2) ^ (s / 2)`. -/
def hardySobolevWeight (a b s t : ℝ) : ℝ :=
  max (t ^ (2 * a)) (t ^ (2 * b)) * (1 + (Real.log t) ^ 2) ^ (s / 2)

/-- The equivalent smooth Hardy–Sobolev weight on `(0, ∞)` for interval `[a, b]` and Sobolev
index `s`: `(t ^ (2 * a) + t ^ (2 * b)) * (1 + (Real.log t) ^ 2) ^ (s / 2)`. -/
def hardySobolevSmoothWeight (a b s t : ℝ) : ℝ :=
  (t ^ (2 * a) + t ^ (2 * b)) * (1 + (Real.log t) ^ 2) ^ (s / 2)

/-- The reciprocal dual Hardy–Sobolev weight `w_{[a,b], s}(t)⁻¹` appearing in the dual space
`W_{[a,b]}^{-s}(ℝ_{>0})`. -/
def hardySobolevDualWeight (a b s t : ℝ) : ℝ :=
  (hardySobolevWeight a b s t)⁻¹

/-- Definitional unfolding of `hardySobolevWeight`. -/
theorem hardySobolevWeight_def (a b s t : ℝ) :
    hardySobolevWeight a b s t =
      max (t ^ (2 * a)) (t ^ (2 * b)) * (1 + (Real.log t) ^ 2) ^ (s / 2) := by rfl

/-- Definitional unfolding of `hardySobolevSmoothWeight`. -/
theorem hardySobolevSmoothWeight_def (a b s t : ℝ) :
    hardySobolevSmoothWeight a b s t =
      (t ^ (2 * a) + t ^ (2 * b)) * (1 + (Real.log t) ^ 2) ^ (s / 2) := by rfl

/-- Definitional unfolding of `hardySobolevDualWeight`. -/
theorem hardySobolevDualWeight_def (a b s t : ℝ) :
    hardySobolevDualWeight a b s t = (hardySobolevWeight a b s t)⁻¹ := by rfl

/-- On `(0, ∞)`, `hardySobolevWeight a b s t` is strictly positive. -/
theorem hardySobolevWeight_pos (a b s : ℝ) {t : ℝ} (ht : 0 < t) :
    0 < hardySobolevWeight a b s t := by
  rw [hardySobolevWeight_def]
  have h1 : 0 < max (t ^ (2 * a)) (t ^ (2 * b)) :=
    lt_max_of_lt_left (Real.rpow_pos_of_pos ht (2 * a))
  have h2 : 0 < (1 + (Real.log t) ^ 2) ^ (s / 2) :=
    Real.rpow_pos_of_pos (by positivity) (s / 2)
  exact mul_pos h1 h2

/-- On `(0, ∞)`, `hardySobolevSmoothWeight a b s t` is strictly positive. -/
theorem hardySobolevSmoothWeight_pos (a b s : ℝ) {t : ℝ} (ht : 0 < t) :
    0 < hardySobolevSmoothWeight a b s t := by
  rw [hardySobolevSmoothWeight_def]
  have h1 : 0 < t ^ (2 * a) + t ^ (2 * b) :=
    add_pos (Real.rpow_pos_of_pos ht (2 * a)) (Real.rpow_pos_of_pos ht (2 * b))
  have h2 : 0 < (1 + (Real.log t) ^ 2) ^ (s / 2) :=
    Real.rpow_pos_of_pos (by positivity) (s / 2)
  exact mul_pos h1 h2

/-- On `(0, ∞)`, `hardySobolevDualWeight a b s t` is strictly positive. -/
theorem hardySobolevDualWeight_pos (a b s : ℝ) {t : ℝ} (ht : 0 < t) :
    0 < hardySobolevDualWeight a b s t :=
  inv_pos.mpr (hardySobolevWeight_pos a b s ht)

/-- On `(0, ∞)`, `hardySobolevWeight` is symmetric in the interval endpoints `a` and `b`. -/
theorem hardySobolevWeight_comm (a b s t : ℝ) :
    hardySobolevWeight a b s t = hardySobolevWeight b a s t := by
  simp only [hardySobolevWeight_def, max_comm]

/-- For a singleton interval `I = {b}`,
`hardySobolevWeight b b s t = t^{2b} (1 + (log t)^2)^{s/2}`. -/
@[simp, grind =]
theorem hardySobolevWeight_diag (b s t : ℝ) :
    hardySobolevWeight b b s t = t ^ (2 * b) * (1 + (Real.log t) ^ 2) ^ (s / 2) := by
  simp [hardySobolevWeight_def]

/-- Reciprocal cancellation `w_{[a, b], s}(t) * w_{[a, b], s}(t)⁻¹ = 1` on `(0, ∞)`. -/
@[simp, grind =]
theorem hardySobolevWeight_mul_dualWeight (a b s : ℝ) {t : ℝ} (ht : 0 < t) :
    hardySobolevWeight a b s t * hardySobolevDualWeight a b s t = 1 :=
  mul_inv_cancel₀ (hardySobolevWeight_pos a b s ht).ne'

/-- Left-inverse identity for `hardySobolevDualWeight` and `hardySobolevWeight` on `(0, ∞)`. -/
@[simp, grind =]
theorem hardySobolevDualWeight_mul_weight (a b s : ℝ) {t : ℝ} (ht : 0 < t) :
    hardySobolevDualWeight a b s t * hardySobolevWeight a b s t = 1 :=
  inv_mul_cancel₀ (hardySobolevWeight_pos a b s ht).ne'

/-- For a singleton interval `I = {b}`, the dual weight is `hardySobolevWeight (-b) (-b) (-s)`
on `(0, ∞)`. -/
theorem hardySobolevDualWeight_diag (b s : ℝ) {t : ℝ} (ht : 0 < t) :
    hardySobolevDualWeight b b s t = hardySobolevWeight (-b) (-b) (-s) t := by
  rw [hardySobolevDualWeight_def, hardySobolevWeight_diag, hardySobolevWeight_diag, mul_inv,
    ← Real.rpow_neg ht.le, ← Real.rpow_neg (by positivity : (0 : ℝ) ≤ 1 + (Real.log t) ^ 2)]
  ring_nf

/-- Lower comparison between the canonical max weight and the smooth weight on `(0, ∞)`:
`w_{[a, b], s}(t) ≤ w^{\mathrm{sm}}_{[a, b], s}(t)`. -/
theorem hardySobolevWeight_le_smooth (a b s : ℝ) {t : ℝ} (ht : 0 < t) :
    hardySobolevWeight a b s t ≤ hardySobolevSmoothWeight a b s t := by
  rw [hardySobolevWeight_def, hardySobolevSmoothWeight_def]
  have ha : 0 ≤ t ^ (2 * a) := (Real.rpow_pos_of_pos ht _).le
  have hb : 0 ≤ t ^ (2 * b) := (Real.rpow_pos_of_pos ht _).le
  have hlog : 0 ≤ (1 + (Real.log t) ^ 2) ^ (s / 2) := (Real.rpow_pos_of_pos (by positivity) _).le
  exact mul_le_mul_of_nonneg_right
    (max_le (le_add_of_nonneg_right hb) (le_add_of_nonneg_left ha)) hlog

/-- Upper comparison between the smooth weight and twice the canonical max weight on `(0, ∞)`:
`w^{\mathrm{sm}}_{[a, b], s}(t) ≤ 2 * w_{[a, b], s}(t)`. -/
theorem hardySobolevSmoothWeight_le_two_mul (a b s : ℝ) {t : ℝ} :
    hardySobolevSmoothWeight a b s t ≤ 2 * hardySobolevWeight a b s t := by
  rw [hardySobolevWeight_def, hardySobolevSmoothWeight_def, ← mul_assoc]
  have hlog : 0 ≤ (1 + (Real.log t) ^ 2) ^ (s / 2) := (Real.rpow_pos_of_pos (by positivity) _).le
  have hsum : t ^ (2 * a) + t ^ (2 * b) ≤ 2 * max (t ^ (2 * a)) (t ^ (2 * b)) := by
    linarith [le_max_left (t ^ (2 * a)) (t ^ (2 * b)), le_max_right (t ^ (2 * a)) (t ^ (2 * b))]
  exact mul_le_mul_of_nonneg_right hsum hlog

/-- Measurability of `hardySobolevWeight a b s` on `ℝ`. -/
theorem measurable_hardySobolevWeight (a b s : ℝ) :
    Measurable (hardySobolevWeight a b s) := by
  unfold hardySobolevWeight
  exact ((measurable_id.pow_const (2 * a)).max (measurable_id.pow_const (2 * b))).mul
    ((measurable_const.add (Real.measurable_log.pow_const 2)).pow_const (s / 2))

/-- Measurability of `hardySobolevSmoothWeight a b s` on `ℝ`. -/
theorem measurable_hardySobolevSmoothWeight (a b s : ℝ) :
    Measurable (hardySobolevSmoothWeight a b s) := by
  unfold hardySobolevSmoothWeight
  exact ((measurable_id.pow_const (2 * a)).add (measurable_id.pow_const (2 * b))).mul
    ((measurable_const.add (Real.measurable_log.pow_const 2)).pow_const (s / 2))

/-- Measurability of `hardySobolevDualWeight a b s` on `ℝ`. -/
theorem measurable_hardySobolevDualWeight (a b s : ℝ) :
    Measurable (hardySobolevDualWeight a b s) :=
  (measurable_hardySobolevWeight a b s).inv

/-- Continuity of `hardySobolevWeight a b s` on the open positive half-line `(0, ∞)`. -/
theorem continuousOn_hardySobolevWeight (a b s : ℝ) :
    ContinuousOn (hardySobolevWeight a b s) (Ioi (0 : ℝ)) := by
  intro t (ht : 0 < t)
  have hpow1 : ContinuousAt (fun x : ℝ ↦ x ^ (2 * a)) t :=
    Real.continuousAt_rpow_const t (2 * a) (Or.inl ht.ne')
  have hpow2 : ContinuousAt (fun x : ℝ ↦ x ^ (2 * b)) t :=
    Real.continuousAt_rpow_const t (2 * b) (Or.inl ht.ne')
  have hlog : ContinuousAt (fun x : ℝ ↦ 1 + (Real.log x) ^ 2) t :=
    continuousAt_const.add ((Real.continuousAt_log ht.ne').pow 2)
  have hlogpow : ContinuousAt (fun x : ℝ ↦ (1 + (Real.log x) ^ 2) ^ (s / 2)) t :=
    ContinuousAt.rpow_const hlog (Or.inl (by positivity))
  have hcont : ContinuousAt (hardySobolevWeight a b s) t :=
    (hpow1.max hpow2).mul hlogpow
  exact hcont.continuousWithinAt

/-- Continuity of `hardySobolevDualWeight a b s` on the open positive half-line `(0, ∞)`. -/
theorem continuousOn_hardySobolevDualWeight (a b s : ℝ) :
    ContinuousOn (hardySobolevDualWeight a b s) (Ioi (0 : ℝ)) :=
  (continuousOn_hardySobolevWeight a b s).inv₀ fun _ ht ↦
    (hardySobolevWeight_pos a b s ht).ne'

/-- `multHaar`-almost everywhere strict positivity of `hardySobolevWeight a b s`. -/
theorem ae_pos_hardySobolevWeight (a b s : ℝ) :
    ∀ᵐ t ∂TauCeti.multHaar, 0 < hardySobolevWeight a b s t :=
  TauCeti.ae_pos_multHaar.mono fun _ ht ↦ hardySobolevWeight_pos a b s ht

/-- `multHaar`-almost everywhere strict positivity of `hardySobolevDualWeight a b s`. -/
theorem ae_pos_hardySobolevDualWeight (a b s : ℝ) :
    ∀ᵐ t ∂TauCeti.multHaar, 0 < hardySobolevDualWeight a b s t :=
  TauCeti.ae_pos_multHaar.mono fun _ ht ↦ hardySobolevDualWeight_pos a b s ht

/-- `multHaar`-almost everywhere strict positivity of `hardySobolevSmoothWeight a b s`. -/
theorem ae_pos_hardySobolevSmoothWeight (a b s : ℝ) :
    ∀ᵐ t ∂TauCeti.multHaar, 0 < hardySobolevSmoothWeight a b s t :=
  TauCeti.ae_pos_multHaar.mono fun _ ht ↦ hardySobolevSmoothWeight_pos a b s ht

end Weights

/-! #### Weighted multiplicative measures and Hardy–Sobolev Hilbert spaces -/

section WeightedSpaces

/-- Weighted multiplicative Haar measure `w_{[a,b], s}(t) dt/t` on `ℝ` (supported on `(0, ∞)`). -/
@[expose]
def hardySobolevMeasure (a b s : ℝ) : Measure ℝ :=
  TauCeti.multHaar.withDensity fun t ↦ ENNReal.ofReal (hardySobolevWeight a b s t)

/-- Dual weighted multiplicative Haar measure `w_{[a,b], s}(t)⁻¹ dt/t` on `ℝ`
(supported on `(0, ∞)`). -/
@[expose]
def hardySobolevDualMeasure (a b s : ℝ) : Measure ℝ :=
  TauCeti.multHaar.withDensity fun t ↦ ENNReal.ofReal (hardySobolevDualWeight a b s t)

/-- Smooth-weighted multiplicative Haar measure `w^{\mathrm{sm}}_{[a,b], s}(t) dt/t` on `ℝ`. -/
def hardySobolevSmoothMeasure (a b s : ℝ) : Measure ℝ :=
  TauCeti.multHaar.withDensity fun t ↦ ENNReal.ofReal (hardySobolevSmoothWeight a b s t)

/-- Definitional unfolding of `hardySobolevMeasure`. -/
theorem hardySobolevMeasure_def (a b s : ℝ) :
    hardySobolevMeasure a b s =
      TauCeti.multHaar.withDensity fun t ↦ ENNReal.ofReal (hardySobolevWeight a b s t) := by rfl

/-- Definitional unfolding of `hardySobolevDualMeasure`. -/
theorem hardySobolevDualMeasure_def (a b s : ℝ) :
    hardySobolevDualMeasure a b s =
      TauCeti.multHaar.withDensity fun t ↦ ENNReal.ofReal (hardySobolevDualWeight a b s t) := by
  rfl

/-- Definitional unfolding of `hardySobolevSmoothMeasure`. -/
theorem hardySobolevSmoothMeasure_def (a b s : ℝ) :
    hardySobolevSmoothMeasure a b s =
      TauCeti.multHaar.withDensity fun t ↦ ENNReal.ofReal (hardySobolevSmoothWeight a b s t) := by
  rfl

/-- `hardySobolevMeasure a b s` is σ-finite. -/
instance instSigmaFiniteHardySobolevMeasure (a b s : ℝ) :
    SigmaFinite (hardySobolevMeasure a b s) := by
  rw [hardySobolevMeasure_def]
  exact SigmaFinite.withDensity_of_ne_top (ae_of_all _ fun _ ↦ ENNReal.ofReal_ne_top)

/-- `hardySobolevDualMeasure a b s` is σ-finite. -/
instance instSigmaFiniteHardySobolevDualMeasure (a b s : ℝ) :
    SigmaFinite (hardySobolevDualMeasure a b s) := by
  rw [hardySobolevDualMeasure_def]
  exact SigmaFinite.withDensity_of_ne_top (ae_of_all _ fun _ ↦ ENNReal.ofReal_ne_top)

/-- `hardySobolevSmoothMeasure a b s` is σ-finite. -/
instance instSigmaFiniteHardySobolevSmoothMeasure (a b s : ℝ) :
    SigmaFinite (hardySobolevSmoothMeasure a b s) := by
  rw [hardySobolevSmoothMeasure_def]
  exact SigmaFinite.withDensity_of_ne_top (ae_of_all _ fun _ ↦ ENNReal.ofReal_ne_top)

/-- Almost-everywhere predicates for `hardySobolevMeasure a b s` coincide with those for
`TauCeti.multHaar`. -/
theorem ae_hardySobolevMeasure_iff {a b s : ℝ} {p : ℝ → Prop} :
    (∀ᵐ t ∂hardySobolevMeasure a b s, p t) ↔ ∀ᵐ t ∂TauCeti.multHaar, p t := by
  rw [hardySobolevMeasure_def,
    ae_withDensity_iff (measurable_hardySobolevWeight a b s).ennreal_ofReal]
  refine ⟨fun h ↦ ?_, fun h ↦ h.mono fun _ ht _ ↦ ht⟩
  filter_upwards [h, ae_pos_hardySobolevWeight a b s] with _ ht hpos
  exact ht (ENNReal.ofReal_pos.2 hpos).ne'

/-- Almost-everywhere predicates for `hardySobolevDualMeasure a b s` coincide with those for
`TauCeti.multHaar`. -/
theorem ae_hardySobolevDualMeasure_iff {a b s : ℝ} {p : ℝ → Prop} :
    (∀ᵐ t ∂hardySobolevDualMeasure a b s, p t) ↔ ∀ᵐ t ∂TauCeti.multHaar, p t := by
  rw [hardySobolevDualMeasure_def,
    ae_withDensity_iff (measurable_hardySobolevDualWeight a b s).ennreal_ofReal]
  refine ⟨fun h ↦ ?_, fun h ↦ h.mono fun _ ht _ ↦ ht⟩
  filter_upwards [h, ae_pos_hardySobolevDualWeight a b s] with _ ht hpos
  exact ht (ENNReal.ofReal_pos.2 hpos).ne'

/-- The weighted Hardy–Sobolev Hilbert space `W_{[a,b]}^s(ℝ_{>0}) = L²(w_{[a,b], s} dt/t)`. -/
abbrev HardySobolevL2 (a b s : ℝ) : Type := Lp ℂ 2 (hardySobolevMeasure a b s)

/-- The dual Hardy–Sobolev Hilbert space `W_{[a,b]}^{-s}(ℝ_{>0}) = L²(w_{[a,b], s}⁻¹ dt/t)`. -/
abbrev HardySobolevDualL2 (a b s : ℝ) : Type := Lp ℂ 2 (hardySobolevDualMeasure a b s)

/-- The smooth-weighted Hardy–Sobolev Hilbert space `L²(w^{\mathrm{sm}}_{[a,b], s} dt/t)`. -/
abbrev HardySobolevSmoothL2 (a b s : ℝ) : Type := Lp ℂ 2 (hardySobolevSmoothMeasure a b s)

/-- Unitary weight-multiplication isometry `W_{[a,b]}^s(ℝ_{>0}) ≃ₗᵢ[ℂ] L²(dt/t)` given by
`φ ↦ √(w_{[a,b], s}) · φ`. -/
@[expose]
def hardySobolevWeightIsometry (a b s : ℝ) :
    HardySobolevL2 a b s ≃ₗᵢ[ℂ] Lp ℂ 2 TauCeti.multHaar :=
  TauCeti.weightL2Isometry ℂ TauCeti.multHaar (hardySobolevWeight a b s)
    (ae_pos_hardySobolevWeight a b s) (measurable_hardySobolevWeight a b s).aemeasurable

/-- Unitary weight-multiplication isometry `W_{[a,b]}^{-s}(ℝ_{>0}) ≃ₗᵢ[ℂ] L²(dt/t)` given by
`ψ ↦ (√(w_{[a,b], s}))⁻¹ · ψ`. -/
@[expose]
def hardySobolevDualWeightIsometry (a b s : ℝ) :
    HardySobolevDualL2 a b s ≃ₗᵢ[ℂ] Lp ℂ 2 TauCeti.multHaar :=
  TauCeti.weightL2Isometry ℂ TauCeti.multHaar (hardySobolevDualWeight a b s)
    (ae_pos_hardySobolevDualWeight a b s) (measurable_hardySobolevDualWeight a b s).aemeasurable

/-- Unitary weight-multiplication isometry `W_{[a,b]}^s(ℝ_{>0}) ≃ₗᵢ[ℂ] W_{[a,b]}^{-s}(ℝ_{>0})`
given almost everywhere by multiplication by `w_{[a,b], s}`. -/
@[expose]
def hardySobolevWeightMulIsometry (a b s : ℝ) :
    HardySobolevL2 a b s ≃ₗᵢ[ℂ] HardySobolevDualL2 a b s :=
  (hardySobolevWeightIsometry a b s).trans (hardySobolevDualWeightIsometry a b s).symm

/-- Almost-everywhere evaluation of `hardySobolevWeightIsometry a b s`. -/
theorem coeFn_hardySobolevWeightIsometry (a b s : ℝ) (φ : HardySobolevL2 a b s) :
    (hardySobolevWeightIsometry a b s φ : ℝ → ℂ) =ᵐ[TauCeti.multHaar]
      fun t ↦ (√(hardySobolevWeight a b s t) : ℝ) • φ t :=
  TauCeti.coeFn_weightL2Isometry ℂ TauCeti.multHaar (hardySobolevWeight a b s)
    (ae_pos_hardySobolevWeight a b s) (measurable_hardySobolevWeight a b s).aemeasurable φ

/-- Almost-everywhere evaluation of `(hardySobolevWeightIsometry a b s).symm`. -/
theorem coeFn_hardySobolevWeightIsometry_symm (a b s : ℝ) (g : Lp ℂ 2 TauCeti.multHaar) :
    ((hardySobolevWeightIsometry a b s).symm g : ℝ → ℂ) =ᵐ[TauCeti.multHaar]
      fun t ↦ (√(hardySobolevWeight a b s t))⁻¹ • g t :=
  TauCeti.coeFn_weightL2Isometry_symm ℂ TauCeti.multHaar (hardySobolevWeight a b s)
    (ae_pos_hardySobolevWeight a b s) (measurable_hardySobolevWeight a b s).aemeasurable g

/-- Almost-everywhere evaluation of `hardySobolevDualWeightIsometry a b s`. -/
theorem coeFn_hardySobolevDualWeightIsometry (a b s : ℝ) (ψ : HardySobolevDualL2 a b s) :
    (hardySobolevDualWeightIsometry a b s ψ : ℝ → ℂ) =ᵐ[TauCeti.multHaar]
      fun t ↦ (√(hardySobolevDualWeight a b s t) : ℝ) • ψ t :=
  TauCeti.coeFn_weightL2Isometry ℂ TauCeti.multHaar (hardySobolevDualWeight a b s)
    (ae_pos_hardySobolevDualWeight a b s) (measurable_hardySobolevDualWeight a b s).aemeasurable ψ

/-- Almost-everywhere evaluation of `(hardySobolevDualWeightIsometry a b s).symm`. -/
theorem coeFn_hardySobolevDualWeightIsometry_symm (a b s : ℝ) (g : Lp ℂ 2 TauCeti.multHaar) :
    ((hardySobolevDualWeightIsometry a b s).symm g : ℝ → ℂ) =ᵐ[TauCeti.multHaar]
      fun t ↦ (√(hardySobolevDualWeight a b s t))⁻¹ • g t :=
  TauCeti.coeFn_weightL2Isometry_symm ℂ TauCeti.multHaar (hardySobolevDualWeight a b s)
    (ae_pos_hardySobolevDualWeight a b s) (measurable_hardySobolevDualWeight a b s).aemeasurable g

/-- Almost-everywhere evaluation of `hardySobolevWeightMulIsometry a b s`: it acts by
multiplication by `w_{[a,b], s}(t)`. -/
theorem coeFn_hardySobolevWeightMulIsometry (a b s : ℝ) (φ : HardySobolevL2 a b s) :
    (hardySobolevWeightMulIsometry a b s φ : ℝ → ℂ) =ᵐ[TauCeti.multHaar]
      fun t ↦ (hardySobolevWeight a b s t : ℂ) * φ t := by
  filter_upwards [coeFn_hardySobolevDualWeightIsometry_symm a b s
      (hardySobolevWeightIsometry a b s φ),
    coeFn_hardySobolevWeightIsometry a b s φ,
    ae_pos_hardySobolevWeight a b s] with t h1 h2 hpos
  change (hardySobolevDualWeightIsometry a b s).symm (hardySobolevWeightIsometry a b s φ) t = _
  rw [h1, h2, hardySobolevDualWeight_def, Real.sqrt_inv, inv_inv, smul_smul,
    Real.mul_self_sqrt hpos.le, Complex.real_smul]

/-- Almost-everywhere evaluation of `(hardySobolevWeightMulIsometry a b s).symm`: it acts by
multiplication by `w_{[a,b], s}(t)⁻¹`. -/
theorem coeFn_hardySobolevWeightMulIsometry_symm (a b s : ℝ) (ψ : HardySobolevDualL2 a b s) :
    ((hardySobolevWeightMulIsometry a b s).symm ψ : ℝ → ℂ) =ᵐ[TauCeti.multHaar]
      fun t ↦ (hardySobolevDualWeight a b s t : ℂ) * ψ t := by
  filter_upwards [coeFn_hardySobolevWeightIsometry_symm a b s
      (hardySobolevDualWeightIsometry a b s ψ),
    coeFn_hardySobolevDualWeightIsometry a b s ψ,
    ae_pos_hardySobolevWeight a b s] with t h1 h2 hpos
  change (hardySobolevWeightIsometry a b s).symm (hardySobolevDualWeightIsometry a b s ψ) t = _
  rw [h1, h2, hardySobolevDualWeight_def, Real.sqrt_inv, smul_smul, ← mul_inv,
    Real.mul_self_sqrt hpos.le, Complex.real_smul]

/-- Equivalence of norms between the max-type and smooth Hardy–Sobolev measures on `(0, ∞)`:
`eLpNorm f 2 (hardySobolevMeasure a b s) ≤ eLpNorm f 2 (hardySobolevSmoothMeasure a b s)`. -/
theorem eLpNorm_hardySobolevMeasure_le_smooth (a b s : ℝ) {f : ℝ → ℂ}
    (hf : AEStronglyMeasurable f TauCeti.multHaar) :
    eLpNorm f 2 (hardySobolevMeasure a b s) ≤ eLpNorm f 2 (hardySobolevSmoothMeasure a b s) := by
  rw [hardySobolevMeasure_def, hardySobolevSmoothMeasure_def,
    ← TauCeti.eLpNorm_sqrt_smul_eq_eLpNorm_withDensity TauCeti.multHaar _
      (measurable_hardySobolevWeight a b s).aemeasurable hf,
    ← TauCeti.eLpNorm_sqrt_smul_eq_eLpNorm_withDensity TauCeti.multHaar _
      (measurable_hardySobolevSmoothWeight a b s).aemeasurable hf]
  refine eLpNorm_mono_ae
    ((measurable_hardySobolevWeight a b s).sqrt.aestronglyMeasurable.smul hf) ?_
  filter_upwards [TauCeti.ae_pos_multHaar] with t ht
  simp only [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_mul_of_nonneg_right
    (Real.sqrt_le_sqrt (hardySobolevWeight_le_smooth a b s ht)) (norm_nonneg _)

/-- Upper equivalence bound between smooth and max-type Hardy–Sobolev `L²` seminorms. -/
theorem eLpNorm_hardySobolevSmoothMeasure_le (a b s : ℝ) {f : ℝ → ℂ}
    (hf : AEStronglyMeasurable f TauCeti.multHaar) :
    eLpNorm f 2 (hardySobolevSmoothMeasure a b s) ≤
      ENNReal.ofReal (Real.sqrt 2) * eLpNorm f 2 (hardySobolevMeasure a b s) := by
  rw [hardySobolevMeasure_def, hardySobolevSmoothMeasure_def,
    ← TauCeti.eLpNorm_sqrt_smul_eq_eLpNorm_withDensity TauCeti.multHaar _
      (measurable_hardySobolevWeight a b s).aemeasurable hf,
    ← TauCeti.eLpNorm_sqrt_smul_eq_eLpNorm_withDensity TauCeti.multHaar _
      (measurable_hardySobolevSmoothWeight a b s).aemeasurable hf]
  have hsmul :
      eLpNorm (Real.sqrt 2 • fun t ↦ Real.sqrt (hardySobolevWeight a b s t) • f t) 2
        TauCeti.multHaar =
      ENNReal.ofReal (Real.sqrt 2) *
        eLpNorm (fun t ↦ Real.sqrt (hardySobolevWeight a b s t) • f t) 2 TauCeti.multHaar := by
    rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal (Real.sqrt_nonneg 2)]
  rw [← hsmul]
  refine eLpNorm_mono_ae
    ((measurable_hardySobolevSmoothWeight a b s).sqrt.aestronglyMeasurable.smul hf) ?_
  filter_upwards [TauCeti.ae_pos_multHaar] with t _
  simp only [Pi.smul_apply, smul_smul, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    ← Real.sqrt_mul zero_le_two]
  exact mul_le_mul_of_nonneg_right
    (Real.sqrt_le_sqrt (hardySobolevSmoothWeight_le_two_mul a b s)) (norm_nonneg _)

end WeightedSpaces

/-! #### Continuous bilinear duality pairing and isometric dual isomorphism on `(0, ∞)` -/

section Duality

private lemma integrable_mul_of_hardySobolev {a b s : ℝ}
    (φ : HardySobolevL2 a b s) (ψ : HardySobolevDualL2 a b s) :
    Integrable (fun t : ℝ ↦ φ t * ψ t) TauCeti.multHaar := by
  let u := hardySobolevWeightIsometry a b s φ
  let v := hardySobolevDualWeightIsometry a b s ψ
  have huv : Integrable (fun t : ℝ ↦ u t * v t) TauCeti.multHaar :=
    (Lp.memLp u).integrable_mul (Lp.memLp v)
  refine huv.congr ?_
  filter_upwards [coeFn_hardySobolevWeightIsometry a b s φ,
    coeFn_hardySobolevDualWeightIsometry a b s ψ,
    ae_pos_hardySobolevWeight a b s] with t hu hv hpos
  rw [hu, hv, hardySobolevDualWeight_def, Real.sqrt_inv, Complex.real_smul, Complex.real_smul]
  have hsqrt : ((Real.sqrt (hardySobolevWeight a b s t) : ℝ) : ℂ) *
      (((Real.sqrt (hardySobolevWeight a b s t))⁻¹ : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, mul_inv_cancel₀ (Real.sqrt_pos.2 hpos).ne', Complex.ofReal_one]
  calc ((Real.sqrt (hardySobolevWeight a b s t) : ℝ) : ℂ) * φ t *
        ((((Real.sqrt (hardySobolevWeight a b s t))⁻¹ : ℝ) : ℂ) * ψ t)
      = (((Real.sqrt (hardySobolevWeight a b s t) : ℝ) : ℂ) *
          (((Real.sqrt (hardySobolevWeight a b s t))⁻¹ : ℝ) : ℂ)) * (φ t * ψ t) := by ring
    _ = φ t * ψ t := by rw [hsqrt, one_mul]

private lemma norm_integral_mul_le {a b s : ℝ}
    (φ : HardySobolevL2 a b s) (ψ : HardySobolevDualL2 a b s) :
    ‖∫ t : ℝ, φ t * ψ t ∂TauCeti.multHaar‖ ≤ ‖φ‖ * ‖ψ‖ := by
  let u := hardySobolevWeightIsometry a b s φ
  let v := hardySobolevDualWeightIsometry a b s ψ
  have heq : ∫ t : ℝ, φ t * ψ t ∂TauCeti.multHaar =
      ⟪lpStarEquiv TauCeti.multHaar v, u⟫_ℂ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_lpStarEquiv TauCeti.multHaar v,
      coeFn_hardySobolevWeightIsometry a b s φ,
      coeFn_hardySobolevDualWeightIsometry a b s ψ,
      ae_pos_hardySobolevWeight a b s] with t hst hu hv hpos
    rw [RCLike.inner_apply, hst, Complex.conj_conj, hu, hv, hardySobolevDualWeight_def,
      Real.sqrt_inv, Complex.real_smul, Complex.real_smul]
    have hsqrt : ((Real.sqrt (hardySobolevWeight a b s t) : ℝ) : ℂ) *
        (((Real.sqrt (hardySobolevWeight a b s t))⁻¹ : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, mul_inv_cancel₀ (Real.sqrt_pos.2 hpos).ne', Complex.ofReal_one]
    calc φ t * ψ t
        = (((Real.sqrt (hardySobolevWeight a b s t) : ℝ) : ℂ) *
            (((Real.sqrt (hardySobolevWeight a b s t))⁻¹ : ℝ) : ℂ)) * (φ t * ψ t) := by
          rw [hsqrt, one_mul]
      _ = ((Real.sqrt (hardySobolevWeight a b s t) : ℝ) : ℂ) * φ t *
            ((((Real.sqrt (hardySobolevWeight a b s t))⁻¹ : ℝ) : ℂ) * ψ t) := by ring
  rw [heq]
  calc ‖⟪lpStarEquiv TauCeti.multHaar v, u⟫_ℂ‖
      ≤ ‖lpStarEquiv TauCeti.multHaar v‖ * ‖u‖ := norm_inner_le_norm _ _
    _ = ‖ψ‖ * ‖φ‖ := by
        rw [(lpStarEquiv TauCeti.multHaar).norm_map,
          (hardySobolevDualWeightIsometry a b s).norm_map,
          (hardySobolevWeightIsometry a b s).norm_map]
    _ = ‖φ‖ * ‖ψ‖ := mul_comm _ _

/-- The canonical `ℂ`-bilinear duality pairing
`⟨φ, ψ⟩_{I, s} = ∫₀^∞ φ(t) ψ(t) dt/t` on `W_{[a,b]}^s(ℝ_{>0}) × W_{[a,b]}^{-s}(ℝ_{>0})`,
bundled as a continuous `ℂ`-bilinear map. -/
def hardySobolevPairing (a b s : ℝ) :
    HardySobolevL2 a b s →L[ℂ] HardySobolevDualL2 a b s →L[ℂ] ℂ :=
  LinearMap.mkContinuous₂
    { toFun := fun φ ↦
        { toFun := fun ψ ↦ ∫ t : ℝ, φ t * ψ t ∂TauCeti.multHaar
          map_add' := fun ψ₁ ψ₂ ↦ by
            have h1 := integrable_mul_of_hardySobolev φ ψ₁
            have h2 := integrable_mul_of_hardySobolev φ ψ₂
            rw [← integral_add h1 h2]
            refine integral_congr_ae ?_
            filter_upwards [ae_hardySobolevDualMeasure_iff.mp (Lp.coeFn_add ψ₁ ψ₂)] with t ht
            rw [ht, Pi.add_apply, mul_add]
          map_smul' := fun c ψ ↦ by
            simp only [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
            refine integral_congr_ae ?_
            filter_upwards [ae_hardySobolevDualMeasure_iff.mp (Lp.coeFn_smul c ψ)] with t ht
            rw [ht, Pi.smul_apply, smul_eq_mul]; ring }
      map_add' := fun φ₁ φ₂ ↦ by
        ext ψ
        have h1 := integrable_mul_of_hardySobolev φ₁ ψ
        have h2 := integrable_mul_of_hardySobolev φ₂ ψ
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
        rw [← integral_add h1 h2]
        refine integral_congr_ae ?_
        filter_upwards [ae_hardySobolevMeasure_iff.mp (Lp.coeFn_add φ₁ φ₂)] with t ht
        rw [ht, Pi.add_apply, add_mul]
      map_smul' := fun c φ ↦ by
        ext ψ
        simp only [LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply, LinearMap.smul_apply,
          smul_eq_mul, ← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [ae_hardySobolevMeasure_iff.mp (Lp.coeFn_smul c φ)] with t ht
        rw [ht, Pi.smul_apply, smul_eq_mul]; ring }
    1 (fun φ ψ ↦ by simpa [one_mul] using norm_integral_mul_le φ ψ)

/-- Explicit integral formula for `hardySobolevPairing`. -/
theorem hardySobolevPairing_apply (a b s : ℝ)
    (φ : HardySobolevL2 a b s) (ψ : HardySobolevDualL2 a b s) :
    hardySobolevPairing a b s φ ψ = ∫ t : ℝ, φ t * ψ t ∂TauCeti.multHaar := by rfl

/-- Set-integral representation of `hardySobolevPairing` on `(0, ∞)` with measure `dt / t`. -/
theorem hardySobolevPairing_eq_setIntegral (a b s : ℝ)
    (φ : HardySobolevL2 a b s) (ψ : HardySobolevDualL2 a b s) :
    hardySobolevPairing a b s φ ψ = ∫ t in Ioi (0 : ℝ), t⁻¹ • (φ t * ψ t) := by
  rw [hardySobolevPairing_apply, TauCeti.integral_multHaar_eq_setIntegral]

/-- Cauchy–Schwarz norm bound for the Hardy–Sobolev duality pairing:
`‖⟨φ, ψ⟩_{I, s}‖ ≤ ‖φ‖ * ‖ψ‖`. -/
theorem norm_hardySobolevPairing_le (a b s : ℝ)
    (φ : HardySobolevL2 a b s) (ψ : HardySobolevDualL2 a b s) :
    ‖hardySobolevPairing a b s φ ψ‖ ≤ ‖φ‖ * ‖ψ‖ := by
  rw [hardySobolevPairing_apply]
  exact norm_integral_mul_le φ ψ

/-- Inner-product expression of `hardySobolevPairing` via `hardySobolevWeightMulIsometry` and
complex conjugation. -/
theorem hardySobolevPairing_eq_inner (a b s : ℝ)
    (φ : HardySobolevL2 a b s) (ψ : HardySobolevDualL2 a b s) :
    hardySobolevPairing a b s φ ψ =
      ⟪(hardySobolevWeightMulIsometry a b s).symm
          (lpStarEquiv (hardySobolevDualMeasure a b s) ψ), φ⟫_ℂ := by
  let g : ℝ → ℂ :=
    fun t ↦ ⟪((hardySobolevWeightMulIsometry a b s).symm
      (lpStarEquiv (hardySobolevDualMeasure a b s) ψ) : ℝ → ℂ) t, (φ : ℝ → ℂ) t⟫_ℂ
  have hl2 : ⟪(hardySobolevWeightMulIsometry a b s).symm
      (lpStarEquiv (hardySobolevDualMeasure a b s) ψ), φ⟫_ℂ =
      ∫ t : ℝ, g t ∂(TauCeti.multHaar.withDensity
        fun t ↦ ENNReal.ofReal (hardySobolevWeight a b s t)) := L2.inner_def _ _
  rw [hardySobolevPairing_apply, hl2,
    integral_withDensity_eq_integral_toReal_smul
      (measurable_hardySobolevWeight a b s).ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_hardySobolevWeightMulIsometry_symm a b s
      (lpStarEquiv (hardySobolevDualMeasure a b s) ψ),
    ae_hardySobolevDualMeasure_iff.mp (coeFn_lpStarEquiv (hardySobolevDualMeasure a b s) ψ),
    ae_pos_hardySobolevWeight a b s] with t h1 h2 hpos
  dsimp only [g]
  rw [h1, h2, ENNReal.toReal_ofReal hpos.le, RCLike.inner_apply, map_mul, Complex.conj_ofReal,
    Complex.conj_conj, Complex.real_smul]
  have hinv : ((hardySobolevWeight a b s t : ℝ) : ℂ) *
      ((hardySobolevDualWeight a b s t : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, hardySobolevDualWeight_def, mul_inv_cancel₀ hpos.ne',
      Complex.ofReal_one]
  calc φ t * ψ t
      = ((hardySobolevWeight a b s t : ℝ) : ℂ) * ((hardySobolevDualWeight a b s t : ℝ) : ℂ) *
          (φ t * ψ t) := by rw [hinv, one_mul]
    _ = ((hardySobolevWeight a b s t : ℝ) : ℂ) *
          (φ t * (((hardySobolevDualWeight a b s t : ℝ) : ℂ) * ψ t)) := by ring

/-- Canonical `ℂ`-linear isometric isomorphism
`T_{I, s} : StrongDual ℂ (W_{[a,b]}^s(ℝ_{>0})) ≃ₗᵢ[ℂ] W_{[a,b]}^{-s}(ℝ_{>0})` induced by the
continuous bilinear duality pairing `⟨φ, ψ⟩ = ∫₀^∞ φ(t) ψ(t) dt/t`. -/
@[expose]
def hardySobolevDualEquiv (a b s : ℝ) :
    StrongDual ℂ (HardySobolevL2 a b s) ≃ₗᵢ[ℂ] HardySobolevDualL2 a b s :=
  ((InnerProductSpace.toDual ℂ (HardySobolevL2 a b s)).symm.trans
      (hardySobolevWeightMulIsometry a b s)).trans
    (lpStarEquiv (hardySobolevDualMeasure a b s))

/-- Explicit representation formula for `hardySobolevDualEquiv`: for every continuous linear
functional `T ∈ StrongDual ℂ (W_{[a,b]}^s(ℝ_{>0}))` and every `φ ∈ W_{[a,b]}^s(ℝ_{>0})`,
`T φ = ⟨φ, T_{I,s}(T)⟩_{I,s}`. -/
@[simp, grind =]
theorem hardySobolevPairing_hardySobolevDualEquiv (a b s : ℝ)
    (T : StrongDual ℂ (HardySobolevL2 a b s)) (φ : HardySobolevL2 a b s) :
    hardySobolevPairing a b s φ (hardySobolevDualEquiv a b s T) = T φ := by
  rw [hardySobolevPairing_eq_inner]
  change ⟪(hardySobolevWeightMulIsometry a b s).symm
      (lpStarEquiv (hardySobolevDualMeasure a b s)
        (lpStarEquiv (hardySobolevDualMeasure a b s)
          (hardySobolevWeightMulIsometry a b s
            ((InnerProductSpace.toDual ℂ (HardySobolevL2 a b s)).symm T)))), φ⟫_ℂ = T φ
  rw [lpStarEquiv_lpStarEquiv, LinearIsometryEquiv.symm_apply_apply,
    InnerProductSpace.toDual_symm_apply]

/-- Inverse characterization of `hardySobolevDualEquiv`: `(hardySobolevDualEquiv a b s).symm ψ` is
the continuous linear functional `φ ↦ ⟨φ, ψ⟩_{I,s}`. -/
@[simp, grind =]
theorem hardySobolevDualEquiv_symm_apply (a b s : ℝ)
    (ψ : HardySobolevDualL2 a b s) (φ : HardySobolevL2 a b s) :
    (hardySobolevDualEquiv a b s).symm ψ φ = hardySobolevPairing a b s φ ψ := by
  simpa using (hardySobolevPairing_hardySobolevDualEquiv a b s
    ((hardySobolevDualEquiv a b s).symm ψ) φ).symm

/-- Explicit reciprocal-weight relation with the Riesz–Fréchet representative: if `T` is represented
in the Hilbert space inner product by `u = (toDual ℂ _).symm T ∈ W_{[a,b]}^s(ℝ_{>0})`, then
`T_{I,s}(T)` agrees almost everywhere with `t ↦ w_{[a,b], s}(t) * conj (u t)`. -/
theorem coeFn_hardySobolevDualEquiv_eq_weight_mul_conj (a b s : ℝ)
    (T : StrongDual ℂ (HardySobolevL2 a b s)) :
    (hardySobolevDualEquiv a b s T : ℝ → ℂ) =ᵐ[TauCeti.multHaar]
      fun t ↦ (hardySobolevWeight a b s t : ℂ) *
        starRingEnd ℂ
          (((InnerProductSpace.toDual ℂ (HardySobolevL2 a b s)).symm T : ℝ → ℂ) t) := by
  let u := (InnerProductSpace.toDual ℂ (HardySobolevL2 a b s)).symm T
  have heq : hardySobolevDualEquiv a b s T =
      lpStarEquiv (hardySobolevDualMeasure a b s) (hardySobolevWeightMulIsometry a b s u) := rfl
  rw [heq]
  filter_upwards [ae_hardySobolevDualMeasure_iff.mp
      (coeFn_lpStarEquiv (hardySobolevDualMeasure a b s) (hardySobolevWeightMulIsometry a b s u)),
    coeFn_hardySobolevWeightMulIsometry a b s u] with t h1 h2
  rw [h1, h2, map_mul, Complex.conj_ofReal]

/-- Norm identity `‖T_{I,s}(T)‖_{W_I^{-s}} = ‖T‖_{(W_I^s)'}`. -/
theorem norm_hardySobolevDualEquiv (a b s : ℝ) (T : StrongDual ℂ (HardySobolevL2 a b s)) :
    ‖hardySobolevDualEquiv a b s T‖ = ‖T‖ :=
  (hardySobolevDualEquiv a b s).norm_map T

/-- Uniqueness of the dual representative in `W_{[a,b]}^{-s}(ℝ_{>0})`: if `ψ ∈ W_{[a,b]}^{-s}`
satisfies `⟨φ, ψ⟩_{I,s} = T φ` for all `φ ∈ W_{[a,b]}^s`, then
`ψ = hardySobolevDualEquiv a b s T`. -/
theorem eq_hardySobolevDualEquiv_of_pairing (a b s : ℝ)
    (T : StrongDual ℂ (HardySobolevL2 a b s)) {ψ : HardySobolevDualL2 a b s}
    (hψ : ∀ φ : HardySobolevL2 a b s, hardySobolevPairing a b s φ ψ = T φ) :
    ψ = hardySobolevDualEquiv a b s T := by
  apply (hardySobolevDualEquiv a b s).symm.injective
  ext φ
  rw [hardySobolevDualEquiv_symm_apply, hψ φ, LinearIsometryEquiv.symm_apply_apply]

end Duality

/-! #### Density of compactly supported continuous functions on `(0, ∞)` -/

section CompactSupportDensity

private lemma multHaar_compact_lt_top {K : Set ℝ} (hK : IsCompact K) (hpos : K ⊆ Ioi (0 : ℝ)) :
    TauCeti.multHaar K < ∞ := by
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn
    (continuousOn_inv₀.mono fun t ht ↦ (hpos ht).ne')
  rw [TauCeti.multHaar_def, withDensity_apply _ hK.isClosed.measurableSet,
    Measure.restrict_restrict hK.isClosed.measurableSet]
  calc ∫⁻ t in K ∩ Ioi 0, ENNReal.ofReal t⁻¹
      ≤ ∫⁻ _ in K, ENNReal.ofReal (max M 0) := by
        refine (lintegral_mono_set inter_subset_left).trans ?_
        refine setLIntegral_mono' hK.isClosed.measurableSet fun t ht ↦ ?_
        have hle : t⁻¹ ≤ M := by
          have := hM t ht
          rwa [Real.norm_of_nonneg (inv_nonneg.2 (hpos ht).le)] at this
        exact ENNReal.ofReal_le_ofReal (hle.trans (le_max_left _ _))
    _ = ENNReal.ofReal (max M 0) * volume K := setLIntegral_const K _
    _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hK.measure_lt_top

private lemma memLp_withDensity_of_hasCompactSupport {w : ℝ → ℝ}
    (hw_meas : Measurable w) (hw_cont : ContinuousOn w (Ioi (0 : ℝ)))
    {f : ℝ → ℂ} (hf : Continuous f) (hsupp : HasCompactSupport f)
    (hpos : tsupport f ⊆ Ioi (0 : ℝ)) :
    MemLp f 2 (TauCeti.multHaar.withDensity fun t ↦ ENNReal.ofReal (w t)) := by
  have hcomp : IsCompact (tsupport f) := hsupp
  have hcont_w : ContinuousOn (fun t : ℝ ↦ Real.sqrt (w t) • f t) (tsupport f) :=
    (hw_cont.mono hpos).sqrt.smul hf.continuousOn
  obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn hcont_w
  have hmeas_w : AEStronglyMeasurable (fun t : ℝ ↦ Real.sqrt (w t) • f t) TauCeti.multHaar :=
    hw_meas.sqrt.aestronglyMeasurable.smul hf.aestronglyMeasurable
  have hmem_sqrt : MemLp (fun t : ℝ ↦ Real.sqrt (w t) • f t) 2 TauCeti.multHaar := by
    rw [memLp_two_iff_integrable_sq_norm hmeas_w]
    have hfin := (multHaar_compact_lt_top hcomp hpos).ne
    have hms : MeasurableSet (tsupport f) := hcomp.isClosed.measurableSet
    refine ((integrableOn_const (C := max C 0 ^ 2) (hs := hfin)).integrable_indicator hms
        |>.mono' ((hmeas_w.norm.pow 2).indicator hms) ?_).congr ?_
    · refine ae_of_all _ fun t ↦ ?_
      by_cases ht : t ∈ tsupport f
      · simp only [indicator_of_mem ht, Pi.pow_apply, Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) ((hC t ht).trans (le_max_left _ _)) 2
      · simp [ht]
    · refine ae_of_all _ fun t ↦ ?_
      by_cases ht : t ∈ tsupport f
      · simp [ht]
      · have hfz : f t = 0 := image_eq_zero_of_notMem_tsupport ht
        simp [ht, hfz]
  rw [memLp_iff, ← TauCeti.eLpNorm_sqrt_smul_eq_eLpNorm_withDensity TauCeti.multHaar w
      hw_meas.aemeasurable hf.aestronglyMeasurable]
  exact hmem_sqrt.eLpNorm_lt_top

/-- Every continuous function compactly supported in `(0, ∞)` belongs to
`MemLp · 2 (hardySobolevMeasure a b s)`. -/
theorem memLp_hardySobolevMeasure_of_hasCompactSupport {a b s : ℝ} {f : ℝ → ℂ}
    (hf : Continuous f) (hsupp : HasCompactSupport f) (hpos : tsupport f ⊆ Ioi (0 : ℝ)) :
    MemLp f 2 (hardySobolevMeasure a b s) := by
  rw [hardySobolevMeasure_def]
  exact memLp_withDensity_of_hasCompactSupport (measurable_hardySobolevWeight a b s)
    (continuousOn_hardySobolevWeight a b s) hf hsupp hpos

/-- Every continuous function compactly supported in `(0, ∞)` belongs to
`MemLp · 2 (hardySobolevDualMeasure a b s)`. -/
theorem memLp_hardySobolevDualMeasure_of_hasCompactSupport {a b s : ℝ} {f : ℝ → ℂ}
    (hf : Continuous f) (hsupp : HasCompactSupport f) (hpos : tsupport f ⊆ Ioi (0 : ℝ)) :
    MemLp f 2 (hardySobolevDualMeasure a b s) := by
  rw [hardySobolevDualMeasure_def]
  exact memLp_withDensity_of_hasCompactSupport (measurable_hardySobolevDualWeight a b s)
    (continuousOn_hardySobolevDualWeight a b s) hf hsupp hpos

end CompactSupportDensity

/-! #### Non-vacuity and sharpness witnesses -/

section Witnesses

private lemma memLp_indicator_Icc_one_exp_one_withDensity {w : ℝ → ℝ}
    (hw_meas : Measurable w) (hw_cont : ContinuousOn w (Ioi (0 : ℝ)))
    (hw_pos : ∀ {t : ℝ}, 0 < t → 0 < w t) :
    MemLp (Set.indicator (Icc (1 : ℝ) (Real.exp 1)) (fun _ ↦ (1 : ℂ))) 2
      (TauCeti.multHaar.withDensity fun t ↦ ENNReal.ofReal (w t)) := by
  have hcomp : IsCompact (Icc (1 : ℝ) (Real.exp 1)) := isCompact_Icc
  have hsub : Icc (1 : ℝ) (Real.exp 1) ⊆ Ioi (0 : ℝ) := fun t ht ↦ zero_lt_one.trans_le ht.1
  obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn (hw_cont.mono hsub)
  have hf_meas : AEStronglyMeasurable
      (Set.indicator (Icc (1 : ℝ) (Real.exp 1)) (fun _ ↦ (1 : ℂ))) TauCeti.multHaar :=
    aestronglyMeasurable_const.indicator measurableSet_Icc
  have hmeas_w : AEStronglyMeasurable
      (fun t : ℝ ↦ Real.sqrt (w t) •
        Set.indicator (Icc (1 : ℝ) (Real.exp 1)) (fun _ ↦ (1 : ℂ)) t) TauCeti.multHaar :=
    hw_meas.sqrt.aestronglyMeasurable.smul hf_meas
  have hmem_sqrt : MemLp
      (fun t : ℝ ↦ Real.sqrt (w t) •
        Set.indicator (Icc (1 : ℝ) (Real.exp 1)) (fun _ ↦ (1 : ℂ)) t) 2 TauCeti.multHaar := by
    rw [memLp_two_iff_integrable_sq_norm hmeas_w]
    have hfin : TauCeti.multHaar (Icc (1 : ℝ) (Real.exp 1)) ≠ ∞ := by
      rw [TauCeti.multHaar_Icc_one_exp_one]; exact ENNReal.one_ne_top
    refine (integrableOn_const (C := max M 0) (hs := hfin)).integrable_indicator
      measurableSet_Icc |>.mono' (hmeas_w.norm.pow 2) ?_
    filter_upwards [TauCeti.ae_pos_multHaar] with t ht
    by_cases hmem : t ∈ Icc (1 : ℝ) (Real.exp 1)
    · simp only [indicator_of_mem hmem, norm_smul, norm_one, mul_one,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (hw_pos ht).le,
        Real.norm_of_nonneg (hw_pos ht).le]
      have hle : w t ≤ M := by
        have := hM t hmem
        rwa [Real.norm_of_nonneg (hw_pos ht).le] at this
      exact hle.trans (le_max_left _ _)
    · simp [hmem]
  rw [memLp_iff, ← TauCeti.eLpNorm_sqrt_smul_eq_eLpNorm_withDensity TauCeti.multHaar w
      hw_meas.aemeasurable hf_meas]
  exact hmem_sqrt.eLpNorm_lt_top

/-- Non-vacuity witness: the indicator of `[1, e]` belongs to `HardySobolevL2 a b s`. -/
theorem memLp_indicator_Icc_one_exp_one (a b s : ℝ) :
    MemLp (Set.indicator (Icc (1 : ℝ) (Real.exp 1)) (fun _ ↦ (1 : ℂ))) 2
      (hardySobolevMeasure a b s) := by
  rw [hardySobolevMeasure_def]
  exact memLp_indicator_Icc_one_exp_one_withDensity (measurable_hardySobolevWeight a b s)
    (continuousOn_hardySobolevWeight a b s) (hardySobolevWeight_pos a b s)

/-- Dual-space membership of the indicator of `[1, e]` in `HardySobolevDualL2 a b s`. -/
theorem memLp_dual_indicator_Icc_one_exp_one (a b s : ℝ) :
    MemLp (Set.indicator (Icc (1 : ℝ) (Real.exp 1)) (fun _ ↦ (1 : ℂ))) 2
      (hardySobolevDualMeasure a b s) := by
  rw [hardySobolevDualMeasure_def]
  exact memLp_indicator_Icc_one_exp_one_withDensity (measurable_hardySobolevDualWeight a b s)
    (continuousOn_hardySobolevDualWeight a b s) (hardySobolevDualWeight_pos a b s)

/-- Exact evaluation of `hardySobolevPairing` on the `[1, e]` indicator witness: it equals `1`. -/
theorem hardySobolevPairing_indicator_Icc_one_exp_one (a b s : ℝ) :
    hardySobolevPairing a b s
        ((memLp_indicator_Icc_one_exp_one a b s).toLp _)
        ((memLp_dual_indicator_Icc_one_exp_one a b s).toLp _) = 1 := by
  rw [hardySobolevPairing_apply]
  have hae : (fun t : ℝ ↦
      ((memLp_indicator_Icc_one_exp_one a b s).toLp _ : ℝ → ℂ) t *
      ((memLp_dual_indicator_Icc_one_exp_one a b s).toLp _ : ℝ → ℂ) t) =ᵐ[TauCeti.multHaar]
      Set.indicator (Icc (1 : ℝ) (Real.exp 1)) (fun _ ↦ (1 : ℂ)) := by
    filter_upwards [ae_hardySobolevMeasure_iff.mp
        (MemLp.coeFn_toLp (memLp_indicator_Icc_one_exp_one a b s)),
      ae_hardySobolevDualMeasure_iff.mp
        (MemLp.coeFn_toLp (memLp_dual_indicator_Icc_one_exp_one a b s))] with t h1 h2
    rw [h1, h2]
    by_cases hmem : t ∈ Icc (1 : ℝ) (Real.exp 1) <;> simp [hmem]
  rw [integral_congr_ae hae, integral_indicator_const _ measurableSet_Icc,
    Measure.real_def, TauCeti.multHaar_Icc_one_exp_one, ENNReal.toReal_one, one_smul]

/-- Concrete non-vacuity of `HardySobolevL2 a b s`, `HardySobolevDualL2 a b s`, and
`hardySobolevDualEquiv`: there exist nonzero elements whose pairing is `1 ≠ 0`. -/
theorem exists_hardySobolevPairing_eq_one (a b s : ℝ) :
    ∃ (φ : HardySobolevL2 a b s) (ψ : HardySobolevDualL2 a b s),
      φ ≠ 0 ∧ ψ ≠ 0 ∧ hardySobolevPairing a b s φ ψ = 1 := by
  refine ⟨(memLp_indicator_Icc_one_exp_one a b s).toLp _,
    (memLp_dual_indicator_Icc_one_exp_one a b s).toLp _, ?_, ?_,
    hardySobolevPairing_indicator_Icc_one_exp_one a b s⟩
  · intro h
    have h1 := hardySobolevPairing_indicator_Icc_one_exp_one a b s
    rw [h, map_zero, zero_apply] at h1
    exact zero_ne_one h1
  · intro h
    have h1 := hardySobolevPairing_indicator_Icc_one_exp_one a b s
    rw [h, map_zero] at h1
    exact zero_ne_one h1

end Witnesses

end HardySobolevPosReal

end HardySobolevPosRealPart

end PaperLib
