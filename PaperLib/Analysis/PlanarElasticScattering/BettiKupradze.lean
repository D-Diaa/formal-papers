module

public import PaperLib.Analysis.PlanarElasticScattering.LameOperator.Constitutive
public import PaperLib.Analysis.PlanarElasticScattering.LameOperator.Differential
public import PaperLib.Analysis.PlanarElasticScattering.LameOperator.Symbol

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Betti Elastodynamic Reciprocity, Poynting Flux, and Kupradze Radiation Theory

Pointwise Betti–Green differential identities, monochromatic Poynting energy-flux conservation,
longitudinal–transverse radiation impedance projectors, Sommerfeld–Kupradze radiation conditions,
Rellich–Kupradze boundary norm splitting, and local optical power balance on
`EuclideanSpace ℝ (Fin 2)` and `EuclideanSpace ℂ (Fin 2)`.

## Main declarations

- `Elasticity.planarBilinDot`, `Elasticity.bettiCurrentBilin`, `Elasticity.bettiCurrentSesq`,
  `Elasticity.elasticPowerFlux`, `Elasticity.elasticPoyntingVec`, `Elasticity.planarRealDiv`:
  complex-bilinear dot pairing, Betti currents, outward elastic power flux, Poynting vector, and
  real planar divergence.
- `Elasticity.planarBilinDot_bettiCurrentBilin_real`,
  `Elasticity.planarBilinDot_bettiCurrentSesq_real`,
  `Elasticity.inner_elasticPoyntingVec_eq_elasticPowerFlux`, `Elasticity.first_betti_identity`,
  `Elasticity.planarDiv_bettiCurrentSesq`, `Elasticity.planarDiv_bettiCurrentBilin`,
  `Elasticity.planarDiv_bettiCurrentBilin_eq_zero_of_kupradzeNavierOp`,
  `Elasticity.planarDiv_bettiCurrentSesq_eq_zero_of_kupradzeNavierOp`,
  `Elasticity.planarRealDiv_elasticPoyntingVec_eq_zero_of_kupradzeNavierOp`: normal contractions,
  pointwise first and second Betti–Green identities, and monochromatic flux conservation.
- `Elasticity.longitudinalProj`, `Elasticity.transverseProj`, `Elasticity.radiationImpedanceOp`,
  `Elasticity.kupradzeTractionResidual`, `Elasticity.radialDerivVec`,
  `Elasticity.IsKupradzeRadiating`, `Elasticity.isKupradzeRadiating_zero`,
  `Elasticity.isKupradzeRadiating_of_eq_zero_of_lt_norm`,
  `Elasticity.exists_ne_zero_isKupradzeRadiating`, `Elasticity.not_isKupradzeRadiating_const`:
  longitudinal/transverse projections, radiation impedance, outgoing Kupradze residual, radial
  derivative, and Sommerfeld–Kupradze radiation condition with non-vacuity witnesses.
- `Elasticity.rellich_kupradze_norm_identity`,
  `Elasticity.eq_zero_and_conormalTraction_eq_zero_of_powerFlux_nonpos`,
  `Elasticity.elasticPowerFlux_add_eq_neg_im_cross`: exact Rellich–Kupradze boundary norm identity,
  Rellich boundary uniqueness, and local optical power balance.
-/

@[expose] public section

namespace Elasticity

open Filter InnerProductSpace Matrix
open scoped ContDiff Topology

/-! ### Complex-Bilinear Dot Pairing, Betti Currents, Power Flux, and Poynting Vector -/

section BettiDefinitions

/-- Complex-bilinear dot pairing `w • z = w_0 z_0 + w_1 z_1` on `EuclideanSpace ℂ (Fin 2)`. -/
def planarBilinDot (w z : EuclideanSpace ℂ (Fin 2)) : ℂ := w 0 * z 0 + w 1 * z 1

/-- Definitional unfolding of `planarBilinDot`. -/
lemma planarBilinDot_def (w z : EuclideanSpace ℂ (Fin 2)) :
    planarBilinDot w z = w 0 * z 0 + w 1 * z 1 := rfl

/-- The complex-bilinear dot pairing vanishes when the left argument is `0`. -/
@[simp, grind =] lemma planarBilinDot_zero_left (z : EuclideanSpace ℂ (Fin 2)) :
    planarBilinDot 0 z = 0 := by simp [planarBilinDot_def]

/-- The complex-bilinear dot pairing vanishes when the right argument is `0`. -/
@[simp, grind =] lemma planarBilinDot_zero_right (w : EuclideanSpace ℂ (Fin 2)) :
    planarBilinDot w 0 = 0 := by simp [planarBilinDot_def]

/-- Symmetry `w • z = z • w` of `planarBilinDot`. -/
lemma planarBilinDot_comm (w z : EuclideanSpace ℂ (Fin 2)) :
    planarBilinDot w z = planarBilinDot z w := by
  rw [planarBilinDot_def, planarBilinDot_def]; ring

/-- Left additivity of `planarBilinDot`. -/
lemma planarBilinDot_add_left (w₁ w₂ z : EuclideanSpace ℂ (Fin 2)) :
    planarBilinDot (w₁ + w₂) z = planarBilinDot w₁ z + planarBilinDot w₂ z := by
  simp only [planarBilinDot_def, PiLp.add_apply]; ring

/-- Right additivity of `planarBilinDot`. -/
lemma planarBilinDot_add_right (w z₁ z₂ : EuclideanSpace ℂ (Fin 2)) :
    planarBilinDot w (z₁ + z₂) = planarBilinDot w z₁ + planarBilinDot w z₂ := by
  simp only [planarBilinDot_def, PiLp.add_apply]; ring

/-- Left subtractivity of `planarBilinDot`. -/
lemma planarBilinDot_sub_left (w₁ w₂ z : EuclideanSpace ℂ (Fin 2)) :
    planarBilinDot (w₁ - w₂) z = planarBilinDot w₁ z - planarBilinDot w₂ z := by
  simp only [planarBilinDot_def, PiLp.sub_apply]; ring

/-- Right subtractivity of `planarBilinDot`. -/
lemma planarBilinDot_sub_right (w z₁ z₂ : EuclideanSpace ℂ (Fin 2)) :
    planarBilinDot w (z₁ - z₂) = planarBilinDot w z₁ - planarBilinDot w z₂ := by
  simp only [planarBilinDot_def, PiLp.sub_apply]; ring

/-- Left complex scalar homogeneity of `planarBilinDot`. -/
@[simp, grind =] lemma planarBilinDot_smul_left (c : ℂ) (w z : EuclideanSpace ℂ (Fin 2)) :
    planarBilinDot (c • w) z = c * planarBilinDot w z := by
  simp only [planarBilinDot_def, PiLp.smul_apply, smul_eq_mul]; ring

/-- Right complex scalar homogeneity of `planarBilinDot`. -/
@[simp, grind =] lemma planarBilinDot_smul_right (c : ℂ) (w z : EuclideanSpace ℂ (Fin 2)) :
    planarBilinDot w (c • z) = c * planarBilinDot w z := by
  simp only [planarBilinDot_def, PiLp.smul_apply, smul_eq_mul]; ring

/-- Evaluation of `planarBilinDot` on vectors constructed via `planarVecMk`. -/
@[simp, grind =] lemma planarBilinDot_planarVecMk (w₀ w₁ z₀ z₁ : ℂ) :
    planarBilinDot (planarVecMk w₀ w₁) (planarVecMk z₀ z₁) = w₀ * z₀ + w₁ * z₁ := by
  simp [planarBilinDot_def]

/-- Bridge between the Hermitian inner product and `planarBilinDot` via `conjPlanarVec`:
`⟪conjPlanarVec w, z⟫_ℂ = planarBilinDot w z`. -/
@[simp, grind =] theorem inner_conjPlanarVec_left (w z : EuclideanSpace ℂ (Fin 2)) :
    ⟪conjPlanarVec w, z⟫_ℂ = planarBilinDot w z := by
  rw [PiLp.inner_apply, Fin.sum_univ_two, planarBilinDot_def]; simp [conjPlanarVec_apply, mul_comm]

/-- For a real vector `ν ∈ ℝ^2` embedded into `ℂ^2`, the Hermitian inner product against `w`
coincides with `planarBilinDot`. -/
theorem inner_planarVecMk_ofReal_left (nu : EuclideanSpace ℝ (Fin 2))
    (w : EuclideanSpace ℂ (Fin 2)) :
    ⟪planarVecMk (nu 0 : ℂ) (nu 1 : ℂ), w⟫_ℂ =
      planarBilinDot (planarVecMk (nu 0 : ℂ) (nu 1 : ℂ)) w := by
  rw [PiLp.inner_apply, Fin.sum_univ_two, planarBilinDot_def]; simp [Complex.conj_ofReal, mul_comm]

/-- Complex-bilinear Betti current `B^{bil}_{λ,μ}(u, v)(x) ∈ ℂ^2` with `j`-th component
`∑ i, (σ_{λ,μ}(u)_{ij}(x) v_i(x) - u_i(x) σ_{λ,μ}(v)_{ij}(x))`. -/
noncomputable def bettiCurrentBilin (lam mu : ℝ)
    (u v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℂ (Fin 2) :=
  planarVecMk
    (∑ i : Fin 2, (cauchyStress lam mu u x i 0 * v x i - u x i * cauchyStress lam mu v x i 0))
    (∑ i : Fin 2, (cauchyStress lam mu u x i 1 * v x i - u x i * cauchyStress lam mu v x i 1))

/-- Definitional unfolding of `bettiCurrentBilin`. -/
lemma bettiCurrentBilin_def (lam mu : ℝ)
    (u v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)) (x : EuclideanSpace ℝ (Fin 2)) :
    bettiCurrentBilin lam mu u v x =
      planarVecMk
        (∑ i : Fin 2, (cauchyStress lam mu u x i 0 * v x i - u x i * cauchyStress lam mu v x i 0))
        (∑ i : Fin 2,
          (cauchyStress lam mu u x i 1 * v x i - u x i * cauchyStress lam mu v x i 1)) := rfl

/-- Coordinate evaluation of the complex-bilinear Betti current `bettiCurrentBilin`. -/
@[simp, grind =] lemma bettiCurrentBilin_apply (lam mu : ℝ)
    (u v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) (j : Fin 2) :
    bettiCurrentBilin lam mu u v x j =
      ∑ i : Fin 2, (cauchyStress lam mu u x i j * v x i - u x i * cauchyStress lam mu v x i j) := by
  fin_cases j <;> rfl

/-- The complex-bilinear Betti current vanishes identically on the diagonal `u = v`. -/
@[simp, grind =] lemma bettiCurrentBilin_self (lam mu : ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)) (x : EuclideanSpace ℝ (Fin 2)) :
    bettiCurrentBilin lam mu u u x = 0 := by
  apply euclideanFinTwo_ext <;> simp [bettiCurrentBilin_apply, mul_comm]

/-- Skew-symmetry `B^{bil}_{λ,μ}(v, u) = -B^{bil}_{λ,μ}(u, v)` of the bilinear Betti current. -/
lemma bettiCurrentBilin_swap (lam mu : ℝ)
    (u v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)) (x : EuclideanSpace ℝ (Fin 2)) :
    bettiCurrentBilin lam mu v u x = -bettiCurrentBilin lam mu u v x := by
  apply euclideanFinTwo_ext <;>
    (simp only [bettiCurrentBilin_apply, PiLp.neg_apply, Fin.sum_univ_two]; ring)

/-- Hermitian (sesquilinear) Betti current `B^{sesq}_{λ,μ}(u, v)(x) ∈ ℂ^2` with `j`-th component
`∑ i, (star (σ_{λ,μ}(u)_{ij}(x)) v_i(x) - star (u_i(x)) σ_{λ,μ}(v)_{ij}(x))`. -/
noncomputable def bettiCurrentSesq (lam mu : ℝ)
    (u v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℂ (Fin 2) :=
  planarVecMk
    (∑ i : Fin 2,
      (star (cauchyStress lam mu u x i 0) * v x i - star (u x i) * cauchyStress lam mu v x i 0))
    (∑ i : Fin 2,
      (star (cauchyStress lam mu u x i 1) * v x i - star (u x i) * cauchyStress lam mu v x i 1))

/-- Definitional unfolding of `bettiCurrentSesq`. -/
lemma bettiCurrentSesq_def (lam mu : ℝ)
    (u v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)) (x : EuclideanSpace ℝ (Fin 2)) :
    bettiCurrentSesq lam mu u v x =
      planarVecMk
        (∑ i : Fin 2,
          (star (cauchyStress lam mu u x i 0) * v x i - star (u x i) * cauchyStress lam mu v x i 0))
        (∑ i : Fin 2, (star (cauchyStress lam mu u x i 1) * v x i -
          star (u x i) * cauchyStress lam mu v x i 1)) := rfl

/-- Coordinate evaluation of the Hermitian Betti current `bettiCurrentSesq`. -/
@[simp, grind =] lemma bettiCurrentSesq_apply (lam mu : ℝ)
    (u v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) (j : Fin 2) :
    bettiCurrentSesq lam mu u v x j = ∑ i : Fin 2,
      (star (cauchyStress lam mu u x i j) * v x i -
        star (u x i) * cauchyStress lam mu v x i j) := by
  fin_cases j <;> rfl

/-- Bridge expressing `bettiCurrentSesq` as `bettiCurrentBilin` on the conjugate of `u`. -/
lemma bettiCurrentSesq_eq_bettiCurrentBilin_conj (lam mu : ℝ)
    (u v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)) (x : EuclideanSpace ℝ (Fin 2)) :
    bettiCurrentSesq lam mu u v x =
      bettiCurrentBilin lam mu (fun y ↦ conjPlanarVec (u y)) v x := by
  have hconj : (fun y ↦ conjPlanarVec (u y)) =
      fun y ↦ planarVecMk (star (u y 0)) (star (u y 1)) := by
    ext y i; fin_cases i <;> simp [conjPlanarVec_apply]
  apply euclideanFinTwo_ext <;>
    (rw [bettiCurrentSesq_apply, hconj, bettiCurrentBilin_apply, cauchyStress_conj];
     simp [Matrix.map_apply])

/-- Time-averaged outward elastic power flux density
`P_{λ,μ}(u; ν)(x) = Im ⟪u(x), T_{λ,μ}(u, ν)(x)⟫_ℂ` across outward normal `ν ∈ ℝ^2`. -/
noncomputable def elasticPowerFlux (lam mu : ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2))
    (nu x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (⟪u x, conormalTraction lam mu u nu x⟫_ℂ).im

/-- Definitional unfolding of `elasticPowerFlux`. -/
lemma elasticPowerFlux_def (lam mu : ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)) (nu x : EuclideanSpace ℝ (Fin 2)) :
    elasticPowerFlux lam mu u nu x = (⟪u x, conormalTraction lam mu u nu x⟫_ℂ).im := rfl

/-- The outward elastic power flux vanishes across the zero normal vector. -/
@[simp, grind =] lemma elasticPowerFlux_zero_normal (lam mu : ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)) (x : EuclideanSpace ℝ (Fin 2)) :
    elasticPowerFlux lam mu u 0 x = 0 := by
  have htr : conormalTraction lam mu u 0 x = 0 := by
    apply euclideanFinTwo_ext <;> simp [conormalTraction_apply]
  simp [elasticPowerFlux_def, htr]

/-- Time-averaged elastic Poynting energy-flux vector field `J_{λ,μ}(u)(x) ∈ ℝ^2` with `j`-th
component `Im (∑ i, star (u_i(x)) * σ_{λ,μ}(u)_{ij}(x))`. -/
noncomputable def elasticPoyntingVec (lam mu : ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  planarRealVecMk
    (∑ i : Fin 2, star (u x i) * cauchyStress lam mu u x i 0).im
    (∑ i : Fin 2, star (u x i) * cauchyStress lam mu u x i 1).im

/-- Definitional unfolding of `elasticPoyntingVec`. -/
lemma elasticPoyntingVec_def (lam mu : ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)) (x : EuclideanSpace ℝ (Fin 2)) :
    elasticPoyntingVec lam mu u x =
      planarRealVecMk
        (∑ i : Fin 2, star (u x i) * cauchyStress lam mu u x i 0).im
        (∑ i : Fin 2, star (u x i) * cauchyStress lam mu u x i 1).im := rfl

/-- Coordinate evaluation of the elastic Poynting energy-flux vector `elasticPoyntingVec`. -/
@[simp, grind =] lemma elasticPoyntingVec_apply (lam mu : ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) (j : Fin 2) :
    elasticPoyntingVec lam mu u x j =
      (∑ i : Fin 2, star (u x i) * cauchyStress lam mu u x i j).im := by fin_cases j <;> rfl

private lemma star_sub_self_eq_neg_two_I_mul_im (z : ℂ) :
    star z - z = -(2 : ℂ) * Complex.I * (z.im : ℂ) := by
  refine Complex.ext (by simp) (by simp; ring)

/-- Diagonal relation `B^{sesq}_{λ,μ}(u, u)_j = -2 i J_{λ,μ}(u)_j` between the self-paired
Hermitian Betti current and the elastic Poynting vector. -/
lemma bettiCurrentSesq_self_apply (lam mu : ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) (j : Fin 2) :
    bettiCurrentSesq lam mu u u x j =
      -(2 : ℂ) * Complex.I * (elasticPoyntingVec lam mu u x j : ℂ) := by
  have hsum : ∑ i : Fin 2,
      (star (cauchyStress lam mu u x i j) * u x i - star (u x i) * cauchyStress lam mu u x i j) =
        star (∑ i : Fin 2, star (u x i) * cauchyStress lam mu u x i j) -
          ∑ i : Fin 2, star (u x i) * cauchyStress lam mu u x i j := by
    simp only [Fin.sum_univ_two, star_add, star_mul', star_star]; ring
  rw [bettiCurrentSesq_apply, hsum, elasticPoyntingVec_apply, star_sub_self_eq_neg_two_I_mul_im]

/-- Real planar divergence `div F(x) = ∂_0 F_0(x) + ∂_1 F_1(x)` of a real vector field
`F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def planarRealDiv (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  fderiv ℝ (fun y ↦ F y 0) x (planarBasis 0) + fderiv ℝ (fun y ↦ F y 1) x (planarBasis 1)

/-- Definitional unfolding of `planarRealDiv`. -/
lemma planarRealDiv_def (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) :
    planarRealDiv F x =
      fderiv ℝ (fun y ↦ F y 0) x (planarBasis 0) +
        fderiv ℝ (fun y ↦ F y 1) x (planarBasis 1) := rfl

/-- Sum form `∑ j : Fin 2, ∂_j F_j(x)` of the real planar divergence `planarRealDiv`. -/
lemma planarRealDiv_eq_sum (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) :
    planarRealDiv F x = ∑ j : Fin 2, fderiv ℝ (fun y ↦ F y j) x (planarBasis j) := by
  rw [Fin.sum_univ_two, planarRealDiv_def]

/-- The real planar divergence of the zero vector field vanishes. -/
@[simp, grind =] lemma planarRealDiv_zero (x : EuclideanSpace ℝ (Fin 2)) :
    planarRealDiv 0 x = 0 := by simp [planarRealDiv_def]

end BettiDefinitions

/-! ### Pointwise Betti–Green Identities and Monochromatic Flux Conservation -/

section BettiIdentities
private lemma differentiableAt_cauchyStress_entry (lam mu : ℝ)
    {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)}
    {x : EuclideanSpace ℝ (Fin 2)} (hu : ContDiffAt ℝ 2 u x) (i j : Fin 2) :
    DifferentiableAt ℝ (fun y ↦ cauchyStress lam mu u y i j) x := by
  have hdiv : DifferentiableAt ℝ (planarDiv u) x :=
    ((hu.coord 0).differentiableAt_planarPartial 0).add
      ((hu.coord 1).differentiableAt_planarPartial 1)
  have hpart : ∀ a b : Fin 2, DifferentiableAt ℝ (planarPartial b (fun y ↦ u y a)) x :=
    fun a b ↦ (hu.coord a).differentiableAt_planarPartial b
  have heq : (fun y ↦ cauchyStress lam mu u y i j) =
      fun y ↦ (lam : ℂ) * planarDiv u y * (1 : Matrix (Fin 2) (Fin 2) ℂ) i j +
        (mu : ℂ) * (planarPartial j (fun z ↦ u z i) y + planarPartial i (fun z ↦ u z j) y) := by
    ext y; rw [cauchyStress_apply]
  rw [heq]
  exact ((hdiv.const_mul (lam : ℂ)).mul_const _).add
    (((hpart i j).add (hpart j i)).const_mul (mu : ℂ))

private lemma differentiableAt_star_fn {f : EuclideanSpace ℝ (Fin 2) → ℂ}
    {x : EuclideanSpace ℝ (Fin 2)} (hf : DifferentiableAt ℝ f x) :
    DifferentiableAt ℝ (fun y ↦ star (f y)) x :=
  Complex.conjCLE.differentiableAt.comp x hf

/-- Normal contraction of the complex-bilinear Betti current along `ν ∈ ℝ^2`:
`B^{bil}_{λ,μ}(u, v)(x) • ν = T_{λ,μ}(u, ν)(x) • v(x) - u(x) • T_{λ,μ}(v, ν)(x)`. -/
theorem planarBilinDot_bettiCurrentBilin_real (lam mu : ℝ)
    (u v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)) (nu x : EuclideanSpace ℝ (Fin 2)) :
    planarBilinDot (bettiCurrentBilin lam mu u v x) (planarVecMk (nu 0 : ℂ) (nu 1 : ℂ)) =
      planarBilinDot (conormalTraction lam mu u nu x) (v x) -
        planarBilinDot (u x) (conormalTraction lam mu v nu x) := by
  simp only [planarBilinDot_def, bettiCurrentBilin_apply, conormalTraction_apply,
    planarVecMk_zero_apply, planarVecMk_one_apply, Fin.sum_univ_two]; ring

/-- Normal contraction of the Hermitian Betti current along `ν ∈ ℝ^2`:
`B^{sesq}_{λ,μ}(u, v)(x) • ν = ⟪T_{λ,μ}(u, ν)(x), v(x)⟫_ℂ - ⟪u(x), T_{λ,μ}(v, ν)(x)⟫_ℂ`. -/
theorem planarBilinDot_bettiCurrentSesq_real (lam mu : ℝ)
    (u v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)) (nu x : EuclideanSpace ℝ (Fin 2)) :
    planarBilinDot (bettiCurrentSesq lam mu u v x) (planarVecMk (nu 0 : ℂ) (nu 1 : ℂ)) =
      ⟪conormalTraction lam mu u nu x, v x⟫_ℂ - ⟪u x, conormalTraction lam mu v nu x⟫_ℂ := by
  rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [planarBilinDot_def, bettiCurrentSesq_apply, conormalTraction_apply,
    planarVecMk_zero_apply, planarVecMk_one_apply, Fin.sum_univ_two, RCLike.inner_apply,
    map_add, map_mul, Complex.conj_ofReal, Complex.star_def]; ring

/-- Normal contraction of the elastic Poynting vector along `ν ∈ ℝ^2` recovers the outward elastic
power flux density: `⟪J_{λ,μ}(u)(x), ν⟫_ℝ = P_{λ,μ}(u; ν)(x)`. -/
theorem inner_elasticPoyntingVec_eq_elasticPowerFlux (lam mu : ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)) (nu x : EuclideanSpace ℝ (Fin 2)) :
    ⟪elasticPoyntingVec lam mu u x, nu⟫_ℝ = elasticPowerFlux lam mu u nu x := by
  rw [PiLp.inner_apply, Fin.sum_univ_two, elasticPowerFlux_def, PiLp.inner_apply, Fin.sum_univ_two]
  simp only [elasticPoyntingVec_apply, conormalTraction_apply, Fin.sum_univ_two,
    RCLike.inner_apply, Complex.star_def]
  simp [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]; ring

/-- Pointwise first Betti–Green identity: for `u` that is `C^2` at `x` and `v` differentiable at
`x`,
`∑ j, ∂_j (∑ i, star (σ_{λ,μ}(u)_{ij}) v_i)(x) = ⟪L_{λ,μ} u(x), v(x)⟫_ℂ + W_{λ,μ}(Du(x), Dv(x))`. -/
theorem first_betti_identity (lam mu : ℝ)
    {u v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)}
    {x : EuclideanSpace ℝ (Fin 2)} (hu : ContDiffAt ℝ 2 u x) (hv : DifferentiableAt ℝ v x) :
    ∑ j : Fin 2, planarPartial j
      (fun y ↦ ∑ i : Fin 2, star (cauchyStress lam mu u y i j) * v y i) x =
      ⟪lameNavierOp lam mu u x, v x⟫_ℂ +
        strainEnergySesq lam mu (dispJacobian u x) (dispJacobian v x) := by
  have hstep : ∀ j : Fin 2,
      planarPartial j (fun y ↦ ∑ i : Fin 2, star (cauchyStress lam mu u y i j) * v y i) x =
        ∑ i : Fin 2, (star (cauchyStress lam mu u x i j) * planarPartial j (fun y ↦ v y i) x +
          star (planarPartial j (fun y ↦ cauchyStress lam mu u y i j) x) * v x i) := fun j ↦ by
    rw [planarPartial_sum Finset.univ j (fun i _ ↦
      (differentiableAt_star_fn (differentiableAt_cauchyStress_entry lam mu hu i j)).fun_mul
        (hv.coord i))]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [planarPartial_mul j
      (differentiableAt_star_fn (differentiableAt_cauchyStress_entry lam mu hu i j)) (hv.coord i),
      planarPartial_star]
  simp_rw [hstep, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun j i ↦ star (cauchyStress lam mu u x i j) *
      planarPartial j (fun y ↦ v y i) x),
    Finset.sum_comm (f := fun j i ↦
      star (planarPartial j (fun y ↦ cauchyStress lam mu u y i j) x) * v x i)]
  have hlame : ∑ i : Fin 2, ∑ j : Fin 2,
      star (planarPartial j (fun y ↦ cauchyStress lam mu u y i j) x) * v x i =
        ⟪lameNavierOp lam mu u x, v x⟫_ℂ := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_mul, ← star_sum, sum_planarPartial_cauchyStress_eq_lameNavierOp lam mu hu i,
      RCLike.inner_apply, Complex.star_def, mul_comm]
  have hstrain : ∑ i : Fin 2, ∑ j : Fin 2,
      star (cauchyStress lam mu u x i j) * planarPartial j (fun y ↦ v y i) x =
        strainEnergySesq lam mu (dispJacobian u x) (dispJacobian v x) := by
    simp_rw [← dispJacobian_apply v x, ← frobeniusInner_def, cauchyStress_def,
      frobeniusInner_hookeTensor_right]
  rw [hstrain, hlame, add_comm]

/-- Pointwise Hermitian second Betti–Green identity: for `u, v` that are `C^2` at `x`,
`div B^{sesq}_{λ,μ}(u, v)(x) = ⟪L_{λ,μ} u(x), v(x)⟫_ℂ - ⟪u(x), L_{λ,μ} v(x)⟫_ℂ`. -/
theorem planarDiv_bettiCurrentSesq (lam mu : ℝ)
    {u v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)}
    {x : EuclideanSpace ℝ (Fin 2)} (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x) :
    planarDiv (bettiCurrentSesq lam mu u v) x =
      ⟪lameNavierOp lam mu u x, v x⟫_ℂ - ⟪u x, lameNavierOp lam mu v x⟫_ℂ := by
  have hu_diff := (hu.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)).differentiableAt one_ne_zero
  have hv_diff := (hv.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)).differentiableAt one_ne_zero
  have hb1 := first_betti_identity lam mu hu hv_diff
  have hb2 := congr_arg star (first_betti_identity lam mu hv hu_diff)
  have hstar_inner : star ⟪lameNavierOp lam mu v x, u x⟫_ℂ = ⟪u x, lameNavierOp lam mu v x⟫_ℂ :=
    by simp
  rw [star_add, star_strainEnergySesq, hstar_inner] at hb2
  have hdiv : planarDiv (bettiCurrentSesq lam mu u v) x =
      (∑ j : Fin 2, planarPartial j
        (fun y ↦ ∑ i : Fin 2, star (cauchyStress lam mu u y i j) * v y i) x) -
      star (∑ j : Fin 2, planarPartial j
        (fun y ↦ ∑ i : Fin 2, star (cauchyStress lam mu v y i j) * u y i) x) := by
    rw [planarDiv_eq_sum, star_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hf1 : DifferentiableAt ℝ
        (fun y ↦ ∑ i : Fin 2, star (cauchyStress lam mu u y i j) * v y i) x :=
      DifferentiableAt.fun_sum fun i _ ↦
        (differentiableAt_star_fn (differentiableAt_cauchyStress_entry lam mu hu i j)).mul
          (hv_diff.coord i)
    have hf2 : DifferentiableAt ℝ
        (fun y ↦ ∑ i : Fin 2, star (u y i) * cauchyStress lam mu v y i j) x :=
      DifferentiableAt.fun_sum fun i _ ↦
        (differentiableAt_star_fn (hu_diff.coord i)).mul
          (differentiableAt_cauchyStress_entry lam mu hv i j)
    have hsub : (fun y ↦ bettiCurrentSesq lam mu u v y j) =
        fun y ↦ (∑ i : Fin 2, star (cauchyStress lam mu u y i j) * v y i) -
          (∑ i : Fin 2, star (u y i) * cauchyStress lam mu v y i j) := by
      ext y; rw [bettiCurrentSesq_apply, Finset.sum_sub_distrib]
    have hstar_fn : (fun y ↦ ∑ i : Fin 2, star (u y i) * cauchyStress lam mu v y i j) =
        fun y ↦ star (∑ i : Fin 2, star (cauchyStress lam mu v y i j) * u y i) := by
      ext y; simp [star_mul', mul_comm]
    rw [hsub, planarPartial_sub j hf1 hf2, hstar_fn, planarPartial_star]
  rw [hdiv, hb1, hb2]; ring

private lemma contDiffAt_conjPlanarVec {n : ℕ∞ω}
    {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)}
    {x : EuclideanSpace ℝ (Fin 2)} (hu : ContDiffAt ℝ n u x) :
    ContDiffAt ℝ n (fun y ↦ conjPlanarVec (u y)) x := by
  let L : Fin 2 → ℂ →L[ℝ] EuclideanSpace ℂ (Fin 2) := fun i ↦
    (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ)
      (EuclideanSpace.single i (1 : ℂ))).restrictScalars ℝ
  have heq : (fun y ↦ conjPlanarVec (u y)) =
      fun y ↦ L 0 (Complex.conjCLE (u y 0)) + L 1 (Complex.conjCLE (u y 1)) := by
    ext y i; fin_cases i <;> simp [L, conjPlanarVec_apply]
  rw [heq]
  exact (((hu.coord 0).continuousLinearMap_comp
    Complex.conjCLE.toContinuousLinearMap).continuousLinearMap_comp (L 0)).add
    (((hu.coord 1).continuousLinearMap_comp
      Complex.conjCLE.toContinuousLinearMap).continuousLinearMap_comp (L 1))

private lemma lameNavierOp_conjPlanarVec (lam mu : ℝ)
    {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)}
    {x : EuclideanSpace ℝ (Fin 2)} (hu : ContDiffAt ℝ 2 u x) :
    lameNavierOp lam mu (fun y ↦ conjPlanarVec (u y)) x =
      conjPlanarVec (lameNavierOp lam mu u x) := by
  have hconj : (fun y ↦ conjPlanarVec (u y)) =
      fun y ↦ planarVecMk (star (u y 0)) (star (u y 1)) := by
    ext y i; fin_cases i <;> simp [conjPlanarVec_apply]
  have hcoord : ∀ i : Fin 2,
      lameNavierOp lam mu (fun y ↦ conjPlanarVec (u y)) x i =
        conjPlanarVec (lameNavierOp lam mu u x) i := fun i ↦ by
    rw [← sum_planarPartial_cauchyStress_eq_lameNavierOp lam mu (contDiffAt_conjPlanarVec hu) i,
      conjPlanarVec_apply, ← sum_planarPartial_cauchyStress_eq_lameNavierOp lam mu hu i, star_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have heq : (fun y ↦ cauchyStress lam mu (fun z ↦ conjPlanarVec (u z)) y i j) =
        fun y ↦ star (cauchyStress lam mu u y i j) := by
      ext y; rw [hconj, cauchyStress_conj, Matrix.map_apply]
    rw [heq, planarPartial_star]
  exact euclideanFinTwo_ext (hcoord 0) (hcoord 1)

/-- Pointwise complex-bilinear second Betti–Green identity: for `u, v` that are `C^2` at `x`,
`div B^{bil}_{λ,μ}(u, v)(x) = L_{λ,μ} u(x) • v(x) - u(x) • L_{λ,μ} v(x)`. -/
theorem planarDiv_bettiCurrentBilin (lam mu : ℝ)
    {u v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)}
    {x : EuclideanSpace ℝ (Fin 2)} (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x) :
    planarDiv (bettiCurrentBilin lam mu u v) x =
      planarBilinDot (lameNavierOp lam mu u x) (v x) -
        planarBilinDot (u x) (lameNavierOp lam mu v x) := by
  have hcur : bettiCurrentBilin lam mu u v =
      bettiCurrentSesq lam mu (fun y ↦ conjPlanarVec (u y)) v := by
    ext y j; rw [bettiCurrentSesq_eq_bettiCurrentBilin_conj]
    have hcc : (fun z ↦ conjPlanarVec (conjPlanarVec (u z))) = u := by
      ext z i; simp [conjPlanarVec_apply]
    rw [hcc]
  rw [hcur, planarDiv_bettiCurrentSesq lam mu (contDiffAt_conjPlanarVec hu) hv,
    lameNavierOp_conjPlanarVec lam mu hu, inner_conjPlanarVec_left, inner_conjPlanarVec_left]

/-- Pointwise divergence-free conservation of the complex-bilinear Betti current for solutions of
`kupradzeNavierOp lam mu rho omega u x = 0` and `kupradzeNavierOp lam mu rho omega v x = 0`. -/
theorem planarDiv_bettiCurrentBilin_eq_zero_of_kupradzeNavierOp {lam mu rho omega : ℝ}
    {u v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)}
    {x : EuclideanSpace ℝ (Fin 2)} (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x)
    (huK : kupradzeNavierOp lam mu rho omega u x = 0)
    (hvK : kupradzeNavierOp lam mu rho omega v x = 0) :
    planarDiv (bettiCurrentBilin lam mu u v) x = 0 := by
  have huL : lameNavierOp lam mu u x = -(((rho * omega ^ 2 : ℝ) : ℂ) • u x) :=
    eq_neg_of_add_eq_zero_left (by rwa [← kupradzeNavierOp_def])
  have hvL : lameNavierOp lam mu v x = -(((rho * omega ^ 2 : ℝ) : ℂ) • v x) :=
    eq_neg_of_add_eq_zero_left (by rwa [← kupradzeNavierOp_def])
  rw [planarDiv_bettiCurrentBilin lam mu hu hv, huL, hvL]
  simp only [planarBilinDot_def, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]; ring

/-- Pointwise divergence-free conservation of the Hermitian Betti current for solutions of
`kupradzeNavierOp lam mu rho omega u x = 0` and `kupradzeNavierOp lam mu rho omega v x = 0`. -/
theorem planarDiv_bettiCurrentSesq_eq_zero_of_kupradzeNavierOp {lam mu rho omega : ℝ}
    {u v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)}
    {x : EuclideanSpace ℝ (Fin 2)} (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x)
    (huK : kupradzeNavierOp lam mu rho omega u x = 0)
    (hvK : kupradzeNavierOp lam mu rho omega v x = 0) :
    planarDiv (bettiCurrentSesq lam mu u v) x = 0 := by
  have huL : lameNavierOp lam mu u x = -(((rho * omega ^ 2 : ℝ) : ℂ) • u x) :=
    eq_neg_of_add_eq_zero_left (by rwa [← kupradzeNavierOp_def])
  have hvL : lameNavierOp lam mu v x = -(((rho * omega ^ 2 : ℝ) : ℂ) • v x) :=
    eq_neg_of_add_eq_zero_left (by rwa [← kupradzeNavierOp_def])
  rw [planarDiv_bettiCurrentSesq lam mu hu hv, huL, hvL, inner_neg_left, inner_smul_left,
    inner_neg_right, inner_smul_right, Complex.conj_ofReal]; ring

/-- Pointwise divergence-free conservation of the time-averaged elastic Poynting energy-flux vector
field for monochromatic solutions (`kupradzeNavierOp lam mu rho omega u x = 0`). -/
theorem planarRealDiv_elasticPoyntingVec_eq_zero_of_kupradzeNavierOp {lam mu rho omega : ℝ}
    {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)}
    {x : EuclideanSpace ℝ (Fin 2)} (hu : ContDiffAt ℝ 2 u x)
    (huK : kupradzeNavierOp lam mu rho omega u x = 0) :
    planarRealDiv (elasticPoyntingVec lam mu u) x = 0 := by
  have hu_diff := (hu.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)).differentiableAt one_ne_zero
  have hsesq0 := planarDiv_bettiCurrentSesq_eq_zero_of_kupradzeNavierOp hu hu huK huK
  have hpart : ∀ j : Fin 2,
      planarPartial j (fun y ↦ bettiCurrentSesq lam mu u u y j) x =
        -(2 : ℂ) * Complex.I * (fderiv ℝ (fun y ↦ elasticPoyntingVec lam mu u y j) x
          (planarBasis j) : ℂ) := fun j ↦ by
    have hz_diff : DifferentiableAt ℝ
        (fun y ↦ ∑ i : Fin 2, star (u y i) * cauchyStress lam mu u y i j) x :=
      DifferentiableAt.fun_sum fun i _ ↦
        (differentiableAt_star_fn (hu_diff.coord i)).mul
          (differentiableAt_cauchyStress_entry lam mu hu i j)
    have him : HasFDerivAt (fun y ↦ elasticPoyntingVec lam mu u y j)
        (Complex.imCLM.comp (fderiv ℝ
          (fun y ↦ ∑ i : Fin 2, star (u y i) * cauchyStress lam mu u y i j) x)) x := by
      have heq : (fun y ↦ elasticPoyntingVec lam mu u y j) =
          fun y ↦ (∑ i : Fin 2, star (u y i) * cauchyStress lam mu u y i j).im := by
        ext y; exact elasticPoyntingVec_apply lam mu u y j
      rw [heq]; exact Complex.imCLM.hasFDerivAt.comp x hz_diff.hasFDerivAt
    have hofReal : HasFDerivAt (fun y ↦ (elasticPoyntingVec lam mu u y j : ℂ))
        (Complex.ofRealCLM.comp (Complex.imCLM.comp (fderiv ℝ
          (fun y ↦ ∑ i : Fin 2, star (u y i) * cauchyStress lam mu u y i j) x))) x :=
      Complex.ofRealCLM.hasFDerivAt.comp x him
    have hcur : (fun y ↦ bettiCurrentSesq lam mu u u y j) =
        fun y ↦ (-(2 : ℂ) * Complex.I) * (elasticPoyntingVec lam mu u y j : ℂ) := by
      ext y; exact bettiCurrentSesq_self_apply lam mu u y j
    rw [hcur, planarPartial_const_mul, hofReal.planarPartial j, him.fderiv]
    simp [ContinuousLinearMap.comp_apply]
  rw [planarDiv_eq_sum, Fin.sum_univ_two, hpart 0, hpart 1] at hsesq0
  have hcomb : -(2 : ℂ) * Complex.I * (planarRealDiv (elasticPoyntingVec lam mu u) x : ℂ) = 0 := by
    rw [planarRealDiv_def, Complex.ofReal_add]; linear_combination hsesq0
  have hne : -(2 : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr two_ne_zero) Complex.I_ne_zero
  exact Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp hcomb).resolve_left hne)

/-- Open-set version: `div B^{bil}_{λ,μ}(u, v) = 0` on `Ω` for `C^2` monochromatic solutions. -/
theorem planarDiv_bettiCurrentBilin_eq_zero_on_open {lam mu rho omega : ℝ}
    {u v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)}
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hΩ : IsOpen Ω)
    (hu : ContDiffOn ℝ 2 u Ω) (hv : ContDiffOn ℝ 2 v Ω)
    (huK : ∀ x ∈ Ω, kupradzeNavierOp lam mu rho omega u x = 0)
    (hvK : ∀ x ∈ Ω, kupradzeNavierOp lam mu rho omega v x = 0)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ Ω) :
    planarDiv (bettiCurrentBilin lam mu u v) x = 0 :=
  planarDiv_bettiCurrentBilin_eq_zero_of_kupradzeNavierOp
    (hu.contDiffAt (hΩ.mem_nhds hx)) (hv.contDiffAt (hΩ.mem_nhds hx)) (huK x hx) (hvK x hx)

/-- Open-set version: `div B^{sesq}_{λ,μ}(u, v) = 0` on `Ω` for `C^2` monochromatic solutions. -/
theorem planarDiv_bettiCurrentSesq_eq_zero_on_open {lam mu rho omega : ℝ}
    {u v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)}
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hΩ : IsOpen Ω)
    (hu : ContDiffOn ℝ 2 u Ω) (hv : ContDiffOn ℝ 2 v Ω)
    (huK : ∀ x ∈ Ω, kupradzeNavierOp lam mu rho omega u x = 0)
    (hvK : ∀ x ∈ Ω, kupradzeNavierOp lam mu rho omega v x = 0)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ Ω) :
    planarDiv (bettiCurrentSesq lam mu u v) x = 0 :=
  planarDiv_bettiCurrentSesq_eq_zero_of_kupradzeNavierOp
    (hu.contDiffAt (hΩ.mem_nhds hx)) (hv.contDiffAt (hΩ.mem_nhds hx)) (huK x hx) (hvK x hx)

/-- Open-set version: `div J_{λ,μ}(u) = 0` on `Ω` for `C^2` monochromatic solutions. -/
theorem planarRealDiv_elasticPoyntingVec_eq_zero_on_open {lam mu rho omega : ℝ}
    {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)}
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hΩ : IsOpen Ω) (hu : ContDiffOn ℝ 2 u Ω)
    (huK : ∀ x ∈ Ω, kupradzeNavierOp lam mu rho omega u x = 0)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ Ω) :
    planarRealDiv (elasticPoyntingVec lam mu u) x = 0 :=
  planarRealDiv_elasticPoyntingVec_eq_zero_of_kupradzeNavierOp
    (hu.contDiffAt (hΩ.mem_nhds hx)) (huK x hx)

end BettiIdentities

/-! ### Longitudinal/Transverse Projections, Radiation Impedance, and Rellich–Kupradze Theory -/

section KupradzeRadiation

/-- Longitudinal projection `Π_p(x̂) w = (x̂ • w) x̂` onto `x̂ ∈ ℝ^2` in `ℂ^2`. -/
noncomputable def longitudinalProj (xhat : EuclideanSpace ℝ (Fin 2))
    (w : EuclideanSpace ℂ (Fin 2)) : EuclideanSpace ℂ (Fin 2) :=
  (planarBilinDot (planarVecMk (xhat 0 : ℂ) (xhat 1 : ℂ)) w) • planarVecMk (xhat 0 : ℂ) (xhat 1 : ℂ)

/-- Definitional unfolding of `longitudinalProj`. -/
lemma longitudinalProj_def (xhat : EuclideanSpace ℝ (Fin 2)) (w : EuclideanSpace ℂ (Fin 2)) :
    longitudinalProj xhat w =
      (planarBilinDot (planarVecMk (xhat 0 : ℂ) (xhat 1 : ℂ)) w) •
        planarVecMk (xhat 0 : ℂ) (xhat 1 : ℂ) := rfl

/-- Coordinate evaluation of the longitudinal projection `longitudinalProj xhat w`. -/
@[simp, grind =] lemma longitudinalProj_apply (xhat : EuclideanSpace ℝ (Fin 2))
    (w : EuclideanSpace ℂ (Fin 2)) (i : Fin 2) :
    longitudinalProj xhat w i = ((xhat 0 : ℂ) * w 0 + (xhat 1 : ℂ) * w 1) * (xhat i : ℂ) := by
  fin_cases i <;> rfl

/-- Hermitian inner-product representation of `longitudinalProj`: `Π_p(x̂) w = ⟪x̂, w⟫_ℂ • x̂`. -/
theorem longitudinalProj_eq_inner_smul (xhat : EuclideanSpace ℝ (Fin 2))
    (w : EuclideanSpace ℂ (Fin 2)) :
    longitudinalProj xhat w =
      ⟪planarVecMk (xhat 0 : ℂ) (xhat 1 : ℂ), w⟫_ℂ • planarVecMk (xhat 0 : ℂ) (xhat 1 : ℂ) := by
  rw [longitudinalProj_def, inner_planarVecMk_ofReal_left]

/-- The longitudinal projection maps `0` to `0`. -/
@[simp, grind =] lemma longitudinalProj_zero (xhat : EuclideanSpace ℝ (Fin 2)) :
    longitudinalProj xhat 0 = 0 := by simp [longitudinalProj_def]

/-- Additivity of `longitudinalProj`. -/
lemma longitudinalProj_add (xhat : EuclideanSpace ℝ (Fin 2)) (w₁ w₂ : EuclideanSpace ℂ (Fin 2)) :
    longitudinalProj xhat (w₁ + w₂) = longitudinalProj xhat w₁ + longitudinalProj xhat w₂ := by
  rw [longitudinalProj_def, planarBilinDot_add_right, add_smul, ← longitudinalProj_def,
    ← longitudinalProj_def]

/-- Subtractivity of `longitudinalProj`. -/
lemma longitudinalProj_sub (xhat : EuclideanSpace ℝ (Fin 2)) (w₁ w₂ : EuclideanSpace ℂ (Fin 2)) :
    longitudinalProj xhat (w₁ - w₂) = longitudinalProj xhat w₁ - longitudinalProj xhat w₂ := by
  rw [longitudinalProj_def, planarBilinDot_sub_right, sub_smul, ← longitudinalProj_def,
    ← longitudinalProj_def]

/-- Complex scalar homogeneity of `longitudinalProj`. -/
@[simp, grind =] lemma longitudinalProj_smul (xhat : EuclideanSpace ℝ (Fin 2)) (c : ℂ)
    (w : EuclideanSpace ℂ (Fin 2)) :
    longitudinalProj xhat (c • w) = c • longitudinalProj xhat w := by
  rw [longitudinalProj_def, planarBilinDot_smul_right, mul_smul, ← longitudinalProj_def]

/-- Complementary transverse projection `Π_s(x̂) w = w - Π_p(x̂) w` on
`EuclideanSpace ℂ (Fin 2)`. -/
noncomputable def transverseProj (xhat : EuclideanSpace ℝ (Fin 2))
    (w : EuclideanSpace ℂ (Fin 2)) : EuclideanSpace ℂ (Fin 2) := w - longitudinalProj xhat w

/-- Definitional unfolding of `transverseProj`. -/
lemma transverseProj_def (xhat : EuclideanSpace ℝ (Fin 2)) (w : EuclideanSpace ℂ (Fin 2)) :
    transverseProj xhat w = w - longitudinalProj xhat w := rfl

/-- Coordinate evaluation of the transverse projection `transverseProj xhat w`. -/
@[simp, grind =] lemma transverseProj_apply (xhat : EuclideanSpace ℝ (Fin 2))
    (w : EuclideanSpace ℂ (Fin 2)) (i : Fin 2) :
    transverseProj xhat w i = w i - longitudinalProj xhat w i := rfl

/-- Completeness identity `Π_p(x̂) w + Π_s(x̂) w = w` for the complementary projections. -/
@[simp, grind =] lemma longitudinalProj_add_transverseProj (xhat : EuclideanSpace ℝ (Fin 2))
    (w : EuclideanSpace ℂ (Fin 2)) : longitudinalProj xhat w + transverseProj xhat w = w := by
  rw [transverseProj_def, add_sub_cancel]

/-- The transverse projection maps `0` to `0`. -/
@[simp, grind =] lemma transverseProj_zero (xhat : EuclideanSpace ℝ (Fin 2)) :
    transverseProj xhat 0 = 0 := by simp [transverseProj_def]

/-- Additivity of `transverseProj`. -/
lemma transverseProj_add (xhat : EuclideanSpace ℝ (Fin 2)) (w₁ w₂ : EuclideanSpace ℂ (Fin 2)) :
    transverseProj xhat (w₁ + w₂) = transverseProj xhat w₁ + transverseProj xhat w₂ := by
  rw [transverseProj_def, transverseProj_def, transverseProj_def, longitudinalProj_add]; abel

/-- Subtractivity of `transverseProj`. -/
lemma transverseProj_sub (xhat : EuclideanSpace ℝ (Fin 2)) (w₁ w₂ : EuclideanSpace ℂ (Fin 2)) :
    transverseProj xhat (w₁ - w₂) = transverseProj xhat w₁ - transverseProj xhat w₂ := by
  rw [transverseProj_def, transverseProj_def, transverseProj_def, longitudinalProj_sub]; abel

/-- Complex scalar homogeneity of `transverseProj`. -/
@[simp, grind =] lemma transverseProj_smul (xhat : EuclideanSpace ℝ (Fin 2)) (c : ℂ)
    (w : EuclideanSpace ℂ (Fin 2)) :
    transverseProj xhat (c • w) = c • transverseProj xhat w := by
  rw [transverseProj_def, longitudinalProj_smul, ← smul_sub, ← transverseProj_def]

private lemma norm_sq_eq_one_coords {xhat : EuclideanSpace ℝ (Fin 2)} (hx : ‖xhat‖ = 1) :
    (xhat 0 : ℂ) ^ 2 + (xhat 1 : ℂ) ^ 2 = 1 := by
  have hsq : ‖xhat‖ ^ 2 = 1 := by rw [hx]; norm_num
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] at hsq
  exact_mod_cast hsq

/-- Idempotence `Π_p(x̂)(Π_p(x̂) w) = Π_p(x̂) w` for a unit vector `‖x̂‖ = 1`. -/
theorem longitudinalProj_idem {xhat : EuclideanSpace ℝ (Fin 2)} (hx : ‖xhat‖ = 1)
    (w : EuclideanSpace ℂ (Fin 2)) :
    longitudinalProj xhat (longitudinalProj xhat w) = longitudinalProj xhat w := by
  have hself : planarBilinDot (planarVecMk (xhat 0 : ℂ) (xhat 1 : ℂ))
      (planarVecMk (xhat 0 : ℂ) (xhat 1 : ℂ)) = 1 := by
    rw [planarBilinDot_planarVecMk]; linear_combination norm_sq_eq_one_coords hx
  conv_lhs => rw [longitudinalProj_def xhat w]
  rw [longitudinalProj_smul, longitudinalProj_def xhat (planarVecMk _ _), hself, one_smul,
    ← longitudinalProj_def]

/-- Mutual annihilation `Π_p(x̂)(Π_s(x̂) w) = 0` for `‖x̂‖ = 1`. -/
theorem longitudinalProj_transverseProj {xhat : EuclideanSpace ℝ (Fin 2)} (hx : ‖xhat‖ = 1)
    (w : EuclideanSpace ℂ (Fin 2)) : longitudinalProj xhat (transverseProj xhat w) = 0 := by
  rw [transverseProj_def, longitudinalProj_sub, longitudinalProj_idem hx, sub_self]

/-- Mutual annihilation `Π_s(x̂)(Π_p(x̂) w) = 0` for `‖x̂‖ = 1`. -/
theorem transverseProj_longitudinalProj {xhat : EuclideanSpace ℝ (Fin 2)} (hx : ‖xhat‖ = 1)
    (w : EuclideanSpace ℂ (Fin 2)) : transverseProj xhat (longitudinalProj xhat w) = 0 := by
  rw [transverseProj_def, longitudinalProj_idem hx, sub_self]

/-- Idempotence `Π_s(x̂)(Π_s(x̂) w) = Π_s(x̂) w` for a unit vector `‖x̂‖ = 1`. -/
theorem transverseProj_idem {xhat : EuclideanSpace ℝ (Fin 2)} (hx : ‖xhat‖ = 1)
    (w : EuclideanSpace ℂ (Fin 2)) :
    transverseProj xhat (transverseProj xhat w) = transverseProj xhat w := by
  rw [transverseProj_def, longitudinalProj_transverseProj hx, sub_zero]

/-- Explicit orthogonal-covector formula `Π_s(x̂) w = (x̂^⊥ • w) x̂^⊥` for `‖x̂‖ = 1`. -/
theorem transverseProj_eq_orthogVec {xhat : EuclideanSpace ℝ (Fin 2)} (hx : ‖xhat‖ = 1)
    (w : EuclideanSpace ℂ (Fin 2)) :
    transverseProj xhat w =
      (planarBilinDot (planarVecMk (orthogVec xhat 0 : ℂ) (orthogVec xhat 1 : ℂ)) w) •
        planarVecMk (orthogVec xhat 0 : ℂ) (orthogVec xhat 1 : ℂ) := by
  have hcoords := norm_sq_eq_one_coords hx
  apply euclideanFinTwo_ext
  · simp only [transverseProj_apply, longitudinalProj_apply, PiLp.smul_apply, planarBilinDot_def,
      planarVecMk_zero_apply, planarVecMk_one_apply, orthogVec_zero_apply, orthogVec_one_apply,
      Complex.ofReal_neg, smul_eq_mul]
    linear_combination -(w 0) * hcoords
  · simp only [transverseProj_apply, longitudinalProj_apply, PiLp.smul_apply, planarBilinDot_def,
      planarVecMk_zero_apply, planarVecMk_one_apply, orthogVec_zero_apply, orthogVec_one_apply,
      Complex.ofReal_neg, smul_eq_mul]
    linear_combination -(w 1) * hcoords

/-- Hermitian self-adjointness `⟪Π_p(x̂) v, w⟫_ℂ = ⟪v, Π_p(x̂) w⟫_ℂ` of `longitudinalProj`. -/
theorem inner_longitudinalProj_left (xhat : EuclideanSpace ℝ (Fin 2))
    (v w : EuclideanSpace ℂ (Fin 2)) :
    ⟪longitudinalProj xhat v, w⟫_ℂ = ⟪v, longitudinalProj xhat w⟫_ℂ := by
  rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [longitudinalProj_apply, RCLike.inner_apply, map_mul, map_add, Complex.conj_ofReal]
  ring

/-- Hermitian self-adjointness `⟪Π_s(x̂) v, w⟫_ℂ = ⟪v, Π_s(x̂) w⟫_ℂ` of `transverseProj`. -/
theorem inner_transverseProj_left (xhat : EuclideanSpace ℝ (Fin 2))
    (v w : EuclideanSpace ℂ (Fin 2)) :
    ⟪transverseProj xhat v, w⟫_ℂ = ⟪v, transverseProj xhat w⟫_ℂ := by
  rw [transverseProj_def, transverseProj_def, inner_sub_left, inner_sub_right,
    inner_longitudinalProj_left]

/-- Hermitian orthogonality `⟪Π_p(x̂) v, Π_s(x̂) w⟫_ℂ = 0` for `‖x̂‖ = 1`. -/
theorem inner_longitudinalProj_transverseProj {xhat : EuclideanSpace ℝ (Fin 2)} (hx : ‖xhat‖ = 1)
    (v w : EuclideanSpace ℂ (Fin 2)) :
    ⟪longitudinalProj xhat v, transverseProj xhat w⟫_ℂ = 0 := by
  rw [inner_longitudinalProj_left, longitudinalProj_transverseProj hx, inner_zero_right]

/-- Orthogonal inner-product splitting
`⟪v, w⟫_ℂ = ⟪Π_p(x̂) v, Π_p(x̂) w⟫_ℂ + ⟪Π_s(x̂) v, Π_s(x̂) w⟫_ℂ` for `‖x̂‖ = 1`. -/
theorem inner_eq_longitudinalProj_add_transverseProj {xhat : EuclideanSpace ℝ (Fin 2)}
    (hx : ‖xhat‖ = 1) (v w : EuclideanSpace ℂ (Fin 2)) :
    ⟪v, w⟫_ℂ =
      ⟪longitudinalProj xhat v, longitudinalProj xhat w⟫_ℂ +
        ⟪transverseProj xhat v, transverseProj xhat w⟫_ℂ := by
  conv_lhs => rw [← longitudinalProj_add_transverseProj xhat v,
    ← longitudinalProj_add_transverseProj xhat w]
  have hsp : ⟪transverseProj xhat v, longitudinalProj xhat w⟫_ℂ = 0 := by
    rw [inner_transverseProj_left, transverseProj_longitudinalProj hx, inner_zero_right]
  rw [inner_add_left, inner_add_right, inner_add_right,
    inner_longitudinalProj_transverseProj hx, hsp, add_zero, zero_add]

/-- Pythagorean norm decomposition `‖Π_p(x̂) w‖^2 + ‖Π_s(x̂) w‖^2 = ‖w‖^2` for `‖x̂‖ = 1`. -/
theorem norm_sq_longitudinalProj_add_transverseProj {xhat : EuclideanSpace ℝ (Fin 2)}
    (hx : ‖xhat‖ = 1) (w : EuclideanSpace ℂ (Fin 2)) :
    ‖longitudinalProj xhat w‖ ^ 2 + ‖transverseProj xhat w‖ ^ 2 = ‖w‖ ^ 2 := by
  conv_rhs => rw [← longitudinalProj_add_transverseProj xhat w]
  have hp := norm_add_sq (𝕜 := ℂ) (longitudinalProj xhat w) (transverseProj xhat w)
  rw [inner_longitudinalProj_transverseProj hx, map_zero, mul_zero, add_zero] at hp; linarith

/-- Planar elastic radiation impedance operator
`Z_{λ,μ,k_p,k_s}(x̂) w = (λ + 2 μ) k_p Π_p(x̂) w + μ k_s Π_s(x̂) w` on `ℂ^2`. -/
noncomputable def radiationImpedanceOp (lam mu kp ks : ℝ) (xhat : EuclideanSpace ℝ (Fin 2))
    (w : EuclideanSpace ℂ (Fin 2)) : EuclideanSpace ℂ (Fin 2) :=
  (((lam + 2 * mu) * kp : ℝ) : ℂ) • longitudinalProj xhat w +
    ((mu * ks : ℝ) : ℂ) • transverseProj xhat w

/-- Definitional unfolding of `radiationImpedanceOp`. -/
lemma radiationImpedanceOp_def (lam mu kp ks : ℝ) (xhat : EuclideanSpace ℝ (Fin 2))
    (w : EuclideanSpace ℂ (Fin 2)) :
    radiationImpedanceOp lam mu kp ks xhat w =
      (((lam + 2 * mu) * kp : ℝ) : ℂ) • longitudinalProj xhat w +
        ((mu * ks : ℝ) : ℂ) • transverseProj xhat w := rfl

/-- Coordinate evaluation of the radiation impedance operator `radiationImpedanceOp`. -/
@[simp, grind =] lemma radiationImpedanceOp_apply (lam mu kp ks : ℝ)
    (xhat : EuclideanSpace ℝ (Fin 2)) (w : EuclideanSpace ℂ (Fin 2)) (i : Fin 2) :
    radiationImpedanceOp lam mu kp ks xhat w i =
      (((lam + 2 * mu) * kp : ℝ) : ℂ) * longitudinalProj xhat w i +
        ((mu * ks : ℝ) : ℂ) * transverseProj xhat w i := rfl

/-- The radiation impedance operator maps `0` to `0`. -/
@[simp, grind =] lemma radiationImpedanceOp_zero (lam mu kp ks : ℝ)
    (xhat : EuclideanSpace ℝ (Fin 2)) :
    radiationImpedanceOp lam mu kp ks xhat 0 = 0 := by simp [radiationImpedanceOp_def]

/-- Longitudinal eigenvalue action `Π_p(x̂) (Z(x̂) w) = (λ + 2 μ) k_p Π_p(x̂) w` for `‖x̂‖ = 1`. -/
lemma longitudinalProj_radiationImpedanceOp {lam mu kp ks : ℝ}
    {xhat : EuclideanSpace ℝ (Fin 2)} (hx : ‖xhat‖ = 1) (w : EuclideanSpace ℂ (Fin 2)) :
    longitudinalProj xhat (radiationImpedanceOp lam mu kp ks xhat w) =
      (((lam + 2 * mu) * kp : ℝ) : ℂ) • longitudinalProj xhat w := by
  rw [radiationImpedanceOp_def, longitudinalProj_add, longitudinalProj_smul,
    longitudinalProj_smul, longitudinalProj_idem hx, longitudinalProj_transverseProj hx,
    smul_zero, add_zero]

/-- Transverse eigenvalue action `Π_s(x̂) (Z(x̂) w) = μ k_s Π_s(x̂) w` for `‖x̂‖ = 1`. -/
lemma transverseProj_radiationImpedanceOp {lam mu kp ks : ℝ}
    {xhat : EuclideanSpace ℝ (Fin 2)} (hx : ‖xhat‖ = 1) (w : EuclideanSpace ℂ (Fin 2)) :
    transverseProj xhat (radiationImpedanceOp lam mu kp ks xhat w) =
      ((mu * ks : ℝ) : ℂ) • transverseProj xhat w := by
  rw [radiationImpedanceOp_def, transverseProj_add, transverseProj_smul,
    transverseProj_smul, transverseProj_longitudinalProj hx, transverseProj_idem hx,
    smul_zero, zero_add]

/-- Outgoing traction-impedance Kupradze residual
`R^{tr}_{λ,μ,k_p,k_s}(u; x̂)(x) = T_{λ,μ}(u, x̂)(x) - i Z_{λ,μ,k_p,k_s}(x̂) u(x)`. -/
noncomputable def kupradzeTractionResidual (lam mu kp ks : ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2))
    (xhat x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℂ (Fin 2) :=
  conormalTraction lam mu u xhat x - Complex.I • radiationImpedanceOp lam mu kp ks xhat (u x)

/-- Definitional unfolding of `kupradzeTractionResidual`. -/
lemma kupradzeTractionResidual_def (lam mu kp ks : ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2))
    (xhat x : EuclideanSpace ℝ (Fin 2)) :
    kupradzeTractionResidual lam mu kp ks u xhat x =
      conormalTraction lam mu u xhat x -
        Complex.I • radiationImpedanceOp lam mu kp ks xhat (u x) := rfl

/-- Coordinate evaluation of the outgoing Kupradze traction residual `kupradzeTractionResidual`. -/
@[simp, grind =] lemma kupradzeTractionResidual_apply (lam mu kp ks : ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2))
    (xhat x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    kupradzeTractionResidual lam mu kp ks u xhat x i =
      conormalTraction lam mu u xhat x i -
        Complex.I * radiationImpedanceOp lam mu kp ks xhat (u x) i := rfl

/-- Longitudinal projection of the outgoing Kupradze traction residual for `‖x̂‖ = 1`. -/
lemma longitudinalProj_kupradzeTractionResidual {lam mu kp ks : ℝ}
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2))
    {xhat : EuclideanSpace ℝ (Fin 2)} (hx : ‖xhat‖ = 1) (x : EuclideanSpace ℝ (Fin 2)) :
    longitudinalProj xhat (kupradzeTractionResidual lam mu kp ks u xhat x) =
      longitudinalProj xhat (conormalTraction lam mu u xhat x) -
        Complex.I • (((lam + 2 * mu) * kp : ℝ) : ℂ) • longitudinalProj xhat (u x) := by
  rw [kupradzeTractionResidual_def, longitudinalProj_sub, longitudinalProj_smul,
    longitudinalProj_radiationImpedanceOp hx]

/-- Transverse projection of the outgoing Kupradze traction residual for `‖x̂‖ = 1`. -/
lemma transverseProj_kupradzeTractionResidual {lam mu kp ks : ℝ}
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2))
    {xhat : EuclideanSpace ℝ (Fin 2)} (hx : ‖xhat‖ = 1) (x : EuclideanSpace ℝ (Fin 2)) :
    transverseProj xhat (kupradzeTractionResidual lam mu kp ks u xhat x) =
      transverseProj xhat (conormalTraction lam mu u xhat x) -
        Complex.I • ((mu * ks : ℝ) : ℂ) • transverseProj xhat (u x) := by
  rw [kupradzeTractionResidual_def, transverseProj_sub, transverseProj_smul,
    transverseProj_radiationImpedanceOp hx]

/-- Radial directional derivative `∂_r w(x) = Dw(x)(‖x‖⁻¹ • x)` for `x ≠ 0` (extended by `0` at
`x = 0`). -/
noncomputable def radialDerivVec (w : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℂ (Fin 2) :=
  if x = 0 then 0 else fderiv ℝ w x (‖x‖⁻¹ • x)

/-- Definitional unfolding of `radialDerivVec`. -/
lemma radialDerivVec_def (w : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) :
    radialDerivVec w x = if x = 0 then 0 else fderiv ℝ w x (‖x‖⁻¹ • x) := rfl

/-- The radial directional derivative is defined to be `0` at the origin `x = 0`. -/
@[simp, grind =] lemma radialDerivVec_zero_pt
    (w : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)) :
    radialDerivVec w 0 = 0 := by simp [radialDerivVec_def]

/-- Away from the origin (`x ≠ 0`), `radialDerivVec w x` evaluates the Fréchet derivative along
`‖x‖⁻¹ • x`. -/
lemma radialDerivVec_of_ne_zero (w : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2))
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    radialDerivVec w x = fderiv ℝ w x (‖x‖⁻¹ • x) := by simp [radialDerivVec_def, hx]

/-- The radial directional derivative of a constant vector field vanishes. -/
@[simp] lemma radialDerivVec_const (c : EuclideanSpace ℂ (Fin 2)) (x : EuclideanSpace ℝ (Fin 2)) :
    radialDerivVec (fun _ ↦ c) x = 0 := by simp [radialDerivVec_def]

/-- The radial directional derivative of the zero vector field vanishes. -/
@[simp, grind =] lemma radialDerivVec_zero (x : EuclideanSpace ℝ (Fin 2)) :
    radialDerivVec 0 x = 0 := by simp [radialDerivVec_def]

/-- Planar Kupradze–Sommerfeld radiation condition for longitudinal and shear displacement
components `(u^p, u^s)` at wavenumbers `(k_p, k_s)` along the cocompact filter on `ℝ^2`. -/
def IsKupradzeRadiating (kp ks : ℝ)
    (up us : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)) : Prop :=
  Tendsto (fun x : EuclideanSpace ℝ (Fin 2) ↦
      Real.sqrt ‖x‖ * ‖radialDerivVec up x - Complex.I • (kp : ℂ) • up x‖)
    (cocompact (EuclideanSpace ℝ (Fin 2))) (𝓝 0) ∧
  Tendsto (fun x : EuclideanSpace ℝ (Fin 2) ↦
      Real.sqrt ‖x‖ * ‖radialDerivVec us x - Complex.I • (ks : ℂ) • us x‖)
    (cocompact (EuclideanSpace ℝ (Fin 2))) (𝓝 0)

/-- Characterization of `IsKupradzeRadiating` by the longitudinal and shear cocompact limits. -/
@[simp, grind =] lemma isKupradzeRadiating_iff (kp ks : ℝ)
    (up us : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)) :
    IsKupradzeRadiating kp ks up us ↔
      Tendsto (fun x : EuclideanSpace ℝ (Fin 2) ↦
          Real.sqrt ‖x‖ * ‖radialDerivVec up x - Complex.I • (kp : ℂ) • up x‖)
        (cocompact (EuclideanSpace ℝ (Fin 2))) (𝓝 0) ∧
      Tendsto (fun x : EuclideanSpace ℝ (Fin 2) ↦
          Real.sqrt ‖x‖ * ‖radialDerivVec us x - Complex.I • (ks : ℂ) • us x‖)
        (cocompact (EuclideanSpace ℝ (Fin 2))) (𝓝 0) := Iff.rfl

/-- Positive non-vacuity witness: the identically zero longitudinal and shear fields satisfy
`IsKupradzeRadiating kp ks 0 0`. -/
theorem isKupradzeRadiating_zero (kp ks : ℝ) : IsKupradzeRadiating kp ks 0 0 := by
  rw [isKupradzeRadiating_iff]
  simp only [Pi.zero_apply, radialDerivVec_zero, smul_zero, sub_zero, norm_zero, mul_zero]
  exact ⟨tendsto_const_nhds, tendsto_const_nhds⟩

/-- Any pair of displacement fields `(up, us)` vanishing outside a closed ball of radius `R`
satisfies `IsKupradzeRadiating kp ks up us` for all real wavenumbers `kp, ks`. -/
theorem isKupradzeRadiating_of_eq_zero_of_lt_norm (kp ks R : ℝ)
    {up us : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)}
    (hup : ∀ x : EuclideanSpace ℝ (Fin 2), R < ‖x‖ → up x = 0)
    (hus : ∀ x : EuclideanSpace ℝ (Fin 2), R < ‖x‖ → us x = 0) :
    IsKupradzeRadiating kp ks up us := by
  have hcomp : ∀ (k : ℝ) (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)),
      (∀ x : EuclideanSpace ℝ (Fin 2), R < ‖x‖ → u x = 0) →
      Tendsto (fun x : EuclideanSpace ℝ (Fin 2) ↦
          Real.sqrt ‖x‖ * ‖radialDerivVec u x - Complex.I • (k : ℂ) • u x‖)
        (cocompact (EuclideanSpace ℝ (Fin 2))) (𝓝 0) := fun k u hu ↦ by
    have hopen : IsOpen {y : EuclideanSpace ℝ (Fin 2) | max R 0 < ‖y‖} :=
      isOpen_lt continuous_const continuous_norm
    have hev : ∀ᶠ x in cocompact (EuclideanSpace ℝ (Fin 2)),
        (0 : ℝ) = Real.sqrt ‖x‖ * ‖radialDerivVec u x - Complex.I • (k : ℂ) • u x‖ := by
      filter_upwards [tendsto_norm_cocompact_atTop.eventually (eventually_gt_atTop (max R 0))]
        with x hx
      have hRx : R < ‖x‖ := lt_of_le_of_lt (le_max_left R 0) hx
      have huev : u =ᶠ[𝓝 x] (0 : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)) :=
        Filter.eventuallyEq_of_mem (hopen.mem_nhds hx) fun y hy ↦
          hu y (lt_of_le_of_lt (le_max_left R 0) hy)
      have hrad : radialDerivVec u x = 0 := by
        rw [radialDerivVec_def]
        split_ifs with hx0
        · rfl
        · rw [huev.fderiv_eq]; simp
      rw [hrad, hu x hRx, smul_zero, smul_zero, sub_zero, norm_zero, mul_zero]
    exact tendsto_const_nhds.congr' hev
  exact ⟨hcomp kp up hup, hcomp ks us hus⟩

/-- Nonzero compactly-supported positive witness for `IsKupradzeRadiating`: for any real
wavenumbers `kp, ks`, there exist nonzero fields `up, us` on `EuclideanSpace ℝ (Fin 2)` vanishing
outside the unit ball that satisfy `IsKupradzeRadiating kp ks up us`. -/
theorem exists_ne_zero_isKupradzeRadiating (kp ks : ℝ) :
    ∃ up us : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2),
      up ≠ 0 ∧ us ≠ 0 ∧ IsKupradzeRadiating kp ks up us := by
  let u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2) :=
    fun x ↦ if ‖x‖ < 1 then planarVecMk 1 0 else 0
  have hu_ne : u ≠ 0 := by
    intro h0
    have hval : u 0 0 = 0 := by simpa using congr_arg (fun f ↦ f 0 0) h0
    simp [u] at hval
  have hu_zero : ∀ x : EuclideanSpace ℝ (Fin 2), 1 < ‖x‖ → u x = 0 := fun x hx ↦ by
    simp [u, not_lt_of_gt hx]
  exact ⟨u, u, hu_ne, hu_ne, isKupradzeRadiating_of_eq_zero_of_lt_norm kp ks 1 hu_zero hu_zero⟩

/-- Negative non-tautology witness on `EuclideanSpace ℝ (Fin 2)`: no nonzero constant longitudinal
vector field `x ↦ c` (`c ≠ 0`) satisfies `IsKupradzeRadiating kp ks` when `0 < kp`, because
`√‖x‖ * (kp * ‖c‖) → +∞` along the cocompact filter. -/
theorem not_isKupradzeRadiating_const {kp : ℝ} (ks : ℝ) {c : EuclideanSpace ℂ (Fin 2)}
    (hkp : 0 < kp) (hc : c ≠ 0)
    (us : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)) :
    ¬ IsKupradzeRadiating kp ks (fun _ ↦ c) us := by
  intro hrad
  have h1 := ((isKupradzeRadiating_iff kp ks (fun _ ↦ c) us).mp hrad).1
  have hnorm : ∀ x : EuclideanSpace ℝ (Fin 2),
      ‖radialDerivVec (fun _ ↦ c) x - Complex.I • (kp : ℂ) • c‖ = kp * ‖c‖ := fun x ↦ by
    rw [radialDerivVec_const, zero_sub, norm_neg, norm_smul, norm_smul, Complex.norm_I, one_mul,
      Complex.norm_of_nonneg hkp.le]
  simp_rw [hnorm] at h1
  have hpos : 0 < kp * ‖c‖ := mul_pos hkp (norm_pos_iff.mpr hc)
  have hatTop : Tendsto (fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.sqrt ‖x‖ * (kp * ‖c‖))
      (cocompact (EuclideanSpace ℝ (Fin 2))) atTop :=
    (Real.tendsto_sqrt_atTop.comp tendsto_norm_cocompact_atTop).atTop_mul_const hpos
  exact not_tendsto_nhds_of_tendsto_atTop hatTop 0 h1

private lemma norm_sub_I_smul_div_eq {Z : ℝ} (hZ : 0 < Z) (a b : EuclideanSpace ℂ (Fin 2)) :
    ‖a - Complex.I • (Z : ℂ) • b‖ ^ 2 / Z = ‖a‖ ^ 2 / Z + Z * ‖b‖ ^ 2 - 2 * (⟪b, a⟫_ℂ).im := by
  have hZne : Z ≠ 0 := hZ.ne'
  have hexp : ‖a - Complex.I • (Z : ℂ) • b‖ ^ 2 =
      ‖a‖ ^ 2 - 2 * (⟪a, Complex.I • (Z : ℂ) • b⟫_ℂ).re + ‖Complex.I • (Z : ℂ) • b‖ ^ 2 :=
    by simpa using norm_sub_sq (𝕜 := ℂ) a (Complex.I • (Z : ℂ) • b)
  have hnorm_b : ‖Complex.I • (Z : ℂ) • b‖ ^ 2 = Z ^ 2 * ‖b‖ ^ 2 := by
    rw [norm_smul, norm_smul, Complex.norm_I, one_mul, Complex.norm_of_nonneg hZ.le, mul_pow]
  have hinner : (⟪a, Complex.I • (Z : ℂ) • b⟫_ℂ).re = Z * (⟪b, a⟫_ℂ).im := by
    have him : (⟪a, b⟫_ℂ).im = -(⟪b, a⟫_ℂ).im := by
      rw [(inner_conj_symm a b).symm, Complex.conj_im]
    rw [inner_smul_right, inner_smul_right]; simp [Complex.mul_re, Complex.mul_im, him]
  rw [hexp, hnorm_b, hinner]; field_simp [hZne]; ring

/-- Exact Rellich–Kupradze boundary norm identity: for `IsPlanarStronglyElliptic lam mu`
(`0 < μ` and `0 < λ + 2 μ`), `0 < kp`, `0 < ks`, and unit normal `‖x̂‖ = 1`, the longitudinal and
transverse projections of traction `t = T_{λ,μ}(u, x̂)(x)`, displacement `u(x)`, and outgoing
residual `r = R^{tr}_{λ,μ,k_p,k_s}(u; x̂)(x)` satisfy
`‖Π_p t‖^2 / ((λ + 2 μ) k_p) + ‖Π_s t‖^2 / (μ k_s) + (λ + 2 μ) k_p ‖Π_p u(x)‖^2 +
  μ k_s ‖Π_s u(x)‖^2 = 2 P_{λ,μ}(u; x̂)(x) + ‖Π_p r‖^2 / ((λ + 2 μ) k_p) + ‖Π_s r‖^2 / (μ k_s)`. -/
theorem rellich_kupradze_norm_identity {lam mu kp ks : ℝ}
    (hell : IsPlanarStronglyElliptic lam mu) (hkp : 0 < kp) (hks : 0 < ks)
    {xhat : EuclideanSpace ℝ (Fin 2)} (hxhat : ‖xhat‖ = 1)
    (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)) (x : EuclideanSpace ℝ (Fin 2)) :
    ‖longitudinalProj xhat (conormalTraction lam mu u xhat x)‖ ^ 2 / ((lam + 2 * mu) * kp) +
      ‖transverseProj xhat (conormalTraction lam mu u xhat x)‖ ^ 2 / (mu * ks) +
      ((lam + 2 * mu) * kp) * ‖longitudinalProj xhat (u x)‖ ^ 2 +
      (mu * ks) * ‖transverseProj xhat (u x)‖ ^ 2 =
    2 * elasticPowerFlux lam mu u xhat x +
      ‖longitudinalProj xhat (kupradzeTractionResidual lam mu kp ks u xhat x)‖ ^ 2 /
        ((lam + 2 * mu) * kp) +
      ‖transverseProj xhat (kupradzeTractionResidual lam mu kp ks u xhat x)‖ ^ 2 / (mu * ks) := by
  have hZp : 0 < (lam + 2 * mu) * kp :=
    mul_pos ((isPlanarStronglyElliptic_iff lam mu).mp hell).2 hkp
  have hZs : 0 < mu * ks := mul_pos ((isPlanarStronglyElliptic_iff lam mu).mp hell).1 hks
  have hp := norm_sub_I_smul_div_eq hZp
    (longitudinalProj xhat (conormalTraction lam mu u xhat x)) (longitudinalProj xhat (u x))
  have hs := norm_sub_I_smul_div_eq hZs
    (transverseProj xhat (conormalTraction lam mu u xhat x)) (transverseProj xhat (u x))
  rw [← longitudinalProj_kupradzeTractionResidual (ks := ks) u hxhat x] at hp
  rw [← transverseProj_kupradzeTractionResidual (lam := lam) (kp := kp) u hxhat x] at hs
  set t := conormalTraction lam mu u xhat x
  have hflux : elasticPowerFlux lam mu u xhat x =
      (⟪longitudinalProj xhat (u x), longitudinalProj xhat t⟫_ℂ).im +
      (⟪transverseProj xhat (u x), transverseProj xhat t⟫_ℂ).im := by
    rw [elasticPowerFlux_def, inner_eq_longitudinalProj_add_transverseProj hxhat, Complex.add_im]
  linear_combination -hp - hs - 2 * hflux

/-- Rellich boundary uniqueness: under `IsPlanarStronglyElliptic lam mu`, `0 < kp`, `0 < ks`, and
`‖x̂‖ = 1`, if the outward elastic power flux is nonpositive (`P_{λ,μ}(u; x̂)(x) ≤ 0`) and the
outgoing Kupradze residual vanishes (`R^{tr}_{λ,μ,k_p,k_s}(u; x̂)(x) = 0`), then both `u(x) = 0` and
`T_{λ,μ}(u, x̂)(x) = 0`. -/
theorem eq_zero_and_conormalTraction_eq_zero_of_powerFlux_nonpos {lam mu kp ks : ℝ}
    (hell : IsPlanarStronglyElliptic lam mu) (hkp : 0 < kp) (hks : 0 < ks)
    {xhat : EuclideanSpace ℝ (Fin 2)} (hxhat : ‖xhat‖ = 1)
    {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)} {x : EuclideanSpace ℝ (Fin 2)}
    (hflux : elasticPowerFlux lam mu u xhat x ≤ 0)
    (hres : kupradzeTractionResidual lam mu kp ks u xhat x = 0) :
    u x = 0 ∧ conormalTraction lam mu u xhat x = 0 := by
  have hZp : 0 < (lam + 2 * mu) * kp :=
    mul_pos ((isPlanarStronglyElliptic_iff lam mu).mp hell).2 hkp
  have hZs : 0 < mu * ks := mul_pos ((isPlanarStronglyElliptic_iff lam mu).mp hell).1 hks
  have hid := rellich_kupradze_norm_identity hell hkp hks hxhat u x
  rw [hres, longitudinalProj_zero, transverseProj_zero, norm_zero, sq (0 : ℝ), mul_zero,
    zero_div, zero_div, add_zero, add_zero] at hid
  have ht_p : 0 ≤ ‖longitudinalProj xhat (conormalTraction lam mu u xhat x)‖ ^ 2 /
      ((lam + 2 * mu) * kp) := div_nonneg (sq_nonneg _) hZp.le
  have ht_s : 0 ≤ ‖transverseProj xhat (conormalTraction lam mu u xhat x)‖ ^ 2 / (mu * ks) :=
    div_nonneg (sq_nonneg _) hZs.le
  have hu_p : 0 ≤ ((lam + 2 * mu) * kp) * ‖longitudinalProj xhat (u x)‖ ^ 2 :=
    mul_nonneg hZp.le (sq_nonneg _)
  have hu_s : 0 ≤ (mu * ks) * ‖transverseProj xhat (u x)‖ ^ 2 := mul_nonneg hZs.le (sq_nonneg _)
  have hu_p_sq : ‖longitudinalProj xhat (u x)‖ ^ 2 = 0 :=
    (mul_eq_zero.mp (by linarith : ((lam + 2 * mu) * kp) * _ = 0)).resolve_left hZp.ne'
  have hu_s_sq : ‖transverseProj xhat (u x)‖ ^ 2 = 0 :=
    (mul_eq_zero.mp (by linarith : (mu * ks) * _ = 0)).resolve_left hZs.ne'
  have hux : u x = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp <| by
    rw [← norm_sq_longitudinalProj_add_transverseProj hxhat (u x), hu_p_sq, hu_s_sq, add_zero])
  rw [kupradzeTractionResidual_def, hux, radiationImpedanceOp_zero, smul_zero, sub_zero] at hres
  exact ⟨hux, hres⟩

private lemma conormalTraction_add (lam mu : ℝ)
    {u v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)}
    (nu : EuclideanSpace ℝ (Fin 2)) {x : EuclideanSpace ℝ (Fin 2)}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    conormalTraction lam mu (u + v) nu x =
      conormalTraction lam mu u nu x + conormalTraction lam mu v nu x := by
  have hjac : dispJacobian (u + v) x = dispJacobian u x + dispJacobian v x := by
    ext i j
    change planarPartial j (fun y ↦ u y i + v y i) x =
      planarPartial j (fun y ↦ u y i) x + planarPartial j (fun y ↦ v y i) x
    exact planarPartial_add j (hu.coord i) (hv.coord i)
  have hstress : cauchyStress lam mu (u + v) x =
      cauchyStress lam mu u x + cauchyStress lam mu v x := by
    rw [cauchyStress_def, cauchyStress_def, cauchyStress_def, hjac, map_add]
  apply euclideanFinTwo_ext <;>
    (simp only [conormalTraction_apply, PiLp.add_apply, hstress, Matrix.add_apply, add_mul,
      Finset.sum_add_distrib])

/-- Local optical power-balance theorem: for differentiable incident and scattered displacement
fields `uInc` and `uSc` at `x`, if the total outward elastic power flux vanishes
(`P_{λ,μ}(uInc + uSc; x̂)(x) = 0`), then
`P_{λ,μ}(uSc; x̂)(x) + P_{λ,μ}(uInc; x̂)(x) =
  -Im (⟪uInc(x), T_{λ,μ}(uSc, x̂)(x)⟫_ℂ + ⟪uSc(x), T_{λ,μ}(uInc, x̂)(x)⟫_ℂ)`. -/
theorem elasticPowerFlux_add_eq_neg_im_cross (lam mu : ℝ)
    {uInc uSc : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℂ (Fin 2)}
    (xhat : EuclideanSpace ℝ (Fin 2)) {x : EuclideanSpace ℝ (Fin 2)}
    (huInc : DifferentiableAt ℝ uInc x) (huSc : DifferentiableAt ℝ uSc x)
    (htot : elasticPowerFlux lam mu (uInc + uSc) xhat x = 0) :
    elasticPowerFlux lam mu uSc xhat x + elasticPowerFlux lam mu uInc xhat x =
      -(⟪uInc x, conormalTraction lam mu uSc xhat x⟫_ℂ +
        ⟪uSc x, conormalTraction lam mu uInc xhat x⟫_ℂ).im := by
  rw [elasticPowerFlux_def, conormalTraction_add lam mu xhat huInc huSc, Pi.add_apply,
    inner_add_left, inner_add_right, inner_add_right] at htot
  simp only [elasticPowerFlux_def, Complex.add_im] at htot ⊢
  linarith

end KupradzeRadiation

end Elasticity
