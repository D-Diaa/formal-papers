/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyCompactQuantumGroups.FubiniTensor.Basic
public import PaperLib.Analysis.LocallyCompactQuantumGroups.MultiplicativeUnitary.Comultiplication
public import TauCeti.MeasureTheory.Function.Lp.LeftTranslation
public import TauCeti.MeasureTheory.Group.TypeTags

import PaperLib.Analysis.LocallyCompactQuantumGroups.FubiniTensor.Threefold

/-!
# Kac--Takesaki Multiplicative Unitary and Left Regular Intertwining

Over an `RCLike` scalar field `𝕜` (`ℝ` or `ℂ`), this module constructs the classical Kac--Takesaki
operator $W_{G, \mu}$ on the completed Hilbert tensor square
`HilbertTensor 𝕜 (Lp 𝕜 2 μ) (Lp 𝕜 2 μ)` of a group `G` equipped with measurable multiplication and
inversion and a left-invariant `SigmaFinite` measure `μ`, and establishes its Baaj--Skandalis
multiplicative unitary, spatial comultiplication, and Haar matrix-coefficient properties.

## Main definitions

* `PaperLib.MeasureTheory.Lp.leftRegularCLM`: the bounded unitary operator
  $\lambda_g \in \mathcal{B}(L^2(G, \mu; \mathbb{K}))$ of the left regular representation at
  $g \in G$.
* `PaperLib.MeasureTheory.L2.kacTakesakiProdIsometry`: the product-space Kac--Takesaki shear
  equivalence $\widetilde{W}_{G, \mu} \colon L^2(G \times G, \mu \otimes \mu; \mathbb{K})
  \simeq_{\ell^2} L^2(G \times G, \mu \otimes \mu; \mathbb{K})$ acting almost everywhere by
  $(s, t) \mapsto (s, s^{-1} t)$ for an `SFinite` left-invariant measure `μ`.
* `PaperLib.HilbertTensor.kacTakesakiIsometry`, `PaperLib.HilbertTensor.kacTakesakiCLM`: the
  completed Hilbert-tensor Kac--Takesaki linear isometric equivalence
  $W_{G, \mu} = \mathcal{F}_{\mu, \mu}^{-1} \circ \widetilde{W}_{G, \mu} \circ
  \mathcal{F}_{\mu, \mu}$ and its underlying bounded unitary operator.

## Main results

* `PaperLib.MeasureTheory.Lp.leftTranslation_eq_compMeasurePreserving`,
  `PaperLib.MeasureTheory.Lp.toContinuousLinearMap_leftTranslation`,
  `PaperLib.MeasureTheory.Lp.leftTranslation_eq_compMeasurePreservingₗᵢEquiv`,
  `PaperLib.MeasureTheory.Lp.leftRegularCLM_one`,
  `PaperLib.MeasureTheory.Lp.leftRegularCLM_mul`,
  `PaperLib.MeasureTheory.Lp.adjoint_leftRegularCLM`,
  `PaperLib.MeasureTheory.Lp.leftRegularCLM_mem_unitary`: measure-preserving pullback bridge and
  unitary group representation properties of `leftRegularCLM`.
* `PaperLib.MeasureTheory.L2.coeFn_kacTakesakiProdIsometry`,
  `PaperLib.MeasureTheory.L2.coeFn_kacTakesakiProdIsometry_symm`,
  `PaperLib.MeasureTheory.L2.coeFn_kacTakesakiProdIsometry_prodMul`,
  `PaperLib.MeasureTheory.L2.aestronglyMeasurable_inner_leftTranslation`,
  `PaperLib.MeasureTheory.L2.integrable_inner_mul_inner_leftTranslation`,
  `PaperLib.MeasureTheory.L2.inner_prodMul_kacTakesakiProdIsometry_prodMul`: almost-everywhere
  formulas, Bochner integrability, and Fubini Haar-integral identity on product spaces.
* `PaperLib.HilbertTensor.isPentagon_of_conj_compMeasurePreserving`,
  `PaperLib.HilbertTensor.isPentagon_kacTakesakiCLM`,
  `PaperLib.HilbertTensor.isMultiplicativeUnitary_kacTakesakiCLM`: general pentagon criterion for
  Fubini-transported measure-preserving pullbacks and multiplicative unitarity of `kacTakesakiCLM`.
* `PaperLib.HilbertTensor.leftSpatialComul_kacTakesakiCLM_leftTranslation`,
  `PaperLib.HilbertTensor.leftSpatialComul_kacTakesakiCLM_leftRegularCLM`: group-likeness
  $\widehat{\Delta}_{W_{G, \mu}}(\lambda_g) = \lambda_g \mathbin{\widehat{\otimes}} \lambda_g$ of
  every left regular unitary under the dual spatial comultiplication.
* `PaperLib.HilbertTensor.inner_tmul_kacTakesakiCLM_tmul`,
  `PaperLib.HilbertTensor.inner_leftSlice_kacTakesakiCLM_apply`: Haar-integral matrix-coefficient
  and right-leg slice formulas for `kacTakesakiCLM`.
* `PaperLib.HilbertTensor.kacTakesakiCLM_count_ne_one_of_ne_one`,
  `PaperLib.HilbertTensor.kacTakesakiCLM_multiplicative_fin_two_ne_one`,
  `PaperLib.HilbertTensor.exists_measurableSpace_perm_fin_three_kacTakesakiCLM`: nontriviality
  results on countable discrete groups, including `Multiplicative (Fin 2)` and
  `Equiv.Perm (Fin 3)`.

## References

* [S. Baaj and G. Skandalis, *Unitaires multiplicatifs et dualité pour les produits croisés de
  $C^*$-algèbres*][baajskandalis1993], Ann. Sci. Éc. Norm. Supér. (4) 26 (1993), no. 4, 425--488.
* [T. Timmermann, *An Invitation to Quantum Groups and Duality*][timmermann2008] (2008), EMS
  Textbooks in Mathematics, Ch. 7--8, ISBN 978-3-03719-043-2.
* [J. B. Conway, *A Course in Functional Analysis*][conway1990] (1990), Graduate Texts in
  Mathematics 96, Ch. II & Ch. VIII--IX, ISBN 0-387-97245-5, Zbl 0706.46003.
* [V. I. Bogachev, *Measure Theory. Vol. I, II*][bogachev2007] (2007), Springer-Verlag, Berlin, Vol.
  I, Ch. 3--4; Vol. II, Ch. 9, doi:10.1007/978-3-540-34514-5, ISBN 978-3-540-34513-8.
* [D. L. Cohn, *Measure Theory*][cohn2013measure] (2013), Birkhäuser Advanced Texts Basler
  Lehrbücher, Ch. 5 & Ch. 9, doi:10.1007/978-1-4614-6956-8, ISBN 978-1-4614-6955-1.

## Tags

Kac-Takesaki operator, multiplicative unitary, pentagon equation, left regular representation,
Haar measure, spatial comultiplication
-/

public section

open MeasureTheory
open scoped ENNReal

namespace PaperLib.MeasureTheory.Lp

open _root_.MeasureTheory.Lp

/-! ### Left regular representation and measure-preserving pullback bridge -/

section LeftTranslationBridge

variable {G E : Type*} [Group G] [MeasurableSpace G] [MeasurableMul G]
  (μ : Measure G) [μ.IsMulLeftInvariant] [NormedAddCommGroup E] (p : ℝ≥0∞) [Fact (1 ≤ p)]
  (𝕜 : Type*) [NormedRing 𝕜] [Module 𝕜 E] [IsBoundedSMul 𝕜 E]

/-- Left translation `Lp.leftTranslation μ p 𝕜 g` coincides with `Lp.compMeasurePreserving` along
left multiplication by `g⁻¹`. -/
theorem leftTranslation_eq_compMeasurePreserving (g : G) (f : Lp E p μ) :
    leftTranslation μ p 𝕜 g f =
      compMeasurePreserving (g⁻¹ * ·) (measurePreserving_mul_left μ g⁻¹) f :=
  Lp.ext ((coeFn_leftTranslation g f).trans
    (coeFn_compMeasurePreserving f (measurePreserving_mul_left μ g⁻¹)).symm)

/-- As a continuous `𝕜`-linear map, `Lp.leftTranslation μ p 𝕜 g` coincides with
`Lp.compMeasurePreservingₗᵢ` along `x ↦ g⁻¹ * x`. -/
theorem toContinuousLinearMap_leftTranslation (g : G) :
    ((leftTranslation μ p 𝕜 g).toLinearIsometry.toContinuousLinearMap : Lp E p μ →L[𝕜] Lp E p μ) =
      (compMeasurePreservingₗᵢ 𝕜 (g⁻¹ * ·)
        (measurePreserving_mul_left μ g⁻¹)).toContinuousLinearMap :=
  ContinuousLinearMap.ext (leftTranslation_eq_compMeasurePreserving μ p 𝕜 g)

/-- Left translation `Lp.leftTranslation μ p 𝕜 g` coincides as a linear isometric equivalence with
`Lp.compMeasurePreservingₗᵢEquiv` along `x ↦ g⁻¹ * x` and its inverse `x ↦ g * x`. -/
theorem leftTranslation_eq_compMeasurePreservingₗᵢEquiv (g : G) :
    (leftTranslation μ p 𝕜 g : Lp E p μ ≃ₗᵢ[𝕜] Lp E p μ) =
      compMeasurePreservingₗᵢEquiv 𝕜
        (measurePreserving_mul_left μ g⁻¹) (measurePreserving_mul_left μ g)
        (Filter.EventuallyEq.of_eq (funext fun x : G ↦ inv_mul_cancel_left g x)) :=
  LinearIsometryEquiv.ext fun f ↦
    (leftTranslation_eq_compMeasurePreserving μ p 𝕜 g f).trans
      (compMeasurePreservingₗᵢEquiv_apply 𝕜
        (measurePreserving_mul_left μ g⁻¹) (measurePreserving_mul_left μ g) _ f).symm

end LeftTranslationBridge

section LeftRegularCLM

variable (𝕜 : Type*) [RCLike 𝕜] {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul G]
  (μ : Measure G) [μ.IsMulLeftInvariant]

/-- The bounded unitary operator $\lambda_g \in \mathcal{B}(L^2(G, \mu; \mathbb{K}))$ of the left
regular representation at $g \in G$, underlying `Lp.leftTranslation μ 2 𝕜 g`. -/
noncomputable def leftRegularCLM (g : G) : Lp 𝕜 2 μ →L[𝕜] Lp 𝕜 2 μ :=
  (leftTranslation μ 2 𝕜 g).toLinearIsometry.toContinuousLinearMap

variable {𝕜 μ}

/-- Definitional unfolding of `PaperLib.MeasureTheory.Lp.leftRegularCLM`. -/
theorem leftRegularCLM_def (g : G) :
    leftRegularCLM 𝕜 μ g = (leftTranslation μ 2 𝕜 g).toLinearIsometry.toContinuousLinearMap := by
  rfl

/-- Pointwise evaluation of `PaperLib.MeasureTheory.Lp.leftRegularCLM` agrees with
`Lp.leftTranslation`. -/
@[grind =]
theorem leftRegularCLM_apply (g : G) (f : Lp 𝕜 2 μ) :
    leftRegularCLM 𝕜 μ g f = leftTranslation μ 2 𝕜 g f := by
  rfl

/-- The left regular operator at `1 : G` is the identity continuous linear map on `Lp 𝕜 2 μ`. -/
@[simp, grind =]
theorem leftRegularCLM_one : leftRegularCLM 𝕜 μ (1 : G) = .id 𝕜 (Lp 𝕜 2 μ) :=
  ContinuousLinearMap.ext fun f ↦ by simp [leftRegularCLM_def]

/-- Multiplicativity of `PaperLib.MeasureTheory.Lp.leftRegularCLM`:
`leftRegularCLM 𝕜 μ (g * h) = leftRegularCLM 𝕜 μ g ∘L leftRegularCLM 𝕜 μ h`. -/
theorem leftRegularCLM_mul (g h : G) :
    leftRegularCLM 𝕜 μ (g * h) = leftRegularCLM 𝕜 μ g ∘L leftRegularCLM 𝕜 μ h :=
  ContinuousLinearMap.ext fun f ↦ by simp [leftRegularCLM_def, map_mul]

/-- The Hilbert-space adjoint of `leftRegularCLM 𝕜 μ g` is `leftRegularCLM 𝕜 μ g⁻¹`. -/
@[simp, grind =]
theorem adjoint_leftRegularCLM (g : G) :
    (leftRegularCLM 𝕜 μ g).adjoint = leftRegularCLM 𝕜 μ g⁻¹ := by
  rw [leftRegularCLM_def, LinearIsometryEquiv.toContinuousLinearMap_toLinearIsometry,
    LinearIsometryEquiv.adjoint_eq_symm, leftTranslation_symm]
  rfl

/-- For every `g : G`, `leftRegularCLM 𝕜 μ g` is a unitary bounded operator on `Lp 𝕜 2 μ`. -/
theorem leftRegularCLM_mem_unitary (g : G) :
    leftRegularCLM 𝕜 μ g ∈ unitary (Lp 𝕜 2 μ →L[𝕜] Lp 𝕜 2 μ) :=
  Unitary.mem_iff.mpr ⟨by
    rw [ContinuousLinearMap.star_eq_adjoint, adjoint_leftRegularCLM,
      ContinuousLinearMap.mul_def, ← leftRegularCLM_mul, inv_mul_cancel, leftRegularCLM_one]
    rfl, by
    rw [ContinuousLinearMap.star_eq_adjoint, adjoint_leftRegularCLM,
      ContinuousLinearMap.mul_def, ← leftRegularCLM_mul, mul_inv_cancel, leftRegularCLM_one]
    rfl⟩

end LeftRegularCLM

end PaperLib.MeasureTheory.Lp

namespace PaperLib.MeasureTheory.L2

/-! ### Product-space Kac--Takesaki shear equivalence and matrix-coefficient integrability -/

section ProductShear

variable (𝕜 : Type*) [RCLike 𝕜] {G : Type*} [Group G] [MeasurableSpace G]
  [MeasurableMul₂ G] [MeasurableInv G] (μ : Measure G) [SFinite μ] [μ.IsMulLeftInvariant]

/-- The product-space Kac--Takesaki linear isometric equivalence
$\widetilde{W}_{G, \mu} \colon L^2(G \times G, \mu \otimes \mu; \mathbb{K}) \simeq_{\ell^2}
L^2(G \times G, \mu \otimes \mu; \mathbb{K})$ for an `SFinite` left-invariant measure `μ`, acting by
pullback along the measure-preserving shear $(s, t) \mapsto (s, s^{-1} t)$ with inverse pullback
along $(s, t) \mapsto (s, s t)$. -/
noncomputable def kacTakesakiProdIsometry :
    Lp 𝕜 2 (μ.prod μ) ≃ₗᵢ[𝕜] Lp 𝕜 2 (μ.prod μ) :=
  Lp.compMeasurePreservingₗᵢEquiv 𝕜
    (measurePreserving_prod_inv_mul μ μ) (measurePreserving_prod_mul μ μ)
    (Filter.EventuallyEq.of_eq
      (funext fun p : G × G ↦ Prod.ext rfl (inv_mul_cancel_left p.1 p.2)))

/-- Definitional unfolding of `PaperLib.MeasureTheory.L2.kacTakesakiProdIsometry`. -/
theorem kacTakesakiProdIsometry_def :
    kacTakesakiProdIsometry 𝕜 μ =
      Lp.compMeasurePreservingₗᵢEquiv 𝕜
        (measurePreserving_prod_inv_mul μ μ) (measurePreserving_prod_mul μ μ)
        (Filter.EventuallyEq.of_eq
          (funext fun p : G × G ↦ Prod.ext rfl (inv_mul_cancel_left p.1 p.2))) := by
  rfl

variable {𝕜 μ}

/-- Evaluation of `kacTakesakiProdIsometry 𝕜 μ` as `Lp.compMeasurePreserving` along the shear
`(s, t) ↦ (s, s⁻¹ * t)`. -/
@[simp, grind =]
theorem kacTakesakiProdIsometry_apply (ξ : Lp 𝕜 2 (μ.prod μ)) :
    kacTakesakiProdIsometry 𝕜 μ ξ =
      Lp.compMeasurePreserving (fun p : G × G ↦ (p.1, p.1⁻¹ * p.2))
        (measurePreserving_prod_inv_mul μ μ) ξ := by
  simp [kacTakesakiProdIsometry_def]

/-- Evaluation of `(kacTakesakiProdIsometry 𝕜 μ).symm` as `Lp.compMeasurePreserving` along the
inverse shear `(s, t) ↦ (s, s * t)`. -/
@[simp, grind =]
theorem kacTakesakiProdIsometry_symm_apply (ξ : Lp 𝕜 2 (μ.prod μ)) :
    (kacTakesakiProdIsometry 𝕜 μ).symm ξ =
      Lp.compMeasurePreserving (fun p : G × G ↦ (p.1, p.1 * p.2))
        (measurePreserving_prod_mul μ μ) ξ := by
  simp [kacTakesakiProdIsometry_def]

/-- Almost-everywhere representative of `kacTakesakiProdIsometry 𝕜 μ` as precomposition with the
inverse-left-multiplication shear `(s, t) ↦ (s, s⁻¹ * t)`. -/
theorem coeFn_kacTakesakiProdIsometry (ξ : Lp 𝕜 2 (μ.prod μ)) :
    ⇑(kacTakesakiProdIsometry 𝕜 μ ξ) =ᵐ[μ.prod μ] fun p : G × G ↦ ξ (p.1, p.1⁻¹ * p.2) :=
  Lp.coeFn_compMeasurePreservingₗᵢEquiv 𝕜
    (measurePreserving_prod_inv_mul μ μ) (measurePreserving_prod_mul μ μ) _ ξ

/-- Almost-everywhere representative of `(kacTakesakiProdIsometry 𝕜 μ).symm` as precomposition with
the left-multiplication shear `(s, t) ↦ (s, s * t)`. -/
theorem coeFn_kacTakesakiProdIsometry_symm (ξ : Lp 𝕜 2 (μ.prod μ)) :
    ⇑((kacTakesakiProdIsometry 𝕜 μ).symm ξ) =ᵐ[μ.prod μ] fun p : G × G ↦ ξ (p.1, p.1 * p.2) :=
  Lp.coeFn_compMeasurePreservingₗᵢEquiv_symm 𝕜
    (measurePreserving_prod_inv_mul μ μ) (measurePreserving_prod_mul μ μ) _ ξ

/-- Almost-everywhere representative of `kacTakesakiProdIsometry 𝕜 μ (Lp.prodMul η v)` as
`(s, t) ↦ η s * v (s⁻¹ * t)`. -/
theorem coeFn_kacTakesakiProdIsometry_prodMul (η v : Lp 𝕜 2 μ) :
    ⇑(kacTakesakiProdIsometry 𝕜 μ (Lp.prodMul η v)) =ᵐ[μ.prod μ]
      fun p : G × G ↦ η p.1 * v (p.1⁻¹ * p.2) :=
  (coeFn_kacTakesakiProdIsometry (Lp.prodMul η v)).trans
    ((measurePreserving_prod_inv_mul μ μ).quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_prodMul η v))

end ProductShear

section MatrixCoefficientIntegrability

variable {𝕜 G : Type*} [RCLike 𝕜] [Group G] [MeasurableSpace G]
  [MeasurableMul₂ G] [MeasurableInv G] {μ : Measure G} [SFinite μ] [μ.IsMulLeftInvariant]

/-- On a group with measurable multiplication and inversion and an `SFinite` left-invariant measure
`μ`, every left-regular matrix coefficient $x \mapsto \langle u, \lambda_x v \rangle$ is
`AEStronglyMeasurable` with respect to `μ`. -/
@[scoped fun_prop]
theorem aestronglyMeasurable_inner_leftTranslation (u v : Lp 𝕜 2 μ) :
    AEStronglyMeasurable (fun x : G ↦ inner 𝕜 u (Lp.leftTranslation μ 2 𝕜 x v)) μ := by
  have hprod : AEStronglyMeasurable
      (fun p : G × G ↦ inner 𝕜 (u p.2) (v (p.1⁻¹ * p.2))) (μ.prod μ) :=
    (Lp.aestronglyMeasurable u).comp_snd.inner
      ((Lp.aestronglyMeasurable v).comp_quasiMeasurePreserving
        (quasiMeasurePreserving_inv_mul μ μ))
  have hfun : (fun x : G ↦ inner 𝕜 u (Lp.leftTranslation μ 2 𝕜 x v)) =
      fun x : G ↦ ∫ y, inner 𝕜 (u y) (v (x⁻¹ * y)) ∂μ := by
    funext x
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_leftTranslation (𝕜 := 𝕜) x v] with y hy
    rw [hy]
  rw [hfun]
  exact hprod.integral_prod_right'

/-- Bochner integrability of
$x \mapsto \langle \xi(x), \eta(x) \rangle_{\mathbb{K}}\,\langle u, \lambda_x v \rangle$ for all
$\xi, \eta, u, v \in L^2(G, \mu; \mathbb{K})$ with respect to an `SFinite` left-invariant measure
`μ`. -/
@[scoped fun_prop]
theorem integrable_inner_mul_inner_leftTranslation (ξ η u v : Lp 𝕜 2 μ) :
    Integrable
      (fun x : G ↦ inner 𝕜 (ξ x) (η x) * inner 𝕜 u (Lp.leftTranslation μ 2 𝕜 x v)) μ := by
  simpa only [mul_comm] using
    (L2.integrable_inner (𝕜 := 𝕜) ξ η).bdd_mul
      (aestronglyMeasurable_inner_leftTranslation u v)
      (Filter.Eventually.of_forall fun x ↦
        (norm_inner_le_norm u (Lp.leftTranslation μ 2 𝕜 x v)).trans_eq
          (by rw [LinearIsometryEquiv.norm_map]))

/-- Fubini Haar-integral formula for product-space matrix coefficients of
`kacTakesakiProdIsometry 𝕜 μ` on elementary pointwise products. -/
theorem inner_prodMul_kacTakesakiProdIsometry_prodMul (ξ η u v : Lp 𝕜 2 μ) :
    inner 𝕜 (Lp.prodMul ξ u) (kacTakesakiProdIsometry 𝕜 μ (Lp.prodMul η v)) =
      ∫ x : G, inner 𝕜 (ξ x) (η x) * inner 𝕜 u (Lp.leftTranslation μ 2 𝕜 x v) ∂μ := by
  have hae_in :
      (fun p : G × G ↦ inner 𝕜 (Lp.prodMul ξ u p)
        (kacTakesakiProdIsometry 𝕜 μ (Lp.prodMul η v) p)) =ᵐ[μ.prod μ]
      fun p : G × G ↦ inner 𝕜 (ξ p.1) (η p.1) * inner 𝕜 (u p.2) (v (p.1⁻¹ * p.2)) := by
    filter_upwards [Lp.coeFn_prodMul ξ u, coeFn_kacTakesakiProdIsometry_prodMul η v]
      with p hp₁ hp₂
    rw [hp₁, hp₂]
    simp only [RCLike.inner_apply, map_mul]
    ring
  have hint_prod : Integrable
      (fun p : G × G ↦ inner 𝕜 (ξ p.1) (η p.1) * inner 𝕜 (u p.2) (v (p.1⁻¹ * p.2)))
      (μ.prod μ) :=
    (integrable_congr hae_in).mp
      (L2.integrable_inner (Lp.prodMul ξ u) (kacTakesakiProdIsometry 𝕜 μ (Lp.prodMul η v)))
  rw [L2.inner_def, integral_congr_ae hae_in, integral_prod _ hint_prod]
  refine integral_congr_ae ?_
  filter_upwards with x
  rw [integral_const_mul]
  congr 1
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_leftTranslation (𝕜 := 𝕜) x v] with y hy
  rw [hy]

end MatrixCoefficientIntegrability

end PaperLib.MeasureTheory.L2

namespace PaperLib.HilbertTensor

open _root_.HilbertTensor
open PaperLib.MeasureTheory

/-! ### Completed Hilbert-tensor Kac--Takesaki unitary, pentagon law, and spatial coproduct -/

section PentagonCriterion

variable {𝕜 : Type*} [RCLike 𝕜]

private theorem conj_pentagon_cancel {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    (F : X ≃ₗᵢ[𝕜] Y) (A B C D E : X →L[𝕜] X) (P₁ P₂ P₃ : Y →L[𝕜] Y)
    (hA : F.toLinearIsometry.toContinuousLinearMap ∘L A ∘L
      F.symm.toLinearIsometry.toContinuousLinearMap = P₁)
    (hB : F.toLinearIsometry.toContinuousLinearMap ∘L B ∘L
      F.symm.toLinearIsometry.toContinuousLinearMap = P₂)
    (hC : F.toLinearIsometry.toContinuousLinearMap ∘L C ∘L
      F.symm.toLinearIsometry.toContinuousLinearMap = P₃)
    (hD : F.toLinearIsometry.toContinuousLinearMap ∘L D ∘L
      F.symm.toLinearIsometry.toContinuousLinearMap = P₃)
    (hE : F.toLinearIsometry.toContinuousLinearMap ∘L E ∘L
      F.symm.toLinearIsometry.toContinuousLinearMap = P₁)
    (hP : ∀ g : Y, P₁ (P₂ (P₃ g)) = P₃ (P₁ g)) :
    A ∘L (B ∘L C) = D ∘L E := by
  have happ : ∀ (L : X →L[𝕜] X) (Q : Y →L[𝕜] Y),
      F.toLinearIsometry.toContinuousLinearMap ∘L L ∘L
        F.symm.toLinearIsometry.toContinuousLinearMap = Q →
      ∀ x : X, F (L x) = Q (F x) := by
    intro L Q hLQ x
    have hx := DFunLike.congr_fun hLQ (F x)
    simpa only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometryEquiv.symm_apply_apply] using hx
  refine ContinuousLinearMap.ext fun x ↦ F.injective ?_
  simp only [ContinuousLinearMap.comp_apply]
  rw [happ A P₁ hA, happ B P₂ hB, happ C P₃ hC, happ D P₃ hD, happ E P₁ hE]
  exact hP (F x)

private theorem conj_three_intertwine {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    (F : X ≃ₗᵢ[𝕜] Y) (A B C D : X →L[𝕜] X) (P₁ P₂ P₃ Q : Y →L[𝕜] Y)
    (hA : F.toLinearIsometry.toContinuousLinearMap ∘L A =
      P₁ ∘L F.toLinearIsometry.toContinuousLinearMap)
    (hB : F.toLinearIsometry.toContinuousLinearMap ∘L B =
      P₂ ∘L F.toLinearIsometry.toContinuousLinearMap)
    (hC : F.toLinearIsometry.toContinuousLinearMap ∘L C =
      P₃ ∘L F.toLinearIsometry.toContinuousLinearMap)
    (hD : F.toLinearIsometry.toContinuousLinearMap ∘L D =
      Q ∘L F.toLinearIsometry.toContinuousLinearMap)
    (hP : ∀ y : Y, P₁ (P₂ (P₃ y)) = Q y) :
    A ∘L B ∘L C = D := by
  refine ContinuousLinearMap.ext fun x ↦ F.injective ?_
  have hc : ∀ (L : X →L[𝕜] X) (R : Y →L[𝕜] Y),
      F.toLinearIsometry.toContinuousLinearMap ∘L L =
        R ∘L F.toLinearIsometry.toContinuousLinearMap →
      ∀ z : X, F (L z) = R (F z) := fun _ _ hLR z ↦ DFunLike.congr_fun hLR z
  simp only [ContinuousLinearMap.comp_apply]
  rw [hc A P₁ hA, hc B P₂ hB, hc C P₃ hC, hc D Q hD]
  exact hP (F x)

/-- Any operator `W` on `HilbertTensor 𝕜 (Lp 𝕜 2 μ) (Lp 𝕜 2 μ)` obtained by conjugating a
measure-preserving pullback `Lp.compMeasurePreservingₗᵢ 𝕜 σ hσ` across `fubiniIsometry 𝕜 μ μ`
satisfies the pentagon equation whenever the induced threefold coordinate maps satisfy the
contravariant pentagon composition law $\sigma_{23} \circ \sigma_{13} \circ \sigma_{12} =
\sigma_{12} \circ \sigma_{23}$. -/
theorem isPentagon_of_conj_compMeasurePreserving {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [SigmaFinite μ]
    {W : HilbertTensor 𝕜 (Lp 𝕜 2 μ) (Lp 𝕜 2 μ) →L[𝕜] HilbertTensor 𝕜 (Lp 𝕜 2 μ) (Lp 𝕜 2 μ)}
    {σ : α × α → α × α} (hσ : MeasurePreserving σ (μ.prod μ) (μ.prod μ))
    (hW : W = (fubiniIsometry 𝕜 μ μ).symm.toLinearIsometry.toContinuousLinearMap ∘L
      (Lp.compMeasurePreservingₗᵢ 𝕜 σ hσ).toContinuousLinearMap ∘L
      (fubiniIsometry 𝕜 μ μ).toLinearIsometry.toContinuousLinearMap)
    (hpent : (fun p : α × (α × α) ↦ (p.1, σ p.2)) ∘
        (fun p : α × (α × α) ↦ ((σ (p.1, p.2.2)).1, (p.2.1, (σ (p.1, p.2.2)).2))) ∘
        (fun p : α × (α × α) ↦ ((σ (p.1, p.2.1)).1, ((σ (p.1, p.2.1)).2, p.2.2))) =
      (fun p : α × (α × α) ↦ ((σ (p.1, p.2.1)).1, ((σ (p.1, p.2.1)).2, p.2.2))) ∘
        (fun p : α × (α × α) ↦ (p.1, σ p.2))) :
    IsPentagon W := by
  subst hW
  rw [isPentagon_iff]
  refine conj_pentagon_cancel (fubiniThreeIsometry 𝕜 μ μ μ) _ _ _ _ _ _ _ _
    (fubiniThreeIsometry_conj_leg12_compMeasurePreserving (𝕜 := 𝕜) (κ := μ) hσ)
    (fubiniThreeIsometry_conj_leg13_compMeasurePreserving (𝕜 := 𝕜) (ν := μ) hσ)
    (fubiniThreeIsometry_conj_leg23_compMeasurePreserving (𝕜 := 𝕜) (μ := μ) hσ)
    (fubiniThreeIsometry_conj_leg23_compMeasurePreserving (𝕜 := 𝕜) (μ := μ) hσ)
    (fubiniThreeIsometry_conj_leg12_compMeasurePreserving (𝕜 := 𝕜) (κ := μ) hσ)
    fun g ↦ ?_
  simp only [LinearIsometry.coe_toContinuousLinearMap, Lp.compMeasurePreservingₗᵢ_apply]
  rw [← Lp.compMeasurePreserving_comp_apply,
    ← Lp.compMeasurePreserving_comp_apply,
    ← Lp.compMeasurePreserving_comp_apply]
  exact Lp.compMeasurePreserving_congr_eq _ _ hpent g

end PentagonCriterion

section KacTakesakiUnitary

variable (𝕜 : Type*) [RCLike 𝕜] {G : Type*} [Group G] [MeasurableSpace G]
  [MeasurableMul₂ G] [MeasurableInv G] (μ : Measure G) [SigmaFinite μ] [μ.IsMulLeftInvariant]

/-- The Kac--Takesaki linear isometric equivalence
$W_{G, \mu} = \mathcal{F}_{\mu, \mu}^{-1} \circ \widetilde{W}_{G, \mu} \circ \mathcal{F}_{\mu, \mu}$
on the completed Hilbert tensor square `HilbertTensor 𝕜 (Lp 𝕜 2 μ) (Lp 𝕜 2 μ)` of a group `G`
with measurable multiplication and inversion and a `SigmaFinite` left-invariant measure `μ`. -/
noncomputable def kacTakesakiIsometry :
    HilbertTensor 𝕜 (Lp 𝕜 2 μ) (Lp 𝕜 2 μ) ≃ₗᵢ[𝕜] HilbertTensor 𝕜 (Lp 𝕜 2 μ) (Lp 𝕜 2 μ) :=
  (fubiniIsometry 𝕜 μ μ).trans
    ((MeasureTheory.L2.kacTakesakiProdIsometry 𝕜 μ).trans (fubiniIsometry 𝕜 μ μ).symm)

/-- Definitional unfolding of `PaperLib.HilbertTensor.kacTakesakiIsometry`. -/
theorem kacTakesakiIsometry_def :
    kacTakesakiIsometry 𝕜 μ =
      (fubiniIsometry 𝕜 μ μ).trans
        ((MeasureTheory.L2.kacTakesakiProdIsometry 𝕜 μ).trans (fubiniIsometry 𝕜 μ μ).symm) := by
  rfl

/-- The bounded Kac--Takesaki unitary operator
$W_{G, \mu} \in \mathcal{B}\bigl(L^2(G, \mu; \mathbb{K}) \mathbin{\widehat{\otimes}}_{\mathbb{K}}
L^2(G, \mu; \mathbb{K})\bigr)$ underlying `kacTakesakiIsometry 𝕜 μ`. -/
noncomputable def kacTakesakiCLM :
    HilbertTensor 𝕜 (Lp 𝕜 2 μ) (Lp 𝕜 2 μ) →L[𝕜] HilbertTensor 𝕜 (Lp 𝕜 2 μ) (Lp 𝕜 2 μ) :=
  (kacTakesakiIsometry 𝕜 μ).toLinearIsometry.toContinuousLinearMap

/-- Definitional unfolding of `PaperLib.HilbertTensor.kacTakesakiCLM`. -/
theorem kacTakesakiCLM_def :
    kacTakesakiCLM 𝕜 μ = (kacTakesakiIsometry 𝕜 μ).toLinearIsometry.toContinuousLinearMap := by
  rfl

variable {𝕜 μ}

/-- The continuous linear map underlying `kacTakesakiIsometry 𝕜 μ` is `kacTakesakiCLM 𝕜 μ`. -/
@[simp, grind =]
theorem toContinuousLinearMap_kacTakesakiIsometry :
    (kacTakesakiIsometry 𝕜 μ).toLinearIsometry.toContinuousLinearMap = kacTakesakiCLM 𝕜 μ := by
  rfl

/-- Pointwise coincidence of `kacTakesakiCLM 𝕜 μ` with `kacTakesakiIsometry 𝕜 μ`. -/
theorem kacTakesakiCLM_apply (w : HilbertTensor 𝕜 (Lp 𝕜 2 μ) (Lp 𝕜 2 μ)) :
    kacTakesakiCLM 𝕜 μ w = kacTakesakiIsometry 𝕜 μ w := by
  rfl

/-- Applying `fubiniIsometry 𝕜 μ μ` intertwines `kacTakesakiIsometry 𝕜 μ` with
`PaperLib.MeasureTheory.L2.kacTakesakiProdIsometry 𝕜 μ`. -/
@[simp, grind =]
theorem fubiniIsometry_kacTakesakiIsometry (w : HilbertTensor 𝕜 (Lp 𝕜 2 μ) (Lp 𝕜 2 μ)) :
    fubiniIsometry 𝕜 μ μ (kacTakesakiIsometry 𝕜 μ w) =
      MeasureTheory.L2.kacTakesakiProdIsometry 𝕜 μ (fubiniIsometry 𝕜 μ μ w) := by
  simp [kacTakesakiIsometry_def]

/-- Applying `fubiniIsometry 𝕜 μ μ` intertwines `(kacTakesakiIsometry 𝕜 μ).symm` with
`(PaperLib.MeasureTheory.L2.kacTakesakiProdIsometry 𝕜 μ).symm`. -/
@[simp, grind =]
theorem fubiniIsometry_kacTakesakiIsometry_symm (w : HilbertTensor 𝕜 (Lp 𝕜 2 μ) (Lp 𝕜 2 μ)) :
    fubiniIsometry 𝕜 μ μ ((kacTakesakiIsometry 𝕜 μ).symm w) =
      (MeasureTheory.L2.kacTakesakiProdIsometry 𝕜 μ).symm (fubiniIsometry 𝕜 μ μ w) := by
  apply (MeasureTheory.L2.kacTakesakiProdIsometry 𝕜 μ).injective
  rw [LinearIsometryEquiv.apply_symm_apply, ← fubiniIsometry_kacTakesakiIsometry,
    LinearIsometryEquiv.apply_symm_apply]

/-- Applying `fubiniIsometry 𝕜 μ μ` intertwines `kacTakesakiCLM 𝕜 μ` with
`PaperLib.MeasureTheory.L2.kacTakesakiProdIsometry 𝕜 μ`. -/
@[simp, grind =]
theorem fubiniIsometry_kacTakesakiCLM (w : HilbertTensor 𝕜 (Lp 𝕜 2 μ) (Lp 𝕜 2 μ)) :
    fubiniIsometry 𝕜 μ μ (kacTakesakiCLM 𝕜 μ w) =
      MeasureTheory.L2.kacTakesakiProdIsometry 𝕜 μ (fubiniIsometry 𝕜 μ μ w) :=
  fubiniIsometry_kacTakesakiIsometry w

/-- Evaluation of `fubiniIsometry 𝕜 μ μ` on `kacTakesakiCLM 𝕜 μ (tmul 𝕜 f g)` as
`PaperLib.MeasureTheory.L2.kacTakesakiProdIsometry 𝕜 μ (Lp.prodMul f g)`. -/
@[grind =]
theorem fubiniIsometry_kacTakesakiCLM_tmul (f g : Lp 𝕜 2 μ) :
    fubiniIsometry 𝕜 μ μ (kacTakesakiCLM 𝕜 μ (tmul 𝕜 f g)) =
      MeasureTheory.L2.kacTakesakiProdIsometry 𝕜 μ (Lp.prodMul f g) := by
  rw [fubiniIsometry_kacTakesakiCLM, fubiniIsometry_tmul]

/-- Almost-everywhere representative of `fubiniIsometry 𝕜 μ μ (kacTakesakiCLM 𝕜 μ (tmul 𝕜 f g))`
as `(s, t) ↦ f s * g (s⁻¹ * t)`. -/
theorem coeFn_fubiniIsometry_kacTakesakiCLM_tmul (f g : Lp 𝕜 2 μ) :
    ⇑(fubiniIsometry 𝕜 μ μ (kacTakesakiCLM 𝕜 μ (tmul 𝕜 f g))) =ᵐ[μ.prod μ]
      fun p : G × G ↦ f p.1 * g (p.1⁻¹ * p.2) := by
  rw [fubiniIsometry_kacTakesakiCLM_tmul]
  exact MeasureTheory.L2.coeFn_kacTakesakiProdIsometry_prodMul f g

/-- The Hilbert-space adjoint of `kacTakesakiCLM 𝕜 μ` is the continuous linear map underlying
`(kacTakesakiIsometry 𝕜 μ).symm`. -/
@[simp, grind =]
theorem adjoint_kacTakesakiCLM :
    (kacTakesakiCLM 𝕜 μ).adjoint =
      (kacTakesakiIsometry 𝕜 μ).symm.toLinearIsometry.toContinuousLinearMap := by
  rw [kacTakesakiCLM_def, LinearIsometryEquiv.toContinuousLinearMap_toLinearIsometry,
    LinearIsometryEquiv.adjoint_eq_symm,
    LinearIsometryEquiv.toContinuousLinearMap_toLinearIsometry]

/-- `kacTakesakiCLM 𝕜 μ` is a unitary bounded operator on
`HilbertTensor 𝕜 (Lp 𝕜 2 μ) (Lp 𝕜 2 μ)`. -/
theorem kacTakesakiCLM_mem_unitary :
    kacTakesakiCLM 𝕜 μ ∈
      unitary (HilbertTensor 𝕜 (Lp 𝕜 2 μ) (Lp 𝕜 2 μ) →L[𝕜]
        HilbertTensor 𝕜 (Lp 𝕜 2 μ) (Lp 𝕜 2 μ)) :=
  toContinuousLinearMap_mem_unitary (kacTakesakiIsometry 𝕜 μ)

private theorem kacTakesakiCLM_eq_conj_fubiniIsometry :
    kacTakesakiCLM 𝕜 μ =
      (fubiniIsometry 𝕜 μ μ).symm.toLinearIsometry.toContinuousLinearMap ∘L
        (Lp.compMeasurePreservingₗᵢ 𝕜 (fun p : G × G ↦ (p.1, p.1⁻¹ * p.2))
          (measurePreserving_prod_inv_mul μ μ)).toContinuousLinearMap ∘L
        (fubiniIsometry 𝕜 μ μ).toLinearIsometry.toContinuousLinearMap :=
  ContinuousLinearMap.ext fun w ↦ by
    simp only [kacTakesakiCLM_def, kacTakesakiIsometry_def,
      LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
      LinearIsometryEquiv.trans_apply, MeasureTheory.L2.kacTakesakiProdIsometry_apply,
      ContinuousLinearMap.comp_apply, Lp.compMeasurePreservingₗᵢ_apply]

private theorem fubiniIsometry_comp_kacTakesakiCLM :
    (fubiniIsometry 𝕜 μ μ).toLinearIsometry.toContinuousLinearMap ∘L kacTakesakiCLM 𝕜 μ =
      (Lp.compMeasurePreservingₗᵢ 𝕜 (fun p : G × G ↦ (p.1, p.1⁻¹ * p.2))
        (measurePreserving_prod_inv_mul μ μ)).toContinuousLinearMap ∘L
        (fubiniIsometry 𝕜 μ μ).toLinearIsometry.toContinuousLinearMap :=
  ContinuousLinearMap.ext fun w ↦ by
    simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry, fubiniIsometry_kacTakesakiCLM,
      MeasureTheory.L2.kacTakesakiProdIsometry_apply, Lp.compMeasurePreservingₗᵢ_apply]

private theorem fubiniIsometry_comp_adjoint_kacTakesakiCLM :
    (fubiniIsometry 𝕜 μ μ).toLinearIsometry.toContinuousLinearMap ∘L
        (kacTakesakiCLM 𝕜 μ).adjoint =
      (Lp.compMeasurePreservingₗᵢ 𝕜 (fun p : G × G ↦ (p.1, p.1 * p.2))
        (measurePreserving_prod_mul μ μ)).toContinuousLinearMap ∘L
        (fubiniIsometry 𝕜 μ μ).toLinearIsometry.toContinuousLinearMap := by
  rw [adjoint_kacTakesakiCLM]
  exact ContinuousLinearMap.ext fun w ↦ by
    simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry, fubiniIsometry_kacTakesakiIsometry_symm,
      MeasureTheory.L2.kacTakesakiProdIsometry_symm_apply, Lp.compMeasurePreservingₗᵢ_apply]

/-- The Kac--Takesaki operator $W_{G, \mu}$ satisfies the Baaj--Skandalis pentagon equation
$(W_{G, \mu})_{12}\,(W_{G, \mu})_{13}\,(W_{G, \mu})_{23} = (W_{G, \mu})_{23}\,(W_{G, \mu})_{12}$. -/
theorem isPentagon_kacTakesakiCLM : IsPentagon (kacTakesakiCLM 𝕜 μ) := by
  refine isPentagon_of_conj_compMeasurePreserving (measurePreserving_prod_inv_mul μ μ)
    kacTakesakiCLM_eq_conj_fubiniIsometry ?_
  funext ⟨r, s, t⟩
  simp only [Function.comp_apply, mul_inv_rev, inv_inv]
  rw [mul_assoc s⁻¹ r (r⁻¹ * t), mul_inv_cancel_left]

/-- The Kac--Takesaki operator $W_{G, \mu}$ is a multiplicative unitary on $L^2(G, \mu; \mathbb{K})$
for every group $G$ with measurable multiplication and inversion and `SigmaFinite` left-invariant
measure `μ`. -/
theorem isMultiplicativeUnitary_kacTakesakiCLM :
    IsMultiplicativeUnitary (kacTakesakiCLM 𝕜 μ) := by
  rw [isMultiplicativeUnitary_iff]
  exact ⟨kacTakesakiCLM_mem_unitary, isPentagon_kacTakesakiCLM⟩

/-- The dual spatial comultiplication $\widehat{\Delta}_{W_{G, \mu}}$ makes every left regular
unitary $\lambda_g$ (`Lp.leftTranslation μ 2 𝕜 g`) group-like:
$\widehat{\Delta}_{W_{G, \mu}}(\lambda_g) = W_{G, \mu}\,(\lambda_g \mathbin{\widehat{\otimes}}
\mathrm{id})\,W_{G, \mu}^* = \lambda_g \mathbin{\widehat{\otimes}} \lambda_g$. -/
theorem leftSpatialComul_kacTakesakiCLM_leftTranslation (g : G) :
    leftSpatialComul (kacTakesakiCLM 𝕜 μ)
        ((Lp.leftTranslation μ 2 𝕜 g).toLinearIsometry.toContinuousLinearMap) =
      mapL ((Lp.leftTranslation μ 2 𝕜 g).toLinearIsometry.toContinuousLinearMap)
        ((Lp.leftTranslation μ 2 𝕜 g).toLinearIsometry.toContinuousLinearMap) := by
  rw [leftSpatialComul_def]
  have hid1 : ContinuousLinearMap.id 𝕜 (Lp 𝕜 2 μ) =
      (Lp.compMeasurePreservingₗᵢ 𝕜 id (MeasurePreserving.id μ)).toContinuousLinearMap :=
    ContinuousLinearMap.ext fun f ↦ by simp [Lp.compMeasurePreserving_id]
  have hmid :
      (fubiniIsometry 𝕜 μ μ).toLinearIsometry.toContinuousLinearMap ∘L
        mapL ((Lp.leftTranslation μ 2 𝕜 g).toLinearIsometry.toContinuousLinearMap) (.id 𝕜 _) =
      (Lp.compMeasurePreservingₗᵢ 𝕜 (Prod.map (g⁻¹ * ·) id)
        ((measurePreserving_mul_left μ g⁻¹).prod (MeasurePreserving.id μ))).toContinuousLinearMap ∘L
        (fubiniIsometry 𝕜 μ μ).toLinearIsometry.toContinuousLinearMap := by
    rw [Lp.toContinuousLinearMap_leftTranslation μ 2 𝕜 g, hid1]
    exact fubiniIsometry_comp_mapL_compMeasurePreserving
      (measurePreserving_mul_left μ g⁻¹) (MeasurePreserving.id μ)
  have hrhs :
      (fubiniIsometry 𝕜 μ μ).toLinearIsometry.toContinuousLinearMap ∘L
        mapL ((Lp.leftTranslation μ 2 𝕜 g).toLinearIsometry.toContinuousLinearMap)
          ((Lp.leftTranslation μ 2 𝕜 g).toLinearIsometry.toContinuousLinearMap) =
      (Lp.compMeasurePreservingₗᵢ 𝕜 (Prod.map (g⁻¹ * ·) (g⁻¹ * ·))
        ((measurePreserving_mul_left μ g⁻¹).prod
          (measurePreserving_mul_left μ g⁻¹))).toContinuousLinearMap ∘L
        (fubiniIsometry 𝕜 μ μ).toLinearIsometry.toContinuousLinearMap := by
    rw [Lp.toContinuousLinearMap_leftTranslation μ 2 𝕜 g]
    exact fubiniIsometry_comp_mapL_compMeasurePreserving
      (measurePreserving_mul_left μ g⁻¹) (measurePreserving_mul_left μ g⁻¹)
  refine conj_three_intertwine (fubiniIsometry 𝕜 μ μ) _ _ _ _ _ _ _ _
    fubiniIsometry_comp_kacTakesakiCLM hmid fubiniIsometry_comp_adjoint_kacTakesakiCLM hrhs
    fun y ↦ ?_
  simp only [LinearIsometry.coe_toContinuousLinearMap, Lp.compMeasurePreservingₗᵢ_apply]
  rw [← Lp.compMeasurePreserving_comp_apply, ← Lp.compMeasurePreserving_comp_apply]
  refine Lp.compMeasurePreserving_congr_eq _ _ ?_ y
  funext ⟨s, t⟩
  simp only [Function.comp_apply, Prod.map_apply, id_eq]
  rw [mul_assoc g⁻¹ s (s⁻¹ * t), mul_inv_cancel_left]

/-- Group-likeness $\widehat{\Delta}_{W_{G, \mu}}(\lambda_g) =
\lambda_g \mathbin{\widehat{\otimes}} \lambda_g$ phrased in terms of `Lp.leftRegularCLM`. -/
@[simp, grind =]
theorem leftSpatialComul_kacTakesakiCLM_leftRegularCLM (g : G) :
    leftSpatialComul (kacTakesakiCLM 𝕜 μ) (Lp.leftRegularCLM 𝕜 μ g) =
      mapL (Lp.leftRegularCLM 𝕜 μ g) (Lp.leftRegularCLM 𝕜 μ g) :=
  leftSpatialComul_kacTakesakiCLM_leftTranslation g

/-- Haar-integral matrix-coefficient formula for `kacTakesakiCLM 𝕜 μ`: for all
$\xi, \eta, u, v \in L^2(G, \mu; \mathbb{K})$,
$\langle \xi \mathbin{\widehat{\otimes}} u, W_{G, \mu}(\eta \mathbin{\widehat{\otimes}} v) \rangle$
equals $\int_G \langle \xi(x), \eta(x) \rangle_{\mathbb{K}}\,\langle u, \lambda_x v \rangle
\,\mathrm{d}\mu(x)$, paired with Bochner integrability
`PaperLib.MeasureTheory.L2.integrable_inner_mul_inner_leftTranslation`. -/
theorem inner_tmul_kacTakesakiCLM_tmul (ξ η u v : Lp 𝕜 2 μ) :
    inner 𝕜 (tmul 𝕜 ξ u) (kacTakesakiCLM 𝕜 μ (tmul 𝕜 η v)) =
      ∫ x : G, inner 𝕜 (ξ x) (η x) * inner 𝕜 u (Lp.leftTranslation μ 2 𝕜 x v) ∂μ := by
  rw [← (fubiniIsometry 𝕜 μ μ).inner_map_map, fubiniIsometry_tmul,
    fubiniIsometry_kacTakesakiCLM_tmul,
    MeasureTheory.L2.inner_prodMul_kacTakesakiProdIsometry_prodMul]

/-- Consequent weak-integral formula characterizing the right-leg slice
$(\omega_{\xi, \eta} \otimes \mathrm{id})(W_{G, \mu}) =
\mathrm{leftSlice}\,\xi\,\eta\,(W_{G, \mu}) \in \mathcal{B}(L^2(G, \mu; \mathbb{K}))$ as the
integrated left-regular operator against $x \mapsto \langle \xi(x), \eta(x) \rangle$. -/
theorem inner_leftSlice_kacTakesakiCLM_apply (ξ η u v : Lp 𝕜 2 μ) :
    inner 𝕜 u (leftSlice ξ η (kacTakesakiCLM 𝕜 μ) v) =
      ∫ x : G, inner 𝕜 (ξ x) (η x) * inner 𝕜 u (Lp.leftTranslation μ 2 𝕜 x v) ∂μ := by
  rw [inner_leftSlice_apply, inner_tmul_kacTakesakiCLM_tmul]

end KacTakesakiUnitary

/-! ### Nontriviality on discrete groups -/

section DiscreteWitnesses

variable (𝕜 : Type*) [RCLike 𝕜]

/-- On any countable discrete group containing a non-identity element `g ≠ 1`, the Kac--Takesaki
operator for `Measure.count` is distinct from the identity operator `1`. -/
theorem kacTakesakiCLM_count_ne_one_of_ne_one {G : Type*} [Group G] [MeasurableSpace G]
    [DiscreteMeasurableSpace G] [Countable G] {g : G} (hg : g ≠ 1) :
    kacTakesakiCLM 𝕜 (Measure.count : Measure G) ≠ 1 := by
  -- Step 1: Pair `δg ⊗̂ δg` against `T (δg ⊗̂ δ1)` under the contradiction assumption `T = 1`.
  let μc : Measure G := Measure.count
  intro h1
  have hfin_g : μc ({g} : Set G) ≠ ⊤ := by simp [μc]
  have hfin_1 : μc ({(1 : G)} : Set G) ≠ ⊤ := by simp [μc]
  let δg : Lp 𝕜 2 μc := indicatorConstLp 2 (measurableSet_singleton g) hfin_g (1 : 𝕜)
  let δ1 : Lp 𝕜 2 μc := indicatorConstLp 2 (measurableSet_singleton (1 : G)) hfin_1 (1 : 𝕜)
  have hin := congrArg (fun T : HilbertTensor 𝕜 (Lp 𝕜 2 μc) (Lp 𝕜 2 μc) →L[𝕜]
      HilbertTensor 𝕜 (Lp 𝕜 2 μc) (Lp 𝕜 2 μc) ↦
    inner 𝕜 (tmul 𝕜 δg δg) (T (tmul 𝕜 δg δ1))) h1
  rw [one_apply_eq_self, inner_tmul_kacTakesakiCLM_tmul, inner_tmul] at hin
  -- Step 2: Evaluate `λ_g δ1 = δg`, norm `⟨δg, δg⟩ = 1`, and orthogonality `⟨δg, δ1⟩ = 0`.
  have htr : Lp.leftTranslation μc 2 𝕜 g δ1 = δg := by
    refine Lp.ext ?_
    filter_upwards [Lp.coeFn_leftTranslation (𝕜 := 𝕜) g δ1,
      (measurePreserving_mul_left μc g⁻¹).quasiMeasurePreserving.ae
        (indicatorConstLp_coeFn (p := 2) (hs := measurableSet_singleton (1 : G))
          (hμs := hfin_1) (c := (1 : 𝕜))),
      indicatorConstLp_coeFn (p := 2) (hs := measurableSet_singleton g)
        (hμs := hfin_g) (c := (1 : 𝕜))] with x hx h1x hgx
    rw [hx, h1x, hgx]
    by_cases hxg : x = g
    · subst hxg; simp
    · have hne : g⁻¹ * x ≠ 1 := fun heq ↦ hxg (by simpa using congrArg (g * ·) heq)
      simp [hxg, hne]
  have hnorm_g : inner 𝕜 δg δg = (1 : 𝕜) := by
    rw [L2.inner_indicatorConstLp_one_indicatorConstLp_one]
    simp [μc, Measure.real]
  have horth : inner 𝕜 δg δ1 = (0 : 𝕜) := by
    rw [L2.inner_indicatorConstLp_one_indicatorConstLp_one]
    have hdisj : ({g} : Set G) ∩ {(1 : G)} = ∅ := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false,
        iff_false, not_and]
      rintro rfl
      exact hg
    simp [hdisj]
  -- Step 3: Compute the Haar matrix-coefficient integral as `1` and derive `1 = 0`.
  have hint_val :
      ∫ x : G, inner 𝕜 (δg x) (δg x) * inner 𝕜 δg (Lp.leftTranslation μc 2 𝕜 x δ1) ∂μc = 1 := by
    have hae : (fun x : G ↦
        inner 𝕜 (δg x) (δg x) * inner 𝕜 δg (Lp.leftTranslation μc 2 𝕜 x δ1)) =ᵐ[μc]
        ({g} : Set G).indicator (fun _ ↦ (1 : 𝕜)) := by
      filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := measurableSet_singleton g)
        (hμs := hfin_g) (c := (1 : 𝕜))] with x hx
      rw [hx]
      by_cases hxg : x = g
      · rw [hxg, Set.indicator_of_mem (Set.mem_singleton g), RCLike.inner_apply, map_one,
          mul_one, one_mul, htr, hnorm_g]
      · rw [Set.indicator_of_notMem hxg, inner_zero_left, zero_mul]
    rw [integral_congr_ae hae, integral_indicator (measurableSet_singleton g),
      setIntegral_const]
    simp [μc, Measure.real]
  rw [hint_val, hnorm_g, horth, mul_zero] at hin
  exact one_ne_zero hin

/-- On the finite group `Multiplicative (Fin 2)` with counting measure, the Kac--Takesaki operator
is a non-identity multiplicative unitary. -/
theorem kacTakesakiCLM_multiplicative_fin_two_ne_one :
    kacTakesakiCLM 𝕜 (Measure.count : Measure (Multiplicative (Fin 2))) ≠ 1 := by
  have _ : DiscreteMeasurableSpace (Multiplicative (Fin 2)) := ⟨fun _ ↦ trivial⟩
  exact kacTakesakiCLM_count_ne_one_of_ne_one 𝕜
    (g := Multiplicative.ofAdd (1 : Fin 2)) (by decide)

/-- On the non-abelian symmetric group `Equiv.Perm (Fin 3)` equipped with the discrete measurable
structure `⊤` and counting measure `Measure.count`, `kacTakesakiCLM` is a non-identity
multiplicative unitary whose dual spatial comultiplication makes two non-commuting left regular
unitaries group-like. -/
theorem exists_measurableSpace_perm_fin_three_kacTakesakiCLM :
    ∃ (m : MeasurableSpace (Equiv.Perm (Fin 3)))
      (hd : @DiscreteMeasurableSpace (Equiv.Perm (Fin 3)) m),
      let _ := m
      have _ := hd
      let μc : Measure (Equiv.Perm (Fin 3)) := Measure.count
      kacTakesakiCLM 𝕜 μc ≠ 1 ∧
        IsMultiplicativeUnitary (kacTakesakiCLM 𝕜 μc) ∧
        ∃ σ τ : Equiv.Perm (Fin 3),
          σ * τ ≠ τ * σ ∧
          leftSpatialComul (kacTakesakiCLM 𝕜 μc) (Lp.leftRegularCLM 𝕜 μc σ) =
            mapL (Lp.leftRegularCLM 𝕜 μc σ) (Lp.leftRegularCLM 𝕜 μc σ) ∧
          leftSpatialComul (kacTakesakiCLM 𝕜 μc) (Lp.leftRegularCLM 𝕜 μc τ) =
            mapL (Lp.leftRegularCLM 𝕜 μc τ) (Lp.leftRegularCLM 𝕜 μc τ) := by
  let _ : MeasurableSpace (Equiv.Perm (Fin 3)) := ⊤
  have hd : DiscreteMeasurableSpace (Equiv.Perm (Fin 3)) := ⟨fun _ ↦ trivial⟩
  exact ⟨⊤, hd, kacTakesakiCLM_count_ne_one_of_ne_one 𝕜 (g := Equiv.swap (0 : Fin 3) 1) (by decide),
    isMultiplicativeUnitary_kacTakesakiCLM, Equiv.swap 0 1, Equiv.swap 1 2, by decide,
    leftSpatialComul_kacTakesakiCLM_leftRegularCLM (Equiv.swap 0 1),
    leftSpatialComul_kacTakesakiCLM_leftRegularCLM (Equiv.swap 1 2)⟩

end DiscreteWitnesses

end PaperLib.HilbertTensor
