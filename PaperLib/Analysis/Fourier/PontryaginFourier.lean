module

public import PaperLib.Analysis.Fourier.PontryaginTopology
public import PaperLib.Topology.ContinuousMap.StoneWeierstrass.Unitization
public import Mathlib.MeasureTheory.Group.Circle
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import TauCeti.MeasureTheory.Function.Lp.GroupConvolution
public import TauCeti.MeasureTheory.Group.Inversion
public import TauCeti.MeasureTheory.Group.TypeTags
public import TauCeti.MeasureTheory.Measure.Count.Topology
public import TauCeti.RepresentationTheory.Compact.Haar
public import TauCeti.Topology.Algebra.PontryaginDual

import PaperLib.Topology.ContinuousMap.StoneWeierstrass.Approximation
import TauCeti.MeasureTheory.Function.Lp.LocallyCompact
import TauCeti.MeasureTheory.Function.Lp.Star
import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Basic

/-!
# The $L^1$ Fourier Transform, Group Convolution $\star$-Algebra, and Riemann–Lebesgue Theory

For a locally compact Hausdorff abelian group $G$ equipped with a regular Haar measure $m$, this
module establishes the general locally compact abelian Riemann–Lebesgue theorem, constructs the
group convolution Banach $\star$-algebra `MeasureTheory.L1GroupAlgebra G m`, and proves Folland's
Proposition 4.13 that the $L^1$ Fourier transform is a contractive non-unital $\mathbb{C}$-$\star$-
algebra homomorphism into $C_0(\widehat{G}, \mathbb{C})$ with uniformly dense range:

1. **Elementary LCA Riemann–Lebesgue theory**: Using strong continuity of left translation in
   $L^1(G, m)$ together with Tychonoff compactness of $G \to \mathbb{T}$, we prove without Gelfand
   theory, Plancherel theory, or second-countability assumptions that every superlevel set
   $\{\gamma \in \widehat{G} : \varepsilon \le \|\hat{f}(\gamma)\|\}$ ($\varepsilon > 0$,
   $f \in L^1(G, m)$) is compact in `PontryaginDual G`. Hence `PontryaginDual.l1FourierTransform`
   tends to $0$ along `cocompact (PontryaginDual G)` and lifts to a contractive operator
   `PontryaginDual.l1FourierCLM m : Lp ℂ 1 m →L[ℂ] C₀(PontryaginDual G, ℂ)` of norm at most $1$.
2. **Group convolution Banach $\star$-algebra `MeasureTheory.L1GroupAlgebra G m`**: Wraps
   `Lp ℂ 1 m` via `ofLp` / `toLp` and `linearIsometryEquiv`, equipping it with Bochner-integral
   group convolution (`NonUnitalNormedRing`, `NonUnitalNormedCommRing`, `NormedSpace ℂ`,
   `IsScalarTower ℂ`, `SMulCommClass ℂ`, `CompleteSpace`) and the isometric $\star$-involution
   $f^*(x) = \overline{f(x^{-1})}$ (`StarRing`, `StarModule ℂ`, `NormedStarGroup`).
3. **Folland Proposition 4.13 (`PontryaginDual.l1FourierStarHom`) and additive LCA bridge**:
   Proves the convolution-multiplication law without Fubini by passing continuous linear point
   evaluation through the $L^1$-valued Bochner integral, proves the involution law, bundles
   `PontryaginDual.l1FourierStarHom m : L1GroupAlgebra G m →⋆ₙₐ[ℂ] C₀(PontryaginDual G, ℂ)`, and
   deduces uniform density of its range via locally compact Stone–Weierstrass, together with the
   additive LCA bridge `MeasureTheory.AddL1GroupAlgebra` and `PontryaginDual.addL1FourierStarHom`.
4. **Concrete examples and sharpness**: Establishes nontriviality, dense range, and exact norm
   attainment (`‖l1FourierCLM (TauCeti.haarProb Circle)‖ = 1`) on `Circle` and on `ℤ` /
   `Multiplicative ℤ` with `Measure.count`, and proves sharpness of Haar positivity via failure of
   `DenseRange` for the zero measure on `Circle`.

## Main declarations

* `PontryaginDual.isCompact_setOf_le_norm_l1FourierTransform`,
  `PontryaginDual.l1FourierTransform_tendsto_cocompact`: compactness of Fourier superlevel sets and
  cocompact decay of $L^1$ Fourier transforms on locally compact Hausdorff abelian groups.
* `PontryaginDual.l1FourierZeroAtInfty`, `PontryaginDual.l1FourierCLM`,
  `PontryaginDual.norm_l1FourierZeroAtInfty_le`, `PontryaginDual.opNorm_l1FourierCLM_le`: the $L^1$
  Fourier transform into $C_0(\widehat{G}, \mathbb{C})$ as a contractive continuous linear map.
* `MeasureTheory.L1GroupAlgebra`, `MeasureTheory.L1GroupAlgebra.linearIsometryEquiv`,
  `MeasureTheory.AddL1GroupAlgebra`: the group convolution Banach $\star$-algebra on
  multiplicative and additive locally compact groups.
* `PontryaginDual.l1FourierZeroAtInfty_convolutionL`, `PontryaginDual.l1FourierZeroAtInfty_mul`,
  `PontryaginDual.l1FourierZeroAtInfty_star`, `PontryaginDual.l1FourierStarHom`,
  `PontryaginDual.addL1FourierStarHom`: the $L^1$ Fourier non-unital $\star$-algebra homomorphisms.
* `PontryaginDual.vanishesNowhere_range_l1FourierStarHom`,
  `PontryaginDual.separatesPoints_range_l1FourierStarHom`,
  `PontryaginDual.topologicalClosure_range_l1FourierStarHom`,
  `PontryaginDual.denseRange_l1FourierStarHom`,
  `PontryaginDual.denseRange_addL1FourierStarHom`: Folland Proposition 4.13.
* `PontryaginDual.circleConstOne`, `PontryaginDual.opNorm_l1FourierCLM_haarProb_circle`,
  `PontryaginDual.intUnitMass`, `PontryaginDual.not_denseRange_l1FourierZeroMeasure_circle`:
  concrete norm-attaining examples and sharpness on `Circle` and `ℤ`.
-/

@[expose] public section
noncomputable section

open Bornology Filter Function MeasureTheory Set Topology
open scoped ENNReal ZeroAtInfty

/-! ### Part 1: Equicontinuity of superlevel sets and the LCA Riemann–Lebesgue theorem -/

namespace PontryaginDual

section TranslationEstimates

variable {G : Type*} [Monoid G] [TopologicalSpace G] [MeasurableSpace G]

/-- Almost-everywhere equal functions on `G` have identical $L^1$ Fourier transforms. -/
theorem l1FourierTransform_congr_ae {m : Measure G} {f g : G → ℂ} (hfg : f =ᵐ[m] g)
    (γ : PontryaginDual G) :
    l1FourierTransform m f γ = l1FourierTransform m g γ := by
  rw [l1FourierTransform_def, l1FourierTransform_def]
  refine integral_congr_ae ?_
  filter_upwards [hfg] with x hx
  rw [hx]

/-- For every `u : Lp ℂ 1 m` and `γ : PontryaginDual G`, `‖l1FourierTransform m u γ‖ ≤ ‖u‖`. -/
theorem norm_l1FourierTransform_Lp_le (m : Measure G) (u : Lp ℂ 1 m) (γ : PontryaginDual G) :
    ‖l1FourierTransform m u γ‖ ≤ ‖u‖ :=
  (norm_l1FourierTransform_le m u γ).trans_eq (L1.norm_eq_integral_norm u).symm

/-- Additivity of `l1FourierTransform` on `Lp ℂ 1 m` classes. -/
theorem l1FourierTransform_Lp_add [BorelSpace G] (m : Measure G) (u v : Lp ℂ 1 m)
    (γ : PontryaginDual G) :
    l1FourierTransform m (u + v : Lp ℂ 1 m) γ =
      l1FourierTransform m u γ + l1FourierTransform m v γ := by
  rw [l1FourierTransform_congr_ae (Lp.coeFn_add u v) γ, l1FourierTransform_def,
    l1FourierTransform_def, l1FourierTransform_def,
    ← integral_add (integrable_mul_star_char (L1.integrable_coeFn u) γ)
      (integrable_mul_star_char (L1.integrable_coeFn v) γ)]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only [Pi.add_apply]
  ring

/-- Scalar homogeneity of `l1FourierTransform` on `Lp ℂ 1 m` classes. -/
theorem l1FourierTransform_Lp_smul (m : Measure G) (c : ℂ) (u : Lp ℂ 1 m)
    (γ : PontryaginDual G) :
    l1FourierTransform m (c • u : Lp ℂ 1 m) γ = c * l1FourierTransform m u γ := by
  rw [l1FourierTransform_congr_ae (Lp.coeFn_smul c u) γ, l1FourierTransform_def,
    l1FourierTransform_def, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only [Pi.smul_apply, smul_eq_mul]
  ring

/-- Subtraction of `l1FourierTransform` on `Lp ℂ 1 m` classes. -/
theorem l1FourierTransform_Lp_sub [BorelSpace G] (m : Measure G) (u v : Lp ℂ 1 m)
    (γ : PontryaginDual G) :
    l1FourierTransform m (u - v : Lp ℂ 1 m) γ =
      l1FourierTransform m u γ - l1FourierTransform m v γ := by
  rw [l1FourierTransform_congr_ae (Lp.coeFn_sub u v) γ, l1FourierTransform_def,
    l1FourierTransform_def, l1FourierTransform_def,
    ← integral_sub (integrable_mul_star_char (L1.integrable_coeFn u) γ)
      (integrable_mul_star_char (L1.integrable_coeFn v) γ)]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only [Pi.sub_apply]
  ring

end TranslationEstimates

section GroupTranslationEstimates

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G]

/-- Applying `l1FourierTransform` to `MeasureTheory.Lp.leftTranslation m 1 ℂ y⁻¹ u` multiplies the
Fourier transform by `(γ y : ℂ)`. -/
theorem l1FourierTransform_leftTranslation_inv (m : Measure G) [m.IsMulLeftInvariant]
    (u : Lp ℂ 1 m) (y : G) (γ : PontryaginDual G) :
    l1FourierTransform m (MeasureTheory.Lp.leftTranslation m 1 ℂ y⁻¹ u) γ =
      (γ y : ℂ) * l1FourierTransform m u γ := by
  have hae : MeasureTheory.Lp.leftTranslation m 1 ℂ y⁻¹ u =ᵐ[m] fun x ↦ u (y * x) := by
    filter_upwards [MeasureTheory.Lp.coeFn_leftTranslation (𝕜 := ℂ) y⁻¹ u] with x hx
    simpa only [inv_inv] using hx
  rw [l1FourierTransform_congr_ae hae γ, l1FourierTransform_mul_left m u y γ]

/-- Applying `l1FourierTransform` to `MeasureTheory.Lp.leftTranslation m 1 ℂ y u` multiplies the
Fourier transform by `star (γ y : ℂ)`. -/
theorem l1FourierTransform_leftTranslation (m : Measure G) [m.IsMulLeftInvariant]
    (u : Lp ℂ 1 m) (y : G) (γ : PontryaginDual G) :
    l1FourierTransform m (MeasureTheory.Lp.leftTranslation m 1 ℂ y u) γ =
      star (γ y : ℂ) * l1FourierTransform m u γ := by
  have h := l1FourierTransform_leftTranslation_inv m u y⁻¹ γ
  rw [inv_inv, map_inv, Circle.coe_inv_eq_conj, ← RCLike.star_def] at h
  exact h

/-- Quantitative character-difference bound controlled by the $L^1$ norm of translated classes:
`‖(γ y : ℂ) - (γ x₀ : ℂ)‖ * ‖l1FourierTransform m u γ‖` is at most
`‖leftTranslation m 1 ℂ y⁻¹ u - leftTranslation m 1 ℂ x₀⁻¹ u‖`. -/
theorem norm_sub_char_mul_l1FourierTransform_le (m : Measure G) [m.IsMulLeftInvariant]
    (u : Lp ℂ 1 m) (x₀ y : G) (γ : PontryaginDual G) :
    ‖(γ y : ℂ) - (γ x₀ : ℂ)‖ * ‖l1FourierTransform m u γ‖ ≤
      ‖MeasureTheory.Lp.leftTranslation m 1 ℂ y⁻¹ u -
        MeasureTheory.Lp.leftTranslation m 1 ℂ x₀⁻¹ u‖ := by
  let u₁ : Lp ℂ 1 m := MeasureTheory.Lp.leftTranslation m 1 ℂ y⁻¹ u
  let u₂ : Lp ℂ 1 m := MeasureTheory.Lp.leftTranslation m 1 ℂ x₀⁻¹ u
  calc
    ‖(γ y : ℂ) - (γ x₀ : ℂ)‖ * ‖l1FourierTransform m u γ‖
        = ‖((γ y : ℂ) - (γ x₀ : ℂ)) * l1FourierTransform m u γ‖ := (norm_mul _ _).symm
    _ = ‖l1FourierTransform m (u₁ - u₂ : Lp ℂ 1 m) γ‖ := by
        rw [l1FourierTransform_Lp_sub m u₁ u₂ γ,
          l1FourierTransform_leftTranslation_inv m u y γ,
          l1FourierTransform_leftTranslation_inv m u x₀ γ, sub_mul]
    _ ≤ ‖u₁ - u₂‖ := norm_l1FourierTransform_Lp_le m (u₁ - u₂) γ

end GroupTranslationEstimates

section RiemannLebesgue

/-- A closed equicontinuous subset of `PontryaginDual G` is compact in the compact-open topology,
proved via the product-topology closure in `G → Circle`. -/
private theorem isCompact_of_equicontinuous_closed {G : Type*} [Monoid G] [TopologicalSpace G]
    {S : Set (PontryaginDual G)} (hS_closed : IsClosed S)
    (hequi : ∀ (x₀ : G) {η : ℝ}, 0 < η → ∃ U : Set G, IsOpen U ∧ x₀ ∈ U ∧
      ∀ γ ∈ S, ∀ y ∈ U, ‖(γ y : ℂ) - (γ x₀ : ℂ)‖ ≤ η) :
    IsCompact S := by
  classical
  let e : PontryaginDual G → (G → Circle) := fun γ x ↦ γ x
  let C : Set (G → Circle) := closure (e '' S)
  have hC_compact : IsCompact C := isClosed_closure.isCompact
  have hC_one : ∀ φ ∈ C, φ 1 = 1 := by
    refine closure_minimal ?_ (isClosed_eq (continuous_apply 1) continuous_const)
    rintro _ ⟨γ, -, rfl⟩
    exact _root_.map_one γ
  have hC_mul : ∀ φ ∈ C, ∀ x y : G, φ (x * y) = φ x * φ y := by
    intro φ hφ x y
    refine closure_minimal ?_
      (isClosed_eq (continuous_apply (x * y)) ((continuous_apply x).mul (continuous_apply y))) hφ
    rintro _ ⟨γ, -, rfl⟩
    exact _root_.map_mul γ x y
  have hC_equi : ∀ (x₀ : G) {η : ℝ}, 0 < η → ∃ U : Set G, IsOpen U ∧ x₀ ∈ U ∧
      ∀ φ ∈ C, ∀ y ∈ U, ‖(φ y : ℂ) - (φ x₀ : ℂ)‖ ≤ η := by
    intro x₀ η hη
    obtain ⟨U, hU_open, hx₀U, hU_bound⟩ := hequi x₀ hη
    refine ⟨U, hU_open, hx₀U, fun φ hφ y hyU ↦ ?_⟩
    refine closure_minimal ?_
      (isClosed_le (((continuous_subtype_val.comp (continuous_apply y)).sub
        (continuous_subtype_val.comp (continuous_apply x₀))).norm) continuous_const) hφ
    rintro _ ⟨γ, hγS, rfl⟩
    exact hU_bound γ hγS y hyU
  have hC_cont : ∀ φ ∈ C, Continuous φ := by
    intro φ hφ
    rw [continuous_iff_continuousAt]
    intro x₀
    rw [ContinuousAt, Metric.tendsto_nhds]
    intro δ hδ
    obtain ⟨U, hU_open, hx₀U, hU⟩ := hC_equi x₀ (half_pos hδ)
    refine Filter.mem_of_superset (hU_open.mem_nhds hx₀U) fun y hyU ↦ ?_
    change dist (φ y : ℂ) (φ x₀ : ℂ) < δ
    rw [dist_eq_norm]
    exact (hU φ hφ y hyU).trans_lt (half_lt_self hδ)
  let liftC : C → PontryaginDual G := fun φ ↦
    { toFun := φ.1
      map_one' := hC_one φ.1 φ.2
      map_mul' := hC_mul φ.1 φ.2
      continuous_toFun := hC_cont φ.1 φ.2 }
  have hlift_apply : ∀ (φ : C) (x : G), liftC φ x = φ.1 x := fun _ _ ↦ rfl
  have hlift_cont : Continuous liftC := by
    rw [continuous_def]
    intro W hW
    rw [isOpen_iff_mem_nhds]
    intro φ₀ hφ₀W
    obtain ⟨L, δ, hL, hδ, hball⟩ := exists_compactBall_subset_of_isOpen hW hφ₀W
    have hδ4 : 0 < δ / 4 := by positivity
    have hcover : ∀ z ∈ L, ∃ U : Set G, IsOpen U ∧ z ∈ U ∧
        ∀ φ ∈ C, ∀ x ∈ U, ‖(φ x : ℂ) - (φ z : ℂ)‖ ≤ δ / 4 :=
      fun z _ ↦ hC_equi z hδ4
    choose U hU_open hzU hU_est using hcover
    obtain ⟨t, htL, ht_fin, ht_cov⟩ := hL.elim_finite_subcover_image
      (c := fun z ↦ if hz : z ∈ L then U z hz else ∅)
      (fun z hz ↦ by simpa [hz] using hU_open z hz)
      (fun z hz ↦ Set.mem_iUnion₂.mpr ⟨z, hz, by simpa [hz] using hzU z hz⟩)
    let O : Set (G → Circle) :=
      ⋂ z ∈ t, {ψ : G → Circle | ‖(ψ z : ℂ) - (φ₀.1 z : ℂ)‖ < δ / 4}
    have hO_open : IsOpen O := ht_fin.isOpen_biInter fun z _ ↦
      isOpen_lt (((continuous_subtype_val.comp (continuous_apply z)).sub continuous_const).norm)
        continuous_const
    have hφ₀O : φ₀.1 ∈ O := Set.mem_iInter₂.mpr fun z _ ↦ by simpa using hδ4
    refine Filter.mem_of_superset ((hO_open.preimage continuous_subtype_val).mem_nhds hφ₀O) ?_
    intro φ hφO
    apply hball
    rw [mem_compactBall_iff]
    intro x hxL
    rw [hlift_apply, hlift_apply]
    obtain ⟨z, hzt, hxU⟩ := Set.mem_iUnion₂.mp (ht_cov hxL)
    have hzL : z ∈ L := htL hzt
    simp only [hzL, ↓reduceDIte] at hxU
    have h1 : ‖(φ.1 x : ℂ) - (φ.1 z : ℂ)‖ ≤ δ / 4 := hU_est z hzL φ.1 φ.2 x hxU
    have h2 : ‖(φ.1 z : ℂ) - (φ₀.1 z : ℂ)‖ < δ / 4 := Set.mem_iInter₂.mp hφO z hzt
    have h3 : ‖(φ₀.1 z : ℂ) - (φ₀.1 x : ℂ)‖ ≤ δ / 4 := by
      rw [norm_sub_rev]
      exact hU_est z hzL φ₀.1 φ₀.2 x hxU
    have hsplit : (φ.1 x : ℂ) - (φ₀.1 x : ℂ) =
        ((φ.1 x : ℂ) - (φ.1 z : ℂ)) + ((φ.1 z : ℂ) - (φ₀.1 z : ℂ)) +
          ((φ₀.1 z : ℂ) - (φ₀.1 x : ℂ)) := by ring
    rw [hsplit]
    have htri := (norm_add_le ((φ.1 x : ℂ) - (φ.1 z : ℂ) + ((φ.1 z : ℂ) - (φ₀.1 z : ℂ)))
      ((φ₀.1 z : ℂ) - (φ₀.1 x : ℂ))).trans
      (add_le_add (norm_add_le ((φ.1 x : ℂ) - (φ.1 z : ℂ)) ((φ.1 z : ℂ) - (φ₀.1 z : ℂ))) le_rfl)
    linarith
  have hC_cs : CompactSpace C := isCompact_iff_compactSpace.mp hC_compact
  refine (isCompact_range hlift_cont).of_isClosed_subset hS_closed fun γ hγS ↦ ?_
  refine ⟨⟨e γ, subset_closure ⟨γ, hγS, rfl⟩⟩, ?_⟩
  ext x
  rfl

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]

/-- **Compactness of Fourier Superlevel Sets**: on a locally compact Hausdorff abelian group `G`
with regular Haar measure `m`, for every integrable `f : G → ℂ` and `ε > 0`, the superlevel set
`{γ : PontryaginDual G | ε ≤ ‖l1FourierTransform m f γ‖}` is compact in `PontryaginDual G`. -/
theorem isCompact_setOf_le_norm_l1FourierTransform (m : Measure G) [m.IsHaarMeasure] [m.Regular]
    {f : G → ℂ} (hf : Integrable f m) {ε : ℝ} (hε : 0 < ε) :
    IsCompact {γ : PontryaginDual G | ε ≤ ‖l1FourierTransform m f γ‖} := by
  have hclosed : IsClosed {γ : PontryaginDual G | ε ≤ ‖l1FourierTransform m f γ‖} :=
    isClosed_le continuous_const (continuous_l1FourierTransform hf).norm
  refine isCompact_of_equicontinuous_closed hclosed fun x₀ {η} hη ↦ ?_
  let u : Lp ℂ 1 m := hf.toL1 f
  have horbit : Continuous (fun y : G ↦ MeasureTheory.Lp.leftTranslation m 1 ℂ y⁻¹ u) :=
    (MeasureTheory.Lp.continuous_leftTranslation_apply ENNReal.one_ne_top u).comp continuous_inv
  have hnear : ∀ᶠ y in 𝓝 x₀,
      ‖MeasureTheory.Lp.leftTranslation m 1 ℂ y⁻¹ u -
        MeasureTheory.Lp.leftTranslation m 1 ℂ x₀⁻¹ u‖ < ε * η :=
    ((horbit.sub continuous_const).norm.continuousAt).eventually
      (isOpen_Iio.mem_nhds (by simpa using mul_pos hε hη))
  obtain ⟨U, hU_sub, hU_open, hx₀U⟩ := mem_nhds_iff.mp hnear
  refine ⟨U, hU_open, hx₀U, fun γ hγ y hyU ↦ ?_⟩
  have huγ : l1FourierTransform m u γ = l1FourierTransform m f γ :=
    l1FourierTransform_congr_ae hf.coeFn_toL1 γ
  have hprod : ε * ‖(γ y : ℂ) - (γ x₀ : ℂ)‖ ≤ ε * η := calc
    ε * ‖(γ y : ℂ) - (γ x₀ : ℂ)‖
        ≤ ‖l1FourierTransform m u γ‖ * ‖(γ y : ℂ) - (γ x₀ : ℂ)‖ := by
          rw [huγ]; exact mul_le_mul_of_nonneg_right hγ (norm_nonneg _)
    _ = ‖(γ y : ℂ) - (γ x₀ : ℂ)‖ * ‖l1FourierTransform m u γ‖ := mul_comm _ _
    _ ≤ ‖MeasureTheory.Lp.leftTranslation m 1 ℂ y⁻¹ u -
          MeasureTheory.Lp.leftTranslation m 1 ℂ x₀⁻¹ u‖ :=
        norm_sub_char_mul_l1FourierTransform_le m u x₀ y γ
    _ ≤ ε * η := (hU_sub hyU).le
  exact le_of_mul_le_mul_left hprod hε

/-- **General Locally Compact Abelian Riemann–Lebesgue Theorem**: on a locally compact Hausdorff
abelian group `G` equipped with a regular Haar measure `m`, the $L^1$ Fourier transform of every
`m`-integrable function `f : G → ℂ` vanishes at infinity on `PontryaginDual G`. -/
theorem l1FourierTransform_tendsto_cocompact (m : Measure G) [m.IsHaarMeasure] [m.Regular]
    {f : G → ℂ} (hf : Integrable f m) :
    Tendsto (l1FourierTransform m f) (cocompact (PontryaginDual G)) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hK := isCompact_setOf_le_norm_l1FourierTransform m hf hε
  refine Filter.mem_of_superset hK.compl_mem_cocompact fun γ hγ ↦ ?_
  change dist (l1FourierTransform m f γ) 0 < ε
  rw [dist_zero_right]
  exact lt_of_not_ge hγ

/-- The $L^1$ Fourier transform of an equivalence class `f : Lp ℂ 1 m`, bundled as a continuous
function vanishing at infinity in `C₀(PontryaginDual G, ℂ)`. -/
def l1FourierZeroAtInfty (m : Measure G) [m.IsHaarMeasure] [m.Regular] (f : Lp ℂ 1 m) :
    C₀(PontryaginDual G, ℂ) where
  toFun := l1FourierTransform m f
  continuous_toFun := continuous_l1FourierTransform (L1.integrable_coeFn f)
  zero_at_infty' := l1FourierTransform_tendsto_cocompact m (L1.integrable_coeFn f)

/-- Definitional unfolding of `l1FourierZeroAtInfty`. -/
theorem l1FourierZeroAtInfty_def (m : Measure G) [m.IsHaarMeasure] [m.Regular] (f : Lp ℂ 1 m)
    (γ : PontryaginDual G) :
    l1FourierZeroAtInfty m f γ = l1FourierTransform m f γ := rfl

/-- Pointwise evaluation of `l1FourierZeroAtInfty`. -/
@[simp, grind =]
theorem l1FourierZeroAtInfty_apply (m : Measure G) [m.IsHaarMeasure] [m.Regular] (f : Lp ℂ 1 m)
    (γ : PontryaginDual G) :
    l1FourierZeroAtInfty m f γ = l1FourierTransform m f γ := rfl

/-- Evaluation of `l1FourierZeroAtInfty` on `hf.toL1 f` agrees with `l1FourierTransform m f`. -/
@[grind =]
theorem l1FourierZeroAtInfty_toL1 (m : Measure G) [m.IsHaarMeasure] [m.Regular] {f : G → ℂ}
    (hf : Integrable f m) (γ : PontryaginDual G) :
    l1FourierZeroAtInfty m (hf.toL1 f) γ = l1FourierTransform m f γ :=
  l1FourierTransform_congr_ae hf.coeFn_toL1 γ

/-- `l1FourierZeroAtInfty` sends `0` to `0`. -/
@[simp] theorem l1FourierZeroAtInfty_zero (m : Measure G) [m.IsHaarMeasure] [m.Regular] :
    l1FourierZeroAtInfty m 0 = 0 := by
  ext γ
  rw [l1FourierZeroAtInfty_apply, zero_apply,
    l1FourierTransform_congr_ae (Lp.coeFn_zero ℂ 1 m) γ, l1FourierTransform_zero]

/-- `l1FourierZeroAtInfty` preserves addition. -/
@[simp] theorem l1FourierZeroAtInfty_add (m : Measure G) [m.IsHaarMeasure] [m.Regular]
    (f g : Lp ℂ 1 m) :
    l1FourierZeroAtInfty m (f + g) = l1FourierZeroAtInfty m f + l1FourierZeroAtInfty m g := by
  ext γ; exact l1FourierTransform_Lp_add m f g γ

/-- `l1FourierZeroAtInfty` commutes with complex scalar multiplication. -/
@[simp] theorem l1FourierZeroAtInfty_smul (m : Measure G) [m.IsHaarMeasure] [m.Regular]
    (c : ℂ) (f : Lp ℂ 1 m) :
    l1FourierZeroAtInfty m (c • f) = c • l1FourierZeroAtInfty m f := by
  ext γ; exact l1FourierTransform_Lp_smul m c f γ

/-- `l1FourierZeroAtInfty` preserves subtraction. -/
@[simp] theorem l1FourierZeroAtInfty_sub (m : Measure G) [m.IsHaarMeasure] [m.Regular]
    (f g : Lp ℂ 1 m) :
    l1FourierZeroAtInfty m (f - g) = l1FourierZeroAtInfty m f - l1FourierZeroAtInfty m g := by
  ext γ; exact l1FourierTransform_Lp_sub m f g γ

/-- `l1FourierZeroAtInfty` preserves negation. -/
@[simp] theorem l1FourierZeroAtInfty_neg (m : Measure G) [m.IsHaarMeasure] [m.Regular]
    (f : Lp ℂ 1 m) :
    l1FourierZeroAtInfty m (-f) = -l1FourierZeroAtInfty m f := by
  simpa only [zero_sub, l1FourierZeroAtInfty_zero] using l1FourierZeroAtInfty_sub m 0 f

/-- Supremum-norm contractivity of the $L^1$ Fourier transform into `C₀(PontryaginDual G, ℂ)`. -/
theorem norm_l1FourierZeroAtInfty_le (m : Measure G) [m.IsHaarMeasure] [m.Regular]
    (f : Lp ℂ 1 m) : ‖l1FourierZeroAtInfty m f‖ ≤ ‖f‖ :=
  (ZeroAtInftyContinuousMap.norm_le (norm_nonneg f)).mpr (norm_l1FourierTransform_Lp_le m f)

/-- The $L^1$ Fourier transform on a locally compact Hausdorff abelian group `G` bundled as a
continuous complex linear map `Lp ℂ 1 m →L[ℂ] C₀(PontryaginDual G, ℂ)`. -/
def l1FourierCLM (m : Measure G) [m.IsHaarMeasure] [m.Regular] :
    Lp ℂ 1 m →L[ℂ] C₀(PontryaginDual G, ℂ) :=
  LinearMap.mkContinuous
    { toFun := l1FourierZeroAtInfty m
      map_add' := l1FourierZeroAtInfty_add m
      map_smul' := l1FourierZeroAtInfty_smul m }
    1 fun f ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [one_mul]
      exact norm_l1FourierZeroAtInfty_le m f

/-- Definitional unfolding of `l1FourierCLM`. -/
theorem l1FourierCLM_def (m : Measure G) [m.IsHaarMeasure] [m.Regular] (f : Lp ℂ 1 m) :
    l1FourierCLM m f = l1FourierZeroAtInfty m f := rfl

/-- Evaluation of `l1FourierCLM` produces `l1FourierZeroAtInfty`. -/
@[simp, grind =]
theorem l1FourierCLM_apply (m : Measure G) [m.IsHaarMeasure] [m.Regular] (f : Lp ℂ 1 m) :
    l1FourierCLM m f = l1FourierZeroAtInfty m f := rfl

/-- The operator norm of `l1FourierCLM m` is at most `1`. -/
theorem opNorm_l1FourierCLM_le (m : Measure G) [m.IsHaarMeasure] [m.Regular] :
    ‖l1FourierCLM m‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

end RiemannLebesgue

end PontryaginDual

/-! ### Part 2: The group convolution Banach `⋆`-algebra `MeasureTheory.L1GroupAlgebra G m` -/

namespace MeasureTheory

/-- Hausdorffness transfers definitionally to `Multiplicative α`. -/
instance instT2SpaceMultiplicative {α : Type*} [TopologicalSpace α] [h : T2Space α] :
    T2Space (Multiplicative α) := h

/-- Counting measure on a discrete additive group is an additive Haar measure. -/
instance Measure.count_isAddHaarMeasure {X : Type*} [MeasurableSpace X] [TopologicalSpace X]
    [DiscreteTopology X] [MeasurableSingletonClass X] [AddGroup X] [MeasurableAdd X] :
    (Measure.count : Measure X).IsAddHaarMeasure where

/-- View a measure `μ` on `α` as a measure on the multiplicative type tag `Multiplicative α`. -/
def Measure.toMultiplicative {α : Type*} [MeasurableSpace α] (μ : Measure α) :
    Measure (Multiplicative α) := μ

/-- An additive Haar measure on `α` gives a multiplicative Haar measure `μ.toMultiplicative`. -/
instance Measure.instIsHaarMeasureToMultiplicative {α : Type*} [TopologicalSpace α] [AddGroup α]
    [MeasurableSpace α] (μ : Measure α) [μ.IsAddHaarMeasure] :
    μ.toMultiplicative.IsHaarMeasure :=
  TauCeti.instIsHaarMeasureMultiplicative μ

/-- Regularity of `μ` transfers to `μ.toMultiplicative`. -/
instance Measure.instRegularToMultiplicative {α : Type*} [TopologicalSpace α]
    [MeasurableSpace α] (μ : Measure α) [h : μ.Regular] :
    μ.toMultiplicative.Regular := h

/-- The complex $L^1(G, m)$ group convolution algebra carrier, wrapping `Lp ℂ 1 m` via `ofLp` and
`toLp` so that multiplication is group convolution rather than pointwise multiplication. -/
@[ext]
structure L1GroupAlgebra (G : Type*) [MeasurableSpace G] (m : Measure G) where
  /-- Construct an element of `L1GroupAlgebra G m` from an element of `Lp ℂ 1 m`. -/
  ofLp ::
  /-- The underlying equivalence class in `Lp ℂ 1 m`. -/
  toLp : Lp ℂ 1 m

/-- The complex $L^1(A, \mu)$ group convolution algebra on an additive group `A`, realized via the
multiplicative type tag `Multiplicative A` and `μ.toMultiplicative`. -/
abbrev AddL1GroupAlgebra (A : Type*) [MeasurableSpace A] (μ : Measure A) :=
  L1GroupAlgebra (Multiplicative A) μ.toMultiplicative

namespace L1GroupAlgebra

section BanachSpace

variable {G : Type*} [MeasurableSpace G] {m : Measure G}

@[simp] theorem toLp_ofLp (h : Lp ℂ 1 m) : (ofLp h : L1GroupAlgebra G m).toLp = h := rfl

@[simp] theorem ofLp_toLp (f : L1GroupAlgebra G m) : ofLp f.toLp = f := rfl

/-- `toLp` is injective on `L1GroupAlgebra G m`. -/
theorem toLp_injective : Function.Injective (toLp : L1GroupAlgebra G m → Lp ℂ 1 m) :=
  fun _ _ ↦ L1GroupAlgebra.ext

/-- Equivalence between `L1GroupAlgebra G m` and `Lp ℂ 1 m`. -/
def equiv (m : Measure G) : L1GroupAlgebra G m ≃ Lp ℂ 1 m :=
  ⟨toLp, ofLp, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Additive commutative group structure on `L1GroupAlgebra G m`. -/
instance instAddCommGroup : AddCommGroup (L1GroupAlgebra G m) := (equiv m).addCommGroup

/-- Additive equivalence between `L1GroupAlgebra G m` and `Lp ℂ 1 m`. -/
def addEquiv (m : Measure G) : L1GroupAlgebra G m ≃+ Lp ℂ 1 m :=
  { equiv m with map_add' _ _ := rfl }

/-- Complex module structure on `L1GroupAlgebra G m`. -/
instance instModule : Module ℂ (L1GroupAlgebra G m) := (addEquiv m).module ℂ

@[simp] theorem toLp_zero : (0 : L1GroupAlgebra G m).toLp = 0 := rfl

@[simp] theorem ofLp_zero : (ofLp 0 : L1GroupAlgebra G m) = 0 := rfl

@[simp] theorem toLp_add (f g : L1GroupAlgebra G m) : (f + g).toLp = f.toLp + g.toLp := rfl

@[simp] theorem ofLp_add (u v : Lp ℂ 1 m) :
    (ofLp (u + v) : L1GroupAlgebra G m) = ofLp u + ofLp v := rfl

@[simp] theorem toLp_neg (f : L1GroupAlgebra G m) : (-f).toLp = -f.toLp := rfl

@[simp] theorem ofLp_neg (u : Lp ℂ 1 m) : (ofLp (-u) : L1GroupAlgebra G m) = -ofLp u := rfl

@[simp] theorem toLp_sub (f g : L1GroupAlgebra G m) : (f - g).toLp = f.toLp - g.toLp := rfl

@[simp] theorem ofLp_sub (u v : Lp ℂ 1 m) :
    (ofLp (u - v) : L1GroupAlgebra G m) = ofLp u - ofLp v := rfl

@[simp] theorem toLp_smul (c : ℂ) (f : L1GroupAlgebra G m) : (c • f).toLp = c • f.toLp := rfl

@[simp] theorem ofLp_smul (c : ℂ) (u : Lp ℂ 1 m) :
    (ofLp (c • u) : L1GroupAlgebra G m) = c • ofLp u := rfl

/-- Complex linear equivalence between `L1GroupAlgebra G m` and `Lp ℂ 1 m`. -/
def linearEquiv (m : Measure G) : L1GroupAlgebra G m ≃ₗ[ℂ] Lp ℂ 1 m :=
  { addEquiv m with map_smul' _ _ := rfl }

/-- Normed additive commutative group structure on `L1GroupAlgebra G m` induced by `Lp ℂ 1 m`. -/
instance instNormedAddCommGroup : NormedAddCommGroup (L1GroupAlgebra G m) :=
  NormedAddCommGroup.induced _ _ (linearEquiv m) (linearEquiv m).injective

/-- Normed complex vector space structure on `L1GroupAlgebra G m`. -/
instance instNormedSpace : NormedSpace ℂ (L1GroupAlgebra G m) :=
  NormedSpace.induced ℂ _ _ (linearEquiv m)

/-- Definitional unfolding of the norm on `L1GroupAlgebra G m`. -/
theorem norm_def (f : L1GroupAlgebra G m) : ‖f‖ = ‖f.toLp‖ := rfl

@[simp, grind =] theorem norm_toLp (f : L1GroupAlgebra G m) : ‖f.toLp‖ = ‖f‖ := rfl

@[simp, grind =] theorem norm_ofLp (u : Lp ℂ 1 m) : ‖(ofLp u : L1GroupAlgebra G m)‖ = ‖u‖ := rfl

variable (m) in
/-- Complex linear isometric equivalence between `L1GroupAlgebra G m` and `Lp ℂ 1 m`. -/
def linearIsometryEquiv : L1GroupAlgebra G m ≃ₗᵢ[ℂ] Lp ℂ 1 m :=
  { linearEquiv m with norm_map' := norm_toLp }

@[simp] theorem linearIsometryEquiv_apply (f : L1GroupAlgebra G m) :
    linearIsometryEquiv m f = f.toLp := rfl

@[simp] theorem linearIsometryEquiv_symm_apply (u : Lp ℂ 1 m) :
    (linearIsometryEquiv m).symm u = ofLp u := rfl

/-- Completeness of `L1GroupAlgebra G m`, transferred isometrically from `Lp ℂ 1 m`. -/
instance instCompleteSpace : CompleteSpace (L1GroupAlgebra G m) :=
  (linearIsometryEquiv m).toIsometryEquiv.completeSpace_iff.2 inferInstance

/-- Construct an element of `L1GroupAlgebra G m` from an integrable function `f : G → ℂ`. -/
def ofIntegrable {f : G → ℂ} (hf : Integrable f m) : L1GroupAlgebra G m :=
  ofLp (hf.toL1 f)

/-- Definitional unfolding of `ofIntegrable`. -/
theorem ofIntegrable_def {f : G → ℂ} (hf : Integrable f m) :
    ofIntegrable hf = ofLp (hf.toL1 f) := rfl

@[simp, grind =] theorem toLp_ofIntegrable {f : G → ℂ} (hf : Integrable f m) :
    (ofIntegrable hf).toLp = hf.toL1 f := rfl

/-- Almost-everywhere representative of `(ofIntegrable hf).toLp`. -/
theorem coeFn_toLp_ofIntegrable {f : G → ℂ} (hf : Integrable f m) :
    ((ofIntegrable hf).toLp : G → ℂ) =ᵐ[m] f :=
  hf.coeFn_toL1

/-- The norm of `ofIntegrable hf` is `∫ x, ‖f x‖ ∂m`. -/
theorem norm_ofIntegrable {f : G → ℂ} (hf : Integrable f m) :
    ‖ofIntegrable hf‖ = ∫ x, ‖f x‖ ∂m := by
  rw [norm_def, toLp_ofIntegrable, L1.norm_eq_integral_norm]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toL1] with x hx
  rw [hx]

/-- Construct an element of `AddL1GroupAlgebra A μ` from an integrable function `f : A → ℂ` on an
additive group `A`. -/
def ofAddIntegrable {A : Type*} [MeasurableSpace A] {μ : Measure A} {f : A → ℂ}
    (hf : Integrable f μ) : AddL1GroupAlgebra A μ :=
  ofIntegrable (G := Multiplicative A) (m := μ.toMultiplicative)
    (f := fun x ↦ f (Multiplicative.toAdd x)) hf

/-- Definitional unfolding of `ofAddIntegrable`. -/
theorem ofAddIntegrable_def {A : Type*} [MeasurableSpace A] {μ : Measure A} {f : A → ℂ}
    (hf : Integrable f μ) :
    ofAddIntegrable hf =
      ofIntegrable (G := Multiplicative A) (m := μ.toMultiplicative)
        (f := fun x ↦ f (Multiplicative.toAdd x)) hf := rfl

/-- Almost-everywhere representative of `(ofAddIntegrable hf).toLp`. -/
theorem coeFn_toLp_ofAddIntegrable {A : Type*} [MeasurableSpace A] {μ : Measure A} {f : A → ℂ}
    (hf : Integrable f μ) :
    (((ofAddIntegrable hf).toLp : Lp ℂ 1 μ.toMultiplicative) : Multiplicative A → ℂ) =ᵐ[μ]
      fun x ↦ f (Multiplicative.toAdd x) :=
  hf.coeFn_toL1

/-- The norm of `ofAddIntegrable hf` is `∫ a, ‖f a‖ ∂μ`. -/
theorem norm_ofAddIntegrable {A : Type*} [MeasurableSpace A] {μ : Measure A} {f : A → ℂ}
    (hf : Integrable f μ) :
    ‖ofAddIntegrable hf‖ = ∫ a, ‖f a‖ ∂μ :=
  norm_ofIntegrable (G := Multiplicative A) (m := μ.toMultiplicative)
    (f := fun x ↦ f (Multiplicative.toAdd x)) hf

end BanachSpace

section ConvolutionRing

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {m : Measure G} [m.IsHaarMeasure] [m.Regular]

/-- Group convolution multiplication on `L1GroupAlgebra G m` via
`MeasureTheory.Lp.convolutionL m 1 ENNReal.one_ne_top`. -/
instance instMul : Mul (L1GroupAlgebra G m) where
  mul f g := ofLp (MeasureTheory.Lp.convolutionL m 1 ENNReal.one_ne_top f.toLp g.toLp)

/-- Definitional unfolding of convolution multiplication in `L1GroupAlgebra G m`. -/
theorem mul_def (f g : L1GroupAlgebra G m) :
    f * g = ofLp (MeasureTheory.Lp.convolutionL m 1 ENNReal.one_ne_top f.toLp g.toLp) := rfl

@[simp, grind =] theorem toLp_mul (f g : L1GroupAlgebra G m) :
    (f * g).toLp = MeasureTheory.Lp.convolutionL m 1 ENNReal.one_ne_top f.toLp g.toLp := rfl

@[simp] theorem ofLp_convolutionL (u v : Lp ℂ 1 m) :
    (ofLp (MeasureTheory.Lp.convolutionL m 1 ENNReal.one_ne_top u v) : L1GroupAlgebra G m) =
      ofLp u * ofLp v := rfl

/-- Young's submultiplicativity inequality `‖f * g‖ ≤ ‖f‖ * ‖g‖` on `L1GroupAlgebra G m`. -/
theorem norm_mul_le (f g : L1GroupAlgebra G m) : ‖f * g‖ ≤ ‖f‖ * ‖g‖ :=
  MeasureTheory.Lp.norm_convolutionL_apply_le f.toLp g.toLp

/-- Non-unital ring structure on `L1GroupAlgebra G m` under group convolution. -/
instance instNonUnitalRing : NonUnitalRing (L1GroupAlgebra G m) :=
  { instAddCommGroup, instMul with
    left_distrib := fun f g h ↦ L1GroupAlgebra.ext <| by simp [map_add]
    right_distrib := fun f g h ↦ L1GroupAlgebra.ext <| by simp
    zero_mul := fun f ↦ L1GroupAlgebra.ext <| by simp
    mul_zero := fun f ↦ L1GroupAlgebra.ext <| by simp
    mul_assoc := fun f g h ↦ L1GroupAlgebra.ext <|
      MeasureTheory.Lp.convolutionL_assoc f.toLp g.toLp h.toLp }

/-- Non-unital normed ring structure on `L1GroupAlgebra G m`. -/
instance instNonUnitalNormedRing : NonUnitalNormedRing (L1GroupAlgebra G m) :=
  { instNonUnitalRing, instNormedAddCommGroup with
    norm_mul_le := norm_mul_le }

/-- Scalar tower compatibility `c • (f * g) = (c • f) * g` on `L1GroupAlgebra G m`. -/
instance instIsScalarTower : IsScalarTower ℂ (L1GroupAlgebra G m) (L1GroupAlgebra G m) where
  smul_assoc c f g := L1GroupAlgebra.ext <| by
    change ((c • f) * g).toLp = (c • (f * g)).toLp
    simp only [toLp_mul, toLp_smul, map_smul, FunLike.coe_smul, Pi.smul_apply]

/-- Right scalar commutativity `c • (f * g) = f * (c • g)` on `L1GroupAlgebra G m`. -/
instance instSMulCommClass : SMulCommClass ℂ (L1GroupAlgebra G m) (L1GroupAlgebra G m) where
  smul_comm c f g := L1GroupAlgebra.ext <| by
    change (c • (f * g)).toLp = (f * (c • g)).toLp
    simp only [toLp_mul, toLp_smul, map_smul]

end ConvolutionRing

section StarSpace

variable {G : Type*} [InvolutiveInv G] [MeasurableSpace G] [MeasurableInv G]
  {m : Measure G} [m.IsInvInvariant]

private theorem invLp_star_comm (u : Lp ℂ 1 m) :
    TauCeti.invLpₗᵢ ℂ (star u) = star (TauCeti.invLpₗᵢ ℂ u) := by
  refine Lp.ext ?_
  filter_upwards [TauCeti.coeFn_invLpₗᵢ (𝕜 := ℂ) (star u),
    (Measure.measurePreserving_inv m).quasiMeasurePreserving.ae (Lp.coeFn_star u),
    Lp.coeFn_star (TauCeti.invLpₗᵢ ℂ u),
    TauCeti.coeFn_invLpₗᵢ (𝕜 := ℂ) u] with x h1 h2 h3 h4
  rw [h1, h2, h3, Pi.star_apply, Pi.star_apply, h4]

/-- The Banach `⋆`-algebra involution on `L1GroupAlgebra G m`, sending `f` to the equivalence class
represented a.e. by `x ↦ star (f x⁻¹)`. -/
instance instStar : Star (L1GroupAlgebra G m) where
  star f := ofLp (star (TauCeti.invLpₗᵢ ℂ f.toLp))

/-- Definitional unfolding of `star` on `L1GroupAlgebra G m`. -/
theorem star_def (f : L1GroupAlgebra G m) :
    star f = ofLp (star (TauCeti.invLpₗᵢ ℂ f.toLp)) := rfl

@[simp, grind =] theorem toLp_star (f : L1GroupAlgebra G m) :
    (star f).toLp = star (TauCeti.invLpₗᵢ ℂ f.toLp) := rfl

/-- Almost-everywhere formula `(star f).toLp x = star (f.toLp x⁻¹)` for the involution on
`L1GroupAlgebra G m`. -/
theorem coeFn_toLp_star (f : L1GroupAlgebra G m) :
    ((star f).toLp : G → ℂ) =ᵐ[m] fun x ↦ star (f.toLp x⁻¹) := by
  filter_upwards [Lp.coeFn_star (TauCeti.invLpₗᵢ ℂ f.toLp),
    TauCeti.coeFn_invLpₗᵢ (𝕜 := ℂ) f.toLp] with x h1 h2
  rw [toLp_star, h1, Pi.star_apply, h2]

/-- Involutive star structure `star (star f) = f` on `L1GroupAlgebra G m`. -/
instance instInvolutiveStar : InvolutiveStar (L1GroupAlgebra G m) where
  star_involutive f := L1GroupAlgebra.ext <| by
    rw [toLp_star, toLp_star, invLp_star_comm, star_star, TauCeti.invLpₗᵢ_invLpₗᵢ]

/-- Additive star monoid structure on `L1GroupAlgebra G m`. -/
instance instStarAddMonoid : StarAddMonoid (L1GroupAlgebra G m) where
  star_add f g := L1GroupAlgebra.ext <| by
    rw [toLp_star, toLp_add, map_add, star_add, toLp_add, toLp_star, toLp_star]

/-- Isometric normed star group structure on `L1GroupAlgebra G m`. -/
instance instNormedStarGroup : NormedStarGroup (L1GroupAlgebra G m) where
  norm_star_le f := by
    rw [norm_def, toLp_star, _root_.norm_star, LinearIsometryEquiv.norm_map, ← norm_def]

/-- Exact isometry `‖star f‖ = ‖f‖` on `L1GroupAlgebra G m`. -/
theorem norm_star (f : L1GroupAlgebra G m) : ‖star f‖ = ‖f‖ :=
  _root_.norm_star f

/-- Conjugate-linear star module structure `star (c • f) = star c • star f` on
`L1GroupAlgebra G m`. -/
instance instStarModule : StarModule ℂ (L1GroupAlgebra G m) where
  star_smul c f := L1GroupAlgebra.ext <| by
    rw [toLp_star, toLp_smul, map_smul, star_smul, toLp_smul, toLp_star]

end StarSpace

section StarRing

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] {m : Measure G} [m.IsHaarMeasure] [m.IsInvInvariant]

private theorem star_invLp_toL1_eq {h : G → ℂ} (hhc : Continuous h) (hhs : HasCompactSupport h)
    (hh'c : Continuous (fun x : G ↦ star (h x⁻¹)))
    (hh's : HasCompactSupport (fun x : G ↦ star (h x⁻¹))) :
    star (TauCeti.invLpₗᵢ ℂ ((hhc.integrable_of_hasCompactSupport (μ := m) hhs).toL1 h)) =
      (hh'c.integrable_of_hasCompactSupport (μ := m) hh's).toL1 (fun x ↦ star (h x⁻¹)) := by
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_star (TauCeti.invLpₗᵢ ℂ
      ((hhc.integrable_of_hasCompactSupport hhs).toL1 h)),
    TauCeti.coeFn_invLpₗᵢ (𝕜 := ℂ) ((hhc.integrable_of_hasCompactSupport hhs).toL1 h),
    (Measure.measurePreserving_inv m).quasiMeasurePreserving.ae
      (hhc.integrable_of_hasCompactSupport hhs).coeFn_toL1,
    (hh'c.integrable_of_hasCompactSupport hh's).coeFn_toL1] with x a1 a2 a3 a4
  rw [a1, Pi.star_apply, a2, a3, a4]

variable [LocallyCompactSpace G] [m.Regular]

private theorem star_invLp_convolutionL_toL1 {h k : G → ℂ} (hhc : Continuous h)
    (hhs : HasCompactSupport h) (hkc : Continuous k) (hks : HasCompactSupport k) :
    star (TauCeti.invLpₗᵢ ℂ (MeasureTheory.Lp.convolutionL m 1 ENNReal.one_ne_top
        ((hhc.integrable_of_hasCompactSupport hhs).toL1 h)
        ((hkc.integrable_of_hasCompactSupport hks).toL1 k))) =
      MeasureTheory.Lp.convolutionL m 1 ENNReal.one_ne_top
        (star (TauCeti.invLpₗᵢ ℂ ((hkc.integrable_of_hasCompactSupport hks).toL1 k)))
        (star (TauCeti.invLpₗᵢ ℂ ((hhc.integrable_of_hasCompactSupport hhs).toL1 h))) := by
  have hh'c : Continuous (fun x : G ↦ star (h x⁻¹)) :=
    continuous_star.comp (hhc.comp continuous_inv)
  have hk'c : Continuous (fun x : G ↦ star (k x⁻¹)) :=
    continuous_star.comp (hkc.comp continuous_inv)
  have hh's : HasCompactSupport (fun x : G ↦ star (h x⁻¹)) :=
    HasCompactSupport.of_support_subset_isCompact (hhs.image continuous_inv) fun x hx ↦
      ⟨x⁻¹, subset_tsupport h fun h0 ↦ hx (by simp [h0]), inv_inv x⟩
  have hk's : HasCompactSupport (fun x : G ↦ star (k x⁻¹)) :=
    HasCompactSupport.of_support_subset_isCompact (hks.image continuous_inv) fun x hx ↦
      ⟨x⁻¹, subset_tsupport k fun h0 ↦ hx (by simp [h0]), inv_inv x⟩
  rw [star_invLp_toL1_eq hkc hks hk'c hk's, star_invLp_toL1_eq hhc hhs hh'c hh's]
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_star (TauCeti.invLpₗᵢ ℂ
      (MeasureTheory.Lp.convolutionL m 1 ENNReal.one_ne_top
        ((hhc.integrable_of_hasCompactSupport hhs).toL1 h)
        ((hkc.integrable_of_hasCompactSupport hks).toL1 k))),
    TauCeti.coeFn_invLpₗᵢ (𝕜 := ℂ) (MeasureTheory.Lp.convolutionL m 1 ENNReal.one_ne_top
      ((hhc.integrable_of_hasCompactSupport hhs).toL1 h)
      ((hkc.integrable_of_hasCompactSupport hks).toL1 k)),
    (Measure.measurePreserving_inv m).quasiMeasurePreserving.ae
      (MeasureTheory.Lp.convolutionL_toL1_ae_eq (μ := m) hhc hhs hkc hks),
    MeasureTheory.Lp.convolutionL_toL1_ae_eq (μ := m) hk'c hk's hh'c hh's] with x b1 b2 b3 b4
  rw [b1, Pi.star_apply, b2, b3, b4]
  simp only [smul_eq_mul]
  have hconj : star (∫ y, h y * k (y⁻¹ * x⁻¹) ∂m) =
      ∫ y, star (k (y⁻¹ * x⁻¹)) * star (h y) ∂m := by
    rw [RCLike.star_def, ← integral_conj]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    dsimp only
    rw [← RCLike.star_def, star_mul]
  rw [hconj]
  conv_rhs => rw [← integral_mul_left_eq_self _ x]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  dsimp only
  simp only [mul_inv_rev, inv_inv, inv_mul_cancel_right]

/-- Star-ring structure `star (f * g) = star g * star f` on `L1GroupAlgebra G m`. -/
instance instStarRing : StarRing (L1GroupAlgebra G m) :=
  { instStarAddMonoid with
    star_mul := fun f g ↦ L1GroupAlgebra.ext <| by
      simp only [toLp_star, toLp_mul]
      let J : Lp ℂ 1 m → Lp ℂ 1 m := fun u ↦ star (TauCeti.invLpₗᵢ ℂ u)
      have hJ : Continuous J := continuous_star.comp (TauCeti.invLpₗᵢ (E := ℂ) ℂ).continuous
      have hconv :=
        (MeasureTheory.Lp.convolutionL (𝕜 := ℂ) (E := ℂ) m 1 ENNReal.one_ne_top).continuous₂
      have hc₁ : Continuous fun q : Lp ℂ 1 m × Lp ℂ 1 m ↦
          J (MeasureTheory.Lp.convolutionL m 1 ENNReal.one_ne_top q.1 q.2) :=
        hJ.comp hconv
      have hc₂ : Continuous fun q : Lp ℂ 1 m × Lp ℂ 1 m ↦
          MeasureTheory.Lp.convolutionL m 1 ENNReal.one_ne_top (J q.2) (J q.1) :=
        hconv.comp ((hJ.comp continuous_snd).prodMk (hJ.comp continuous_fst))
      have hD := Lp.dense_setOf_continuous_hasCompactSupport (E := ℂ) (μ := m) ENNReal.one_ne_top
      refine congrFun (Continuous.ext_on (hD.prod hD) hc₁ hc₂ ?_) (f.toLp, g.toLp)
      rintro ⟨u, v⟩ ⟨⟨h, hhc, hhs, hu⟩, ⟨k, hkc, hks, hv⟩⟩
      obtain rfl : u = _ :=
        Lp.ext (hu.trans (hhc.integrable_of_hasCompactSupport (μ := m) hhs).coeFn_toL1.symm)
      obtain rfl : v = _ :=
        Lp.ext (hv.trans (hkc.integrable_of_hasCompactSupport (μ := m) hks).coeFn_toL1.symm)
      exact star_invLp_convolutionL_toL1 hhc hhs hkc hks }

end StarRing

section CommConvolutionRing

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {m : Measure G} [m.IsHaarMeasure] [m.Regular]

private theorem convolutionL_comm_toL1 {h k : G → ℂ} (hhc : Continuous h)
    (hhs : HasCompactSupport h) (hkc : Continuous k) (hks : HasCompactSupport k) :
    MeasureTheory.Lp.convolutionL m 1 ENNReal.one_ne_top
        ((hhc.integrable_of_hasCompactSupport hhs).toL1 h)
        ((hkc.integrable_of_hasCompactSupport hks).toL1 k) =
      MeasureTheory.Lp.convolutionL m 1 ENNReal.one_ne_top
        ((hkc.integrable_of_hasCompactSupport hks).toL1 k)
        ((hhc.integrable_of_hasCompactSupport hhs).toL1 h) := by
  refine Lp.ext ?_
  filter_upwards [MeasureTheory.Lp.convolutionL_toL1_ae_eq (μ := m) hhc hhs hkc hks,
    MeasureTheory.Lp.convolutionL_toL1_ae_eq (μ := m) hkc hks hhc hhs] with x h1 h2
  rw [h1, h2]
  simp only [smul_eq_mul]
  rw [← integral_mul_left_eq_self (fun y ↦ h y * k (y⁻¹ * x)) x,
    ← integral_inv_eq_self (fun y ↦ h (x * y) * k ((x * y)⁻¹ * x)) m]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  dsimp only
  have hgrp1 : (x * y⁻¹)⁻¹ * x = y := by group
  have hgrp2 : x * y⁻¹ = y⁻¹ * x := mul_comm x y⁻¹
  rw [hgrp1, hgrp2, mul_comm (h _) (k y)]

/-- Commutativity of group convolution `f * g = g * f` on an abelian locally compact group with
regular Haar measure. -/
protected theorem mul_comm (f g : L1GroupAlgebra G m) : f * g = g * f := by
  apply L1GroupAlgebra.ext
  simp only [toLp_mul]
  have hconv :=
    (MeasureTheory.Lp.convolutionL (𝕜 := ℂ) (E := ℂ) m 1 ENNReal.one_ne_top).continuous₂
  have hc₂ : Continuous fun q : Lp ℂ 1 m × Lp ℂ 1 m ↦
      MeasureTheory.Lp.convolutionL m 1 ENNReal.one_ne_top q.2 q.1 :=
    hconv.comp continuous_swap
  have hD := Lp.dense_setOf_continuous_hasCompactSupport (E := ℂ) (μ := m) ENNReal.one_ne_top
  refine congrFun (Continuous.ext_on (hD.prod hD) hconv hc₂ ?_) (f.toLp, g.toLp)
  rintro ⟨u, v⟩ ⟨⟨h, hhc, hhs, hu⟩, ⟨k, hkc, hks, hv⟩⟩
  obtain rfl : u = _ :=
    Lp.ext (hu.trans (hhc.integrable_of_hasCompactSupport (μ := m) hhs).coeFn_toL1.symm)
  obtain rfl : v = _ :=
    Lp.ext (hv.trans (hkc.integrable_of_hasCompactSupport (μ := m) hks).coeFn_toL1.symm)
  exact convolutionL_comm_toL1 hhc hhs hkc hks

/-- Non-unital commutative ring structure on `L1GroupAlgebra G m` for abelian `G`. -/
instance instNonUnitalCommRing : NonUnitalCommRing (L1GroupAlgebra G m) :=
  { instNonUnitalRing with mul_comm := L1GroupAlgebra.mul_comm }

/-- Non-unital normed commutative ring structure on `L1GroupAlgebra G m` for abelian `G`. -/
instance instNonUnitalNormedCommRing : NonUnitalNormedCommRing (L1GroupAlgebra G m) :=
  { instNonUnitalNormedRing, instNonUnitalCommRing with }

end CommConvolutionRing

end L1GroupAlgebra

end MeasureTheory

/-! ### Part 3: Folland Proposition 4.13 (`l1FourierStarHom`) and the additive LCA bridge -/

namespace PontryaginDual

section StarHomAndDensity

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]

/-- **Convolution-Multiplication Law on `Lp ℂ 1 m`**: the $L^1$ Fourier transform sends Bochner
group convolution `convolutionL m 1 ENNReal.one_ne_top u v` to the pointwise product in
`C₀(PontryaginDual G, ℂ)`. -/
theorem l1FourierZeroAtInfty_convolutionL (m : Measure G) [m.IsHaarMeasure] [m.Regular]
    (u v : Lp ℂ 1 m) :
    l1FourierZeroAtInfty m (MeasureTheory.Lp.convolutionL m 1 ENNReal.one_ne_top u v) =
      l1FourierZeroAtInfty m u * l1FourierZeroAtInfty m v := by
  ext γ
  let evγ : Lp ℂ 1 m →L[ℂ] ℂ :=
    (ZeroAtInftyContinuousMap.evalCLM ℂ γ).comp (l1FourierCLM m)
  have hev : ∀ w : Lp ℂ 1 m, evγ w = l1FourierTransform m w γ := fun w ↦ by
    simp only [evγ, ContinuousLinearMap.comp_apply, ZeroAtInftyContinuousMap.evalCLM_apply,
      l1FourierCLM_apply, l1FourierZeroAtInfty_apply]
  rw [_root_.mul_apply, l1FourierZeroAtInfty_apply, l1FourierZeroAtInfty_apply,
    l1FourierZeroAtInfty_apply, ← hev, MeasureTheory.Lp.convolutionL_apply,
    ← evγ.integral_comp_comm
      (MeasureTheory.Lp.integrable_smul_leftTranslation ENNReal.one_ne_top
        (L1.integrable_coeFn u) v)]
  calc
    (∫ y, evγ (u y • MeasureTheory.Lp.leftTranslation m 1 ℂ y v) ∂m)
        = ∫ y, (u y * star (γ y : ℂ)) * l1FourierTransform m v γ ∂m := by
          refine integral_congr_ae (.of_forall fun y ↦ ?_)
          dsimp only [Function.comp_apply]
          rw [map_smul, smul_eq_mul, hev, l1FourierTransform_leftTranslation, mul_assoc]
    _ = (∫ y, u y * star (γ y : ℂ) ∂m) * l1FourierTransform m v γ := integral_mul_const _ _
    _ = l1FourierTransform m u γ * l1FourierTransform m v γ := rfl

/-- **Convolution-Multiplication Law on `L1GroupAlgebra G m`**: `l1FourierZeroAtInfty` turns
multiplication in `L1GroupAlgebra G m` into pointwise multiplication in
`C₀(PontryaginDual G, ℂ)`. -/
theorem l1FourierZeroAtInfty_mul (m : Measure G) [m.IsHaarMeasure] [m.Regular]
    (f g : L1GroupAlgebra G m) :
    l1FourierZeroAtInfty m (f * g).toLp =
      l1FourierZeroAtInfty m f.toLp * l1FourierZeroAtInfty m g.toLp :=
  l1FourierZeroAtInfty_convolutionL m f.toLp g.toLp

/-- **Involution Law on `L1GroupAlgebra G m`**: `l1FourierZeroAtInfty` intertwines the group-algebra
involution `star f` with pointwise complex conjugation on `C₀(PontryaginDual G, ℂ)`. -/
theorem l1FourierZeroAtInfty_star (m : Measure G) [m.IsHaarMeasure] [m.Regular]
    (f : L1GroupAlgebra G m) :
    l1FourierZeroAtInfty m (star f).toLp = star (l1FourierZeroAtInfty m f.toLp) := by
  ext γ
  rw [l1FourierZeroAtInfty_apply, ZeroAtInftyContinuousMap.star_apply,
    l1FourierZeroAtInfty_apply, l1FourierTransform_congr_ae (L1GroupAlgebra.coeFn_toLp_star f) γ,
    l1FourierTransform_def, l1FourierTransform_def,
    ← integral_inv_eq_self (fun x ↦ star (f.toLp x⁻¹) * star (γ x : ℂ)) m]
  have hconj : star (∫ x, f.toLp x * star (γ x : ℂ) ∂m) =
      ∫ x, star (f.toLp x * star (γ x : ℂ)) ∂m := by
    rw [RCLike.star_def, ← integral_conj]
  rw [hconj]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  rw [inv_inv, map_inv, Circle.coe_inv_eq_conj, ← RCLike.star_def, star_star, star_mul, star_star,
    mul_comm]

/-- The $L^1$ Fourier transform on a locally compact Hausdorff abelian group `G` bundled as a
non-unital $\mathbb{C}$-$\star$-algebra homomorphism
`L1GroupAlgebra G m →⋆ₙₐ[ℂ] C₀(PontryaginDual G, ℂ)`. -/
def l1FourierStarHom (m : Measure G) [m.IsHaarMeasure] [m.Regular] :
    L1GroupAlgebra G m →⋆ₙₐ[ℂ] C₀(PontryaginDual G, ℂ) where
  toFun f := l1FourierZeroAtInfty m f.toLp
  map_smul' c f := l1FourierZeroAtInfty_smul m c f.toLp
  map_zero' := l1FourierZeroAtInfty_zero m
  map_add' f g := l1FourierZeroAtInfty_add m f.toLp g.toLp
  map_mul' f g := l1FourierZeroAtInfty_mul m f g
  map_star' f := l1FourierZeroAtInfty_star m f

/-- Definitional unfolding of `l1FourierStarHom`. -/
theorem l1FourierStarHom_def (m : Measure G) [m.IsHaarMeasure] [m.Regular]
    (f : L1GroupAlgebra G m) :
    l1FourierStarHom m f = l1FourierZeroAtInfty m f.toLp := rfl

@[simp, grind =]
theorem l1FourierStarHom_apply (m : Measure G) [m.IsHaarMeasure] [m.Regular]
    (f : L1GroupAlgebra G m) (γ : PontryaginDual G) :
    l1FourierStarHom m f γ = l1FourierTransform m f.toLp γ := rfl

/-- Evaluation of `l1FourierStarHom m` on `L1GroupAlgebra.ofIntegrable hf` agrees with
`l1FourierTransform m f`. -/
@[grind =]
theorem l1FourierStarHom_ofIntegrable (m : Measure G) [m.IsHaarMeasure] [m.Regular]
    {f : G → ℂ} (hf : Integrable f m) (γ : PontryaginDual G) :
    l1FourierStarHom m (L1GroupAlgebra.ofIntegrable hf) γ = l1FourierTransform m f γ :=
  l1FourierZeroAtInfty_toL1 m hf γ

/-- `l1FourierStarHom m` is norm-decreasing (`‖l1FourierStarHom m f‖ ≤ ‖f‖`). -/
theorem norm_l1FourierStarHom_le (m : Measure G) [m.IsHaarMeasure] [m.Regular]
    (f : L1GroupAlgebra G m) : ‖l1FourierStarHom m f‖ ≤ ‖f‖ :=
  norm_l1FourierZeroAtInfty_le m f.toLp

/-- `l1FourierStarHom m` is continuous from `L1GroupAlgebra G m` to `C₀(PontryaginDual G, ℂ)`. -/
theorem continuous_l1FourierStarHom (m : Measure G) [m.IsHaarMeasure] [m.Regular] :
    Continuous (l1FourierStarHom m) := by
  have heq : ⇑(l1FourierStarHom m) =
      ⇑(l1FourierCLM m) ∘ ⇑(L1GroupAlgebra.linearIsometryEquiv m) := by
    ext f γ
    rfl
  rw [heq]
  exact (l1FourierCLM m).continuous.comp (L1GroupAlgebra.linearIsometryEquiv m).continuous

/-- The range of `l1FourierStarHom m` vanishes nowhere on `PontryaginDual G`. -/
theorem vanishesNowhere_range_l1FourierStarHom (m : Measure G) [m.IsHaarMeasure] [m.Regular] :
    ZeroAtInftyContinuousMap.VanishesNowhere
      ((l1FourierStarHom m).range : Set C₀(PontryaginDual G, ℂ)) := by
  rw [ZeroAtInftyContinuousMap.vanishesNowhere_iff]
  intro γ₀
  obtain ⟨g, hgc, hgn, hg1⟩ := exists_continuous_nonneg_pos (1 : G)
  have hgi : 0 < ∫ x, g x ∂m :=
    g.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero hgc hgn hg1
  have hg_int : Integrable g m := g.continuous.integrable_of_hasCompactSupport hgc
  let ψ : G → ℂ := fun x ↦ (g x : ℂ) * (γ₀ x : ℂ)
  have hψ_int : Integrable ψ m :=
    ((Complex.continuous_ofReal.comp g.continuous).mul
      (continuous_subtype_val.comp (map_continuous γ₀))).integrable_of_hasCompactSupport
      ((hgc.comp_left Complex.ofReal_zero).mul_right)
  refine ⟨l1FourierStarHom m (L1GroupAlgebra.ofIntegrable hψ_int),
    ⟨L1GroupAlgebra.ofIntegrable hψ_int, rfl⟩, ?_⟩
  rw [l1FourierStarHom_ofIntegrable, l1FourierTransform_def]
  have hreal : (∫ x, (g x : ℂ) ∂m) = ((∫ x, g x ∂m : ℝ) : ℂ) :=
    Complex.ofRealCLM.integral_comp_comm hg_int
  have hval : (∫ x, ψ x * star (γ₀ x : ℂ) ∂m) = ∫ x, (g x : ℂ) ∂m := by
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only [ψ]
    have hunit : (γ₀ x : ℂ) * star (γ₀ x : ℂ) = 1 := by
      rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Circle.norm_coe]
      norm_num
    rw [mul_assoc, hunit, mul_one]
  rw [hval, hreal]
  exact Complex.ofReal_ne_zero.mpr hgi.ne'

/-- The range of `l1FourierStarHom m` separates all distinct characters of `PontryaginDual G`. -/
theorem separatesPoints_range_l1FourierStarHom (m : Measure G) [m.IsHaarMeasure] [m.Regular] :
    ZeroAtInftyContinuousMap.SeparatesPoints
      ((l1FourierStarHom m).range : Set C₀(PontryaginDual G, ℂ)) := by
  rw [ZeroAtInftyContinuousMap.separatesPoints_iff]
  intro γ₁ γ₂ hne
  have hex : ∃ y : G, γ₁ y ≠ γ₂ y := by
    by_contra h
    push Not at h
    exact hne (PontryaginDual.ext h)
  obtain ⟨y, hy⟩ := hex
  obtain ⟨_, ⟨f, rfl⟩, hf₁⟩ := vanishesNowhere_range_l1FourierStarHom m γ₁
  by_cases hsame : l1FourierStarHom m f γ₁ = l1FourierStarHom m f γ₂
  · let fy : L1GroupAlgebra G m :=
      L1GroupAlgebra.ofLp (MeasureTheory.Lp.leftTranslation m 1 ℂ y⁻¹ f.toLp)
    refine ⟨l1FourierStarHom m fy, ⟨fy, rfl⟩, ?_⟩
    simp only [fy, l1FourierStarHom_apply, l1FourierTransform_leftTranslation_inv]
    rw [← l1FourierStarHom_apply m f γ₁, ← l1FourierStarHom_apply m f γ₂, ← hsame]
    exact fun heq ↦ hy (Circle.ext (mul_right_cancel₀ hf₁ heq))
  · exact ⟨l1FourierStarHom m f, ⟨f, rfl⟩, hsame⟩

/-- **Folland Proposition 4.13 (Subalgebra Form)**: on a locally compact Hausdorff abelian group
`G` with regular Haar measure `m`, the uniform closure of `(l1FourierStarHom m).range` in
`C₀(PontryaginDual G, ℂ)` is the entire algebra `⊤`. -/
theorem topologicalClosure_range_l1FourierStarHom (m : Measure G) [m.IsHaarMeasure] [m.Regular] :
    (l1FourierStarHom m).range.topologicalClosure = ⊤ :=
  ZeroAtInftyContinuousMap.nonUnitalStarSubalgebra_topologicalClosure_eq_top
    (l1FourierStarHom m).range
    (separatesPoints_range_l1FourierStarHom m)
    (vanishesNowhere_range_l1FourierStarHom m)

/-- **Folland Proposition 4.13 (Dense Range Form)**: `l1FourierStarHom m` has uniformly dense range
in `C₀(PontryaginDual G, ℂ)`. -/
theorem denseRange_l1FourierStarHom (m : Measure G) [m.IsHaarMeasure] [m.Regular] :
    DenseRange (l1FourierStarHom m) := by
  rw [denseRange_iff_closure_range]
  exact congrArg SetLike.coe (topologicalClosure_range_l1FourierStarHom m)

end StarHomAndDensity

section AdditiveBridge

variable {A : Type*} [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A]
  [LocallyCompactSpace A] [T2Space A] [MeasurableSpace A] [BorelSpace A]

/-- The $L^1$ Fourier non-unital $\mathbb{C}$-$\star$-algebra homomorphism on an additive locally
compact Hausdorff abelian group `A` equipped with a regular additive Haar measure `μ`. -/
def addL1FourierStarHom (μ : Measure A) [μ.IsAddHaarMeasure] [μ.Regular] :
    AddL1GroupAlgebra A μ →⋆ₙₐ[ℂ] C₀(PontryaginDual (Multiplicative A), ℂ) :=
  l1FourierStarHom (G := Multiplicative A) μ.toMultiplicative

/-- Definitional unfolding of `addL1FourierStarHom`. -/
theorem addL1FourierStarHom_def (μ : Measure A) [μ.IsAddHaarMeasure] [μ.Regular] :
    addL1FourierStarHom μ = l1FourierStarHom (G := Multiplicative A) μ.toMultiplicative := rfl

@[simp]
theorem addL1FourierStarHom_apply (μ : Measure A) [μ.IsAddHaarMeasure] [μ.Regular]
    (f : AddL1GroupAlgebra A μ) (γ : PontryaginDual (Multiplicative A)) :
    addL1FourierStarHom μ f γ = l1FourierTransform μ.toMultiplicative f.toLp γ := rfl

/-- Evaluation of `addL1FourierStarHom μ` on `L1GroupAlgebra.ofAddIntegrable hf` as an integral over
`A`. -/
theorem addL1FourierStarHom_ofAddIntegrable (μ : Measure A) [μ.IsAddHaarMeasure] [μ.Regular]
    {f : A → ℂ} (hf : Integrable f μ) (γ : PontryaginDual (Multiplicative A)) :
    addL1FourierStarHom μ (L1GroupAlgebra.ofAddIntegrable hf) γ =
      ∫ a : A, f a * star (γ (Multiplicative.ofAdd a) : ℂ) ∂μ :=
  l1FourierStarHom_ofIntegrable (G := Multiplicative A) μ.toMultiplicative hf γ

/-- `addL1FourierStarHom μ` is norm-decreasing. -/
theorem norm_addL1FourierStarHom_le (μ : Measure A) [μ.IsAddHaarMeasure] [μ.Regular]
    (f : AddL1GroupAlgebra A μ) : ‖addL1FourierStarHom μ f‖ ≤ ‖f‖ :=
  norm_l1FourierStarHom_le (G := Multiplicative A) μ.toMultiplicative f

/-- `addL1FourierStarHom μ` is continuous. -/
theorem continuous_addL1FourierStarHom (μ : Measure A) [μ.IsAddHaarMeasure] [μ.Regular] :
    Continuous (addL1FourierStarHom μ) :=
  continuous_l1FourierStarHom (G := Multiplicative A) μ.toMultiplicative

/-- The range of `addL1FourierStarHom μ` vanishes nowhere on
`PontryaginDual (Multiplicative A)`. -/
theorem vanishesNowhere_range_addL1FourierStarHom (μ : Measure A) [μ.IsAddHaarMeasure]
    [μ.Regular] :
    ZeroAtInftyContinuousMap.VanishesNowhere
      ((addL1FourierStarHom μ).range : Set C₀(PontryaginDual (Multiplicative A), ℂ)) :=
  vanishesNowhere_range_l1FourierStarHom (G := Multiplicative A) μ.toMultiplicative

/-- The range of `addL1FourierStarHom μ` separates points of
`PontryaginDual (Multiplicative A)`. -/
theorem separatesPoints_range_addL1FourierStarHom (μ : Measure A) [μ.IsAddHaarMeasure]
    [μ.Regular] :
    ZeroAtInftyContinuousMap.SeparatesPoints
      ((addL1FourierStarHom μ).range : Set C₀(PontryaginDual (Multiplicative A), ℂ)) :=
  separatesPoints_range_l1FourierStarHom (G := Multiplicative A) μ.toMultiplicative

/-- The uniform closure of `(addL1FourierStarHom μ).range` equals `⊤`. -/
theorem topologicalClosure_range_addL1FourierStarHom (μ : Measure A) [μ.IsAddHaarMeasure]
    [μ.Regular] :
    (addL1FourierStarHom μ).range.topologicalClosure = ⊤ :=
  topologicalClosure_range_l1FourierStarHom (G := Multiplicative A) μ.toMultiplicative

/-- `addL1FourierStarHom μ` has uniformly dense range in `C₀(PontryaginDual (Multiplicative A), ℂ)`.
-/
theorem denseRange_addL1FourierStarHom (μ : Measure A) [μ.IsAddHaarMeasure] [μ.Regular] :
    DenseRange (addL1FourierStarHom μ) :=
  denseRange_l1FourierStarHom (G := Multiplicative A) μ.toMultiplicative

end AdditiveBridge

/-! ### Part 4: Concrete `[Nontrivial]` positive and sharpness witnesses -/

section ConcreteWitnesses

/-- The constant function `1` on `Circle` as an element of
`L1GroupAlgebra Circle (TauCeti.haarProb Circle)`. -/
def circleConstOne : L1GroupAlgebra Circle (TauCeti.haarProb Circle) :=
  L1GroupAlgebra.ofIntegrable (integrable_const (1 : ℂ) (μ := TauCeti.haarProb Circle))

/-- Definitional unfolding of `circleConstOne`. -/
theorem circleConstOne_def :
    circleConstOne =
      L1GroupAlgebra.ofIntegrable (integrable_const (1 : ℂ) (μ := TauCeti.haarProb Circle)) := rfl

/-- The norm of `circleConstOne` in `L1GroupAlgebra Circle (TauCeti.haarProb Circle)` is `1`. -/
@[simp, grind =] theorem norm_circleConstOne : ‖circleConstOne‖ = 1 := by
  rw [circleConstOne_def, L1GroupAlgebra.norm_ofIntegrable]; simp

/-- At `1 : PontryaginDual Circle`, the Fourier transform of `circleConstOne` equals `1`. -/
@[grind =] theorem l1FourierStarHom_circleConstOne_one :
    l1FourierStarHom (TauCeti.haarProb Circle) circleConstOne 1 = 1 := by
  rw [circleConstOne_def, l1FourierStarHom_ofIntegrable, l1FourierTransform_def]; simp

/-- Norm attainment on `Circle`: `‖l1FourierStarHom (TauCeti.haarProb Circle) circleConstOne‖`
equals `‖circleConstOne‖` (`= 1`). -/
theorem norm_l1FourierStarHom_circleConstOne :
    ‖l1FourierStarHom (TauCeti.haarProb Circle) circleConstOne‖ = ‖circleConstOne‖ := by
  apply le_antisymm (norm_l1FourierStarHom_le (TauCeti.haarProb Circle) circleConstOne)
  rw [norm_circleConstOne]
  calc
    (1 : ℝ) = ‖l1FourierStarHom (TauCeti.haarProb Circle) circleConstOne 1‖ := by
      rw [l1FourierStarHom_circleConstOne_one, norm_one]
    _ ≤ ‖l1FourierStarHom (TauCeti.haarProb Circle) circleConstOne‖ :=
      ZeroAtInftyContinuousMap.norm_coe_le_norm _ 1

/-- The operator norm of `l1FourierCLM (TauCeti.haarProb Circle)` equals `1`. -/
@[simp, grind =] theorem opNorm_l1FourierCLM_haarProb_circle :
    ‖l1FourierCLM (TauCeti.haarProb Circle)‖ = 1 := by
  apply le_antisymm (opNorm_l1FourierCLM_le (TauCeti.haarProb Circle))
  have h1 : ‖l1FourierCLM (TauCeti.haarProb Circle) circleConstOne.toLp‖ = 1 := by
    rw [l1FourierCLM_apply, ← l1FourierStarHom_def, norm_l1FourierStarHom_circleConstOne,
      norm_circleConstOne]
  have hle := (l1FourierCLM (TauCeti.haarProb Circle)).le_opNorm circleConstOne.toLp
  rw [h1, L1GroupAlgebra.norm_toLp, norm_circleConstOne, mul_one] at hle
  exact hle

/-- `L1GroupAlgebra Circle (TauCeti.haarProb Circle)` is nontrivial. -/
theorem nontrivial_l1GroupAlgebra_circle :
    Nontrivial (L1GroupAlgebra Circle (TauCeti.haarProb Circle)) :=
  ⟨⟨circleConstOne, 0, fun h ↦ by simpa [h] using norm_circleConstOne⟩⟩

/-- `C₀(PontryaginDual Circle, ℂ)` is nontrivial. -/
theorem nontrivial_zeroAtInfty_pontryaginDual_circle :
    Nontrivial C₀(PontryaginDual Circle, ℂ) := by
  refine ⟨⟨l1FourierStarHom (TauCeti.haarProb Circle) circleConstOne, 0, fun h ↦ ?_⟩⟩
  have hnorm : ‖l1FourierStarHom (TauCeti.haarProb Circle) circleConstOne‖ = 1 := by
    rw [norm_l1FourierStarHom_circleConstOne, norm_circleConstOne]
  simp [h] at hnorm

/-- Concrete dense-range witness on `Circle` with `TauCeti.haarProb Circle`. -/
theorem denseRange_l1FourierStarHom_circle :
    DenseRange (l1FourierStarHom (TauCeti.haarProb Circle)) :=
  denseRange_l1FourierStarHom (TauCeti.haarProb Circle)

/-- The unit point mass at `1 : ℤ` as an element of `AddL1GroupAlgebra ℤ Measure.count`. -/
def intUnitMass : AddL1GroupAlgebra ℤ Measure.count :=
  L1GroupAlgebra.ofAddIntegrable
    ((integrableOn_const (μ := (Measure.count : Measure ℤ)) (hs := by simp)).integrable_indicator
      (measurableSet_singleton (1 : ℤ)) :
      Integrable (Set.indicator ({1} : Set ℤ) (fun _ ↦ (1 : ℂ))) Measure.count)

/-- The norm of `intUnitMass` in `AddL1GroupAlgebra ℤ Measure.count` is `1`. -/
@[simp, grind =] theorem norm_intUnitMass : ‖intUnitMass‖ = 1 := by
  unfold intUnitMass
  rw [L1GroupAlgebra.norm_ofAddIntegrable]
  have heq : (fun a : ℤ ↦ ‖Set.indicator ({1} : Set ℤ) (fun _ ↦ (1 : ℂ)) a‖) =
      Set.indicator ({1} : Set ℤ) (fun _ ↦ (1 : ℝ)) := by
    ext a
    by_cases ha : a = 1 <;> simp [ha]
  rw [heq, integral_indicator_const _ (measurableSet_singleton (1 : ℤ))]
  simp

/-- At `TauCeti.circleEquivPontryaginDualInt z` (`n ↦ z ^ n`), the Fourier transform of
`intUnitMass` evaluates to `star (z : ℂ)`. -/
@[grind =] theorem addL1FourierStarHom_intUnitMass_apply (z : Circle) :
    addL1FourierStarHom Measure.count intUnitMass (TauCeti.circleEquivPontryaginDualInt z) =
      star (z : ℂ) := by
  unfold intUnitMass
  rw [addL1FourierStarHom_ofAddIntegrable]
  have heq : (fun a : ℤ ↦ Set.indicator ({1} : Set ℤ) (fun _ ↦ (1 : ℂ)) a *
        star ((TauCeti.circleEquivPontryaginDualInt z (Multiplicative.ofAdd a) : Circle) : ℂ)) =
      Set.indicator ({1} : Set ℤ) (fun _ ↦ star (z : ℂ)) := by
    ext a
    by_cases ha : a = 1
    · subst ha; simp
    · simp [ha]
  rw [heq, integral_indicator_const _ (measurableSet_singleton (1 : ℤ))]
  simp

/-- Norm attainment on `ℤ`: `‖addL1FourierStarHom Measure.count intUnitMass‖ = ‖intUnitMass‖`. -/
theorem norm_addL1FourierStarHom_intUnitMass :
    ‖addL1FourierStarHom Measure.count intUnitMass‖ = ‖intUnitMass‖ := by
  apply le_antisymm (norm_addL1FourierStarHom_le Measure.count intUnitMass)
  rw [norm_intUnitMass]
  calc
    (1 : ℝ) = ‖addL1FourierStarHom Measure.count intUnitMass
        (TauCeti.circleEquivPontryaginDualInt 1)‖ := by
      rw [addL1FourierStarHom_intUnitMass_apply, Circle.coe_one, star_one, norm_one]
    _ ≤ ‖addL1FourierStarHom Measure.count intUnitMass‖ :=
      ZeroAtInftyContinuousMap.norm_coe_le_norm _ _

/-- `AddL1GroupAlgebra ℤ Measure.count` is nontrivial. -/
theorem nontrivial_addL1GroupAlgebra_int :
    Nontrivial (AddL1GroupAlgebra ℤ Measure.count) :=
  ⟨⟨intUnitMass, 0, fun h ↦ by simpa [h] using norm_intUnitMass⟩⟩

/-- `C₀(PontryaginDual (Multiplicative ℤ), ℂ)` is nontrivial. -/
theorem nontrivial_zeroAtInfty_pontryaginDual_int :
    Nontrivial C₀(PontryaginDual (Multiplicative ℤ), ℂ) := by
  refine ⟨⟨addL1FourierStarHom Measure.count intUnitMass, 0, fun h ↦ ?_⟩⟩
  have hnorm : ‖addL1FourierStarHom Measure.count intUnitMass‖ = 1 := by
    rw [norm_addL1FourierStarHom_intUnitMass, norm_intUnitMass]
  simp [h] at hnorm

/-- Concrete dense-range witness on `Multiplicative ℤ` with `Measure.count`. -/
theorem denseRange_l1FourierStarHom_multiplicativeInt :
    DenseRange (l1FourierStarHom (G := Multiplicative ℤ) Measure.count) :=
  denseRange_l1FourierStarHom (G := Multiplicative ℤ) Measure.count

/-- Concrete dense-range witness on `ℤ` with `Measure.count`. -/
theorem denseRange_addL1FourierStarHom_int :
    DenseRange (addL1FourierStarHom (A := ℤ) Measure.count) :=
  denseRange_addL1FourierStarHom (A := ℤ) Measure.count

/-- The $L^1$ Fourier transform associated to `0 : Measure G`, mapping every equivalence class in
`Lp ℂ 1 (0 : Measure G)` into `C₀(PontryaginDual G, ℂ)`. -/
def l1FourierZeroMeasure (G : Type*) [Monoid G] [TopologicalSpace G] [MeasurableSpace G]
    (f : Lp ℂ 1 (0 : Measure G)) : C₀(PontryaginDual G, ℂ) where
  toFun := l1FourierTransform (0 : Measure G) f
  continuous_toFun := by
    have hconst : l1FourierTransform (0 : Measure G) f = fun _ ↦ 0 := by ext γ; simp
    rw [hconst]; exact continuous_const
  zero_at_infty' := by
    have hconst : l1FourierTransform (0 : Measure G) f = fun _ ↦ 0 := by ext γ; simp
    rw [hconst]; exact tendsto_const_nhds

@[simp, grind =] theorem l1FourierZeroMeasure_eq_zero {G : Type*} [Monoid G] [TopologicalSpace G]
    [MeasurableSpace G] (f : Lp ℂ 1 (0 : Measure G)) :
    l1FourierZeroMeasure G f = 0 := by
  ext γ
  change l1FourierTransform (0 : Measure G) f γ = 0
  simp

/-- Sharpness of Haar positivity on `Circle`: for `0 : Measure Circle`, the $L^1$ Fourier transform
into `C₀(PontryaginDual Circle, ℂ)` fails to have dense range. -/
theorem not_denseRange_l1FourierZeroMeasure_circle :
    ¬ DenseRange (l1FourierZeroMeasure Circle) := by
  intro hdense
  have hrange : Set.range (l1FourierZeroMeasure Circle) = {0} := by
    ext F
    simp only [Set.mem_range, l1FourierZeroMeasure_eq_zero, Set.mem_singleton_iff]
    exact ⟨fun ⟨_, h⟩ ↦ h.symm, fun h ↦ ⟨0, h.symm⟩⟩
  have hcl : closure (Set.range (l1FourierZeroMeasure Circle)) = {0} := by
    rw [hrange]; exact isClosed_singleton.closure_eq
  rw [denseRange_iff_closure_range, hcl] at hdense
  have hNT : Nontrivial C₀(PontryaginDual Circle, ℂ) := nontrivial_zeroAtInfty_pontryaginDual_circle
  obtain ⟨F₁, F₂, hne⟩ := exists_pair_ne C₀(PontryaginDual Circle, ℂ)
  have h1 : F₁ = 0 := Set.mem_singleton_iff.mp (hdense.symm ▸ Set.mem_univ F₁)
  have h2 : F₂ = 0 := Set.mem_singleton_iff.mp (hdense.symm ▸ Set.mem_univ F₂)
  exact hne (h1.trans h2.symm)

/-- Combined sharpness witness on `Circle`: `0 : Measure Circle` is left-invariant and regular,
fails `IsHaarMeasure`, and its $L^1$ Fourier transform fails `DenseRange`. -/
theorem witness_zero_measure_not_denseRange_circle :
    (0 : Measure Circle).IsMulLeftInvariant ∧
      (0 : Measure Circle).Regular ∧
      ¬ (0 : Measure Circle).IsHaarMeasure ∧
      ¬ DenseRange (l1FourierZeroMeasure Circle) := by
  refine ⟨⟨fun g ↦ by simp⟩, inferInstance, ?_, not_denseRange_l1FourierZeroMeasure_circle⟩
  intro hHaar
  have hpos : 0 < (0 : Measure Circle) Set.univ :=
    @IsOpen.measure_pos _ _ _ (0 : Measure Circle) hHaar.toIsOpenPosMeasure Set.univ
      isOpen_univ ⟨1, Set.mem_univ 1⟩
  simp at hpos

end ConcreteWitnesses

end PontryaginDual
