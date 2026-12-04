module

public import PaperLib.Geometry.GeometricFlow.HypFlowVariation
public import PaperLib.Geometry.SpaceForm.Quermassintegral.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.WithDensity
import PaperLib.Geometry.GeometricFlow.HypChartArea
import PaperLib.Geometry.GeometricFlow.HypGaussMap
import PaperLib.Geometry.GeometricFlow.HypTotallyUmbilic
import PaperLib.Geometry.SpaceForm.Quermassintegral.DualBalls
import PaperLib.Geometry.SpaceForm.Quermassintegral.ModelBalls
import PaperLib.Geometry.SpaceForm.Quermassintegral.VariationalAlgebra

/-!
# Hyperbolic–de Sitter Dual Flow Variation and Gauss-Map Pushforward

Global geometric-measure-theoretic and variational infrastructure (under standard Lean axioms) for
strictly convex domains in hyperbolic space $\mathbb{H}^{n+1} \subset \mathbb{R}^{n+1, 1}$ and
their polar dual spacelike graphs in de Sitter space $\mathbb{S}_+^{n, 1}$:

* Global continuity and bijectivity of `PaperLib.SpaceForm.gaussSphereMap` on `frontier K`
  (`PaperLib.SpaceForm.continuousOn_gaussSphereMap_of_strictConvex`,
  `PaperLib.SpaceForm.bijOn_gaussSphereMap_of_dual`).
* Global Gauss-map pushforward measure identity with Jacobian density and Bochner integral change
  of variables (`PaperLib.SpaceForm.map_withDensity_hypFrontier_eq_toSphere`,
  `PaperLib.SpaceForm.integral_toSphere_eq_setIntegral_hypFrontier`).
* The hyperbolic–de Sitter dual flow variation identity pairing $E_{n-k}(\kappa^*)$ against the
  dual radial speed on $S^n$ with $E_k(\kappa)$ against the hyperbolic normal speed on $\partial K$
  (`PaperLib.SpaceForm.hypDualFlowVariation_of_dual`) and the first variation of de Sitter
  coordinate-slab volume (`PaperLib.SpaceForm.hasDerivWithinAt_deSitterVol`).
* Interior/exterior persistence along smooth de Sitter families
  (`PaperLib.SpaceForm.nhdsWithin_mem_and_notMem_of_smoothDeSitterFamily`), strict negativity of the
  hyperbolic HMCF curvature-weighted integrand (`PaperLib.SpaceForm.hyp_hmcf_integrand_neg`), and
  zero-volume convergence under geodesic-ball shrinking
  (`PaperLib.SpaceForm.tendsto_hypVol_and_deSitterVol_zero_of_subset_ball`).

## Main results

* `PaperLib.SpaceForm.continuousOn_gaussSphereMap_of_strictConvex`: continuity of
  `gaussSphereMap K` on `frontier K`.
* `PaperLib.SpaceForm.bijOn_gaussSphereMap_of_dual`: bijectivity of `gaussSphereMap K` from
  `frontier K` onto `univ : Set S^n`.
* `PaperLib.SpaceForm.map_withDensity_hypFrontier_eq_toSphere`: pushforward of the weighted
  $n$-dimensional Hausdorff measure on `frontier K` along `gaussSphereMap K` equals
  `volume.toSphere`.
* `PaperLib.SpaceForm.integral_toSphere_eq_setIntegral_hypFrontier`: global Bochner integral
  change of variables from $S^n$ to `frontier K`.
* `PaperLib.SpaceForm.hypDualFlowVariation_of_dual`: smoothness of the dual de Sitter graph
  family and equality of the dual curvature-weighted variation integrals for every $k \le n$.
* `PaperLib.SpaceForm.hasDerivWithinAt_deSitterVol`: first variation of de Sitter coordinate-slab
  volume along a smooth 1-parameter family of spacelike graphs.
* `PaperLib.SpaceForm.nhdsWithin_mem_and_notMem_of_smoothDeSitterFamily`: interior and exterior
  persistence of polar dual hyperbolic domains along a smooth de Sitter family.
* `PaperLib.SpaceForm.hyp_hmcf_integrand_neg`: strict negativity of the HMCF curvature-weighted
  boundary integral on strictly convex hyperbolic domains.
* `PaperLib.SpaceForm.tendsto_hypVol_and_deSitterVol_zero_of_subset_ball`: simultaneous
  convergence of hyperbolic and dual de Sitter volumes to `0` under shrinking inside origin balls.

## References

* B. Andrews, Y. Hu, and H. Li, *Harmonic mean curvature flow and geometric inequalities*,
  Adv. Math. **375** (2020), 107393, DOI `10.1016/j.aim.2020.107393`.
* C. Gerhardt, *Curvature Problems*, International Press, Somerville, MA, 2006, Ch. 10.
* H. Federer, *Geometric Measure Theory*, Springer-Verlag, Berlin, 1996, §3.2.
* Y. Hu and H. Li, *Geometric inequalities for static convex domains in hyperbolic space*,
  Trans. Amer. Math. Soc. **375** (2022), no. 8, 5587–5615.
-/

public section
open PaperLib.Geometry.GeometricFlow
open PaperLib.Geometry.Hyperboloid
noncomputable section

open Filter Function MeasureTheory Metric Module Set SpaceForm TauCeti
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace PaperLib.SpaceForm

/-! ### 0. Private Measurability, Tilt, and Symmetric-Function Helpers -/

private lemma measurable_of_continuousOn_closed {X Y : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [BorelSpace X] [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {S : Set X} (hS : IsClosed S) {f : X → Y} {c : Y} (hf : ContinuousOn f S)
    (hoff : ∀ x ∉ S, f x = c) : Measurable f := by
  classical
  refine measurable_of_isOpen fun U hU ↦ ?_
  rw [show f ⁻¹' U = (S ∩ f ⁻¹' U) ∪ (Sᶜ ∩ f ⁻¹' U) by
    ext x; by_cases hx : x ∈ S <;> simp [hx]]
  refine MeasurableSet.union ?_ ?_
  · have hopen := (continuousOn_iff_continuous_domRestrict.mp hf).isOpen_preimage U hU
    rw [show S ∩ f ⁻¹' U = ((↑) : S → X) '' (S.domRestrict f ⁻¹' U) by
      ext x; exact ⟨fun ⟨hxS, hxf⟩ ↦ ⟨⟨x, hxS⟩, hxf, rfl⟩,
        fun ⟨⟨a, haS⟩, haf, hax⟩ ↦ hax ▸ ⟨haS, haf⟩⟩]
    exact (MeasurableEmbedding.subtype_coe hS.measurableSet).measurableSet_image.mpr
      hopen.measurableSet
  · rw [show Sᶜ ∩ f ⁻¹' U = if c ∈ U then Sᶜ else ∅ by
      ext x; split_ifs with hc
      · exact ⟨fun h ↦ h.1, fun hx ↦ ⟨hx, by change f x ∈ U; rw [hoff x hx]; exact hc⟩⟩
      · exact ⟨fun ⟨hx, hxf⟩ ↦ by change f x ∈ U at hxf; rw [hoff x hx] at hxf; exact hc hxf,
          False.elim⟩]
    split_ifs; exacts [hS.measurableSet.compl, MeasurableSet.empty]

private lemma deSitterTilt_pos_aux {n : ℕ} {ρ : Metric.sphere (0 : EuclideanAmbient n) 1 → ℝ}
    (hρ : IsSmoothDeSitterGraph ρ) (θ : Metric.sphere (0 : EuclideanAmbient n) 1) :
    0 < deSitterTilt ρ θ := by
  have hcosh := Real.cosh_pos (ρ θ); rw [deSitterTilt_def, Real.sqrt_pos, sub_pos]
  have hlt : sphereGradNorm ρ θ / Real.cosh (ρ θ) < 1 := (div_lt_one hcosh).mpr (hρ.2 θ).2
  have hnn : 0 ≤ sphereGradNorm ρ θ / Real.cosh (ρ θ) :=
    div_nonneg (by rw [sphereGradNorm_def]; exact norm_nonneg _) hcosh.le
  nlinarith

private lemma normElemSymm_comp_perm {n : ℕ} (m : ℕ) (κ : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    normElemSymm m (fun i ↦ κ (σ i)) = normElemSymm m κ := by
  rw [normElemSymm_def, normElemSymm_def, elemSymmCurv_def,
    elemSymmCurv_def]
  congr 1
  refine Finset.sum_nbij' (fun s ↦ s.map σ.toEmbedding) (fun t ↦ t.map σ.symm.toEmbedding)
    ?_ ?_ ?_ ?_ ?_
  · intro s hs
    simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and, Finset.card_map] at hs ⊢
    exact hs
  · intro t ht
    simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and, Finset.card_map] at ht ⊢
    exact ht
  · intro s _; ext i; simp
  · intro t _; ext i; simp
  · intro s _; simp [Finset.prod_map]

/-! ### 1. Global Gauss-Map Continuity, Bijectivity, Pushforward Measure, and Change of Variables -/

/-- The spherical Gauss map `gaussSphereMap K` is continuous on `frontier K` for any smooth
bounded hyperbolic domain `K ⊂ ℍ^{n+1}`. -/
theorem continuousOn_gaussSphereMap_of_strictConvex {n : ℕ} {K : Set (HypAmbient n)}
    (hK : IsSmoothHypDomain K) : ContinuousOn (gaussSphereMap K) (frontier K) := by
  intro p hp; obtain ⟨φ, ν, hc⟩ := hK.2.2 p hp
  obtain ⟨r, δ, _, Ψ, hr, hδ, _, hφd, hνd, hIso, _, hmem, _, hΨ_cd, hΨ_p, _, hΨ_fr, hunit⟩ :=
    exists_hypChart_tubular_frontier hc
  have hcontH := HyperbolicSpace.continuous_coe_toHyperboloid (n + 1) (-1)
  let yx : HypAmbient n → EuclideanSpace ℝ (Fin n) :=
    fun x ↦ (Ψ (x.toHyperboloid : DeSitterAmbient n)).1.1
  have hyx_cont : ContinuousAt yx p := (continuousAt_fst.comp continuousAt_fst).comp
    (ContinuousAt.comp (g := Ψ) (f := fun x : HypAmbient n ↦ (x.toHyperboloid : DeSitterAmbient n))
      hΨ_cd.continuousAt hcontH.continuousAt)
  have hyx_p : yx p = 0 := by simp [yx, hΨ_p]
  have hgram_ev : ∀ᶠ z in 𝓝 (0 : EuclideanSpace ℝ (Fin n)), lorentzGramDet (fderiv ℝ φ z) ≠ 0 :=
    ((continuous_lorentzGramDet n).continuousAt.comp
      (((hφd.contDiffAt (Metric.ball_mem_nhds 0 hr)).fderiv_right
        (by simp : (1 : WithTop ℕ∞) + 1 ≤ ⊤)).continuousAt)).eventually
      (by dsimp only [Function.comp_apply]; rw [lorentzGramDet_of_orthonormal hIso]
          exact isOpen_ne.mem_nhds one_ne_zero)
  have hν0_ne : (ν 0).2 ≠ 0 := by
    rw [← hypUnitNormal_eq_of_isHypBoundaryChart hc]
    exact hypUnitNormal_snd_ne_zero_of_chart ⟨φ, ν, hc⟩
  have hloc : (fun x ↦ (gaussSphereMap K x : EuclideanAmbient n)) =ᶠ[𝓝[frontier K] p]
      fun x ↦ ‖(ν (yx x)).2‖⁻¹ • (ν (yx x)).2 := by
    rw [eventuallyEq_nhdsWithin_iff]
    filter_upwards [hΨ_fr, hyx_cont.eventually (by rw [hyx_p]; exact hgram_ev),
      hyx_cont.eventually (by rw [hyx_p]; exact Metric.ball_mem_nhds 0 hr)] with
      x hx_fr hgram_x hyx_ball hx_mem
    obtain ⟨_, _, hxeq⟩ := hx_fr hx_mem
    obtain ⟨_, _, _, hnorm_eq⟩ := isHypBoundaryChart_shift hδ hφd hνd hunit
      (fun y hy s hs z hz ↦ (hmem y hy s hs z hz).2) hyx_ball
      (injective_of_lorentzGramDet_ne_zero hgram_x)
    have hx_ofMem : hypOfMem (φ (yx x)) (hunit (yx x) hyx_ball).1 = x :=
      hypAmbient_ext_toHyperboloid ((coe_toHyperboloid_hypOfMem _).trans hxeq.symm)
    have hνx : hypUnitNormal K x = ν (yx x) := by conv_lhs => rw [← hx_ofMem]; exact hnorm_eq
    rw [coe_gaussSphereMap_of_ne (hypUnitNormal_snd_ne_zero_of_chart (hK.2.2 x hx_mem)), hνx]
  have hcont_rhs : ContinuousAt (fun x ↦ ‖(ν (yx x)).2‖⁻¹ • (ν (yx x)).2) p := by
    have hν2 : ContinuousAt (fun x ↦ (ν (yx x)).2) p :=
      continuousAt_snd.comp ((show ContinuousAt ν (yx p) by
        rw [hyx_p]; exact (hνd.contDiffAt (Metric.ball_mem_nhds 0 hr)).continuousAt).comp hyx_cont)
    exact (hν2.norm.inv₀ (by rw [hyx_p]; exact norm_ne_zero_iff.mpr hν0_ne)).smul hν2
  exact Topology.IsInducing.subtypeVal.continuousWithinAt_iff.mpr
    (hcont_rhs.continuousWithinAt.congr_of_eventuallyEq hloc (hloc.self_of_nhdsWithin hp))

/-- On a strictly convex geodesically convex hyperbolic domain with dual de Sitter graph `ρ`,
`gaussSphereMap K` is a bijection from `frontier K` onto `univ : Set S^n`. -/
theorem bijOn_gaussSphereMap_of_dual {n : ℕ} {K : Set (HypAmbient n)}
    (hstrict : IsHypStrictConvex K) (hconv : IsHyperbolicConvex K)
    {ρ : Metric.sphere (0 : EuclideanAmbient n) 1 → ℝ} (hρ : IsSmoothDeSitterGraph ρ)
    (hsupp : ∀ x ∈ K, ∀ θ,
      TauCeti.lorentzForm (x.toHyperboloid : DeSitterAmbient n) (deSitterCoordPt (ρ θ) θ) ≤ 0)
    (hdual : (∀ p ∈ frontier K, ∃ θ, deSitterCoordPt (ρ θ) θ = hypUnitNormal K p) ∧
      (∀ θ, ∃ p ∈ frontier K,
        (p.toHyperboloid : DeSitterAmbient n) = deSitterGraphUnitNormal ρ θ)) :
    BijOn (gaussSphereMap K) (frontier K) univ := by
  refine ⟨mapsTo_univ _ _, fun p hp q hq heq ↦ ?_, fun θ _ ↦ ?_⟩
  · obtain ⟨θ₁, hθ₁⟩ := hdual.1 p hp; obtain ⟨θ₂, hθ₂⟩ := hdual.1 q hq
    have h12 : θ₁ = θ₂ := by
      rw [← gaussSphereMap_eq_of_deSitterCoordPt hθ₁, heq, gaussSphereMap_eq_of_deSitterCoordPt hθ₂]
    exact injOn_hypUnitNormal_of_strictConvex hstrict hconv hp hq (by rw [← hθ₁, ← hθ₂, h12])
  · obtain ⟨p, hp, hpeq⟩ := hdual.2 θ
    exact ⟨p, hp, gaussSphereMap_eq_of_deSitterCoordPt
      (hypUnitNormal_eq_deSitterCoordPt_of_dual hstrict hρ hsupp hp hpeq).symm⟩

private lemma measurable_gaussSphereMap_of_smooth {n : ℕ} {K : Set (HypAmbient n)}
    (hK : IsSmoothHypDomain K) : Measurable (gaussSphereMap K) :=
  measurable_of_continuousOn_closed isClosed_frontier
    (continuousOn_gaussSphereMap_of_strictConvex hK) fun p hp ↦
      gaussSphereMap_eq_default_of_snd_zero (by
        classical
        have hν0 : hypUnitNormal K p = 0 := by
          change (if h : ∃ φ ν, IsHypBoundaryChart K p φ ν then _ else 0) = 0
          exact dite_eq_right (not_exists_chart_of_notMem_frontier hp)
        rw [hν0]; rfl)

private lemma hypFrontier_local_chart_jac {n : ℕ} {K : Set (HypAmbient n)}
    (hstrict : IsHypStrictConvex K) (hconv : IsHyperbolicConvex K)
    {ρ : Metric.sphere (0 : EuclideanAmbient n) 1 → ℝ} (hρ : IsSmoothDeSitterGraph ρ)
    (hsupp : ∀ x ∈ K, ∀ θ,
      TauCeti.lorentzForm (x.toHyperboloid : DeSitterAmbient n) (deSitterCoordPt (ρ θ) θ) ≤ 0)
    (hdual : (∀ p ∈ frontier K, ∃ θ, deSitterCoordPt (ρ θ) θ = hypUnitNormal K p) ∧
      (∀ θ, ∃ p ∈ frontier K,
        (p.toHyperboloid : DeSitterAmbient n) = deSitterGraphUnitNormal ρ θ))
    {p : HypAmbient n} (hp : p ∈ frontier K) :
    let J : HypAmbient n → ℝ := fun q ↦
      (Real.cosh (ρ (gaussSphereMap K q)) ^ n)⁻¹ * (deSitterTilt ρ (gaussSphereMap K q))⁻¹ *
        ∏ i : Fin n, hypPrincipalCurvatures K q i
    ∃ (r : ℝ) (W : Set (HypAmbient n))
      (φ : EuclideanSpace ℝ (Fin n) → DeSitterAmbient n)
      (φH : EuclideanSpace ℝ (Fin n) → HypAmbient n)
      (θ : EuclideanSpace ℝ (Fin n) → EuclideanAmbient n)
      (θS : EuclideanSpace ℝ (Fin n) → Metric.sphere (0 : EuclideanAmbient n) 1)
      (f_loc : HypAmbient n → ℝ),
      0 < r ∧ IsOpen W ∧ p ∈ W ∧ W ∩ frontier K ⊆ φH '' Metric.closedBall 0 r ∧
      φH '' Metric.closedBall 0 r ⊆ frontier K ∧ ContinuousOn φH (Metric.closedBall 0 r) ∧
      ContDiffOn ℝ ⊤ φ (Metric.ball 0 (2 * r)) ∧ InjOn φ (Metric.ball 0 (2 * r)) ∧
      (∀ y ∈ Metric.ball 0 (2 * r),
        φ y ∈ TauCeti.hyperboloid (EuclideanAmbient n) ∧ (φH y).toHyperboloid.1 = φ y) ∧
      ContDiffOn ℝ ⊤ θ (Metric.ball 0 (2 * r)) ∧ InjOn θ (Metric.ball 0 (2 * r)) ∧
      (∀ y ∈ Metric.ball 0 (2 * r), ‖θ y‖ = 1 ∧ (θS y : EuclideanAmbient n) = θ y ∧
        θS y = gaussSphereMap K (φH y)) ∧
      (∀ y ∈ Metric.ball 0 (2 * r), 0 < lorentzGramDet (fderiv ℝ φ y) ∧
        (fderiv ℝ θ y).normDet / Real.sqrt (lorentzGramDet (fderiv ℝ φ y)) = J (φH y)) ∧
      Measurable f_loc ∧ ∀ q ∈ φH '' Metric.closedBall 0 r, f_loc q = J q := by
  intro J; obtain ⟨φ, ν, hc⟩ := hstrict.1.2.2 p hp
  obtain ⟨r₁, δ₁, U₁, Ψ, hr₁, hδ₁, _, hφd₁, hνd₁, hIso₁, huniq₁, hmem₁, hfr₁, hΨ_cd, hΨ_p,
    _, hΨ_fr, hunit₁⟩ := exists_hypChart_tubular_frontier hc
  have hgram_pos_ev : ∀ᶠ z in 𝓝 (0 : EuclideanSpace ℝ (Fin n)),
      0 < lorentzGramDet (fderiv ℝ φ z) :=
    ((continuous_lorentzGramDet n).continuousAt.comp
      (((hφd₁.contDiffAt (Metric.ball_mem_nhds 0 hr₁)).fderiv_right
        (by simp : (1 : WithTop ℕ∞) + 1 ≤ ⊤)).continuousAt)).eventually
      (by dsimp only [Function.comp_apply]; rw [lorentzGramDet_of_orthonormal hIso₁]
          exact Ioi_mem_nhds zero_lt_one)
  obtain ⟨ε, hε, hε_gram⟩ := Metric.eventually_nhds_iff.mp hgram_pos_ev
  let r : ℝ := min (r₁ / 3) (ε / 3)
  have hr : 0 < r := lt_min (by positivity) (by positivity)
  have h2r_r₁ : 2 * r ≤ r₁ := by have := min_le_left (r₁ / 3) (ε / 3); linarith
  have h2r_ε : 2 * r < ε := by have := min_le_right (r₁ / 3) (ε / 3); linarith
  have hsub₁ : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (2 * r) ⊆ Metric.ball 0 r₁ :=
    Metric.ball_subset_ball h2r_r₁
  let φH : EuclideanSpace ℝ (Fin n) → HypAmbient n := fun y ↦
    (HyperbolicSpace.homeomorphEuclidean (n + 1) (-1)).symm (φ y).2
  have hφH_eq : ∀ y ∈ Metric.ball 0 r₁, (φH y).toHyperboloid.1 = φ y := fun y hy ↦ by
    have h2 : φH y = hypOfMem (φ y) (hunit₁ y hy).1 := by
      dsimp only [φH]; rw [show (φ y).2 = HyperbolicSpace.homeomorphEuclidean (n + 1) (-1)
          (hypOfMem (φ y) (hunit₁ y hy).1) by
        rw [HyperbolicSpace.homeomorphEuclidean_apply, coe_toHyperboloid_hypOfMem],
        Homeomorph.symm_apply_apply]
    rw [h2]; exact coe_toHyperboloid_hypOfMem (hunit₁ y hy).1
  have hφ_inj : InjOn φ (Metric.ball 0 (2 * r)) := fun y₁ hy₁ y₂ hy₂ h ↦ by
    have hxU := (hmem₁ y₁ (hsub₁ hy₁) 0 ⟨neg_lt_zero.mpr hδ₁, hδ₁⟩ (φH y₁)
      (by rw [hφH_eq y₁ (hsub₁ hy₁), Real.cosh_zero, Real.sinh_zero, one_smul, zero_smul,
        add_zero])).1
    obtain ⟨_, _, hq_u⟩ := huniq₁ (φH y₁) hxU
    exact congrArg Prod.fst <|
      (hq_u (y₁, 0) ⟨⟨hsub₁ hy₁, neg_lt_zero.mpr hδ₁, hδ₁⟩, by
        rw [hφH_eq y₁ (hsub₁ hy₁), Real.cosh_zero, Real.sinh_zero, one_smul, zero_smul,
          add_zero]⟩).trans
      (hq_u (y₂, 0) ⟨⟨hsub₁ hy₂, neg_lt_zero.mpr hδ₁, hδ₁⟩, by
        rw [hφH_eq y₁ (hsub₁ hy₁), h, Real.cosh_zero, Real.sinh_zero, one_smul, zero_smul,
          add_zero]⟩).symm
  have hφH_fr : ∀ y ∈ Metric.ball 0 r₁, φH y ∈ frontier K := fun y hy ↦ by
    rw [show φH y = hypOfMem (φ y) (hunit₁ y hy).1 from
      hypAmbient_ext_toHyperboloid ((hφH_eq y hy).trans (coe_toHyperboloid_hypOfMem _).symm)]
    exact hfr₁ y hy (hunit₁ y hy).1
  have hgram_pos : ∀ y ∈ Metric.ball 0 (2 * r), 0 < lorentzGramDet (fderiv ℝ φ y) := fun y hy ↦
    hε_gram (by rw [dist_zero_right]; exact (mem_ball_zero_iff.mp hy).trans h2r_ε)
  let θ : EuclideanSpace ℝ (Fin n) → EuclideanAmbient n := fun y ↦ ‖(ν y).2‖⁻¹ • (ν y).2
  let θS : EuclideanSpace ℝ (Fin n) → Metric.sphere (0 : EuclideanAmbient n) 1 :=
    fun y ↦ gaussSphereMap K (φH y)
  have hν_eq : ∀ y ∈ Metric.ball 0 (2 * r), hypUnitNormal K (φH y) = ν y := fun y hy ↦ by
    obtain ⟨_, _, _, hnorm⟩ := isHypBoundaryChart_shift hδ₁ hφd₁ hνd₁ hunit₁
      (fun z hz s hs x hx ↦ (hmem₁ z hz s hs x hx).2) (hsub₁ hy)
      (injective_of_lorentzGramDet_ne_zero (hgram_pos y hy).ne')
    have hof : φH y = hypOfMem (φ y) (hunit₁ y (hsub₁ hy)).1 :=
      hypAmbient_ext_toHyperboloid
        ((hφH_eq y (hsub₁ hy)).trans (coe_toHyperboloid_hypOfMem _).symm)
    rw [hof, hnorm]
  have hν_snd_ne : ∀ y ∈ Metric.ball 0 (2 * r), (ν y).2 ≠ 0 := fun y hy ↦ by
    rw [← hν_eq y hy]
    exact hypUnitNormal_snd_ne_zero_of_chart (hstrict.1.2.2 (φH y) (hφH_fr y (hsub₁ hy)))
  have hθ_cd : ContDiffOn ℝ ⊤ θ (Metric.ball 0 (2 * r)) := fun y hy ↦
    ((((contDiff_snd.comp_contDiffOn (hνd₁.mono hsub₁)).contDiffAt
      (isOpen_ball.mem_nhds hy)).norm ℝ (hν_snd_ne y hy)).inv
      (norm_ne_zero_iff.mpr (hν_snd_ne y hy))).smul
      ((contDiff_snd.comp_contDiffOn (hνd₁.mono hsub₁)).contDiffAt
        (isOpen_ball.mem_nhds hy)) |>.contDiffWithinAt
  have hθS_val : ∀ y ∈ Metric.ball 0 (2 * r), (θS y : EuclideanAmbient n) = θ y := fun y hy ↦ by
    dsimp only [θS, θ]
    rw [coe_gaussSphereMap_of_ne (by rw [hν_eq y hy]; exact hν_snd_ne y hy), hν_eq y hy]
  have hbij := bijOn_gaussSphereMap_of_dual hstrict hconv hρ hsupp hdual
  have hθ_inj : InjOn θ (Metric.ball 0 (2 * r)) := fun y₁ hy₁ y₂ hy₂ h ↦ by
    have hp_eq := hbij.injOn (hφH_fr y₁ (hsub₁ hy₁)) (hφH_fr y₂ (hsub₁ hy₂))
      (Subtype.ext (by rw [hθS_val y₁ hy₁, hθS_val y₂ hy₂, h]))
    exact hφ_inj hy₁ hy₂ (by rw [← hφH_eq y₁ (hsub₁ hy₁), ← hφH_eq y₂ (hsub₁ hy₂), hp_eq])
  have hjac_eq : ∀ y ∈ Metric.ball 0 (2 * r),
      (fderiv ℝ θ y).normDet / Real.sqrt (lorentzGramDet (fderiv ℝ φ y)) = J (φH y) := fun y hy ↦ by
    have hq_fr := hφH_fr y (hsub₁ hy)
    obtain ⟨θ', hθ'⟩ := hdual.1 (φH y) hq_fr
    rw [(gaussSphereMap_eq_of_deSitterCoordPt hθ').symm] at hθ'
    obtain ⟨q', hq'_fr, hq'_eq⟩ := hdual.2 (θS y)
    have hq'_eq_q : q' = φH y := injOn_hypUnitNormal_of_strictConvex hstrict hconv hq'_fr hq_fr
      ((hypUnitNormal_eq_deSitterCoordPt_of_dual hstrict hρ hsupp hq'_fr hq'_eq).trans hθ')
    have h2 : hypOfMem (φ y) (hunit₁ y (hsub₁ hy)).1 = φH y :=
      hypAmbient_ext_toHyperboloid ((coe_toHyperboloid_hypOfMem _).trans (hφH_eq y (hsub₁ hy)).symm)
    have hres := (normDet_sphereMap_lorentz_div_gram hδ₁ hφd₁ hνd₁ hunit₁
      (fun z hz s hs x hx ↦ (hmem₁ z hz s hs x hx).2) (hsub₁ hy)
      (injective_of_lorentzGramDet_ne_zero (hgram_pos y hy).ne') hρ
      (by rw [← hν_eq y hy, hθ'])
      (by rw [← hφH_eq y (hsub₁ hy), ← hq'_eq_q, hq'_eq]; simp [θS, hq'_eq_q])
      (by rw [h2]; exact hstrict.2 (φH y) hq_fr)).2
    rwa [h2] at hres
  have hcontH := HyperbolicSpace.continuous_coe_toHyperboloid (n + 1) (-1)
  have hW_ev : ∀ᶠ x in 𝓝 p, x ∈ frontier K → x ∈ φH '' Metric.closedBall 0 r := by
    have hball_r : ∀ᶠ x in 𝓝 p,
        (Ψ (x.toHyperboloid : DeSitterAmbient n)).1.1 ∈ Metric.ball 0 r :=
      ((continuousAt_fst.comp continuousAt_fst).comp
        (ContinuousAt.comp (g := Ψ) (f :=
          fun x : HypAmbient n ↦ (x.toHyperboloid : DeSitterAmbient n))
          hΨ_cd.continuousAt hcontH.continuousAt)).eventually
        (by dsimp only [Function.comp_apply]; rw [hΨ_p]; exact Metric.ball_mem_nhds 0 hr)
    filter_upwards [hΨ_fr, hball_r] with x hx_fr hx_ball hx_mem
    refine ⟨(Ψ (x.toHyperboloid : DeSitterAmbient n)).1.1, Metric.ball_subset_closedBall hx_ball,
      ?_⟩
    exact hypAmbient_ext_toHyperboloid ((hφH_eq _ (hsub₁ (Metric.ball_subset_ball (by linarith)
      hx_ball))).trans (hx_fr hx_mem).2.2.symm)
  obtain ⟨B, hB_nhds, hB_sub⟩ := eventually_iff_exists_mem.mp hW_ev
  obtain ⟨W, hW_sub, hW_open, hpW⟩ := _root_.mem_nhds_iff.mp hB_nhds
  have hcb_sub : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r ⊆ Metric.ball 0 (2 * r) :=
    Metric.closedBall_subset_ball (by linarith)
  have hφH_cont : ContinuousOn φH (Metric.closedBall 0 r) :=
    (HyperbolicSpace.homeomorphEuclidean (n + 1) (-1)).symm.continuous.comp_continuousOn
      ((contDiff_snd.comp_contDiffOn (hφd₁.mono hsub₁)).continuousOn.mono hcb_sub)
  have hφH_inj_cb : InjOn φH (Metric.closedBall 0 r) := fun y₁ hy₁ y₂ hy₂ h ↦
    hφ_inj (hcb_sub hy₁) (hcb_sub hy₂)
      (by rw [← hφH_eq y₁ (hsub₁ (hcb_sub hy₁)), ← hφH_eq y₂ (hsub₁ (hcb_sub hy₂)), h])
  have : CompactSpace (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall 0 r)
  let hHomeo : Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r ≃ₜ
      (φH '' Metric.closedBall 0 r) :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.Set.imageOfInjOn φH _ hφH_inj_cb)
      ((continuousOn_iff_continuous_domRestrict.mp hφH_cont).codRestrict
        fun y ↦ mem_image_of_mem φH y.2)
  let g_y : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun y ↦ (fderiv ℝ θ y).normDet / Real.sqrt (lorentzGramDet (fderiv ℝ φ y))
  have hg_meas : Measurable g_y :=
    (ContinuousLinearMap.continuous_normDet.measurable.comp (measurable_fderiv ℝ θ)).div
      ((continuous_lorentzGramDet n).measurable.comp (measurable_fderiv ℝ φ)).sqrt
  classical
  let invH : HypAmbient n → EuclideanSpace ℝ (Fin n) := fun q ↦
    if hq : q ∈ φH '' Metric.closedBall 0 r then (hHomeo.symm ⟨q, hq⟩).1 else 0
  have hinv_meas : Measurable invH :=
    measurable_of_continuousOn_closed
      ((isCompact_closedBall 0 r).image_of_continuousOn hφH_cont).isClosed
      (continuousOn_iff_continuous_domRestrict.mpr
        ((continuous_subtype_val.comp hHomeo.symm.continuous).congr fun q ↦ by
          change (hHomeo.symm q).1 = invH q.1; dsimp only [invH]; rw [dite_eq_left q.2]))
      (fun q hq ↦ dite_eq_right hq)
  refine ⟨r, W, φ, φH, θ, θS, g_y ∘ invH, hr, hW_open, hpW,
    fun x ⟨hxW, hxfr⟩ ↦ hB_sub x (hW_sub hxW) hxfr,
    fun _ ⟨y, hy, hyEq⟩ ↦ hyEq ▸ hφH_fr y (hsub₁ (hcb_sub hy)), hφH_cont,
    hφd₁.mono hsub₁, hφ_inj, fun y hy ↦ ⟨(hunit₁ y (hsub₁ hy)).1, hφH_eq y (hsub₁ hy)⟩,
    hθ_cd, hθ_inj, fun y hy ↦ ⟨by rw [← hθS_val y hy]; exact norm_eq_of_mem_sphere _,
      hθS_val y hy, rfl⟩,
    fun y hy ↦ ⟨hgram_pos y hy, hjac_eq y hy⟩, hg_meas.comp hinv_meas, fun q hq ↦ ?_⟩
  rcases hq with ⟨y, hy, rfl⟩
  have hinv_eq : invH (φH y) = y := by
    simp only [invH, mem_image_of_mem φH hy, ↓reduceDIte]
    exact congrArg Subtype.val (hHomeo.symm_apply_apply ⟨y, hy⟩)
  change g_y (invH (φH y)) = J (φH y); rw [hinv_eq]; exact hjac_eq y (hcb_sub hy)

private lemma map_withDensity_and_measurable_jac {n : ℕ} {K : Set (HypAmbient n)}
    (hstrict : IsHypStrictConvex K) (hconv : IsHyperbolicConvex K)
    {ρ : Metric.sphere (0 : EuclideanAmbient n) 1 → ℝ} (hρ : IsSmoothDeSitterGraph ρ)
    (hsupp : ∀ x ∈ K, ∀ θ,
      TauCeti.lorentzForm (x.toHyperboloid : DeSitterAmbient n) (deSitterCoordPt (ρ θ) θ) ≤ 0)
    (hdual : (∀ p ∈ frontier K, ∃ θ, deSitterCoordPt (ρ θ) θ = hypUnitNormal K p) ∧
      (∀ θ, ∃ p ∈ frontier K,
        (p.toHyperboloid : DeSitterAmbient n) = deSitterGraphUnitNormal ρ θ)) :
    let J : HypAmbient n → ℝ := fun p ↦
      (Real.cosh (ρ (gaussSphereMap K p)) ^ n)⁻¹ * (deSitterTilt ρ (gaussSphereMap K p))⁻¹ *
        ∏ i : Fin n, hypPrincipalCurvatures K p i
    Measurable J ∧
      (((μHE[n] : Measure (HypAmbient n)).restrict (frontier K)).withDensity
        (fun p ↦ ENNReal.ofReal (J p))).map (gaussSphereMap K) =
        (volume : Measure (EuclideanAmbient n)).toSphere := by
  classical
  intro J
  have hloc := fun (p : frontier K) ↦ hypFrontier_local_chart_jac hstrict hconv hρ hsupp hdual p.2
  choose r W φ φH θ θS f_loc hr hW_open hpW hW_sub hC_sub hφH_cont hφd hφ_inj hφ_prop hθd hθ_inj
    hθ_prop hjac hf_meas hf_eq using hloc
  have hfr_cpt : IsCompact (frontier K) :=
    hstrict.1.1.of_isClosed_subset isClosed_frontier hstrict.1.1.isClosed.frontier_subset
  obtain ⟨F, hF_cov⟩ := hfr_cpt.elim_finite_subcover (fun p : frontier K ↦ W p) hW_open
    (fun p hp ↦ mem_iUnion.mpr ⟨⟨p, hp⟩, hpW ⟨p, hp⟩⟩)
  let eF : Fin F.card ≃ F := F.equivFin.symm
  let idx (i : Fin F.card) : frontier K := (eF i).1
  let C (i : Fin F.card) : Set (HypAmbient n) := φH (idx i) '' Metric.closedBall 0 (r (idx i))
  let E (i : Fin F.card) : Set (HypAmbient n) := C i \ ⋃ (k : Fin F.card) (_ : k < i), C k
  have hC_meas : ∀ i, MeasurableSet (C i) := fun i ↦
    ((isCompact_closedBall 0 (r (idx i))).image_of_continuousOn
      (hφH_cont (idx i))).isClosed.measurableSet
  have hE_meas : ∀ i, MeasurableSet (E i) := fun i ↦
    (hC_meas i).diff (MeasurableSet.iUnion fun k ↦ MeasurableSet.iUnion fun _ ↦ hC_meas k)
  have hE_disj : Pairwise (Disjoint on E) := fun i j hij ↦ Set.disjoint_left.mpr fun x hxi hxj ↦ by
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact hxj.2 (mem_iUnion₂.mpr ⟨i, hlt, hxi.1⟩)
    · exact hxi.2 (mem_iUnion₂.mpr ⟨j, hgt, hxj.1⟩)
  have hE_union : (⋃ i : Fin F.card, E i) = frontier K := by
    ext x; refine ⟨fun ⟨_, ⟨i, rfl⟩, hx⟩ ↦ hC_sub (idx i) hx.1, fun hx ↦ ?_⟩
    obtain ⟨p, hpF, hxWp⟩ := mem_iUnion₂.mp (hF_cov hx)
    let Sx : Finset (Fin F.card) := Finset.univ.filter fun i ↦ x ∈ C i
    have hSx_ne : Sx.Nonempty := ⟨eF.symm ⟨p, hpF⟩, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by simpa [idx, C] using hW_sub p ⟨hxWp, hx⟩⟩⟩
    refine mem_iUnion.mpr ⟨Sx.min' hSx_ne, (Finset.mem_filter.mp (Finset.min'_mem Sx hSx_ne)).2,
      fun hmem ↦ ?_⟩
    rcases mem_iUnion₂.mp hmem with ⟨k, hlt, hxk⟩
    exact not_le_of_gt hlt (Finset.min'_le Sx k (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hxk⟩))
  have hJ_meas : Measurable J := by
    let θ₀ : Metric.sphere (0 : EuclideanAmbient n) 1 :=
      ⟨(EuclideanSpace.basisFun (Fin (n + 1)) ℝ) 0,
        mem_sphere_zero_iff_norm.mpr ((EuclideanSpace.basisFun (Fin (n + 1)) ℝ).orthonormal.1 0)⟩
    let c₀ : ℝ := (Real.cosh (ρ θ₀) ^ n)⁻¹ * (deSitterTilt ρ θ₀)⁻¹ * ∏ _i : Fin n, (0 : ℝ)
    have hJ_eq : J = fun q ↦ if q ∈ frontier K then
        ∑ i : Fin F.card, (E i).indicator (f_loc (idx i)) q else c₀ := by
      ext q; split_ifs with hq
      · rw [← hE_union] at hq; obtain ⟨i, hi⟩ := mem_iUnion.mp hq
        rw [Finset.sum_eq_single i (fun j _ hji ↦ indicator_of_notMem
          (fun hj ↦ Set.disjoint_left.mp (hE_disj hji) hj hi) _)
          (fun hi' ↦ absurd (Finset.mem_univ i) hi'), indicator_of_mem hi, hf_eq (idx i) q hi.1]
      · have hν0 : hypUnitNormal K q = 0 := dite_eq_right (not_exists_chart_of_notMem_frontier hq)
        have hκ0 : hypPrincipalCurvatures K q = 0 :=
          dite_eq_right (not_exists_chart_of_notMem_frontier hq)
        have hgs : gaussSphereMap K q = θ₀ :=
          gaussSphereMap_eq_default_of_snd_zero (by rw [hν0]; rfl)
        simp only [J, c₀, hκ0, Pi.zero_apply, hgs]
    rw [hJ_eq]
    exact Measurable.ite isClosed_frontier.measurableSet
      (Finset.measurable_sum _ fun i _ ↦ (hf_meas (idx i)).indicator (hE_meas i)) measurable_const
  refine ⟨hJ_meas, Measure.ext fun S hS ↦ ?_⟩
  have hg_meas := measurable_gaussSphereMap_of_smooth hstrict.1
  have hbij := bijOn_gaussSphereMap_of_dual hstrict hconv hρ hsupp hdual
  rw [Measure.map_apply hg_meas hS, withDensity_apply _ (hS.preimage hg_meas),
    Measure.restrict_restrict (hS.preimage hg_meas), ← hE_union, inter_iUnion,
    lintegral_iUnion (fun i ↦ (hS.preimage hg_meas).inter (hE_meas i))
      (fun i j hij ↦ (hE_disj hij).mono inter_subset_right inter_subset_right)]
  have hpiece : ∀ i : Fin F.card,
      ∫⁻ p in gaussSphereMap K ⁻¹' S ∩ E i, ENNReal.ofReal (J p)
          ∂(μHE[n] : Measure (HypAmbient n)) =
        (volume : Measure (EuclideanAmbient n)).toSphere (S ∩ gaussSphereMap K '' E i) := by
    intro i; let p := idx i
    let φH_ext : EuclideanSpace ℝ (Fin n) → HypAmbient n :=
      fun y ↦ if y ∈ Metric.closedBall 0 (r p) then φH p y else p.1
    have hφH_ext_eq : ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (r p),
        φH_ext y = φH p y := fun y hy ↦ ite_eq_left_iff.mpr fun h ↦ absurd hy h
    have hφH_meas : Measurable φH_ext :=
      measurable_of_continuousOn_closed isClosed_closedBall
        ((hφH_cont p).congr fun y hy ↦ hφH_ext_eq y hy)
        (fun y hy ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hy)
    let A : Set (EuclideanSpace ℝ (Fin n)) :=
      Metric.closedBall 0 (r p) ∩ φH_ext ⁻¹' (gaussSphereMap K ⁻¹' S ∩ E i)
    have hA_meas : MeasurableSet A := isClosed_closedBall.measurableSet.inter
      (((hS.preimage hg_meas).inter (hE_meas i)).preimage hφH_meas)
    have hφH_A : φH p '' A = gaussSphereMap K ⁻¹' S ∩ E i := by
      ext q; constructor
      · rintro ⟨y, ⟨hy_cb, hy_in⟩, rfl⟩
        rw [mem_preimage, hφH_ext_eq y hy_cb] at hy_in; exact hy_in
      · intro hq; obtain ⟨y, hy_cb, rfl⟩ := hq.2.1
        refine ⟨y, ⟨hy_cb, ?_⟩, rfl⟩
        rw [mem_preimage, hφH_ext_eq y hy_cb]; exact hq
    have hθS_A : θS p '' A = S ∩ gaussSphereMap K '' E i := by
      ext u; constructor
      · rintro ⟨y, ⟨hy_cb, hy_in⟩, rfl⟩
        rw [mem_preimage, hφH_ext_eq y hy_cb] at hy_in
        rw [(hθ_prop p y (Metric.closedBall_subset_ball (by linarith [hr p]) hy_cb)).2.2]
        exact ⟨hy_in.1, φH p y, hy_in.2, rfl⟩
      · rintro ⟨huS, q, hqE, rfl⟩; obtain ⟨y, hy_cb, rfl⟩ := hqE.1
        refine ⟨y, ⟨hy_cb, ?_⟩,
          (hθ_prop p y (Metric.closedBall_subset_ball (by linarith [hr p]) hy_cb)).2.2⟩
        rw [mem_preimage, hφH_ext_eq y hy_cb]; exact ⟨huS, hqE⟩
    rw [← hφH_A, lintegral_image_hypChart (hr p) (by linarith [hr p]) (hφd p) (hφ_inj p)
      (fun y hy ↦ (hφ_prop p y hy).1) (fun y hy ↦ (hφ_prop p y hy).2) hA_meas inter_subset_left
      hJ_meas.ennreal_ofReal]
    have hsp := lintegral_image_sphereTarget (hr p) (by linarith [hr p]) (hθd p) (hθ_inj p)
      (fun y hy ↦ (hθ_prop p y hy).1) (fun y hy ↦ (hθ_prop p y hy).2.1) hA_meas inter_subset_left
      (f := fun _ ↦ (1 : ℝ≥0∞)) measurable_const
    rw [hθS_A, setLIntegral_one] at hsp
    rw [hsp]; refine setLIntegral_congr_fun hA_meas fun y hy ↦ ?_
    obtain ⟨hgpos, hjac_y⟩ := hjac p y (Metric.closedBall_subset_ball (by linarith [hr p]) hy.1)
    dsimp only [J] at hjac_y ⊢
    rw [one_mul, ← hjac_y, ← ENNReal.ofReal_mul (div_nonneg (fderiv ℝ (θ p) y).normDet_nonneg
      (Real.sqrt_nonneg _)), div_mul_cancel₀ _ (Real.sqrt_pos.mpr hgpos).ne']
  simp_rw [hpiece]
  have hS_union : (⋃ i : Fin F.card, S ∩ gaussSphereMap K '' E i) = S := by
    rw [← inter_iUnion, ← image_iUnion, hE_union, hbij.image_eq, inter_univ]
  have hS_disj : Pairwise (Disjoint on fun i : Fin F.card ↦ S ∩ gaussSphereMap K '' E i) :=
    fun i j hij ↦ Set.disjoint_left.mpr fun u ⟨_, p₁, hp₁, h1⟩ ⟨_, p₂, hp₂, h2⟩ ↦
      Set.disjoint_left.mp (hE_disj hij) hp₁
        (by rwa [hbij.injOn (hC_sub (idx i) hp₁.1) (hC_sub (idx j) hp₂.1) (h1.trans h2.symm)])
  have hS_meas : ∀ i : Fin F.card, MeasurableSet (S ∩ gaussSphereMap K '' E i) := fun i ↦ by
    have : CompactSpace (frontier K) := isCompact_iff_compactSpace.mp hfr_cpt
    let hhe : frontier K ≃ₜ Metric.sphere (0 : EuclideanAmbient n) 1 :=
      Continuous.homeoOfEquivCompactToT2 (f := hbij.equiv.trans (Equiv.Set.univ _))
        (continuousOn_iff_continuous_domRestrict.mp
          (continuousOn_gaussSphereMap_of_strictConvex hstrict.1))
    refine hS.inter ?_
    rw [show gaussSphereMap K '' E i = hhe '' (((↑) : frontier K → HypAmbient n) ⁻¹' E i) by
      ext u; constructor
      · rintro ⟨p, hp, rfl⟩; exact ⟨⟨p, hC_sub (idx i) hp.1⟩, hp, rfl⟩
      · rintro ⟨⟨p, _⟩, hpE, rfl⟩; exact ⟨p, hpE, rfl⟩]
    exact hhe.toMeasurableEquiv.measurableSet_image.mpr
      ((hE_meas i).preimage measurable_subtype_coe)
  rw [← measure_iUnion hS_disj hS_meas, hS_union]

/-- **Global Gauss-map pushforward measure identity**: pushing forward the $n$-dimensional
Hausdorff measure on `frontier K` weighted by the Gauss-map Jacobian density
`(cosh (ρ (gaussSphereMap K p)) ^ n)⁻¹ * (deSitterTilt ρ (gaussSphereMap K p))⁻¹ * ∏ i, κ_i(p)`
along `gaussSphereMap K` yields the canonical spherical measure `volume.toSphere` on $S^n$. -/
theorem map_withDensity_hypFrontier_eq_toSphere {n : ℕ} {K : Set (HypAmbient n)}
    (hstrict : IsHypStrictConvex K) (hconv : IsHyperbolicConvex K)
    {ρ : Metric.sphere (0 : EuclideanAmbient n) 1 → ℝ} (hρ : IsSmoothDeSitterGraph ρ)
    (hsupp : ∀ x ∈ K, ∀ θ,
      TauCeti.lorentzForm (x.toHyperboloid : DeSitterAmbient n) (deSitterCoordPt (ρ θ) θ) ≤ 0)
    (hdual : (∀ p ∈ frontier K, ∃ θ, deSitterCoordPt (ρ θ) θ = hypUnitNormal K p) ∧
      (∀ θ, ∃ p ∈ frontier K,
        (p.toHyperboloid : DeSitterAmbient n) = deSitterGraphUnitNormal ρ θ)) :
    (((μHE[n] : Measure (HypAmbient n)).restrict (frontier K)).withDensity (fun p ↦
      ENNReal.ofReal ((Real.cosh (ρ (gaussSphereMap K p)) ^ n)⁻¹ *
        (deSitterTilt ρ (gaussSphereMap K p))⁻¹ *
        ∏ i : Fin n, hypPrincipalCurvatures K p i))).map (gaussSphereMap K) =
      (volume : Measure (EuclideanAmbient n)).toSphere :=
  (map_withDensity_and_measurable_jac hstrict hconv hρ hsupp hdual).2

private lemma integral_withDensity_ofReal_eq_mul {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {w g : α → ℝ} (hw_meas : Measurable w) (hg_meas : Measurable g)
    (hw_nn : ∀ᵐ x ∂μ, 0 ≤ w x) :
    ∫ x, g x ∂(μ.withDensity (fun x ↦ ENNReal.ofReal (w x))) = ∫ x, w x * g x ∂μ := by
  have hofReal : ∀ h : α → ℝ, Measurable h →
      ∫⁻ x, ENNReal.ofReal (h x) ∂(μ.withDensity (fun x ↦ ENNReal.ofReal (w x))) =
        ∫⁻ x, ENNReal.ofReal (w x * h x) ∂μ := fun h hh ↦ by
    rw [lintegral_withDensity_eq_lintegral_mul _ hw_meas.ennreal_ofReal hh.ennreal_ofReal]
    exact lintegral_congr_ae (hw_nn.mono fun x hx ↦ (ENNReal.ofReal_mul hx).symm)
  have hfin_iff : HasFiniteIntegral g (μ.withDensity (fun x ↦ ENNReal.ofReal (w x))) ↔
      HasFiniteIntegral (fun x ↦ w x * g x) μ := by
    simp only [HasFiniteIntegral, Real.eNorm_eq_ofReal_abs]
    rw [hofReal (fun x ↦ |g x|) (continuous_abs.measurable.comp hg_meas)]
    exact Eq.to_iff (congrArg (· < ⊤) (lintegral_congr_ae (hw_nn.mono fun x hx ↦ by
      dsimp only; rw [abs_mul, abs_of_nonneg hx])))
  have hint_iff : Integrable g (μ.withDensity (fun x ↦ ENNReal.ofReal (w x))) ↔
      Integrable (fun x ↦ w x * g x) μ :=
    ⟨fun h ↦ ⟨(hw_meas.mul hg_meas).aestronglyMeasurable, hfin_iff.mp h.2⟩,
      fun h ↦ ⟨hg_meas.aestronglyMeasurable, hfin_iff.mpr h.2⟩⟩
  by_cases hint : Integrable g (μ.withDensity (fun x ↦ ENNReal.ofReal (w x)))
  · rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hint,
      integral_eq_lintegral_pos_part_sub_lintegral_neg_part (hint_iff.mp hint),
      hofReal g hg_meas, hofReal (fun x ↦ -g x) hg_meas.neg]; simp only [mul_neg]
  · rw [integral_undef hint, integral_undef (fun h ↦ hint (hint_iff.mpr h))]

/-- **Global Gauss-map Bochner integral change of variables**: for any function
`f : S^n → ℝ` (no continuity or measurability assumption needed), integrating `f` against
`volume.toSphere` equals integrating `J p * f (gaussSphereMap K p)` over `frontier K` against
`μHE[n]`. -/
theorem integral_toSphere_eq_setIntegral_hypFrontier {n : ℕ} {K : Set (HypAmbient n)}
    (hstrict : IsHypStrictConvex K) (hconv : IsHyperbolicConvex K)
    {ρ : Metric.sphere (0 : EuclideanAmbient n) 1 → ℝ} (hρ : IsSmoothDeSitterGraph ρ)
    (hsupp : ∀ x ∈ K, ∀ θ,
      TauCeti.lorentzForm (x.toHyperboloid : DeSitterAmbient n) (deSitterCoordPt (ρ θ) θ) ≤ 0)
    (hdual : (∀ p ∈ frontier K, ∃ θ, deSitterCoordPt (ρ θ) θ = hypUnitNormal K p) ∧
      (∀ θ, ∃ p ∈ frontier K,
        (p.toHyperboloid : DeSitterAmbient n) = deSitterGraphUnitNormal ρ θ))
    (f : Metric.sphere (0 : EuclideanAmbient n) 1 → ℝ) :
    ∫ θ, f θ ∂(volume : Measure (EuclideanAmbient n)).toSphere =
      ∫ p in frontier K,
        ((Real.cosh (ρ (gaussSphereMap K p)) ^ n)⁻¹ *
          (deSitterTilt ρ (gaussSphereMap K p))⁻¹ *
          ∏ i : Fin n, hypPrincipalCurvatures K p i) * f (gaussSphereMap K p)
          ∂(μHE[n] : Measure (HypAmbient n)) := by
  let J : HypAmbient n → ℝ := fun p ↦
    (Real.cosh (ρ (gaussSphereMap K p)) ^ n)⁻¹ * (deSitterTilt ρ (gaussSphereMap K p))⁻¹ *
      ∏ i : Fin n, hypPrincipalCurvatures K p i
  obtain ⟨hJ_meas, hmap_eq⟩ := map_withDensity_and_measurable_jac hstrict hconv hρ hsupp hdual
  let μ_bd : Measure (HypAmbient n) := (μHE[n] : Measure (HypAmbient n)).restrict (frontier K)
  let μ_w : Measure (HypAmbient n) := μ_bd.withDensity (fun p ↦ ENNReal.ofReal (J p))
  have hg_meas := measurable_gaussSphereMap_of_smooth hstrict.1
  have hJ_pos_ae : ∀ᵐ p ∂μ_bd, 0 < J p :=
    (ae_restrict_mem isClosed_frontier.measurableSet).mono fun p hp ↦
      mul_pos (mul_pos (inv_pos.mpr (pow_pos (Real.cosh_pos _) n))
        (inv_pos.mpr (deSitterTilt_pos_aux hρ _))) (Finset.prod_pos fun i _ ↦ hstrict.2 p hp i)
  by_cases hfm : AEStronglyMeasurable f (volume : Measure (EuclideanAmbient n)).toSphere
  · have hfm_w : AEStronglyMeasurable f (μ_w.map (gaussSphereMap K)) := hmap_eq ▸ hfm
    obtain ⟨f₀, hf₀_sm, hf₀_ae⟩ := hfm
    have hf_ae_w : (fun p ↦ f (gaussSphereMap K p)) =ᵐ[μ_w] fun p ↦ f₀ (gaussSphereMap K p) :=
      ae_of_ae_map hg_meas.aemeasurable
        (show ∀ᵐ θ ∂(μ_w.map (gaussSphereMap K)), f θ = f₀ θ by rw [hmap_eq]; exact hf₀_ae)
    have hf_ae_bd : (fun p ↦ f (gaussSphereMap K p)) =ᵐ[μ_bd] fun p ↦ f₀ (gaussSphereMap K p) := by
      have hne_ae : ∀ᵐ p ∂μ_bd, ENNReal.ofReal (J p) ≠ 0 :=
        hJ_pos_ae.mono fun p hp ↦ (ENNReal.ofReal_pos.mpr hp).ne'
      obtain ⟨A, hA_sub, hA_meas, hA_zero⟩ := exists_measurable_superset_of_null hf_ae_w
      have hzero_ae := (setLIntegral_eq_zero_iff hA_meas hJ_meas.ennreal_ofReal).mp
        ((withDensity_apply _ hA_meas).symm.trans hA_zero)
      have hA_bd : μ_bd A = 0 := by
        rw [show A = {p | ¬ p ∉ A} by ext p; simp]
        exact ae_iff.mp (by filter_upwards [hne_ae, hzero_ae] with p hp_ne hpA hp_in
                            exact hp_ne (hpA hp_in))
      exact measure_mono_null hA_sub hA_bd
    rw [← hmap_eq, integral_map hg_meas.aemeasurable hfm_w, integral_congr_ae hf_ae_w]
    have hmul := integral_withDensity_ofReal_eq_mul hJ_meas (hf₀_sm.measurable.comp hg_meas)
      (hJ_pos_ae.mono fun _ h ↦ h.le)
    rw [show ∫ p, f₀ (gaussSphereMap K p) ∂μ_w = ∫ p, J p * f₀ (gaussSphereMap K p) ∂μ_bd from
      hmul]
    exact integral_congr_ae (hf_ae_bd.mono fun p hp ↦ by simp only [hp, J])
  · rw [integral_non_aestronglyMeasurable hfm]
    refine (integral_non_aestronglyMeasurable fun hJg_sm ↦ hfm ?_).symm
    have hg_sm : AEStronglyMeasurable (fun p ↦ f (gaussSphereMap K p)) μ_bd := by
      refine (hJ_meas.inv.aestronglyMeasurable.mul hJg_sm).congr (hJ_pos_ae.mono fun p hp ↦ ?_)
      change (J p)⁻¹ * (J p * f (gaussSphereMap K p)) = f (gaussSphereMap K p)
      exact inv_mul_cancel_left₀ hp.ne' _
    obtain ⟨g₀, hg₀_sm, hg₀_ae⟩ := hg_sm
    have hg₀_ae_w : (fun p ↦ f (gaussSphereMap K p)) =ᵐ[μ_w] g₀ :=
      (withDensity_absolutelyContinuous μ_bd _) hg₀_ae
    have hfr_cpt : IsCompact (frontier K) :=
      hstrict.1.1.of_isClosed_subset isClosed_frontier hstrict.1.1.isClosed.frontier_subset
    have : CompactSpace (frontier K) := isCompact_iff_compactSpace.mp hfr_cpt
    have hbij := bijOn_gaussSphereMap_of_dual hstrict hconv hρ hsupp hdual
    let hhe : frontier K ≃ₜ Metric.sphere (0 : EuclideanAmbient n) 1 :=
      Continuous.homeoOfEquivCompactToT2 (f := hbij.equiv.trans (Equiv.Set.univ _))
        (continuousOn_iff_continuous_domRestrict.mp
          (continuousOn_gaussSphereMap_of_strictConvex hstrict.1))
    let f₀ : Metric.sphere (0 : EuclideanAmbient n) 1 → ℝ := fun θ ↦ g₀ (hhe.symm θ).1
    refine ⟨f₀, (hg₀_sm.measurable.comp
      (continuous_subtype_val.comp hhe.symm.continuous).measurable).stronglyMeasurable, ?_⟩
    rw [← hmap_eq]
    obtain ⟨A, hA_sub, hA_meas, hA_zero⟩ := exists_measurable_superset_of_null hg₀_ae_w
    let B : Set (Metric.sphere (0 : EuclideanAmbient n) 1) :=
      hhe '' (((↑) : frontier K → HypAmbient n) ⁻¹' A)
    have hB_meas : MeasurableSet B :=
      hhe.toMeasurableEquiv.measurableSet_image.mpr (hA_meas.preimage measurable_subtype_coe)
    refine measure_mono_null (t := B) (fun θ (hθ : f θ ≠ f₀ θ) ↦ ?_) ?_
    · refine ⟨hhe.symm θ, hA_sub ?_, hhe.apply_symm_apply θ⟩
      change f (gaussSphereMap K (hhe.symm θ).1) ≠ g₀ (hhe.symm θ).1
      rwa [show gaussSphereMap K (hhe.symm θ).1 = θ from hhe.apply_symm_apply θ]
    · rw [Measure.map_apply hg_meas hB_meas, withDensity_apply _ (hB_meas.preimage hg_meas),
        Measure.restrict_restrict (hB_meas.preimage hg_meas)]
      have hsub : gaussSphereMap K ⁻¹' B ∩ frontier K ⊆ A ∩ frontier K := by
        rintro p ⟨⟨q, hqA, hqEq⟩, hp_fr⟩
        exact ⟨by rwa [← hbij.injOn q.2 hp_fr hqEq], hp_fr⟩
      exact le_antisymm ((lintegral_mono_set hsub).trans (by
        rw [← Measure.restrict_restrict hA_meas, ← withDensity_apply _ hA_meas]
        exact hA_zero.le)) bot_le

/-! ### 2. Hyperbolic–de Sitter Dual Flow Variation Identity -/

/-- **Hyperbolic–de Sitter dual flow variation identity**: along a smooth 1-parameter family of
strictly convex geodesically convex hyperbolic domains `K t` with polar dual spacelike de Sitter
graphs `ρ t`, if the dual principal curvatures of `KStar₀` at `θ` are the reciprocals (up to
permutation) of the hyperbolic principal curvatures of `K t₀` at the dual boundary point `p`, then
`ρ` is a smooth de Sitter family and for every `k ≤ n`,
$$\int_{S^n} E_{n-k}(\kappa^*) \, \partial_t \rho|_{t_0} \cosh^n \rho_{t_0} \, d\sigma_{S^n}
  = \int_{\partial K_{t_0}} E_k(\kappa) \, \langle \partial_t X|_{t_0}, \nu_{t_0} \rangle_L
    \, d\mathcal{H}^n.$$ -/
theorem hypDualFlowVariation_of_dual {n : ℕ} {I : Set ℝ} {t₀ : ℝ}
    {K : ℝ → Set (HypAmbient n)} {X : ℝ → DeSitterAmbient n → DeSitterAmbient n}
    (hfam : IsSmoothHypFamily I t₀ K X)
    (hstrict : ∀ t ∈ I, IsHypStrictConvex (K t) ∧ IsHyperbolicConvex (K t))
    {ρ : ℝ → Metric.sphere (0 : EuclideanAmbient n) 1 → ℝ}
    (hρ : ∀ t ∈ I, IsSmoothDeSitterGraph (ρ t))
    (hsupp : ∀ t ∈ I, ∀ x ∈ K t, ∀ θ,
      TauCeti.lorentzForm (x.toHyperboloid : DeSitterAmbient n) (deSitterCoordPt (ρ t θ) θ) ≤ 0)
    (hdual : ∀ t ∈ I,
      (∀ p ∈ frontier (K t), ∃ θ, deSitterCoordPt (ρ t θ) θ = hypUnitNormal (K t) p) ∧
      (∀ θ, ∃ p ∈ frontier (K t),
        (p.toHyperboloid : DeSitterAmbient n) = deSitterGraphUnitNormal (ρ t) θ))
    {KStar₀ : Set (DeSitterAmbient n)}
    (hcurv : ∀ p ∈ frontier (K t₀), ∀ θ,
      deSitterCoordPt (ρ t₀ θ) θ = hypUnitNormal (K t₀) p →
        ∃ σ : Equiv.Perm (Fin n), ∀ i,
          deSitterPrincipalCurvatures KStar₀ θ i = (hypPrincipalCurvatures (K t₀) p (σ i))⁻¹) :
    IsSmoothDeSitterFamily I ρ ∧
      ∀ k : ℕ, k ≤ n →
        ∫ θ : Metric.sphere (0 : EuclideanAmbient n) 1,
          normElemSymm (n - k) (deSitterPrincipalCurvatures KStar₀ θ) *
            (derivWithin (fun t ↦ ρ t θ) I t₀ * Real.cosh (ρ t₀ θ) ^ n)
          ∂(volume : Measure (EuclideanAmbient n)).toSphere =
        ∫ p in frontier (K t₀),
          normElemSymm k (hypPrincipalCurvatures (K t₀) p) *
            TauCeti.lorentzForm (derivWithin (fun t ↦ X t p.toHyperboloid) I t₀)
              (hypUnitNormal (K t₀) p)
          ∂(μHE[n] : Measure (HypAmbient n)) := by
  obtain ⟨hsmooth, hspeed⟩ := isSmoothDeSitterFamily_of_dualGaussMap hfam hstrict hρ hsupp hdual
  refine ⟨hsmooth, fun k hk ↦ ?_⟩
  rw [integral_toSphere_eq_setIntegral_hypFrontier (hstrict t₀ hfam.1).1 (hstrict t₀ hfam.1).2
    (hρ t₀ hfam.1) (hsupp t₀ hfam.1) (hdual t₀ hfam.1)]
  refine setIntegral_congr_fun isClosed_frontier.measurableSet fun p hp ↦ ?_
  obtain ⟨θ, hθ⟩ := (hdual t₀ hfam.1).1 p hp
  have hgs : gaussSphereMap (K t₀) p = θ := gaussSphereMap_eq_of_deSitterCoordPt hθ
  obtain ⟨σ, hσ⟩ := hcurv p hp θ hθ
  have hκ_pos : ∀ i : Fin n, 0 < hypPrincipalCurvatures (K t₀) p i :=
    (hstrict t₀ hfam.1).1.2 p hp
  have hκ_ne : ∀ i : Fin n, hypPrincipalCurvatures (K t₀) p i ≠ 0 := fun i ↦ (hκ_pos i).ne'
  have hcurv_eq : deSitterPrincipalCurvatures KStar₀ θ =
      fun i ↦ (hypPrincipalCurvatures (K t₀) p (σ i))⁻¹ := funext hσ
  have hsymm : normElemSymm (n - k) (deSitterPrincipalCurvatures KStar₀ θ) =
      normElemSymm k (hypPrincipalCurvatures (K t₀) p) /
        ∏ i : Fin n, hypPrincipalCurvatures (K t₀) p i := by
    rw [hcurv_eq, normElemSymm_comp_perm (n - k) (fun i ↦ (hypPrincipalCurvatures (K t₀) p i)⁻¹) σ,
      normElemSymm_sub_inv hk hκ_ne, normElemSymm_self]
  have hcosh_ne : Real.cosh (ρ t₀ θ) ^ n ≠ 0 := (pow_pos (Real.cosh_pos _) n).ne'
  have htilt_ne : deSitterTilt (ρ t₀) θ ≠ 0 := (deSitterTilt_pos_aux (hρ t₀ hfam.1) θ).ne'
  have hprod_ne : (∏ i : Fin n, hypPrincipalCurvatures (K t₀) p i) ≠ 0 :=
    (Finset.prod_pos fun i _ ↦ hκ_pos i).ne'
  rw [hgs, hsymm, hspeed p hp θ hθ]
  field_simp [hcosh_ne, htilt_ne, hprod_ne]

/-- **First variation of de Sitter coordinate-slab volume** (under standard Lean axioms): along a
smooth 1-parameter family of spacelike coordinate slabs `deSitterCoordSlab (ρ t)` on a convex real
interval `I` with `t₀ ∈ I`,
$\frac{\mathrm{d}}{\mathrm{d}t}\big|_{t_0} \mathrm{Vol}(K_t^*) =
  \int_{\mathbb{S}^n} (\partial_t \rho)(t_0, \theta)\,\cosh^n \rho(t_0, \theta)\,
  \mathrm{d}\theta$. -/
theorem hasDerivWithinAt_deSitterVol {n : ℕ} {I : Set ℝ} {t₀ : ℝ}
    (hI : Convex ℝ I) (ht₀ : t₀ ∈ I)
    {ρ : ℝ → Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ}
    (hfam : IsSmoothDeSitterFamily I ρ) :
    HasDerivWithinAt (fun t ↦ deSitterVol (deSitterCoordSlab (ρ t)))
      (∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
        derivWithin (fun t ↦ ρ t θ) I t₀ * Real.cosh (ρ t₀ θ) ^ n
        ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere) I t₀ := by
  let S := Metric.sphere (0 : EuclideanAmbient n) 1
  let μ : Measure S := (volume : Measure (EuclideanAmbient n)).toSphere
  by_cases hsub : I.Subsingleton
  · rw [hasDerivWithinAt_iff_tendsto_slope, Set.sdiff_eq_empty.mpr fun t ht ↦ hsub ht ht₀,
      nhdsWithin_empty]; exact tendsto_bot
  · obtain ⟨t₁, ht₁, hne₁⟩ := (Set.not_subsingleton_iff.mp hsub).exists_ne t₀
    have huniqI : UniqueDiffOn ℝ I := uniqueDiffOn_convex hI <| by
      have hlt : min t₀ t₁ < max t₀ t₁ := by
        rcases lt_or_gt_of_ne hne₁ with h | h <;> simp [h.le, h]
      exact ⟨(min t₀ t₁ + max t₀ t₁) / 2, mem_interior.mpr ⟨Ioo (min t₀ t₁) (max t₀ t₁),
        fun x hx ↦ hI.ordConnected.out (by cases min_cases t₀ t₁ <;> simp_all)
          (by cases max_cases t₀ t₁ <;> simp_all) (Ioo_subset_Icc_self hx),
        isOpen_Ioo, ⟨by linarith, by linarith⟩⟩⟩
    let D : Set (ℝ × EuclideanAmbient n) := I ×ˢ {x | x ≠ 0}
    let F : ℝ × EuclideanAmbient n → ℝ := fun q ↦ sphereRadialExt (ρ q.1) q.2
    have hF1 : ContDiffOn ℝ 1 F D := hfam.1.of_le le_top
    have hθ_ne : ∀ θ : S, (θ : EuclideanAmbient n) ≠ 0 := fun θ h0 ↦ by
      have h1 := mem_sphere_zero_iff_norm.mp θ.2; simp [h0] at h1
    have hF_eq : ∀ (t : ℝ) (θ : S), F (t, (θ : EuclideanAmbient n)) = ρ t θ := fun t θ ↦ by
      simp only [F, sphereRadialExt_def, hθ_ne θ, ↓reduceDIte]
      congr 1; exact Subtype.ext (by simp [mem_sphere_zero_iff_norm.mp θ.2])
    have hρ_d : ∀ t ∈ I, ∀ θ : S, HasDerivWithinAt (fun s ↦ ρ s θ)
        (fderivWithin ℝ F D (t, (θ : EuclideanAmbient n)) (1, 0)) I t := fun t ht θ ↦ by
      have hFd := (hF1.differentiableOn one_ne_zero (t, (θ : EuclideanAmbient n))
        ⟨ht, hθ_ne θ⟩).hasFDerivWithinAt
      have hline : HasDerivWithinAt (fun s : ℝ ↦ (s, (θ : EuclideanAmbient n))) (1, 0) I t :=
        (hasDerivWithinAt_id t I).prodMk (hasDerivWithinAt_const t I _)
      simpa only [Function.comp_def, hF_eq] using hFd.comp_hasDerivWithinAt t hline
        (fun s hs ↦ show (s, (θ : EuclideanAmbient n)) ∈ D from ⟨hs, hθ_ne θ⟩)
    let G : ℝ → ℝ := fun r ↦ ∫ u in (0 : ℝ)..r, Real.cosh u ^ n
    let g : ℝ → S → ℝ := fun t θ ↦ G (ρ t θ)
    let g' : ℝ → S → ℝ := fun t θ ↦
      fderivWithin ℝ F D (t, (θ : EuclideanAmbient n)) (1, 0) * Real.cosh (ρ t θ) ^ n
    have hg_d : ∀ t ∈ I, ∀ θ : S, HasDerivWithinAt (fun s ↦ g s θ) (g' t θ) I t := fun t ht θ ↦ by
      have hc : Continuous fun u : ℝ ↦ Real.cosh u ^ n := by fun_prop
      exact ((intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 _)
        (hc.stronglyMeasurableAtFilter volume (𝓝 _)) hc.continuousAt).comp_hasDerivWithinAt t
        (hρ_d t ht θ)).congr_deriv (mul_comm _ _)
    obtain ⟨a, b, hJsub, hJmem⟩ : ∃ a b : ℝ, Icc a b ⊆ I ∧ Icc a b ∈ 𝓝[I] t₀ := by
      by_cases hR : ∃ b ∈ I, t₀ < b
      · rcases hR with ⟨b, hbI, htb⟩
        by_cases hL : ∃ a ∈ I, a < t₀
        · rcases hL with ⟨a, haI, hat⟩
          exact ⟨a, b, fun x hx ↦ hI.ordConnected.out haI hbI hx, mem_nhdsWithin.mpr
            ⟨Ioo a b, isOpen_Ioo, ⟨hat, htb⟩, fun _ hx ↦ Ioo_subset_Icc_self hx.1⟩⟩
        · push Not at hL
          exact ⟨t₀, b, fun x hx ↦ hI.ordConnected.out ht₀ hbI hx,
            mem_nhdsWithin.mpr ⟨Iio b, isOpen_Iio, htb, fun x hx ↦ ⟨hL x hx.2, hx.1.le⟩⟩⟩
      · push Not at hR
        exact ⟨t₁, t₀, fun x hx ↦ hI.ordConnected.out ht₁ ht₀ hx, mem_nhdsWithin.mpr
          ⟨Ioi t₁, isOpen_Ioi, lt_of_le_of_ne (hR t₁ ht₁) hne₁, fun x hx ↦ ⟨hx.1.le, hR x hx.2⟩⟩⟩
    have hι_c : Continuous (fun p : ℝ × S ↦ (p.1, (p.2 : EuclideanAmbient n))) :=
      continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
    have hι_m : MapsTo (fun p : ℝ × S ↦ (p.1, (p.2 : EuclideanAmbient n)))
        (I ×ˢ (univ : Set S)) D := fun p hp ↦ ⟨hp.1, hθ_ne p.2⟩
    have hg'_c : ContinuousOn (fun p : ℝ × S ↦ g' p.1 p.2) (I ×ˢ (univ : Set S)) := by
      let ev := ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : EuclideanAmbient n))
      exact (ev.continuous.comp_continuousOn ((hF1.continuousOn_fderivWithin
        (huniqI.prod isOpen_ne.uniqueDiffOn) le_rfl).comp hι_c.continuousOn hι_m)).mul
        ((Real.continuous_cosh.comp_continuousOn ((hF1.continuousOn.comp hι_c.continuousOn
          hι_m).congr fun p _ ↦ (hF_eq p.1 p.2).symm)).pow n)
    obtain ⟨C, hC⟩ := ((isCompact_Icc.prod isCompact_univ).image_of_continuousOn
      (hg'_c.mono (prod_mono hJsub subset_rfl))).isBounded.subset_closedBall 0
    have hInt_g : ∀ t ∈ I, Integrable (g t) μ := fun t ht ↦
      Continuous.integrable_of_hasCompactSupport
        ((intervalIntegral.continuous_primitive (fun u v ↦ (by fun_prop : Continuous fun r : ℝ ↦
          Real.cosh r ^ n).intervalIntegrable u v) 0).comp (continuousOn_univ.mp
            ((hF1.continuousOn.comp (continuous_const.prodMk continuous_subtype_val).continuousOn
              fun θ _ ↦ ⟨ht, hθ_ne θ⟩).congr fun θ _ ↦ (hF_eq t θ).symm)))
        (HasCompactSupport.of_compactSpace _)
    have hvol_eq : ∀ t ∈ I, deSitterVol (deSitterCoordSlab (ρ t)) = ∫ θ : S, g t θ ∂μ :=
      fun t ht ↦ integral_congr_ae (Filter.Eventually.of_forall fun θ ↦ by
        simp only [g, G, deSitterRadialHeight_coordSlab (fun ψ ↦ ((hfam.2 t ht).2 ψ).1.le)])
    have hlim_eq : (∫ θ : S, derivWithin (fun t ↦ ρ t θ) I t₀ * Real.cosh (ρ t₀ θ) ^ n ∂μ) =
        ∫ θ : S, g' t₀ θ ∂μ := integral_congr_ae (Filter.Eventually.of_forall fun θ ↦ by
      simp only [g', (hρ_d t₀ ht₀ θ).derivWithin (huniqI t₀ ht₀)])
    rw [hasDerivWithinAt_iff_tendsto_slope, hlim_eq]
    refine Filter.Tendsto.congr' (by
      filter_upwards [self_mem_nhdsWithin] with t ht
      rw [slope_def_module, hvol_eq t ht.1, hvol_eq t₀ ht₀,
        ← integral_sub (hInt_g t ht.1) (hInt_g t₀ ht₀), ← integral_smul]; simp [slope_def_module])
      (MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ max C 0)
        (by filter_upwards [self_mem_nhdsWithin] with t ht
            exact (((hInt_g t ht.1).sub (hInt_g t₀ ht₀)).smul (t - t₀)⁻¹).aestronglyMeasurable)
        ?_ (integrable_const _) (Filter.Eventually.of_forall fun θ ↦
          hasDerivWithinAt_iff_tendsto_slope.mp (hg_d t₀ ht₀ θ)))
    have hJdiff : Icc a b \ {t₀} ∈ 𝓝[I \ {t₀}] t₀ := by
      rw [mem_nhdsWithin] at hJmem ⊢; rcases hJmem with ⟨U, hU, ht₀U, hsubU⟩
      exact ⟨U, hU, ht₀U, fun x hx ↦ ⟨hsubU ⟨hx.1, hx.2.1⟩, hx.2.2⟩⟩
    filter_upwards [hJdiff] with t ht
    refine Filter.Eventually.of_forall fun θ ↦ ?_
    have hbd := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s hs ↦ (hg_d s (hJsub hs) θ).mono hJsub) (fun s hs ↦ by
        have hmem : g' s θ ∈ closedBall (0 : ℝ) C :=
          hC (mem_image_of_mem (fun p : ℝ × S ↦ g' p.1 p.2) (Set.mk_mem_prod hs (mem_univ θ)))
        simpa [mem_closedBall, dist_zero_right] using hmem) (mem_of_mem_nhdsWithin ht₀ hJmem) ht.1
    rw [slope_def_module, norm_smul, norm_inv]
    calc ‖t - t₀‖⁻¹ * ‖g t θ - g t₀ θ‖ ≤ ‖t - t₀‖⁻¹ * (C * ‖t - t₀‖) := by gcongr
      _ = C := by
        rw [mul_comm C, inv_mul_cancel_left₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr ht.2))]
      _ ≤ max C 0 := le_max_left C 0

/-! ### 3. Domain Membership Persistence, HMCF Integrand Negativity, and Dual Volume Convergence -/

/-- Along any smooth 1-parameter family of spacelike de Sitter graphs `ρ t` on `I` with `t₀ ∈ I`,
the polar dual hyperbolic bodies `K t := deSitterHypDual (deSitterCoordSlab (ρ t))` satisfy
interior and exterior pointwise persistence in `𝓝[I] t₀`. -/
theorem nhdsWithin_mem_and_notMem_of_smoothDeSitterFamily {n : ℕ} {I : Set ℝ} {t₀ : ℝ}
    (ht₀ : t₀ ∈ I) {ρ : ℝ → Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ}
    (hfam : IsSmoothDeSitterFamily I ρ) :
    let K : ℝ → Set (HypAmbient n) := fun t ↦ deSitterHypDual (deSitterCoordSlab (ρ t))
    (∀ x ∈ interior (K t₀), ∀ᶠ t in 𝓝[I] t₀, x ∈ K t) ∧
      (∀ x ∈ (K t₀)ᶜ, ∀ᶠ t in 𝓝[I] t₀, x ∉ K t) := by
  intro K
  let S := Metric.sphere (0 : EuclideanAmbient n) 1
  have hmem_iff : ∀ t ∈ I, ∀ x : HypAmbient n, x ∈ K t ↔ ∀ θ : S,
      TauCeti.lorentzForm (x.toHyperboloid : DeSitterAmbient n)
        (deSitterCoordPt (ρ t θ) θ) ≤ 0 := by
    intro t ht x
    rw [mem_deSitterHypDual_iff]
    have hrad : deSitterRadialHeight (deSitterCoordSlab (ρ t)) = ρ t :=
      funext fun θ ↦ deSitterRadialHeight_coordSlab (fun ψ ↦ ((hfam.2 t ht).2 ψ).1.le) θ
    rw [hrad]
    refine ⟨fun h θ ↦ h _ ⟨θ, rfl⟩, fun h y ⟨θ, hy⟩ ↦ hy ▸ h θ⟩
  have hθ_ne : ∀ θ : S, (θ : EuclideanAmbient n) ≠ 0 := fun θ h0 ↦ by
    have h1 := mem_sphere_zero_iff_norm.mp θ.2; simp [h0] at h1
  have hι_cont : Continuous (fun q : ℝ × S ↦ (q.1, (q.2 : EuclideanAmbient n))) :=
    continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  have hι_maps : MapsTo (fun q : ℝ × S ↦ (q.1, (q.2 : EuclideanAmbient n)))
      (I ×ˢ (univ : Set S)) (I ×ˢ {x | x ≠ 0}) := fun q hq ↦ ⟨hq.1, hθ_ne q.2⟩
  have hρ_cont : ContinuousOn (fun q : ℝ × S ↦ ρ q.1 q.2) (I ×ˢ (univ : Set S)) :=
    (hfam.1.continuousOn.comp hι_cont.continuousOn hι_maps).congr fun q _ ↦
      (sphereRadialExt_of_mem_sphere (ρ q.1) q.2).symm
  have hcoord_cont : Continuous (fun p : ℝ × S ↦ deSitterCoordPt p.1 p.2) :=
    (Real.continuous_sinh.comp continuous_fst).prodMk
      ((Real.continuous_cosh.comp continuous_fst).smul (continuous_subtype_val.comp continuous_snd))
  have hg_cont : ∀ x : HypAmbient n, ContinuousOn (fun q : ℝ × S ↦
      TauCeti.lorentzForm (x.toHyperboloid : DeSitterAmbient n)
        (deSitterCoordPt (ρ q.1 q.2) q.2)) (I ×ˢ (univ : Set S)) := fun x ↦
    (TauCeti.lorentzForm (x.toHyperboloid : DeSitterAmbient n)).continuous.comp_continuousOn
      (hcoord_cont.comp_continuousOn (hρ_cont.prodMk continuousOn_snd))
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have hstrict : ∀ θ : S,
        TauCeti.lorentzForm (x.toHyperboloid : DeSitterAmbient n)
          (deSitterCoordPt (ρ t₀ θ) θ) < 0 := by
      intro θ
      have hle : TauCeti.lorentzForm (x.toHyperboloid : DeSitterAmbient n)
          (deSitterCoordPt (ρ t₀ θ) θ) ≤ 0 :=
        (hmem_iff t₀ ht₀ x).mp (interior_subset hx) θ
      refine lt_of_le_of_ne hle fun heq ↦ ?_
      let xh : DeSitterAmbient n := (x.toHyperboloid : DeSitterAmbient n)
      let y : DeSitterAmbient n := deSitterCoordPt (ρ t₀ θ) θ
      let γ : ℝ → DeSitterAmbient n := fun u ↦ Real.cosh u • xh + Real.sinh u • y
      let xγ : ℝ → HypAmbient n := fun u ↦
        (HyperbolicSpace.homeomorphEuclidean (n + 1) (-1)).symm (γ u).2
      have hxγ_cont : Continuous xγ :=
        (HyperbolicSpace.homeomorphEuclidean (n + 1) (-1)).symm.continuous.comp
          (continuous_snd.comp ((Real.continuous_cosh.smul continuous_const).add
            (Real.continuous_sinh.smul continuous_const)))
      have hxγ_0 : xγ 0 = x := by
        dsimp only [xγ, γ]
        rw [Real.cosh_zero, Real.sinh_zero, one_smul, zero_smul, add_zero,
          ← HyperbolicSpace.homeomorphEuclidean_apply x, Homeomorph.symm_apply_apply]
      have hfst_pos : ∀ᶠ u in 𝓝 (0 : ℝ), 0 < (γ u).1 :=
        ((continuous_fst.comp ((Real.continuous_cosh.smul continuous_const).add
          (Real.continuous_sinh.smul continuous_const))).continuousAt).eventually
          (Ioi_mem_nhds (by
            change 0 < (Real.cosh 0 • xh + Real.sinh 0 • y).1
            rw [Real.cosh_zero, Real.sinh_zero, one_smul, zero_smul, add_zero]
            exact (TauCeti.mem_hyperboloid.mp x.toHyperboloid.2).1))
      have hxγ_int : ∀ᶠ u in 𝓝 (0 : ℝ), xγ u ∈ interior (K t₀) :=
        hxγ_cont.continuousAt.eventually (by rw [hxγ_0]; exact isOpen_interior.mem_nhds hx)
      obtain ⟨δ, hδ, hδ_prop⟩ := Metric.eventually_nhds_iff.mp (hfst_pos.and hxγ_int)
      have hu_mem : dist (δ / 2) 0 < δ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]; exact half_lt_self hδ
      obtain ⟨hγ_pos, hxγ_mem⟩ := hδ_prop hu_mem
      have hxx : TauCeti.lorentzForm xh xh = -1 := by
        have hm := (TauCeti.mem_hyperboloid.mp x.toHyperboloid.2).2
        rw [TauCeti.minkowskiNormSq_def] at hm
        rw [TauCeti.lorentzForm_apply, real_inner_self_eq_norm_sq]; linarith
      have hyy : TauCeti.lorentzForm y y = 1 :=
        mem_deSitterSpace_iff.mp
          (deSitterCoordPt_mem_deSitterSpace (ρ t₀ θ) θ)
      have hγ_hyp : γ (δ / 2) ∈ TauCeti.hyperboloid (EuclideanAmbient n) := by
        refine TauCeti.mem_hyperboloid.mpr ⟨hγ_pos, ?_⟩
        have hlor : TauCeti.lorentzForm (γ (δ / 2)) (γ (δ / 2)) = -1 := by
          dsimp only [γ]
          have hxy : TauCeti.lorentzForm xh y = 0 := heq
          have hyx : TauCeti.lorentzForm y xh = 0 := by rw [TauCeti.lorentzForm_comm]; exact hxy
          simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hxx, hyy, hxy, hyx]
          linarith [Real.cosh_sq_sub_sinh_sq (δ / 2)]
        rw [TauCeti.minkowskiNormSq_def]
        rw [TauCeti.lorentzForm_apply, real_inner_self_eq_norm_sq] at hlor
        linarith
      have hxγ_coe : ((xγ (δ / 2)).toHyperboloid : DeSitterAmbient n) = γ (δ / 2) := by
        have hsnd : ((xγ (δ / 2)).toHyperboloid : DeSitterAmbient n).2 = (γ (δ / 2)).2 := by
          rw [← HyperbolicSpace.homeomorphEuclidean_apply (xγ (δ / 2))]
          exact (HyperbolicSpace.homeomorphEuclidean (n + 1) (-1)).apply_symm_apply _
        have hsq1 := hyp_time_sq (xγ (δ / 2))
        have hsq2 := (TauCeti.mem_hyperboloid.mp hγ_hyp).2
        rw [TauCeti.minkowskiNormSq_def] at hsq2
        have hfst_sq : ((xγ (δ / 2)).toHyperboloid : DeSitterAmbient n).1 ^ 2 =
            (γ (δ / 2)).1 ^ 2 := by
          rw [hsq1, hsnd]; linarith
        have hfst1 : 0 ≤ ((xγ (δ / 2)).toHyperboloid : DeSitterAmbient n).1 :=
          (TauCeti.mem_hyperboloid.mp (xγ (δ / 2)).toHyperboloid.2).1.le
        have hfst : ((xγ (δ / 2)).toHyperboloid : DeSitterAmbient n).1 = (γ (δ / 2)).1 :=
          (sq_eq_sq₀ hfst1 hγ_pos.le).mp hfst_sq
        exact Prod.ext hfst hsnd
      have hle_u := (hmem_iff t₀ ht₀ (xγ (δ / 2))).mp (interior_subset hxγ_mem) θ
      rw [hxγ_coe] at hle_u
      have hval : TauCeti.lorentzForm (γ (δ / 2)) y = Real.sinh (δ / 2) := by
        dsimp only [γ]
        have hxy : TauCeti.lorentzForm xh y = 0 := heq
        rw [map_add, add_apply, map_smul, map_smul, smul_apply, smul_apply,
          smul_eq_mul, smul_eq_mul, hxy, hyy, mul_zero, zero_add, mul_one]
      rw [hval] at hle_u
      exact absurd hle_u (not_le_of_gt (Real.sinh_pos_iff.mpr (half_pos hδ)))
    have hcov : ∀ θ : S, ∃ U ∈ 𝓝[I] t₀, ∃ V : Set S, IsOpen V ∧ θ ∈ V ∧
        ∀ t ∈ U, ∀ ψ ∈ V,
          TauCeti.lorentzForm (x.toHyperboloid : DeSitterAmbient n)
            (deSitterCoordPt (ρ t ψ) ψ) < 0 := by
      intro θ
      have hcwa := (hg_cont x).continuousWithinAt
        (⟨ht₀, mem_univ θ⟩ : (t₀, θ) ∈ I ×ˢ (univ : Set S))
      have hev : ∀ᶠ q in 𝓝[I] t₀ ×ˢ 𝓝 θ,
          TauCeti.lorentzForm (x.toHyperboloid : DeSitterAmbient n)
            (deSitterCoordPt (ρ q.1 q.2) q.2) < 0 := by
        have h1 := hcwa.eventually (Iio_mem_nhds (hstrict θ))
        rwa [nhdsWithin_prod_eq, nhdsWithin_univ] at h1
      obtain ⟨U, hU, V₀, hV₀, hUV⟩ := Filter.mem_prod_iff.mp hev
      obtain ⟨V, hV_sub, hV_open, hθV⟩ := _root_.mem_nhds_iff.mp hV₀
      exact ⟨U, hU, V, hV_open, hθV, fun t ht ψ hψ ↦ hUV (mk_mem_prod ht (hV_sub hψ))⟩
    choose U hU V hV_open hθV hUV using hcov
    have : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
    obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover V hV_open
      (fun θ _ ↦ mem_iUnion.mpr ⟨θ, hθV θ⟩)
    have hU_mem : (⋂ θ ∈ F, U θ) ∈ 𝓝[I] t₀ := (biInter_finset_mem F).mpr fun θ _ ↦ hU θ
    filter_upwards [self_mem_nhdsWithin, hU_mem] with t htI htU
    refine (hmem_iff t htI x).mpr fun ψ ↦ ?_
    obtain ⟨θ, θF, hψV⟩ := mem_iUnion₂.mp (hF (mem_univ ψ))
    exact (hUV θ t (mem_iInter₂.mp htU θ θF) ψ hψV).le
  · rw [mem_compl_iff, hmem_iff t₀ ht₀ x] at hx
    push Not at hx
    obtain ⟨θ₀, hθ₀⟩ := hx
    have hc1 : ContinuousWithinAt (fun t ↦
        TauCeti.lorentzForm (x.toHyperboloid : DeSitterAmbient n)
          (deSitterCoordPt (ρ t θ₀) θ₀)) I t₀ :=
      ((hg_cont x).comp (continuous_id.prodMk continuous_const).continuousOn
        fun t ht ↦ ⟨ht, mem_univ θ₀⟩).continuousWithinAt ht₀
    filter_upwards [self_mem_nhdsWithin, hc1.eventually (Ioi_mem_nhds hθ₀)] with t htI ht_pos
    rw [hmem_iff t htI x]
    push Not
    exact ⟨θ₀, ht_pos⟩

private lemma measure_frontier_lt_top_of_smoothHypDomain {n : ℕ} {S : Set (HypAmbient n)}
    (hS : IsSmoothHypDomain S) : (μHE[n] : Measure (HypAmbient n)) (frontier S) < ⊤ := by
  classical
  have hloc : ∀ p : frontier S, ∃ (W : Set (HypAmbient n)) (C : Set (HypAmbient n)),
      IsOpen W ∧ p.1 ∈ W ∧ W ∩ frontier S ⊆ C ∧
      (μHE[n] : Measure (HypAmbient n)) C < ⊤ := by
    rintro ⟨p, hp⟩
    obtain ⟨φ, ν, hc⟩ := hS.2.2 p hp
    obtain ⟨r₁, δ₁, _, Ψ, hr₁, hδ₁, _, hφd₁, _, _, huniq₁, hmem₁, _, hΨ_cd, hΨ_p,
      _, hΨ_fr, hunit₁⟩ := exists_hypChart_tubular_frontier hc
    let r : ℝ := r₁ / 2
    have hr : 0 < r := half_pos hr₁
    have hrr₁ : r < r₁ := half_lt_self hr₁
    let φH : EuclideanSpace ℝ (Fin n) → HypAmbient n := fun y ↦
      (HyperbolicSpace.homeomorphEuclidean (n + 1) (-1)).symm (φ y).2
    have hφH_eq : ∀ y ∈ Metric.ball 0 r₁, (φH y).toHyperboloid.1 = φ y := fun y hy ↦ by
      have h2 : φH y = hypOfMem (φ y) (hunit₁ y hy).1 := by
        dsimp only [φH]
        rw [show (φ y).2 = HyperbolicSpace.homeomorphEuclidean (n + 1) (-1)
            (hypOfMem (φ y) (hunit₁ y hy).1) by
          rw [HyperbolicSpace.homeomorphEuclidean_apply, coe_toHyperboloid_hypOfMem],
          Homeomorph.symm_apply_apply]
      rw [h2]; exact coe_toHyperboloid_hypOfMem (hunit₁ y hy).1
    have hφ_inj : InjOn φ (Metric.ball 0 r₁) := fun y₁ hy₁ y₂ hy₂ h ↦ by
      have hxU := (hmem₁ y₁ hy₁ 0 ⟨neg_lt_zero.mpr hδ₁, hδ₁⟩ (φH y₁)
        (by rw [hφH_eq y₁ hy₁, Real.cosh_zero, Real.sinh_zero, one_smul, zero_smul,
          add_zero])).1
      obtain ⟨_, _, hq_u⟩ := huniq₁ (φH y₁) hxU
      exact congrArg Prod.fst <|
        (hq_u (y₁, 0) ⟨⟨hy₁, neg_lt_zero.mpr hδ₁, hδ₁⟩, by
          rw [hφH_eq y₁ hy₁, Real.cosh_zero, Real.sinh_zero, one_smul, zero_smul,
            add_zero]⟩).trans
        (hq_u (y₂, 0) ⟨⟨hy₂, neg_lt_zero.mpr hδ₁, hδ₁⟩, by
          rw [hφH_eq y₁ hy₁, h, Real.cosh_zero, Real.sinh_zero, one_smul, zero_smul,
            add_zero]⟩).symm
    have hcontH := HyperbolicSpace.continuous_coe_toHyperboloid (n + 1) (-1)
    have hW_ev : ∀ᶠ x in 𝓝 p, x ∈ frontier S → x ∈ φH '' Metric.closedBall 0 r := by
      have hball_r : ∀ᶠ x in 𝓝 p,
          (Ψ (x.toHyperboloid : DeSitterAmbient n)).1.1 ∈ Metric.ball 0 r :=
        ((continuousAt_fst.comp continuousAt_fst).comp
          (ContinuousAt.comp (g := Ψ) (f :=
            fun x : HypAmbient n ↦ (x.toHyperboloid : DeSitterAmbient n))
            hΨ_cd.continuousAt hcontH.continuousAt)).eventually
          (by dsimp only [Function.comp_apply]; rw [hΨ_p]; exact Metric.ball_mem_nhds 0 hr)
      filter_upwards [hΨ_fr, hball_r] with x hx_fr hx_ball hx_mem
      refine ⟨(Ψ (x.toHyperboloid : DeSitterAmbient n)).1.1, Metric.ball_subset_closedBall hx_ball,
        ?_⟩
      exact hypAmbient_ext_toHyperboloid ((hφH_eq _ (Metric.ball_subset_ball hrr₁.le
        hx_ball)).trans (hx_fr hx_mem).2.2.symm)
    obtain ⟨B, hB_nhds, hB_sub⟩ := eventually_iff_exists_mem.mp hW_ev
    obtain ⟨W, hW_sub, hW_open, hpW⟩ := _root_.mem_nhds_iff.mp hB_nhds
    refine ⟨W, φH '' Metric.closedBall 0 r, hW_open, hpW,
      fun x ⟨hxW, hxfr⟩ ↦ hB_sub x (hW_sub hxW) hxfr, ?_⟩
    have harea := lintegral_image_hypChart hr hrr₁ hφd₁ hφ_inj
      (fun y hy ↦ (hunit₁ y hy).1) hφH_eq measurableSet_closedBall subset_rfl
      (f := fun _ ↦ (1 : ℝ≥0∞)) measurable_const
    rw [setLIntegral_one] at harea
    rw [harea]
    have hgram_cont : ContinuousOn (fun y ↦ Real.sqrt (lorentzGramDet (fderiv ℝ φ y)))
        (Metric.closedBall 0 r) :=
      (Real.continuous_sqrt.comp (continuous_lorentzGramDet n)).comp_continuousOn
        ((hφd₁.fderiv_of_isOpen isOpen_ball
          (by simp : (1 : WithTop ℕ∞) + 1 ≤ ⊤)).continuousOn.mono
          (Metric.closedBall_subset_ball hrr₁))
    obtain ⟨M, hM⟩ := ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) r).image_of_continuousOn
      hgram_cont).isBounded.subset_closedBall 0
    have hle : ∫⁻ y in Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r,
        1 * ENNReal.ofReal (Real.sqrt (lorentzGramDet (fderiv ℝ φ y))) ∂volume ≤
        ENNReal.ofReal M * volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r) := by
      rw [← setLIntegral_const]
      refine setLIntegral_mono' measurableSet_closedBall fun y hy ↦ ?_
      rw [one_mul]
      refine ENNReal.ofReal_le_ofReal ?_
      have hmem := hM (mem_image_of_mem _ hy)
      rw [mem_closedBall, dist_zero_right, Real.norm_of_nonneg (Real.sqrt_nonneg _)] at hmem
      exact hmem
    exact hle.trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (isCompact_closedBall _ r).measure_lt_top)
  choose W C hW_open hpW hW_sub hC_lt using hloc
  have hfr_cpt : IsCompact (frontier S) :=
    hS.1.of_isClosed_subset isClosed_frontier hS.1.isClosed.frontier_subset
  obtain ⟨F, hF_cov⟩ := hfr_cpt.elim_finite_subcover (fun p : frontier S ↦ W p) hW_open
    (fun p hp ↦ mem_iUnion.mpr ⟨⟨p, hp⟩, hpW ⟨p, hp⟩⟩)
  have hcov_C : frontier S ⊆ ⋃ p ∈ F, C p := fun x hx ↦ by
    obtain ⟨p, hpF, hxWp⟩ := mem_iUnion₂.mp (hF_cov hx)
    exact mem_iUnion₂.mpr ⟨p, hpF, hW_sub p ⟨hxWp, hx⟩⟩
  calc (μHE[n] : Measure (HypAmbient n)) (frontier S)
      ≤ (μHE[n] : Measure (HypAmbient n)) (⋃ p ∈ F, C p) := measure_mono hcov_C
    _ ≤ ∑ p ∈ F, (μHE[n] : Measure (HypAmbient n)) (C p) := measure_biUnion_finset_le _ _
    _ < ⊤ := ENNReal.sum_lt_top.mpr fun p _ ↦ hC_lt p

/-- For any $n \ge 1$, $m \le n$, and smooth strictly convex domain `S ⊂ ℍ^{n+1}`, the hyperbolic
harmonic mean curvature flow curvature-weighted integral over `frontier S` is strictly negative. -/
theorem hyp_hmcf_integrand_neg {n m : ℕ} (hn : 1 ≤ n) (hm : m ≤ n) {S : Set (HypAmbient n)}
    (hS : IsHypStrictConvex S) :
    (∫ p in frontier S, normElemSymm m (hypPrincipalCurvatures S p) *
      (-(normElemSymm n (hypPrincipalCurvatures S p) /
        normElemSymm (n - 1) (hypPrincipalCurvatures S p)) *
        TauCeti.lorentzForm (hypUnitNormal S p) (hypUnitNormal S p))
      ∂(μHE[n] : Measure (HypAmbient n))) < 0 := by
  have hn1 : n - 1 ≤ n := (Nat.sub_lt hn zero_lt_one).le
  let g : HypAmbient n → ℝ := fun p ↦
    normElemSymm m (hypPrincipalCurvatures S p) *
      (normElemSymm n (hypPrincipalCurvatures S p) /
        normElemSymm (n - 1) (hypPrincipalCurvatures S p))
  have hg_pos : ∀ p ∈ frontier S, 0 < g p := fun p hp ↦
    mul_pos (normElemSymm_pos hm (hS.2 p hp))
      (div_pos (normElemSymm_pos le_rfl (hS.2 p hp))
        (normElemSymm_pos hn1 (hS.2 p hp)))
  have hg_cont : ContinuousOn g (frontier S) :=
    (continuousOn_normElemSymm_hypPrincipalCurvatures hm hS.1).mul
      ((continuousOn_normElemSymm_hypPrincipalCurvatures le_rfl hS.1).div
        (continuousOn_normElemSymm_hypPrincipalCurvatures hn1 hS.1)
        fun p hp ↦ (normElemSymm_pos hn1 (hS.2 p hp)).ne')
  have hfr_cpt : IsCompact (frontier S) :=
    hS.1.1.of_isClosed_subset isClosed_frontier hS.1.1.isClosed.frontier_subset
  have hμ_lt : (μHE[n] : Measure (HypAmbient n)) (frontier S) < ⊤ :=
    measure_frontier_lt_top_of_smoothHypDomain hS.1
  have hg_int : IntegrableOn g (frontier S) (μHE[n] : Measure (HypAmbient n)) := by
    obtain ⟨C, hC⟩ := (hfr_cpt.image_of_continuousOn hg_cont).isBounded.subset_closedBall 0
    refine MeasureTheory.IntegrableOn.of_bound hμ_lt
      (hg_cont.aestronglyMeasurable isClosed_frontier.measurableSet) C ?_
    filter_upwards [ae_restrict_mem isClosed_frontier.measurableSet] with p hp
    simpa [mem_closedBall, dist_zero_right] using hC (mem_image_of_mem g hp)
  have hfr_ne : (frontier S).Nonempty := by
    by_contra hfr_empty
    rw [Set.not_nonempty_iff_eq_empty] at hfr_empty
    have hcl : IsClopen S := isClopen_iff_frontier_eq_empty.mpr hfr_empty
    let e := HyperbolicSpace.homeomorphEuclidean (n + 1) (-1)
    have hcl_e : IsClopen (e '' S) :=
      ⟨e.isClosedMap _ hcl.isClosed, e.isOpenMap _ hcl.isOpen⟩
    have hne_e : (e '' S).Nonempty := (hS.1.2.1.mono interior_subset).image e
    have hEu : e '' S = univ := (isClopen_iff.mp hcl_e).resolve_left hne_e.ne_empty
    have hEu_cpt : IsCompact (univ : Set (EuclideanAmbient n)) := by
      rw [← hEu]; exact hS.1.1.image e.continuous
    obtain ⟨R, hR⟩ := hEu_cpt.isBounded.subset_closedBall 0
    let e0 : EuclideanAmbient n := (EuclideanSpace.basisFun (Fin (n + 1)) ℝ) 0
    have he0 : ‖e0‖ = 1 := (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).orthonormal.1 0
    have hmem : (|R| + 1) • e0 ∈ closedBall (0 : EuclideanAmbient n) R := hR (mem_univ _)
    rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity),
      he0, mul_one] at hmem
    linarith [le_abs_self R]
  have hg_int_pos : 0 < ∫ p in frontier S, g p ∂(μHE[n] : Measure (HypAmbient n)) := by
    have hnn : 0 ≤ ∫ p in frontier S, g p ∂(μHE[n] : Measure (HypAmbient n)) :=
      setIntegral_nonneg isClosed_frontier.measurableSet fun p hp ↦ (hg_pos p hp).le
    refine lt_of_le_of_ne hnn fun hzero ↦ ?_
    obtain ⟨p₀, hp₀⟩ := hfr_ne
    have hp0_eq := eq_zero_of_setIntegral_frontier_eq_zero hS.1 hg_cont
      (fun p hp ↦ (hg_pos p hp).le) hg_int hzero.symm p₀ hp₀
    exact (hg_pos p₀ hp₀).ne' hp0_eq
  have heq_neg : ∫ p in frontier S, normElemSymm m (hypPrincipalCurvatures S p) *
      (-(normElemSymm n (hypPrincipalCurvatures S p) /
        normElemSymm (n - 1) (hypPrincipalCurvatures S p)) *
        TauCeti.lorentzForm (hypUnitNormal S p) (hypUnitNormal S p))
      ∂(μHE[n] : Measure (HypAmbient n)) =
      -(∫ p in frontier S, g p ∂(μHE[n] : Measure (HypAmbient n))) := by
    rw [← integral_neg]
    refine setIntegral_congr_fun isClosed_frontier.measurableSet fun p hp ↦ ?_
    have hself := lorentzForm_hypUnitNormal_self S p (hS.1.2.2 p hp)
    dsimp only [g]
    rw [hself, mul_one, mul_neg]
  rw [heq_neg]
  exact neg_lt_zero.mpr hg_int_pos

/-- If a 1-parameter family of sets `K t ⊂ ℍ^{n+1}` (`n ≥ 1`) shrinks inside
`hypGeodesicBall origin ε` for every `ε > 0` as `t ↑ T`, then both `hypVol (K t)` and the polar
dual de Sitter volume `deSitterVol (hypDeSitterDual (K t))` converge to `0` as `t ↑ T`. -/
theorem tendsto_hypVol_and_deSitterVol_zero_of_subset_ball {n : ℕ} (hn : 1 ≤ n) {T : ℝ}
    {K : ℝ → Set (HypAmbient n)}
    (hsub : ∀ ε : ℝ, 0 < ε → ∀ᶠ t in 𝓝[<] T, K t ⊆ hypGeodesicBall HyperbolicSpace.origin ε) :
    Tendsto (fun t ↦ hypVol (K t)) (𝓝[<] T) (𝓝 0) ∧
      Tendsto (fun t ↦ deSitterVol (hypDeSitterDual (K t))) (𝓝[<] T) (𝓝 0) := by
  have hball_tend : Tendsto (fun ε : ℝ ↦
      TauCeti.roundSphereVolume n * ∫ s in (0 : ℝ)..ε, Real.sinh s ^ n) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun ε : ℝ ↦
        TauCeti.roundSphereVolume n * ∫ s in (0 : ℝ)..ε, Real.sinh s ^ n) :=
      continuous_const.mul (intervalIntegral.continuous_primitive
        (fun u v ↦ (by fun_prop : Continuous fun s : ℝ ↦ Real.sinh s ^ n).intervalIntegrable u v)
        0)
    have h0 : TauCeti.roundSphereVolume n * ∫ s in (0 : ℝ)..(0 : ℝ), Real.sinh s ^ n = 0 := by
      simp
    simpa [h0] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hslab_tend : Tendsto (fun ε : ℝ ↦
      TauCeti.roundSphereVolume n * ∫ r in (0 : ℝ)..ε, Real.cosh r ^ n) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun ε : ℝ ↦
        TauCeti.roundSphereVolume n * ∫ r in (0 : ℝ)..ε, Real.cosh r ^ n) :=
      continuous_const.mul (intervalIntegral.continuous_primitive
        (fun u v ↦ (by fun_prop : Continuous fun r : ℝ ↦ Real.cosh r ^ n).intervalIntegrable u v)
        0)
    have h0 : TauCeti.roundSphereVolume n * ∫ r in (0 : ℝ)..(0 : ℝ), Real.cosh r ^ n = 0 := by
      simp
    simpa [h0] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  constructor
  · rw [Metric.tendsto_nhds]
    intro δ hδ
    obtain ⟨ε, hε_lt, hε⟩ :=
      ((hball_tend.eventually (Iio_mem_nhds hδ)).and self_mem_nhdsWithin).exists
    filter_upwards [hsub ε hε] with t ht
    have hball_pos : 0 < hypVol (hypGeodesicBall (HyperbolicSpace.origin : HypAmbient n) ε) := by
      rw [hypVol_geodesicBall hn HyperbolicSpace.origin hε]
      refine mul_pos (TauCeti.roundSphereVolume_pos n) ?_
      refine intervalIntegral.integral_pos hε
        (by fun_prop : Continuous fun s : ℝ ↦ Real.sinh s ^ n).continuousOn
        (fun s hs ↦ pow_nonneg (Real.sinh_nonneg_iff.mpr hs.1.le) n)
        ⟨ε / 2, ⟨(half_pos hε).le, (half_lt_self hε).le⟩,
          pow_pos (Real.sinh_pos_iff.mpr (half_pos hε)) n⟩
    have hmeas_lt : (μHE[n + 1] : Measure (HypAmbient n))
        (hypGeodesicBall HyperbolicSpace.origin ε) < ⊤ := by
      rw [hypVol_def] at hball_pos
      exact (ENNReal.toReal_pos_iff.mp hball_pos).2
    have hle : hypVol (K t) ≤
        hypVol (hypGeodesicBall (HyperbolicSpace.origin : HypAmbient n) ε) := by
      rw [hypVol_def, hypVol_def]
      exact ENNReal.toReal_mono hmeas_lt.ne (measure_mono ht)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by rw [hypVol_def]; exact ENNReal.toReal_nonneg)]
    rw [hypVol_geodesicBall hn HyperbolicSpace.origin hε] at hle
    exact hle.trans_lt hε_lt
  · rw [Metric.tendsto_nhds]
    intro δ hδ
    obtain ⟨ε, hε_lt, hε⟩ :=
      ((hslab_tend.eventually (Iio_mem_nhds hδ)).and self_mem_nhdsWithin).exists
    filter_upwards [hsub ε hε] with t ht
    have hdual_sub : hypDeSitterDual (K t) ⊆ deSitterCoordSlabConst n ε := by
      rw [← hypDeSitterDual_geodesicBall_origin n hε.le]
      rintro y ⟨hy, x, hx, hform⟩
      exact ⟨hy, x, ht hx, hform⟩
    have hrad_bd : ∀ θ : Metric.sphere (0 : EuclideanAmbient n) 1,
        0 ≤ deSitterRadialHeight (hypDeSitterDual (K t)) θ ∧
          deSitterRadialHeight (hypDeSitterDual (K t)) θ ≤ ε := by
      intro θ
      rw [deSitterRadialHeight_def]
      refine ⟨Real.sSup_nonneg fun r hr ↦ hr.1, Real.sSup_le (fun r hr ↦ ?_) hε.le⟩
      obtain ⟨θ', r', _, hr'le, heq⟩ := hdual_sub hr.2
      exact (congrArg Prod.fst
        (deSitterCoordPt_injective (a₁ := (r, θ)) (a₂ := (r', θ')) heq)).le.trans hr'le
    have hvol_nn_le : 0 ≤ deSitterVol (hypDeSitterDual (K t)) ∧
        deSitterVol (hypDeSitterDual (K t)) ≤ deSitterVol (deSitterCoordSlabConst n ε) := by
      let μ : Measure (Metric.sphere (0 : EuclideanAmbient n) 1) :=
        (volume : Measure (EuclideanAmbient n)).toSphere
      let f : Metric.sphere (0 : EuclideanAmbient n) 1 → ℝ := fun θ ↦
        ∫ r in (0 : ℝ)..deSitterRadialHeight (hypDeSitterDual (K t)) θ, Real.cosh r ^ n
      have hint_c : Integrable (fun _ : Metric.sphere (0 : EuclideanAmbient n) 1 ↦
          ∫ r in (0 : ℝ)..ε, Real.cosh r ^ n) μ := integrable_const _
      have hf_nn : ∀ θ, 0 ≤ f θ := fun θ ↦
        intervalIntegral.integral_nonneg (hrad_bd θ).1
          fun r _ ↦ pow_nonneg (Real.cosh_pos r).le n
      have hf_le : ∀ θ, f θ ≤ ∫ r in (0 : ℝ)..ε, Real.cosh r ^ n := fun θ ↦
        intervalIntegral.integral_mono_interval le_rfl (hrad_bd θ).1 (hrad_bd θ).2
          (ae_of_all _ fun r ↦ pow_nonneg (Real.cosh_pos r).le n)
          ((by fun_prop : Continuous fun r : ℝ ↦ Real.cosh r ^ n).intervalIntegrable 0 ε)
      refine ⟨integral_nonneg_of_ae (ae_of_all _ hf_nn), ?_⟩
      rw [deSitterVol_def, deSitterVol_coordSlabConst n hε.le]
      calc ∫ θ, f θ ∂μ ≤ ∫ _ : Metric.sphere (0 : EuclideanAmbient n) 1,
            (∫ r in (0 : ℝ)..ε, Real.cosh r ^ n) ∂μ :=
            integral_mono_of_nonneg (ae_of_all _ hf_nn) hint_c (ae_of_all _ hf_le)
        _ = TauCeti.roundSphereVolume n * ∫ r in (0 : ℝ)..ε, Real.cosh r ^ n := by
            rw [integral_const, smul_eq_mul, Measure.real_def, toSphere_volume_univ_toReal]
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hvol_nn_le.1]
    rw [deSitterVol_coordSlabConst n hε.le] at hvol_nn_le
    exact hvol_nn_le.2.trans_lt hε_lt

end PaperLib.SpaceForm
