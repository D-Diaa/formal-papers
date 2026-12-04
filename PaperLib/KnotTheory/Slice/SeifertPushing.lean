module

public import PaperLib.KnotTheory.Slice.AmbientIsotopy
public import PaperLib.KnotTheory.Slice.DepthFunction

import TauCeti.Geometry.Manifold.Immersion.Interior
import TauCeti.Geometry.Manifold.Immersion.ModelChange

/-!
# Pushing Smooth Seifert Surfaces into the Ball and the Slice–Seifert Genus Bound

Given a smooth knot `K : SmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1)` in the unit sphere of
an `(n + 1)`-dimensional real inner product space `E`, any smooth Seifert surface
`S : SeifertSurface K` lies in the boundary sphere `Sⁿ = ∂Dⁿ⁺¹`, whereas a smooth slice surface
`SmoothSliceSurface K` is
neatly and smoothly embedded in the closed unit ball `Dⁿ⁺¹`. Building on the boundary-transverse
ambient depth functions and boundary-straightening charts in
`PaperLib.KnotTheory.Slice.DepthFunction` and the radial collar local diffeomorphism in
`PaperLib.KnotTheory.Slice.AmbientIsotopy`, this module radially pushes smooth Seifert surfaces
into the punctured unit ball along `ballCollar` to obtain smooth and topological slice surfaces
with the same underlying carrier and genus, and derives the slice–Seifert genus inequalities
together with finiteness, attainment, and unoriented descent of the Seifert genus.

## Main declarations

* `TauCeti.SeifertSurface.pushMap`, `TauCeti.SeifertSurface.isSmoothEmbedding_pushMap`,
  `TauCeti.SeifertSurface.pushOfDepthFunction`: radial collar pushing
  `x ↦ exp (-G (S.toFun x)) • S.toFun x` of `S` into `closedBall (0 : E) 1` along any
  boundary-transverse depth function `G`, yielding a `SmoothSliceSurface K` of the same genus.
* `TauCeti.SeifertSurface.toSmoothSliceSurface`,
  `TauCeti.SeifertSurface.toTopologicalSliceSurface`: canonical smooth and topological slice
  surfaces induced by a smooth Seifert surface `S`, preserving `carrier` and `genus`.
* `TauCeti.sliceGenus_le_seifertGenus`, `TauCeti.topologicalSliceGenus_le_seifertGenus`:
  the four-ball genus bounds `g_s^top(K) ≤ g_s(K) ≤ g(K)`.
* `TauCeti.sliceGenus_lt_top_of_seifertGenus_lt_top`,
  `TauCeti.topologicalSliceGenus_lt_top_of_seifertGenus_lt_top`,
  `TauCeti.exists_genus_eq_sliceGenus_of_seifertGenus_lt_top`,
  `TauCeti.exists_genus_eq_topologicalSliceGenus_of_seifertGenus_lt_top`,
  `TauCeti.sliceGenus_eq_zero_of_seifertGenus_eq_zero`,
  `TauCeti.topologicalSliceGenus_eq_zero_of_seifertGenus_eq_zero`: finiteness, attainment, and
  genus-zero transfer from the Seifert genus to the smooth and topological slice genera.
* `TauCeti.UnorientedSmoothCircleEmbedding.seifertGenus`,
  `TauCeti.UnorientedSmoothCircleEmbedding.sliceGenus_le_seifertGenus`,
  `TauCeti.UnorientedSmoothCircleEmbedding.topologicalSliceGenus_le_seifertGenus`: canonical
  descent of the Seifert genus and the slice–Seifert genus inequalities to unoriented smooth knots.
* `TauCeti.SeifertSurface.genus_toSmoothSliceSurface_hemisphere`,
  `TauCeti.SeifertSurface.exists_hemisphere_smoothSliceSurface_genus_zero`: concrete non-vacuity
  witnesses on the hemisphere Seifert disc of a great circle in `Sⁿ` (`2 ≤ n`).
-/

@[expose] public section

noncomputable section

open Filter Function Manifold Metric Module Set Topology
open scoped ContDiff InnerProductSpace Manifold

namespace TauCeti

section BoundaryLinearEquiv

/-- Involutive continuous linear equivalence on `ℝ² × ℝ¹` swapping the `0`-th coordinate of `ℝ²`
with the single coordinate of `ℝ¹`. -/
private def swapCoordEquiv :
    (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) ≃L[ℝ]
      (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) :=
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let π₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ ↦ ℝ) 0
  let π₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ ↦ ℝ) 1
  let q₀ : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := PiLp.proj 2 (fun _ ↦ ℝ) 0
  let f₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  let fwd : (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) →L[ℝ]
      (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) :=
    ((q₀.comp (ContinuousLinearMap.snd ℝ _ _)).smulRight e₀ +
      (π₁.comp (ContinuousLinearMap.fst ℝ _ _)).smulRight e₁).prod
      ((π₀.comp (ContinuousLinearMap.fst ℝ _ _)).smulRight f₀)
  ContinuousLinearEquiv.equivOfInverse fwd fwd
    (fun ⟨w, r⟩ ↦ by
      ext1
      · ext i; fin_cases i <;> simp [fwd, e₀, e₁, f₀, π₀, π₁, q₀]
      · ext i; fin_cases i; simp [fwd, e₀, e₁, f₀, π₀, π₁, q₀])
    (fun ⟨w, r⟩ ↦ by
      ext1
      · ext i; fin_cases i <;> simp [fwd, e₀, e₁, f₀, π₀, π₁, q₀]
      · ext i; fin_cases i; simp [fwd, e₀, e₁, f₀, π₀, π₁, q₀])

/-- Continuous linear equivalence identifying `ℝ² × (ℝ¹ × F)` with `ℝᵐ × ℝ¹` by routing the inward
coordinate `w 0` of `ℝ²` into the collar factor `ℝ¹` and routing `(r 0, w 1)` and `F` through
`L : (ℝ² × F) ≃L[ℝ] ℝᵐ`. -/
private def boundaryLinearEquiv (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
    {m : ℕ} (L : (EuclideanSpace ℝ (Fin 2) × F) ≃L[ℝ] EuclideanSpace ℝ (Fin m)) :
    (EuclideanSpace ℝ (Fin 2) × (EuclideanSpace ℝ (Fin 1) × F)) ≃L[ℝ]
      (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin 1)) :=
  ((ContinuousLinearEquiv.prodAssoc ℝ (EuclideanSpace ℝ (Fin 2))
      (EuclideanSpace ℝ (Fin 1)) F).symm.trans
    (swapCoordEquiv.prodCongr (ContinuousLinearEquiv.refl ℝ F))).trans <|
    (ContinuousLinearEquiv.prodAssoc ℝ (EuclideanSpace ℝ (Fin 2))
        (EuclideanSpace ℝ (Fin 1)) F).trans <|
      ((ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 2))).prodCongr
        (ContinuousLinearEquiv.prodComm ℝ (EuclideanSpace ℝ (Fin 1)) F)).trans <|
      (ContinuousLinearEquiv.prodAssoc ℝ (EuclideanSpace ℝ (Fin 2)) F
          (EuclideanSpace ℝ (Fin 1))).symm.trans
        (L.prodCongr (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 1))))

private lemma boundaryLinearEquiv_apply_zero
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {m : ℕ}
    (L : (EuclideanSpace ℝ (Fin 2) × F) ≃L[ℝ] EuclideanSpace ℝ (Fin m))
    (w : EuclideanSpace ℝ (Fin 2)) :
    boundaryLinearEquiv F L (w, (0, 0)) =
      (L ((w 1) • EuclideanSpace.single 1 1, 0), (w 0) • EuclideanSpace.single 0 1) := by
  simp [boundaryLinearEquiv, swapCoordEquiv]


end BoundaryLinearEquiv

section PushingAndGenusBound

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
  [Fact (finrank ℝ E = n + 1)]
  {K : SmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1)}

namespace SeifertSurface

/-- The radial pushing map sending `x : S.carrier` to the point at radial collar depth
`G (S.toFun x)` above `S.toFun x` in `closedBall (0 : E) 1`. -/
def pushMap (S : SeifertSurface K) (G : sphere (0 : E) 1 → ℝ) (x : S.carrier) :
    closedBall (0 : E) 1 :=
  ballCollar (S.toFun x, EuclideanHalfSpace.normalRay (G (S.toFun x)))

/-- Explicit collar formula for `SeifertSurface.pushMap`. -/
theorem pushMap_def (S : SeifertSurface K) (G : sphere (0 : E) 1 → ℝ) (x : S.carrier) :
    S.pushMap G x = ballCollar (S.toFun x, EuclideanHalfSpace.normalRay (G (S.toFun x))) :=
  rfl

/-- When `0 ≤ G (S.toFun x)`, the ambient vector of `S.pushMap G x` is
`Real.exp (-G (S.toFun x)) • (S.toFun x : E)`. -/
@[simp, grind =]
theorem coe_pushMap_of_nonneg (S : SeifertSurface K) {G : sphere (0 : E) 1 → ℝ} {x : S.carrier}
    (hx : 0 ≤ G (S.toFun x)) :
    (S.pushMap G x : E) = Real.exp (-G (S.toFun x)) • (S.toFun x : E) := by
  simp [pushMap, coe_ballCollar, max_eq_left hx]

private lemma contMDiff_collarLift (S : SeifertSurface K) {G : sphere (0 : E) 1 → ℝ}
    (hG : ContMDiff (𝓡 n) 𝓘(ℝ) ∞ G) (hG_nonneg : ∀ x : S.carrier, 0 ≤ G (S.toFun x)) :
    ContMDiff (𝓡∂ 2) ((𝓡 n).prod (𝓡∂ 1)) ∞
      (fun x : S.carrier ↦ (S.toFun x, EuclideanHalfSpace.normalRay (G (S.toFun x)))) := by
  refine S.isSmoothEmbedding.contMDiff.prodMk ?_
  let u : S.carrier → EuclideanSpace ℝ (Fin 1) :=
    fun x ↦ (PiLp.equivOfUnique 2 ℝ fun _ : Fin 1 ↦ ℝ).symm (G (S.toFun x))
  have hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) ∞ u :=
    (PiLp.equivOfUnique 2 ℝ fun _ : Fin 1 ↦ ℝ).symm.contDiff.contMDiff.comp
      (hG.comp S.isSmoothEmbedding.contMDiff)
  have hrange : ∀ x : S.carrier, u x ∈ range (𝓡∂ 1) := fun x ↦ by
    rw [range_modelWithCornersEuclideanHalfSpace, mem_ofPred_eq]
    simpa [u] using hG_nonneg x
  exact ((𝓡∂ 1).contMDiffOn_symm.comp_contMDiff hu hrange).congr fun x ↦ by
    rw [Function.comp_apply, EuclideanHalfSpace.normalRay_eq_symm]

private lemma isImmersionAt_collarLift_of_not_mem_boundary (S : SeifertSurface K)
    {G : sphere (0 : E) 1 → ℝ} (hG : S.IsDepthFunction G)
    {x₀ : S.carrier} (hx₀ : x₀ ∉ (𝓡∂ 2).boundary S.carrier) :
    IsImmersionAt (𝓡∂ 2) ((𝓡 n).prod (𝓡∂ 1)) ∞
      (fun x : S.carrier ↦ (S.toFun x, EuclideanHalfSpace.normalRay (G (S.toFun x)))) x₀ := by
  have : FiniteDimensional ℝ E := .of_fact_finrank_eq_succ n
  let Γ : S.carrier → sphere (0 : E) 1 × EuclideanHalfSpace 1 :=
    fun x ↦ (S.toFun x, EuclideanHalfSpace.normalRay (G (S.toFun x)))
  have hΓ : ContMDiff (𝓡∂ 2) ((𝓡 n).prod (𝓡∂ 1)) ∞ Γ :=
    contMDiff_collarLift S hG.contMDiff hG.nonneg
  have hx₀_int : (𝓡∂ 2).IsInteriorPoint x₀ := by
    rwa [(𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint]
  have hGx₀_pos : 0 < G (S.toFun x₀) := hG.pos_of_not_mem_boundary hx₀
  have hΓx₀_int : ((𝓡 n).prod (𝓡∂ 1)).IsInteriorPoint (Γ x₀) := by
    rw [ModelWithCorners.IsInteriorPoint, extChartAt_prod, PartialEquiv.prod_coe,
      ModelWithCorners.range_prod, interior_prod_eq, mem_prod]
    refine ⟨?_, ?_⟩
    · rw [(𝓡 n).range_eq_univ, interior_univ]
      exact mem_univ _
    · rw [interior_range_modelWithCornersEuclideanHalfSpace]
      simp [Γ, extChartAt, chartAt_self_eq, max_eq_left hGx₀_pos.le, hGx₀_pos]
  have hinj : Function.Injective (mfderiv (𝓡∂ 2) ((𝓡 n).prod (𝓡∂ 1)) Γ x₀) := by
    have hcomp : Prod.fst ∘ Γ = S.toFun := rfl
    have hdiff_Γ : MDifferentiableAt (𝓡∂ 2) ((𝓡 n).prod (𝓡∂ 1)) Γ x₀ :=
      (hΓ x₀).mdifferentiableAt (by simp)
    have hdiff_fst : MDifferentiableAt ((𝓡 n).prod (𝓡∂ 1)) (𝓡 n) Prod.fst (Γ x₀) :=
      (contMDiff_fst (n := ∞)).contMDiffAt.mdifferentiableAt (by simp)
    have hmf : mfderiv (𝓡∂ 2) (𝓡 n) S.toFun x₀ =
        (mfderiv ((𝓡 n).prod (𝓡∂ 1)) (𝓡 n) Prod.fst (Γ x₀)).comp
          (mfderiv (𝓡∂ 2) ((𝓡 n).prod (𝓡∂ 1)) Γ x₀) := by
      rw [← hcomp]
      exact mfderiv_comp x₀ hdiff_fst hdiff_Γ
    have hS_inj : Function.Injective (mfderiv (𝓡∂ 2) (𝓡 n) S.toFun x₀) :=
      (S.isSmoothEmbedding.isImmersion.isImmersionAt x₀).mfderiv_injective (by simp)
    rw [hmf] at hS_inj
    exact Function.Injective.of_comp hS_inj
  exact hΓ.contMDiffOn.isImmersionAt_of_injective_mfderiv_of_isInteriorPoint
    isOpen_univ (mem_univ x₀) (by simp) hx₀_int hΓx₀_int hinj

private lemma exists_chart_depthFunction_data (S : SeifertSurface K)
    {G : sphere (0 : E) 1 → ℝ} (hG : S.IsDepthFunction G)
    {x₀ : S.carrier} (hx₀ : x₀ ∈ (𝓡∂ 2).boundary S.carrier)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (h : IsImmersionAtOfComplement F (𝓡∂ 2) (𝓡 n) ∞ S.toFun x₀) :
    let u₀ := h.domChart.extend (𝓡∂ 2) x₀
    let g : EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun u ↦ G ((h.codChart.extend (𝓡 n)).symm (h.equiv (u, 0)))
    ∃ U₀ : Set (EuclideanSpace ℝ (Fin 2)),
      IsOpen U₀ ∧ u₀ ∈ U₀ ∧ u₀ 0 = 0 ∧
      (∀ u ∈ U₀ ∩ range (𝓡∂ 2),
        u ∈ (h.domChart.extend (𝓡∂ 2)).target ∧
        g u = (G ∘ S.toFun ∘ (h.domChart.extend (𝓡∂ 2)).symm) u) ∧
      ContDiffOn ℝ ∞ g U₀ ∧
      (∀ u ∈ U₀, u 0 = 0 → g u = 0) ∧
      0 < fderiv ℝ g u₀ (EuclideanSpace.single 0 1) := by
  let L := h.equiv
  let u₀ := h.domChart.extend (𝓡∂ 2) x₀
  let g : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun u ↦ G ((h.codChart.extend (𝓡 n)).symm (L (u, 0)))
  have hx₀_dom : x₀ ∈ h.domChart.source := h.mem_domChart_source
  have hu₀_zero : u₀ 0 = 0 := by
    have hb := (ModelWithCorners.isBoundaryPoint_iff_mem_frontier_range (k := ∞) (by simp)
      h.domChart_mem_maximalAtlas hx₀_dom).mp hx₀
    rw [frontier_range_modelWithCornersEuclideanHalfSpace] at hb
    simpa only [u₀, OpenPartialHomeomorph.extend_coe, Function.comp_apply,
      modelWithCornersEuclideanHalfSpace_toFun] using hb.symm
  obtain ⟨W_dom, hW_dom_open, hW_dom_eq⟩ := isOpen_induced_iff.1 h.domChart.open_target
  let U₀ : Set (EuclideanSpace ℝ (Fin 2)) :=
    W_dom ∩ (fun u ↦ L (u, 0)) ⁻¹' h.codChart.target
  have hU₀_open : IsOpen U₀ :=
    hW_dom_open.inter (h.codChart.open_target.preimage (by fun_prop))
  have hu₀_target : u₀ ∈ (h.domChart.extend (𝓡∂ 2)).target := by
    refine (h.domChart.extend (𝓡∂ 2)).map_source ?_
    rwa [h.domChart.extend_source]
  have hu₀_W : u₀ ∈ W_dom := by
    have h1 : h.domChart x₀ ∈ h.domChart.target := h.domChart.map_source hx₀_dom
    rw [← hW_dom_eq, mem_preimage] at h1
    exact h1
  have hu₀_cod : L (u₀, 0) ∈ h.codChart.target := by
    have hw := (h.mem_codChart_source_and_extend_eq hu₀_target).2.2.2
    simpa [OpenPartialHomeomorph.extend_target] using hw
  have hu₀_mem : u₀ ∈ U₀ := ⟨hu₀_W, hu₀_cod⟩
  have hU₀_half : ∀ u ∈ U₀ ∩ range (𝓡∂ 2),
      u ∈ (h.domChart.extend (𝓡∂ 2)).target ∧
      g u = (G ∘ S.toFun ∘ (h.domChart.extend (𝓡∂ 2)).symm) u := by
    rintro u ⟨⟨huW, _⟩, hur⟩
    have hut : u ∈ (h.domChart.extend (𝓡∂ 2)).target := by
      rw [OpenPartialHomeomorph.extend_target]
      refine ⟨?_, hur⟩
      rw [← hW_dom_eq, mem_preimage, mem_preimage]
      have hval : ((𝓡∂ 2).symm u).1 = u := (𝓡∂ 2).right_inv hur
      rwa [hval]
    refine ⟨hut, ?_⟩
    have hw := (h.mem_codChart_source_and_extend_eq hut).2.2.1
    dsimp only [g, L, Function.comp_apply]
    rw [hw]
  have hg_smooth : ContDiffOn ℝ ∞ g U₀ := by
    have hcod_symm : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡 n) ∞
        (h.codChart.extend (𝓡 n)).symm ((𝓡 n) '' h.codChart.target) :=
      contMDiffOn_extend_symm h.codChart_mem_maximalAtlas
    have hG_comp : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ) ∞
        (G ∘ (h.codChart.extend (𝓡 n)).symm) h.codChart.target :=
      (hG.contMDiff.contMDiffOn (s := univ)).comp
        (hcod_symm.mono fun v hv ↦ ⟨v, hv, rfl⟩) fun _ _ ↦ mem_univ _
    rw [contMDiffOn_iff_contDiffOn] at hG_comp
    have hL_smooth : ContDiff ℝ ∞ (fun u : EuclideanSpace ℝ (Fin 2) ↦ L (u, 0)) := by fun_prop
    exact hG_comp.comp hL_smooth.contDiffOn fun u hu ↦ hu.2
  have hg_zero : ∀ u ∈ U₀, u 0 = 0 → g u = 0 := by
    intro u hu hu0
    have hur : u ∈ range (𝓡∂ 2) := by
      rw [range_modelWithCornersEuclideanHalfSpace, mem_ofPred_eq, hu0]
    obtain ⟨hut, hgu⟩ := hU₀_half u ⟨hu, hur⟩
    rw [hgu]
    simp only [Function.comp_apply, hG.eq_zero_iff]
    have hsrc : (h.domChart.extend (𝓡∂ 2)).symm u ∈ h.domChart.source := by
      rw [← h.domChart.extend_source (I := 𝓡∂ 2)]
      exact (h.domChart.extend (𝓡∂ 2)).map_target hut
    rw [ModelWithCorners.boundary, mem_ofPred_eq,
      ModelWithCorners.isBoundaryPoint_iff_mem_frontier_range (k := ∞) (by simp)
        h.domChart_mem_maximalAtlas hsrc,
      frontier_range_modelWithCornersEuclideanHalfSpace]
    have hrinv : h.domChart.extend (𝓡∂ 2) ((h.domChart.extend (𝓡∂ 2)).symm u) = u :=
      (h.domChart.extend (𝓡∂ 2)).right_inv hut
    have h0 : (h.domChart.extend (𝓡∂ 2) ((h.domChart.extend (𝓡∂ 2)).symm u)) 0 = 0 := by
      rw [hrinv, hu0]
    simpa only [OpenPartialHomeomorph.extend_coe, Function.comp_apply,
      modelWithCornersEuclideanHalfSpace_toFun, mem_ofPred_eq] using h0.symm
  have hpos := hG.inward_deriv_pos x₀ hx₀ h.domChart h.domChart_mem_maximalAtlas hx₀_dom
  have hg_pos : 0 < fderiv ℝ g u₀ (EuclideanSpace.single 0 1) := by
    have hg_diff : HasFDerivAt g (fderiv ℝ g u₀) u₀ :=
      ((hg_smooth.contDiffAt (hU₀_open.mem_nhds hu₀_mem)).differentiableAt (by simp)).hasFDerivAt
    have heq : (G ∘ S.toFun ∘ (h.domChart.extend (𝓡∂ 2)).symm) =ᶠ[𝓝[range (𝓡∂ 2)] u₀] g := by
      filter_upwards [inter_mem_nhdsWithin (range (𝓡∂ 2)) (hU₀_open.mem_nhds hu₀_mem)]
        with u ⟨hur, huU⟩
      exact (hU₀_half u ⟨huU, hur⟩).2.symm
    have hur₀ : u₀ ∈ range (𝓡∂ 2) := by
      rw [range_modelWithCornersEuclideanHalfSpace, mem_ofPred_eq, hu₀_zero]
    have hfw := (hg_diff.hasFDerivWithinAt (s := range (𝓡∂ 2))).congr_of_eventuallyEq heq
      (hU₀_half u₀ ⟨hu₀_mem, hur₀⟩).2.symm
    rw [hfw.fderivWithin ((𝓡∂ 2).uniqueDiffOn _ hur₀)] at hpos
    exact hpos
  exact ⟨U₀, hU₀_open, hu₀_mem, hu₀_zero, hU₀_half, hg_smooth, hg_zero, hg_pos⟩

private lemma collarLift_mem_shearChart_source (S : SeifertSurface K)
    {G : sphere (0 : E) 1 → ℝ} {x₀ : S.carrier}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (h : IsImmersionAtOfComplement F (𝓡∂ 2) (𝓡 n) ∞ S.toFun x₀)
    {Ψ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))}
    (hGx₀ : G (S.toFun x₀) = 0)
    (hu₀_zero : (h.domChart.extend (𝓡∂ 2) x₀) 0 = 0)
    (hu₀_Ψ_src : h.domChart.extend (𝓡∂ 2) x₀ ∈ Ψ.source)
    (hΨ_u₀ : Ψ (h.domChart.extend (𝓡∂ 2) x₀) = h.domChart.extend (𝓡∂ 2) x₀) :
    let L := h.equiv
    let p : sphere (0 : E) 1 × EuclideanHalfSpace 1 :=
      (S.toFun x₀, EuclideanHalfSpace.normalRay (G (S.toFun x₀)))
    let v : EuclideanSpace ℝ (Fin 2) :=
      p.2.1 0 • EuclideanSpace.single 0 (1 : ℝ) +
        ((L.symm (h.codChart p.1)).1 1) • EuclideanSpace.single 1 (1 : ℝ)
    p.1 ∈ h.codChart.source ∧ v ∈ Ψ.target ∧
      h.codChart p.1 - (Ψ.symm v) 0 • L (EuclideanSpace.single 0 1, 0) ∈ h.codChart.target := by
  let L := h.equiv
  set u₀ := h.domChart.extend (𝓡∂ 2) x₀
  let p : sphere (0 : E) 1 × EuclideanHalfSpace 1 :=
    (S.toFun x₀, EuclideanHalfSpace.normalRay (G (S.toFun x₀)))
  have hx₀_ext : x₀ ∈ (h.domChart.extend (𝓡∂ 2)).source := by
    rw [h.domChart.extend_source]
    exact h.mem_domChart_source
  have hu₀_target : u₀ ∈ (h.domChart.extend (𝓡∂ 2)).target :=
    (h.domChart.extend (𝓡∂ 2)).map_source hx₀_ext
  have hu₀_cod : L (u₀, 0) ∈ h.codChart.target := by
    simpa [OpenPartialHomeomorph.extend_target] using
      (h.mem_codChart_source_and_extend_eq hu₀_target).2.2.2
  have hcod_Sx₀ : h.codChart (S.toFun x₀) = L (u₀, 0) := by
    have hsymm : (h.domChart.extend (𝓡∂ 2)).symm u₀ = x₀ :=
      (h.domChart.extend (𝓡∂ 2)).left_inv hx₀_ext
    have hw := h.writtenInCharts hu₀_target
    simp only [L, Function.comp_apply, hsymm, OpenPartialHomeomorph.extend_coe,
      modelWithCornersSelf_coe, id_eq] at hw ⊢
    exact hw
  have hp_snd : p.2.1 0 = 0 := by simp [p, hGx₀]
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have hvec : p.2.1 0 • e₀ + ((L.symm (h.codChart p.1)).1 1) • e₁ = u₀ := by
    rw [hp_snd, hcod_Sx₀, L.symm_apply_apply]
    ext i; fin_cases i
    · simp [e₀, e₁, hu₀_zero]
    · simp [e₀, e₁]
  have hu₀_Ψ_tgt : u₀ ∈ Ψ.target := hΨ_u₀ ▸ Ψ.map_source hu₀_Ψ_src
  have hs_u₀ : (Ψ.symm u₀) 0 = 0 := by
    have : Ψ.symm (Ψ u₀) = u₀ := Ψ.left_inv hu₀_Ψ_src
    rw [hΨ_u₀] at this
    rw [this, hu₀_zero]
  refine ⟨h.mem_codChart_source, ?_, ?_⟩
  · change p.2.1 0 • e₀ + ((L.symm (h.codChart p.1)).1 1) • e₁ ∈ Ψ.target
    rw [hvec]; exact hu₀_Ψ_tgt
  · change h.codChart p.1 -
      (Ψ.symm (p.2.1 0 • e₀ + ((L.symm (h.codChart p.1)).1 1) • e₁)) 0 • L (e₀, 0) ∈
        h.codChart.target
    rw [hvec, hs_u₀, zero_smul, sub_zero, hcod_Sx₀]
    exact hu₀_cod

private lemma isImmersionAt_collarLift_of_mem_boundary (S : SeifertSurface K)
    {G : sphere (0 : E) 1 → ℝ} (hG : S.IsDepthFunction G)
    {x₀ : S.carrier} (hx₀ : x₀ ∈ (𝓡∂ 2).boundary S.carrier) :
    IsImmersionAt (𝓡∂ 2) ((𝓡 n).prod (𝓡∂ 1)) ∞
      (fun x : S.carrier ↦ (S.toFun x, EuclideanHalfSpace.normalRay (G (S.toFun x)))) x₀ := by
  let Γ : S.carrier → sphere (0 : E) 1 × EuclideanHalfSpace 1 :=
    fun x ↦ (S.toFun x, EuclideanHalfSpace.normalRay (G (S.toFun x)))
  have hΓ_cont : Continuous Γ :=
    S.isSmoothEmbedding.isEmbedding.continuous.prodMk
      (EuclideanHalfSpace.continuous_normalRay.comp
        (hG.contMDiff.continuous.comp S.isSmoothEmbedding.isEmbedding.continuous))
  let h := (S.isSmoothEmbedding.isImmersion.isImmersionAt x₀).isImmersionAtOfComplement_complement
  let F := (S.isSmoothEmbedding.isImmersion.isImmersionAt x₀).complement
  let L := h.equiv
  obtain ⟨U₀, hU₀_open, hu₀_mem, hu₀_zero, hU₀_half, hg_smooth, hg_zero, hg_pos⟩ :=
    exists_chart_depthFunction_data S hG hx₀ h
  set u₀ := h.domChart.extend (𝓡∂ 2) x₀
  obtain ⟨Ψ, χ, _, hΨ_symm, hχ_atlas, hu₀_χ, hχ_src, hχ_tgt, hχ_src_prop, hχ_tgt_prop⟩ :=
    exists_halfSpace_straightening_chart hU₀_open hu₀_mem hu₀_zero hg_smooth hg_zero hg_pos
  let dom' := h.domChart.trans χ
  have hdom'_atlas : dom' ∈ IsManifold.maximalAtlas (𝓡∂ 2) ∞ S.carrier := by
    refine dom'.mem_maximalAtlas_of_contMDiffOn ?_ ?_
    · exact (contMDiffOn_of_mem_maximalAtlas hχ_atlas).comp
        ((contMDiffOn_of_mem_maximalAtlas h.domChart_mem_maximalAtlas).mono inter_subset_left)
        fun _ hx ↦ hx.2
    · exact (contMDiffOn_symm_of_mem_maximalAtlas h.domChart_mem_maximalAtlas).comp
        ((contMDiffOn_symm_of_mem_maximalAtlas hχ_atlas).mono inter_subset_left)
        fun _ hy ↦ hy.2
  have hx₀_dom' : x₀ ∈ dom'.source := ⟨h.mem_domChart_source, hu₀_χ⟩
  let s : EuclideanSpace ℝ (Fin 2) → ℝ := fun w ↦ (Ψ.symm w) 0
  have hs_smooth : ContDiffOn ℝ ∞ s Ψ.target :=
    ((EuclideanSpace.proj (0 : Fin 2)).contDiff.comp_contDiffOn hΨ_symm).congr
      fun _ _ ↦ rfl
  obtain ⟨cod', hcod'_atlas, hcod'_src, hcod'_eq⟩ :=
    exists_collar_shear_chart h.codChart h.codChart_mem_maximalAtlas L Ψ.open_target hs_smooth
  have hΓx₀_cod' : Γ x₀ ∈ cod'.source := by
    have hu₀_Ψ_src : u₀ ∈ Ψ.source := by
      have : (⟨u₀, by simp [hu₀_zero]⟩ : EuclideanHalfSpace 2) ∈ Subtype.val ⁻¹' Ψ.source :=
        hχ_src ▸ hu₀_χ
      exact this
    have hΨ_u₀ : Ψ u₀ = u₀ := by
      obtain ⟨-, h1, h2, h3⟩ := hχ_src_prop ⟨u₀, by simp [hu₀_zero]⟩ hu₀_χ
      ext i; fin_cases i
      · change (Ψ u₀) 0 = u₀ 0
        rw [← h1, h2]
        exact (hg_zero u₀ hu₀_mem hu₀_zero).trans hu₀_zero.symm
      · change (Ψ u₀) 1 = u₀ 1
        rw [← h1, h3]
    exact (hcod'_src (Γ x₀)).2 <|
      collarLift_mem_shearChart_source S h ((hG.eq_zero_iff x₀).2 hx₀) hu₀_zero hu₀_Ψ_src hΨ_u₀
  refine (IsImmersionAtOfComplement.mk_of_continuousAt hΓ_cont.continuousAt
    (boundaryLinearEquiv F L) dom' cod' hx₀_dom' hΓx₀_cod' hdom'_atlas hcod'_atlas ?_).isImmersionAt
  intro w hw
  rw [OpenPartialHomeomorph.extend_target'] at hw
  obtain ⟨w_half, hw_tgt, rfl⟩ := hw
  have hw_χ_tgt : w_half ∈ χ.target := hw_tgt.1
  have hw_Ψ_tgt : w_half.1 ∈ Ψ.target := by rwa [← mem_preimage, ← hχ_tgt]
  have hw_dom_tgt : χ.symm w_half ∈ h.domChart.target := hw_tgt.2
  obtain ⟨hχw_val, hΨw_1, hg_Ψw⟩ := hχ_tgt_prop w_half hw_χ_tgt
  let u := (χ.symm w_half).1
  have hu_eq_Ψ : u = Ψ.symm w_half.1 := hχw_val
  have hu_ext_tgt : u ∈ (h.domChart.extend (𝓡∂ 2)).target := by
    rw [OpenPartialHomeomorph.extend_target']
    exact ⟨χ.symm w_half, hw_dom_tgt, rfl⟩
  have hdom'_symm : (dom'.extend (𝓡∂ 2)).symm ((𝓡∂ 2) w_half) =
      (h.domChart.extend (𝓡∂ 2)).symm u := by
    simp only [dom', OpenPartialHomeomorph.extend_coe_symm, Function.comp_apply,
      (𝓡∂ 2).left_inv, OpenPartialHomeomorph.coe_trans_symm]
    congr 1
    exact ((𝓡∂ 2).left_inv (χ.symm w_half)).symm
  let x := (h.domChart.extend (𝓡∂ 2)).symm u
  obtain ⟨hSx_cod, _, _, _⟩ := h.mem_codChart_source_and_extend_eq hu_ext_tgt
  have hcod_Sx : h.codChart (S.toFun x) = L (u, 0) := by
    have hw := h.writtenInCharts hu_ext_tgt
    simpa only [x, L, Function.comp_apply, OpenPartialHomeomorph.extend_coe,
      modelWithCornersSelf_coe, id_eq] using hw
  have hu_in_U₀ : u ∈ U₀ := (hχ_src_prop _ (χ.map_target hw_χ_tgt)).1
  have hGx : G (S.toFun x) = w_half.1 0 := by
    have hur : u ∈ range (𝓡∂ 2) := mem_range_self (χ.symm w_half)
    have hgu := (hU₀_half u ⟨hu_in_U₀, hur⟩).2
    simp only [Function.comp_apply] at hgu
    rw [← hgu, hu_eq_Ψ, hg_Ψw]
  have hΓx_snd_0 : (Γ x).2.1 0 = w_half.1 0 := by
    simp [Γ, hGx, max_eq_left w_half.2]
  have hu_split : u = s w_half.1 • EuclideanSpace.single 0 1 +
      (w_half.1 1) • EuclideanSpace.single 1 1 := by
    ext i; fin_cases i
    · simp [s, hu_eq_Ψ]
    · simp [hu_eq_Ψ, hΨw_1]
  have hcod'_Γx : cod' (Γ x) =
      (L ((w_half.1 1) • EuclideanSpace.single 1 1, 0), (Γ x).2) := by
    refine hcod'_eq (S.toFun x) w_half.1 (Γ x).2 hSx_cod ?_ hΓx_snd_0 hw_Ψ_tgt
    rw [hcod_Sx, ← hu_split]
  simp only [Function.comp_apply, hdom'_symm]
  change ((𝓡 n).prod (𝓡∂ 1)) (cod' (Γ x)) =
    boundaryLinearEquiv F L (((𝓡∂ 2) w_half), (0, 0))
  rw [hcod'_Γx, boundaryLinearEquiv_apply_zero]
  refine Prod.ext rfl ?_
  ext i; fin_cases i
  change (Γ x).2.1 0 = (w_half.1 0 • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1))) 0
  rw [hΓx_snd_0]
  simp


private lemma isImmersionAt_ballCollar_comp_of_isImmersionAt (S : SeifertSurface K)
    {Γ : S.carrier → sphere (0 : E) 1 × EuclideanHalfSpace 1} {x₀ : S.carrier}
    (hΓ : IsImmersionAt (𝓡∂ 2) ((𝓡 n).prod (𝓡∂ 1)) ∞ Γ x₀) :
    IsImmersionAt (𝓡∂ 2) (𝓡∂ (n + 1)) ∞ (ballCollar ∘ Γ) x₀ := by
  let e := ballCollarDiffeomorph (E := E) (n := n) ∞
  obtain ⟨A, hA⟩ := EuclideanHalfSpace.exists_continuousLinearEquiv_image_range_prod n
  have heΓ : IsImmersionAt (𝓡∂ 2) (𝓡∂ (n + 1)) ∞ (⇑e ∘ Γ) x₀ :=
    isImmersionAt_diffeomorph_comp_of_image_range_eq A hA e le_rfl hΓ
  exact isImmersionAt_isLocalDiffeomorphAt_comp
    (k := (Subtype.val : puncturedClosedBall E → closedBall (0 : E) 1))
    (f := ⇑e ∘ Γ) (isLocalDiffeomorph_subtype_val (e (Γ x₀))) heΓ

/-- Pushing `S` radially into `closedBall (0 : E) 1` along any boundary-transverse depth function
`G` produces a smooth embedding of manifolds with boundary. -/
theorem isSmoothEmbedding_pushMap (S : SeifertSurface K) {G : sphere (0 : E) 1 → ℝ}
    (hG : S.IsDepthFunction G) :
    IsSmoothEmbedding (𝓡∂ 2) (𝓡∂ (n + 1)) ∞ (S.pushMap G) := by
  have hS_cont : Continuous S.toFun := S.isSmoothEmbedding.isEmbedding.continuous
  have hcont : Continuous (S.pushMap G) :=
    isOpenEmbedding_ballCollar.continuous.comp
      (hS_cont.prodMk
        (EuclideanHalfSpace.continuous_normalRay.comp (hG.contMDiff.continuous.comp hS_cont)))
  have hinj : Function.Injective (S.pushMap G) := fun x₁ x₂ h12 ↦
    S.isSmoothEmbedding.isEmbedding.injective
      (congrArg Prod.fst (isOpenEmbedding_ballCollar.injective h12))
  refine ⟨isImmersion_iff_forall_isImmersionAt.2 fun x₀ ↦ ?_,
    (hcont.isClosedEmbedding hinj).isEmbedding⟩
  by_cases hx₀ : x₀ ∈ (𝓡∂ 2).boundary S.carrier
  · exact isImmersionAt_ballCollar_comp_of_isImmersionAt S
      (isImmersionAt_collarLift_of_mem_boundary S hG hx₀)
  · exact isImmersionAt_ballCollar_comp_of_isImmersionAt S
      (isImmersionAt_collarLift_of_not_mem_boundary S hG hx₀)

/-- Pushing `S` radially into `closedBall (0 : E) 1` along a boundary-transverse depth function `G`
meets the boundary sphere `Sⁿ` precisely along `∂S`. -/
theorem preimage_boundary_pushMap (S : SeifertSurface K) {G : sphere (0 : E) 1 → ℝ}
    (hG : S.IsDepthFunction G) :
    S.pushMap G ⁻¹' (𝓡∂ (n + 1)).boundary (closedBall (0 : E) 1) =
      (𝓡∂ 2).boundary S.carrier := by
  ext x
  rw [mem_preimage, boundary_closedBall, mem_preimage, mem_sphere_zero_iff_norm,
    S.coe_pushMap_of_nonneg (hG.nonneg x), norm_smul, norm_eq_of_mem_sphere (S.toFun x),
    mul_one, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_eq_one_iff, neg_eq_zero,
    hG.eq_zero_iff x]

/-- Pushing `S` radially into `closedBall (0 : E) 1` along a boundary-transverse depth function `G`
carries `∂S` onto the knot image `range K`. -/
theorem image_boundary_pushMap (S : SeifertSurface K) {G : sphere (0 : E) 1 → ℝ}
    (hG : S.IsDepthFunction G) :
    (Subtype.val ∘ S.pushMap G) '' (𝓡∂ 2).boundary S.carrier = Subtype.val '' range K := by
  rw [← S.image_boundary, image_image]
  refine image_congr fun x hx ↦ ?_
  simp only [Function.comp_apply, S.coe_pushMap_of_nonneg (hG.nonneg x),
    (hG.eq_zero_iff x).2 hx, neg_zero, Real.exp_zero, one_smul]

/-- **Pushing a smooth Seifert surface along a depth function.** Given a smooth Seifert surface `S`
for `K` and a boundary-transverse ambient depth function `G : sphere (0 : E) 1 → ℝ`, the radial
collar map `x ↦ exp (-G (S.toFun x)) • S.toFun x` packages `S.carrier` into a smooth slice surface
for `K` in `closedBall (0 : E) 1` with the same underlying carrier and genus. -/
def pushOfDepthFunction (S : SeifertSurface K) (G : sphere (0 : E) 1 → ℝ)
    (hG : S.IsDepthFunction G) : SmoothSliceSurface K where
  carrier := S.carrier
  toFun := S.pushMap G
  isEmbedding := (S.isSmoothEmbedding_pushMap hG).isEmbedding
  preimage_boundary := S.preimage_boundary_pushMap hG
  image_boundary := S.image_boundary_pushMap hG
  isSmoothEmbedding := S.isSmoothEmbedding_pushMap hG

/-- Pushing `S` along a depth function preserves its underlying carrier surface. -/
@[simp, grind =]
theorem carrier_pushOfDepthFunction (S : SeifertSurface K) (G : sphere (0 : E) 1 → ℝ)
    (hG : S.IsDepthFunction G) :
    (S.pushOfDepthFunction G hG).carrier = S.carrier :=
  rfl

/-- The underlying map of `S.pushOfDepthFunction G hG` is `S.pushMap G`. -/
theorem toFun_pushOfDepthFunction (S : SeifertSurface K) (G : sphere (0 : E) 1 → ℝ)
    (hG : S.IsDepthFunction G) :
    (S.pushOfDepthFunction G hG).toFun = S.pushMap G :=
  rfl

/-- Explicit ambient formula for the pushed embedding of `S.pushOfDepthFunction G hG`. -/
@[simp, grind =]
theorem coe_pushOfDepthFunction_toFun (S : SeifertSurface K) (G : sphere (0 : E) 1 → ℝ)
    (hG : S.IsDepthFunction G) (x : S.carrier) :
    ((S.pushOfDepthFunction G hG).toFun x : E) =
      Real.exp (-G (S.toFun x)) • (S.toFun x : E) :=
  S.coe_pushMap_of_nonneg (hG.nonneg x)

/-- Pushing `S` along a depth function preserves its genus. -/
@[simp, grind =]
theorem genus_pushOfDepthFunction (S : SeifertSurface K) (G : sphere (0 : E) 1 → ℝ)
    (hG : S.IsDepthFunction G) :
    (S.pushOfDepthFunction G hG).genus = S.genus := by
  rw [SliceSurfaceData.genus_def, SeifertSurface.genus_def]
  rfl

/-- Canonical smooth slice surface in `closedBall (0 : E) 1` obtained by pushing `S` radially
inward along `S.depthFunction`. -/
def toSmoothSliceSurface (S : SeifertSurface K) : SmoothSliceSurface K :=
  S.pushOfDepthFunction S.depthFunction S.isDepthFunction_depthFunction

/-- `SeifertSurface.toSmoothSliceSurface` pushes `S` along `S.depthFunction`. -/
theorem toSmoothSliceSurface_def (S : SeifertSurface K) :
    S.toSmoothSliceSurface =
      S.pushOfDepthFunction S.depthFunction S.isDepthFunction_depthFunction :=
  rfl

/-- The canonical pushed smooth slice surface `S.toSmoothSliceSurface` has carrier `S.carrier`. -/
@[simp, grind =]
theorem carrier_toSmoothSliceSurface (S : SeifertSurface K) :
    S.toSmoothSliceSurface.carrier = S.carrier :=
  rfl

/-- Explicit ambient formula for the pushed embedding of `S.toSmoothSliceSurface`. -/
@[simp, grind =]
theorem coe_toSmoothSliceSurface_toFun (S : SeifertSurface K) (x : S.carrier) :
    (S.toSmoothSliceSurface.toFun x : E) =
      Real.exp (-S.depthFunction (S.toFun x)) • (S.toFun x : E) :=
  S.coe_pushOfDepthFunction_toFun S.depthFunction S.isDepthFunction_depthFunction x

/-- The canonical pushed smooth slice surface `S.toSmoothSliceSurface` has the same genus as
`S`. -/
@[simp, grind =]
theorem genus_toSmoothSliceSurface (S : SeifertSurface K) :
    S.toSmoothSliceSurface.genus = S.genus :=
  S.genus_pushOfDepthFunction S.depthFunction S.isDepthFunction_depthFunction

/-- Canonical topological slice surface in `closedBall (0 : E) 1` induced by a smooth Seifert
surface `S`. -/
def toTopologicalSliceSurface (S : SeifertSurface K) : TopologicalSliceSurface K :=
  S.toSmoothSliceSurface.toTopologicalSliceSurface

/-- `SeifertSurface.toTopologicalSliceSurface` forgets smoothness on `S.toSmoothSliceSurface`. -/
theorem toTopologicalSliceSurface_def (S : SeifertSurface K) :
    S.toTopologicalSliceSurface = S.toSmoothSliceSurface.toTopologicalSliceSurface :=
  rfl

/-- The canonical pushed topological slice surface `S.toTopologicalSliceSurface` has the same
genus as `S`. -/
@[simp, grind =]
theorem genus_toTopologicalSliceSurface (S : SeifertSurface K) :
    S.toTopologicalSliceSurface.genus = S.genus := by
  rw [toTopologicalSliceSurface_def, SmoothSliceSurface.genus_toTopologicalSliceSurface,
    genus_toSmoothSliceSurface]


end SeifertSurface

/-! ### The slice–Seifert genus inequality, finiteness, attainment, and unoriented descent -/

/-- **The smooth slice genus is at most the Seifert genus** (`g_s(K) ≤ g(K)`). -/
theorem sliceGenus_le_seifertGenus : sliceGenus K ≤ seifertGenus K :=
  le_seifertGenus_iff.2 fun S ↦ by
    simpa only [S.genus_toSmoothSliceSurface] using sliceGenus_le_genus S.toSmoothSliceSurface

/-- **The topological slice genus is at most the Seifert genus** (`g_s^top(K) ≤ g(K)`). -/
theorem topologicalSliceGenus_le_seifertGenus : topologicalSliceGenus K ≤ seifertGenus K :=
  topologicalSliceGenus_le_sliceGenus.trans sliceGenus_le_seifertGenus

/-- When `K` bounds a smooth Seifert surface, `SmoothSliceSurface K` is nonempty. -/
theorem nonempty_smoothSliceSurface_of_nonempty_seifertSurface (h : Nonempty (SeifertSurface K)) :
    Nonempty (SmoothSliceSurface K) :=
  h.map SeifertSurface.toSmoothSliceSurface

/-- When `K` bounds a smooth Seifert surface, `TopologicalSliceSurface K` is nonempty. -/
theorem nonempty_topologicalSliceSurface_of_nonempty_seifertSurface
    (h : Nonempty (SeifertSurface K)) :
    Nonempty (TopologicalSliceSurface K) :=
  h.map SeifertSurface.toTopologicalSliceSurface

/-- Whenever `seifertGenus K < ⊤` (equivalently `K` bounds a smooth Seifert surface), the smooth
slice genus `sliceGenus K` is finite. -/
theorem sliceGenus_lt_top_of_seifertGenus_lt_top (h : seifertGenus K < ⊤) : sliceGenus K < ⊤ :=
  sliceGenus_le_seifertGenus.trans_lt h

/-- Whenever `seifertGenus K < ⊤` (equivalently `K` bounds a smooth Seifert surface), the
topological slice genus `topologicalSliceGenus K` is finite. -/
theorem topologicalSliceGenus_lt_top_of_seifertGenus_lt_top (h : seifertGenus K < ⊤) :
    topologicalSliceGenus K < ⊤ :=
  topologicalSliceGenus_le_seifertGenus.trans_lt h

/-- Whenever `K` bounds a smooth Seifert surface (`Nonempty (SeifertSurface K)`), the smooth slice
genus `sliceGenus K` is finite and attained by a smooth slice surface for `K`. -/
theorem exists_genus_eq_sliceGenus_of_nonempty_seifertSurface [h : Nonempty (SeifertSurface K)] :
    ∃ S : SmoothSliceSurface K, (S.genus : ℕ∞) = sliceGenus K := by
  have := nonempty_smoothSliceSurface_of_nonempty_seifertSurface h
  exact exists_genus_eq_sliceGenus

/-- Whenever `K` bounds a smooth Seifert surface (`Nonempty (SeifertSurface K)`), the topological
slice genus `topologicalSliceGenus K` is finite and attained by a topological slice surface for
`K`. -/
theorem exists_genus_eq_topologicalSliceGenus_of_nonempty_seifertSurface
    [h : Nonempty (SeifertSurface K)] :
    ∃ S : TopologicalSliceSurface K, (S.genus : ℕ∞) = topologicalSliceGenus K := by
  have := nonempty_topologicalSliceSurface_of_nonempty_seifertSurface h
  exact exists_genus_eq_topologicalSliceGenus

/-- Whenever `seifertGenus K < ⊤`, the smooth slice genus `sliceGenus K` is attained by a smooth
slice surface for `K`. -/
theorem exists_genus_eq_sliceGenus_of_seifertGenus_lt_top (h : seifertGenus K < ⊤) :
    ∃ S : SmoothSliceSurface K, (S.genus : ℕ∞) = sliceGenus K := by
  have := seifertGenus_lt_top_iff.1 h
  exact exists_genus_eq_sliceGenus_of_nonempty_seifertSurface

/-- Whenever `seifertGenus K < ⊤`, the topological slice genus `topologicalSliceGenus K` is
attained by a topological slice surface for `K`. -/
theorem exists_genus_eq_topologicalSliceGenus_of_seifertGenus_lt_top (h : seifertGenus K < ⊤) :
    ∃ S : TopologicalSliceSurface K, (S.genus : ℕ∞) = topologicalSliceGenus K := by
  have := seifertGenus_lt_top_iff.1 h
  exact exists_genus_eq_topologicalSliceGenus_of_nonempty_seifertSurface

/-- If a knot `K` has Seifert genus `0`, then its smooth slice genus vanishes. -/
theorem sliceGenus_eq_zero_of_seifertGenus_eq_zero (h : seifertGenus K = 0) : sliceGenus K = 0 :=
  nonpos_iff_eq_zero.1 (h ▸ sliceGenus_le_seifertGenus)

/-- If a knot `K` has Seifert genus `0`, then its topological slice genus vanishes. -/
theorem topologicalSliceGenus_eq_zero_of_seifertGenus_eq_zero (h : seifertGenus K = 0) :
    topologicalSliceGenus K = 0 :=
  nonpos_iff_eq_zero.1 (h ▸ topologicalSliceGenus_le_seifertGenus)


/-- Precomposing a knot in `Sⁿ` with any smooth self-diffeomorphism of `Circle` preserves its
Seifert genus. -/
@[simp, grind =]
theorem seifertGenus_compDiffeomorph
    (K : SmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1)) (σ : Circle ≃ₘ⟮𝓡 1, 𝓡 1⟯ Circle) :
    seifertGenus (K.compDiffeomorph σ) = seifertGenus K :=
  seifertGenus_congr_range (SmoothEmbedding.range_compDiffeomorph K σ)

namespace UnorientedSmoothCircleEmbedding

/-- The **Seifert genus** of an unoriented smooth knot in `Sⁿ`. -/
def seifertGenus (u : UnorientedSmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1)) : ℕ∞ :=
  ⨅ K : {K : SmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1) // K.forgetOrientation = u},
    TauCeti.seifertGenus K.1

/-- Unfolding formula for `UnorientedSmoothCircleEmbedding.seifertGenus`. -/
theorem seifertGenus_def (u : UnorientedSmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1)) :
    u.seifertGenus =
      ⨅ K : {K : SmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1) // K.forgetOrientation = u},
        TauCeti.seifertGenus K.1 :=
  rfl

/-- The Seifert genus of `K.forgetOrientation` equals the Seifert genus of `K`. -/
@[simp, grind =]
theorem seifertGenus_forgetOrientation
    (K : SmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1)) :
    K.forgetOrientation.seifertGenus = TauCeti.seifertGenus K :=
  iInf_forgetOrientation_eq TauCeti.seifertGenus (fun _ ↦ seifertGenus_reverse) K

/-- Unoriented smooth knots in `Sⁿ` with the same image have equal Seifert genus. -/
theorem seifertGenus_congr_range
    {u u' : UnorientedSmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1)} (h : u.range = u'.range) :
    u.seifertGenus = u'.seifertGenus :=
  iInf_forgetOrientation_congr_range TauCeti.seifertGenus TauCeti.seifertGenus_congr_range h

/-- For every unoriented smooth knot in `Sⁿ`, the smooth slice genus is at most the Seifert
genus. -/
theorem sliceGenus_le_seifertGenus
    (u : UnorientedSmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1)) :
    u.sliceGenus ≤ u.seifertGenus :=
  u.inductionOn fun K ↦ by
    rw [sliceGenus_forgetOrientation, seifertGenus_forgetOrientation]
    exact TauCeti.sliceGenus_le_seifertGenus

/-- For every unoriented smooth knot in `Sⁿ`, the topological slice genus is at most the Seifert
genus. -/
theorem topologicalSliceGenus_le_seifertGenus
    (u : UnorientedSmoothCircleEmbedding (𝓡 n) (sphere (0 : E) 1)) :
    u.topologicalSliceGenus ≤ u.seifertGenus :=
  (u.topologicalSliceGenus_le_sliceGenus).trans u.sliceGenus_le_seifertGenus

end UnorientedSmoothCircleEmbedding

/-! ### Non-vacuity witnesses on the hemisphere Seifert disc -/

namespace SeifertSurface

attribute [local instance] Complex.finrank_real_complex_fact

/-- Pushing the hemisphere Seifert disc of any great circle `ι S¹ ⊆ Sⁿ` into `Dⁿ⁺¹` yields an
explicit smooth slice surface of genus `0`. -/
@[grind =]
theorem genus_toSmoothSliceSurface_hemisphere
    {ι : ℂ →ₗᵢ[ℝ] E} {v : sphere (0 : E) 1} (hv : ∀ z, ⟪(v : E), ι z⟫_ℝ = 0) :
    (hemisphere (n := n) hv).toSmoothSliceSurface.genus = 0 := by
  rw [genus_toSmoothSliceSurface, genus_hemisphere]

/-- Pushing the hemisphere Seifert disc of any great circle `ι S¹ ⊆ Sⁿ` (`2 ≤ n`) realizes both
`sliceGenus = 0` and `topologicalSliceGenus = 0`. -/
theorem exists_hemisphere_smoothSliceSurface_genus_zero (ι : ℂ →ₗᵢ[ℝ] E) (hn : 2 ≤ n) :
    ∃ S : SeifertSurface (SmoothCircleEmbedding.greatCircle (n := n) ι),
      S.toSmoothSliceSurface.genus = 0 ∧ S.toTopologicalSliceSurface.genus = 0 := by
  have : FiniteDimensional ℝ E := .of_fact_finrank_eq_succ n
  obtain ⟨v, hv⟩ := ι.exists_mem_sphere_inner_eq_zero <| by
    rw [Complex.finrank_real_complex, Fact.out (p := finrank ℝ E = n + 1)]
    omega
  exact ⟨hemisphere (n := n) hv, by simp, by simp⟩


end SeifertSurface

end PushingAndGenusBound

end TauCeti
