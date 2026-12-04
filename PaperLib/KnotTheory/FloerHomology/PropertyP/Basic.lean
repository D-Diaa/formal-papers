module

public import TauCeti.KnotTheory.TorusKnot
public import TauCeti.LowDimTopology.DehnSurgery.NontrivialKnot

import all TauCeti.LowDimTopology.DehnSurgery.Filling
import all TauCeti.LowDimTopology.DehnSurgery.Slope

import TauCeti.LowDimTopology.SolidTorusNeighborhood.Sphere

/-!
# Foundations for Property P and Gordon–Luecke (under standard Lean axioms)

This module establishes (under standard Lean axioms) invariance theorems, base-case witnesses, and
hypothesis-sharpness
counterexamples underlying the Kronheimer–Mrowka Property P theorem and the Gordon–Luecke knot
complement theorem:

* **Topological invariance of Property P**: `HasPropertyP` is invariant under ambient
  homeomorphisms (`TauCeti.hasPropertyP_comp_homeomorph_iff`), ambient diffeomorphisms
  (`TauCeti.hasPropertyP_transDiffeomorph_iff`), and smooth ambient isotopy
  (`TauCeti.hasPropertyP_congr_smoothAmbientIsotopic`). In particular, every knot smoothly
  ambient isotopic to the unknot fails Property P
  (`TauCeti.not_hasPropertyP_of_smoothAmbientIsotopic_unknot`).
* **Property P sharpness on the unknot (`-1 / n`- and `+1`-surgeries)**: using
  `TauCeti.unknotInvIntDehnFilling` and `TauCeti.preferredFramedBoundaryTorus_unknotSolidTorus`,
  every nonzero integer `n` produces a nontrivial Dehn filling of the unknot exterior of
  preferred-framing slope `-1 / n` yielding the simply connected manifold `S³`; specializing to
  `n = -1` exhibits literal `(+1)`-surgery on the unknot yielding `S³` and directly refutes
  `HasPropertyP unknot` (`TauCeti.not_hasPropertyP_unknot_of_plus_one_surgery`).
* **Property P sharpness at the meridian slope (`∞`-surgery)**: every smooth knot in `S³`,
  including the nontrivial right-handed trefoil, admits a solid torus neighbourhood whose
  meridian filling recovers the simply connected space `S³`
  (`TauCeti.exists_meridian_dehnFilling_sphere_simplyConnected`,
  `TauCeti.exists_meridian_dehnFilling_rightHandedTrefoil_simplyConnected`), showing that
  `s ≠ meridian` cannot be dropped.
* **Gordon–Luecke converse, unknot base case, and mirror sharpness**: any homeomorphism or
  diffeomorphism of `S³` carrying `range K₁` onto `range K₂` restricts to a homeomorphism of
  complements (`TauCeti.complHomeomorphOfHomeomorphImageRangeEq`), the unknot satisfies the
  self-complement base case (`TauCeti.exists_diffeomorph_image_range_eq_unknot_self`), and
  reflection in the hyperplane `x₃ = 0` gives an orientation-reversing diffeomorphism witnessing
  `S³ \ K ≃ₜ S³ \ K.mirror` (`TauCeti.complHomeomorphMirror`,
  `TauCeti.exists_orientationReversing_diffeomorph_image_range_mirror`,
  `TauCeti.complHomeomorphRightHandedTrefoilMirror`).

## Main declarations

* `TauCeti.hasPropertyP_comp_homeomorph_iff`, `TauCeti.hasPropertyP_transDiffeomorph_iff`,
  `TauCeti.hasPropertyP_congr_smoothAmbientIsotopic`,
  `TauCeti.not_hasPropertyP_of_smoothAmbientIsotopic_unknot`: ambient homeomorphism and smooth
  ambient isotopy invariance of Property P.
* `TauCeti.value_preferredFramedBoundaryTorus_unknotInvIntDehnFilling`,
  `TauCeti.slope_unknotInvIntDehnFilling_ne_meridian`,
  `TauCeti.exists_nontrivial_sphere_dehnFilling_unknot_of_ne_zero`,
  `TauCeti.exists_plus_one_sphere_dehnFilling_unknot`,
  `TauCeti.not_hasPropertyP_unknot_of_plus_one_surgery`: `-1 / n`-surgery and `(+1)`-surgery
  on the unknot yielding `S³`.
* `TauCeti.exists_meridian_dehnFilling_sphere_simplyConnected`,
  `TauCeti.exists_meridian_dehnFilling_rightHandedTrefoil_simplyConnected`: meridian (`∞`)
  Dehn filling sharpness for arbitrary smooth knots and for the right-handed trefoil.
* `TauCeti.complHomeomorphOfHomeomorphImageRangeEq`,
  `TauCeti.coe_complHomeomorphOfHomeomorphImageRangeEq_apply`,
  `TauCeti.nonempty_compl_homeomorph_of_diffeomorph_image_range_eq`,
  `TauCeti.exists_diffeomorph_image_range_eq_unknot_self`,
  `TauCeti.complHomeomorphMirror`,
  `TauCeti.exists_orientationReversing_diffeomorph_image_range_mirror`,
  `TauCeti.complHomeomorphRightHandedTrefoilMirror`: Gordon–Luecke converse, unknot base case,
  and orientation-reversing mirror witnesses.
-/

public section

noncomputable section

open CategoryTheory Limits Metric Set Topology
open scoped Manifold ContDiff

namespace TauCeti

attribute [local instance] finrank_euclideanSpace_fin_succ_fact

/-! ### Under standard Lean axioms, invariance of Property P under ambient homeomorphisms and
isotopies -/

section PropertyPInvariance

variable {X X' : Type} [TopologicalSpace X] [T2Space X] [TopologicalSpace X'] [T2Space X']

/-- Transport of the knot exterior along an ambient homeomorphism `e : X ≃ₜ X'`. -/
private def exteriorHomeomorphOfHomeomorph {Φ : SolidTorus → X} (e : X ≃ₜ X') :
    knotExterior (Φ := Φ) ≃ₜ knotExterior (Φ := e ∘ Φ) :=
  e.subtype fun x ↦ by
    simp only [mem_knotExterior, not_iff_not, mem_image, Function.comp_apply]
    exact ⟨fun ⟨p, hp, hpx⟩ ↦ ⟨p, hp, congrArg e hpx⟩,
      fun ⟨p, hp, hpx⟩ ↦ ⟨p, hp, e.injective hpx⟩⟩

/-- Transport of the frontier of the knot exterior along an ambient homeomorphism `e : X ≃ₜ X'`. -/
private def frontierHomeomorphOfHomeomorph {Φ : SolidTorus → X} (e : X ≃ₜ X') :
    frontier (Φ '' {p : SolidTorus | ‖(p.1 : ℂ)‖ < 1})ᶜ ≃ₜ
      frontier ((e ∘ Φ) '' {p : SolidTorus | ‖(p.1 : ℂ)‖ < 1})ᶜ :=
  e.subtype fun x ↦ by
    rw [image_comp e Φ, ← e.image_compl, ← e.image_frontier]
    exact e.injective.mem_set_image.symm

/-- The `ℤ`-linear isomorphism on first singular homology induced by a homeomorphism. -/
private def homologyEquivOfHomeomorph {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    (φ : A ≃ₜ B) :
    ((singularChains ℤ).obj (TopCat.of A)).homology 1 ≃ₗ[ℤ]
      ((singularChains ℤ).obj (TopCat.of B)).homology 1 :=
  let φc : C(A, B) := ⟨φ, φ.continuous⟩
  let φci : C(B, A) := ⟨φ.symm, φ.symm.continuous⟩
  LinearEquiv.ofLinearMap
    (ContinuousMap.singularHomologyMap ℤ 1 φc)
    (ContinuousMap.singularHomologyMap ℤ 1 φci)
    (LinearMap.ext fun x ↦ by
      change ContinuousMap.singularHomologyMap ℤ 1 φc
          (ContinuousMap.singularHomologyMap ℤ 1 φci x) = x
      rw [← ContinuousMap.singularHomologyMap_comp,
        show φc.comp φci = ContinuousMap.id B from ContinuousMap.ext fun p ↦ φ.apply_symm_apply p,
        ContinuousMap.singularHomologyMap_id])
    (LinearMap.ext fun x ↦ by
      change ContinuousMap.singularHomologyMap ℤ 1 φci
          (ContinuousMap.singularHomologyMap ℤ 1 φc x) = x
      rw [← ContinuousMap.singularHomologyMap_comp,
        show φci.comp φc = ContinuousMap.id A from ContinuousMap.ext fun p ↦ φ.symm_apply_apply p,
        ContinuousMap.singularHomologyMap_id])

/-- The `ℤ`-linear isomorphism on first homology of the boundary torus induced by an ambient
homeomorphism `e : X ≃ₜ X'`. -/
private def boundaryHomologyEquivOfHomeomorph {f : Circle → X} {Φ : SolidTorus → X}
    (h : IsSolidTorusNeighborhood f Φ) (e : X ≃ₜ X') :
    h.framedBoundaryTorus.H ≃ₗ[ℤ] (h.comp e.isOpenEmbedding).framedBoundaryTorus.H :=
  homologyEquivOfHomeomorph (frontierHomeomorphOfHomeomorph (Φ := Φ) e)

/-- Transporting a solid torus neighbourhood along an ambient homeomorphism preserves whether the
filling slope of a gluing equals the meridian. -/
private theorem fillingSlope_eq_meridian_comp_homeomorph_iff {f : Circle → X} {Φ : SolidTorus → X}
    (h : IsSolidTorusNeighborhood f Φ) (e : X ≃ₜ X') (g : Circle × Circle ≃ₜ Circle × Circle) :
    (h.comp e.isOpenEmbedding).fillingSlope g =
        (h.comp e.isOpenEmbedding).framedBoundaryTorus.meridian ↔
      h.fillingSlope g = h.framedBoundaryTorus.meridian := by
  let ψ := boundaryHomologyEquivOfHomeomorph h e
  let φ := frontierHomeomorphOfHomeomorph (Φ := Φ) e
  let φc : C(_, _) := ⟨φ, φ.continuous⟩
  have hcurve (k : Circle × Circle ≃ₜ Circle × Circle) :
      ψ (FramedBoundaryTorus.torusCurveClass (k.trans h.exteriorFrontierHomeomorph) 1 0) =
        FramedBoundaryTorus.torusCurveClass
          (k.trans (h.comp e.isOpenEmbedding).exteriorFrontierHomeomorph) 1 0 := by
    change ContinuousMap.singularHomologyMap ℤ 1 φc
        (FramedBoundaryTorus.torusCurveClass (k.trans h.exteriorFrontierHomeomorph) 1 0) = _
    rw [FramedBoundaryTorus.torusCurveClass_eq_singularHomologyMap,
      FramedBoundaryTorus.torusCurveClass_eq_singularHomologyMap,
      ← ContinuousMap.singularHomologyMap_comp]
    congr 2
    ext q
    change e (h.exteriorFrontierHomeomorph (k q)) =
      (h.comp e.isOpenEmbedding).exteriorFrontierHomeomorph (k q)
    rw [h.coe_exteriorFrontierHomeomorph_apply,
      (h.comp e.isOpenEmbedding).coe_exteriorFrontierHomeomorph_apply]
    rfl
  have hcurve0 :
      ψ (FramedBoundaryTorus.torusCurveClass h.exteriorFrontierHomeomorph 1 0) =
        FramedBoundaryTorus.torusCurveClass
          (h.comp e.isOpenEmbedding).exteriorFrontierHomeomorph 1 0 := by
    change ContinuousMap.singularHomologyMap ℤ 1 φc
        (FramedBoundaryTorus.torusCurveClass h.exteriorFrontierHomeomorph 1 0) = _
    rw [FramedBoundaryTorus.torusCurveClass_eq_singularHomologyMap,
      FramedBoundaryTorus.torusCurveClass_eq_singularHomologyMap,
      ← ContinuousMap.singularHomologyMap_comp]
    congr 2
    ext q
    change e (h.exteriorFrontierHomeomorph q) =
      (h.comp e.isOpenEmbedding).exteriorFrontierHomeomorph q
    rw [h.coe_exteriorFrontierHomeomorph_apply,
      (h.comp e.isOpenEmbedding).coe_exteriorFrontierHomeomorph_apply]
    rfl
  have hslope : Slope.congr ψ (h.fillingSlope g) = (h.comp e.isOpenEmbedding).fillingSlope g :=
    Slope.mk_eq_mk _ _ (Or.inl (hcurve g))
  have hmer : Slope.congr ψ h.framedBoundaryTorus.meridian =
      (h.comp e.isOpenEmbedding).framedBoundaryTorus.meridian := by
    refine Slope.mk_eq_mk _ _ (Or.inl ?_)
    dsimp only
    rw [FramedBoundaryTorus.ofHomeomorph_basis_zero, FramedBoundaryTorus.ofHomeomorph_basis_zero]
    exact hcurve0
  rw [← hslope, ← hmer, (Slope.congr ψ).apply_eq_iff_eq]

/-- Transporting a Dehn filling along an ambient homeomorphism `e : X ≃ₜ X'`. -/
private def dehnFillingCompHomeomorph {f : Circle → X} {Φ : SolidTorus → X}
    {h : IsSolidTorusNeighborhood f Φ} {s : Slope h.framedBoundaryTorus.H}
    {Y : Type} [TopologicalSpace Y] (F : DehnFilling h s Y) (e : X ≃ₜ X') :
    DehnFilling (h.comp e.isOpenEmbedding)
      ((h.comp e.isOpenEmbedding).fillingSlope F.gluing) Y where
  exteriorEmbedding := F.exteriorEmbedding ∘ (exteriorHomeomorphOfHomeomorph (Φ := Φ) e).symm
  isClosedEmbedding_exteriorEmbedding :=
    F.isClosedEmbedding_exteriorEmbedding.comp
      (exteriorHomeomorphOfHomeomorph (Φ := Φ) e).symm.isClosedEmbedding
  solidTorusEmbedding := F.solidTorusEmbedding
  isClosedEmbedding_solidTorusEmbedding := F.isClosedEmbedding_solidTorusEmbedding
  gluing := F.gluing
  exteriorEmbedding_exteriorBoundaryInclusion q := by
    have hbd : (exteriorHomeomorphOfHomeomorph (Φ := Φ) e).symm
        ((h.comp e.isOpenEmbedding).exteriorBoundaryInclusion (F.gluing q)) =
        h.exteriorBoundaryInclusion (F.gluing q) := by
      apply (exteriorHomeomorphOfHomeomorph (Φ := Φ) e).injective
      rw [Homeomorph.apply_symm_apply]
      apply Subtype.ext
      rw [(h.comp e.isOpenEmbedding).coe_exteriorBoundaryInclusion_apply]
      exact congrArg e (h.coe_exteriorBoundaryInclusion_apply (F.gluing q)).symm
    rw [Function.comp_apply, hbd, F.exteriorEmbedding_exteriorBoundaryInclusion]
  range_union_range := by
    rw [(exteriorHomeomorphOfHomeomorph (Φ := Φ) e).symm.surjective.range_comp]
    exact F.range_union_range
  range_inter_range_subset := by
    rw [(exteriorHomeomorphOfHomeomorph (Φ := Φ) e).symm.surjective.range_comp]
    exact F.range_inter_range_subset
  fillingSlope_gluing := rfl

/-- **Property P is invariant under ambient homeomorphisms.** If `e : X ≃ₜ X'` is a homeomorphism
of Hausdorff spaces, then `e ∘ f` has Property P if and only if `f` does. -/
theorem hasPropertyP_comp_homeomorph_iff (e : X ≃ₜ X') (f : Circle → X) :
    HasPropertyP (e ∘ f) ↔ HasPropertyP f := by
  have hmp : ∀ {A B : Type} [TopologicalSpace A] [T2Space A] [TopologicalSpace B] [T2Space B]
      (φ : A ≃ₜ B) (g : Circle → A), HasPropertyP (φ ∘ g) → HasPropertyP g := by
    intro A B _ _ _ _ φ g hP
    rw [hasPropertyP_iff]
    intro Φ h s Y _ F hs
    have hne : (h.comp φ.isOpenEmbedding).fillingSlope F.gluing ≠
        (h.comp φ.isOpenEmbedding).framedBoundaryTorus.meridian := by
      rw [ne_eq, fillingSlope_eq_meridian_comp_homeomorph_iff h φ F.gluing, F.fillingSlope_gluing]
      exact hs
    exact hP.not_simplyConnectedSpace (dehnFillingCompHomeomorph F φ) hne
  refine ⟨hmp e f, fun hf ↦ hmp e.symm (e ∘ f) ?_⟩
  have hfun : e.symm ∘ (e ∘ f) = f := by ext z; simp
  rwa [hfun]

/-- **Property P is invariant under ambient diffeomorphisms** of smooth manifolds. -/
theorem hasPropertyP_transDiffeomorph_iff
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
    {M P : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace H M]
    [TopologicalSpace P] [T2Space P] [ChartedSpace H P] [IsManifold J ∞ P]
    (K : SmoothCircleEmbedding J M) (e : M ≃ₘ⟮J, J⟯ P) :
    HasPropertyP (K.transDiffeomorph e) ↔ HasPropertyP K := by
  have hfun : (K.transDiffeomorph e : Circle → P) = e.toHomeomorph ∘ (K : Circle → M) :=
    funext fun z ↦ SmoothEmbedding.transDiffeomorph_apply K e z
  rw [hfun]
  exact hasPropertyP_comp_homeomorph_iff e.toHomeomorph K

/-- **Property P is invariant under smooth ambient isotopy.** -/
theorem hasPropertyP_congr_smoothAmbientIsotopic
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
    {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace H M]
    {K K' : SmoothCircleEmbedding J M} (h : SmoothEmbedding.SmoothAmbientIsotopic K K') :
    HasPropertyP K ↔ HasPropertyP K' := by
  obtain ⟨Φ, hΦ⟩ := SmoothEmbedding.smoothAmbientIsotopic_def.mp h
  have hfun : (K' : Circle → M) = Φ.final.toHomeomorph ∘ (K : Circle → M) :=
    funext fun z ↦ (hΦ z).symm
  rw [hfun]
  exact (hasPropertyP_comp_homeomorph_iff Φ.final.toHomeomorph K).symm

/-- **Every smooth knot smoothly ambient isotopic to the unknot fails Property P.** This is the
(under standard Lean axioms) converse direction of the Kronheimer–Mrowka Property P theorem. -/
theorem not_hasPropertyP_of_smoothAmbientIsotopic_unknot
    (K : SmoothCircleEmbedding (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (hK : SmoothEmbedding.SmoothAmbientIsotopic K unknot) :
    ¬ HasPropertyP K := by
  rw [hasPropertyP_congr_smoothAmbientIsotopic hK]
  exact not_hasPropertyP_unknot

end PropertyPInvariance

/-! ### Sharpness witnesses (under standard Lean axioms) for Property P: `-1 / n`, `+1`, and
  meridian
surgeries -/

section PropertyPSharpness

variable
  (h₁ : IsZero ((reducedSingularHomologyFunctor (ModuleCat.of ℤ ℤ) 1).obj
    (TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))))
  (h₂ : IsZero ((reducedSingularHomologyFunctor (ModuleCat.of ℤ ℤ) 2).obj
    (TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))))

/-- For every nonzero integer `n`, the slope of `TauCeti.unknotInvIntDehnFilling n` has value
`-1 / n` in the preferred framing of the unknot exterior. -/
theorem value_preferredFramedBoundaryTorus_unknotInvIntDehnFilling (n : ℤ) (hn : n ≠ 0) :
    (isSolidTorusNeighborhood_unknotSolidTorus.preferredFramedBoundaryTorus h₁ h₂).value
        (Slope.mk (FramedBoundaryTorus.torusCurveClass
            isSolidTorusNeighborhood_unknotSolidTorus.exteriorFrontierHomeomorph 1 (-n))
          ((FramedBoundaryTorus.isPrimitive_torusCurveClass_iff _ 1 (-n)).2 isCoprime_one_left)) =
      (((-1 / (n : ℚ) : ℚ) : OnePoint ℚ)) := by
  have hval :
      (isSolidTorusNeighborhood_unknotSolidTorus.preferredFramedBoundaryTorus h₁ h₂).value =
        isSolidTorusNeighborhood_unknotSolidTorus.framedBoundaryTorus.value :=
    eq_of_heq (congr_arg_heq FramedBoundaryTorus.value
      (preferredFramedBoundaryTorus_unknotSolidTorus h₁ h₂))
  rw [hval, FramedBoundaryTorus.value_mk_torusCurveClass _ isCoprime_one_left,
    slopeValue_of_snd_ne_zero (neg_ne_zero.mpr hn)]
  congr 1; push_cast; ring

/-- For every nonzero integer `n`, the slope of `TauCeti.unknotInvIntDehnFilling n` is not the
meridian of `TauCeti.unknotSolidTorus`. -/
theorem slope_unknotInvIntDehnFilling_ne_meridian (n : ℤ) (hn : n ≠ 0) :
    Slope.mk (FramedBoundaryTorus.torusCurveClass
        isSolidTorusNeighborhood_unknotSolidTorus.exteriorFrontierHomeomorph 1 (-n))
      ((FramedBoundaryTorus.isPrimitive_torusCurveClass_iff _ 1 (-n)).2 isCoprime_one_left) ≠
      isSolidTorusNeighborhood_unknotSolidTorus.framedBoundaryTorus.meridian := by
  intro heq
  have hval := congrArg isSolidTorusNeighborhood_unknotSolidTorus.framedBoundaryTorus.value heq
  rw [FramedBoundaryTorus.value_mk_torusCurveClass _ isCoprime_one_left,
    slopeValue_of_snd_ne_zero (neg_ne_zero.mpr hn), FramedBoundaryTorus.value_meridian] at hval
  exact OnePoint.coe_ne_infty _ hval

/-- **Infinitely many nontrivial surgeries on the unknot yield `S³`.** For every nonzero integer
`n`, `TauCeti.unknotInvIntDehnFilling n` exhibits a Dehn filling of the unknot exterior along a
non-meridian slope of preferred-framing value `-1 / n` whose filled manifold is `S³`. -/
theorem exists_nontrivial_sphere_dehnFilling_unknot_of_ne_zero (n : ℤ) (hn : n ≠ 0) :
    ∃ s : Slope isSolidTorusNeighborhood_unknotSolidTorus.framedBoundaryTorus.H,
      s ≠ isSolidTorusNeighborhood_unknotSolidTorus.framedBoundaryTorus.meridian ∧
      (isSolidTorusNeighborhood_unknotSolidTorus.preferredFramedBoundaryTorus h₁ h₂).value s =
        (((-1 / (n : ℚ) : ℚ) : OnePoint ℚ)) ∧
      Nonempty (DehnFilling isSolidTorusNeighborhood_unknotSolidTorus s
        (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) ∧
      SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  ⟨_, slope_unknotInvIntDehnFilling_ne_meridian n hn,
    value_preferredFramedBoundaryTorus_unknotInvIntDehnFilling h₁ h₂ n hn,
    ⟨unknotInvIntDehnFilling n⟩,
    simplyConnectedSpace_sphere_euclideanSpace (n := 3) (by norm_num)⟩

/-- **`(+1)`-surgery on the unknot yields `S³`.** Specializing `TauCeti.unknotInvIntDehnFilling`
to `n = -1` exhibits a non-meridian Dehn filling of the unknot exterior of preferred-framing
slope `1` yielding the simply connected manifold `S³`. -/
theorem exists_plus_one_sphere_dehnFilling_unknot :
    ∃ s : Slope isSolidTorusNeighborhood_unknotSolidTorus.framedBoundaryTorus.H,
      s ≠ isSolidTorusNeighborhood_unknotSolidTorus.framedBoundaryTorus.meridian ∧
      (isSolidTorusNeighborhood_unknotSolidTorus.preferredFramedBoundaryTorus h₁ h₂).value s =
        ((1 : ℚ) : OnePoint ℚ) ∧
      Nonempty (DehnFilling isSolidTorusNeighborhood_unknotSolidTorus s
        (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) ∧
      SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  obtain ⟨s, hne, hval, hfill, hsc⟩ :=
    exists_nontrivial_sphere_dehnFilling_unknot_of_ne_zero h₁ h₂ (-1) (by norm_num)
  exact ⟨s, hne, by simpa using hval, hfill, hsc⟩

/-- **Direct `(+1)`-surgery witness that the unknot fails Property P.** Without appealing to lens
spaces, `TauCeti.unknotInvIntDehnFilling (-1)` realizes `(+1)`-surgery on the unknot as `S³`,
which is simply connected, directly witnessing `¬ HasPropertyP unknot`. -/
theorem not_hasPropertyP_unknot_of_plus_one_surgery : ¬ HasPropertyP unknot := fun hP ↦
  hP.not_simplyConnectedSpace (unknotInvIntDehnFilling (-1))
    (slope_unknotInvIntDehnFilling_ne_meridian (-1) (by norm_num))
    (simplyConnectedSpace_sphere_euclideanSpace (n := 3) (by norm_num))

/-- **Meridian (`∞`) surgery on every smooth knot in `S³` recovers the simply connected space
`S³`.** This shows that the non-meridian hypothesis `s ≠ h.framedBoundaryTorus.meridian` in
`HasPropertyP` cannot be dropped for any knot in `S³`. -/
theorem exists_meridian_dehnFilling_sphere_simplyConnected
    (K : SmoothCircleEmbedding (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    ∃ (Φ : SolidTorus → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (h : IsSolidTorusNeighborhood K Φ),
      Nonempty (DehnFilling h h.framedBoundaryTorus.meridian
        (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) ∧
      SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  obtain ⟨Φ, hΦ, -⟩ := exists_isSolidTorusNeighborhood_sphere (f := K)
    (K.contMDiff.of_le (by simp))
    (fun z ↦ (K.isSmoothEmbedding.isImmersion.isImmersionAt z).mfderiv_injective (by simp))
    K.isEmbedding.injective Filter.univ_mem
  exact ⟨Φ, hΦ, ⟨hΦ.meridianDehnFilling⟩,
    simplyConnectedSpace_sphere_euclideanSpace (n := 3) (by norm_num)⟩

/-- **Meridian surgery sharpness on the right-handed trefoil**: even though `rightHandedTrefoil`
is knotted (`TauCeti.not_smoothAmbientIsotopic_rightHandedTrefoil_unknot`), its trivial meridian
filling recovers `S³`, which is simply connected. -/
theorem exists_meridian_dehnFilling_rightHandedTrefoil_simplyConnected :
    ∃ (Φ : SolidTorus → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (h : IsSolidTorusNeighborhood rightHandedTrefoil Φ),
      Nonempty (DehnFilling h h.framedBoundaryTorus.meridian
        (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) ∧
      SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  exists_meridian_dehnFilling_sphere_simplyConnected rightHandedTrefoil

end PropertyPSharpness

/-! ### standard Lean axioms Gordon–Luecke converse, unknot base case, and mirror-image
sharpness -/

section GordonLueckeWitnesses

/-- **Under standard Lean axioms, converse of Gordon–Luecke**: any ambient homeomorphism `φ : X ≃ₜ
Y` carrying
`Set.range f` onto `Set.range g` restricts to a homeomorphism between the complements
`(Set.range f)ᶜ ≃ₜ (Set.range g)ᶜ`. -/
@[expose] def complHomeomorphOfHomeomorphImageRangeEq {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {f : Circle → X} {g : Circle → Y} (φ : X ≃ₜ Y)
    (hφ : φ '' range f = range g) :
    ↥(range f)ᶜ ≃ₜ ↥(range g)ᶜ :=
  φ.subtype fun x ↦ by
    rw [mem_compl_iff, mem_compl_iff, ← hφ]
    exact φ.injective.mem_set_image.not.symm

/-- Restricting an ambient homeomorphism carrying `range f` onto `range g` acts by `φ` on the
underlying points of the complement. -/
@[simp]
theorem coe_complHomeomorphOfHomeomorphImageRangeEq_apply {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {f : Circle → X} {g : Circle → Y} (φ : X ≃ₜ Y)
    (hφ : φ '' range f = range g) (x : ↥(range f)ᶜ) :
    (complHomeomorphOfHomeomorphImageRangeEq φ hφ x : Y) = φ x :=
  rfl

/-- **Under standard Lean axioms, smooth converse of Gordon–Luecke**: if an ambient diffeomorphism
of `S³` carries
`range K₁` onto `range K₂`, then the knot complements are homeomorphic. -/
theorem nonempty_compl_homeomorph_of_diffeomorph_image_range_eq
    {K₁ K₂ : SmoothCircleEmbedding (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hφ : φ '' range (K₁ : Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
      range (K₂ : Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    Nonempty (↥(range (K₁ : Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))ᶜ ≃ₜ
      ↥(range (K₂ : Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))ᶜ) :=
  ⟨complHomeomorphOfHomeomorphImageRangeEq φ.toHomeomorph hφ⟩

/-- **Unknot self-complement base case**: the unknot complement is homeomorphic to itself, and
the identity diffeomorphism of `S³` carries `range unknot` onto `range unknot`. -/
theorem exists_diffeomorph_image_range_eq_unknot_self :
    Nonempty (↥(range (unknot : Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))ᶜ ≃ₜ
      ↥(range (unknot : Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))ᶜ) ∧
    ∃ φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ⟮𝓡 3, 𝓡 3⟯
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      φ '' range (unknot : Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
        range (unknot : Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  ⟨⟨Homeomorph.refl _⟩, _root_.Diffeomorph.refl (𝓡 3) _ ∞, by simp⟩

/-- **Mirror complement homeomorphism**: every smooth knot `K` in `S³` and its mirror image
`K.mirror` have homeomorphic complements, via the hyperplane reflection of `S³`. -/
def complHomeomorphMirror
    (K : SmoothCircleEmbedding (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    ↥(range (K : Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))ᶜ ≃ₜ
      ↥(range (K.mirror : Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))ᶜ :=
  complHomeomorphOfHomeomorphImageRangeEq
    ((ℝ ∙ EuclideanSpace.single (Fin.last 3) (1 : ℝ))ᗮ.reflection.unitSphereDiffeomorph
      (n := 3) (k := 3) ∞).toHomeomorph
    K.range_mirror.symm

/-- **Orientation-reversing sharpness witness for Gordon–Luecke**: the hyperplane reflection of
`ℝ⁴` has determinant `-1` (reversing the orientation of `S³`) and induces a diffeomorphism of
`S³` carrying `range K` onto `range K.mirror`. In particular, for chiral knots (such as the
trefoil), homeomorphic complements do not force an orientation-preserving ambient isotopy. -/
theorem exists_orientationReversing_diffeomorph_image_range_mirror
    (K : SmoothCircleEmbedding (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    ∃ e : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4),
      (LinearEquiv.det e.toLinearEquiv : ℝ) = -1 ∧
      (e.unitSphereDiffeomorph (n := 3) (k := 3) ∞) ''
        range (K : Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
        range (K.mirror : Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  ⟨(ℝ ∙ EuclideanSpace.single (Fin.last 3) (1 : ℝ))ᗮ.reflection,
    linearEquiv_det_reflection_orthogonal_singleton (by simp),
    K.range_mirror.symm⟩

/-- **Explicit mirror complement witness on the trefoil**: the right-handed `(2, 3)` torus knot
and the left-handed `(2, -3)` torus knot have homeomorphic complements in `S³`. -/
def complHomeomorphRightHandedTrefoilMirror :
    ↥(range (rightHandedTrefoil : Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))ᶜ ≃ₜ
      ↥(range (torusKnot 2 (-3) (Int.isCoprime_iff_gcd_eq_one.2 rfl) :
        Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))ᶜ :=
  (complHomeomorphMirror rightHandedTrefoil).trans <|
    Homeomorph.setCongr <| by rw [rightHandedTrefoil_eq_torusKnot, mirror_torusKnot]

end GordonLueckeWitnesses

end TauCeti
