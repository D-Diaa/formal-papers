/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.HomogeneousPseudoRiemannian.EulerArnold
public import PaperLib.Geometry.HomogeneousPseudoRiemannian.IsometryAction
public import TauCeti.Geometry.Manifold.Algebra.Quotient
public import TauCeti.Topology.Algebra.ConstMulAction

import TauCeti.Topology.Covering.Convex

/-!
# Pseudo-Riemannian Metric Descent, Discrete Subgroups, and Quotient Geodesics

Smooth descent of indefinite pseudo-Riemannian metrics along local diffeomorphisms and
discrete-subgroup coverings of Lie groups, geodesic lifting, coset holonomy criteria on `Γ \ G`,
and homogeneous right quotients `G ⧸ Γ`:

1. **General pseudo-Riemannian metric descent** (`ContMDiffNondegenerateMetric.descend` and
   `ContMDiffNondegenerateMetric.quotient`): descending any `ContMDiffNondegenerateMetric` along
   a surjective smooth local diffeomorphism with fibre-compatible metric, uniqueness, signature
   and Lorentzian preservation, and specialization to free properly discontinuous smooth isometric
   actions on `MulAction.orbitRel.Quotient G M`.
2. **Smooth curve and geodesic lifting**: lifting any `C^m` curve (`m ≤ ∞`) or geodesic on an open
   order-connected set `s ⊆ ℝ` along a covering pseudo-Riemannian local isometry.
3. **Discrete-subgroup left-quotient manifold `Γ \ G` and coset holonomy criteria**: Hausdorffness,
   covering projections, and the inversion homeomorphism
   `leftQuotientHomeomorphRightQuotient : MulAction.orbitRel.Quotient Γ G ≃ₜ G ⧸ Γ` yielding
   `CompactSpace (MulAction.orbitRel.Quotient Γ G) ↔ CompactSpace (G ⧸ Γ)`; unique descent
   `leftQuotientMetric Γ g hleft`; forward periodic closed-geodesic (stationary cosets) and weakly
   closed null-geodesic (radial cosets) criteria; converse lifting to direction-periodic
   Euler–Arnold trajectories with coset holonomy; and one-dimensional coset-conjugacy lemmas.
4. **Homogeneous right-quotient manifold `G ⧸ Γ` for bi-invariant metrics**: descent
   `rightQuotientMetric Γ g hright` along `QuotientGroup.mk`, left-translation isometries yielding
   `IsHomogeneousPseudoRiemannian`, and periodic closed geodesics from `mulInvariantExp v ∈ Γ`.
5. **Nontrivial witness**: `AddCircle 1 = ℝ ⧸ AddSubgroup.zmultiples 1` with `descendedCircleMetric`
   agreeing with `circleRiemannianNondegenerateMetric` (compact, nontrivial, signature `(1, 0)`).

## Main declarations

* `TauCeti.Manifold.ContMDiffNondegenerateMetric.descend`, `descend_apply_mfderiv`,
  `eq_descend_of_apply_mfderiv`, `isPseudoLocalIsometry_descend`, `signature_descend`,
  `isLorentzianMetric_descend_iff`, `quotient`, `isPseudoLocalIsometry_quotientMk`,
  `signature_quotient`, `isLorentzianMetric_quotient_iff`.
* `TauCeti.Manifold.ContMDiffNondegenerateMetric.IsPseudoLocalIsometry.exists_geodesic_lift`.
* `TauCeti.Manifold.leftQuotientHomeomorphRightQuotient`,
  `TauCeti.Manifold.compactSpace_leftQuotient_iff_compactSpace_quotientGroup`,
  `TauCeti.Manifold.leftQuotientMetric`,
  `TauCeti.Manifold.isPseudoLocalIsometry_leftQuotientMk`,
  `TauCeti.Manifold.isPeriodicPseudoGeodesic_leftQuotient_coset`,
  `TauCeti.Manifold.isWeaklyClosedPseudoGeodesicOn_leftQuotient_radial`,
  `TauCeti.Manifold.exists_lift_of_isClosedPseudoGeodesicOn_leftQuotient`,
  `TauCeti.Manifold.exists_lift_of_isWeaklyClosedPseudoGeodesicOn_leftQuotient`,
  `TauCeti.Manifold.coset_holonomy_of_const_leftTrivializedVelocity`,
  `TauCeti.Manifold.coset_holonomy_of_radial_leftTrivializedVelocity`.
* `TauCeti.Manifold.rightQuotientMetric`,
  `TauCeti.Manifold.isPseudoLocalIsometry_rightQuotientMk`,
  `TauCeti.Manifold.isHomogeneousPseudoRiemannian_rightQuotientMetric`,
  `TauCeti.Manifold.isPeriodicPseudoGeodesic_rightQuotient_exp`.
* `TauCeti.Manifold.descendedCircleMetric`, `TauCeti.Manifold.descendedCircleMetric_witness`.
-/

@[expose] public section

open Bundle CovariantDerivative FiberBundle Filter Function Manifold Set Topology
open scoped ContDiff Manifold Topology

noncomputable section

/-! ### 1. General Descent of Smooth Nondegenerate Metrics -/

namespace TauCeti.Manifold.ContMDiffNondegenerateMetric

section Descend

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  (g : ContMDiffNondegenerateMetric (I := I) (M := M)) {f : M → N}
  (hf : IsLocalDiffeomorph I J ∞ f) (hsurj : Surjective f)
  (hg : ∀ (x x' : M) (v w : TangentSpace I x) (v' w' : TangentSpace I x'), f x = f x' →
    mfderiv I J f x v = mfderiv I J f x' v' → mfderiv I J f x w = mfderiv I J f x' w' →
    g x v w = g x' v' w')

omit [IsManifold I ∞ M] [IsManifold J ∞ N] in
include hf in
private theorem isInvertible_mfderiv_descend (x : M) : (mfderiv I J f x).IsInvertible :=
  hf.isInvertible_mfderiv (by simp) x

/-- Descend a smooth nondegenerate metric `g` on `M` along a surjective smooth local
diffeomorphism `f : M → N` whose fibrewise metric pairings are compatible with `f`. -/
def descend : ContMDiffNondegenerateMetric (I := J) (M := N) where
  toContMDiffSection :=
    { toFun := fun y ↦
        (ContinuousLinearMap.precomp ℝ (mfderiv I J f (surjInv hsurj y)).inverse).comp
          ((g (surjInv hsurj y)).comp (mfderiv I J f (surjInv hsurj y)).inverse)
      contMDiff_toFun := fun y ↦ by
        obtain ⟨x, rfl⟩ := hsurj y
        have hloc := hf x
        set s := hloc.localInverse
        have hsm : ContMDiffAt J (J.prod 𝓘(ℝ, F →L[ℝ] F →L[ℝ] ℝ)) ∞
            (fun z ↦ TotalSpace.mk' (F →L[ℝ] F →L[ℝ] ℝ)
              (E := fun y : N ↦ TangentSpace J y →L[ℝ] TangentSpace J y →L[ℝ] ℝ) z
              ((ContinuousLinearMap.precomp ℝ (mfderiv J I s z)).comp
                ((g (s z)).comp (mfderiv J I s z)))) (f x) := by
          have : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
          have : IsManifold J 1 N := IsManifold.of_le (n := ∞) (by simp)
          exact Bundle.contMDiffAt_bilinearForm_pullback (n := ∞)
            (g.contMDiff (s (f x))) hloc.contMDiffAt_localInverse
        refine hsm.congr_of_eventuallyEq ?_
        filter_upwards [s.open_source.mem_nhds hloc.localInverse_mem_source] with z hz
        have hzs : f (s z) = z := hloc.localInverse_right_inv hz
        have hds (u : TangentSpace J z) : mfderiv I J f (s z) (mfderiv J I s z u) = u := by
          have hsd : MDifferentiableAt J I s z :=
            (hloc.contMDiffOn_localInverse.contMDiffAt
              (s.open_source.mem_nhds hz)).mdifferentiableAt (by simp)
          have hcomp : f ∘ s =ᶠ[𝓝 z] id := Filter.eventuallyEq_of_mem
            (s.open_source.mem_nhds hz) hloc.localInverse_eqOn_right
          have h := mfderiv_comp z ((hf (s z)).mdifferentiableAt (by simp)) hsd
          rw [hcomp.mfderiv_eq, mfderiv_id] at h
          exact (DFunLike.congr_fun h u).symm
        have hinv := isInvertible_mfderiv_descend hf (surjInv hsurj z)
        congr 1; ext v w
        exact hg _ _ _ _ _ _ ((surjInv_eq hsurj z).trans hzs.symm)
          ((hinv.self_apply_inverse v).trans (hds v).symm)
          ((hinv.self_apply_inverse w).trans (hds w).symm) }
  symm y := ⟨fun v w ↦ g.apply_comm (surjInv hsurj y) _ _⟩
  nondegenerate y := by
    set x := surjInv hsurj y
    have hinv := isInvertible_mfderiv_descend hf x
    have hleft : ∀ v : TangentSpace J y,
        (∀ w : TangentSpace J y,
          g x ((mfderiv I J f x).inverse v) ((mfderiv I J f x).inverse w) = 0) → v = 0 := by
      intro v hv
      have hu : (mfderiv I J f x).inverse v = 0 := (g.nondegenerate x).1 _ fun u ↦ by
        have h1 := hv (mfderiv I J f x u); rwa [hinv.inverse_apply_self] at h1
      have h2 := hinv.self_apply_inverse v; rw [hu, map_zero] at h2; exact h2.symm
    exact ⟨hleft, fun v hv ↦ hleft v fun w ↦ (g.apply_comm x _ _).trans (hv w)⟩

theorem descend_def (y : N) :
    g.descend hf hsurj hg y =
      (ContinuousLinearMap.precomp ℝ (mfderiv I J f (surjInv hsurj y)).inverse).comp
        ((g (surjInv hsurj y)).comp (mfderiv I J f (surjInv hsurj y)).inverse) := rfl

/-- Evaluation of `g.descend` at `y = f x` on differential images `df_x v`, `df_x w`. -/
theorem descend_apply_mfderiv_of_eq {x : M} {y : N} (h : f x = y) (v w : TangentSpace I x) :
    g.descend hf hsurj hg y (mfderiv I J f x v) (mfderiv I J f x w) = g x v w := by
  have hinv := isInvertible_mfderiv_descend hf (surjInv hsurj y)
  exact hg _ _ _ _ _ _ ((surjInv_eq hsurj y).trans h.symm) (hinv.self_apply_inverse _)
    (hinv.self_apply_inverse _)

@[simp, grind =]
theorem descend_apply_mfderiv (x : M) (v w : TangentSpace I x) :
    g.descend hf hsurj hg (f x) (mfderiv I J f x v) (mfderiv I J f x w) = g x v w :=
  g.descend_apply_mfderiv_of_eq hf hsurj hg rfl v w

/-- The projection `f : M → N` is a pseudo-Riemannian local isometry from `g` to `g.descend`. -/
theorem isPseudoLocalIsometry_descend : g.IsPseudoLocalIsometry (g.descend hf hsurj hg) f :=
  ⟨hf, g.descend_apply_mfderiv hf hsurj hg⟩

/-- Uniqueness of the descended metric: any smooth nondegenerate metric on `N` pulling back along
`f` to `g` equals `g.descend`. -/
theorem eq_descend_of_apply_mfderiv (h : ContMDiffNondegenerateMetric (I := J) (M := N))
    (hpull : ∀ (x : M) (v w : TangentSpace I x),
      h (f x) (mfderiv I J f x v) (mfderiv I J f x w) = g x v w) :
    h = g.descend hf hsurj hg := by
  ext y v w
  obtain ⟨x, rfl⟩ := hsurj y
  have hinv := isInvertible_mfderiv_descend hf x
  obtain ⟨v', rfl⟩ : ∃ u, mfderiv I J f x u = v := ⟨_, hinv.self_apply_inverse v⟩
  obtain ⟨w', rfl⟩ : ∃ u, mfderiv I J f x u = w := ⟨_, hinv.self_apply_inverse w⟩
  rw [hpull, g.descend_apply_mfderiv]

@[simp]
theorem signature_descend (x : M) : (g.descend hf hsurj hg).signature (f x) = g.signature x :=
  (g.isPseudoLocalIsometry_descend hf hsurj hg).signature_eq x

/-- `g.descend` is a Lorentzian metric of spatial dimension `n` iff `g` is. -/
theorem isLorentzianMetric_descend_iff (n : ℕ) :
    IsLorentzianMetric n (g.descend hf hsurj hg) ↔ IsLorentzianMetric n g := by
  simp only [isLorentzianMetric_iff]
  refine ⟨fun h x ↦ (g.signature_descend hf hsurj hg x).symm.trans (h (f x)), fun h y ↦ ?_⟩
  obtain ⟨x, rfl⟩ := hsurj y; exact (g.signature_descend hf hsurj hg x).trans (h x)

end Descend

section QuotientDescent

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {G : Type*} [Group G] [MulAction G M]
  [ProperlyDiscontinuousSMul G M] [ContinuousConstSMul G M]
  [IsCancelSMul G M] [T2Space M] [LocallyCompactSpace M] [ContMDiffConstSMul I ∞ G M]
  (g : ContMDiffNondegenerateMetric (I := I) (M := M))

/-- A `G`-invariant smooth nondegenerate metric is compatible with the orbit projection
`Quotient.mk (MulAction.orbitRel G M)`. -/
theorem apply_eq_of_quotientMk_eq
    (hg : ∀ (a : G) (x : M) (v w : TangentSpace I x),
      g (a • x) (mfderiv I I (a • ·) x v) (mfderiv I I (a • ·) x w) = g x v w)
    (x x' : M) (v w : TangentSpace I x) (v' w' : TangentSpace I x')
    (hx : Quotient.mk (MulAction.orbitRel G M) x = Quotient.mk (MulAction.orbitRel G M) x')
    (hv : mfderiv I I (Quotient.mk (MulAction.orbitRel G M)) x v =
      mfderiv I I (Quotient.mk (MulAction.orbitRel G M)) x' v')
    (hw : mfderiv I I (Quotient.mk (MulAction.orbitRel G M)) x w =
      mfderiv I I (Quotient.mk (MulAction.orbitRel G M)) x' w') :
    g x v w = g x' v' w' := by
  obtain ⟨a, ha⟩ := Quotient.exact hx.symm
  dsimp only at ha; subst ha
  have hq := TauCeti.isLocalDiffeomorph_quotientMk (I := I) (n := ∞) (G := G) (M := M)
  have hmap (u : TangentSpace I x) (u' : TangentSpace I (a • x))
      (hu : mfderiv I I (Quotient.mk (MulAction.orbitRel G M)) x u =
        mfderiv I I (Quotient.mk (MulAction.orbitRel G M)) (a • x) u') :
      mfderiv I I (a • ·) x u = u' := by
    refine (hq.isInvertible_mfderiv (by simp) (a • x)).injective ?_
    rw [TauCeti.mfderiv_quotientMk_smul_apply (n := ∞) (by simp)
      ((hq (a • x)).mdifferentiableAt (by simp)), hu]
  rw [← hmap v v' hv, ← hmap w w' hw, hg]

/-- The smooth nondegenerate metric on `MulAction.orbitRel.Quotient G M` descended from a
`G`-invariant metric `g` under a free, properly discontinuous smooth action. -/
def quotient
    (hg : ∀ (a : G) (x : M) (v w : TangentSpace I x),
      g (a • x) (mfderiv I I (a • ·) x v) (mfderiv I I (a • ·) x w) = g x v w) :
    ContMDiffNondegenerateMetric (I := I) (M := MulAction.orbitRel.Quotient G M) :=
  g.descend (TauCeti.isLocalDiffeomorph_quotientMk (I := I) (n := ∞) (G := G) (M := M))
    Quotient.mk_surjective (g.apply_eq_of_quotientMk_eq hg)

theorem quotient_def
    (hg : ∀ (a : G) (x : M) (v w : TangentSpace I x),
      g (a • x) (mfderiv I I (a • ·) x v) (mfderiv I I (a • ·) x w) = g x v w) :
    g.quotient hg =
      g.descend (TauCeti.isLocalDiffeomorph_quotientMk (I := I) (n := ∞) (G := G) (M := M))
        Quotient.mk_surjective (g.apply_eq_of_quotientMk_eq hg) := rfl

@[simp, grind =]
theorem quotient_apply_mfderiv
    (hg : ∀ (a : G) (x : M) (v w : TangentSpace I x),
      g (a • x) (mfderiv I I (a • ·) x v) (mfderiv I I (a • ·) x w) = g x v w)
    (x : M) (v w : TangentSpace I x) :
    g.quotient hg (Quotient.mk (MulAction.orbitRel G M) x)
        (mfderiv I I (Quotient.mk (MulAction.orbitRel G M)) x v)
        (mfderiv I I (Quotient.mk (MulAction.orbitRel G M)) x w) = g x v w :=
  g.descend_apply_mfderiv _ _ _ x v w

/-- The orbit projection `M → MulAction.orbitRel.Quotient G M` is a pseudo-Riemannian local
isometry onto `g.quotient hg`. -/
theorem isPseudoLocalIsometry_quotientMk
    (hg : ∀ (a : G) (x : M) (v w : TangentSpace I x),
      g (a • x) (mfderiv I I (a • ·) x v) (mfderiv I I (a • ·) x w) = g x v w) :
    g.IsPseudoLocalIsometry (g.quotient hg) (Quotient.mk (MulAction.orbitRel G M)) :=
  g.isPseudoLocalIsometry_descend _ _ _

@[simp]
theorem signature_quotient
    (hg : ∀ (a : G) (x : M) (v w : TangentSpace I x),
      g (a • x) (mfderiv I I (a • ·) x v) (mfderiv I I (a • ·) x w) = g x v w) (x : M) :
    (g.quotient hg).signature (Quotient.mk (MulAction.orbitRel G M) x) = g.signature x :=
  g.signature_descend _ _ _ x

/-- `g.quotient hg` is Lorentzian of spatial dimension `n` iff `g` is. -/
theorem isLorentzianMetric_quotient_iff
    (hg : ∀ (a : G) (x : M) (v w : TangentSpace I x),
      g (a • x) (mfderiv I I (a • ·) x v) (mfderiv I I (a • ·) x w) = g x v w) (n : ℕ) :
    IsLorentzianMetric n (g.quotient hg) ↔ IsLorentzianMetric n g :=
  g.isLorentzianMetric_descend_iff _ _ _ n

/-- Uniqueness of `g.quotient hg` as the smooth nondegenerate metric pulling back to `g`. -/
theorem eq_quotient_of_apply_mfderiv
    (hg : ∀ (a : G) (x : M) (v w : TangentSpace I x),
      g (a • x) (mfderiv I I (a • ·) x v) (mfderiv I I (a • ·) x w) = g x v w)
    (h : ContMDiffNondegenerateMetric (I := I) (M := MulAction.orbitRel.Quotient G M))
    (hpull : ∀ (x : M) (v w : TangentSpace I x),
      h (Quotient.mk (MulAction.orbitRel G M) x)
        (mfderiv I I (Quotient.mk (MulAction.orbitRel G M)) x v)
        (mfderiv I I (Quotient.mk (MulAction.orbitRel G M)) x w) = g x v w) :
    h = g.quotient hg :=
  g.eq_descend_of_apply_mfderiv _ _ _ h hpull

end QuotientDescent

/-! ### 2. Smooth Curve and Geodesic Lifting Along Covering Local Isometries -/

section GeodesicLift

variable {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  {H₁ : Type*} [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁}
  {M₁ : Type*} [TopologicalSpace M₁] [ChartedSpace H₁ M₁] [IsManifold I₁ ∞ M₁]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  {H₂ : Type*} [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂}
  {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace H₂ M₂] [IsManifold I₂ ∞ M₂]

omit [IsManifold I₁ ∞ M₁] [IsManifold I₂ ∞ M₂] in
/-- Smooth lifting of a `C^m` curve (`m ≤ ∞`) on an order-connected set `s ⊆ ℝ` along a smooth
covering local diffeomorphism `p : M₁ → M₂`. -/
theorem exists_contMDiffOn_lift_of_isCoveringMap {p : M₁ → M₂} (hcov : IsCoveringMap p)
    (hld : IsLocalDiffeomorph I₁ I₂ ∞ p) {m : ℕ∞ω} (hm : m ≤ ∞) {γ : ℝ → M₂} {s : Set ℝ}
    (hord : s.OrdConnected) (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I₂ m γ s)
    {t₀ : ℝ} (ht₀ : t₀ ∈ s) {x₀ : M₁} (hx₀ : p x₀ = γ t₀) :
    ∃ γ_lift : ℝ → M₁, ContMDiffOn 𝓘(ℝ, ℝ) I₁ m γ_lift s ∧ γ_lift t₀ = x₀ ∧
      ∀ t ∈ s, p (γ_lift t) = γ t := by
  classical
  let fC : C(s, M₂) := ⟨fun t : s ↦ γ t.1, hγ.continuousOn.domRestrict⟩
  obtain ⟨F, ⟨hFt₀, hFcomp⟩, _⟩ :=
    hcov.existsUnique_continuousMap_lifts_of_convex hord.convex fC ⟨t₀, ht₀⟩ x₀ hx₀
  let γ_lift : ℝ → M₁ := fun t ↦ if ht : t ∈ s then F ⟨t, ht⟩ else x₀
  have hγ_t₀ : γ_lift t₀ = x₀ := by simp [γ_lift, ht₀, hFt₀]
  have hγ_proj : ∀ t ∈ s, p (γ_lift t) = γ t := fun t ht ↦ by
    have h : p (F ⟨t, ht⟩) = γ t := congrFun hFcomp ⟨t, ht⟩
    simpa [γ_lift, ht] using h
  have hγ_cont : ContinuousOn γ_lift s := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact F.continuous.congr fun ⟨t, ht⟩ ↦ by simp [γ_lift, ht]
  have hcomp_sm : ContMDiffOn 𝓘(ℝ, ℝ) I₂ m (p ∘ γ_lift) s := hγ.congr fun t ht ↦ hγ_proj t ht
  have hγ_sm : ContMDiffOn 𝓘(ℝ, ℝ) I₁ m γ_lift s := fun t ht ↦ by
    have hloc := hld (γ_lift t)
    have hcomp_at : ContMDiffWithinAt 𝓘(ℝ, ℝ) I₁ m (hloc.localInverse ∘ (p ∘ γ_lift)) s t :=
      (hloc.contMDiffAt_localInverse.of_le hm).comp_contMDiffWithinAt t (hcomp_sm t ht)
    have heq : Filter.EventuallyEq (nhdsWithin t s) (hloc.localInverse ∘ (p ∘ γ_lift)) γ_lift :=
      hloc.localInverse_eventuallyEq_left.comp_tendsto (hγ_cont t ht)
    exact hcomp_at.congr_of_eventuallyEq heq.symm
      (hloc.localInverse_left_inv hloc.localInverse_mem_target).symm
  exact ⟨γ_lift, hγ_sm, hγ_t₀, hγ_proj⟩

/-- Geodesic lifting along a covering pseudo-Riemannian local isometry on an open order-connected
parameter set `s ⊆ ℝ`. -/
theorem IsPseudoLocalIsometry.exists_geodesic_lift [FiniteDimensional ℝ E₁] [FiniteDimensional ℝ E₂]
    {g₁ : ContMDiffNondegenerateMetric (I := I₁) (M := M₁)}
    {g₂ : ContMDiffNondegenerateMetric (I := I₂) (M := M₂)} {p : M₁ → M₂}
    (hp : g₁.IsPseudoLocalIsometry g₂ p) (hcov : IsCoveringMap p)
    {γ : ℝ → M₂} {s : Set ℝ} (hs : IsOpen s) (hord : s.OrdConnected)
    (hγ : g₂.IsPseudoGeodesicCurveOn γ s) {t₀ : ℝ} (ht₀ : t₀ ∈ s) {x₀ : M₁} (hx₀ : p x₀ = γ t₀) :
    ∃ γ_lift : ℝ → M₁, g₁.IsPseudoGeodesicCurveOn γ_lift s ∧ γ_lift t₀ = x₀ ∧
      ∀ t ∈ s, p (γ_lift t) = γ t := by
  obtain ⟨γ_lift, hγ_sm, hγ_t₀, hγ_proj⟩ :=
    exists_contMDiffOn_lift_of_isCoveringMap hcov hp.1 (by simp) hord hγ.contMDiffOn ht₀ hx₀
  have hcomp_geo : g₂.IsPseudoGeodesicCurveOn (p ∘ γ_lift) s := by
    refine ⟨hs.uniqueDiffOn, (hp.1.contMDiff.of_le (by simp)).comp_contMDiffOn hγ_sm, fun t ht ↦ ?_⟩
    have hev : (p ∘ γ_lift) =ᶠ[𝓝[s] t] γ :=
      eventuallyEq_of_mem self_mem_nhdsWithin fun r hr ↦ hγ_proj r hr
    have hacc := curveTensionWithin_congr (I := I₂) (cov := g₂.leviCivitaConnection)
      hev (hγ_proj t ht)
    rw [curveTensionWithin_def, curveTensionWithin_def, hγ.accelerationWithin_eq_zero t ht,
      map_zero] at hacc
    exact hacc
  exact ⟨γ_lift, (hp.isPseudoGeodesicCurveOn_comp_iff hγ_sm).mp hcomp_geo, hγ_t₀, hγ_proj⟩

end GeodesicLift

end TauCeti.Manifold.ContMDiffNondegenerateMetric

/-! ### 3. Discrete Subgroup Left-Quotient Manifold `Γ \ G` and Coset Holonomy Criteria -/

namespace TauCeti.Manifold

open _root_.LieAlgebra ContMDiffNondegenerateMetric

section LeftQuotientTopology

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (Γ : Subgroup G)

/-- Inversion homeomorphism `MulAction.orbitRel.Quotient Γ G ≃ₜ G ⧸ Γ` sending `[x] ↦ [x⁻¹]`. -/
def leftQuotientHomeomorphRightQuotient : MulAction.orbitRel.Quotient Γ G ≃ₜ G ⧸ Γ where
  toFun := Quotient.lift (fun x : G ↦ (QuotientGroup.mk x⁻¹ : G ⧸ Γ)) fun _ _ h ↦ by
    obtain ⟨γ, hγ⟩ := h
    change (γ : G) * _ = _ at hγ
    rw [QuotientGroup.eq, inv_inv, ← hγ, mul_inv_cancel_right]
    exact γ.2
  invFun := Quotient.lift (fun x : G ↦ Quotient.mk (MulAction.orbitRel Γ G) x⁻¹) fun x y h ↦ by
    have hxy : x⁻¹ * y ∈ Γ := QuotientGroup.leftRel_apply.mp h
    exact Quotient.sound ⟨⟨x⁻¹ * y, hxy⟩, by
      change (x⁻¹ * y) * y⁻¹ = x⁻¹; rw [mul_inv_cancel_right]⟩
  left_inv q := by
    induction q using Quotient.inductionOn with
    | h x => change Quotient.mk (MulAction.orbitRel Γ G) (x⁻¹)⁻¹ = _; rw [inv_inv]
  right_inv q := by
    induction q using Quotient.inductionOn with
    | h x => change (QuotientGroup.mk (x⁻¹)⁻¹ : G ⧸ Γ) = _; rw [inv_inv]
  continuous_toFun :=
    continuous_quot_lift _ (QuotientGroup.continuous_mk.comp continuous_inv)
  continuous_invFun :=
    continuous_quot_lift _ (continuous_quot_mk.comp continuous_inv)

theorem leftQuotientHomeomorphRightQuotient_def (x : G) :
    leftQuotientHomeomorphRightQuotient Γ (Quotient.mk (MulAction.orbitRel Γ G) x) =
      (QuotientGroup.mk x⁻¹ : G ⧸ Γ) := rfl

@[simp, grind =]
theorem leftQuotientHomeomorphRightQuotient_mk (x : G) :
    leftQuotientHomeomorphRightQuotient Γ (Quotient.mk (MulAction.orbitRel Γ G) x) =
      (QuotientGroup.mk x⁻¹ : G ⧸ Γ) := rfl

@[simp, grind =]
theorem leftQuotientHomeomorphRightQuotient_symm_mk (x : G) :
    (leftQuotientHomeomorphRightQuotient Γ).symm (QuotientGroup.mk x : G ⧸ Γ) =
      Quotient.mk (MulAction.orbitRel Γ G) x⁻¹ := rfl

/-- Cocompactness equivalence: the left quotient `Γ \ G` is compact iff `G ⧸ Γ` is compact. -/
theorem compactSpace_leftQuotient_iff_compactSpace_quotientGroup :
    CompactSpace (MulAction.orbitRel.Quotient Γ G) ↔ CompactSpace (G ⧸ Γ) :=
  ⟨fun _ ↦ (leftQuotientHomeomorphRightQuotient Γ).compactSpace,
    fun _ ↦ (leftQuotientHomeomorphRightQuotient Γ).symm.compactSpace⟩

end LeftQuotientTopology

section LeftQuotientManifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]

/-- The left quotient `Γ \ G` of a finite-dimensional Hausdorff smooth Lie group by a discrete
subgroup is Hausdorff (`T2Space`). -/
theorem t2Space_leftQuotient (I : ModelWithCorners ℝ E H) [LieGroup I ∞ G]
    [FiniteDimensional ℝ E] [T2Space G] (Γ : Subgroup G) [DiscreteTopology Γ] :
    T2Space (MulAction.orbitRel.Quotient Γ G) := by
  let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have : LocallyCompactSpace H := I.locallyCompactSpace
  let _ : LocallyCompactSpace G := ChartedSpace.locallyCompactSpace H G
  exact t2Space_of_properlyDiscontinuousSMul_of_t2Space

/-- The right quotient `G ⧸ Γ` of a finite-dimensional Hausdorff smooth Lie group by a discrete
subgroup is Hausdorff (`T2Space`). -/
theorem t2Space_rightQuotient (I : ModelWithCorners ℝ E H) [LieGroup I ∞ G]
    [FiniteDimensional ℝ E] [T2Space G] (Γ : Subgroup G) [DiscreteTopology Γ] :
    T2Space (G ⧸ Γ) := by
  let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have : T2Space (MulAction.orbitRel.Quotient Γ G) := t2Space_leftQuotient I Γ
  exact (leftQuotientHomeomorphRightQuotient Γ).symm.isEmbedding.t2Space

/-- The left-quotient projection `G → Γ \ G` is a quotient covering map for `Γ`. -/
theorem isQuotientCoveringMap_leftQuotientMk (I : ModelWithCorners ℝ E H) [LieGroup I ∞ G]
    [FiniteDimensional ℝ E] [T2Space G] (Γ : Subgroup G) [DiscreteTopology Γ] :
    IsQuotientCoveringMap (Quotient.mk (MulAction.orbitRel Γ G)) Γ := by
  let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have : LocallyCompactSpace H := I.locallyCompactSpace
  let _ : LocallyCompactSpace G := ChartedSpace.locallyCompactSpace H G
  exact isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul

/-- The left-quotient projection `G → Γ \ G` is a covering map. -/
theorem isCoveringMap_leftQuotientMk (I : ModelWithCorners ℝ E H) [LieGroup I ∞ G]
    [FiniteDimensional ℝ E] [T2Space G] (Γ : Subgroup G) [DiscreteTopology Γ] :
    IsCoveringMap (Quotient.mk (MulAction.orbitRel Γ G)) :=
  (isQuotientCoveringMap_leftQuotientMk I Γ).isCoveringMap

/-- The right-quotient projection `G → G ⧸ Γ` is a covering map. -/
theorem isCoveringMap_rightQuotientMk (I : ModelWithCorners ℝ E H) [LieGroup I ∞ G]
    (Γ : Subgroup G) [DiscreteTopology Γ] : IsCoveringMap (QuotientGroup.mk (s := Γ)) := by
  let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  exact (Γ.isQuotientCoveringMap
    (SetLike.isDiscrete_iff_discreteTopology.mpr inferInstance)).isCoveringMap

/-- The left-quotient projection `G → Γ \ G` is a smooth local diffeomorphism for the canonical
quotient manifold atlas on `MulAction.orbitRel.Quotient Γ G`. -/
theorem isLocalDiffeomorph_leftQuotientMk {I : ModelWithCorners ℝ E H} [LieGroup I ∞ G]
    [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] (Γ : Subgroup G)
    [DiscreteTopology Γ] : IsLocalDiffeomorph I I ∞ (Quotient.mk (MulAction.orbitRel Γ G)) :=
  TauCeti.isLocalDiffeomorph_quotientMk (I := I) (n := ∞) (G := Γ) (M := G)

end LeftQuotientManifold

section LeftInvariantHelper

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]

/-- Left-invariance of a pseudo-Riemannian metric `g` on `G` expressed via left translations. -/
theorem leftInvariant_of_mulInvariantVectorField
    (g : ContMDiffNondegenerateMetric (I := I) (M := G))
    (q : LinearMap.BilinForm ℝ (GroupLieAlgebra I G))
    (hL : ∀ (x : G) (u v : GroupLieAlgebra I G),
      g x (mulInvariantVectorField u x) (mulInvariantVectorField v x) = q u v)
    (a x : G) (v w : TangentSpace I x) :
    g (a * x) (mfderiv I I (a * ·) x v) (mfderiv I I (a * ·) x w) = g x v w := by
  let _ : ContMDiffMul I 1 G := ContMDiffMul.of_le (m := 1) (n := ∞) (by simp)
  obtain ⟨u₁, rfl⟩ : ∃ u₁ : GroupLieAlgebra I G, mulInvariantVectorField u₁ x = v :=
    ⟨_, TauCeti.mulInvariantVectorField_mfderiv_inv_mul v⟩
  obtain ⟨u₂, rfl⟩ : ∃ u₂ : GroupLieAlgebra I G, mulInvariantVectorField u₂ x = w :=
    ⟨_, TauCeti.mulInvariantVectorField_mfderiv_inv_mul w⟩
  rw [mfderiv_mul_left_mulInvariantVectorField, mfderiv_mul_left_mulInvariantVectorField,
    hL (a * x) u₁ u₂, hL x u₁ u₂]

end LeftInvariantHelper

section LeftQuotientMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
  (Γ : Subgroup G) [DiscreteTopology Γ]

/-- The unique smooth nondegenerate metric on `Γ \ G = MulAction.orbitRel.Quotient Γ G` descended
from a left-invariant metric `g` on `G`. -/
def leftQuotientMetric (g : ContMDiffNondegenerateMetric (I := I) (M := G))
    (hleft : ∀ (a x : G) (v w : TangentSpace I x),
      g (a * x) (mfderiv I I (a * ·) x v) (mfderiv I I (a * ·) x w) = g x v w) :
    ContMDiffNondegenerateMetric (I := I) (M := MulAction.orbitRel.Quotient Γ G) :=
  g.quotient (G := Γ) fun γ x v w ↦ hleft (γ : G) x v w

theorem leftQuotientMetric_def (g : ContMDiffNondegenerateMetric (I := I) (M := G))
    (hleft : ∀ (a x : G) (v w : TangentSpace I x),
      g (a * x) (mfderiv I I (a * ·) x v) (mfderiv I I (a * ·) x w) = g x v w) :
    leftQuotientMetric Γ g hleft = g.quotient (G := Γ) (fun γ x v w ↦ hleft (γ : G) x v w) := rfl

@[simp, grind =]
theorem leftQuotientMetric_apply_mfderiv (g : ContMDiffNondegenerateMetric (I := I) (M := G))
    (hleft : ∀ (a x : G) (v w : TangentSpace I x),
      g (a * x) (mfderiv I I (a * ·) x v) (mfderiv I I (a * ·) x w) = g x v w)
    (x : G) (v w : TangentSpace I x) :
    leftQuotientMetric Γ g hleft (Quotient.mk (MulAction.orbitRel Γ G) x)
        (mfderiv I I (Quotient.mk (MulAction.orbitRel Γ G)) x v)
        (mfderiv I I (Quotient.mk (MulAction.orbitRel Γ G)) x w) = g x v w :=
  g.quotient_apply_mfderiv (G := Γ) _ x v w

/-- The left-quotient projection `π_L : G → Γ \ G` is a pseudo-Riemannian local isometry from `g`
to `leftQuotientMetric Γ g hleft`. -/
theorem isPseudoLocalIsometry_leftQuotientMk (g : ContMDiffNondegenerateMetric (I := I) (M := G))
    (hleft : ∀ (a x : G) (v w : TangentSpace I x),
      g (a * x) (mfderiv I I (a * ·) x v) (mfderiv I I (a * ·) x w) = g x v w) :
    g.IsPseudoLocalIsometry (leftQuotientMetric Γ g hleft)
      (Quotient.mk (MulAction.orbitRel Γ G)) :=
  g.isPseudoLocalIsometry_quotientMk (G := Γ) _

/-- Uniqueness of `leftQuotientMetric Γ g hleft`. -/
theorem eq_leftQuotientMetric_of_apply_mfderiv (g : ContMDiffNondegenerateMetric (I := I) (M := G))
    (hleft : ∀ (a x : G) (v w : TangentSpace I x),
      g (a * x) (mfderiv I I (a * ·) x v) (mfderiv I I (a * ·) x w) = g x v w)
    (h : ContMDiffNondegenerateMetric (I := I) (M := MulAction.orbitRel.Quotient Γ G))
    (hpull : ∀ (x : G) (v w : TangentSpace I x),
      h (Quotient.mk (MulAction.orbitRel Γ G) x)
        (mfderiv I I (Quotient.mk (MulAction.orbitRel Γ G)) x v)
        (mfderiv I I (Quotient.mk (MulAction.orbitRel Γ G)) x w) = g x v w) :
    h = leftQuotientMetric Γ g hleft :=
  g.eq_quotient_of_apply_mfderiv (G := Γ) _ h hpull

@[simp]
theorem signature_leftQuotientMetric (g : ContMDiffNondegenerateMetric (I := I) (M := G))
    (hleft : ∀ (a x : G) (v w : TangentSpace I x),
      g (a * x) (mfderiv I I (a * ·) x v) (mfderiv I I (a * ·) x w) = g x v w) (x : G) :
    (leftQuotientMetric Γ g hleft).signature (Quotient.mk (MulAction.orbitRel Γ G) x) =
      g.signature x :=
  g.signature_quotient (G := Γ) _ x

/-- `leftQuotientMetric Γ g hleft` is Lorentzian of spatial dimension `n` iff `g` is. -/
theorem isLorentzianMetric_leftQuotientMetric_iff
    (g : ContMDiffNondegenerateMetric (I := I) (M := G))
    (hleft : ∀ (a x : G) (v w : TangentSpace I x),
      g (a * x) (mfderiv I I (a * ·) x v) (mfderiv I I (a * ·) x w) = g x v w) (n : ℕ) :
    IsLorentzianMetric n (leftQuotientMetric Γ g hleft) ↔ IsLorentzianMetric n g :=
  g.isLorentzianMetric_quotient_iff (G := Γ) _ n

end LeftQuotientMetric

/-! ### 4. Coset Holonomy Criteria and Geodesic Lifting on `Γ \ G` -/

private theorem exists_Ioo_collar_of_isOpen {s : Set ℝ} (hs : IsOpen s) (hord : s.OrdConnected)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ s) (ht₂ : t₂ ∈ s) :
    ∃ a b : ℝ, Ioo a b ⊆ s ∧ t₁ ∈ Ioo a b ∧ t₂ ∈ Ioo a b := by
  have hu₁ : min t₁ t₂ ∈ s := by rcases min_choice t₁ t₂ with h | h <;> rwa [h]
  have hu₂ : max t₁ t₂ ∈ s := by rcases max_choice t₁ t₂ with h | h <;> rwa [h]
  obtain ⟨r₁, hr₁, hball₁⟩ := Metric.isOpen_iff.mp hs (min t₁ t₂) hu₁
  obtain ⟨r₂, hr₂, hball₂⟩ := Metric.isOpen_iff.mp hs (max t₁ t₂) hu₂
  let δ := min r₁ r₂ / 2
  have hδ : 0 < δ := half_pos (lt_min hr₁ hr₂)
  refine ⟨min t₁ t₂ - δ, max t₁ t₂ + δ,
    Ioo_subset_Icc_self.trans (hord.out (hball₁ ?_) (hball₂ ?_)),
    ⟨by linarith [min_le_left t₁ t₂], by linarith [le_max_left t₁ t₂]⟩,
    ⟨by linarith [min_le_right t₁ t₂], by linarith [le_max_right t₁ t₂]⟩⟩
  · rw [Metric.mem_ball, Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hδ]
    exact (half_lt_self (lt_min hr₁ hr₂)).trans_le (min_le_left _ _)
  · rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos hδ]
    exact (half_lt_self (lt_min hr₁ hr₂)).trans_le (min_le_right _ _)

section LeftQuotientHolonomy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

private noncomputable local instance : CompleteSpace E := FiniteDimensional.completeSpace ℝ E

variable (Γ : Subgroup G) [DiscreteTopology Γ]
  (g : ContMDiffNondegenerateMetric (I := I) (M := G))
  (q : LinearMap.BilinForm ℝ (GroupLieAlgebra I G)) (hnd : q.Nondegenerate)
  (hL : ∀ (x : G) (u v : GroupLieAlgebra I G),
    g x (mulInvariantVectorField u x) (mulInvariantVectorField v x) = q u v)
include hL

/-- **Forward coset holonomy criterion (2a):** if `v ≠ 0` is a stationary Euler–Arnold direction
(`q.adAdjoint hnd v v = 0`) and `x₀ * exp(T • v) * x₀⁻¹ ∈ Γ` with `T ≠ 0`, then
`t ↦ π_L (x₀ * exp(t • v))` is a periodic closed geodesic on `(Γ \ G, leftQuotientMetric)` of
period `|T|` whose squared speed equals `q v v` (hence preserving causal character). -/
theorem isPeriodicPseudoGeodesic_leftQuotient_coset
    {x₀ : G} {v : GroupLieAlgebra I G} {T : ℝ}
    (hv : v ≠ 0) (hstat : q.adAdjoint hnd v v = 0) (hT : T ≠ 0)
    (hhol : x₀ * mulInvariantExp (I := I) (G := G) (T • v) * x₀⁻¹ ∈ Γ) :
    let hleft := leftInvariant_of_mulInvariantVectorField g q hL
    let gbar := leftQuotientMetric Γ g hleft
    let γbar : ℝ → MulAction.orbitRel.Quotient Γ G :=
      fun t ↦ Quotient.mk (MulAction.orbitRel Γ G)
        (x₀ * mulInvariantExp (I := I) (G := G) (t • v))
    gbar.IsPeriodicPseudoGeodesic γbar |T| ∧
      gbar (γbar 0) (curveVelocity I γbar 0) (curveVelocity I γbar 0) = q v v := by
  intro hleft gbar γbar
  let _ : ContMDiffMul I 1 G := ContMDiffMul.of_le (m := 1) (n := ∞) (by simp)
  let γ_up : ℝ → G := fun t ↦ x₀ * mulInvariantExp (I := I) (G := G) (t • v)
  have hγ_eq : γ_up = mulInvariantIntegralCurve v x₀ := funext fun r ↦ by
    dsimp only [γ_up]; rw [mulInvariantExp_smul]
    exact congrFun (mulInvariantIntegralCurve_eq_const_mul v x₀).symm r
  have hgeo_up : g.IsPseudoGeodesicCurve γ_up :=
    (isPseudoGeodesicCurve_coset_iff_adAdjoint_eq_zero g q hnd hL x₀ v).mpr hstat
  have hvel_up : curveVelocity I γ_up 0 = mulInvariantVectorField v x₀ := by
    rw [← mulInvariantVectorField_leftTrivializedVelocity γ_up 0, hγ_eq,
      leftTrivializedVelocity_mulInvariantIntegralCurve, mulInvariantIntegralCurve_zero]
  have hv_up_ne : curveVelocity I γ_up 0 ≠ 0 := by
    rw [hvel_up]; intro h0
    have h1 : mfderiv I I (x₀⁻¹ * ·) x₀ (mulInvariantVectorField v x₀) = 0 := by
      rw [h0]; exact (mfderiv I I (x₀⁻¹ * ·) x₀).map_zero
    exact hv ((TauCeti.mfderiv_inv_mul_mulInvariantVectorField v x₀).symm.trans h1)
  have hhol_abs : x₀ * mulInvariantExp (I := I) (G := G) (|T| • v) * x₀⁻¹ ∈ Γ := by
    rcases le_or_gt 0 T with hle | hlt
    · rwa [abs_of_nonneg hle]
    · rw [abs_of_neg hlt, neg_smul, mulInvariantExp_neg]
      simpa [mul_assoc] using Γ.inv_mem hhol
  have hper : Periodic γbar |T| := fun t ↦ by
    dsimp only [γbar]
    refine Quotient.sound ⟨⟨x₀ * mulInvariantExp (I := I) (G := G) (|T| • v) * x₀⁻¹, hhol_abs⟩, ?_⟩
    change (x₀ * mulInvariantExp (I := I) (G := G) (|T| • v) * x₀⁻¹) *
        (x₀ * mulInvariantExp (I := I) (G := G) (t • v)) =
      x₀ * mulInvariantExp (I := I) (G := G) ((t + |T|) • v)
    rw [add_comm t |T|, mulInvariantExp_add_smul]; simp only [mul_assoc, inv_mul_cancel_left]
  have hLI := isPseudoLocalIsometry_leftQuotientMk Γ g hleft
  have hper_geo : gbar.IsPeriodicPseudoGeodesic γbar |T| :=
    hLI.isPeriodicPseudoGeodesic_comp_of_periodic (abs_pos.mpr hT) hgeo_up hper hv_up_ne
  have hspeed : gbar (γbar 0) (curveVelocity I γbar 0) (curveVelocity I γbar 0) = q v v := by
    have hγbar_comp : γbar = Quotient.mk (MulAction.orbitRel Γ G) ∘ γ_up := rfl
    have hmap : curveVelocity I γbar 0 =
        mfderiv I I (Quotient.mk (MulAction.orbitRel Γ G)) (γ_up 0) (curveVelocity I γ_up 0) := by
      rw [hγbar_comp, ← curveVelocityWithin_univ,
        curveVelocityWithin_map (hLI.1.contMDiff.mdifferentiableAt (by simp))
          uniqueDiffWithinAt_univ (hgeo_up.mdifferentiableOn 0 (mem_univ 0)),
        curveVelocityWithin_univ]
    have hγ0 : γ_up 0 = x₀ := by simp [γ_up]
    change gbar (Quotient.mk (MulAction.orbitRel Γ G) (γ_up 0))
      (curveVelocity I γbar 0) (curveVelocity I γbar 0) = q v v
    rw [hmap, hLI.2 (γ_up 0) _ _]
    have hv_eq : TotalSpace.mk' E (γ_up 0) (curveVelocity I γ_up 0) =
        TotalSpace.mk' E x₀ (mulInvariantVectorField v x₀) := by rw [hvel_up, hγ0]
    have hpair : g (γ_up 0) (curveVelocity I γ_up 0) (curveVelocity I γ_up 0) =
        g x₀ (mulInvariantVectorField v x₀) (mulInvariantVectorField v x₀) := by
      have h1 : (curveVelocity I γ_up 0 : E) = (mulInvariantVectorField v x₀ : E) :=
        eq_of_heq (Bundle.TotalSpace.ext_iff.mp hv_eq).2
      clear hv_eq; revert h1; generalize curveVelocity I γ_up 0 = w; rw [hγ0]; intro h1
      have h2 : w = mulInvariantVectorField v x₀ := h1; rw [h2]
    exact hpair.trans (hL x₀ v v)
  exact ⟨hper_geo, hspeed⟩

/-- **Forward radial coset holonomy criterion (2b):** if `IsRadialEulerArnold q hnd v c` with
`c ≠ 0` and `x₀ * exp(s₀ • v) * x₀⁻¹ ∈ Γ` with `s₀ ≠ 0`, then
`t ↦ π_L (radialCosetGeodesic x₀ v c t)` on `radialDomain c` is a weakly closed null geodesic on
`(Γ \ G, leftQuotientMetric)` with explicit multiplier `Real.exp (c * s₀) ≠ 1`. -/
theorem isWeaklyClosedPseudoGeodesicOn_leftQuotient_radial
    {x₀ : G} {v : GroupLieAlgebra I G} {c s₀ : ℝ}
    (hv : IsRadialEulerArnold q hnd v c) (hc : c ≠ 0) (hs₀ : s₀ ≠ 0)
    (hhol : x₀ * mulInvariantExp (I := I) (G := G) (s₀ • v) * x₀⁻¹ ∈ Γ) :
    let hleft := leftInvariant_of_mulInvariantVectorField g q hL
    let gbar := leftQuotientMetric Γ g hleft
    let γbar : ℝ → MulAction.orbitRel.Quotient Γ G :=
      Quotient.mk (MulAction.orbitRel Γ G) ∘ radialCosetGeodesic x₀ v c
    gbar.IsWeaklyClosedPseudoGeodesicOn γbar (radialDomain c) ∧
      ∃ t₁ ∈ radialDomain c, t₁ ≠ 0 ∧ γbar t₁ = γbar 0 ∧
        curveVelocityWithin I γbar (radialDomain c) t₁ =
          Real.exp (c * s₀) • curveVelocityWithin I γbar (radialDomain c) 0 ∧
        Real.exp (c * s₀) ≠ 1 ∧
        ∀ t ∈ radialDomain c, gbar.IsNullAt (γbar t) (curveVelocityWithin I γbar (radialDomain c) t)
    := by
  intro hleft gbar γbar
  let _ : ContMDiffMul I 1 G := ContMDiffMul.of_le (m := 1) (n := ∞) (by simp)
  let γ_up := radialCosetGeodesic x₀ v c
  have hfrom := isPseudoGeodesicCurveOnFrom_radialCosetGeodesic g q hnd hL x₀ hv hc
  let t₁ : ℝ := (1 - Real.exp (-(c * s₀))) / c
  have h1ct₁ : 1 - c * t₁ = Real.exp (-(c * s₀)) := by dsimp [t₁]; field_simp [hc]; ring
  have ht₁_mem : t₁ ∈ radialDomain c := by rw [mem_radialDomain_iff, h1ct₁]; exact Real.exp_pos _
  have hcs₀_ne : c * s₀ ≠ 0 := mul_ne_zero hc hs₀
  have hμ_ne : Real.exp (c * s₀) ≠ 1 := fun h1 ↦ by
    have hlog1 := congrArg Real.log h1
    rw [Real.log_exp, Real.log_one] at hlog1; exact hcs₀_ne hlog1
  have ht₁_ne : t₁ ≠ 0 := fun h0 ↦ by
    have h1 : Real.exp (-(c * s₀)) = 1 := by rw [← h1ct₁, h0, mul_zero, sub_zero]
    have hlog1 := congrArg Real.log h1; rw [Real.log_exp, Real.log_one] at hlog1
    exact hcs₀_ne (neg_eq_zero.mp hlog1)
  have hlog : -Real.log (1 - c * t₁) / c = s₀ := by
    rw [h1ct₁, Real.log_exp, neg_neg, mul_div_cancel_left₀ s₀ hc]
  let δ : G → G := fun x ↦ (x₀ * mulInvariantExp (I := I) (G := G) (s₀ • v) * x₀⁻¹) * x
  have hδ_deck : Quotient.mk (MulAction.orbitRel Γ G) ∘ δ =
      Quotient.mk (MulAction.orbitRel Γ G) := funext fun x ↦ Quotient.sound ⟨⟨_, hhol⟩, rfl⟩
  have hpt : γ_up t₁ = δ (γ_up 0) := by
    dsimp only [γ_up, δ]
    rw [radialCosetGeodesic_def, radialCosetGeodesic_zero, hlog, inv_mul_cancel_right]
  have hv₀_ne : curveVelocityWithin I γ_up (radialDomain c) 0 ≠ 0 :=
    (isNullAt_curveVelocityWithin_radialCosetGeodesic g q hnd hL x₀ hv hc
      (zero_mem_radialDomain c)).1
  have hvel : (curveVelocityWithin I γ_up (radialDomain c) t₁ : E) =
      Real.exp (c * s₀) •
        (mfderiv I I δ (γ_up 0) (curveVelocityWithin I γ_up (radialDomain c) 0) : E) := by
    rw [curveVelocityWithin_radialCosetGeodesic x₀ v hc ht₁_mem,
      curveVelocityWithin_radialCosetGeodesic x₀ v hc (zero_mem_radialDomain c),
      show (1 - c * (0 : ℝ))⁻¹ • v = v by simp,
      show (1 - c * t₁)⁻¹ = Real.exp (c * s₀) by rw [h1ct₁, ← Real.exp_neg, neg_neg],
      mfderiv_mul_left_mulInvariantVectorField, mulInvariantVectorField_smul]
    change Real.exp (c * s₀) • (mulInvariantVectorField v (γ_up t₁) : E) =
      Real.exp (c * s₀) • (mulInvariantVectorField v (δ (γ_up 0)) : E)
    rw [hpt]
  have hLI := isPseudoLocalIsometry_leftQuotientMk Γ g hleft
  have hδ_diff : MDifferentiableAt I I δ (γ_up 0) :=
    (contMDiff_mul_left (n := ∞)).mdifferentiableAt (by simp)
  have hweak : gbar.IsWeaklyClosedPseudoGeodesicOn γbar (radialDomain c) :=
    hLI.isWeaklyClosedPseudoGeodesicOn_comp_of_deck hfrom.isPseudoGeodesicCurveOn hδ_deck hδ_diff
      ht₁_mem (zero_mem_radialDomain c) ht₁_ne hμ_ne hpt hv₀_ne hvel
  have hγbar_pt : γbar t₁ = γbar 0 := by
    change Quotient.mk _ (γ_up t₁) = Quotient.mk _ (γ_up 0)
    rw [hpt]; exact congrFun hδ_deck (γ_up 0)
  have hγbar_vel : curveVelocityWithin I γbar (radialDomain c) t₁ =
      Real.exp (c * s₀) • curveVelocityWithin I γbar (radialDomain c) 0 := by
    have hm₁ := curveVelocityWithin_map (hLI.1.contMDiff.mdifferentiableAt (by simp))
      ((isOpen_radialDomain c).uniqueDiffOn t₁ ht₁_mem)
      (hfrom.isPseudoGeodesicCurveOn.mdifferentiableOn t₁ ht₁_mem)
    have hm₀ := curveVelocityWithin_map (hLI.1.contMDiff.mdifferentiableAt (by simp))
      ((isOpen_radialDomain c).uniqueDiffOn 0 (zero_mem_radialDomain c))
      (hfrom.isPseudoGeodesicCurveOn.mdifferentiableOn 0 (zero_mem_radialDomain c))
    have hchain := DFunLike.congr_fun
      (mfderiv_comp (γ_up 0) (hLI.1.contMDiff.mdifferentiableAt (by simp)) hδ_diff)
      (curveVelocityWithin I γ_up (radialDomain c) 0)
    simp only [ContinuousLinearMap.comp_apply] at hchain
    have hdeck_mf : (mfderiv I I (Quotient.mk (MulAction.orbitRel Γ G)) (δ (γ_up 0))
        (mfderiv I I δ (γ_up 0) (curveVelocityWithin I γ_up (radialDomain c) 0)) : E) =
        (mfderiv I I (Quotient.mk (MulAction.orbitRel Γ G)) (γ_up 0)
          (curveVelocityWithin I γ_up (radialDomain c) 0) : E) :=
      hchain.symm.trans (congrArg (fun f : G → MulAction.orbitRel.Quotient Γ G ↦
        (mfderiv I I f (γ_up 0) (curveVelocityWithin I γ_up (radialDomain c) 0) : E)) hδ_deck)
    have hcast : (mfderiv I I (Quotient.mk (MulAction.orbitRel Γ G)) (γ_up t₁)
        (curveVelocityWithin I γ_up (radialDomain c) t₁) : E) =
        Real.exp (c * s₀) • (mfderiv I I (Quotient.mk (MulAction.orbitRel Γ G)) (γ_up 0)
          (curveVelocityWithin I γ_up (radialDomain c) 0) : E) := by
      have h1 := congrArg₂ (fun (x : G) (w : E) ↦
        (mfderiv I I (Quotient.mk (MulAction.orbitRel Γ G)) x w : E)) hpt hvel
      have hlin : (mfderiv I I (Quotient.mk (MulAction.orbitRel Γ G)) (δ (γ_up 0))
          (Real.exp (c * s₀) • mfderiv I I δ (γ_up 0)
            (curveVelocityWithin I γ_up (radialDomain c) 0)) : E) =
          Real.exp (c * s₀) • (mfderiv I I (Quotient.mk (MulAction.orbitRel Γ G)) (δ (γ_up 0))
            (mfderiv I I δ (γ_up 0) (curveVelocityWithin I γ_up (radialDomain c) 0)) : E) :=
        (mfderiv I I (Quotient.mk (MulAction.orbitRel Γ G)) (δ (γ_up 0))).map_smul _ _
      exact h1.trans (hlin.trans (congrArg (Real.exp (c * s₀) • ·) hdeck_mf))
    exact hm₁.trans (hcast.trans (congrArg (Real.exp (c * s₀) • ·) hm₀.symm))
  have hnull : ∀ t ∈ radialDomain c,
      gbar.IsNullAt (γbar t) (curveVelocityWithin I γbar (radialDomain c) t) := fun t ht ↦ by
    have hm := curveVelocityWithin_map (hLI.1.contMDiff.mdifferentiableAt (by simp))
      ((isOpen_radialDomain c).uniqueDiffOn t ht)
      (hfrom.isPseudoGeodesicCurveOn.mdifferentiableOn t ht)
    change gbar.IsNullAt (Quotient.mk _ (γ_up t)) (curveVelocityWithin I γbar (radialDomain c) t)
    rw [hm, hLI.isNullAt_mfderiv_iff]
    exact (isNullAt_curveVelocityWithin_radialCosetGeodesic g q hnd hL x₀ hv hc ht).2
  exact ⟨hweak, t₁, ht₁_mem, ht₁_ne, hγbar_pt, hγbar_vel, hμ_ne, hnull⟩

/-- Core converse lifting lemma: given a geodesic `γbar` on `(Γ \ G, leftQuotientMetric)` over an
open order-connected set `s ⊆ ℝ` with `γbar t₁ = γbar t₂`, `γbar'(t₂) ≠ 0`, and
`γbar'(t₁) = μ • γbar'(t₂)`, there exists a geodesic lift `γ_up : ℝ → G` on `s` projecting to `γbar`
whose left-trivialized velocity `u` solves the Euler–Arnold equation on `s`, satisfies `u t₂ ≠ 0`
and `u t₁ = μ • u t₂`, and whose endpoints satisfy `γ_up t₁ * (γ_up t₂)⁻¹ ∈ Γ`. -/
theorem exists_geodesic_lift_and_holonomy_leftQuotient
    {γbar : ℝ → MulAction.orbitRel.Quotient Γ G} {s : Set ℝ}
    (hs : IsOpen s) (hord : s.OrdConnected)
    (hgeo : (leftQuotientMetric Γ g
      (leftInvariant_of_mulInvariantVectorField g q hL)).IsPseudoGeodesicCurveOn γbar s)
    {t₁ t₂ μ : ℝ} (ht₁ : t₁ ∈ s) (ht₂ : t₂ ∈ s) (hpt : γbar t₁ = γbar t₂)
    (hv₂ : curveVelocityWithin I γbar s t₂ ≠ 0)
    (hvel : curveVelocityWithin I γbar s t₁ = μ • curveVelocityWithin I γbar s t₂) :
    ∃ γ_up : ℝ → G, g.IsPseudoGeodesicCurveOn γ_up s ∧
      (∀ t ∈ s, Quotient.mk (MulAction.orbitRel Γ G) (γ_up t) = γbar t) ∧
      IsEulerArnoldSolutionOn q hnd (leftTrivializedVelocityWithin I γ_up s) s ∧
      leftTrivializedVelocityWithin I γ_up s t₂ ≠ 0 ∧
      leftTrivializedVelocityWithin I γ_up s t₁ = μ • leftTrivializedVelocityWithin I γ_up s t₂ ∧
      γ_up t₁ * (γ_up t₂)⁻¹ ∈ Γ := by
  let _ : ContMDiffMul I 1 G := ContMDiffMul.of_le (m := 1) (n := ∞) (by simp)
  let hleft := leftInvariant_of_mulInvariantVectorField g q hL
  have hLI := isPseudoLocalIsometry_leftQuotientMk Γ g hleft
  have hcov : IsCoveringMap (Quotient.mk (MulAction.orbitRel Γ G)) :=
    (isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul (G := Γ) (E := G)).isCoveringMap
  obtain ⟨x₀, hx₀⟩ := Quotient.mk_surjective (γbar t₂)
  obtain ⟨γ_up, hγ_geo, _, hγ_proj⟩ := hLI.exists_geodesic_lift hcov hs hord hgeo ht₂ hx₀
  have hea : IsEulerArnoldSolutionOn q hnd (leftTrivializedVelocityWithin I γ_up s) s :=
    ((isPseudoGeodesicCurveOn_leftInvariant_iff g q hnd hL γ_up s).mp hγ_geo).2
  have hrel : Quotient.mk (MulAction.orbitRel Γ G) (γ_up t₁) =
      Quotient.mk (MulAction.orbitRel Γ G) (γ_up t₂) := by
    rw [hγ_proj t₁ ht₁, hγ_proj t₂ ht₂, hpt]
  obtain ⟨γ₀, hγ₀⟩ := Quotient.exact hrel
  have hγ₀_eq : (γ₀ : G) * γ_up t₂ = γ_up t₁ := hγ₀
  have hhol : γ_up t₁ * (γ_up t₂)⁻¹ ∈ Γ := by
    rw [← hγ₀_eq, mul_inv_cancel_right]; exact γ₀.2
  have hπ_eq : ∀ t ∈ s, (Quotient.mk (MulAction.orbitRel Γ G) ∘ γ_up) t = γbar t := hγ_proj
  have hvel_eq (t : ℝ) (ht : t ∈ s) :
      (curveVelocityWithin I γbar s t : E) =
        (mfderiv I I (Quotient.mk (MulAction.orbitRel Γ G)) (γ_up t)
          (curveVelocityWithin I γ_up s t) : E) := by
    have hev : (Quotient.mk (MulAction.orbitRel Γ G) ∘ γ_up) =ᶠ[𝓝 t] γbar :=
      eventuallyEq_of_mem (hs.mem_nhds ht) hπ_eq
    have hlift : curveVelocityLiftWithin I (Quotient.mk (MulAction.orbitRel Γ G) ∘ γ_up) s t =
        curveVelocityLiftWithin I γbar s t :=
      Filter.EventuallyEq.curveVelocityLiftWithin_eq
        (hev.filter_mono nhdsWithin_le_nhds) (hπ_eq t ht)
    rw [curveVelocityLiftWithin_apply, curveVelocityLiftWithin_apply] at hlift
    have hv_congr : (curveVelocityWithin I (Quotient.mk (MulAction.orbitRel Γ G) ∘ γ_up) s t : E) =
        (curveVelocityWithin I γbar s t : E) :=
      eq_of_heq (Bundle.TotalSpace.ext_iff.mp hlift).2
    have hmap := curveVelocityWithin_map (hLI.1.contMDiff.mdifferentiableAt (by simp))
      (hs.uniqueDiffOn t ht) (hγ_geo.mdifferentiableOn t ht)
    exact hv_congr.symm.trans hmap
  have hu₂_ne : leftTrivializedVelocityWithin I γ_up s t₂ ≠ 0 := fun h0 ↦ by
    have hv_up₂ : curveVelocityWithin I γ_up s t₂ = 0 := by
      rw [← mulInvariantVectorField_leftTrivializedVelocityWithin γ_up s t₂, h0,
        mulInvariantVectorField_zero, Pi.zero_apply]
    have hbar2 := hvel_eq t₂ ht₂; rw [hv_up₂, map_zero] at hbar2; exact hv₂ hbar2
  have hu_mul : leftTrivializedVelocityWithin I γ_up s t₁ =
      μ • leftTrivializedVelocityWithin I γ_up s t₂ := by
    let u₂ : GroupLieAlgebra I G := leftTrivializedVelocityWithin I γ_up s t₂
    have hmf_eq : mfderiv I I (Quotient.mk (MulAction.orbitRel Γ G)) (γ_up t₁)
        (curveVelocityWithin I γ_up s t₁) =
        mfderiv I I (Quotient.mk (MulAction.orbitRel Γ G)) (γ_up t₁)
          (mulInvariantVectorField (μ • u₂) (γ_up t₁)) := by
      have h1 : (mfderiv I I (Quotient.mk (MulAction.orbitRel Γ G)) (γ_up t₁)
          (curveVelocityWithin I γ_up s t₁) : E) =
          μ • (mfderiv I I (Quotient.mk (MulAction.orbitRel Γ G)) (γ_up t₂)
            (curveVelocityWithin I γ_up s t₂) : E) := by
        rw [← hvel_eq t₁ ht₁, ← hvel_eq t₂ ht₂]; exact hvel
      have h2 := TauCeti.mfderiv_quotientMk_smul_apply (I := I) (n := ∞) (G := Γ) (M := G)
        (g := γ₀) (x := γ_up t₂) (by simp)
        (hLI.1.contMDiff.mdifferentiableAt (by simp)) (curveVelocityWithin I γ_up s t₂)
      change mfderiv I I (Quotient.mk (MulAction.orbitRel Γ G)) ((γ₀ : G) * γ_up t₂)
          (mfderiv I I ((γ₀ : G) * ·) (γ_up t₂) (curveVelocityWithin I γ_up s t₂)) =
        mfderiv I I (Quotient.mk (MulAction.orbitRel Γ G)) (γ_up t₂)
          (curveVelocityWithin I γ_up s t₂) at h2
      rw [← mulInvariantVectorField_leftTrivializedVelocityWithin γ_up s t₂,
        mfderiv_mul_left_mulInvariantVectorField] at h2
      change mfderiv I I (Quotient.mk (MulAction.orbitRel Γ G)) ((γ₀ : G) * γ_up t₂)
          (mulInvariantVectorField u₂ ((γ₀ : G) * γ_up t₂)) =
        mfderiv I I (Quotient.mk (MulAction.orbitRel Γ G)) (γ_up t₂)
          (mulInvariantVectorField u₂ (γ_up t₂)) at h2
      rw [hγ₀_eq] at h2
      rw [mulInvariantVectorField_smul, Pi.smul_apply,
        (mfderiv I I (Quotient.mk (MulAction.orbitRel Γ G)) (γ_up t₁)).map_smul μ _, h2,
        mulInvariantVectorField_leftTrivializedVelocityWithin γ_up s t₂]
      exact h1
    have htilde : curveVelocityWithin I γ_up s t₁ = mulInvariantVectorField (μ • u₂) (γ_up t₁) :=
      hLI.injective_mfderiv (γ_up t₁) hmf_eq
    rw [leftTrivializedVelocityWithin_def, htilde, TauCeti.mfderiv_inv_mul_mulInvariantVectorField]
  exact ⟨γ_up, hγ_geo, hγ_proj, hea, hu₂_ne, hu_mul, hhol⟩

/-- **Converse lifting for closed geodesics on `Γ \ G`:** every closed geodesic on an open
order-connected set `s ⊆ ℝ` lifts to a geodesic `γ_up` on `G` whose left-trivialized velocity is a
direction-periodic Euler–Arnold solution (`μ = 1`) with coset holonomy
`γ_up t₁ * (γ_up t₂)⁻¹ ∈ Γ`. -/
theorem exists_lift_of_isClosedPseudoGeodesicOn_leftQuotient
    {γbar : ℝ → MulAction.orbitRel.Quotient Γ G} {s : Set ℝ}
    (hs : IsOpen s) (hord : s.OrdConnected)
    (hcl : (leftQuotientMetric Γ g
      (leftInvariant_of_mulInvariantVectorField g q hL)).IsClosedPseudoGeodesicOn γbar s) :
    ∃ γ_up : ℝ → G, g.IsPseudoGeodesicCurveOn γ_up s ∧
      (∀ t ∈ s, Quotient.mk (MulAction.orbitRel Γ G) (γ_up t) = γbar t) ∧
      IsDirectionPeriodicSolutionOn q hnd (leftTrivializedVelocityWithin I γ_up s) s ∧
      ∃ t₁ ∈ s, ∃ t₂ ∈ s, t₁ ≠ t₂ ∧
        leftTrivializedVelocityWithin I γ_up s t₂ ≠ 0 ∧
        leftTrivializedVelocityWithin I γ_up s t₁ = leftTrivializedVelocityWithin I γ_up s t₂ ∧
        γ_up t₁ * (γ_up t₂)⁻¹ ∈ Γ := by
  obtain ⟨hgeo, t₁, ht₁, t₂, ht₂, hne, hpt, hv₂, hvel⟩ := hcl
  obtain ⟨γ_up, hγ_geo, hγ_proj, hea, hu₂, hu_mul, hhol⟩ :=
    exists_geodesic_lift_and_holonomy_leftQuotient Γ g q hnd hL hs hord hgeo ht₁ ht₂ hpt hv₂
      (μ := 1) (by rw [one_smul]; exact hvel)
  rw [one_smul] at hu_mul
  exact ⟨γ_up, hγ_geo, hγ_proj,
    ⟨hea, t₁, ht₁, t₂, ht₂, 1, hne, one_pos, hu₂, by simpa using hu_mul⟩,
    t₁, ht₁, t₂, ht₂, hne, hu₂, hu_mul, hhol⟩

/-- **Converse lifting for weakly closed geodesics on `Γ \ G`:** every weakly closed geodesic on an
open order-connected set `s ⊆ ℝ` lifts to a geodesic `γ_up` on `G` whose left-trivialized velocity
is a direction-periodic Euler–Arnold solution with multiplier `0 < μ ≠ 1` and coset holonomy
`γ_up t₁ * (γ_up t₂)⁻¹ ∈ Γ`. -/
theorem exists_lift_of_isWeaklyClosedPseudoGeodesicOn_leftQuotient [I.Boundaryless]
    {γbar : ℝ → MulAction.orbitRel.Quotient Γ G} {s : Set ℝ}
    (hs : IsOpen s) (hord : s.OrdConnected)
    (hw : (leftQuotientMetric Γ g
      (leftInvariant_of_mulInvariantVectorField g q hL)).IsWeaklyClosedPseudoGeodesicOn γbar s) :
    ∃ γ_up : ℝ → G, g.IsPseudoGeodesicCurveOn γ_up s ∧
      (∀ t ∈ s, Quotient.mk (MulAction.orbitRel Γ G) (γ_up t) = γbar t) ∧
      IsDirectionPeriodicSolutionOn q hnd (leftTrivializedVelocityWithin I γ_up s) s ∧
      ∃ t₁ ∈ s, ∃ t₂ ∈ s, ∃ μ : ℝ, t₁ ≠ t₂ ∧ 0 < μ ∧ μ ≠ 1 ∧
        leftTrivializedVelocityWithin I γ_up s t₂ ≠ 0 ∧
        leftTrivializedVelocityWithin I γ_up s t₁ = μ • leftTrivializedVelocityWithin I γ_up s t₂ ∧
        γ_up t₁ * (γ_up t₂)⁻¹ ∈ Γ := by
  have _ : T2Space (MulAction.orbitRel.Quotient Γ G) :=
    t2Space_of_properlyDiscontinuousSMul_of_t2Space
  obtain ⟨t₁, ht₁, t₂, ht₂, μ, hμ_pos, hμ1, hne, hpt, hv₂, hvel⟩ :=
    hw.exists_pos_multiplier hs hord
  obtain ⟨γ_up, hγ_geo, hγ_proj, hea, hu₂, hu_mul, hhol⟩ :=
    exists_geodesic_lift_and_holonomy_leftQuotient Γ g q hnd hL hs hord hw.1 ht₁ ht₂ hpt hv₂ hvel
  exact ⟨γ_up, hγ_geo, hγ_proj, ⟨hea, t₁, ht₁, t₂, ht₂, μ, hne, hμ_pos, hu₂, hu_mul⟩,
    t₁, ht₁, t₂, ht₂, μ, hne, hμ_pos, hμ1, hu₂, hu_mul, hhol⟩

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [DiscreteTopology Γ] in
/-- **Coset-conjugacy lemma (stationary case):** if a geodesic `γ_up` on an open order-connected
set `s` has `γ_up t₁ * (γ_up t₂)⁻¹ ∈ Γ` (`t₁ ≠ t₂`), `q.adAdjoint hnd v v = 0`, and
`leftTrivializedVelocityWithin I γ_up s t₂ = a • v` with `a ≠ 0`, then setting `x₀ := γ_up t₂`,
we have `x₀ * mulInvariantExp ((a * (t₁ - t₂)) • v) * x₀⁻¹ ∈ Γ` with `a * (t₁ - t₂) ≠ 0`. -/
theorem coset_holonomy_of_const_leftTrivializedVelocity [I.Boundaryless]
    {γ_up : ℝ → G} {s : Set ℝ} (hs : IsOpen s) (hord : s.OrdConnected)
    (hγ : g.IsPseudoGeodesicCurveOn γ_up s) {t₁ t₂ a : ℝ} {v : GroupLieAlgebra I G}
    (ht₁ : t₁ ∈ s) (ht₂ : t₂ ∈ s) (hne : t₁ ≠ t₂) (ha : a ≠ 0)
    (hstat : q.adAdjoint hnd v v = 0)
    (hu₂ : leftTrivializedVelocityWithin I γ_up s t₂ = a • v)
    (hhol : γ_up t₁ * (γ_up t₂)⁻¹ ∈ Γ) :
    γ_up t₂ * mulInvariantExp (I := I) (G := G) ((a * (t₁ - t₂)) • v) * (γ_up t₂)⁻¹ ∈ Γ ∧
      a * (t₁ - t₂) ≠ 0 := by
  let _ : ContMDiffMul I 1 G := ContMDiffMul.of_le (m := 1) (n := ∞) (by simp)
  obtain ⟨α, β, hsub, ht₁I, ht₂I⟩ := exists_Ioo_collar_of_isOpen hs hord ht₁ ht₂
  have hstat_av : q.adAdjoint hnd (a • v) (a • v) = 0 := by
    rw [← eulerArnoldField_def, eulerArnoldField_smul, eulerArnoldField_def, hstat, smul_zero]
  let σ : ℝ → G := fun r ↦ γ_up t₂ * mulInvariantExp (I := I) (G := G) (r • (a • v))
  have hσ_geo : g.IsPseudoGeodesicCurve σ :=
    (isPseudoGeodesicCurve_coset_iff_adAdjoint_eq_zero g q hnd hL (γ_up t₂) (a • v)).mpr hstat_av
  have hσ_eq : σ = mulInvariantIntegralCurve (a • v) (γ_up t₂) := funext fun r ↦ by
    dsimp only [σ]; rw [mulInvariantExp_smul]
    exact congrFun (mulInvariantIntegralCurve_eq_const_mul (a • v) (γ_up t₂)).symm r
  have hσ_from : g.IsPseudoGeodesicCurveOnFrom σ (Ioo (α - t₂) (β - t₂)) (γ_up t₂)
      (mulInvariantVectorField (a • v) (γ_up t₂)) := by
    refine ⟨hσ_geo.mono (uniqueDiffOn_Ioo _ _) (subset_univ _),
      ⟨by linarith [ht₂I.1], by linarith [ht₂I.2]⟩, ?_⟩
    rw [curveVelocityWithin_of_mem_nhds
        (isOpen_Ioo.mem_nhds ⟨by linarith [ht₂I.1], by linarith [ht₂I.2]⟩),
      ← mulInvariantVectorField_leftTrivializedVelocity σ 0, hσ_eq,
      leftTrivializedVelocity_mulInvariantIntegralCurve, mulInvariantIntegralCurve_zero]
  have hγ_shift :=
    (hγ.mono (uniqueDiffOn_Ioo α β) hsub).isPseudoGeodesicCurveOnFrom_comp_add_const ht₂I
  have hv₂_eq : curveVelocity I γ_up t₂ = mulInvariantVectorField (a • v) (γ_up t₂) := by
    rw [← curveVelocityWithin_of_mem_nhds (hs.mem_nhds ht₂),
      ← mulInvariantVectorField_leftTrivializedVelocityWithin γ_up s t₂, hu₂]
  have hγ_from : g.IsPseudoGeodesicCurveOnFrom (γ_up ∘ (· + t₂)) (Ioo (α - t₂) (β - t₂)) (γ_up t₂)
      (mulInvariantVectorField (a • v) (γ_up t₂)) :=
    ⟨hγ_shift.isPseudoGeodesicCurveOn, hγ_shift.zero_mem,
      hγ_shift.initial_eq.trans (by rw [hv₂_eq])⟩
  have hΔ : t₁ - t₂ ∈ Ioo (max (α - t₂) (α - t₂)) (min (β - t₂) (β - t₂)) := by
    simp only [max_self, min_self]; exact ⟨by linarith [ht₁I.1], by linarith [ht₁I.2]⟩
  have hpt_eq : γ_up t₁ = σ (t₁ - t₂) := by
    simpa [Function.comp_apply, sub_add_cancel] using hγ_from.eqOn_of_inter hσ_from hΔ
  have hmul_eq : γ_up t₂ * mulInvariantExp (I := I) (G := G) ((a * (t₁ - t₂)) • v) = γ_up t₁ := by
    rw [hpt_eq]; dsimp only [σ]; rw [smul_smul, mul_comm a (t₁ - t₂)]
  exact ⟨by rw [hmul_eq]; exact hhol, mul_ne_zero ha (sub_ne_zero.mpr hne)⟩

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [DiscreteTopology Γ] in
/-- **Coset-conjugacy lemma (radial case):** if a geodesic `γ_up` on an open order-connected set
`s` has `γ_up t₁ * (γ_up t₂)⁻¹ ∈ Γ` (`t₁ ≠ t₂`), `IsRadialEulerArnold q hnd v c` with `c ≠ 0`,
and `leftTrivializedVelocityWithin I γ_up s t₂ = a • v` with `a ≠ 0`, then
`t₁ - t₂ ∈ radialDomain (a * c)`, the left-trivialized velocity at every `t ∈ s` equals
`(a / (1 - c * a * (t - t₂))) • v`, and setting `x₀ := γ_up t₂` and
`s₀ := -Real.log (1 - (a * c) * (t₁ - t₂)) / c`, we have `s₀ ≠ 0` and
`x₀ * mulInvariantExp (s₀ • v) * x₀⁻¹ ∈ Γ`. -/
theorem coset_holonomy_of_radial_leftTrivializedVelocity [I.Boundaryless]
    {γ_up : ℝ → G} {s : Set ℝ} (hs : IsOpen s) (hord : s.OrdConnected)
    (hγ : g.IsPseudoGeodesicCurveOn γ_up s) {t₁ t₂ a c : ℝ} {v : GroupLieAlgebra I G}
    (ht₁ : t₁ ∈ s) (ht₂ : t₂ ∈ s) (hne : t₁ ≠ t₂) (ha : a ≠ 0) (hc : c ≠ 0)
    (hrad : IsRadialEulerArnold q hnd v c)
    (hu₂ : leftTrivializedVelocityWithin I γ_up s t₂ = a • v)
    (hhol : γ_up t₁ * (γ_up t₂)⁻¹ ∈ Γ) :
    let s₀ := -Real.log (1 - (a * c) * (t₁ - t₂)) / c
    0 < 1 - (a * c) * (t₁ - t₂) ∧
      (∀ t ∈ s, t - t₂ ∈ radialDomain (a * c) →
        leftTrivializedVelocityWithin I γ_up s t = (a / (1 - c * a * (t - t₂))) • v) ∧
      γ_up t₂ * mulInvariantExp (I := I) (G := G) (s₀ • v) * (γ_up t₂)⁻¹ ∈ Γ ∧ s₀ ≠ 0 := by
  intro s₀
  let _ : ContMDiffMul I 1 G := ContMDiffMul.of_le (m := 1) (n := ∞) (by simp)
  have hrad_av : IsRadialEulerArnold q hnd (a • v) (a * c) := hrad.smul ha
  have hac : a * c ≠ 0 := mul_ne_zero ha hc
  let x₀ := γ_up t₂
  let v₀ : TangentSpace I x₀ := mulInvariantVectorField (a • v) x₀
  have hdom_eq : g.pseudoGeodesicInterval x₀ v₀ = radialDomain (a * c) :=
    pseudoGeodesicInterval_radialCosetGeodesic g q hnd hL x₀ hrad_av hac
  have hv₂_eq : curveVelocity I γ_up t₂ = v₀ := by
    rw [← curveVelocityWithin_of_mem_nhds (hs.mem_nhds ht₂),
      ← mulInvariantVectorField_leftTrivializedVelocityWithin γ_up s t₂, hu₂]
  have hshift_sub : ∀ t ∈ s, t - t₂ ∈ radialDomain (a * c) := fun t ht ↦ by
    obtain ⟨α, β, hsub, htI, ht₂I⟩ := exists_Ioo_collar_of_isOpen hs hord ht ht₂
    have hγ_shift :=
      (hγ.mono (uniqueDiffOn_Ioo α β) hsub).isPseudoGeodesicCurveOnFrom_comp_add_const ht₂I
    have hγ_from : g.IsPseudoGeodesicCurveOnFrom (γ_up ∘ (· + t₂)) (Ioo (α - t₂) (β - t₂)) x₀ v₀ :=
      ⟨hγ_shift.isPseudoGeodesicCurveOn, hγ_shift.zero_mem,
        hγ_shift.initial_eq.trans (by rw [hv₂_eq])⟩
    rw [← hdom_eq]
    exact hγ_from.subset_pseudoGeodesicInterval ⟨by linarith [htI.1], by linarith [htI.2]⟩
  have hpos₁ : 0 < 1 - (a * c) * (t₁ - t₂) := hshift_sub t₁ ht₁
  have hmatch : ∀ t ∈ s, γ_up t = radialCosetGeodesic x₀ (a • v) (a * c) (t - t₂) := fun t ht ↦ by
    obtain ⟨α, β, hsub, htI, ht₂I⟩ := exists_Ioo_collar_of_isOpen hs hord ht ht₂
    have hγ_shift :=
      (hγ.mono (uniqueDiffOn_Ioo α β) hsub).isPseudoGeodesicCurveOnFrom_comp_add_const ht₂I
    have hγ_from : g.IsPseudoGeodesicCurveOnFrom (γ_up ∘ (· + t₂)) (Ioo (α - t₂) (β - t₂)) x₀ v₀ :=
      ⟨hγ_shift.isPseudoGeodesicCurveOn, hγ_shift.zero_mem,
        hγ_shift.initial_eq.trans (by rw [hv₂_eq])⟩
    have hrad_sub : Ioo (α - t₂) (β - t₂) ⊆ radialDomain (a * c) := fun r hr ↦ by
      have hrt : r + t₂ ∈ s := hsub ⟨by linarith [hr.1], by linarith [hr.2]⟩
      simpa [add_sub_cancel_right] using hshift_sub (r + t₂) hrt
    have hrad_from := (isPseudoGeodesicCurveOnFrom_radialCosetGeodesic g q hnd hL x₀ hrad_av hac
      ).mono (uniqueDiffOn_Ioo _ _) hrad_sub ⟨by linarith [ht₂I.1], by linarith [ht₂I.2]⟩
    have hmem_inter : t - t₂ ∈ Ioo (max (α - t₂) (α - t₂)) (min (β - t₂) (β - t₂)) := by
      simp only [max_self, min_self]; exact ⟨by linarith [htI.1], by linarith [htI.2]⟩
    simpa [Function.comp_apply, sub_add_cancel] using hγ_from.eqOn_of_inter hrad_from hmem_inter
  have hvel_formula : ∀ t ∈ s, t - t₂ ∈ radialDomain (a * c) →
      leftTrivializedVelocityWithin I γ_up s t = (a / (1 - c * a * (t - t₂))) • v :=
    fun t ht htd ↦ by
      have hev : γ_up =ᶠ[𝓝 t] (radialCosetGeodesic x₀ (a • v) (a * c) ∘ fun r ↦ r - t₂) :=
        eventuallyEq_of_mem (hs.mem_nhds ht) hmatch
      have hlift : curveVelocityLiftWithin I γ_up s t =
          curveVelocityLiftWithin I
            (radialCosetGeodesic x₀ (a • v) (a * c) ∘ fun r ↦ r - t₂) s t :=
        Filter.EventuallyEq.curveVelocityLiftWithin_eq
          (hev.filter_mono nhdsWithin_le_nhds) (hmatch t ht)
      have hmd : MDifferentiableAt 𝓘(ℝ, ℝ) I (radialCosetGeodesic x₀ (a • v) (a * c)) (t - t₂) :=
        ((contMDiffOn_radialCosetGeodesic x₀ (a • v) (a * c)).contMDiffAt
          ((isOpen_radialDomain (a * c)).mem_nhds htd)).mdifferentiableAt (by simp)
      have hcomp : curveVelocity I (radialCosetGeodesic x₀ (a • v) (a * c) ∘ fun r ↦ r - t₂) t =
          curveVelocity I (radialCosetGeodesic x₀ (a • v) (a * c)) (t - t₂) := by
        have hsub_d : HasDerivAt (fun r : ℝ ↦ r - t₂) 1 t := (hasDerivAt_id' t).sub_const t₂
        simpa using curveVelocity_comp (I := I) (γ := radialCosetGeodesic x₀ (a • v) (a * c))
          hsub_d hmd
      have hvel_rad : curveVelocityWithin I γ_up s t =
          curveVelocityWithin I (radialCosetGeodesic x₀ (a • v) (a * c)) (radialDomain (a * c))
            (t - t₂) := by
        rw [curveVelocityLiftWithin_apply, curveVelocityLiftWithin_apply] at hlift
        have h1 : (curveVelocityWithin I γ_up s t : E) =
            (curveVelocityWithin I
              (radialCosetGeodesic x₀ (a • v) (a * c) ∘ fun r ↦ r - t₂) s t : E) :=
          eq_of_heq (Bundle.TotalSpace.ext_iff.mp hlift).2
        rw [curveVelocityWithin_of_mem_nhds (hs.mem_nhds ht),
          curveVelocityWithin_of_mem_nhds ((isOpen_radialDomain (a * c)).mem_nhds htd)]
        rw [curveVelocityWithin_of_mem_nhds (hs.mem_nhds ht),
          curveVelocityWithin_of_mem_nhds (hs.mem_nhds ht)] at h1
        exact h1.trans hcomp
      have htriv : leftTrivializedVelocityWithin I γ_up s t =
          leftTrivializedVelocityWithin I (radialCosetGeodesic x₀ (a • v) (a * c))
            (radialDomain (a * c)) (t - t₂) := by
        rw [leftTrivializedVelocityWithin_def, leftTrivializedVelocityWithin_def]
        have hmk : TotalSpace.mk' E (γ_up t) (curveVelocityWithin I γ_up s t) =
            TotalSpace.mk' E (radialCosetGeodesic x₀ (a • v) (a * c) (t - t₂))
              (curveVelocityWithin I (radialCosetGeodesic x₀ (a • v) (a * c))
                (radialDomain (a * c)) (t - t₂)) :=
          Bundle.TotalSpace.ext (hmatch t ht) (heq_of_eq hvel_rad)
        exact congrArg (fun z : TangentBundle I G ↦ mfderiv I I (z.proj⁻¹ * ·) z.proj z.snd) hmk
      rw [htriv, leftTrivializedVelocityWithin_radialCosetGeodesic x₀ (a • v) hac htd, smul_smul]
      congr 1; rw [div_eq_mul_inv, mul_comm c a, mul_comm]
  have hγ₁ : γ_up t₁ = x₀ * mulInvariantExp (I := I) (G := G) (s₀ • v) := by
    rw [hmatch t₁ ht₁, radialCosetGeodesic_def, smul_smul]
    congr 2; dsimp only [s₀]; field_simp [ha, hc]
  have hs₀_ne : s₀ ≠ 0 := by
    dsimp only [s₀]
    refine div_ne_zero (neg_ne_zero.mpr (Real.log_ne_zero_of_pos_of_ne_one hpos₁ ?_)) hc
    intro h1; have : (a * c) * (t₁ - t₂) = 0 := by linarith
    exact mul_ne_zero hac (sub_ne_zero.mpr hne) this
  exact ⟨hpos₁, hvel_formula, by rw [← hγ₁]; exact hhol, hs₀_ne⟩

end LeftQuotientHolonomy

/-! ### 5. Homogeneous Right-Quotient Manifold `G ⧸ Γ` for Bi-Invariant Metrics -/

section RightQuotient

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [IsTopologicalGroup G] (Γ : Subgroup G) [DiscreteTopology Γ]

/-- A right-`Γ`-invariant smooth nondegenerate metric on `G` is compatible with the right-coset
projection `QuotientGroup.mk : G → G ⧸ Γ`. -/
theorem apply_eq_of_rightQuotientMk_eq
    (g : ContMDiffNondegenerateMetric (I := I) (M := G))
    (hright : ∀ (a : Γ) (x : G) (v w : TangentSpace I x),
      g (x * a) (mfderiv I I (· * (a : G)) x v) (mfderiv I I (· * (a : G)) x w) = g x v w)
    (x x' : G) (v w : TangentSpace I x) (v' w' : TangentSpace I x')
    (hx : (x : G ⧸ Γ) = (x' : G ⧸ Γ))
    (hv : mfderiv I I (QuotientGroup.mk (s := Γ)) x v =
      mfderiv I I (QuotientGroup.mk (s := Γ)) x' v')
    (hw : mfderiv I I (QuotientGroup.mk (s := Γ)) x w =
      mfderiv I I (QuotientGroup.mk (s := Γ)) x' w') :
    g x v w = g x' v' w' := by
  have hmem : x⁻¹ * x' ∈ Γ := QuotientGroup.eq.mp hx
  let a : Γ := ⟨x⁻¹ * x', hmem⟩
  have hxa : x * (a : G) = x' := mul_inv_cancel_left x x'
  have hq := Subgroup.isLocalDiffeomorph_quotientMk (I := I) (n := ∞) Γ
  have hinv : QuotientGroup.mk (s := Γ) ∘ (· * (a : G)) = QuotientGroup.mk (s := Γ) :=
    funext fun y ↦ QuotientGroup.eq.mpr (by simp [mul_assoc])
  have hmap (u : TangentSpace I x) (u' : TangentSpace I (x * (a : G)))
      (hu : mfderiv I I (QuotientGroup.mk (s := Γ)) x u =
        mfderiv I I (QuotientGroup.mk (s := Γ)) (x * (a : G)) u') :
      mfderiv I I (· * (a : G)) x u = u' := by
    refine (hq.isInvertible_mfderiv (by simp) (x * (a : G))).injective ?_
    have hcomp := DFunLike.congr_fun
      (mfderiv_comp x ((hq (x * (a : G))).mdifferentiableAt (by simp))
        ((contMDiff_mul_right (n := ∞) (a := (a : G))).mdifferentiableAt (by simp))) u
    simp only [ContinuousLinearMap.comp_apply] at hcomp
    rw [hinv] at hcomp; exact hcomp.symm.trans hu
  have hstep : ∀ (x' : G) (v' w' : TangentSpace I x'), x * (a : G) = x' →
      mfderiv I I (QuotientGroup.mk (s := Γ)) x v =
        mfderiv I I (QuotientGroup.mk (s := Γ)) x' v' →
      mfderiv I I (QuotientGroup.mk (s := Γ)) x w =
        mfderiv I I (QuotientGroup.mk (s := Γ)) x' w' →
      g x v w = g x' v' w' := by
    rintro _ v' w' rfl hv' hw'; rw [← hmap v v' hv', ← hmap w w' hw', hright a x v w]
  exact hstep x' v' w' hxa hv hw

/-- The smooth nondegenerate metric on `G ⧸ Γ` descended from a right-`Γ`-invariant metric `g` on
`G` along `QuotientGroup.mk`. -/
def rightQuotientMetric (g : ContMDiffNondegenerateMetric (I := I) (M := G))
    (hright : ∀ (a : Γ) (x : G) (v w : TangentSpace I x),
      g (x * a) (mfderiv I I (· * (a : G)) x v) (mfderiv I I (· * (a : G)) x w) = g x v w) :
    ContMDiffNondegenerateMetric (I := I) (M := G ⧸ Γ) :=
  g.descend (Subgroup.isLocalDiffeomorph_quotientMk (I := I) (n := ∞) Γ)
    QuotientGroup.mk_surjective (apply_eq_of_rightQuotientMk_eq Γ g hright)

theorem rightQuotientMetric_def (g : ContMDiffNondegenerateMetric (I := I) (M := G))
    (hright : ∀ (a : Γ) (x : G) (v w : TangentSpace I x),
      g (x * a) (mfderiv I I (· * (a : G)) x v) (mfderiv I I (· * (a : G)) x w) = g x v w) :
    rightQuotientMetric Γ g hright =
      g.descend (Subgroup.isLocalDiffeomorph_quotientMk (I := I) (n := ∞) Γ)
        QuotientGroup.mk_surjective (apply_eq_of_rightQuotientMk_eq Γ g hright) := rfl

@[simp, grind =]
theorem rightQuotientMetric_apply_mfderiv (g : ContMDiffNondegenerateMetric (I := I) (M := G))
    (hright : ∀ (a : Γ) (x : G) (v w : TangentSpace I x),
      g (x * a) (mfderiv I I (· * (a : G)) x v) (mfderiv I I (· * (a : G)) x w) = g x v w)
    (x : G) (v w : TangentSpace I x) :
    rightQuotientMetric Γ g hright (x : G ⧸ Γ)
        (mfderiv I I (QuotientGroup.mk (s := Γ)) x v)
        (mfderiv I I (QuotientGroup.mk (s := Γ)) x w) = g x v w :=
  g.descend_apply_mfderiv _ _ _ x v w

/-- The right-coset projection `QuotientGroup.mk : G → G ⧸ Γ` is a pseudo-Riemannian local
isometry onto `rightQuotientMetric Γ g hright`. -/
theorem isPseudoLocalIsometry_rightQuotientMk (g : ContMDiffNondegenerateMetric (I := I) (M := G))
    (hright : ∀ (a : Γ) (x : G) (v w : TangentSpace I x),
      g (x * a) (mfderiv I I (· * (a : G)) x v) (mfderiv I I (· * (a : G)) x w) = g x v w) :
    g.IsPseudoLocalIsometry (rightQuotientMetric Γ g hright) (QuotientGroup.mk (s := Γ)) :=
  g.isPseudoLocalIsometry_descend _ _ _

@[simp]
theorem signature_rightQuotientMetric (g : ContMDiffNondegenerateMetric (I := I) (M := G))
    (hright : ∀ (a : Γ) (x : G) (v w : TangentSpace I x),
      g (x * a) (mfderiv I I (· * (a : G)) x v) (mfderiv I I (· * (a : G)) x w) = g x v w)
    (x : G) :
    (rightQuotientMetric Γ g hright).signature (x : G ⧸ Γ) = g.signature x :=
  g.signature_descend _ _ _ x

/-- `rightQuotientMetric Γ g hright` is Lorentzian of spatial dimension `n` iff `g` is. -/
theorem isLorentzianMetric_rightQuotientMetric_iff
    (g : ContMDiffNondegenerateMetric (I := I) (M := G))
    (hright : ∀ (a : Γ) (x : G) (v w : TangentSpace I x),
      g (x * a) (mfderiv I I (· * (a : G)) x v) (mfderiv I I (· * (a : G)) x w) = g x v w)
    (n : ℕ) :
    IsLorentzianMetric n (rightQuotientMetric Γ g hright) ↔ IsLorentzianMetric n g :=
  g.isLorentzianMetric_descend_iff _ _ _ n

/-- Left translation by `a : G` on `G ⧸ Γ` as a smooth self-diffeomorphism. -/
def rightQuotientLeftMulDiffeomorph (a : G) : (G ⧸ Γ) ≃ₘ^∞⟮I, I⟯ (G ⧸ Γ) where
  toEquiv := MulAction.toPerm a
  contMDiff_toFun := by
    rw [Γ.contMDiff_quotient_iff (I := I) le_rfl]
    exact (Subgroup.isLocalDiffeomorph_quotientMk (I := I) (n := ∞) Γ).contMDiff.comp
      contMDiff_mul_left
  contMDiff_invFun := by
    rw [Γ.contMDiff_quotient_iff (I := I) le_rfl]
    exact (Subgroup.isLocalDiffeomorph_quotientMk (I := I) (n := ∞) Γ).contMDiff.comp
      contMDiff_mul_left

@[simp, grind =]
theorem rightQuotientLeftMulDiffeomorph_apply (a : G) (q : G ⧸ Γ) :
    rightQuotientLeftMulDiffeomorph (I := I) Γ a q = a • q := rfl

/-- Left translation by `a : G` on `G ⧸ Γ` as a smooth pseudo-Riemannian self-isometry of
`rightQuotientMetric Γ g hright` when `g` is left-invariant and right-`Γ`-invariant. -/
def rightQuotientLeftMulIsom (g : ContMDiffNondegenerateMetric (I := I) (M := G))
    (hleft : ∀ (a x : G) (v w : TangentSpace I x),
      g (a * x) (mfderiv I I (a * ·) x v) (mfderiv I I (a * ·) x w) = g x v w)
    (hright : ∀ (a : Γ) (x : G) (v w : TangentSpace I x),
      g (x * a) (mfderiv I I (· * (a : G)) x v) (mfderiv I I (· * (a : G)) x w) = g x v w)
    (a : G) : (rightQuotientMetric Γ g hright).PseudoIsom where
  toDiffeomorph := rightQuotientLeftMulDiffeomorph (I := I) Γ a
  apply_mfderiv' q u v := by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    have hq := Subgroup.isLocalDiffeomorph_quotientMk (I := I) (n := ∞) Γ
    have hinv := hq.isInvertible_mfderiv (by simp) x
    obtain ⟨u', rfl⟩ : ∃ u', mfderiv I I (QuotientGroup.mk (s := Γ)) x u' = u :=
      ⟨_, hinv.self_apply_inverse u⟩
    obtain ⟨v', rfl⟩ : ∃ v', mfderiv I I (QuotientGroup.mk (s := Γ)) x v' = v :=
      ⟨_, hinv.self_apply_inverse v⟩
    let d := rightQuotientLeftMulDiffeomorph (I := I) Γ a
    have hcomm : (d : G ⧸ Γ → G ⧸ Γ) ∘ QuotientGroup.mk (s := Γ) =
        QuotientGroup.mk (s := Γ) ∘ (a * ·) := rfl
    have hchain (w : TangentSpace I x) :
        mfderiv I I d (x : G ⧸ Γ) (mfderiv I I (QuotientGroup.mk (s := Γ)) x w) =
          mfderiv I I (QuotientGroup.mk (s := Γ)) (a * x) (mfderiv I I (a * ·) x w) := by
      have h1 := DFunLike.congr_fun
        (mfderiv_comp x (d.contMDiff.mdifferentiableAt (by simp))
          (hq.contMDiff.mdifferentiableAt (by simp))) w
      have h2 := DFunLike.congr_fun
        (mfderiv_comp x ((hq (a * x)).mdifferentiableAt (by simp))
          ((contMDiff_mul_left (n := ∞) (a := a)).mdifferentiableAt (by simp))) w
      simp only [ContinuousLinearMap.comp_apply] at h1 h2
      rw [← h1, hcomm, h2]
    change rightQuotientMetric Γ g hright (a * x : G ⧸ Γ)
        (mfderiv I I d (x : G ⧸ Γ) (mfderiv I I (QuotientGroup.mk (s := Γ)) x u'))
        (mfderiv I I d (x : G ⧸ Γ) (mfderiv I I (QuotientGroup.mk (s := Γ)) x v')) =
      rightQuotientMetric Γ g hright (x : G ⧸ Γ)
        (mfderiv I I (QuotientGroup.mk (s := Γ)) x u')
        (mfderiv I I (QuotientGroup.mk (s := Γ)) x v')
    rw [hchain u', hchain v', rightQuotientMetric_apply_mfderiv, rightQuotientMetric_apply_mfderiv,
      hleft a x u' v']

@[simp, grind =]
theorem rightQuotientLeftMulIsom_apply (g : ContMDiffNondegenerateMetric (I := I) (M := G))
    (hleft : ∀ (a x : G) (v w : TangentSpace I x),
      g (a * x) (mfderiv I I (a * ·) x v) (mfderiv I I (a * ·) x w) = g x v w)
    (hright : ∀ (a : Γ) (x : G) (v w : TangentSpace I x),
      g (x * a) (mfderiv I I (· * (a : G)) x v) (mfderiv I I (· * (a : G)) x w) = g x v w)
    (a : G) (q : G ⧸ Γ) :
    rightQuotientLeftMulIsom Γ g hleft hright a q = a • q := rfl

/-- **Homogeneity of `(G ⧸ Γ, rightQuotientMetric)`:** for a bi-invariant (left-invariant and
right-`Γ`-invariant) smooth nondegenerate metric `g` on `G`, left `G`-translations act transitively
by isometries on `G ⧸ Γ`. -/
theorem isHomogeneousPseudoRiemannian_rightQuotientMetric
    (g : ContMDiffNondegenerateMetric (I := I) (M := G))
    (hleft : ∀ (a x : G) (v w : TangentSpace I x),
      g (a * x) (mfderiv I I (a * ·) x v) (mfderiv I I (a * ·) x w) = g x v w)
    (hright : ∀ (a : Γ) (x : G) (v w : TangentSpace I x),
      g (x * a) (mfderiv I I (· * (a : G)) x v) (mfderiv I I (· * (a : G)) x w) = g x v w) :
    IsHomogeneousPseudoRiemannian (rightQuotientMetric Γ g hright) :=
  IsHomogeneousPseudoRiemannian.of_smul (G := G)
    (rightQuotientLeftMulIsom Γ g hleft hright)
    (rightQuotientLeftMulIsom_apply Γ g hleft hright)

section RightQuotientGeodesic

variable [FiniteDimensional ℝ E] [T2Space G]

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

private noncomputable local instance : CompleteSpace E := FiniteDimensional.completeSpace ℝ E

/-- **Bi-invariant periodic closed geodesic on `G ⧸ Γ` (Theorem part (3)):** if `g` is left- and
right-`Γ`-invariant with `ad`-invariant `q` at the identity, `v ≠ 0`, and
`mulInvariantExp v ∈ Γ`, then `t ↦ (mulInvariantExp (t • v) : G ⧸ Γ)` is a `1`-periodic closed
geodesic on `(G ⧸ Γ, rightQuotientMetric)` with squared speed `q v v`. -/
theorem isPeriodicPseudoGeodesic_rightQuotient_exp
    (g : ContMDiffNondegenerateMetric (I := I) (M := G))
    (q : LinearMap.BilinForm ℝ (GroupLieAlgebra I G)) (hnd : q.Nondegenerate)
    (hL : ∀ (x : G) (u v : GroupLieAlgebra I G),
      g x (mulInvariantVectorField u x) (mulInvariantVectorField v x) = q u v)
    (had : ∀ x y z : GroupLieAlgebra I G, q ⁅x, y⁆ z + q y ⁅x, z⁆ = 0)
    (hright : ∀ (a : Γ) (x : G) (v w : TangentSpace I x),
      g (x * a) (mfderiv I I (· * (a : G)) x v) (mfderiv I I (· * (a : G)) x w) = g x v w)
    {v : GroupLieAlgebra I G} (hv : v ≠ 0)
    (hexp : mulInvariantExp (I := I) (G := G) v ∈ Γ) :
    let ghat := rightQuotientMetric Γ g hright
    let γhat : ℝ → G ⧸ Γ := fun t ↦ (mulInvariantExp (I := I) (G := G) (t • v) : G ⧸ Γ)
    ghat.IsPeriodicPseudoGeodesic γhat 1 ∧
      ghat (γhat 0) (curveVelocity I γhat 0) (curveVelocity I γhat 0) = q v v := by
  intro ghat γhat
  let _ : ContMDiffMul I 1 G := ContMDiffMul.of_le (m := 1) (n := ∞) (by simp)
  let γ_up : ℝ → G := fun t ↦ (1 : G) * mulInvariantExp (I := I) (G := G) (t • v)
  have hγ_eq : γ_up = mulInvariantIntegralCurve v 1 := funext fun r ↦ by
    dsimp only [γ_up]; rw [one_mul, mulInvariantExp_smul]
  have hgeo_up : g.IsPseudoGeodesicCurve γ_up :=
    isPseudoGeodesicCurve_coset_of_adInvariant g q hnd hL had 1 v
  have hvel_up : curveVelocity I γ_up 0 = v := by
    rw [← mulInvariantVectorField_leftTrivializedVelocity γ_up 0, hγ_eq,
      leftTrivializedVelocity_mulInvariantIntegralCurve, mulInvariantIntegralCurve_zero,
      mulInvariantVectorField_one]
  have hγhat_eq : γhat = QuotientGroup.mk (s := Γ) ∘ γ_up := funext fun t ↦ by
    simp [γhat, γ_up]
  have hper : Periodic (QuotientGroup.mk (s := Γ) ∘ γ_up) 1 := fun t ↦ by
    change QuotientGroup.mk (s := Γ) ((1 : G) * mulInvariantExp (I := I) (G := G) ((t + 1) • v)) =
      QuotientGroup.mk (s := Γ) ((1 : G) * mulInvariantExp (I := I) (G := G) (t • v))
    rw [one_mul, one_mul, mulInvariantExp_add_smul, one_smul, QuotientGroup.eq]
    simpa [mul_assoc] using Γ.inv_mem hexp
  have hLI := isPseudoLocalIsometry_rightQuotientMk Γ g hright
  have hper_geo : ghat.IsPeriodicPseudoGeodesic γhat 1 := by
    rw [hγhat_eq]
    exact hLI.isPeriodicPseudoGeodesic_comp_of_periodic zero_lt_one hgeo_up hper (by rwa [hvel_up])
  have hspeed : ghat (γhat 0) (curveVelocity I γhat 0) (curveVelocity I γhat 0) = q v v := by
    have hmap : curveVelocity I γhat 0 =
        mfderiv I I (QuotientGroup.mk (s := Γ)) (γ_up 0) (curveVelocity I γ_up 0) := by
      rw [hγhat_eq, ← curveVelocityWithin_univ,
        curveVelocityWithin_map (hLI.1.contMDiff.mdifferentiableAt (by simp))
          uniqueDiffWithinAt_univ (hgeo_up.mdifferentiableOn 0 (mem_univ 0)),
        curveVelocityWithin_univ]
    have hγ0 : γ_up 0 = 1 := by simp [γ_up]
    have hγhat0 : γhat 0 = QuotientGroup.mk (s := Γ) (γ_up 0) := by simp [γhat, γ_up]
    rw [hγhat0, hmap, hLI.2 (γ_up 0) _ _]
    have hpair : g (γ_up 0) (curveVelocity I γ_up 0) (curveVelocity I γ_up 0) =
        g 1 (mulInvariantVectorField v 1) (mulInvariantVectorField v 1) := by
      have hv_eq : TotalSpace.mk' E (γ_up 0) (curveVelocity I γ_up 0) =
          TotalSpace.mk' E 1 (mulInvariantVectorField v 1) := by
        rw [hvel_up, hγ0, mulInvariantVectorField_one]
      have h1 : (curveVelocity I γ_up 0 : E) = (mulInvariantVectorField v 1 : E) :=
        eq_of_heq (Bundle.TotalSpace.ext_iff.mp hv_eq).2
      clear hv_eq; revert h1; generalize curveVelocity I γ_up 0 = w; rw [hγ0]; intro h1
      have h2 : w = mulInvariantVectorField v 1 := h1; rw [h2]
    exact hpair.trans (hL 1 v v)
  exact ⟨hper_geo, hspeed⟩

end RightQuotientGeodesic

end RightQuotient

/-! ### 6. Concrete `[Nontrivial]` Descent Witness on `ℝ / ℤ` -/

section Witness

/-- The standard multiplication bilinear form `(u, v) ↦ u * v` on `ℝ`. -/
def realStdBilin : ℝ →L[ℝ] ℝ →L[ℝ] ℝ :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight (ContinuousLinearMap.id ℝ ℝ)

theorem realStdBilin_def (u v : ℝ) : realStdBilin u v = u * v := rfl

@[simp, grind =]
theorem realStdBilin_apply (u v : ℝ) : realStdBilin u v = u * v := rfl

theorem isSymm_realStdBilin : realStdBilin.toBilinForm.IsSymm := ⟨fun u v ↦ mul_comm u v⟩

theorem nondegenerate_realStdBilin : realStdBilin.toBilinForm.Nondegenerate :=
  ⟨fun u hu ↦ by simpa [realStdBilin] using hu 1, fun u hu ↦ by simpa [realStdBilin] using hu 1⟩

/-- Differential-image equality on `ℝ → AddCircle 1` preserves
`constNondegenerateMetric realStdBilin`. -/
theorem constReal_eq_of_mfderiv_eq (x x' : ℝ) (v w : TangentSpace 𝓘(ℝ, ℝ) x)
    (v' w' : TangentSpace 𝓘(ℝ, ℝ) x')
    (hv : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ) ((↑) : ℝ → AddCircle (1 : ℝ)) x v =
      mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ) ((↑) : ℝ → AddCircle (1 : ℝ)) x' v')
    (hw : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ) ((↑) : ℝ → AddCircle (1 : ℝ)) x w =
      mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ) ((↑) : ℝ → AddCircle (1 : ℝ)) x' w') :
    constNondegenerateMetric realStdBilin isSymm_realStdBilin nondegenerate_realStdBilin x v w =
      constNondegenerateMetric realStdBilin isSymm_realStdBilin nondegenerate_realStdBilin
        x' v' w' := by
  have hv' : (v : ℝ) = (v' : ℝ) :=
    (DFunLike.congr_fun (AddCircle.mfderiv_coe 1 x) v).symm.trans
      (hv.trans (DFunLike.congr_fun (AddCircle.mfderiv_coe 1 x') v'))
  have hw' : (w : ℝ) = (w' : ℝ) :=
    (DFunLike.congr_fun (AddCircle.mfderiv_coe 1 x) w).symm.trans
      (hw.trans (DFunLike.congr_fun (AddCircle.mfderiv_coe 1 x') w'))
  have h1 := constNondegenerateMetric_apply realStdBilin isSymm_realStdBilin
    nondegenerate_realStdBilin x v w
  have h2 := constNondegenerateMetric_apply realStdBilin isSymm_realStdBilin
    nondegenerate_realStdBilin x' v' w'
  exact h1.trans ((congrArg₂ (fun a b : ℝ ↦ realStdBilin a b) hv' hw').trans h2.symm)

/-- The descended Riemannian metric on `AddCircle 1 = ℝ ⧸ AddSubgroup.zmultiples 1` constructed
via `ContMDiffNondegenerateMetric.descend` from `constNondegenerateMetric` on `ℝ`. -/
def descendedCircleMetric :
    ContMDiffNondegenerateMetric (I := 𝓘(ℝ)) (M := AddCircle (1 : ℝ)) :=
  (constNondegenerateMetric realStdBilin isSymm_realStdBilin nondegenerate_realStdBilin).descend
    (AddCircle.isLocalDiffeomorph_coe 1 ∞) QuotientAddGroup.mk_surjective
    (fun x x' v w v' w' _ hv hw ↦ constReal_eq_of_mfderiv_eq x x' v w v' w' hv hw)

theorem descendedCircleMetric_def :
    descendedCircleMetric =
      (constNondegenerateMetric realStdBilin isSymm_realStdBilin nondegenerate_realStdBilin).descend
        (AddCircle.isLocalDiffeomorph_coe 1 ∞) QuotientAddGroup.mk_surjective
        (fun x x' v w v' w' _ hv hw ↦ constReal_eq_of_mfderiv_eq x x' v w v' w' hv hw) :=
  rfl

theorem descendedCircleMetric_apply_mfderiv (x : ℝ) (v w : TangentSpace 𝓘(ℝ, ℝ) x) :
    descendedCircleMetric (x : AddCircle (1 : ℝ))
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ) ((↑) : ℝ → AddCircle (1 : ℝ)) x v)
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ) ((↑) : ℝ → AddCircle (1 : ℝ)) x w) =
      @HMul.hMul ℝ ℝ ℝ inferInstance v w := by
  rw [descendedCircleMetric_def, ContMDiffNondegenerateMetric.descend_apply_mfderiv]
  exact constNondegenerateMetric_apply realStdBilin isSymm_realStdBilin
    nondegenerate_realStdBilin x v w

/-- Nontriviality of the quotient witness `AddCircle 1`. -/
theorem nontrivial_addCircle_one : Nontrivial (AddCircle (1 : ℝ)) :=
  ⟨⟨(0 : ℝ), (1 / 2 : ℝ), fun h ↦ by
    rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff] at h
    obtain ⟨k, hk⟩ := h
    rw [zsmul_eq_mul, mul_one, neg_zero, zero_add] at hk
    have hk0 : (0 : ℤ) < k := by exact_mod_cast (by linarith : (0 : ℝ) < (k : ℝ))
    have hk1 : k < 1 := by exact_mod_cast (by linarith : (k : ℝ) < 1)
    omega⟩⟩

/-- **Concrete `[Nontrivial]` witness for `ContMDiffNondegenerateMetric.descend`:** the descended
metric on the compact nontrivial quotient `AddCircle 1 = ℝ / ℤ` agrees with
`circleRiemannianNondegenerateMetric`, has signature `(1, 0)` everywhere, and makes
`ℝ → AddCircle 1` a pseudo-Riemannian local isometry. -/
theorem descendedCircleMetric_witness :
    Nontrivial (AddCircle (1 : ℝ)) ∧ CompactSpace (AddCircle (1 : ℝ)) ∧
      descendedCircleMetric = circleRiemannianNondegenerateMetric ∧
      (∀ z : AddCircle (1 : ℝ), descendedCircleMetric.signature z = (1, 0)) := by
  have heq : circleRiemannianNondegenerateMetric = descendedCircleMetric :=
    (constNondegenerateMetric realStdBilin isSymm_realStdBilin nondegenerate_realStdBilin
      ).eq_descend_of_apply_mfderiv (AddCircle.isLocalDiffeomorph_coe 1 ∞)
      QuotientAddGroup.mk_surjective
      (fun x x' v w v' w' _ hv hw ↦ constReal_eq_of_mfderiv_eq x x' v w v' w' hv hw)
      circleRiemannianNondegenerateMetric fun x v w ↦ by
        have hv : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ) ((↑) : ℝ → AddCircle (1 : ℝ)) x v : ℝ) = (v : ℝ) :=
          DFunLike.congr_fun (AddCircle.mfderiv_coe 1 x) v
        have hw : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ) ((↑) : ℝ → AddCircle (1 : ℝ)) x w : ℝ) = (w : ℝ) :=
          DFunLike.congr_fun (AddCircle.mfderiv_coe 1 x) w
        have h1 := circleRiemannianNondegenerateMetric_apply (x : AddCircle (1 : ℝ))
          (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ) ((↑) : ℝ → AddCircle (1 : ℝ)) x v)
          (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ) ((↑) : ℝ → AddCircle (1 : ℝ)) x w)
        have h2 := constNondegenerateMetric_apply realStdBilin isSymm_realStdBilin
          nondegenerate_realStdBilin x v w
        exact h1.trans ((congrArg₂ (fun a b : ℝ ↦ a * b) hv hw).trans h2.symm)
  exact ⟨nontrivial_addCircle_one, inferInstance, heq.symm, fun z ↦ by
    rw [← heq]; exact signature_circleRiemannianNondegenerateMetric z⟩

end Witness

end TauCeti.Manifold

end
