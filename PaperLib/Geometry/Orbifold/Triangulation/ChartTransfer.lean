module

public import PaperLib.Geometry.Orbifold.Triangulation.CenteredAtlas
public import PaperLib.Geometry.Orbifold.Triangulation.EquivariantComplex

import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Topology.MetricSpace.HausdorffDistance
import PaperLib.AlgebraicTopology.SimplicialComplex.EuclideanRealization
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Finite
import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Homeomorph
import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Injective
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Composition
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import all PaperLib.Geometry.Orbifold.Triangulation.EquivariantComplex

/-!
# Chart Transfer of Stratified and Star-Immersion Lifts and Iterated Subdivision

This module establishes the chart-transfer and subdivision machinery connecting local orbifold
charts to global simplicial lifts:

1. **`HasStarImmersionLifts`**: extends `HasStratifiedLifts` with closed-star right-derivative
   injectivity across pairs of simplices.
2. **Smooth ambient transition maps & single-simplex transfer**: given `ChartTransition`s
   `e₁ : C_k → C₁` and `e₂ : C_k → C₂`, constructs the ambient smooth transition map
   `transitionMap e₁ e₂ : ℝ^dim → ℝ^dim` with invertible `fderiv` on `Subtype.val '' range e₁`,
   and proves `transfer_stratifiedLift_via_transition`.
3. **Overlap clopen ball transitions (`exists_overlap_ball_transitions` &
   `exists_overlap_cover_transfer`)**: on any overlap point `b ∈ C₁.targetSet ∩ C₂.targetSet`,
   builds an open neighborhood `U_b` and centered ball chart `C_b` with transitions into `C₁, C₂`
   whose ranges are clopen in the preimages of `U_b`, yielding transfer of both single-simplex
   stratified lifts and pair-of-simplices star-immersion properties.
4. **Global lift star immersion & barycentric subdivision**: proves
   `isStarImmersion_liftedMap_of_hasStarImmersionLifts` and
   `hasStarImmersionLifts_barycentricSubdivision`.
5. **Iterated barycentric subdivision & Lebesgue mesh shrink**: defines `iterBaryComplex` and
   `iterBaryHomeomorph`, proves preservation of dimension bound, `HasStratifiedLifts`,
   `HasTopVertexIsotropy`, `HasStarImmersionLifts`, and `IsStarImmersion`, and proves
   `exists_iterBary_simplex_subset_cover`.

## Main definitions

* `PaperLib.Geometry.Orbifold.HasStarImmersionLifts`: stratified lifts with closed-star
  right-derivative injectivity across pairs of simplices.
* `PaperLib.Geometry.Orbifold.transitionMap`: ambient smooth transition map induced by a span of
  `ChartTransition`s.
* `PaperLib.Geometry.Orbifold.iterBaryVertex`, `PaperLib.Geometry.Orbifold.iterBaryComplex`,
  `PaperLib.Geometry.Orbifold.iterBaryHomeomorph`: `n`-fold iterated barycentric subdivision.

## Main results

* `PaperLib.Geometry.Orbifold.transfer_stratifiedLift_via_transition`: transfer of a stratified
  simplex lift across a span of `ChartTransition`s.
* `PaperLib.Geometry.Orbifold.exists_overlap_ball_transitions`,
  `PaperLib.Geometry.Orbifold.exists_overlap_cover_transfer`: local overlap neighborhoods
  transferring stratified lifts and star-immersion lift pairs between compatible charts.
* `PaperLib.Geometry.Orbifold.isStarImmersion_liftedMap_of_hasStarImmersionLifts`: global lifted
  map `liftedMap L C f` is a `C^∞` star immersion under `HasStarImmersionLifts` and
  `HasTopVertexIsotropy`.
* `PaperLib.Geometry.Orbifold.hasStarImmersionLifts_barycentricSubdivision`: barycentric
  subdivision preserves `HasStarImmersionLifts`.
* `PaperLib.Geometry.Orbifold.exists_iterBary_simplex_subset_cover`: Lebesgue-number mesh-shrink
  theorem for iterated barycentric subdivisions.

## References

* J. R. Munkres, *Elementary Differential Topology*, Annals of Math. Studies **54**, Princeton
  University Press, 1966, Chapter II, §§8–10.
* I. Moerdijk and D. A. Pronk, *Simplicial cohomology of orbifolds*, Indag. Math. (N.S.) **10**
  (1999), 269–293.
-/

public section

open Filter Function Set Topology TopologicalSpace PaperLib.Geometry
  AbstractSimplicialComplex PreAbstractSimplicialComplex TauCeti.SetLike
open scoped ContDiff Manifold

namespace PaperLib.Geometry.Orbifold

universe u v v₀ v₁ v₂

/-! ### 1. Star-Immersion Lifts -/

section StarImmersionLiftsDef

/-- A simplicial complex `L` over an orbifold chart `C` has *star-immersion lifts* if it has
`HasStratifiedLifts` and, for every pair of faces `(σ, τ)` and every pair of stratified lifts
`(gσ, gτ)` agreeing at a common point `b = b'`, equal right derivatives at `0` along segments from
`b` force equal endpoints and equal lift values. -/
def HasStarImmersionLifts {B : Type u} [TopologicalSpace B] {dim : ℕ} {ι : Type*}
    (L : AbstractSimplicialComplex ι) (C : OrbifoldChart.{u, v} B dim)
    (f : L.Realization → B) : Prop :=
  HasStratifiedLifts L C f ∧
  ∀ (σ τ : Face L) (gσ : StandardSimplex σ.1 → C.chartSet)
    (gτ : StandardSimplex τ.1 → C.chartSet),
    (∀ x, C.proj (gσ x) = f (L.faceInclusion σ x)) →
    TauCeti.IsSimplexImmersion 𝓘(ℝ, EuclideanSpace ℝ (Fin dim)) ∞ (fun x ↦ (gσ x).1) →
    (∀ x y : StandardSimplex σ.1, (∀ v ∈ σ.1, 0 < x.1 v) → (∀ v ∈ σ.1, 0 < y.1 v) →
      ∀ h : C.IsotropyGroup, h • gσ x = gσ x → h • gσ y = gσ y) →
    (∀ x, C.proj (gτ x) = f (L.faceInclusion τ x)) →
    TauCeti.IsSimplexImmersion 𝓘(ℝ, EuclideanSpace ℝ (Fin dim)) ∞ (fun x ↦ (gτ x).1) →
    (∀ x y : StandardSimplex τ.1, (∀ v ∈ τ.1, 0 < x.1 v) → (∀ v ∈ τ.1, 0 < y.1 v) →
      ∀ h : C.IsotropyGroup, h • gτ x = gτ x → h • gτ y = gτ y) →
    ∀ (b x : StandardSimplex σ.1) (b' y : StandardSimplex τ.1)
      (u : EuclideanSpace ℝ (Fin dim)),
      (b : ι →₀ ℝ) = b' → gσ b = gτ b' →
      HasDerivWithinAt
        (Set.IccExtend zero_le_one (fun t ↦ (gσ (StandardSimplex.lineMap b x t)).1))
        u (Set.Icc 0 1) 0 →
      HasDerivWithinAt
        (Set.IccExtend zero_le_one (fun t ↦ (gτ (StandardSimplex.lineMap b' y t)).1))
        u (Set.Icc 0 1) 0 →
      (x : ι →₀ ℝ) = y ∧ gσ x = gτ y

end StarImmersionLiftsDef

/-! ### 2. Smooth Ambient Transition Map and Single-Simplex Transfer -/

section TransitionTransfer

variable {B : Type u} [TopologicalSpace B] {dim : ℕ}

/-- The ambient Euclidean transition map `ℝ^dim → ℝ^dim` induced by a span of chart transitions
`e₁ : C_k → C₁` and `e₂ : C_k → C₂`, sending `(e₁ z).1 ↦ (e₂ z).1` and `0` elsewhere. -/
noncomputable def transitionMap {C_k : OrbifoldChart.{u, v₀} B dim}
    {C₁ : OrbifoldChart.{u, v₁} B dim} {C₂ : OrbifoldChart.{u, v₂} B dim}
    (e₁ : ChartTransition C_k C₁) (e₂ : ChartTransition C_k C₂) :
    EuclideanSpace ℝ (Fin dim) → EuclideanSpace ℝ (Fin dim) := fun y ↦ by
  classical
  exact if hy : ∃ z : C_k.chartSet, (e₁ z).1 = y then (e₂ hy.choose).1 else 0

/-- `transitionMap e₁ e₂` sends `(e₁ z).1` to `(e₂ z).1`. -/
@[simp]
theorem transitionMap_apply {C_k : OrbifoldChart.{u, v₀} B dim}
    {C₁ : OrbifoldChart.{u, v₁} B dim} {C₂ : OrbifoldChart.{u, v₂} B dim}
    (e₁ : ChartTransition C_k C₁) (e₂ : ChartTransition C_k C₂) (z : C_k.chartSet) :
    transitionMap e₁ e₂ (e₁ z).1 = (e₂ z).1 := by
  classical
  have hex : ∃ w : C_k.chartSet, (e₁ w).1 = (e₁ z).1 := ⟨z, rfl⟩
  simp only [transitionMap, hex, ↓reduceDIte]
  exact congrArg (fun w ↦ (e₂ w).1) (e₁.injective (Subtype.ext hex.choose_spec))

/-- Smoothness and injective derivative of `transitionMap e₁ e₂` at every point `(e₁ z).1`. -/
theorem transitionMap_contMDiffAt_and_hasFDerivAt {C_k : OrbifoldChart.{u, v₀} B dim}
    {C₁ : OrbifoldChart.{u, v₁} B dim} {C₂ : OrbifoldChart.{u, v₂} B dim}
    (e₁ : ChartTransition C_k C₁) (e₂ : ChartTransition C_k C₂) (z : C_k.chartSet) :
    ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin dim)) 𝓘(ℝ, EuclideanSpace ℝ (Fin dim)) ∞
      (transitionMap e₁ e₂) (e₁ z).1 ∧
    ∃ L : EuclideanSpace ℝ (Fin dim) →L[ℝ] EuclideanSpace ℝ (Fin dim),
      HasFDerivAt (transitionMap e₁ e₂) L (e₁ z).1 ∧ Function.Injective L := by
  let e₁_op : C_k.chartOpens → C₁.chartOpens := fun w ↦ ⟨(e₁ w).1, (e₁ w).2⟩
  let e₂_op : C_k.chartOpens → C₂.chartOpens := fun w ↦ ⟨(e₂ w).1, (e₂ w).2⟩
  let z_op : C_k.chartOpens := ⟨z.1, z.2⟩
  have h1_ld : IsLocalDiffeomorphAt 𝓘(ℝ, EuclideanSpace ℝ (Fin dim))
      𝓘(ℝ, EuclideanSpace ℝ (Fin dim)) ∞ ((Subtype.val : C₁.chartOpens → _) ∘ e₁_op) z_op :=
    IsLocalDiffeomorphAt.comp (K := 𝓘(ℝ, EuclideanSpace ℝ (Fin dim)))
      (hf := e₁.isLocalDiffeomorph z_op)
      (hg := TauCeti.isLocalDiffeomorph_subtype_val (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin dim)))
        (n := ∞) (U := C₁.chartOpens) (e₁_op z_op))
  have hcomp : transitionMap e₁ e₂ ∘ ((Subtype.val : C₁.chartOpens → _) ∘ e₁_op) =
      (Subtype.val : C₂.chartOpens → _) ∘ e₂_op := funext fun w ↦
    transitionMap_apply e₁ e₂ ⟨w.1, w.2⟩
  have h2_cmd : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin dim)) 𝓘(ℝ, EuclideanSpace ℝ (Fin dim)) ∞
      ((Subtype.val : C₂.chartOpens → _) ∘ e₂_op) z_op :=
    (contMDiff_subtype_val (e₂_op z_op)).comp z_op (e₂.contMDiff z_op)
  have hφ_cmd : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin dim)) 𝓘(ℝ, EuclideanSpace ℝ (Fin dim)) ∞
      (transitionMap e₁ e₂) (e₁ z).1 :=
    (h1_ld.contMDiffAt_comp_iff le_rfl).1 (hcomp.symm ▸ h2_cmd)
  have hφ_mdiff : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin dim))
      𝓘(ℝ, EuclideanSpace ℝ (Fin dim)) (transitionMap e₁ e₂)
      (((Subtype.val : C₁.chartOpens → _) ∘ e₁_op) z_op) :=
    hφ_cmd.mdifferentiableAt (by simp)
  have hφ_diff : DifferentiableAt ℝ (transitionMap e₁ e₂) (e₁ z).1 :=
    mdifferentiableAt_iff_differentiableAt.1 hφ_mdiff
  refine ⟨hφ_cmd, fderiv ℝ (transitionMap e₁ e₂) (e₁ z).1, hφ_diff.hasFDerivAt, ?_⟩
  have h1_inv := h1_ld.isInvertible_mfderiv (by simp)
  have hchain : (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin dim)) 𝓘(ℝ, EuclideanSpace ℝ (Fin dim))
      (transitionMap e₁ e₂) (((Subtype.val : C₁.chartOpens → _) ∘ e₁_op) z_op)).comp
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin dim)) 𝓘(ℝ, EuclideanSpace ℝ (Fin dim))
        ((Subtype.val : C₁.chartOpens → _) ∘ e₁_op) z_op) =
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin dim)) 𝓘(ℝ, EuclideanSpace ℝ (Fin dim))
        ((Subtype.val : C₂.chartOpens → _) ∘ e₂_op) z_op := by
    rw [← mfderiv_comp z_op hφ_mdiff (h1_ld.mdifferentiableAt (by simp)), hcomp]
  have h2_inj : Function.Injective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin dim))
      𝓘(ℝ, EuclideanSpace ℝ (Fin dim)) ((Subtype.val : C₂.chartOpens → _) ∘ e₂_op) z_op) := by
    intro v w hvw
    rw [TauCeti.Manifold.mfderiv_subtype_val_comp_apply,
      TauCeti.Manifold.mfderiv_subtype_val_comp_apply] at hvw
    exact e₂.mfderiv_injective z_op hvw
  intro v w hvw
  obtain ⟨v', rfl⟩ := h1_inv.surjective v
  obtain ⟨w', rfl⟩ := h1_inv.surjective w
  have heq : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin dim)) 𝓘(ℝ, EuclideanSpace ℝ (Fin dim))
        ((Subtype.val : C₂.chartOpens → _) ∘ e₂_op) z_op v' =
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin dim)) 𝓘(ℝ, EuclideanSpace ℝ (Fin dim))
        ((Subtype.val : C₂.chartOpens → _) ∘ e₂_op) z_op w' := by
    have h1 := congrArg (fun f ↦ f v') hchain
    have h2 := congrArg (fun f ↦ f w') hchain
    have hmid : (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin dim)) 𝓘(ℝ, EuclideanSpace ℝ (Fin dim))
          (transitionMap e₁ e₂) (((Subtype.val : C₁.chartOpens → _) ∘ e₁_op) z_op)).comp
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin dim)) 𝓘(ℝ, EuclideanSpace ℝ (Fin dim))
            ((Subtype.val : C₁.chartOpens → _) ∘ e₁_op) z_op) v' =
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin dim)) 𝓘(ℝ, EuclideanSpace ℝ (Fin dim))
          (transitionMap e₁ e₂) (((Subtype.val : C₁.chartOpens → _) ∘ e₁_op) z_op)).comp
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin dim)) 𝓘(ℝ, EuclideanSpace ℝ (Fin dim))
            ((Subtype.val : C₁.chartOpens → _) ∘ e₁_op) z_op) w' := by
      change mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin dim)) 𝓘(ℝ, EuclideanSpace ℝ (Fin dim))
          (transitionMap e₁ e₂) (e₁ z).1 _ =
        mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin dim)) 𝓘(ℝ, EuclideanSpace ℝ (Fin dim))
          (transitionMap e₁ e₂) (e₁ z).1 _
      rw [mfderiv_eq_fderiv]
      exact hvw
    exact h1.symm.trans (hmid.trans h2)
  rw [h2_inj heq]

/-- **Single-simplex transfer across a span of chart transitions**: if `g₁` is a stratified lift
of `f ∘ L.faceInclusion σ` into `C₁` whose range lies in `Set.range e₁`, then pulling back along
`e₁` and pushing forward along `e₂` produces a stratified lift `g₂` into `C₂` agreeing with
`transitionMap e₁ e₂` on coordinates. -/
theorem transfer_stratifiedLift_via_transition
    {C_k : OrbifoldChart.{u, v₀} B dim}
    {C₁ : OrbifoldChart.{u, v₁} B dim} {C₂ : OrbifoldChart.{u, v₂} B dim}
    (e₁ : ChartTransition C_k C₁) (e₂ : ChartTransition C_k C₂)
    [FaithfulSMul C₂.IsotropyGroup C₂.chartSet]
    (ρ₂ : C₂.IsotropyGroup →* (EuclideanSpace ℝ (Fin dim) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin dim)))
    (hρ₂ : ∀ (g : C₂.IsotropyGroup) (x : C₂.chartSet), (g • x).1 = ρ₂ g x.1)
    {ι : Type*} {L : AbstractSimplicialComplex ι} {f : L.Realization → B} {σ : Face L}
    (g₁ : StandardSimplex σ.1 → C₁.chartSet)
    (hg₁_proj : ∀ x, C₁.proj (g₁ x) = f (L.faceInclusion σ x))
    (hg₁_imm : TauCeti.IsSimplexImmersion 𝓘(ℝ, EuclideanSpace ℝ (Fin dim)) ∞ (fun x ↦ (g₁ x).1))
    (hg₁_stab : ∀ x y : StandardSimplex σ.1, (∀ v ∈ σ.1, 0 < x.1 v) → (∀ v ∈ σ.1, 0 < y.1 v) →
      ∀ h : C₁.IsotropyGroup, h • g₁ x = g₁ x → h • g₁ y = g₁ y)
    (hrange : Set.range g₁ ⊆ Set.range e₁) :
    ∃ g₂ : StandardSimplex σ.1 → C₂.chartSet,
      (∀ x, (g₂ x).1 = transitionMap e₁ e₂ (g₁ x).1) ∧
      (∀ x, C₂.proj (g₂ x) = f (L.faceInclusion σ x)) ∧
      TauCeti.IsSimplexImmersion 𝓘(ℝ, EuclideanSpace ℝ (Fin dim)) ∞ (fun x ↦ (g₂ x).1) ∧
      (∀ x y : StandardSimplex σ.1, (∀ v ∈ σ.1, 0 < x.1 v) → (∀ v ∈ σ.1, 0 < y.1 v) →
        ∀ h : C₂.IsotropyGroup, h • g₂ x = g₂ x ↔ h • g₂ y = g₂ y) := by
  let gk : StandardSimplex σ.1 → C_k.chartSet :=
    fun x ↦ e₁.toHomeomorphRange.symm ⟨g₁ x, hrange ⟨x, rfl⟩⟩
  have he₁gk : ∀ x, e₁ (gk x) = g₁ x := fun x ↦
    e₁.apply_toHomeomorphRange_symm ⟨g₁ x, hrange ⟨x, rfl⟩⟩
  let g₂ : StandardSimplex σ.1 → C₂.chartSet := fun x ↦ e₂ (gk x)
  have hg₂_eq : ∀ x, (g₂ x).1 = transitionMap e₁ e₂ (g₁ x).1 := fun x ↦ by
    rw [← he₁gk x, transitionMap_apply]
  have hg₂_proj : ∀ x, C₂.proj (g₂ x) = f (L.faceInclusion σ x) := fun x ↦ by
    rw [e₂.proj_apply, ← e₁.proj_apply, he₁gk x, hg₁_proj x]
  have hg₂_imm : TauCeti.IsSimplexImmersion 𝓘(ℝ, EuclideanSpace ℝ (Fin dim)) ∞
      (fun x ↦ (g₂ x).1) := by
    have hfun : (fun x ↦ (g₂ x).1) = transitionMap e₁ e₂ ∘ (fun x ↦ (g₁ x).1) := funext hg₂_eq
    rw [hfun]
    let S : Set (EuclideanSpace ℝ (Fin dim)) := Subtype.val '' Set.range e₁
    have hgs : Set.range (fun x ↦ (g₁ x).1) ⊆ S := by
      rintro _ ⟨x, rfl⟩; exact ⟨g₁ x, hrange ⟨x, rfl⟩, rfl⟩
    have hcmd : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin dim)) 𝓘(ℝ, EuclideanSpace ℝ (Fin dim)) ∞
        (transitionMap e₁ e₂) S := by
      rintro _ ⟨_, ⟨z, rfl⟩, rfl⟩
      exact (transitionMap_contMDiffAt_and_hasFDerivAt e₁ e₂ z).1.contMDiffWithinAt
    refine hg₁_imm.comp_of_contMDiffOn hgs hcmd ?_
    rintro _ ⟨x, rfl⟩
    obtain ⟨L', hL'f, hL'inj⟩ := (transitionMap_contMDiffAt_and_hasFDerivAt e₁ e₂ (gk x)).2
    rw [he₁gk x] at hL'f
    exact ⟨L', hL'f.hasMFDerivAt.hasMFDerivWithinAt, hL'inj⟩
  obtain ⟨φ₁, -, hφ₁⟩ := e₁.equivariant
  obtain ⟨φ₂, -, hφ₂⟩ := e₂.equivariant
  have hg₂_stab : ∀ x y : StandardSimplex σ.1, (∀ v ∈ σ.1, 0 < x.1 v) → (∀ v ∈ σ.1, 0 < y.1 v) →
      ∀ h : C₂.IsotropyGroup, h • g₂ x = g₂ x → h • g₂ y = g₂ y := by
    intro x y hx hy h hhx
    obtain ⟨k, rfl, hkx⟩ := e₂.exists_hom_eq_of_smul_eq hφ₂ ρ₂ hρ₂ hhx
    have h1x : φ₁ k • g₁ x = g₁ x := by
      rw [← he₁gk x, ← hφ₁ k (gk x), hkx]
    have h1y : φ₁ k • g₁ y = g₁ y := hg₁_stab x y hx hy (φ₁ k) h1x
    have hky : k • gk y = gk y := e₁.injective (by rw [hφ₁ k (gk y), he₁gk y, h1y])
    change φ₂ k • e₂ (gk y) = e₂ (gk y)
    rw [← hφ₂ k (gk y), hky]
  exact ⟨g₂, hg₂_eq, hg₂_proj, hg₂_imm, fun x y hx hy h ↦
    ⟨hg₂_stab x y hx hy h, hg₂_stab y x hy hx h⟩⟩

end TransitionTransfer

/-! ### 3. Overlap Clopen Ball Transitions and Cover Transfer -/

section OverlapTransfer

variable {B : Type u} [TopologicalSpace B] {dim : ℕ}

/-- Acting by a group element `h : C.IsotropyGroup` on a linear orthogonal chart `C` defines a
self-`ChartTransition C C`. -/
noncomputable def groupSmulTransition (C : OrbifoldChart.{u, v} B dim)
    (ρ : C.IsotropyGroup →* (EuclideanSpace ℝ (Fin dim) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin dim)))
    (hρ : ∀ (g : C.IsotropyGroup) (x : C.chartSet), (g • x).1 = ρ g x.1)
    (h : C.IsotropyGroup) : ChartTransition C C where
  toFun x := h • x
  contMDiff := by
    let f_op : C.chartOpens → C.chartOpens := fun x ↦
      let y : C.chartSet := ⟨x.1, x.2⟩
      ⟨(h • y).1, (h • y).2⟩
    refine (TauCeti.ContMDiff.subtypeVal_comp_iff C.chartOpens f_op).1 ?_
    have hcomp : (Subtype.val : C.chartOpens → _) ∘ f_op =
        (ρ h).toContinuousLinearEquiv ∘ (Subtype.val : C.chartOpens → _) :=
      funext fun x ↦ hρ h ⟨x.1, x.2⟩
    rw [hcomp]
    exact (ρ h).toContinuousLinearEquiv.contDiff.contMDiff.comp contMDiff_subtype_val
  mfderiv_injective x v w hvw := by
    let f_op : C.chartOpens → C.chartOpens := fun y ↦
      let y' : C.chartSet := ⟨y.1, y.2⟩
      ⟨(h • y').1, (h • y').2⟩
    have hcomp : (Subtype.val : C.chartOpens → _) ∘ f_op =
        (ρ h).toContinuousLinearEquiv ∘ (Subtype.val : C.chartOpens → _) :=
      funext fun y ↦ hρ h ⟨y.1, y.2⟩
    have h1 := TauCeti.Manifold.mfderiv_subtype_val_comp_apply
      (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin dim)))
      (J := 𝓘(ℝ, EuclideanSpace ℝ (Fin dim))) (f := f_op) (x := x) v
    have h2 := TauCeti.Manifold.mfderiv_subtype_val_comp_apply
      (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin dim)))
      (J := 𝓘(ℝ, EuclideanSpace ℝ (Fin dim))) (f := f_op) (x := x) w
    have heq : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin dim)) 𝓘(ℝ, EuclideanSpace ℝ (Fin dim))
          ((Subtype.val : C.chartOpens → _) ∘ f_op) x v =
        mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin dim)) 𝓘(ℝ, EuclideanSpace ℝ (Fin dim))
          ((Subtype.val : C.chartOpens → _) ∘ f_op) x w := by
      rw [h1, h2]; exact hvw
    have hρ_diff : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin dim))
        𝓘(ℝ, EuclideanSpace ℝ (Fin dim)) (ρ h).toContinuousLinearEquiv x.1 :=
      (ρ h).toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.hasMFDerivAt.mdifferentiableAt
    rw [hcomp, mfderiv_comp x hρ_diff
      (contMDiff_subtype_val.mdifferentiableAt one_ne_zero)] at heq
    have hρ_mf : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin dim)) 𝓘(ℝ, EuclideanSpace ℝ (Fin dim))
        (ρ h).toContinuousLinearEquiv x.1 =
        (ρ h).toContinuousLinearEquiv.toContinuousLinearMap := by
      rw [mfderiv_eq_fderiv]
      exact (ρ h).toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.fderiv
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hρ_mf] at heq
    exact TauCeti.Manifold.mfderiv_subtype_val_injective x
      ((ρ h).toContinuousLinearEquiv.injective heq)
  isEmbedding := (Homeomorph.smul h).isEmbedding
  proj_apply x := C.proj_smul h x
  equivariant := by
    refine ⟨MulAut.conj h, (MulAut.conj h).injective, fun g x ↦ ?_⟩
    change h • (g • x) = (h * g * h⁻¹) • (h • x)
    rw [mul_smul, mul_smul, inv_smul_smul]

/-- Lifting a chart transition `s : C_b → C_big` from a centered ball chart `C_b` (fixing `0`)
through an open chart transition `t : C₁ → C_big` when `Set.range s ⊆ Set.range t`. -/
private noncomputable def liftChartTransition {C_b C₁ C_big : OrbifoldChart.{u, v} B dim}
    [FaithfulSMul C_big.IsotropyGroup C_big.chartSet]
    (ρ_big : C_big.IsotropyGroup →* (EuclideanSpace ℝ (Fin dim) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin dim)))
    (hρ_big : ∀ (g : C_big.IsotropyGroup) (x : C_big.chartSet), (g • x).1 = ρ_big g x.1)
    (z₀ : C_b.chartSet) (hz₀_fix : ∀ g : C_b.IsotropyGroup, g • z₀ = z₀)
    (s : ChartTransition C_b C_big) (t : ChartTransition C₁ C_big)
    (hrange : Set.range s ⊆ Set.range t) :
    ChartTransition C_b C₁ := by
  classical
  let f : C_b.chartSet → C₁.chartSet :=
    fun z ↦ t.toHomeomorphRange.symm ⟨s z, hrange ⟨z, rfl⟩⟩
  have htf : ∀ z, t (f z) = s z := fun z ↦
    t.apply_toHomeomorphRange_symm ⟨s z, hrange ⟨z, rfl⟩⟩
  have hf_emb : IsEmbedding f :=
    IsEmbedding.of_comp (t.toHomeomorphRange.symm.continuous.comp
      (s.isEmbedding.continuous.subtype_mk _)) t.isEmbedding.continuous
      (by have : t ∘ f = s := funext htf; rw [this]; exact s.isEmbedding)
  let f_op : C_b.chartOpens → C₁.chartOpens := fun z ↦ ⟨(f z).1, (f z).2⟩
  let s_op : C_b.chartOpens → C_big.chartOpens := fun z ↦ ⟨(s z).1, (s z).2⟩
  let t_op : C₁.chartOpens → C_big.chartOpens := fun z ↦ ⟨(t z).1, (t z).2⟩
  have htf_op : t_op ∘ f_op = s_op := funext fun z ↦ Subtype.ext (congrArg Subtype.val (htf z))
  have hf_ld : ∀ z : C_b.chartOpens, IsLocalDiffeomorphAt 𝓘(ℝ, EuclideanSpace ℝ (Fin dim))
      𝓘(ℝ, EuclideanSpace ℝ (Fin dim)) ∞ f_op z := fun z ↦ by
    have hcomp_ld : IsLocalDiffeomorphAt 𝓘(ℝ, EuclideanSpace ℝ (Fin dim))
        𝓘(ℝ, EuclideanSpace ℝ (Fin dim)) ∞ (t_op ∘ f_op) z := by
      rw [htf_op]; exact s.isLocalDiffeomorph z
    exact hcomp_ld.of_comp_left (t.isLocalDiffeomorph (f_op z)) hf_emb.continuous.continuousAt
  refine
    { toFun := f
      contMDiff := fun z ↦ (hf_ld z).contMDiffAt
      mfderiv_injective := fun z ↦ ((hf_ld z).isInvertible_mfderiv (by simp)).injective
      isEmbedding := hf_emb
      proj_apply := fun z ↦ by rw [← t.proj_apply, htf z, s.proj_apply]
      equivariant := ?_ }
  obtain ⟨φ_s, hφ_sinj, hφ_s⟩ := s.equivariant
  obtain ⟨φ_t, hφ_tinj, hφ_t⟩ := t.equivariant
  have hlift : ∀ g : C_b.IsotropyGroup, ∃ k : C₁.IsotropyGroup, φ_s g = φ_t k := by
    intro g
    have hfix : φ_s g • t (f z₀) = t (f z₀) := by
      rw [htf z₀, ← hφ_s g z₀, hz₀_fix g]
    obtain ⟨k, hk, -⟩ := t.exists_hom_eq_of_smul_eq hφ_t ρ_big hρ_big hfix
    exact ⟨k, hk⟩
  let ψfun : C_b.IsotropyGroup → C₁.IsotropyGroup := fun g ↦ (hlift g).choose
  have hψ_spec : ∀ g, φ_t (ψfun g) = φ_s g := fun g ↦ (hlift g).choose_spec.symm
  let ψ : C_b.IsotropyGroup →* C₁.IsotropyGroup :=
    { toFun := ψfun
      map_one' := hφ_tinj (by rw [hψ_spec, map_one, map_one])
      map_mul' := fun g₁ g₂ ↦ hφ_tinj (by rw [map_mul, hψ_spec, hψ_spec, hψ_spec, map_mul]) }
  refine ⟨ψ, fun g₁ g₂ h12 ↦ ?_, fun g z ↦ ?_⟩
  · change ψfun g₁ = ψfun g₂ at h12
    exact hφ_sinj (by rw [← hψ_spec g₁, ← hψ_spec g₂, h12])
  · change f (g • z) = ψfun g • f z
    exact t.injective (by rw [htf (g • z), hφ_s g z, ← htf z, ← hψ_spec g, ← hφ_t (ψfun g) (f z)])

private lemma isClopen_range_of_ball_sep {C_b C₁ : OrbifoldChart.{u, v} B dim}
    [FaithfulSMul C₁.IsotropyGroup C₁.chartSet]
    (ρ₁ : C₁.IsotropyGroup →* (EuclideanSpace ℝ (Fin dim) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin dim)))
    (hρ₁ : ∀ (g : C₁.IsotropyGroup) (x : C₁.chartSet), (g • x).1 = ρ₁ g x.1)
    (e₁ : ChartTransition C_b C₁) (z₀ : C_b.chartSet) {r₁ : ℝ}
    (hr₁_sep : ∀ g : C₁.IsotropyGroup, g • e₁ z₀ ≠ e₁ z₀ →
      ∀ w₁ w₂ : EuclideanSpace ℝ (Fin dim),
        w₁ ∈ Metric.ball (e₁ z₀).1 r₁ → w₂ ∈ Metric.ball (e₁ z₀).1 r₁ → ρ₁ g w₁ ≠ w₂)
    (he₁_ball : ∀ z : C_b.chartSet, (e₁ z).1 ∈ Metric.ball (e₁ z₀).1 r₁) :
    IsClopen ((Subtype.val : C₁.proj ⁻¹' C_b.targetSet → C₁.chartSet) ⁻¹' Set.range e₁) := by
  obtain ⟨φ₁, -, hφ₁⟩ := e₁.equivariant
  constructor
  · rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
    rintro ⟨w, hw_pre⟩ hw_not
    have hw_tgt : C₁.proj w ∈ C_b.targetSet := hw_pre
    obtain ⟨z, hz_proj⟩ := C_b.range_proj.symm ▸ hw_tgt
    have hproj : C₁.proj (e₁ z) = C₁.proj w := (e₁.proj_apply z).trans hz_proj
    have hq : Quotient.mk'' (e₁ z) = Quotient.mk'' w :=
      C₁.quotientHomeomorph.injective (Subtype.ext hproj)
    obtain ⟨g', hg'⟩ := Quotient.exact' hq
    let g : C₁.IsotropyGroup := g'⁻¹
    have hgw : g • e₁ z = w := by dsimp [g]; rw [← hg', inv_smul_smul]
    have hg_nfix : g • e₁ z₀ ≠ e₁ z₀ := by
      intro hfix
      obtain ⟨k, hk, -⟩ := e₁.exists_hom_eq_of_smul_eq hφ₁ ρ₁ hρ₁ hfix
      rw [hk] at hgw
      exact hw_not ⟨k • z, by rw [hφ₁ k z, hgw]⟩
    let W : Set C₁.chartSet := (fun y : C₁.chartSet ↦ g • y) '' Set.range e₁
    have hW_open : IsOpen W := (Homeomorph.smul g).isOpenMap _ e₁.isOpen_range
    refine ⟨(Subtype.val : C₁.proj ⁻¹' C_b.targetSet → C₁.chartSet) ⁻¹' W, ?_,
      hW_open.preimage continuous_subtype_val, ⟨e₁ z, ⟨z, rfl⟩, hgw⟩⟩
    intro u huW huR
    obtain ⟨_, ⟨z', rfl⟩, hu1⟩ := huW
    obtain ⟨z'', hu2⟩ := huR
    have h1 : (e₁ z').1 ∈ Metric.ball (e₁ z₀).1 r₁ := he₁_ball z'
    have h2 : (e₁ z'').1 ∈ Metric.ball (e₁ z₀).1 r₁ := he₁_ball z''
    have h12 : g • e₁ z' = e₁ z'' := hu1.trans hu2.symm
    exact hr₁_sep g hg_nfix (e₁ z').1 (e₁ z'').1 h1 h2
      ((hρ₁ g (e₁ z')).symm.trans (congrArg Subtype.val h12))
  · exact e₁.isOpen_range.preimage continuous_subtype_val

/-- **Overlap clopen ball transitions**: at any point `b ∈ C₁.targetSet ∩ C₂.targetSet` in the
overlap of two faithful linear orthogonal charts `C₁, C₂` embedding into a compatible orbifold
atlas, there exists an open neighborhood `U ⊆ C₁.targetSet ∩ C₂.targetSet` of `b`, a centered
ball chart `C_b` with `C_b.targetSet = U`, and chart transitions `e₁ : C_b → C₁`, `e₂ : C_b → C₂`
whose ranges are clopen in `C₁.proj ⁻¹' U` and `C₂.proj ⁻¹' U` respectively. -/
theorem exists_overlap_ball_transitions {Index : Type*}
    (charts : Index → OrbifoldChart.{u, v} B dim)
    (faithfulSMul : ∀ i : Index, FaithfulSMul (charts i).IsotropyGroup (charts i).chartSet)
    (linearAction : ∀ i : Index, (charts i).IsotropyGroup →*
      (EuclideanSpace ℝ (Fin dim) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin dim)))
    (linearAction_apply : ∀ (i : Index) (g : (charts i).IsotropyGroup) (x : (charts i).chartSet),
      (g • x).1 = linearAction i g x.1)
    (compat : ∀ i j : Index, ∀ b ∈ (charts i).targetSet ∩ (charts j).targetSet,
      ∃ k : Index, b ∈ (charts k).targetSet ∧
        Nonempty (ChartTransition (charts k) (charts i)) ∧
        Nonempty (ChartTransition (charts k) (charts j)))
    {i₁ i₂ : Index} {C₁ C₂ : OrbifoldChart.{u, v} B dim}
    [FaithfulSMul C₁.IsotropyGroup C₁.chartSet] [FaithfulSMul C₂.IsotropyGroup C₂.chartSet]
    (ρ₁ : C₁.IsotropyGroup →* (EuclideanSpace ℝ (Fin dim) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin dim)))
    (hρ₁ : ∀ (g : C₁.IsotropyGroup) (x : C₁.chartSet), (g • x).1 = ρ₁ g x.1)
    (ρ₂ : C₂.IsotropyGroup →* (EuclideanSpace ℝ (Fin dim) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin dim)))
    (hρ₂ : ∀ (g : C₂.IsotropyGroup) (x : C₂.chartSet), (g • x).1 = ρ₂ g x.1)
    (t₁ : ChartTransition C₁ (charts i₁)) (t₂ : ChartTransition C₂ (charts i₂))
    {b : B} (hb : b ∈ C₁.targetSet ∩ C₂.targetSet) :
    ∃ (C_b : OrbifoldChart.{u, v} B dim) (e₁ : ChartTransition C_b C₁)
      (e₂ : ChartTransition C_b C₂),
      b ∈ C_b.targetSet ∧
      C_b.targetSet ⊆ C₁.targetSet ∩ C₂.targetSet ∧
      IsClopen ((Subtype.val : C₁.proj ⁻¹' C_b.targetSet → C₁.chartSet) ⁻¹' Set.range e₁) ∧
      IsClopen ((Subtype.val : C₂.proj ⁻¹' C_b.targetSet → C₂.chartSet) ⁻¹' Set.range e₂) := by
  obtain ⟨y₁, hy₁⟩ := C₁.range_proj.symm ▸ hb.1
  obtain ⟨y₂, hy₂⟩ := C₂.range_proj.symm ▸ hb.2
  have hb₁ : b ∈ (charts i₁).targetSet := by
    rw [← hy₁, ← t₁.proj_apply y₁]; exact (charts i₁).proj_mem_targetSet _
  have hb₂ : b ∈ (charts i₂).targetSet := by
    rw [← hy₂, ← t₂.proj_apply y₂]; exact (charts i₂).proj_mem_targetSet _
  obtain ⟨k, hbk, ⟨sk₁⟩, ⟨sk₂⟩⟩ := compat i₁ i₂ b ⟨hb₁, hb₂⟩
  let _ := faithfulSMul k
  let _ := faithfulSMul i₁
  let _ := faithfulSMul i₂
  obtain ⟨r₀, hr₀, Ck0, _, ρk0, ek0, hcs0, hρk0, hproj0⟩ :=
    exists_centeredBallChart (charts k) (linearAction k) (linearAction_apply k) hbk
  let z₀ : Ck0.chartSet := ⟨0, hcs0.symm ▸ Metric.mem_ball_self hr₀⟩
  let s₁₀ : ChartTransition Ck0 (charts i₁) := sk₁.comp ek0
  let s₂₀ : ChartTransition Ck0 (charts i₂) := sk₂.comp ek0
  have hp1 : (charts i₁).proj (s₁₀ z₀) = (charts i₁).proj (t₁ y₁) := by
    rw [s₁₀.proj_apply, t₁.proj_apply, hproj0, hy₁]
  have hp2 : (charts i₂).proj (s₂₀ z₀) = (charts i₂).proj (t₂ y₂) := by
    rw [s₂₀.proj_apply, t₂.proj_apply, hproj0, hy₂]
  have ⟨h₁, hh₁⟩ : ∃ h₁ : (charts i₁).IsotropyGroup, h₁ • s₁₀ z₀ = t₁ y₁ := by
    have hq := (charts i₁).quotientHomeomorph.injective (Subtype.ext hp1)
    obtain ⟨g, hg⟩ := Quotient.exact' hq
    exact ⟨g⁻¹, by rw [← hg, inv_smul_smul]⟩
  have ⟨h₂, hh₂⟩ : ∃ h₂ : (charts i₂).IsotropyGroup, h₂ • s₂₀ z₀ = t₂ y₂ := by
    have hq := (charts i₂).quotientHomeomorph.injective (Subtype.ext hp2)
    obtain ⟨g, hg⟩ := Quotient.exact' hq
    exact ⟨g⁻¹, by rw [← hg, inv_smul_smul]⟩
  let s₁ : ChartTransition Ck0 (charts i₁) :=
    (groupSmulTransition (charts i₁) (linearAction i₁) (linearAction_apply i₁) h₁).comp s₁₀
  let s₂ : ChartTransition Ck0 (charts i₂) :=
    (groupSmulTransition (charts i₂) (linearAction i₂) (linearAction_apply i₂) h₂).comp s₂₀
  obtain ⟨r₁, hr₁, -, hr₁_sep⟩ := exists_centeredBallRadius C₁ ρ₁ hρ₁ y₁
  obtain ⟨r₂, hr₂, -, hr₂_sep⟩ := exists_centeredBallRadius C₂ ρ₂ hρ₂ y₂
  let W₁ : Set (charts i₁).chartSet :=
    t₁ '' {w : C₁.chartSet | w.1 ∈ Metric.ball y₁.1 r₁}
  let W₂ : Set (charts i₂).chartSet :=
    t₂ '' {w : C₂.chartSet | w.1 ∈ Metric.ball y₂.1 r₂}
  have hW₁_open : IsOpen W₁ :=
    t₁.isOpenEmbedding.isOpenMap _ (Metric.isOpen_ball.preimage continuous_subtype_val)
  have hW₂_open : IsOpen W₂ :=
    t₂.isOpenEmbedding.isOpenMap _ (Metric.isOpen_ball.preimage continuous_subtype_val)
  have hz₀_mem : z₀ ∈ s₁ ⁻¹' W₁ ∩ s₂ ⁻¹' W₂ :=
    ⟨⟨y₁, Metric.mem_ball_self hr₁, hh₁.symm⟩, ⟨y₂, Metric.mem_ball_self hr₂, hh₂.symm⟩⟩
  have hpre_open : IsOpen (s₁ ⁻¹' W₁ ∩ s₂ ⁻¹' W₂) :=
    (hW₁_open.preimage s₁.isEmbedding.continuous).inter
      (hW₂_open.preimage s₂.isEmbedding.continuous)
  obtain ⟨V, hVopen, hVeq⟩ := isOpen_induced_iff.1 hpre_open
  have h0V : (0 : EuclideanSpace ℝ (Fin dim)) ∈ V := by
    have hmem : z₀ ∈ Subtype.val ⁻¹' V := hVeq.symm ▸ hz₀_mem
    exact hmem
  obtain ⟨r_v, hr_v, hball_v⟩ := Metric.isOpen_iff.1 hVopen 0 h0V
  let r' : ℝ := min r₀ r_v
  have hr'_pos : 0 < r' := lt_min hr₀ hr_v
  have hr'_le : r' ≤ r₀ := min_le_left _ _
  let Cb := restrictBallChart Ck0 ρk0 hρk0 hr'_pos hcs0 hr'_le
  let inc := restrictBallChartTransition Ck0 ρk0 hρk0 hr'_pos hcs0 hr'_le
  let s₁' : ChartTransition Cb (charts i₁) := s₁.comp inc
  let s₂' : ChartTransition Cb (charts i₂) := s₂.comp inc
  have hCb_mem : ∀ z : Cb.chartSet, inc z ∈ s₁ ⁻¹' W₁ ∩ s₂ ⁻¹' W₂ := fun z ↦ by
    have hzV : (inc z).1 ∈ V := by
      rw [restrictBallChartTransition_val]
      exact hball_v (Metric.ball_subset_ball (min_le_right r₀ r_v) z.2)
    exact hVeq ▸ hzV
  have hs₁'_sub : Set.range s₁' ⊆ Set.range t₁ := by
    rintro _ ⟨z, rfl⟩
    obtain ⟨w, -, hw⟩ := (hCb_mem z).1
    exact ⟨w, hw⟩
  have hs₂'_sub : Set.range s₂' ⊆ Set.range t₂ := by
    rintro _ ⟨z, rfl⟩
    obtain ⟨w, -, hw⟩ := (hCb_mem z).2
    exact ⟨w, hw⟩
  let z₀' : Cb.chartSet := ⟨0, Metric.mem_ball_self hr'_pos⟩
  have hinc_z₀' : inc z₀' = z₀ :=
    Subtype.ext (restrictBallChartTransition_val Ck0 ρk0 hρk0 hr'_pos hcs0 hr'_le z₀')
  have hz₀'_fix : ∀ g : Cb.IsotropyGroup, g • z₀' = z₀' := fun g ↦ Subtype.ext <| by
    rw [restrictBallChart_smul_val]; exact map_zero (ρk0 g)
  let e₁ : ChartTransition Cb C₁ :=
    liftChartTransition (linearAction i₁) (linearAction_apply i₁) z₀' hz₀'_fix s₁' t₁ hs₁'_sub
  let e₂ : ChartTransition Cb C₂ :=
    liftChartTransition (linearAction i₂) (linearAction_apply i₂) z₀' hz₀'_fix s₂' t₂ hs₂'_sub
  have hte₁ : ∀ z, t₁ (e₁ z) = s₁' z := fun z ↦
    t₁.apply_toHomeomorphRange_symm ⟨s₁' z, hs₁'_sub ⟨z, rfl⟩⟩
  have hte₂ : ∀ z, t₂ (e₂ z) = s₂' z := fun z ↦
    t₂.apply_toHomeomorphRange_symm ⟨s₂' z, hs₂'_sub ⟨z, rfl⟩⟩
  have he₁_z₀ : e₁ z₀' = y₁ := t₁.injective <| by
    rw [hte₁ z₀', ChartTransition.comp_apply, hinc_z₀']
    exact hh₁
  have he₂_z₀ : e₂ z₀' = y₂ := t₂.injective <| by
    rw [hte₂ z₀', ChartTransition.comp_apply, hinc_z₀']
    exact hh₂
  have he₁_ball : ∀ z : Cb.chartSet, (e₁ z).1 ∈ Metric.ball (e₁ z₀').1 r₁ := fun z ↦ by
    rw [he₁_z₀]
    obtain ⟨w, hw, htw⟩ := (hCb_mem z).1
    have hwe : e₁ z = w := t₁.injective ((hte₁ z).trans htw.symm)
    exact hwe ▸ hw
  have he₂_ball : ∀ z : Cb.chartSet, (e₂ z).1 ∈ Metric.ball (e₂ z₀').1 r₂ := fun z ↦ by
    rw [he₂_z₀]
    obtain ⟨w, hw, htw⟩ := (hCb_mem z).2
    have hwe : e₂ z = w := t₂.injective ((hte₂ z).trans htw.symm)
    exact hwe ▸ hw
  refine ⟨Cb, e₁, e₂, ?_, ?_,
    isClopen_range_of_ball_sep ρ₁ hρ₁ e₁ z₀' (he₁_z₀.symm ▸ hr₁_sep) he₁_ball,
    isClopen_range_of_ball_sep ρ₂ hρ₂ e₂ z₀' (he₂_z₀.symm ▸ hr₂_sep) he₂_ball⟩
  · rw [← Cb.range_proj]
    refine ⟨z₀', ?_⟩
    rw [← e₁.proj_apply z₀', he₁_z₀, hy₁]
  · intro x hx
    obtain ⟨z, rfl⟩ := Cb.range_proj.symm ▸ hx
    exact ⟨e₁.proj_apply z ▸ C₁.proj_mem_targetSet (e₁ z),
      e₂.proj_apply z ▸ C₂.proj_mem_targetSet (e₂ z)⟩

private lemma smul_stratifiedLift {C : OrbifoldChart.{u, v} B dim}
    (ρ : C.IsotropyGroup →* (EuclideanSpace ℝ (Fin dim) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin dim)))
    (hρ : ∀ (g : C.IsotropyGroup) (x : C.chartSet), (g • x).1 = ρ g x.1)
    {ι : Type*} {L : AbstractSimplicialComplex ι} {f : L.Realization → B} {σ : Face L}
    {g : StandardSimplex σ.1 → C.chartSet}
    (hg_proj : ∀ x, C.proj (g x) = f (L.faceInclusion σ x))
    (hg_imm : TauCeti.IsSimplexImmersion 𝓘(ℝ, EuclideanSpace ℝ (Fin dim)) ∞ (fun x ↦ (g x).1))
    (hg_stab : ∀ x y : StandardSimplex σ.1, (∀ v ∈ σ.1, 0 < x.1 v) → (∀ v ∈ σ.1, 0 < y.1 v) →
      ∀ h : C.IsotropyGroup, h • g x = g x → h • g y = g y)
    (k : C.IsotropyGroup) :
    (∀ x, C.proj (k • g x) = f (L.faceInclusion σ x)) ∧
    TauCeti.IsSimplexImmersion 𝓘(ℝ, EuclideanSpace ℝ (Fin dim)) ∞ (fun x ↦ (k • g x).1) ∧
    (∀ x y : StandardSimplex σ.1, (∀ v ∈ σ.1, 0 < x.1 v) → (∀ v ∈ σ.1, 0 < y.1 v) →
      ∀ h : C.IsotropyGroup, h • (k • g x) = k • g x → h • (k • g y) = k • g y) := by
  refine ⟨fun x ↦ (C.proj_smul k (g x)).trans (hg_proj x), ?_, ?_⟩
  · have hfun : (fun x ↦ (k • g x).1) = (ρ k).toContinuousLinearEquiv ∘ (fun x ↦ (g x).1) :=
      funext fun x ↦ hρ k (g x)
    rw [hfun]
    refine hg_imm.comp (ρ k).toContinuousLinearEquiv.contDiff.contMDiff fun y ↦ ?_
    rw [mfderiv_eq_fderiv]
    have hfd : fderiv ℝ (⇑(ρ k).toContinuousLinearEquiv) y =
        (ρ k).toContinuousLinearEquiv.toContinuousLinearMap :=
      (ρ k).toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.fderiv
    rw [hfd]
    exact (ρ k).toContinuousLinearEquiv.injective
  · intro x y hx hy h hhx
    have h1 : (k⁻¹ * h * k) • g x = g x := by
      rw [mul_smul, mul_smul, hhx, inv_smul_smul]
    have h2 := hg_stab x y hx hy (k⁻¹ * h * k) h1
    rw [mul_smul, mul_smul] at h2
    simpa [smul_inv_smul] using congrArg (k • ·) h2

private lemma isConnected_standardSimplex {ι : Type*} {σ : Finset ι} (hσ : σ.Nonempty) :
    IsConnected (Set.univ : Set (StandardSimplex σ)) := by
  classical
  have : Nonempty (StandardSimplex σ) := ⟨stdSimplexVertex σ ⟨hσ.choose, hσ.choose_spec⟩⟩
  refine ⟨Set.univ_nonempty, ?_⟩
  rw [isPreconnected_iff_subset_of_disjoint_closed]
  intro U V hU hV hUV hdisj
  have hsub : ∀ a b : StandardSimplex σ, a ∈ U → b ∈ U := by
    intro a b haU
    let γ : unitInterval → StandardSimplex σ := StandardSimplex.lineMap a b
    have hγc : Continuous γ := continuous_stdSimplexLineMap a b
    have h0 : (0 : unitInterval) ∈ γ ⁻¹' U := by
      simpa [γ, StandardSimplex.lineMap_zero] using haU
    have hconn : IsPreconnected (Set.univ : Set unitInterval) := isPreconnected_univ
    have hsplit := (isPreconnected_iff_subset_of_disjoint_closed.1 hconn) (γ ⁻¹' U) (γ ⁻¹' V)
      (hU.preimage hγc) (hV.preimage hγc) (fun t _ ↦ hUV (Set.mem_univ (γ t)))
      (by
        ext t; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_univ, true_and,
          Set.mem_empty_iff_false, iff_false]
        intro ⟨h1, h2⟩
        exact Set.notMem_empty (γ t) (hdisj ▸ ⟨Set.mem_univ (γ t), h1, h2⟩))
    rcases hsplit with hU' | hV'
    · have h1 : (1 : unitInterval) ∈ γ ⁻¹' U := hU' (Set.mem_univ 1)
      simpa [γ, StandardSimplex.lineMap_one] using h1
    · exfalso
      have h0V : (0 : unitInterval) ∈ γ ⁻¹' V := hV' (Set.mem_univ 0)
      exact Set.notMem_empty (γ 0) (hdisj ▸ ⟨Set.mem_univ (γ 0), h0, h0V⟩)
  by_cases hUne : U.Nonempty
  · obtain ⟨a, ha⟩ := hUne
    exact Or.inl fun b _ ↦ hsub a b ha
  · rw [Set.not_nonempty_iff_eq_empty] at hUne
    exact Or.inr fun b hb ↦ (hUV hb).resolve_left (by simp [hUne])

private lemma range_subset_of_clopen_preimage {C_b C₁ : OrbifoldChart.{u, v} B dim}
    {e₁ : ChartTransition C_b C₁}
    (hclopen : IsClopen ((Subtype.val : C₁.proj ⁻¹' C_b.targetSet → C₁.chartSet) ⁻¹' Set.range e₁))
    {ι : Type*} {σ : Finset ι} (hσ : σ.Nonempty)
    {g : StandardSimplex σ → C₁.chartSet} (hgc : Continuous g)
    (hg_tgt : ∀ x, C₁.proj (g x) ∈ C_b.targetSet)
    {x₀ : StandardSimplex σ} (hx₀ : g x₀ ∈ Set.range e₁) :
    Set.range g ⊆ Set.range e₁ := by
  let g' : StandardSimplex σ → C₁.proj ⁻¹' C_b.targetSet := fun x ↦ ⟨g x, hg_tgt x⟩
  have hg'c : Continuous g' := hgc.subtype_mk _
  let S : Set (StandardSimplex σ) := g ⁻¹' Set.range e₁
  have hS_clopen : IsClopen S := hclopen.preimage hg'c
  have hconn := (isConnected_standardSimplex hσ).isPreconnected
  have hS_univ : S = Set.univ := by
    have hsplit := (isPreconnected_iff_subset_of_disjoint_closed.1 hconn) S Sᶜ
      hS_clopen.isClosed hS_clopen.isOpen.isClosed_compl (fun x _ ↦ em (x ∈ S))
      (by simp)
    rcases hsplit with h1 | h2
    · exact Set.eq_univ_of_forall fun x ↦ h1 (Set.mem_univ x)
    · exact absurd hx₀ (h2 (Set.mem_univ x₀))
  rintro _ ⟨x, rfl⟩
  have hxS : x ∈ S := hS_univ.symm ▸ Set.mem_univ x
  exact hxS

/-- **Overlap cover transfer** (single-simplex stratified lift transfer AND pair-of-simplices
star-immersion transfer): around every overlap point `b ∈ C₁.targetSet ∩ C₂.targetSet`, there is
an open neighborhood `U ⊆ C₁.targetSet ∩ C₂.targetSet` such that any simplex mapping into `U`
transfers stratified lifts from `C₁` to `C₂`, and any pair of simplices mapping into `U` transfers
the star-immersion right-derivative property from `C₁` to `C₂`. -/
theorem exists_overlap_cover_transfer {Index : Type*}
    (charts : Index → OrbifoldChart.{u, v} B dim)
    (faithfulSMul : ∀ i : Index, FaithfulSMul (charts i).IsotropyGroup (charts i).chartSet)
    (linearAction : ∀ i : Index, (charts i).IsotropyGroup →*
      (EuclideanSpace ℝ (Fin dim) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin dim)))
    (linearAction_apply : ∀ (i : Index) (g : (charts i).IsotropyGroup) (x : (charts i).chartSet),
      (g • x).1 = linearAction i g x.1)
    (compat : ∀ i j : Index, ∀ b ∈ (charts i).targetSet ∩ (charts j).targetSet,
      ∃ k : Index, b ∈ (charts k).targetSet ∧
        Nonempty (ChartTransition (charts k) (charts i)) ∧
        Nonempty (ChartTransition (charts k) (charts j)))
    {i₁ i₂ : Index} {C₁ C₂ : OrbifoldChart.{u, v} B dim}
    [FaithfulSMul C₁.IsotropyGroup C₁.chartSet] [FaithfulSMul C₂.IsotropyGroup C₂.chartSet]
    (ρ₁ : C₁.IsotropyGroup →* (EuclideanSpace ℝ (Fin dim) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin dim)))
    (hρ₁ : ∀ (g : C₁.IsotropyGroup) (x : C₁.chartSet), (g • x).1 = ρ₁ g x.1)
    (ρ₂ : C₂.IsotropyGroup →* (EuclideanSpace ℝ (Fin dim) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin dim)))
    (hρ₂ : ∀ (g : C₂.IsotropyGroup) (x : C₂.chartSet), (g • x).1 = ρ₂ g x.1)
    (t₁ : ChartTransition C₁ (charts i₁)) (t₂ : ChartTransition C₂ (charts i₂))
    {b : B} (hb : b ∈ C₁.targetSet ∩ C₂.targetSet) :
    ∃ U : Set B, IsOpen U ∧ b ∈ U ∧ U ⊆ C₁.targetSet ∩ C₂.targetSet ∧
      (∀ {ι : Type*} (L : AbstractSimplicialComplex ι) (f : L.Realization → B) (σ : Face L),
        f '' Set.range (L.faceInclusion σ) ⊆ U →
        (∃ g₁ : StandardSimplex σ.1 → C₁.chartSet,
          (∀ x, C₁.proj (g₁ x) = f (L.faceInclusion σ x)) ∧
          TauCeti.IsSimplexImmersion 𝓘(ℝ, EuclideanSpace ℝ (Fin dim)) ∞ (fun x ↦ (g₁ x).1) ∧
          ∀ x y : StandardSimplex σ.1, (∀ v ∈ σ.1, 0 < x.1 v) → (∀ v ∈ σ.1, 0 < y.1 v) →
            ∀ h : C₁.IsotropyGroup, h • g₁ x = g₁ x → h • g₁ y = g₁ y) →
        ∃ g₂ : StandardSimplex σ.1 → C₂.chartSet,
          (∀ x, C₂.proj (g₂ x) = f (L.faceInclusion σ x)) ∧
          TauCeti.IsSimplexImmersion 𝓘(ℝ, EuclideanSpace ℝ (Fin dim)) ∞ (fun x ↦ (g₂ x).1) ∧
          ∀ x y : StandardSimplex σ.1, (∀ v ∈ σ.1, 0 < x.1 v) → (∀ v ∈ σ.1, 0 < y.1 v) →
            ∀ h : C₂.IsotropyGroup, h • g₂ x = g₂ x ↔ h • g₂ y = g₂ y) ∧
      (∀ {ι : Type*} (L : AbstractSimplicialComplex ι) (f : L.Realization → B) (σ τ : Face L),
        f '' Set.range (L.faceInclusion σ) ⊆ U →
        f '' Set.range (L.faceInclusion τ) ⊆ U →
        (∀ (gσ : StandardSimplex σ.1 → C₁.chartSet) (gτ : StandardSimplex τ.1 → C₁.chartSet),
          (∀ x, C₁.proj (gσ x) = f (L.faceInclusion σ x)) →
          TauCeti.IsSimplexImmersion 𝓘(ℝ, EuclideanSpace ℝ (Fin dim)) ∞ (fun x ↦ (gσ x).1) →
          (∀ x y : StandardSimplex σ.1, (∀ v ∈ σ.1, 0 < x.1 v) → (∀ v ∈ σ.1, 0 < y.1 v) →
            ∀ h : C₁.IsotropyGroup, h • gσ x = gσ x → h • gσ y = gσ y) →
          (∀ x, C₁.proj (gτ x) = f (L.faceInclusion τ x)) →
          TauCeti.IsSimplexImmersion 𝓘(ℝ, EuclideanSpace ℝ (Fin dim)) ∞ (fun x ↦ (gτ x).1) →
          (∀ x y : StandardSimplex τ.1, (∀ v ∈ τ.1, 0 < x.1 v) → (∀ v ∈ τ.1, 0 < y.1 v) →
            ∀ h : C₁.IsotropyGroup, h • gτ x = gτ x → h • gτ y = gτ y) →
          ∀ (p x : StandardSimplex σ.1) (p' y : StandardSimplex τ.1)
            (u : EuclideanSpace ℝ (Fin dim)),
            (p : ι →₀ ℝ) = p' → gσ p = gτ p' →
            HasDerivWithinAt
              (Set.IccExtend zero_le_one (fun t ↦ (gσ (StandardSimplex.lineMap p x t)).1))
              u (Set.Icc 0 1) 0 →
            HasDerivWithinAt
              (Set.IccExtend zero_le_one (fun t ↦ (gτ (StandardSimplex.lineMap p' y t)).1))
              u (Set.Icc 0 1) 0 →
            (x : ι →₀ ℝ) = y ∧ gσ x = gτ y) →
        ∀ (gσ : StandardSimplex σ.1 → C₂.chartSet) (gτ : StandardSimplex τ.1 → C₂.chartSet),
          (∀ x, C₂.proj (gσ x) = f (L.faceInclusion σ x)) →
          TauCeti.IsSimplexImmersion 𝓘(ℝ, EuclideanSpace ℝ (Fin dim)) ∞ (fun x ↦ (gσ x).1) →
          (∀ x y : StandardSimplex σ.1, (∀ v ∈ σ.1, 0 < x.1 v) → (∀ v ∈ σ.1, 0 < y.1 v) →
            ∀ h : C₂.IsotropyGroup, h • gσ x = gσ x → h • gσ y = gσ y) →
          (∀ x, C₂.proj (gτ x) = f (L.faceInclusion τ x)) →
          TauCeti.IsSimplexImmersion 𝓘(ℝ, EuclideanSpace ℝ (Fin dim)) ∞ (fun x ↦ (gτ x).1) →
          (∀ x y : StandardSimplex τ.1, (∀ v ∈ τ.1, 0 < x.1 v) → (∀ v ∈ τ.1, 0 < y.1 v) →
            ∀ h : C₂.IsotropyGroup, h • gτ x = gτ x → h • gτ y = gτ y) →
          ∀ (p x : StandardSimplex σ.1) (p' y : StandardSimplex τ.1)
            (u : EuclideanSpace ℝ (Fin dim)),
            (p : ι →₀ ℝ) = p' → gσ p = gτ p' →
            HasDerivWithinAt
              (Set.IccExtend zero_le_one (fun t ↦ (gσ (StandardSimplex.lineMap p x t)).1))
              u (Set.Icc 0 1) 0 →
            HasDerivWithinAt
              (Set.IccExtend zero_le_one (fun t ↦ (gτ (StandardSimplex.lineMap p' y t)).1))
              u (Set.Icc 0 1) 0 →
            (x : ι →₀ ℝ) = y ∧ gσ x = gτ y) := by
  obtain ⟨Cb, e₁, e₂, hbCb, hCb_sub, hcl₁, hcl₂⟩ :=
    exists_overlap_ball_transitions charts faithfulSMul linearAction linearAction_apply compat
      ρ₁ hρ₁ ρ₂ hρ₂ t₁ t₂ hb
  refine ⟨Cb.targetSet, Cb.isOpen_targetSet, hbCb, hCb_sub, ?_, ?_⟩
  · intro ι L f σ hσU ⟨g₁, hg₁_proj, hg₁_imm, hg₁_stab⟩
    have hσne : σ.1.Nonempty := L.isRelLowerSet_faces.prop_of_mem σ.2
    let x₀ : StandardSimplex σ.1 := stdSimplexVertex σ.1 ⟨hσne.choose, hσne.choose_spec⟩
    have hx₀_tgt : C₁.proj (g₁ x₀) ∈ Cb.targetSet :=
      hg₁_proj x₀ ▸ hσU ⟨L.faceInclusion σ x₀, ⟨x₀, rfl⟩, rfl⟩
    obtain ⟨z₀, hz₀⟩ := Cb.range_proj.symm ▸ hx₀_tgt
    have hproj : C₁.proj (g₁ x₀) = C₁.proj (e₁ z₀) := by
      rw [e₁.proj_apply z₀, hz₀]
    have hq := C₁.quotientHomeomorph.injective (Subtype.ext hproj)
    obtain ⟨k', hk'⟩ := Quotient.exact' hq
    let k : C₁.IsotropyGroup := k'⁻¹
    have hk_mem : k • g₁ x₀ ∈ Set.range e₁ := ⟨z₀, by dsimp [k]; rw [← hk', inv_smul_smul]⟩
    have hgc : Continuous (fun x ↦ k • g₁ x) :=
      (continuous_const_smul k).comp (continuous_induced_rng.mpr hg₁_imm.continuous)
    have hsub : Set.range (fun x ↦ k • g₁ x) ⊆ Set.range e₁ :=
      range_subset_of_clopen_preimage hcl₁ hσne hgc
        (fun x ↦ (C₁.proj_smul k (g₁ x)).trans (hg₁_proj x) ▸ hσU ⟨_, ⟨x, rfl⟩, rfl⟩) hk_mem
    obtain ⟨hp', himm', hstab'⟩ := smul_stratifiedLift ρ₁ hρ₁ hg₁_proj hg₁_imm hg₁_stab k
    obtain ⟨g₂, -, hg₂_proj, hg₂_imm, hg₂_stab⟩ :=
      transfer_stratifiedLift_via_transition e₁ e₂ ρ₂ hρ₂ (fun x ↦ k • g₁ x)
        hp' himm' hstab' hsub
    exact ⟨g₂, hg₂_proj, hg₂_imm, hg₂_stab⟩
  · intro ι L f σ τ hσU hτU hC₁pair gσ gτ hσp hσi hσs hτp hτi hτs p x p' y u hpp' hgp hduσ hduτ
    have hσne : σ.1.Nonempty := L.isRelLowerSet_faces.prop_of_mem σ.2
    have hτne : τ.1.Nonempty := L.isRelLowerSet_faces.prop_of_mem τ.2
    have hp_tgt : C₂.proj (gσ p) ∈ Cb.targetSet :=
      hσp p ▸ hσU ⟨L.faceInclusion σ p, ⟨p, rfl⟩, rfl⟩
    obtain ⟨z₀, hz₀⟩ := Cb.range_proj.symm ▸ hp_tgt
    have hq := C₂.quotientHomeomorph.injective
      (Subtype.ext ((e₂.proj_apply z₀).trans hz₀).symm)
    obtain ⟨k', hk'⟩ := Quotient.exact' hq
    let k : C₂.IsotropyGroup := k'⁻¹
    have hk_p : k • gσ p = e₂ z₀ := by dsimp [k]; rw [← hk', inv_smul_smul]
    have hk_p' : k • gτ p' = e₂ z₀ := hgp ▸ hk_p
    have hσ_sub : Set.range (fun w ↦ k • gσ w) ⊆ Set.range e₂ :=
      range_subset_of_clopen_preimage hcl₂ hσne
        ((continuous_const_smul k).comp (continuous_induced_rng.mpr hσi.continuous))
        (fun w ↦ (C₂.proj_smul k (gσ w)).trans (hσp w) ▸ hσU ⟨_, ⟨w, rfl⟩, rfl⟩) ⟨z₀, hk_p.symm⟩
    have hτ_sub : Set.range (fun w ↦ k • gτ w) ⊆ Set.range e₂ :=
      range_subset_of_clopen_preimage hcl₂ hτne
        ((continuous_const_smul k).comp (continuous_induced_rng.mpr hτi.continuous))
        (fun w ↦ (C₂.proj_smul k (gτ w)).trans (hτp w) ▸ hτU ⟨_, ⟨w, rfl⟩, rfl⟩) ⟨z₀, hk_p'.symm⟩
    obtain ⟨hσp', hσi', hσs'⟩ := smul_stratifiedLift ρ₂ hρ₂ hσp hσi hσs k
    obtain ⟨hτp', hτi', hτs'⟩ := smul_stratifiedLift ρ₂ hρ₂ hτp hτi hτs k
    obtain ⟨gσ₁, hgσ₁_tr, hσ₁p, hσ₁i, hσ₁s⟩ :=
      transfer_stratifiedLift_via_transition e₂ e₁ ρ₁ hρ₁ (fun w ↦ k • gσ w)
        hσp' hσi' hσs' hσ_sub
    obtain ⟨gτ₁, hgτ₁_tr, hτ₁p, hτ₁i, hτ₁s⟩ :=
      transfer_stratifiedLift_via_transition e₂ e₁ ρ₁ hρ₁ (fun w ↦ k • gτ w)
        hτp' hτi' hτs' hτ_sub
    have hg₁_p : gσ₁ p = gτ₁ p' := Subtype.ext <| by
      rw [hgσ₁_tr p, hgτ₁_tr p', hgp]
    obtain ⟨L', hL'f, -⟩ := (transitionMap_contMDiffAt_and_hasFDerivAt e₂ e₁ z₀).2
    let u₁ : EuclideanSpace ℝ (Fin dim) := L' (ρ₂ k u)
    have hdu_k : ∀ {τ' : Face L} (g : StandardSimplex τ'.1 → C₂.chartSet)
        (q r : StandardSimplex τ'.1),
        HasDerivWithinAt (Set.IccExtend zero_le_one (fun t ↦ (g (StandardSimplex.lineMap q r t)).1))
          u (Set.Icc 0 1) 0 →
        HasDerivWithinAt
          (Set.IccExtend zero_le_one (fun t ↦ (k • g (StandardSimplex.lineMap q r t)).1))
          (ρ₂ k u) (Set.Icc 0 1) 0 := fun g q r hdu ↦ by
      have hfun : Set.IccExtend zero_le_one
            (fun t ↦ (k • g (StandardSimplex.lineMap q r t)).1) =
          (ρ₂ k).toContinuousLinearEquiv ∘
            Set.IccExtend zero_le_one (fun t ↦ (g (StandardSimplex.lineMap q r t)).1) := by
        ext t; simp [Set.IccExtend, hρ₂]
      rw [hfun]
      exact (ρ₂ k).toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt
        0 hdu
    have hdu_tr : ∀ {τ' : Face L} (g : StandardSimplex τ'.1 → C₂.chartSet)
        (g₁ : StandardSimplex τ'.1 → C₁.chartSet) (q r : StandardSimplex τ'.1),
        (∀ w, (g₁ w).1 = transitionMap e₂ e₁ (k • g w).1) →
        k • g q = e₂ z₀ →
        HasDerivWithinAt (Set.IccExtend zero_le_one (fun t ↦ (g (StandardSimplex.lineMap q r t)).1))
          u (Set.Icc 0 1) 0 →
        HasDerivWithinAt
          (Set.IccExtend zero_le_one (fun t ↦ (g₁ (StandardSimplex.lineMap q r t)).1))
          u₁ (Set.Icc 0 1) 0 := fun g g₁ q r htr hkq hdu ↦ by
      have hfun : Set.IccExtend zero_le_one (fun t ↦ (g₁ (StandardSimplex.lineMap q r t)).1) =
          transitionMap e₂ e₁ ∘
            Set.IccExtend zero_le_one (fun t ↦ (k • g (StandardSimplex.lineMap q r t)).1) := by
        ext t; simp [Set.IccExtend, htr]
      rw [hfun]
      have h0val : Set.IccExtend zero_le_one
          (fun t ↦ (k • g (StandardSimplex.lineMap q r t)).1) 0 = (e₂ z₀).1 := by
        rw [Set.IccExtend_of_mem zero_le_one _ (Set.left_mem_Icc.2 zero_le_one)]
        change (k • g (StandardSimplex.lineMap q r 0)).1 = (e₂ z₀).1
        rw [StandardSimplex.lineMap_zero, hkq]
      exact (h0val.symm ▸ hL'f).comp_hasDerivWithinAt 0 (hdu_k g q r hdu)
    have hduσ₁ := hdu_tr gσ gσ₁ p x hgσ₁_tr hk_p hduσ
    have hduτ₁ := hdu_tr gτ gτ₁ p' y hgτ₁_tr hk_p' hduτ
    obtain ⟨hxy, hg₁_xy⟩ := hC₁pair gσ₁ gτ₁ hσ₁p hσ₁i (fun a b ha hb h ↦ (hσ₁s a b ha hb h).1)
      hτ₁p hτ₁i (fun a b ha hb h ↦ (hτ₁s a b ha hb h).1) p x p' y u₁ hpp' hg₁_p hduσ₁ hduτ₁
    refine ⟨hxy, ?_⟩
    obtain ⟨zx, hzx⟩ := hσ_sub ⟨x, rfl⟩
    obtain ⟨zy, hzy⟩ := hτ_sub ⟨y, rfl⟩
    dsimp only at hzx hzy
    have he₁_eq : e₁ zx = e₁ zy := Subtype.ext <| by
      have h1 : (gσ₁ x).1 = (e₁ zx).1 := by rw [hgσ₁_tr x, ← hzx, transitionMap_apply]
      have h2 : (gτ₁ y).1 = (e₁ zy).1 := by rw [hgτ₁_tr y, ← hzy, transitionMap_apply]
      rw [← h1, ← h2, hg₁_xy]
    have hkz : k • gσ x = k • gτ y := hzx.symm.trans ((congrArg e₂ (e₁.injective he₁_eq)).trans hzy)
    exact MulAction.injective k hkz

end OverlapTransfer

/-! ### 4. Global Lift Star Immersion and Barycentric Subdivision Preservation -/

section LiftedAndBarycentric

variable {B : Type u} [TopologicalSpace B] {dim : ℕ}

/-- **Global lifted map is a `C^∞` star immersion**: if `L` has `HasStarImmersionLifts` and
`HasTopVertexIsotropy` over a linear orthogonal chart `C`, and `f : |L| → B` is injective, then
`liftedMap L C f : |liftedComplex L C f| → ℝ^dim` is a `C^∞` star immersion. -/
theorem isStarImmersion_liftedMap_of_hasStarImmersionLifts {ι : Type*}
    {L : AbstractSimplicialComplex ι} {C : OrbifoldChart.{u, v} B dim}
    (ρ : C.IsotropyGroup →* (EuclideanSpace ℝ (Fin dim) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin dim)))
    (hρ : ∀ (g : C.IsotropyGroup) (x : C.chartSet), (g • x).1 = ρ g x.1)
    {f : L.Realization → B}
    (hStar : HasStarImmersionLifts L C f) (hTop : HasTopVertexIsotropy L C f)
    (hf_inj : Function.Injective f) :
    TauCeti.IsStarImmersion ∞ (liftedMap L C f) := by
  classical
  have hface_strat : ∀ s_l : Face (liftedComplex L C f),
      (∀ x, C.proj (liftedFaceMap s_l x) = f (L.faceInclusion (liftedBaseFace s_l) x)) ∧
      TauCeti.IsSimplexImmersion 𝓘(ℝ, EuclideanSpace ℝ (Fin dim)) ∞
        (fun x ↦ (liftedFaceMap s_l x).1) ∧
      (∀ x y : StandardSimplex (liftedBaseFace s_l).1,
        (∀ v ∈ (liftedBaseFace s_l).1, 0 < x.1 v) →
        (∀ v ∈ (liftedBaseFace s_l).1, 0 < y.1 v) →
        ∀ h : C.IsotropyGroup, h • liftedFaceMap s_l x = liftedFaceMap s_l x →
          h • liftedFaceMap s_l y = liftedFaceMap s_l y) := by
    intro s_l
    obtain ⟨hg_proj, hg_cont, -⟩ := liftedFaceMap_spec s_l
    obtain ⟨g₀, hg₀_proj, hg₀_imm, hg₀_stab⟩ := hStar.1 (liftedBaseFace s_l)
    obtain ⟨k, hk⟩ := exists_smul_eq_lift ρ hρ (continuous_induced_rng.mpr hg₀_imm.continuous)
      hg_cont hg₀_proj hg_proj hg₀_stab
    rw [hk]
    exact smul_stratifiedLift ρ hρ hg₀_proj hg₀_imm (fun a b ha hb h ↦ (hg₀_stab a b ha hb h).1) k
  have hcoord_lineMap : ∀ (s_l : Face (liftedComplex L C f))
      (b x : StandardSimplex s_l.1) (t : unitInterval),
      liftedFaceCoord s_l (StandardSimplex.lineMap b x t) =
        StandardSimplex.lineMap (liftedFaceCoord s_l b) (liftedFaceCoord s_l x) t := by
    intro s_l b x t
    apply Subtype.ext
    change Finsupp.mapDomain (fun u : LiftedVertex L C f ↦ u.vertex)
        (StandardSimplex.lineMap b x t).1 = _
    rw [StandardSimplex.coe_lineMap, StandardSimplex.coe_lineMap,
      AffineMap.lineMap_apply_module, AffineMap.lineMap_apply_module,
      Finsupp.mapDomain_add, Finsupp.mapDomain_smul, Finsupp.mapDomain_smul]
    rfl
  rw [TauCeti.isStarImmersion_iff]
  constructor
  · intro s_l
    have hcomp : liftedMap L C f ∘ (liftedComplex L C f).faceInclusion s_l =
        (fun y ↦ (liftedFaceMap s_l y).1) ∘ liftedFaceCoord s_l :=
      funext fun x ↦
        congrArg Subtype.val (liftedMapChart_faceInclusion ρ hρ hStar.1 hTop s_l x)
    rw [hcomp]
    obtain ⟨-, himm, -⟩ := hface_strat s_l
    obtain ⟨hg_s, -, hs_leq⟩ := liftedFaceMap_spec s_l
    have hs_l_inj : Set.InjOn (fun u : LiftedVertex L C f ↦ u.vertex) (s_l.1 : Set _) := by
      intro u₁ hu₁ u₂ hu₂ heq
      obtain ⟨w₁, hw₁⟩ := mem_liftedFaceFinset.mp (hs_leq ▸ hu₁)
      obtain ⟨w₂, hw₂⟩ := mem_liftedFaceFinset.mp (hs_leq ▸ hu₂)
      have hw : w₁ = w₂ := Subtype.ext (by
        have h1 : u₁.vertex = w₁.1 := congrArg (fun z : LiftedVertex L C f ↦ z.vertex) hw₁
        have h2 : u₂.vertex = w₂.1 := congrArg (fun z : LiftedVertex L C f ↦ z.vertex) hw₂
        rw [← h1, ← h2]; exact heq)
      rw [hw₁, hw₂, hw]
    let A : (s_l.1 → ℝ) →ₗ[ℝ] ((liftedBaseFace s_l).1 → ℝ) :=
      Fintype.linearCombination ℝ fun (u : s_l.1) (v : (liftedBaseFace s_l).1) ↦
        if u.1.vertex = v.1 then (1 : ℝ) else 0
    refine himm.comp_linear A (fun x ↦ funext fun v ↦ ?_) (fun c _ hc ↦ ?_)
    · change (Finsupp.mapDomain (fun u : LiftedVertex L C f ↦ u.vertex) x.1) v.1 = _
      rw [mapDomain_apply_sum]
      simp only [A, Fintype.linearCombination_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        mul_ite, mul_one, mul_zero]
      rw [Finset.sum_coe_sort s_l.1 (fun u ↦ if u.vertex = v.1 then x.1 u else 0)]
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
      refine (Finset.sum_subset (Finset.filter_subset_filter _ (StandardSimplex.support_subset x))
        fun u hu1 hu2 ↦ ?_)
      rw [Finset.mem_filter] at hu1 hu2
      exact Finsupp.notMem_support_iff.mp fun hs ↦ hu2 ⟨hs, hu1.2⟩
    · funext u
      have hv_mem : u.1.vertex ∈ (liftedBaseFace s_l).1 :=
        liftedBaseFace_eq_image s_l ▸ Finset.mem_image_of_mem _ u.2
      have hcv := congrFun hc ⟨u.1.vertex, hv_mem⟩
      simp only [A, Fintype.linearCombination_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Pi.zero_apply] at hcv
      rw [Finset.sum_eq_single u] at hcv
      · simpa using hcv
      · intro w _ hne
        have hneq : w.1.vertex ≠ u.1.vertex := fun h ↦ hne (Subtype.ext (hs_l_inj w.2 u.2 h))
        simp [hneq]
      · intro hnot; exact absurd (Finset.mem_univ u) hnot
  · intro s_l t_l b x b' y u hbb' hdu_s hdu_t
    let b₁ := liftedFaceCoord s_l b
    let x₁ := liftedFaceCoord s_l x
    let b'₁ := liftedFaceCoord t_l b'
    let y₁ := liftedFaceCoord t_l y
    have hb₁_eq : (b₁ : ι →₀ ℝ) = b'₁ := by
      change Finsupp.mapDomain _ b.1 = Finsupp.mapDomain _ b'.1; rw [hbb']
    have hgb_eq : liftedFaceMap s_l b₁ = liftedFaceMap t_l b'₁ := by
      rw [← liftedMapChart_faceInclusion ρ hρ hStar.1 hTop s_l b,
        ← liftedMapChart_faceInclusion ρ hρ hStar.1 hTop t_l b']
      congr 1; exact Subtype.ext (by rw [faceInclusion_val, faceInclusion_val, hbb'])
    have hdu_s' : HasDerivWithinAt
        (Set.IccExtend zero_le_one (fun t ↦ (liftedFaceMap s_l
          (StandardSimplex.lineMap b₁ x₁ t)).1)) u (Set.Icc 0 1) 0 := by
      have hfun : Set.IccExtend zero_le_one
            (fun t ↦ (liftedFaceMap s_l (StandardSimplex.lineMap b₁ x₁ t)).1) =
          Set.IccExtend zero_le_one
            (liftedMap L C f ∘ (liftedComplex L C f).faceInclusion s_l ∘
              StandardSimplex.lineMap b x) := by
        ext t; simp only [Set.IccExtend, Function.comp_apply]
        rw [liftedMap_eq_val, liftedMapChart_faceInclusion ρ hρ hStar.1 hTop s_l, hcoord_lineMap]
      rwa [hfun]
    have hdu_t' : HasDerivWithinAt
        (Set.IccExtend zero_le_one (fun t ↦ (liftedFaceMap t_l
          (StandardSimplex.lineMap b'₁ y₁ t)).1)) u (Set.Icc 0 1) 0 := by
      have hfun : Set.IccExtend zero_le_one
            (fun t ↦ (liftedFaceMap t_l (StandardSimplex.lineMap b'₁ y₁ t)).1) =
          Set.IccExtend zero_le_one
            (liftedMap L C f ∘ (liftedComplex L C f).faceInclusion t_l ∘
              StandardSimplex.lineMap b' y) := by
        ext t; simp only [Set.IccExtend, Function.comp_apply]
        rw [liftedMap_eq_val, liftedMapChart_faceInclusion ρ hρ hStar.1 hTop t_l, hcoord_lineMap]
      rwa [hfun]
    obtain ⟨hs_p, hs_i, hs_s⟩ := hface_strat s_l
    obtain ⟨ht_p, ht_i, ht_s⟩ := hface_strat t_l
    obtain ⟨-, hgxy⟩ := hStar.2 (liftedBaseFace s_l) (liftedBaseFace t_l)
      (liftedFaceMap s_l) (liftedFaceMap t_l) hs_p hs_i hs_s ht_p ht_i ht_s
      b₁ x₁ b'₁ y₁ u hb₁_eq hgb_eq hdu_s' hdu_t'
    have hmap_eq : liftedMap L C f ((liftedComplex L C f).faceInclusion s_l x) =
        liftedMap L C f ((liftedComplex L C f).faceInclusion t_l y) := by
      rw [liftedMap_eq_val, liftedMap_eq_val,
        liftedMapChart_faceInclusion ρ hρ hStar.1 hTop s_l x,
        liftedMapChart_faceInclusion ρ hρ hStar.1 hTop t_l y, hgxy]
    have hfi_eq := liftedMap_injective ρ hρ hStar.1 hf_inj hmap_eq
    simpa [faceInclusion_val] using congrArg Subtype.val hfi_eq

/-- Barycentric subdivision preserves `HasStarImmersionLifts`. -/
theorem hasStarImmersionLifts_barycentricSubdivision {ι : Type*}
    {L : AbstractSimplicialComplex ι} {C : OrbifoldChart.{u, v} B dim}
    (ρ : C.IsotropyGroup →* (EuclideanSpace ℝ (Fin dim) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin dim)))
    (hρ : ∀ (g : C.IsotropyGroup) (x : C.chartSet), (g • x).1 = ρ g x.1)
    {f : L.Realization → B} (hStar : HasStarImmersionLifts L C f) :
    let L' := TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
      L.toPreAbstractSimplicialComplex
    HasStarImmersionLifts L' C (f ∘ L.barycentricSubdivisionRealizationMap) := by
  classical
  intro L'
  refine ⟨(hasStratifiedLifts_and_topVertex_barycentricSubdivision ρ hρ hStar.1).1, ?_⟩
  intro ρ₁ ρ₂ g₁ g₂ h1p h1i h1s h2p h2i h2s b x b' y u hbb' hgb hdu₁ hdu₂
  have hρ₁ := TauCeti.PreAbstractSimplicialComplex.mem_barycentricSubdivision_iff.mp ρ₁.2
  have hρ₂ := TauCeti.PreAbstractSimplicialComplex.mem_barycentricSubdivision_iff.mp ρ₂.2
  obtain ⟨σ, hσmem, hσmax⟩ := hρ₁.2.exists_isGreatest ρ₁.1.finite_toSet hρ₁.1
  obtain ⟨τ, hτmem, hτmax⟩ := hρ₂.2.exists_isGreatest ρ₂.1.finite_toSet hρ₂.1
  let m₁ := L.barycentricSubdivisionFaceMap σ hσmax
  let m₂ := L.barycentricSubdivisionFaceMap τ hτmax
  obtain ⟨G₁₀, hG₁₀p, hG₁₀i, hG₁₀s⟩ := hStar.1 σ
  obtain ⟨G₂₀, hG₂₀p, hG₂₀i, hG₂₀s⟩ := hStar.1 τ
  have hm₁_proj : ∀ w, C.proj (G₁₀ (m₁ w)) =
      (f ∘ L.barycentricSubdivisionRealizationMap) (L'.faceInclusion ρ₁ w) := fun w ↦ by
    rw [hG₁₀p, Function.comp_apply]
    exact congrArg f
      (congrFun (L.barycentricSubdivisionRealizationMap_comp_faceInclusion ρ₁ σ hσmax) w).symm
  have hm₂_proj : ∀ w, C.proj (G₂₀ (m₂ w)) =
      (f ∘ L.barycentricSubdivisionRealizationMap) (L'.faceInclusion ρ₂ w) := fun w ↦ by
    rw [hG₂₀p, Function.comp_apply]
    exact congrArg f
      (congrFun (L.barycentricSubdivisionRealizationMap_comp_faceInclusion ρ₂ τ hτmax) w).symm
  have hm₁_int : ∀ w : StandardSimplex ρ₁.1, (∀ c ∈ ρ₁.1, 0 < w.1 c) →
      ∀ v ∈ σ.1, 0 < (m₁ w).1 v := by
    intro w hw v hv
    rw [L.barycentricSubdivisionFaceMap_apply σ hσmax w v]
    have hterm : 0 < w.1 σ * L.faceBarycenter σ v := by
      rw [faceBarycenter_apply, ite_eq_left hv]
      exact mul_pos (hw σ hσmem)
        (inv_pos.mpr (Nat.cast_pos.mpr (L.isRelLowerSet_faces.prop_of_mem σ.2).card_pos))
    exact lt_of_lt_of_le hterm (Finset.single_le_sum (f := fun c ↦ w.1 c * L.faceBarycenter c v)
      (fun c _ ↦ mul_nonneg (w.nonneg c) (by rw [faceBarycenter_apply]; split_ifs <;> positivity))
      hσmem)
  have hm₂_int : ∀ w : StandardSimplex ρ₂.1, (∀ c ∈ ρ₂.1, 0 < w.1 c) →
      ∀ v ∈ τ.1, 0 < (m₂ w).1 v := by
    intro w hw v hv
    rw [L.barycentricSubdivisionFaceMap_apply τ hτmax w v]
    have hterm : 0 < w.1 τ * L.faceBarycenter τ v := by
      rw [faceBarycenter_apply, ite_eq_left hv]
      exact mul_pos (hw τ hτmem)
        (inv_pos.mpr (Nat.cast_pos.mpr (L.isRelLowerSet_faces.prop_of_mem τ.2).card_pos))
    exact lt_of_lt_of_le hterm (Finset.single_le_sum (f := fun c ↦ w.1 c * L.faceBarycenter c v)
      (fun c _ ↦ mul_nonneg (w.nonneg c) (by rw [faceBarycenter_apply]; split_ifs <;> positivity))
      hτmem)
  obtain ⟨k₁, hk₁⟩ := exists_smul_eq_lift ρ hρ
    ((continuous_induced_rng.mpr hG₁₀i.continuous).comp
      (L.continuous_barycentricSubdivisionFaceMap σ hσmax))
    (continuous_induced_rng.mpr h1i.continuous) hm₁_proj h1p
    (fun a c ha hc ↦ hG₁₀s (m₁ a) (m₁ c) (hm₁_int a ha) (hm₁_int c hc))
  obtain ⟨k₂, hk₂⟩ := exists_smul_eq_lift ρ hρ
    ((continuous_induced_rng.mpr hG₂₀i.continuous).comp
      (L.continuous_barycentricSubdivisionFaceMap τ hτmax))
    (continuous_induced_rng.mpr h2i.continuous) hm₂_proj h2p
    (fun a c ha hc ↦ hG₂₀s (m₂ a) (m₂ c) (hm₂_int a ha) (hm₂_int c hc))
  let G₁ : StandardSimplex σ.1 → C.chartSet := fun w ↦ k₁ • G₁₀ w
  let G₂ : StandardSimplex τ.1 → C.chartSet := fun w ↦ k₂ • G₂₀ w
  have hg₁_eq : ∀ w, g₁ w = G₁ (m₁ w) := fun w ↦ congrFun hk₁ w
  have hg₂_eq : ∀ w, g₂ w = G₂ (m₂ w) := fun w ↦ congrFun hk₂ w
  obtain ⟨hG₁p, hG₁i, hG₁s⟩ :=
    smul_stratifiedLift ρ hρ hG₁₀p hG₁₀i (fun a c ha hc h ↦ (hG₁₀s a c ha hc h).1) k₁
  obtain ⟨hG₂p, hG₂i, hG₂s⟩ :=
    smul_stratifiedLift ρ hρ hG₂₀p hG₂₀i (fun a c ha hc h ↦ (hG₂₀s a c ha hc h).1) k₂
  have hm₁_line : ∀ t : unitInterval,
      m₁ (StandardSimplex.lineMap b x t) = StandardSimplex.lineMap (m₁ b) (m₁ x) t := by
    intro t; apply Subtype.ext; ext v
    simp only [m₁, L.barycentricSubdivisionFaceMap_apply σ hσmax, StandardSimplex.coe_lineMap,
      AffineMap.lineMap_apply_module, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun c _ ↦ by ring
  have hm₂_line : ∀ t : unitInterval,
      m₂ (StandardSimplex.lineMap b' y t) = StandardSimplex.lineMap (m₂ b') (m₂ y) t := by
    intro t; apply Subtype.ext; ext v
    simp only [m₂, L.barycentricSubdivisionFaceMap_apply τ hτmax, StandardSimplex.coe_lineMap,
      AffineMap.lineMap_apply_module, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun c _ ↦ by ring
  have hmb_eq : (m₁ b : ι →₀ ℝ) = m₂ b' := by
    have h1 := congrArg Subtype.val
      (congrFun (L.barycentricSubdivisionRealizationMap_comp_faceInclusion ρ₁ σ hσmax) b)
    have h2 := congrArg Subtype.val
      (congrFun (L.barycentricSubdivisionRealizationMap_comp_faceInclusion ρ₂ τ hτmax) b')
    simp only [Function.comp_apply, faceInclusion_val] at h1 h2
    have hfi : L'.faceInclusion ρ₁ b = L'.faceInclusion ρ₂ b' :=
      Subtype.ext (by rw [faceInclusion_val, faceInclusion_val, hbb'])
    rw [← h1, ← h2, hfi]
  have hGb_eq : G₁ (m₁ b) = G₂ (m₂ b') := by rw [← hg₁_eq b, ← hg₂_eq b', hgb]
  have hdu₁' : HasDerivWithinAt
      (Set.IccExtend zero_le_one (fun t ↦ (G₁ (StandardSimplex.lineMap (m₁ b) (m₁ x) t)).1))
      u (Set.Icc 0 1) 0 := by
    have hfun : Set.IccExtend zero_le_one
          (fun t ↦ (G₁ (StandardSimplex.lineMap (m₁ b) (m₁ x) t)).1) =
        Set.IccExtend zero_le_one (fun t ↦ (g₁ (StandardSimplex.lineMap b x t)).1) := by
      funext t; simp only [Set.IccExtend, Function.comp_apply]; rw [← hm₁_line, ← hg₁_eq]
    rwa [hfun]
  have hdu₂' : HasDerivWithinAt
      (Set.IccExtend zero_le_one (fun t ↦ (G₂ (StandardSimplex.lineMap (m₂ b') (m₂ y) t)).1))
      u (Set.Icc 0 1) 0 := by
    have hfun : Set.IccExtend zero_le_one
          (fun t ↦ (G₂ (StandardSimplex.lineMap (m₂ b') (m₂ y) t)).1) =
        Set.IccExtend zero_le_one (fun t ↦ (g₂ (StandardSimplex.lineMap b' y t)).1) := by
      funext t; simp only [Set.IccExtend, Function.comp_apply]; rw [← hm₂_line, ← hg₂_eq]
    rwa [hfun]
  obtain ⟨hmxy, hGxy⟩ := hStar.2 σ τ G₁ G₂ hG₁p hG₁i hG₁s hG₂p hG₂i hG₂s
    (m₁ b) (m₁ x) (m₂ b') (m₂ y) u hmb_eq hGb_eq hdu₁' hdu₂'
  refine ⟨?_, by rw [hg₁_eq x, hg₂_eq y, hGxy]⟩
  have hreal_eq : L.barycentricSubdivisionRealizationMap (L'.faceInclusion ρ₁ x) =
      L.barycentricSubdivisionRealizationMap (L'.faceInclusion ρ₂ y) := by
    have h1 := congrFun (L.barycentricSubdivisionRealizationMap_comp_faceInclusion ρ₁ σ hσmax) x
    have h2 := congrFun (L.barycentricSubdivisionRealizationMap_comp_faceInclusion ρ₂ τ hτmax) y
    simp only [Function.comp_apply] at h1 h2
    rw [h1, h2]
    exact Subtype.ext (by rw [faceInclusion_val, faceInclusion_val, hmxy])
  have hfi_eq := L.barycentricSubdivisionRealizationMap_injective hreal_eq
  simpa [faceInclusion_val] using congrArg Subtype.val hfi_eq

end LiftedAndBarycentric

/-! ### 5. Iterated Barycentric Subdivision and Lebesgue Mesh Shrink -/

section IteratedBarycentric

/-- The `m`-th iterated barycentric subdivision packaged as a dependent pair `(V_m, K_m)`. -/
@[expose] noncomputable def iterBaryPair {V : Type u} (K : AbstractSimplicialComplex V) :
    ℕ → Σ W : Type u, AbstractSimplicialComplex W
  | 0 => ⟨V, K⟩
  | m + 1 =>
    let p := iterBaryPair K m
    ⟨TauCeti.SetLike.Face p.2.toPreAbstractSimplicialComplex,
      TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
        p.2.toPreAbstractSimplicialComplex⟩

/-- The vertex type of the `m`-th iterated barycentric subdivision of `K`. -/
abbrev iterBaryVertex {V : Type u} (K : AbstractSimplicialComplex V) (m : ℕ) : Type u :=
  (iterBaryPair K m).1

/-- The `m`-th iterated barycentric subdivision of `K`. -/
noncomputable abbrev iterBaryComplex {V : Type u} (K : AbstractSimplicialComplex V)
    (m : ℕ) : AbstractSimplicialComplex (iterBaryVertex K m) :=
  (iterBaryPair K m).2

/-- The canonical homeomorphism `|iterBaryComplex K m| ≃ₜ |K|`. -/
noncomputable def iterBaryHomeomorph {V : Type u} (K : AbstractSimplicialComplex V) :
    (m : ℕ) → (iterBaryComplex K m).Realization ≃ₜ K.Realization
  | 0 => Homeomorph.refl _
  | m + 1 =>
    (AbstractSimplicialComplex.barycentricSubdivisionRealizationHomeomorph
      (iterBaryComplex K m)).trans (iterBaryHomeomorph K m)

/-- Unfolding lemma for `iterBaryHomeomorph` at step `m + 1`. -/
theorem iterBaryHomeomorph_succ {V : Type u} (K : AbstractSimplicialComplex V) (m : ℕ)
    (x : (iterBaryComplex K (m + 1)).Realization) :
    iterBaryHomeomorph K (m + 1) x =
      iterBaryHomeomorph K m ((iterBaryComplex K m).barycentricSubdivisionRealizationMap x) :=
  congrArg (iterBaryHomeomorph K m)
    (barycentricSubdivisionRealizationHomeomorph_apply (iterBaryComplex K m) x)

/-- The vertex type `iterBaryVertex K m` is finite when `V` is finite. -/
theorem iterBaryVertex_finite {V : Type u} [Finite V] (K : AbstractSimplicialComplex V) :
    ∀ m : ℕ, Finite (iterBaryVertex K m)
  | 0 => by change Finite V; infer_instance
  | m + 1 => by
    have : Finite (iterBaryVertex K m) := iterBaryVertex_finite K m
    change Finite (Face (iterBaryComplex K m).toPreAbstractSimplicialComplex)
    infer_instance

/-- Iterated barycentric subdivision preserves face cardinality bounds. -/
theorem iterBaryComplex_card_le {V : Type u} (K : AbstractSimplicialComplex V) {D : ℕ}
    (hD : ∀ σ ∈ K, σ.card ≤ D) :
    ∀ (m : ℕ) (σ : Finset (iterBaryVertex K m)), σ ∈ iterBaryComplex K m → σ.card ≤ D
  | 0, _, hσ => hD _ hσ
  | m + 1, _, hσ =>
    TauCeti.PreAbstractSimplicialComplex.card_le_of_mem_barycentricSubdivision
      (iterBaryComplex_card_le K hD m) hσ

/-- Iterated barycentric subdivision preserves `HasStratifiedLifts`, and yields
`HasTopVertexIsotropy` after at least one step (`m ≥ 1`). -/
theorem iterBary_hasStratifiedLifts {B : Type*} [TopologicalSpace B] {dim : ℕ} {V : Type u}
    (K : AbstractSimplicialComplex V) {C : OrbifoldChart B dim}
    (ρ : C.IsotropyGroup →* (EuclideanSpace ℝ (Fin dim) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin dim)))
    (hρ : ∀ (g : C.IsotropyGroup) (x : C.chartSet), (g • x).1 = ρ g x.1)
    {f : K.Realization → B} (hStrat : HasStratifiedLifts K C f) :
    ∀ m : ℕ, HasStratifiedLifts (iterBaryComplex K m) C (f ∘ iterBaryHomeomorph K m) ∧
      (1 ≤ m → HasTopVertexIsotropy (iterBaryComplex K m) C (f ∘ iterBaryHomeomorph K m))
  | 0 => ⟨hStrat, fun h ↦ by omega⟩
  | m + 1 => by
    have ih := (iterBary_hasStratifiedLifts K ρ hρ hStrat m).1
    have hstep := hasStratifiedLifts_and_topVertex_barycentricSubdivision ρ hρ ih
    have heq : (f ∘ iterBaryHomeomorph K (m + 1)) =
        (f ∘ iterBaryHomeomorph K m) ∘ (iterBaryComplex K m).barycentricSubdivisionRealizationMap :=
      funext fun x ↦ congrArg f (iterBaryHomeomorph_succ K m x)
    rw [heq]
    exact ⟨hstep.1, fun _ ↦ hstep.2⟩

/-- Iterated barycentric subdivision preserves `HasStarImmersionLifts`. -/
theorem iterBary_hasStarImmersionLifts {B : Type u} [TopologicalSpace B] {dim : ℕ} {V : Type u}
    (K : AbstractSimplicialComplex V) {C : OrbifoldChart.{u, v} B dim}
    (ρ : C.IsotropyGroup →* (EuclideanSpace ℝ (Fin dim) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin dim)))
    (hρ : ∀ (g : C.IsotropyGroup) (x : C.chartSet), (g • x).1 = ρ g x.1)
    {f : K.Realization → B} (hStar : HasStarImmersionLifts K C f) :
    ∀ m : ℕ, HasStarImmersionLifts (iterBaryComplex K m) C (f ∘ iterBaryHomeomorph K m)
  | 0 => hStar
  | m + 1 => by
    have ih := iterBary_hasStarImmersionLifts K ρ hρ hStar m
    have heq : (f ∘ iterBaryHomeomorph K (m + 1)) =
        (f ∘ iterBaryHomeomorph K m) ∘ (iterBaryComplex K m).barycentricSubdivisionRealizationMap :=
      funext fun x ↦ congrArg f (iterBaryHomeomorph_succ K m x)
    rw [heq]
    exact hasStarImmersionLifts_barycentricSubdivision ρ hρ ih

/-- Iterated barycentric subdivision preserves injective `C^n` star immersions (`1 ≤ n`). -/
theorem iterBary_isStarImmersion {V : Type u} [Finite V] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : AbstractSimplicialComplex V) {n : WithTop ℕ∞} {f : K.Realization → E}
    (hf_star : TauCeti.IsStarImmersion n f) (hn : 1 ≤ n) (hf_inj : Function.Injective f) :
    ∀ m : ℕ, TauCeti.IsStarImmersion n (f ∘ iterBaryHomeomorph K m)
  | 0 => hf_star
  | m + 1 => by
    have : Finite (iterBaryVertex K m) := iterBaryVertex_finite K m
    have ih := iterBary_isStarImmersion K hf_star hn hf_inj m
    have heq : (f ∘ iterBaryHomeomorph K (m + 1)) =
        (f ∘ iterBaryHomeomorph K m) ∘ (iterBaryComplex K m).barycentricSubdivisionRealizationMap :=
      funext fun x ↦ congrArg f (iterBaryHomeomorph_succ K m x)
    rw [heq]
    exact isStarImmersion_comp_barycentricSubdivision ih hn
      (hf_inj.comp (iterBaryHomeomorph K m).injective)

private noncomputable def iterBaryLinear {V : Type u} (K : AbstractSimplicialComplex V) :
    (m : ℕ) → (iterBaryVertex K m →₀ ℝ) →ₗ[ℝ] (V →₀ ℝ)
  | 0 => LinearMap.id
  | m + 1 =>
    (iterBaryLinear K m).comp
      (AbstractSimplicialComplex.barycentricSubdivisionLinearMap (iterBaryComplex K m))

private theorem iterBaryHomeomorph_val {V : Type u} (K : AbstractSimplicialComplex V) :
    ∀ (m : ℕ) (x : (iterBaryComplex K m).Realization),
      (iterBaryHomeomorph K m x).1 = iterBaryLinear K m x.1
  | 0, _ => rfl
  | m + 1, x => by
    rw [iterBaryHomeomorph_succ K m x, iterBaryHomeomorph_val K m]
    exact congrArg (iterBaryLinear K m)
      (barycentricSubdivisionRealizationMap_val (iterBaryComplex K m) x)

private noncomputable def iterBaryEucl {V : Type u} (K : AbstractSimplicialComplex V) (m : ℕ)
    (u : iterBaryVertex K m) : EuclideanSpace ℝ V :=
  WithLp.toLp 2 (fun v ↦ (iterBaryLinear K m (Finsupp.single u 1)) v)

private theorem iterBaryHomeomorph_eucl_sum {V : Type u} [Fintype V] [DecidableEq V]
    (K : AbstractSimplicialComplex V) (m : ℕ) (x : (iterBaryComplex K m).Realization) :
    (K.realizationHomeomorphEuclidean (iterBaryHomeomorph K m x) : EuclideanSpace ℝ V) =
      ∑ u ∈ x.1.support, x.1 u • iterBaryEucl K m u := by
  ext v
  rw [AbstractSimplicialComplex.realizationHomeomorphEuclidean_apply, iterBaryHomeomorph_val]
  have hx : x.1 = ∑ u ∈ x.1.support, x.1 u • Finsupp.single u (1 : ℝ) := by
    conv_lhs => rw [← Finsupp.sum_single x.1]
    simp only [Finsupp.sum]
    exact Finset.sum_congr rfl fun u _ ↦ by simp [Finsupp.smul_single]
  conv_lhs => rw [hx, map_sum]
  rw [Finset.sum_apply']
  have hcoe : (∑ u ∈ x.1.support, x.1 u • iterBaryEucl K m u) v =
      ∑ u ∈ x.1.support, x.1 u * (iterBaryLinear K m (Finsupp.single u 1)) v := by
    change (WithLp.ofLp (∑ u ∈ x.1.support, x.1 u • iterBaryEucl K m u)) v = _
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun u _ ↦ rfl
  rw [hcoe]
  exact Finset.sum_congr rfl fun u _ ↦ by rw [map_smul, Finsupp.smul_apply, smul_eq_mul]

private theorem iterBaryEucl_succ {V : Type u} (K : AbstractSimplicialComplex V) (m : ℕ)
    (σ : Face (iterBaryComplex K m).toPreAbstractSimplicialComplex) :
    iterBaryEucl K (m + 1) σ = (σ.1.card : ℝ)⁻¹ • ∑ u ∈ σ.1, iterBaryEucl K m u := by
  classical
  ext v
  have hL : iterBaryLinear K (m + 1) (Finsupp.single (σ : iterBaryVertex K (m + 1)) 1) =
      iterBaryLinear K m (AbstractSimplicialComplex.faceBarycenter (iterBaryComplex K m) σ) := by
    change (iterBaryLinear K m)
        (AbstractSimplicialComplex.barycentricSubdivisionLinearMap (iterBaryComplex K m)
          (Finsupp.single σ 1)) = _
    rw [AbstractSimplicialComplex.barycentricSubdivisionLinearMap_single]
  have hbar : AbstractSimplicialComplex.faceBarycenter (iterBaryComplex K m) σ =
      (σ.1.card : ℝ)⁻¹ • ∑ u ∈ σ.1, Finsupp.single u (1 : ℝ) := by
    ext w
    rw [AbstractSimplicialComplex.faceBarycenter_apply, Finsupp.smul_apply,
      Finset.sum_apply', smul_eq_mul]
    simp only [Finsupp.single_apply, Finset.sum_ite_eq', mul_ite, mul_one, mul_zero]
  have hval : (iterBaryEucl K (m + 1) σ) v =
      (iterBaryLinear K m ((σ.1.card : ℝ)⁻¹ • ∑ u ∈ σ.1, Finsupp.single u (1 : ℝ))) v := by
    change (iterBaryLinear K (m + 1) (Finsupp.single (σ : iterBaryVertex K (m + 1)) 1)) v = _
    rw [hL, hbar]
  rw [hval, map_smul, map_sum, Finsupp.smul_apply, Finset.sum_apply', smul_eq_mul]
  change _ = (WithLp.ofLp ((σ.1.card : ℝ)⁻¹ • ∑ u ∈ σ.1, iterBaryEucl K m u)) v
  rw [PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply, smul_eq_mul]
  rfl

private lemma norm_barycenter_sub_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {W : Type*} (pos : W → E) {σ₁ σ₂ : Finset W}
    (h1ne : σ₁.Nonempty) (hsub : σ₁ ⊆ σ₂) {k : ℕ} (hk : σ₂.card ≤ k + 1)
    {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ u ∈ σ₂, ∀ w ∈ σ₂, ‖pos u - pos w‖ ≤ M) :
    ‖(σ₁.card : ℝ)⁻¹ • ∑ u ∈ σ₁, pos u - (σ₂.card : ℝ)⁻¹ • ∑ w ∈ σ₂, pos w‖ ≤
      ((k : ℝ) / (k + 1)) * M := by
  classical
  have h1pos : (0 : ℝ) < σ₁.card := Nat.cast_pos.mpr h1ne.card_pos
  have h2pos : (0 : ℝ) < σ₂.card := Nat.cast_pos.mpr (h1ne.mono hsub).card_pos
  set a : E := (σ₁.card : ℝ)⁻¹ • ∑ u ∈ σ₁, pos u
  set b : E := (σ₂.card : ℝ)⁻¹ • ∑ w ∈ σ₂, pos w
  have ha_sum : (σ₁.card : ℝ) • a = ∑ u ∈ σ₁, pos u := by
    rw [smul_smul, mul_inv_cancel₀ h1pos.ne', one_smul]
  have hb_sum : (σ₂.card : ℝ) • b = ∑ w ∈ σ₂, pos w := by
    rw [smul_smul, mul_inv_cancel₀ h2pos.ne', one_smul]
  have hdiff : (σ₂.card : ℝ) • (a - b) = ∑ w ∈ σ₂ \ σ₁, (a - pos w) := by
    rw [smul_sub, hb_sum, show (σ₂.card : ℝ) • a = ∑ _ ∈ σ₂, a by
        rw [Finset.sum_const, Nat.cast_smul_eq_nsmul],
      ← Finset.sum_sub_distrib, ← Finset.sum_sdiff hsub (f := fun w ↦ a - pos w)]
    have hzero : ∑ w ∈ σ₁, (a - pos w) = 0 := by
      rw [Finset.sum_sub_distrib, ← show (σ₁.card : ℝ) • a = ∑ _ ∈ σ₁, a by
        rw [Finset.sum_const, Nat.cast_smul_eq_nsmul], ha_sum, sub_self]
    rw [hzero, add_zero]
  have hterm : ∀ w ∈ σ₂ \ σ₁, ‖a - pos w‖ ≤ M := fun w hw ↦ by
    have hw2 := (Finset.mem_sdiff.mp hw).1
    have hwa : (σ₁.card : ℝ) • (a - pos w) = ∑ u ∈ σ₁, (pos u - pos w) := by
      rw [smul_sub, ha_sum, show (σ₁.card : ℝ) • pos w = ∑ _ ∈ σ₁, pos w by
        rw [Finset.sum_const, Nat.cast_smul_eq_nsmul], ← Finset.sum_sub_distrib]
    have hnorm := calc
      (σ₁.card : ℝ) * ‖a - pos w‖ = ‖(σ₁.card : ℝ) • (a - pos w)‖ := by
          rw [norm_smul, Real.norm_of_nonneg h1pos.le]
      _ = ‖∑ u ∈ σ₁, (pos u - pos w)‖ := by rw [hwa]
      _ ≤ ∑ u ∈ σ₁, ‖pos u - pos w‖ := norm_sum_le _ _
      _ ≤ ∑ _ ∈ σ₁, M := Finset.sum_le_sum fun u hu ↦ hM u (hsub hu) w hw2
      _ = (σ₁.card : ℝ) * M := by rw [Finset.sum_const, nsmul_eq_mul]
    exact le_of_mul_le_mul_left hnorm h1pos
  have hnorm2 := calc
    (σ₂.card : ℝ) * ‖a - b‖ = ‖(σ₂.card : ℝ) • (a - b)‖ := by
        rw [norm_smul, Real.norm_of_nonneg h2pos.le]
    _ = ‖∑ w ∈ σ₂ \ σ₁, (a - pos w)‖ := by rw [hdiff]
    _ ≤ ∑ w ∈ σ₂ \ σ₁, ‖a - pos w‖ := norm_sum_le _ _
    _ ≤ ∑ _ ∈ σ₂ \ σ₁, M := Finset.sum_le_sum fun w hw ↦ hterm w hw
    _ = ((σ₂ \ σ₁).card : ℝ) * M := by rw [Finset.sum_const, nsmul_eq_mul]
  have hcard_sdiff : ((σ₂ \ σ₁).card : ℝ) ≤ (σ₂.card : ℝ) - 1 := by
    rw [Finset.card_sdiff_of_subset hsub, Nat.cast_sub (Finset.card_le_card hsub)]
    have h1ge : (1 : ℝ) ≤ σ₁.card := Nat.one_le_cast.mpr h1ne.card_pos
    linarith
  have hdiv : ‖a - b‖ ≤ (((σ₂.card : ℝ) - 1) / (σ₂.card : ℝ)) * M := by
    rw [div_mul_eq_mul_div, le_div_iff₀ h2pos]
    calc ‖a - b‖ * (σ₂.card : ℝ) = (σ₂.card : ℝ) * ‖a - b‖ := mul_comm _ _
      _ ≤ ((σ₂ \ σ₁).card : ℝ) * M := hnorm2
      _ ≤ ((σ₂.card : ℝ) - 1) * M := mul_le_mul_of_nonneg_right hcard_sdiff hM0
  refine hdiv.trans (mul_le_mul_of_nonneg_right ?_ hM0)
  have h2le : (σ₂.card : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast hk
  rw [sub_div, div_self h2pos.ne', show (k : ℝ) / ((k : ℝ) + 1) = 1 - 1 / ((k : ℝ) + 1) by
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hk1]; ring]
  exact sub_le_sub_left (one_div_le_one_div_of_le h2pos h2le) 1

private theorem iterBaryEucl_diam_le {V : Type u} [Fintype V]
    (K : AbstractSimplicialComplex V) {k : ℕ} (hdim : ∀ σ ∈ K, σ.card ≤ k + 1) :
    ∀ (m : ℕ) (τ : Finset (iterBaryVertex K m)), τ ∈ iterBaryComplex K m →
      ∀ u ∈ τ, ∀ w ∈ τ,
        ‖iterBaryEucl K m u - iterBaryEucl K m w‖ ≤ ((k : ℝ) / (k + 1)) ^ m * 2
  | 0, _, _, u, _, w, _ => by
    classical
    simp only [pow_zero, one_mul]
    have h1 : ∀ v : V, ‖iterBaryEucl K 0 v‖ ≤ 1 := fun v ↦ by
      have hstd : iterBaryEucl K 0 v = PreAbstractSimplicialComplex.stdVertex v := by
        ext a; change (Finsupp.single v (1 : ℝ)) a = _
        rw [PreAbstractSimplicialComplex.stdVertex_apply, Finsupp.single_apply]; simp [eq_comm]
      rw [hstd, PreAbstractSimplicialComplex.stdVertex_def, PiLp.norm_single]; norm_num
    calc ‖iterBaryEucl K 0 u - iterBaryEucl K 0 w‖
        ≤ ‖iterBaryEucl K 0 u‖ + ‖iterBaryEucl K 0 w‖ := norm_sub_le _ _
      _ ≤ 1 + 1 := add_le_add (h1 u) (h1 w)
      _ = 2 := by norm_num
  | m + 1, ρ, hρ, σ₁, hσ₁, σ₂, hσ₂ => by
    classical
    dsimp only [iterBaryVertex, iterBaryComplex, iterBaryPair] at ρ hρ σ₁ hσ₁ σ₂ hσ₂
    have hih := iterBaryEucl_diam_le K hdim m
    have hdim_m := iterBaryComplex_card_le K hdim m
    have hM0 : (0 : ℝ) ≤ ((k : ℝ) / (k + 1)) ^ m * 2 := by positivity
    have hnest :=
      TauCeti.PreAbstractSimplicialComplex.subset_or_subset_of_mem_barycentricSubdivision
        hρ hσ₁ hσ₂
    rw [show ((k : ℝ) / (k + 1)) ^ (m + 1) * 2 =
      ((k : ℝ) / (k + 1)) * (((k : ℝ) / (k + 1)) ^ m * 2) by rw [pow_succ']; ring]
    rcases hnest with h12 | h21
    · change ‖iterBaryEucl K (m + 1) σ₁ - iterBaryEucl K (m + 1) σ₂‖ ≤ _
      rw [iterBaryEucl_succ, iterBaryEucl_succ]
      exact norm_barycenter_sub_le (iterBaryEucl K m)
        ((iterBaryComplex K m).isRelLowerSet_faces.prop_of_mem σ₁.2) h12
        (hdim_m σ₂.1 σ₂.2) hM0 (hih σ₂.1 σ₂.2)
    · change ‖iterBaryEucl K (m + 1) σ₁ - iterBaryEucl K (m + 1) σ₂‖ ≤ _
      rw [norm_sub_rev, iterBaryEucl_succ, iterBaryEucl_succ]
      exact norm_barycenter_sub_le (iterBaryEucl K m)
        ((iterBaryComplex K m).isRelLowerSet_faces.prop_of_mem σ₂.2) h21
        (hdim_m σ₁.1 σ₁.2) hM0 (hih σ₁.1 σ₁.2)

/-- **Lebesgue-number mesh-shrink theorem for iterated barycentric subdivisions**: given a finite
abstract simplicial complex `K`, a continuous map `f : |K| → B`, an open cover `{U i}` of
`Set.range f`, and a minimum subdivision count `m₀`, there exists `m ≥ m₀` such that every closed
simplex of `iterBaryComplex K m` maps under `f ∘ iterBaryHomeomorph K m` into some `U i`. -/
theorem exists_iterBary_simplex_subset_cover {V : Type u} [Finite V]
    (K : AbstractSimplicialComplex V) {B : Type*} [TopologicalSpace B]
    (f : K.Realization → B) (hf : Continuous f)
    {ι : Type*} (U : ι → Set B) (hopen : ∀ i, IsOpen (U i))
    (hcover : Set.range f ⊆ ⋃ i, U i) (m₀ : ℕ) :
    ∃ m ≥ m₀, ∀ σ : Face (iterBaryComplex K m),
      ∃ i : ι, f '' (iterBaryHomeomorph K m ''
        Set.range ((iterBaryComplex K m).faceInclusion σ)) ⊆ U i := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let k : ℕ := Fintype.card V
  have hdim : ∀ σ ∈ K, σ.card ≤ k + 1 := fun σ _ ↦
    (Finset.card_le_univ σ).trans (Nat.le_succ _)
  let eK := K.realizationHomeomorphEuclidean
  let R := K.toPreAbstractSimplicialComplex.realization
  have hcov_open : ∀ i : ι, IsOpen (eK.symm ⁻¹' (f ⁻¹' U i)) := fun i ↦
    ((hopen i).preimage hf).preimage eK.symm.continuous
  choose W_cov hW_open hW_eq using fun i : ι ↦ isOpen_induced_iff.mp (hcov_open i)
  have hR_cover : R ⊆ ⋃ i, W_cov i := by
    intro r hr
    let y : K.Realization := eK.symm ⟨r, hr⟩
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcover ⟨y, rfl⟩)
    have hmem : (⟨r, hr⟩ : R) ∈ Subtype.val ⁻¹' W_cov i := by rw [hW_eq i]; exact hi
    exact Set.mem_iUnion.mpr ⟨i, hmem⟩
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric
    K.toPreAbstractSimplicialComplex.isCompact_realization hW_open hR_cover
  have hratio_lt : (k : ℝ) / ((k : ℝ) + 1) < 1 := by
    rw [div_lt_one (by positivity)]; linarith
  obtain ⟨m₁, hm₁⟩ := exists_pow_lt_of_lt_one (div_pos hδ (by norm_num : (0 : ℝ) < 2)) hratio_lt
  let m : ℕ := max m₀ m₁
  have hmesh : ((k : ℝ) / ((k : ℝ) + 1)) ^ m * 2 < δ := by
    have hpow : ((k : ℝ) / ((k : ℝ) + 1)) ^ m ≤ ((k : ℝ) / ((k : ℝ) + 1)) ^ m₁ :=
      pow_le_pow_of_le_one (by positivity) hratio_lt.le (le_max_right m₀ m₁)
    linarith
  refine ⟨m, le_max_left m₀ m₁, fun σ ↦ ?_⟩
  have hσne : σ.1.Nonempty := (iterBaryComplex K m).isRelLowerSet_faces.prop_of_mem σ.2
  obtain ⟨u₀, hu₀⟩ := hσne
  let y₀ : (iterBaryComplex K m).Realization := (iterBaryComplex K m).vertex u₀
  let r₀ : R := eK (iterBaryHomeomorph K m y₀)
  obtain ⟨i, hi⟩ := hleb r₀.1 r₀.2
  refine ⟨i, ?_⟩
  rintro _ ⟨_, ⟨_, ⟨x, rfl⟩, rfl⟩, rfl⟩
  let z : (iterBaryComplex K m).Realization := (iterBaryComplex K m).faceInclusion σ x
  have hsupp : z.1.support ⊆ σ.1 := by
    rw [faceInclusion_val]; exact StandardSimplex.support_subset x
  have hz_eucl : (eK (iterBaryHomeomorph K m z) : EuclideanSpace ℝ V) =
      ∑ u ∈ z.1.support, z.1 u • iterBaryEucl K m u := iterBaryHomeomorph_eucl_sum K m z
  have hr₀_eucl : r₀.1 = iterBaryEucl K m u₀ := by
    change (eK (iterBaryHomeomorph K m y₀) : EuclideanSpace ℝ V) = _
    rw [iterBaryHomeomorph_eucl_sum K m y₀]
    have hsupp0 : y₀.1.support = {u₀} := by ext u; simp [y₀]
    rw [hsupp0, Finset.sum_singleton]
    simp [y₀, vertex_val]
  have hdist : dist (eK (iterBaryHomeomorph K m z)).1 r₀.1 < δ := by
    rw [dist_eq_norm, hz_eucl, hr₀_eucl]
    have hsum1 : ∑ u ∈ z.1.support, z.1 u = 1 := Realization.sum_eq_one _ z
    have hsub : (∑ u ∈ z.1.support, z.1 u • iterBaryEucl K m u) - iterBaryEucl K m u₀ =
        ∑ u ∈ z.1.support, z.1 u • (iterBaryEucl K m u - iterBaryEucl K m u₀) := by
      simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hsum1, one_smul]
    rw [hsub]
    calc ‖∑ u ∈ z.1.support, z.1 u • (iterBaryEucl K m u - iterBaryEucl K m u₀)‖
        ≤ ∑ u ∈ z.1.support, ‖z.1 u • (iterBaryEucl K m u - iterBaryEucl K m u₀)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ u ∈ z.1.support, z.1 u * (((k : ℝ) / (k + 1)) ^ m * 2) := by
          refine Finset.sum_le_sum fun u hu ↦ ?_
          rw [norm_smul, Real.norm_of_nonneg (Realization.nonneg _ z u)]
          exact mul_le_mul_of_nonneg_left
            (iterBaryEucl_diam_le K hdim m σ.1 σ.2 u (hsupp hu) u₀ hu₀)
            (Realization.nonneg _ z u)
      _ = (∑ u ∈ z.1.support, z.1 u) * (((k : ℝ) / (k + 1)) ^ m * 2) :=
          (Finset.sum_mul _ _ _).symm
      _ = ((k : ℝ) / (k + 1)) ^ m * 2 := by rw [hsum1, one_mul]
      _ < δ := hmesh
  have hWmem : eK (iterBaryHomeomorph K m z) ∈ Subtype.val ⁻¹' W_cov i := hi hdist
  rw [hW_eq i] at hWmem
  simpa [eK] using hWmem

end IteratedBarycentric

end PaperLib.Geometry.Orbifold
