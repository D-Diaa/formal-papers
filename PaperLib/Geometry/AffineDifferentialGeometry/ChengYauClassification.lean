module

public import PaperLib.Geometry.AffineDifferentialGeometry.ChengYauClassification.ParameterRescaling
public import PaperLib.Geometry.AffineDifferentialGeometry.ConeWitnesses

import PaperLib.Geometry.AffineDifferentialGeometry.BenoistStrictConvex
import PaperLib.Geometry.AffineDifferentialGeometry.ChengYauClassification.AsymptoticCone
import PaperLib.Geometry.AffineDifferentialGeometry.ChengYauClassification.ConeExhaustion
import PaperLib.Geometry.AffineDifferentialGeometry.ChengYauClassification.MetricCompleteness
import PaperLib.Geometry.AffineDifferentialGeometry.ChengYauClassification.RadialAsymptotics
import PaperLib.Geometry.AffineDifferentialGeometry.ChengYauClassification.SmoothContinuity
import PaperLib.Geometry.AffineDifferentialGeometry.ChengYauClassification.CalabiLegendre
import PaperLib.Geometry.AffineDifferentialGeometry.RadialGraphUniqueness
import PaperLib.Geometry.AffineDifferentialGeometry.RadialHomeomorphism
import PaperLib.Meta.Megatheorem

/-!
# Cheng–Yau–Gigena–Li–Calabi–Benoist–Loftin Classification of Hyperbolic Affine Spheres

Canonical missing-pillar megatheorems, (under standard Lean axioms) uniqueness, completeness,
equivariance, and
Benoist–Loftin strict-convexity duality theorems, and standard corollaries for the classification
of complete hyperbolic affine spheres in sharp open convex cones, together with the projective
strict-convexity characterization and re-exported (under standard Lean axioms) parameter rescaling
construction.

## Main declarations

- Theorems (under standard Lean axioms) and helpers:
  `TauCeti.exists_rescaleParam_hyperbolicAffineSphere` (re-exported from
  `ChengYauClassification.ParameterRescaling`),
  `TauCeti.cheng_yau_uniqueness_range`,
  `TauCeti.cheng_yau_existsUnique_riemannianIsometry`,
  `TauCeti.cheng_yau_aut_equivariance`,
  `TauCeti.cheng_yau_aut_equivariance_unimodular`,
  `TauCeti.cheng_yau_aut_projective_equivariance`,
  `TauCeti.benoist_loftin_divisible_strict_convexity_iff`,
  `TauCeti.IsSharpConvexCone.isStrictlyConvexProjectiveDomain_iff`,
  `TauCeti.benoist_loftin_isStrictlyConvexProjectiveDomain_dual_iff`,
  `TauCeti.benoist_loftin_unique_posSupportingFunctionalAt_ray`,
  `TauCeti.benoist_loftin_unique_supportingFunctionalAt_line`,
  `TauCeti.not_isDivisibleConvexCone_lensCone3`,
  `TauCeti.cheng_yau_li_completeness_classification`,
  `TauCeti.cheng_yau_completeSpace_iff_isProperMap`,
  `TauCeti.cheng_yau_hasUniqueAsymptoticSharpCone_of_isProperMap`,
  `TauCeti.cheng_yau_contractibleSpace_of_complete`.
- Remaining canonical `megatheorem` pillar:
  `TauCeti.cheng_yau_existence_hyperbolicAffineSphere`.
- Standard `@[megatheorem_corollary]` consequences:
  `TauCeti.cheng_yau_unique_ray_of_complete`,
  `TauCeti.cheng_yau_nonempty_homeomorph_projectivizeCone`,
  `TauCeti.isDivisibleConvexCone_openDualCone`,
  `TauCeti.cheng_yau_compact_fundamentalSet_of_isDivisibleConvexCone`,
  `TauCeti.cheng_yau_compact_fundamentalSet_of_isDivisibleConvexCone_unimodular`,
  `TauCeti.cheng_yau_unique_range_scaling`,
  `TauCeti.cheng_yau_homothety_family_foliates_cone`,
  `TauCeti.cheng_yau_conormal_projective_boundary`,
  `TauCeti.cheng_yau_posSupporting_incidence_iff`,
  `TauCeti.cheng_yau_supporting_incidence_iff`.
-/

@[expose] public section

open Bornology Bundle Filter Function Manifold MeasureTheory Metric Module Set Topology
open scoped Bundle ContDiff LinearAlgebra.Projectivization Manifold Matrix Pointwise Submodule

namespace TauCeti

universe u

/-! ### Part B — Four canonical `megatheorem` pillars and proved Benoist–Loftin duality -/

section Pillars

/-- **Pillar 1 (Cheng–Yau–Gigena–Li Existence of Complete Hyperbolic Affine Spheres)**:
For every `n ≥ 1`, `(n + 1)`-dimensional real normed vector space `V` with nonzero volume form
`vol`, sharp open convex cone `C ⊆ V`, and curvature parameter `lam > 0`, there exist a connected,
complete, contractible smooth Riemannian `n`-manifold `(M, g)` and a Blaschke-normalized hyperbolic
affine sphere `(f, ν, lam)` on `M` in `(V, vol)` asymptotic to `C` and meeting every interior ray
of `C` in a unique point. -/
theorem cheng_yau_existence_hyperbolicAffineSphere
    {n : ℕ} (hn : 1 ≤ n) {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (hdim : Module.finrank ℝ V = n + 1)
    (vol : AlternatingMap ℝ V ℝ (Fin (n + 1))) (hvol : vol ≠ 0)
    {C : Set V} (hC : IsSharpConvexCone C) {lam : ℝ} (hlam : 0 < lam) :
    ∃ (M : Type u) (_ : MetricSpace M) (_ : CompleteSpace M) (_ : ConnectedSpace M)
      (_ : ContractibleSpace M) (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) M)
      (_ : IsManifold (𝓡 n) ∞ M)
      (_ : RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 n) x))
      (_ : IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
        (fun x : M ↦ TangentSpace (𝓡 n) x))
      (_ : IsRiemannianManifold (𝓡 n) M) (f : M → V) (ν : M → StrongDual ℝ V),
      IsHyperbolicAffineSphere n f ν lam ∧ IsBlaschkeNormalized vol f lam ∧
      IsAsymptoticToCone C f ∧ ∀ v ∈ C, ∃! p : M, ∃ t : ℝ, 0 < t ∧ f p = t • v := by
  refine cheng_yau_existence_of_potential_existence (fun hn' Ω hne hconv hbdd ↦ ?_)
    hn hdim vol hvol hC hlam
  obtain ⟨u, hu⟩ := exists_isChengYauPotential_of_smooth_exhaustion hn'
    (exists_isChengYauPotential_smoothStrictlyConvexDomain hn') Ω.isOpen hne hconv hbdd
  exact ⟨u, hu, fun {_ _} ↦ completeSpace_blaschkeMetric_of_isChengYauPotential hn' Ω hconv hbdd hu⟩

/-- **Pillar 2 (Cheng–Yau–Gigena–Li Geometric Uniqueness)**:
Any two complete Blaschke-normalized hyperbolic affine spheres `(f₁, ν₁, lam)` and `(f₂, ν₂, lam)`
of the same curvature parameter `lam > 0` in `(V, vol)` asymptotic to the same sharp open convex
cone `C ⊆ V` have identical hypersurface image `Set.range f₁ = Set.range f₂`. -/
@[nolint unusedArguments]
theorem cheng_yau_uniqueness_range
    {n : ℕ} (hn : 1 ≤ n) {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (hdim : Module.finrank ℝ V = n + 1)
    {vol : AlternatingMap ℝ V ℝ (Fin (n + 1))} (hvol : vol ≠ 0)
    {C : Set V} (hC : IsSharpConvexCone C) {M₁ M₂ : Type u}
    [MetricSpace M₁] [CompleteSpace M₁] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M₁]
    [IsManifold (𝓡 n) ∞ M₁] [RiemannianBundle (fun x : M₁ ↦ TangentSpace (𝓡 n) x)]
    [IsRiemannianManifold (𝓡 n) M₁]
    [MetricSpace M₂] [CompleteSpace M₂] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M₂]
    [IsManifold (𝓡 n) ∞ M₂] [RiemannianBundle (fun x : M₂ ↦ TangentSpace (𝓡 n) x)]
    [IsRiemannianManifold (𝓡 n) M₂]
    {f₁ : M₁ → V} {ν₁ : M₁ → StrongDual ℝ V} {f₂ : M₂ → V} {ν₂ : M₂ → StrongDual ℝ V} {lam : ℝ}
    (hS₁ : IsHyperbolicAffineSphere n f₁ ν₁ lam) (hB₁ : IsBlaschkeNormalized vol f₁ lam)
    (hasymp₁ : IsAsymptoticToCone C f₁)
    (hS₂ : IsHyperbolicAffineSphere n f₂ ν₂ lam) (hB₂ : IsBlaschkeNormalized vol f₂ lam)
    (hasymp₂ : IsAsymptoticToCone C f₂) :
    Set.range f₁ = Set.range f₂ :=
  cheng_yau_uniqueness_range_of_radialGraph hn hdim hvol hC hS₁ hB₁ hasymp₁ hS₂ hB₂ hasymp₂

/-- **Pillar 3 (Cheng–Yau–Li Completeness and Properness Classification)**:
For any Blaschke-normalized hyperbolic affine sphere `(f, ν, lam)` on a connected smooth Riemannian
`n`-manifold `(M, g)` (`n ≥ 1`) in `(V, vol)`, properness of `f` implies Riemannian completeness
`CompleteSpace M`, and `CompleteSpace M` implies `Function.Injective f` and
`HasUniqueAsymptoticSharpCone f`. -/
theorem cheng_yau_li_completeness_classification
    {n : ℕ} (hn : 1 ≤ n) {M V : Type u} [MetricSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 n) x)] [IsRiemannianManifold (𝓡 n) M]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (hdim : Module.finrank ℝ V = n + 1) {vol : AlternatingMap ℝ V ℝ (Fin (n + 1))} (hvol : vol ≠ 0)
    {f : M → V} {ν : M → StrongDual ℝ V} {lam : ℝ}
    (hS : IsHyperbolicAffineSphere n f ν lam) (hB : IsBlaschkeNormalized vol f lam) :
    (IsProperMap f → CompleteSpace M) ∧
      (CompleteSpace M → Function.Injective f ∧ HasUniqueAsymptoticSharpCone f) :=
  cheng_yau_li_completeness_classification_proof hn hdim hvol hS hB

/-- **Pillar 4 (Cheng–Yau–Calabi Legendre Conormal Duality)**:
For any complete Blaschke-normalized hyperbolic affine sphere `(f, ν, lam)` on `(M, g)` (`n ≥ 1`)
in `(V, vol)` asymptotic to a sharp open convex cone `C ⊆ V`, its Legendre dual satisfies
`HasLegendreDualInOpenDualCone vol C f ν lam`. -/
@[nolint unusedArguments]
theorem cheng_yau_calabi_legendre_duality
    {n : ℕ} (hn : 1 ≤ n) {M V : Type u} [MetricSpace M] [CompleteSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 n) x)] [IsRiemannianManifold (𝓡 n) M]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (hdim : Module.finrank ℝ V = n + 1) {vol : AlternatingMap ℝ V ℝ (Fin (n + 1))} (hvol : vol ≠ 0)
    {C : Set V} (hC : IsSharpConvexCone C) {f : M → V} {ν : M → StrongDual ℝ V} {lam : ℝ}
    (hS : IsHyperbolicAffineSphere n f ν lam) (hB : IsBlaschkeNormalized vol f lam)
    (hasymp : IsAsymptoticToCone C f) :
    HasLegendreDualInOpenDualCone vol C f ν lam :=
  cheng_yau_calabi_legendre_duality_proof hn hdim hvol hC hS hB hasymp

/-- **Benoist–Loftin Strict-Convexity Duality for Divisible Cones**:
For any divisible sharp open convex cone `(C, Γ)` in an `(n + 1)`-dimensional real normed vector
space `V` (`n ≥ 1`), `C` is strictly convex if and only if its open dual cone `openDualCone C` is
strictly convex. -/
theorem benoist_loftin_divisible_strict_convexity_iff
    {n : ℕ} (hn : 1 ≤ n) {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (hdim : Module.finrank ℝ V = n + 1)
    {C : Set V} {Γ : Subgroup (LinearMap.GeneralLinearGroup ℝ V)}
    (hCΓ : IsDivisibleConvexCone C Γ) :
    IsStrictlyConvexCone C ↔ IsStrictlyConvexCone (openDualCone C) :=
  (fun _ : 2 ≤ Module.finrank ℝ V ↦
    isStrictlyConvexCone_iff_openDualCone_of_cocompact hCΓ.1.1 hCΓ.1.2.1 hCΓ.2)
    (hdim ▸ Nat.succ_le_succ hn)

end Pillars

/-! ### Part C — Standard `@[megatheorem_corollary]` consequences -/

section MetricUniquenessAndCompletenessCorollaries

/-- **Metric Uniqueness of Complete Hyperbolic Affine Spheres**:
Between any two complete Blaschke-normalized hyperbolic affine spheres of the same curvature
parameter `lam` in `(V, vol)` asymptotic to `C`, there exists a unique smooth Riemannian isometry
`Φ : TauCeti.RiemannianIsometry (𝓡 n) (𝓡 n) M₁ M₂` intertwining both immersions and conormals. -/
theorem cheng_yau_existsUnique_riemannianIsometry
    {n : ℕ} (hn : 1 ≤ n) {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (hdim : Module.finrank ℝ V = n + 1)
    {vol : AlternatingMap ℝ V ℝ (Fin (n + 1))} (hvol : vol ≠ 0)
    {C : Set V} (hC : IsSharpConvexCone C) {M₁ M₂ : Type u}
    [MetricSpace M₁] [CompleteSpace M₁] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M₁]
    [IsManifold (𝓡 n) ∞ M₁] [RiemannianBundle (fun x : M₁ ↦ TangentSpace (𝓡 n) x)]
    [IsRiemannianManifold (𝓡 n) M₁]
    [MetricSpace M₂] [CompleteSpace M₂] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M₂]
    [IsManifold (𝓡 n) ∞ M₂] [RiemannianBundle (fun x : M₂ ↦ TangentSpace (𝓡 n) x)]
    [IsRiemannianManifold (𝓡 n) M₂]
    {f₁ : M₁ → V} {ν₁ : M₁ → StrongDual ℝ V} {f₂ : M₂ → V} {ν₂ : M₂ → StrongDual ℝ V} {lam : ℝ}
    (hS₁ : IsHyperbolicAffineSphere n f₁ ν₁ lam) (hB₁ : IsBlaschkeNormalized vol f₁ lam)
    (hasymp₁ : IsAsymptoticToCone C f₁)
    (hS₂ : IsHyperbolicAffineSphere n f₂ ν₂ lam) (hB₂ : IsBlaschkeNormalized vol f₂ lam)
    (hasymp₂ : IsAsymptoticToCone C f₂) :
    ∃! Φ : TauCeti.RiemannianIsometry (𝓡 n) (𝓡 n) M₁ M₂,
      (∀ p : M₁, f₂ (Φ p) = f₁ p) ∧ (∀ p : M₁, ν₂ (Φ p) = ν₁ p) := by
  have hrange : Set.range f₁ = Set.range f₂ :=
    cheng_yau_uniqueness_range hn hdim hvol hC hS₁ hB₁ hasymp₁ hS₂ hB₂ hasymp₂
  let e₁ : M₁ ≃ₜ Set.range f₁ := hasymp₁.isClosedEmbedding.toIsEmbedding.toHomeomorph
  let e₂ : M₂ ≃ₜ Set.range f₂ := hasymp₂.isClosedEmbedding.toIsEmbedding.toHomeomorph
  let e : M₁ ≃ₜ M₂ := (e₁.trans (Homeomorph.setCongr hrange)).trans e₂.symm
  have hf : ∀ p : M₁, f₂ (e p) = f₁ p := fun p ↦
    congrArg Subtype.val (e₂.apply_symm_apply ⟨f₁ p, hrange ▸ mem_range_self p⟩)
  have hf_inv : ∀ q : M₂, f₁ (e.symm q) = f₂ q := fun q ↦
    congrArg Subtype.val (e₁.apply_symm_apply ⟨f₂ q, hrange.symm ▸ mem_range_self q⟩)
  have he_smooth : ContMDiff (𝓡 n) (𝓡 n) ∞ e :=
    contMDiff_of_comp_imm hS₂ hasymp₂.isClosedEmbedding.toIsEmbedding
      ((funext hf : f₂ ∘ e = f₁).symm ▸ hS₁.contMDiff_imm)
  have hesymm_smooth : ContMDiff (𝓡 n) (𝓡 n) ∞ e.symm :=
    contMDiff_of_comp_imm hS₁ hasymp₁.isClosedEmbedding.toIsEmbedding
      ((funext hf_inv : f₁ ∘ e.symm = f₂).symm ▸ hS₂.contMDiff_imm)
  obtain ⟨hν, hinner⟩ := conormal_and_inner_eq_of_imm_comp hS₁ hS₂ he_smooth hf
  let Φ₀ : TauCeti.RiemannianIsometry (𝓡 n) (𝓡 n) M₁ M₂ :=
    { toDiffeomorph :=
        { toEquiv := e.toEquiv
          contMDiff_toFun := he_smooth
          contMDiff_invFun := hesymm_smooth }
      inner_mfderiv' := hinner }
  refine ⟨Φ₀, ⟨hf, hν⟩, ?_⟩
  rintro Φ₁ ⟨hf₁, -⟩
  exact RiemannianIsometry.ext fun p ↦
    hasymp₂.isClosedEmbedding.injective ((hf₁ p).trans (hf p).symm)

/-- Every complete Blaschke-normalized hyperbolic affine sphere asymptotic to a sharp open convex
cone `C` meets every interior positive ray of `C` in a unique point. -/
theorem cheng_yau_unique_ray_of_complete
    {n : ℕ} (hn : 1 ≤ n) {M V : Type u} [MetricSpace M] [CompleteSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 n) x)] [IsRiemannianManifold (𝓡 n) M]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (hdim : Module.finrank ℝ V = n + 1) {vol : AlternatingMap ℝ V ℝ (Fin (n + 1))} (hvol : vol ≠ 0)
    {C : Set V} (hC : IsSharpConvexCone C) {f : M → V} {ν : M → StrongDual ℝ V} {lam : ℝ}
    (hS : IsHyperbolicAffineSphere n f ν lam) (hB : IsBlaschkeNormalized vol f lam)
    (hasymp : IsAsymptoticToCone C f) :
    ∀ v ∈ C, ∃! p : M, ∃ t : ℝ, 0 < t ∧ f p = t • v := by
  obtain ⟨M₀, _, _, _, _, _, _, _, _, _, f₀, ν₀, hS₀, hB₀, hasymp₀, hray₀⟩ :=
    cheng_yau_existence_hyperbolicAffineSphere hn hdim vol hvol hC hS.lam_pos
  have hrange : Set.range f₀ = Set.range f :=
    cheng_yau_uniqueness_range hn hdim hvol hC hS₀ hB₀ hasymp₀ hS hB hasymp
  intro v hv
  obtain ⟨p₀, ⟨t₀, ht₀, hp₀_eq⟩, hp₀_uniq⟩ := hray₀ v hv
  obtain ⟨p, hp⟩ : f₀ p₀ ∈ Set.range f := hrange ▸ mem_range_self p₀
  refine ⟨p, ⟨t₀, ht₀, hp.trans hp₀_eq⟩, fun q ⟨t, ht, hq_eq⟩ ↦ ?_⟩
  obtain ⟨q₀, hq₀⟩ : f q ∈ Set.range f₀ := hrange.symm ▸ mem_range_self q
  exact hasymp.isClosedEmbedding.injective
    (hq₀.symm.trans ((congrArg f₀ (hp₀_uniq q₀ ⟨t, ht, hq₀.trans hq_eq⟩)).trans hp.symm))

/-- **Completeness-Properness Equivalence**:
A connected Blaschke-normalized hyperbolic affine sphere is Riemannian complete if and only if its
immersion `f : M → V` is a proper map. -/
theorem cheng_yau_completeSpace_iff_isProperMap
    {n : ℕ} (hn : 1 ≤ n) {M V : Type u} [MetricSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 n) x)] [IsRiemannianManifold (𝓡 n) M]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (hdim : Module.finrank ℝ V = n + 1) {vol : AlternatingMap ℝ V ℝ (Fin (n + 1))} (hvol : vol ≠ 0)
    {f : M → V} {ν : M → StrongDual ℝ V} {lam : ℝ}
    (hS : IsHyperbolicAffineSphere n f ν lam) (hB : IsBlaschkeNormalized vol f lam) :
    CompleteSpace M ↔ IsProperMap f := by
  obtain ⟨hprop_to_comp, hcomp_to_cone⟩ :=
    cheng_yau_li_completeness_classification hn hdim hvol hS hB
  refine ⟨fun hcomp ↦ ?_, hprop_to_comp⟩
  obtain ⟨_, C, ⟨_, hasymp, _⟩, -⟩ := hcomp_to_cone hcomp
  exact hasymp.isProperMap

/-- Every properly immersed connected Blaschke-normalized hyperbolic affine sphere has a unique
asymptotic sharp open convex cone. -/
theorem cheng_yau_hasUniqueAsymptoticSharpCone_of_isProperMap
    {n : ℕ} (hn : 1 ≤ n) {M V : Type u} [MetricSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 n) x)] [IsRiemannianManifold (𝓡 n) M]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (hdim : Module.finrank ℝ V = n + 1) {vol : AlternatingMap ℝ V ℝ (Fin (n + 1))} (hvol : vol ≠ 0)
    {f : M → V} {ν : M → StrongDual ℝ V} {lam : ℝ}
    (hS : IsHyperbolicAffineSphere n f ν lam) (hB : IsBlaschkeNormalized vol f lam)
    (hprop : IsProperMap f) :
    HasUniqueAsymptoticSharpCone f := by
  obtain ⟨hprop_to_comp, hcomp_to_cone⟩ :=
    cheng_yau_li_completeness_classification hn hdim hvol hS hB
  exact (hcomp_to_cone (hprop_to_comp hprop)).2

/-- Every complete connected Blaschke-normalized hyperbolic affine sphere is contractible. -/
theorem cheng_yau_contractibleSpace_of_complete
    {n : ℕ} (hn : 1 ≤ n) {M V : Type u} [MetricSpace M] [CompleteSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 n) x)] [IsRiemannianManifold (𝓡 n) M]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (hdim : Module.finrank ℝ V = n + 1) {vol : AlternatingMap ℝ V ℝ (Fin (n + 1))} (hvol : vol ≠ 0)
    {f : M → V} {ν : M → StrongDual ℝ V} {lam : ℝ}
    (hS : IsHyperbolicAffineSphere n f ν lam) (hB : IsBlaschkeNormalized vol f lam) :
    ContractibleSpace M := by
  obtain ⟨_, hcomp_to_cone⟩ := cheng_yau_li_completeness_classification hn hdim hvol hS hB
  obtain ⟨_, C, ⟨hC, hasymp, hray⟩, -⟩ := hcomp_to_cone inferInstance
  have _ : ContractibleSpace (projectivizeCone C) := hC.contractibleSpace_projectivizeCone
  exact (asymptoticProjectiveHomeomorph hC hasymp hray).contractibleSpace

/-- Every complete Blaschke-normalized hyperbolic affine sphere asymptotic to `C` is homeomorphic
to the projectivized cone `projectivizeCone C` via radial projectivization. -/
theorem cheng_yau_nonempty_homeomorph_projectivizeCone
    {n : ℕ} (hn : 1 ≤ n) {M V : Type u} [MetricSpace M] [CompleteSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 n) x)] [IsRiemannianManifold (𝓡 n) M]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (hdim : Module.finrank ℝ V = n + 1) {vol : AlternatingMap ℝ V ℝ (Fin (n + 1))} (hvol : vol ≠ 0)
    {C : Set V} (hC : IsSharpConvexCone C) {f : M → V} {ν : M → StrongDual ℝ V} {lam : ℝ}
    (hS : IsHyperbolicAffineSphere n f ν lam) (hB : IsBlaschkeNormalized vol f lam)
    (hasymp : IsAsymptoticToCone C f) :
    Nonempty (M ≃ₜ projectivizeCone C) :=
  ⟨asymptoticProjectiveHomeomorph hC hasymp
    (cheng_yau_unique_ray_of_complete hn hdim hvol hC hS hB hasymp)⟩

end MetricUniquenessAndCompletenessCorollaries

/-! ### Automorphism equivariance and Koszul–Vey dual divisibility -/

section EquivarianceAndDualDivisibility

/-- **General `GL(ℝ, V)` Equivariance**:
For any linear automorphism `g ∈ GL(ℝ, V)` preserving `C`, the image of a complete
Blaschke-normalized hyperbolic affine sphere satisfies
`g '' range f = (unimodularScale n g)⁻¹ • range f`, and there exists a unique smooth Riemannian
isometry `Φ : M ≃ M` satisfying `f (Φ p) = unimodularScale n g • (g • f p)` and
`ν (Φ p) = (unimodularScale n g)⁻¹ • (contragredientGLHom V g • ν p)`. -/
theorem cheng_yau_aut_equivariance
    {n : ℕ} (hn : 1 ≤ n) {M V : Type u} [MetricSpace M] [CompleteSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 n) x)] [IsRiemannianManifold (𝓡 n) M]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (hdim : Module.finrank ℝ V = n + 1) {vol : AlternatingMap ℝ V ℝ (Fin (n + 1))} (hvol : vol ≠ 0)
    {C : Set V} (hC : IsSharpConvexCone C) {f : M → V} {ν : M → StrongDual ℝ V} {lam : ℝ}
    (hS : IsHyperbolicAffineSphere n f ν lam) (hB : IsBlaschkeNormalized vol f lam)
    (hasymp : IsAsymptoticToCone C f) (g : LinearMap.GeneralLinearGroup ℝ V)
    (hg : ∀ v ∈ C, g • v ∈ C) (hg_inv : ∀ v ∈ C, g⁻¹ • v ∈ C) :
    ((g : V →ₗ[ℝ] V) '' Set.range f = (unimodularScale n g)⁻¹ • Set.range f) ∧
      ∃! Φ : TauCeti.RiemannianIsometry (𝓡 n) (𝓡 n) M M,
        (∀ p : M, f (Φ p) = unimodularScale n g • (g • f p)) ∧
        (∀ p : M, ν (Φ p) = (unimodularScale n g)⁻¹ • (contragredientGLHom V g • ν p)) := by
  let eg : V ≃L[ℝ] V :=
    (LinearMap.GeneralLinearGroup.generalLinearEquiv ℝ V g).toContinuousLinearEquiv
  have heg_C : eg '' C = C := by
    ext v; refine ⟨fun ⟨w, hw, h⟩ ↦ h ▸ hg w hw, fun hv ↦ ⟨g⁻¹ • v, hg_inv v hv, ?_⟩⟩
    change g • (g⁻¹ • v) = v; exact smul_inv_smul g v
  have hSg := hS.comp_unimodularGL g
  have hBg := hB.comp_unimodularGL hdim hS.contMDiff_imm g
  have hasymp_g : IsAsymptoticToCone C (fun p ↦ unimodularScale n g • (g • f p)) :=
    (heg_C ▸ hasymp.comp_cle hC eg).smul_pos hC (unimodularScale_pos n g)
  have hrange : Set.range (fun p ↦ unimodularScale n g • (g • f p)) = Set.range f :=
    cheng_yau_uniqueness_range hn hdim hvol hC hSg hBg hasymp_g hS hB hasymp
  have hc_ne : unimodularScale n g ≠ 0 := (unimodularScale_pos n g).ne'
  refine ⟨?_, cheng_yau_existsUnique_riemannianIsometry hn hdim hvol hC hSg hBg hasymp_g
    hS hB hasymp⟩
  ext w; simp only [Set.mem_image, Set.mem_range, Set.mem_smul_set]
  constructor
  · rintro ⟨_, ⟨p, rfl⟩, rfl⟩
    obtain ⟨q, hq⟩ : unimodularScale n g • (g • f p) ∈ Set.range f := hrange ▸ ⟨p, rfl⟩
    exact ⟨f q, ⟨q, rfl⟩, by rw [hq, inv_smul_smul₀ hc_ne]; rfl⟩
  · rintro ⟨_, ⟨q, rfl⟩, rfl⟩
    obtain ⟨p, hp⟩ : f q ∈ Set.range (fun p ↦ unimodularScale n g • (g • f p)) :=
      hrange.symm ▸ ⟨q, rfl⟩
    refine ⟨f p, ⟨p, rfl⟩, ?_⟩
    change g • f p = (unimodularScale n g)⁻¹ • f q; rw [← hp, inv_smul_smul₀ hc_ne]

/-- **Unimodular Equivariance**:
When `|det g| = 1` and `g ∈ Aut(C)`, `g` preserves `range f` identically and lifts to a unique
smooth Riemannian isometry `Φ : M ≃ M` intertwining `f` and `ν` without scaling. -/
theorem cheng_yau_aut_equivariance_unimodular
    {n : ℕ} (hn : 1 ≤ n) {M V : Type u} [MetricSpace M] [CompleteSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 n) x)] [IsRiemannianManifold (𝓡 n) M]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (hdim : Module.finrank ℝ V = n + 1) {vol : AlternatingMap ℝ V ℝ (Fin (n + 1))} (hvol : vol ≠ 0)
    {C : Set V} (hC : IsSharpConvexCone C) {f : M → V} {ν : M → StrongDual ℝ V} {lam : ℝ}
    (hS : IsHyperbolicAffineSphere n f ν lam) (hB : IsBlaschkeNormalized vol f lam)
    (hasymp : IsAsymptoticToCone C f) (g : LinearMap.GeneralLinearGroup ℝ V)
    (hdet : |LinearMap.det (g : V →ₗ[ℝ] V)| = 1)
    (hg : ∀ v ∈ C, g • v ∈ C) (hg_inv : ∀ v ∈ C, g⁻¹ • v ∈ C) :
    ((g : V →ₗ[ℝ] V) '' Set.range f = Set.range f) ∧
      ∃! Φ : TauCeti.RiemannianIsometry (𝓡 n) (𝓡 n) M M,
        (∀ p : M, f (Φ p) = g • f p) ∧ (∀ p : M, ν (Φ p) = contragredientGLHom V g • ν p) := by
  simpa [unimodularScale_eq_one_of_abs_det_eq_one n hdet] using
    cheng_yau_aut_equivariance hn hdim hvol hC hS hB hasymp g hg hg_inv

/-- **Exact Projective Equivariance**:
For every `g ∈ Aut(C)` (with no determinant restriction), the lifted Riemannian isometry `Φ` of
`cheng_yau_aut_equivariance` is exactly projectively equivariant on both `f` and `ν`. -/
theorem cheng_yau_aut_projective_equivariance
    {n : ℕ} (hn : 1 ≤ n) {M V : Type u} [MetricSpace M] [CompleteSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 n) x)] [IsRiemannianManifold (𝓡 n) M]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (hdim : Module.finrank ℝ V = n + 1) {vol : AlternatingMap ℝ V ℝ (Fin (n + 1))} (hvol : vol ≠ 0)
    {C : Set V} (hC : IsSharpConvexCone C) {f : M → V} {ν : M → StrongDual ℝ V} {lam : ℝ}
    (hS : IsHyperbolicAffineSphere n f ν lam) (hB : IsBlaschkeNormalized vol f lam)
    (hasymp : IsAsymptoticToCone C f) (g : LinearMap.GeneralLinearGroup ℝ V)
    (hg : ∀ v ∈ C, g • v ∈ C) (hg_inv : ∀ v ∈ C, g⁻¹ • v ∈ C) :
    ∃! Φ : TauCeti.RiemannianIsometry (𝓡 n) (𝓡 n) M M,
      (∀ p : M, f (Φ p) = unimodularScale n g • (g • f p)) ∧
      (∀ p : M, ν (Φ p) = (unimodularScale n g)⁻¹ • (contragredientGLHom V g • ν p)) ∧
      (∀ p : M, Projectivization.mk ℝ (f (Φ p)) (hS.imm_ne_zero (Φ p)) =
        g • Projectivization.mk ℝ (f p) (hS.imm_ne_zero p)) ∧
      (∀ p : M, Projectivization.mk ℝ (ν (Φ p)) (hS.conormal_ne_zero (Φ p)) =
        contragredientGLHom V g • Projectivization.mk ℝ (ν p) (hS.conormal_ne_zero p)) := by
  obtain ⟨_, Φ₀, ⟨hf₀, hν₀⟩, huniq⟩ :=
    cheng_yau_aut_equivariance hn hdim hvol hC hS hB hasymp g hg hg_inv
  refine ⟨Φ₀, ⟨hf₀, hν₀, fun p ↦ ?_, fun p ↦ ?_⟩, fun Φ₁ ⟨hf₁, hν₁, _, _⟩ ↦ huniq Φ₁ ⟨hf₁, hν₁⟩⟩
  · rw [Projectivization.smul_mk, Projectivization.mk_eq_mk_iff']
    exact ⟨unimodularScale n g, (hf₀ p).symm⟩
  · rw [Projectivization.smul_mk, Projectivization.mk_eq_mk_iff']
    exact ⟨(unimodularScale n g)⁻¹, (hν₀ p).symm⟩

/-- **Unconditional Koszul–Vey Dual Divisibility**:
For any divisible sharp open convex cone `(C, Γ)` in an `(n + 1)`-dimensional real normed space
`V` (`n ≥ 1`), with no determinant hypothesis on `Γ`, the contragredient image
`Γ.map (contragredientGLHom V)` divides the open dual cone `openDualCone C`. -/
theorem isDivisibleConvexCone_openDualCone
    {n : ℕ} (hn : 1 ≤ n) {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (hdim : Module.finrank ℝ V = n + 1)
    {C : Set V} {Γ : Subgroup (LinearMap.GeneralLinearGroup ℝ V)}
    (hCΓ : IsDivisibleConvexCone C Γ) :
    IsDivisibleConvexCone (openDualCone C) (Γ.map (contragredientGLHom V)) := by
  have hC : IsSharpConvexCone C := hCΓ.1.1
  let b := (Module.finBasis ℝ V).reindex (finCongr hdim)
  let vol : AlternatingMap ℝ V ℝ (Fin (n + 1)) := b.det
  have hvol : vol ≠ 0 := fun h0 ↦ (one_ne_zero (α := ℝ)) (by simpa [vol, h0] using b.det_self.symm)
  obtain ⟨M, _, _, _, _, _, _, _, _, _, f, ν, hS, hB, hasymp, hray⟩ :=
    cheng_yau_existence_hyperbolicAffineSphere hn hdim vol hvol hC zero_lt_one
  have hdual := cheng_yau_calabi_legendre_duality hn hdim hvol hC hS hB hasymp
  let projPrimal : M ≃ₜ projectivizeCone C := asymptoticProjectiveHomeomorph hC hasymp hray
  let projDual : M ≃ₜ projectivizeCone (openDualCone C) :=
    asymptoticProjectiveHomeomorph hC.isSharpConvexCone_openDualCone
      hdual.dual_asymptotic hdual.dual_unique_ray
  let Ψ : projectivizeCone C ≃ₜ projectivizeCone (openDualCone C) := projPrimal.symm.trans projDual
  have hsmul_mem : ∀ (γ : Γ) (z : projectivizeCone C), γ.1 • z.1 ∈ projectivizeCone C := by
    intro γ z; obtain ⟨w, _, hwC, hmk⟩ := mem_projectivizeCone_iff.mp z.2
    rw [← hmk, Projectivization.smul_mk]
    exact mk_mem_projectivizeCone_of_mem _ (hCΓ.1.2.1 γ.1 γ.2 w hwC)
  have hΨ_smul : ∀ (γ : Γ) (z : projectivizeCone C),
      contragredientGLHom V γ.1 • (Ψ z : ℙ ℝ (StrongDual ℝ V)) =
        (Ψ ⟨γ.1 • z.1, hsmul_mem γ z⟩ : ℙ ℝ (StrongDual ℝ V)) := by
    intro γ z; let p : M := projPrimal.symm z
    have hpz : projPrimal p = z := projPrimal.apply_symm_apply z
    obtain ⟨Φ, ⟨_, _, hproj_f, hproj_ν⟩, -⟩ :=
      cheng_yau_aut_projective_equivariance hn hdim hvol hC hS hB hasymp γ.1
        (hCΓ.1.2.1 γ.1 γ.2) (hCΓ.1.2.1 γ.1⁻¹ (Subgroup.inv_mem Γ γ.2))
    have hproj_q : (projPrimal (Φ p) : ℙ ℝ V) = γ.1 • z.1 := by
      rw [← hpz, coe_asymptoticProjectiveHomeomorph_apply,
        coe_asymptoticProjectiveHomeomorph_apply]
      exact hproj_f p
    have hq_symm : projPrimal.symm ⟨γ.1 • z.1, hsmul_mem γ z⟩ = Φ p :=
      projPrimal.injective (Subtype.ext (by rw [projPrimal.apply_symm_apply, hproj_q]))
    dsimp only [Ψ, Homeomorph.trans_apply]
    rw [hq_symm, coe_asymptoticProjectiveHomeomorph_apply, coe_asymptoticProjectiveHomeomorph_apply]
    exact (hproj_ν p).symm
  refine ⟨⟨hC.isSharpConvexCone_openDualCone, ?_, ?_, ?_⟩, ?_⟩
  · rintro _ ⟨γ, hγΓ, rfl⟩ φ hφ
    exact contragredientGLHom_mem_openDualCone (hCΓ.1.2.1 γ⁻¹ (Subgroup.inv_mem Γ hγΓ)) hφ
  · rintro _ ⟨γ, hγΓ, rfl⟩ w hw hfix
    let z : projectivizeCone C := Ψ.symm ⟨w, hw⟩
    have hΨz : (Ψ z : ℙ ℝ (StrongDual ℝ V)) = w := congrArg Subtype.val (Ψ.apply_symm_apply ⟨w, hw⟩)
    have h1 := hΨ_smul ⟨γ, hγΓ⟩ z; dsimp only at h1; rw [hΨz, hfix, ← hΨz] at h1
    have hz_eq := congrArg Subtype.val (Ψ.injective (Subtype.ext h1.symm)); dsimp only at hz_eq
    rw [hCΓ.1.2.2.1 γ hγΓ z.1 z.2 hz_eq, map_one]
  · intro L₁ L₂ hL₁_sub hL₂_sub hL₁_comp hL₂_comp
    let K₁' : Set (projectivizeCone C) := Ψ.symm '' (Subtype.val ⁻¹' L₁)
    let K₂' : Set (projectivizeCone C) := Ψ.symm '' (Subtype.val ⁻¹' L₂)
    have hK₁'_comp : IsCompact K₁' := IsCompact.image (by
      rwa [Topology.IsEmbedding.subtypeVal.isCompact_iff, Subtype.image_preimage_coe,
        inter_eq_right.mpr hL₁_sub]) Ψ.symm.continuous
    have hK₂'_comp : IsCompact K₂' := IsCompact.image (by
      rwa [Topology.IsEmbedding.subtypeVal.isCompact_iff, Subtype.image_preimage_coe,
        inter_eq_right.mpr hL₂_sub]) Ψ.symm.continuous
    have hsub₁ : Subtype.val '' K₁' ⊆ projectivizeCone C := fun _ ⟨z, _, hz⟩ ↦ hz ▸ z.2
    have hsub₂ : Subtype.val '' K₂' ⊆ projectivizeCone C := fun _ ⟨z, _, hz⟩ ↦ hz ▸ z.2
    have hfin := hCΓ.1.2.2.2 hsub₁ hsub₂
      (hK₁'_comp.image continuous_subtype_val) (hK₂'_comp.image continuous_subtype_val)
    let mapSub : Γ → Γ.map (contragredientGLHom V) :=
      fun γ ↦ ⟨contragredientGLHom V γ.1, γ.1, γ.2, rfl⟩
    refine (hfin.image mapSub).subset ?_
    rintro ⟨_, γ, hγΓ, rfl⟩ ⟨w, ⟨w₁, hw₁L₁, hγw₁⟩, hwL₂⟩
    refine ⟨⟨γ, hγΓ⟩, ?_, rfl⟩
    let z₁ : projectivizeCone C := Ψ.symm ⟨w₁, hL₁_sub hw₁L₁⟩
    let z₂ : projectivizeCone C := Ψ.symm ⟨w, hL₂_sub hwL₂⟩
    have hΨz₁ : (Ψ z₁ : ℙ ℝ (StrongDual ℝ V)) = w₁ :=
      congrArg Subtype.val (Ψ.apply_symm_apply ⟨w₁, hL₁_sub hw₁L₁⟩)
    have hΨz₂ : (Ψ z₂ : ℙ ℝ (StrongDual ℝ V)) = w :=
      congrArg Subtype.val (Ψ.apply_symm_apply ⟨w, hL₂_sub hwL₂⟩)
    dsimp only at hγw₁ ⊢; have h1 := hΨ_smul ⟨γ, hγΓ⟩ z₁; dsimp only at h1
    rw [hΨz₁, hγw₁, ← hΨz₂] at h1
    have hz_eq : γ • z₁.1 = z₂.1 := congrArg Subtype.val (Ψ.injective (Subtype.ext h1.symm))
    exact ⟨z₂.1, ⟨z₁.1, ⟨z₁, ⟨⟨w₁, hL₁_sub hw₁L₁⟩, hw₁L₁, rfl⟩, rfl⟩, hz_eq⟩,
      ⟨z₂, ⟨⟨w, hL₂_sub hwL₂⟩, hwL₂, rfl⟩, rfl⟩⟩
  · obtain ⟨K₀, hK₀_sub, hK₀_comp, hK₀_cov⟩ := hCΓ.2
    have hK₀'_comp : IsCompact (Subtype.val ⁻¹' K₀ : Set (projectivizeCone C)) := by
      rwa [Topology.IsEmbedding.subtypeVal.isCompact_iff, Subtype.image_preimage_coe,
        inter_eq_right.mpr hK₀_sub]
    refine ⟨Subtype.val '' (Ψ '' (Subtype.val ⁻¹' K₀)), fun _ ⟨_, _, h⟩ ↦ h ▸ Subtype.prop _,
      (hK₀'_comp.image Ψ.continuous).image continuous_subtype_val, fun w hw ↦ ?_⟩
    let z : projectivizeCone C := Ψ.symm ⟨w, hw⟩
    obtain ⟨γ, x, hxK₀, hcov⟩ := hK₀_cov z.1 z.2
    let x' : projectivizeCone C := ⟨x, hK₀_sub hxK₀⟩
    refine ⟨⟨contragredientGLHom V γ.1, γ.1, γ.2, rfl⟩, (Ψ x' : ℙ ℝ (StrongDual ℝ V)),
      ⟨Ψ x', ⟨x', hxK₀, rfl⟩, rfl⟩, ?_⟩
    dsimp only; rw [hΨ_smul γ x']
    rw [(Subtype.ext hcov : (⟨γ.1 • x'.1, hsmul_mem γ x'⟩ : projectivizeCone C) = z)]
    exact congrArg Subtype.val (Ψ.apply_symm_apply ⟨w, hw⟩)

/-- **Compact Fundamental Set on `M`**:
For any complete Blaschke-normalized hyperbolic affine sphere `(f, ν, lam)` asymptotic to a
divisible cone `(C, Γ)`, there exists a compact set `K_M ⊆ M` such that every `p : M` satisfies
`f p = unimodularScale n γ • (γ • f q)` for some `γ ∈ Γ` and `q ∈ K_M`. -/
theorem cheng_yau_compact_fundamentalSet_of_isDivisibleConvexCone
    {n : ℕ} (hn : 1 ≤ n) {M V : Type u} [MetricSpace M] [CompleteSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 n) x)] [IsRiemannianManifold (𝓡 n) M]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (hdim : Module.finrank ℝ V = n + 1) {vol : AlternatingMap ℝ V ℝ (Fin (n + 1))} (hvol : vol ≠ 0)
    {C : Set V} {Γ : Subgroup (LinearMap.GeneralLinearGroup ℝ V)}
    (hCΓ : IsDivisibleConvexCone C Γ) {f : M → V} {ν : M → StrongDual ℝ V} {lam : ℝ}
    (hS : IsHyperbolicAffineSphere n f ν lam) (hB : IsBlaschkeNormalized vol f lam)
    (hasymp : IsAsymptoticToCone C f) :
    ∃ K_M : Set M, IsCompact K_M ∧
      ∀ p : M, ∃ γ ∈ Γ, ∃ q ∈ K_M, f p = unimodularScale n γ • (γ • f q) := by
  have hC : IsSharpConvexCone C := hCΓ.1.1
  have hray := cheng_yau_unique_ray_of_complete hn hdim hvol hC hS hB hasymp
  obtain ⟨K_M, hK_comp, hK_cov⟩ :=
    exists_compact_fundamentalSet_of_isDivisibleConvexCone hCΓ hasymp hray
  refine ⟨K_M, hK_comp, fun p ↦ ?_⟩
  obtain ⟨γ, hγΓ, q, hqK, t, ht_pos, hp_eq⟩ := hK_cov p
  obtain ⟨_, Φ, ⟨hf_Φ, _⟩, -⟩ :=
    cheng_yau_aut_equivariance hn hdim hvol hC hS hB hasymp γ
      (hCΓ.1.2.1 γ hγΓ) (hCΓ.1.2.1 γ⁻¹ (Subgroup.inv_mem Γ hγΓ))
  have hp_eq_Φ : p = Φ q :=
    (hray (γ • f q) (hCΓ.1.2.1 γ hγΓ _ (hasymp.mem_cone q))).unique
      ⟨t, ht_pos, hp_eq⟩ ⟨unimodularScale n γ, unimodularScale_pos n γ, hf_Φ q⟩
  exact ⟨γ, hγΓ, q, hqK, by rw [hp_eq_Φ, hf_Φ q]⟩

/-- Unimodular specialization of `cheng_yau_compact_fundamentalSet_of_isDivisibleConvexCone`:
when every `γ ∈ Γ` has `|det γ| = 1`, the compact fundamental set `K_M ⊆ M` covers `range f` under
exact linear `Γ`-orbits `f p = γ • f q`. -/
theorem cheng_yau_compact_fundamentalSet_of_isDivisibleConvexCone_unimodular
    {n : ℕ} (hn : 1 ≤ n) {M V : Type u} [MetricSpace M] [CompleteSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 n) x)] [IsRiemannianManifold (𝓡 n) M]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (hdim : Module.finrank ℝ V = n + 1) {vol : AlternatingMap ℝ V ℝ (Fin (n + 1))} (hvol : vol ≠ 0)
    {C : Set V} {Γ : Subgroup (LinearMap.GeneralLinearGroup ℝ V)}
    (hCΓ : IsDivisibleConvexCone C Γ) (hdet : ∀ γ ∈ Γ, |LinearMap.det (γ : V →ₗ[ℝ] V)| = 1)
    {f : M → V} {ν : M → StrongDual ℝ V} {lam : ℝ}
    (hS : IsHyperbolicAffineSphere n f ν lam) (hB : IsBlaschkeNormalized vol f lam)
    (hasymp : IsAsymptoticToCone C f) :
    ∃ K_M : Set M, IsCompact K_M ∧
      ∀ p : M, ∃ γ ∈ Γ, ∃ q ∈ K_M, f p = γ • f q := by
  obtain ⟨K_M, hK_comp, hcov⟩ :=
    cheng_yau_compact_fundamentalSet_of_isDivisibleConvexCone hn hdim hvol hCΓ hS hB hasymp
  refine ⟨K_M, hK_comp, fun p ↦ ?_⟩
  obtain ⟨γ, hγΓ, q, hqK, hp⟩ := hcov p
  rw [unimodularScale_eq_one_of_abs_det_eq_one n (hdet γ hγΓ), one_smul] at hp
  exact ⟨γ, hγΓ, q, hqK, hp⟩

end EquivarianceAndDualDivisibility

/-! ### Positive-ray cone foliation by hyperbolic affine spheres -/

section ConeFoliation

/-- **Unique Range Scaling Across Curvature Parameters**:
If `(f₁, ν₁, 1)` and `(f_lam, ν_lam, lam)` are complete Blaschke-normalized hyperbolic affine
spheres in `(V, vol)` asymptotic to `C`, then
`Set.range f_lam = (lam ^ (-((n + 2) / (2 * (n + 1))))) • Set.range f₁`. -/
theorem cheng_yau_unique_range_scaling
    {n : ℕ} (hn : 1 ≤ n) {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (hdim : Module.finrank ℝ V = n + 1)
    {vol : AlternatingMap ℝ V ℝ (Fin (n + 1))} (hvol : vol ≠ 0)
    {C : Set V} (hC : IsSharpConvexCone C) {M₁ M₂ : Type u}
    [MetricSpace M₁] [CompleteSpace M₁] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M₁]
    [IsManifold (𝓡 n) ∞ M₁] [RiemannianBundle (fun x : M₁ ↦ TangentSpace (𝓡 n) x)]
    [IsRiemannianManifold (𝓡 n) M₁]
    [MetricSpace M₂] [CompleteSpace M₂] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M₂]
    [IsManifold (𝓡 n) ∞ M₂] [RiemannianBundle (fun x : M₂ ↦ TangentSpace (𝓡 n) x)]
    [IsRiemannianManifold (𝓡 n) M₂]
    {f₁ : M₁ → V} {ν₁ : M₁ → StrongDual ℝ V} {f_lam : M₂ → V} {ν_lam : M₂ → StrongDual ℝ V}
    {lam : ℝ}
    (hS₁ : IsHyperbolicAffineSphere n f₁ ν₁ 1) (hB₁ : IsBlaschkeNormalized vol f₁ 1)
    (hasymp₁ : IsAsymptoticToCone C f₁)
    (hS_lam : IsHyperbolicAffineSphere n f_lam ν_lam lam)
    (hB_lam : IsBlaschkeNormalized vol f_lam lam) (hasymp_lam : IsAsymptoticToCone C f_lam) :
    Set.range f_lam =
      (lam ^ (-(((n : ℝ) + 2) / (2 * ((n : ℝ) + 1))))) • Set.range f₁ := by
  obtain ⟨M₀, _, _, _, _, _, _, _, _, _, f₀, ν₀, hS₀, hB₀, hasymp₀, _⟩ :=
    cheng_yau_existence_hyperbolicAffineSphere hn hdim vol hvol hC zero_lt_one
  have hrange₀ : Set.range f₀ = Set.range f₁ :=
    cheng_yau_uniqueness_range hn hdim hvol hC hS₀ hB₀ hasymp₀ hS₁ hB₁ hasymp₁
  obtain ⟨M', _, _, _, _, _, _, _, f', ν', hS', hB', hcomp', hrange', hasymp_fn⟩ :=
    exists_rescaleParam_hyperbolicAffineSphere hS₀ hB₀ hS_lam.lam_pos
  have _ : CompleteSpace M' := hcomp'.mp inferInstance
  have hasymp' : IsAsymptoticToCone C f' := (hasymp_fn hC hasymp₀).1
  have hrange_lam : Set.range f_lam = Set.range f' :=
    cheng_yau_uniqueness_range hn hdim hvol hC hS_lam hB_lam hasymp_lam hS' hB' hasymp'
  have hpow : (1 / lam) ^ (((n : ℝ) + 2) / (2 * ((n : ℝ) + 1))) =
      lam ^ (-(((n : ℝ) + 2) / (2 * ((n : ℝ) + 1)))) := by
    rw [one_div, Real.inv_rpow hS_lam.lam_pos.le, Real.rpow_neg hS_lam.lam_pos.le]
  rw [hrange_lam, hrange', hrange₀, hpow]; rfl

/-- **Disjoint Positive-Homothety Foliation of a Sharp Cone**:
Every sharp open convex cone `C ⊆ V` admits a complete Blaschke-normalized hyperbolic affine sphere
`(f₁, ν₁, 1)` whose positive homotheties `c • range f₁` (`c > 0`) form a pairwise disjoint
partition of `C`. -/
theorem cheng_yau_homothety_family_foliates_cone
    {n : ℕ} (hn : 1 ≤ n) {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (hdim : Module.finrank ℝ V = n + 1)
    (vol : AlternatingMap ℝ V ℝ (Fin (n + 1))) (hvol : vol ≠ 0)
    {C : Set V} (hC : IsSharpConvexCone C) :
    ∃ (M : Type u) (_ : MetricSpace M) (_ : CompleteSpace M) (_ : ConnectedSpace M)
      (_ : ContractibleSpace M) (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) M)
      (_ : IsManifold (𝓡 n) ∞ M)
      (_ : RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 n) x))
      (_ : IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
        (fun x : M ↦ TangentSpace (𝓡 n) x))
      (_ : IsRiemannianManifold (𝓡 n) M) (f₁ : M → V) (ν₁ : M → StrongDual ℝ V),
      IsHyperbolicAffineSphere n f₁ ν₁ 1 ∧ IsBlaschkeNormalized vol f₁ 1 ∧
      IsAsymptoticToCone C f₁ ∧ (⋃ c : {c : ℝ // 0 < c}, c.1 • Set.range f₁) = C ∧
      Pairwise (fun c₁ c₂ : {c : ℝ // 0 < c} ↦
        Disjoint (c₁.1 • Set.range f₁) (c₂.1 • Set.range f₁)) := by
  obtain ⟨M, instMet, instComp, instConn, instContr, instChart, instMan, instRB, instCRB, instRM,
    f₁, ν₁, hS₁, hB₁, hasymp₁, hray₁⟩ :=
    cheng_yau_existence_hyperbolicAffineSphere hn hdim vol hvol hC zero_lt_one
  refine ⟨M, instMet, instComp, instConn, instContr, instChart, instMan, instRB, instCRB, instRM,
    f₁, ν₁, hS₁, hB₁, hasymp₁, ?_, ?_⟩
  · ext v; simp only [Set.mem_iUnion, Set.mem_smul_set, Set.mem_range, Subtype.exists]
    refine ⟨fun ⟨c, hc_pos, _, ⟨p, rfl⟩, h⟩ ↦ h ▸ hC.smul_mem (hasymp₁.mem_cone p) hc_pos,
      fun hv ↦ ?_⟩
    obtain ⟨p, ⟨t, ht_pos, hp_eq⟩, -⟩ := hray₁ v hv
    exact ⟨t⁻¹, inv_pos.mpr ht_pos, f₁ p, ⟨p, rfl⟩, by rw [hp_eq, inv_smul_smul₀ ht_pos.ne']⟩
  · intro c₁ c₂ hne; rw [Set.disjoint_left]
    rintro v ⟨_, ⟨p₁, rfl⟩, hv₁⟩ ⟨_, ⟨p₂, rfl⟩, hv₂⟩
    have hvC : v ∈ C := hv₁ ▸ hC.smul_mem (hasymp₁.mem_cone p₁) c₁.2
    have hp_eq : p₁ = p₂ := (hray₁ v hvC).unique
      ⟨c₁.1⁻¹, inv_pos.mpr c₁.2, by rw [← hv₁, inv_smul_smul₀ c₁.2.ne']⟩
      ⟨c₂.1⁻¹, inv_pos.mpr c₂.2, by rw [← hv₂, inv_smul_smul₀ c₂.2.ne']⟩
    rw [hp_eq] at hv₁
    exact hne (Subtype.ext (smul_left_injective ℝ (hS₁.imm_ne_zero p₂) (hv₁.trans hv₂.symm)))

end ConeFoliation

/-! ### Conormal projective boundary and bidirectional supporting-incidence equivalences -/

section SupportingIncidenceBoundary

private lemma isPosSupportingFunctionalAt_of_cocompact_pos_ray_acc {n : ℕ} {M V : Type*}
    [MetricSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 n) x)]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {C : Set V} {f : M → V} {ν : M → StrongDual ℝ V} {lam : ℝ}
    (hS : IsHyperbolicAffineSphere n f ν lam) (hasymp : IsAsymptoticToCone C f)
    (hasymp_dual : IsAsymptoticToCone (openDualCone C) ν)
    {v : V} {φ : StrongDual ℝ V} (hv0 : v ≠ 0) (hφ0 : φ ≠ 0)
    (hacc : ∀ ⦃U : Set V⦄, U ∈ 𝓝 v → ∀ ⦃W : Set (StrongDual ℝ V)⦄, W ∈ 𝓝 φ →
      ∀ ⦃K : Set M⦄, IsCompact K →
        ∃ p : M, p ∉ K ∧ ∃ c d : ℝ, 0 < c ∧ 0 < d ∧ c • f p ∈ U ∧ d • ν p ∈ W) :
    IsPosSupportingFunctionalAt C v φ := by
  have hv_ray : v ∈ rayAccumulationSet f := ⟨hv0, fun U hU K hK ↦
    let ⟨p, hpK, c, _, hc, _, hcU, _⟩ := hacc hU univ_mem hK; ⟨p, hpK, c, hc, hcU⟩⟩
  have hφ_ray : φ ∈ rayAccumulationSet ν := ⟨hφ0, fun W hW K hK ↦
    let ⟨p, hpK, _, d, _, hd, _, hdW⟩ := hacc univ_mem hW hK; ⟨p, hpK, d, hd, hdW⟩⟩
  rw [hasymp.rayAccumulationSet_eq] at hv_ray
  rw [hasymp_dual.rayAccumulationSet_eq] at hφ_ray
  have hφ_nonneg : ∀ ⦃w : V⦄, w ∈ closure C → 0 ≤ φ w :=
    fun _ hw ↦ nonneg_of_mem_closure_openDualCone hφ_ray.2.1 hw
  refine ⟨hv0, hφ0, hv_ray.2, le_antisymm ?_ (hφ_nonneg hv_ray.2.1), hφ_nonneg⟩
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_; rw [zero_add]
  let δ : ℝ := min 1 (ε / (4 * (‖φ‖ + ‖v‖ + 1)))
  have hδ_pos : 0 < δ := by positivity
  have hδ_le_one : δ ≤ 1 := min_le_left _ _
  have hδ_bound : δ * (‖φ‖ + ‖v‖ + 1) ≤ ε / 4 := by
    have hden : 0 < ‖φ‖ + ‖v‖ + 1 := by positivity
    calc δ * (‖φ‖ + ‖v‖ + 1)
        ≤ (ε / (4 * (‖φ‖ + ‖v‖ + 1))) * (‖φ‖ + ‖v‖ + 1) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) hden.le
      _ = ε / 4 := by field_simp [hden.ne']
  have hlam_pos : 0 < lam := hS.lam_pos
  let R : ℝ := 2 * (‖v‖ + 1) * (‖φ‖ + 1) / (lam * ε) + 1
  have hR_pos : 0 < R := by positivity
  rcases Filter.mem_cocompact.mp
    ((hasymp.tendsto_norm_cocompact_atTop.eventually (eventually_ge_atTop R)).and
      (hasymp_dual.tendsto_norm_cocompact_atTop.eventually (eventually_ge_atTop (1 : ℝ))))
    with ⟨K, hK, hK_sub⟩
  obtain ⟨p, hpK, c, d, hc_pos, hd_pos, hc_ball, hd_ball⟩ :=
    hacc (ball_mem_nhds v hδ_pos) (ball_mem_nhds φ hδ_pos) hK
  obtain ⟨hfp_ge, hνp_ge⟩ := hK_sub hpK
  have hcf_sub : ‖c • f p - v‖ < δ := by simpa [dist_eq_norm] using hc_ball
  have hdν_sub : ‖d • ν p - φ‖ < δ := by simpa [dist_eq_norm] using hd_ball
  have hcf_norm : ‖c • f p‖ ≤ ‖v‖ + 1 := by linarith [norm_le_insert' (c • f p) v]
  have hdν_norm : ‖d • ν p‖ ≤ ‖φ‖ + 1 := by linarith [norm_le_insert' (d • ν p) φ]
  have hc_le : c * ‖f p‖ ≤ ‖v‖ + 1 := by
    simpa [norm_smul, Real.norm_of_nonneg hc_pos.le] using hcf_norm
  have hd_le : d * ‖ν p‖ ≤ ‖φ‖ + 1 := by
    simpa [norm_smul, Real.norm_of_nonneg hd_pos.le] using hdν_norm
  have hprod_ge : R ≤ ‖f p‖ * ‖ν p‖ :=
    (mul_one R).symm.trans_le (mul_le_mul hfp_ge hνp_ge zero_le_one (hR_pos.le.trans hfp_ge))
  have hcd_le : c * d * lam⁻¹ ≤ ε / 2 := by
    have hmul_cd : (c * d) * R ≤ (‖v‖ + 1) * (‖φ‖ + 1) := by
      calc (c * d) * R ≤ (c * d) * (‖f p‖ * ‖ν p‖) :=
            mul_le_mul_of_nonneg_left hprod_ge (mul_pos hc_pos hd_pos).le
        _ = (c * ‖f p‖) * (d * ‖ν p‖) := by ring
        _ ≤ (‖v‖ + 1) * (‖φ‖ + 1) := mul_le_mul hc_le hd_le (by positivity) (by positivity)
    have hR_bound : 2 * (‖v‖ + 1) * (‖φ‖ + 1) ≤ R * (lam * ε) :=
      (div_le_iff₀ (mul_pos hlam_pos hε)).mp (by linarith)
    have h2 : c * d * lam⁻¹ * (2 * lam * R) ≤ ε * (lam * R) := by
      calc c * d * lam⁻¹ * (2 * lam * R)
          = 2 * ((c * d) * R) * (lam⁻¹ * lam) := by ring
        _ = 2 * ((c * d) * R) := by rw [inv_mul_cancel₀ hlam_pos.ne', mul_one]
        _ ≤ 2 * ((‖v‖ + 1) * (‖φ‖ + 1)) := by linarith
        _ = 2 * (‖v‖ + 1) * (‖φ‖ + 1) := by ring
        _ ≤ R * (lam * ε) := hR_bound
        _ = ε * (lam * R) := by ring
    have hSR_pos : 0 < lam * R := mul_pos hlam_pos hR_pos
    nlinarith
  have hpair : (d • ν p) (c • f p) = c * d * lam⁻¹ := by
    rw [smul_apply, map_smul, hS.conormal_imm p, smul_eq_mul, smul_eq_mul]; ring
  have hdiff_eq : φ v - (d • ν p) (c • f p) = φ (v - c • f p) + (φ - d • ν p) (c • f p) := by
    simp only [map_sub, sub_apply]; ring
  have hdiff_le : φ v - c * d * lam⁻¹ ≤ ε / 2 := by
    rw [← hpair, hdiff_eq]
    have h1 : φ (v - c • f p) ≤ ‖φ‖ * δ := calc
      φ (v - c • f p) ≤ ‖φ (v - c • f p)‖ := Real.le_norm_self _
      _ ≤ ‖φ‖ * ‖v - c • f p‖ := φ.le_opNorm _
      _ = ‖φ‖ * ‖c • f p - v‖ := by rw [norm_sub_rev]
      _ ≤ ‖φ‖ * δ := mul_le_mul_of_nonneg_left hcf_sub.le (norm_nonneg _)
    have h2 : (φ - d • ν p) (c • f p) ≤ δ * (‖v‖ + 1) := calc
      (φ - d • ν p) (c • f p) ≤ ‖(φ - d • ν p) (c • f p)‖ := Real.le_norm_self _
      _ ≤ ‖φ - d • ν p‖ * ‖c • f p‖ := (φ - d • ν p).le_opNorm _
      _ = ‖d • ν p - φ‖ * ‖c • f p‖ := by rw [norm_sub_rev]
      _ ≤ δ * (‖v‖ + 1) := mul_le_mul hdν_sub.le hcf_norm (norm_nonneg _) hδ_pos.le
    nlinarith [hδ_bound, hδ_pos]
  linarith

/-- **Conormal Projective Boundary Characterization**:
The projective accumulation set of the conormal map `ν` of a complete Blaschke-normalized
hyperbolic affine sphere equals both `projectivizeCone {φ | φ ≠ 0 ∧ φ ∈ frontier (openDualCone C)}`
and `frontier (projectivizeCone (openDualCone C))`. -/
theorem cheng_yau_conormal_projective_boundary
    {n : ℕ} (hn : 1 ≤ n) {M V : Type u} [MetricSpace M] [CompleteSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 n) x)] [IsRiemannianManifold (𝓡 n) M]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (hdim : Module.finrank ℝ V = n + 1) {vol : AlternatingMap ℝ V ℝ (Fin (n + 1))} (hvol : vol ≠ 0)
    {C : Set V} (hC : IsSharpConvexCone C) {f : M → V} {ν : M → StrongDual ℝ V} {lam : ℝ}
    (hS : IsHyperbolicAffineSphere n f ν lam) (hB : IsBlaschkeNormalized vol f lam)
    (hasymp : IsAsymptoticToCone C f) :
    projectiveAccumulationSet ν =
        projectivizeCone {φ : StrongDual ℝ V | φ ≠ 0 ∧ φ ∈ frontier (openDualCone C)} ∧
      projectiveAccumulationSet ν = frontier (projectivizeCone (openDualCone C)) := by
  have hdual := cheng_yau_calabi_legendre_duality hn hdim hvol hC hS hB hasymp
  have h1 : projectiveAccumulationSet ν =
      projectivizeCone {φ : StrongDual ℝ V | φ ≠ 0 ∧ φ ∈ frontier (openDualCone C)} := by
    rw [← projectivizeCone_rayAccumulationSet, hdual.dual_asymptotic.rayAccumulationSet_eq]
  refine ⟨h1, h1.trans ?_⟩
  rw [hC.isSharpConvexCone_openDualCone.frontier_projectivizeCone, projectivizeFrontierCone_def]
  ext p; simp only [mem_projectivizeCone_iff, Set.mem_ofPred_eq]
  exact ⟨fun ⟨φ, hφ0, ⟨_, hfr⟩, hmk⟩ ↦ ⟨φ, hφ0, hfr, hmk⟩,
    fun ⟨φ, hφ0, hfr, hmk⟩ ↦ ⟨φ, hφ0, ⟨hφ0, hfr⟩, hmk⟩⟩

/-- **Bidirectional Positive Supporting-Incidence Equivalence**:
A pair `(v, φ)` satisfies `IsPosSupportingFunctionalAt C v φ` if and only if `v ≠ 0`, `φ ≠ 0`, and
`(f p, ν p)` jointly accumulates along positive rays at `(v, φ)` outside every compact set of
`M`. -/
theorem cheng_yau_posSupporting_incidence_iff
    {n : ℕ} (hn : 1 ≤ n) {M V : Type u} [MetricSpace M] [CompleteSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 n) x)] [IsRiemannianManifold (𝓡 n) M]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (hdim : Module.finrank ℝ V = n + 1) {vol : AlternatingMap ℝ V ℝ (Fin (n + 1))} (hvol : vol ≠ 0)
    {C : Set V} (hC : IsSharpConvexCone C) {f : M → V} {ν : M → StrongDual ℝ V} {lam : ℝ}
    (hS : IsHyperbolicAffineSphere n f ν lam) (hB : IsBlaschkeNormalized vol f lam)
    (hasymp : IsAsymptoticToCone C f) (v : V) (φ : StrongDual ℝ V) :
    IsPosSupportingFunctionalAt C v φ ↔
      v ≠ 0 ∧ φ ≠ 0 ∧
        ∀ ⦃U : Set V⦄, U ∈ 𝓝 v → ∀ ⦃W : Set (StrongDual ℝ V)⦄, W ∈ 𝓝 φ →
          ∀ ⦃K : Set M⦄, IsCompact K →
            ∃ p : M, p ∉ K ∧ ∃ c d : ℝ, 0 < c ∧ 0 < d ∧ c • f p ∈ U ∧ d • ν p ∈ W := by
  have hdual := cheng_yau_calabi_legendre_duality hn hdim hvol hC hS hB hasymp
  exact ⟨fun hsupp ↦ ⟨hsupp.1, hsupp.2.1, hdual.joint_supporting_acc hsupp⟩,
    fun ⟨hv0, hφ0, hacc⟩ ↦
      isPosSupportingFunctionalAt_of_cocompact_pos_ray_acc hS hasymp hdual.dual_asymptotic
        hv0 hφ0 hacc⟩

/-- **Bidirectional Full-Cone Supporting-Incidence Equivalence**:
A pair `(v, φ)` satisfies `IsSupportingFunctionalAt C v φ` if and only if `v ≠ 0`, `φ ≠ 0`, and
there exist signs `ε₁, ε₂ ∈ {1, -1}` such that `(f p, ν p)` jointly accumulates along rays of signs
`(ε₁, ε₂)` at `(v, φ)` outside every compact set of `M`. -/
theorem cheng_yau_supporting_incidence_iff
    {n : ℕ} (hn : 1 ≤ n) {M V : Type u} [MetricSpace M] [CompleteSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace (𝓡 n) x)] [IsRiemannianManifold (𝓡 n) M]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (hdim : Module.finrank ℝ V = n + 1) {vol : AlternatingMap ℝ V ℝ (Fin (n + 1))} (hvol : vol ≠ 0)
    {C : Set V} (hC : IsSharpConvexCone C) {f : M → V} {ν : M → StrongDual ℝ V} {lam : ℝ}
    (hS : IsHyperbolicAffineSphere n f ν lam) (hB : IsBlaschkeNormalized vol f lam)
    (hasymp : IsAsymptoticToCone C f) (v : V) (φ : StrongDual ℝ V) :
    IsSupportingFunctionalAt C v φ ↔
      v ≠ 0 ∧ φ ≠ 0 ∧
        ∃ ε₁ ε₂ : ℝ, (ε₁ = 1 ∨ ε₁ = -1) ∧ (ε₂ = 1 ∨ ε₂ = -1) ∧
          ∀ ⦃U : Set V⦄, U ∈ 𝓝 v → ∀ ⦃W : Set (StrongDual ℝ V)⦄, W ∈ 𝓝 φ →
            ∀ ⦃K : Set M⦄, IsCompact K →
              ∃ p : M, p ∉ K ∧ ∃ c d : ℝ, 0 < c ∧ 0 < d ∧
                (ε₁ * c) • f p ∈ U ∧ (ε₂ * d) • ν p ∈ W := by
  have hpos_iff := fun (u : V) (ψ : StrongDual ℝ V) ↦
    cheng_yau_posSupporting_incidence_iff hn hdim hvol hC hS hB hasymp u ψ
  have hneg_acc : ∀ {u : V} {ψ : StrongDual ℝ V} {ε₁ ε₂ : ℝ},
      (ε₁ = 1 ∨ ε₁ = -1) → (ε₂ = 1 ∨ ε₂ = -1) →
      ((∀ ⦃U : Set V⦄, U ∈ 𝓝 (ε₁ • u) → ∀ ⦃W : Set (StrongDual ℝ V)⦄, W ∈ 𝓝 (ε₂ • ψ) →
          ∀ ⦃K : Set M⦄, IsCompact K →
            ∃ p : M, p ∉ K ∧ ∃ c d : ℝ, 0 < c ∧ 0 < d ∧ c • f p ∈ U ∧ d • ν p ∈ W) ↔
        (∀ ⦃U : Set V⦄, U ∈ 𝓝 u → ∀ ⦃W : Set (StrongDual ℝ V)⦄, W ∈ 𝓝 ψ →
          ∀ ⦃K : Set M⦄, IsCompact K →
            ∃ p : M, p ∉ K ∧ ∃ c d : ℝ, 0 < c ∧ 0 < d ∧
              (ε₁ * c) • f p ∈ U ∧ (ε₂ * d) • ν p ∈ W)) := by
    intro u ψ ε₁ ε₂ hε₁ hε₂
    have hε₁_sq : ε₁ * ε₁ = 1 := by rcases hε₁ with rfl | rfl <;> ring
    have hε₂_sq : ε₂ * ε₂ = 1 := by rcases hε₂ with rfl | rfl <;> ring
    refine ⟨fun h U hU W hW K hK ↦ ?_, fun h U hU W hW K hK ↦ ?_⟩
    · obtain ⟨p, hpK, c, d, hc, hd, hcU, hdW⟩ := h
        ((continuous_const_smul ε₁).continuousAt.preimage_mem_nhds
          (by simpa [smul_smul, hε₁_sq] using hU))
        ((continuous_const_smul ε₂).continuousAt.preimage_mem_nhds
          (by simpa [smul_smul, hε₂_sq] using hW)) hK
      exact ⟨p, hpK, c, d, hc, hd, by simpa [mul_smul] using hcU, by simpa [mul_smul] using hdW⟩
    · obtain ⟨p, hpK, c, d, hc, hd, hcU, hdW⟩ := h
        ((continuous_const_smul ε₁).continuousAt.preimage_mem_nhds hU)
        ((continuous_const_smul ε₂).continuousAt.preimage_mem_nhds hW) hK
      exact ⟨p, hpK, c, d, hc, hd,
        by simpa [mem_preimage, smul_smul, ← mul_assoc, hε₁_sq, one_mul] using hcU,
        by simpa [mem_preimage, smul_smul, ← mul_assoc, hε₂_sq, one_mul] using hdW⟩
  refine ⟨fun hsupp ↦ ⟨hsupp.ne_zero_left, hsupp.ne_zero_right, ?_⟩,
    fun ⟨hv0, hφ0, ε₁, ε₂, hε₁, hε₂, hacc⟩ ↦ ?_⟩
  · rcases hsupp with (h1 | h2) | (h3 | h4)
    · exact ⟨1, 1, Or.inl rfl, Or.inl rfl, by simpa using ((hpos_iff v φ).mp h1).2.2⟩
    · exact ⟨1, -1, Or.inl rfl, Or.inr rfl, (hneg_acc (Or.inl rfl) (Or.inr rfl)).mp
        (by simpa using ((hpos_iff v (-φ)).mp h2).2.2)⟩
    · exact ⟨-1, 1, Or.inr rfl, Or.inl rfl, (hneg_acc (Or.inr rfl) (Or.inl rfl)).mp
        (by simpa using ((hpos_iff (-v) φ).mp h3).2.2)⟩
    · exact ⟨-1, -1, Or.inr rfl, Or.inr rfl, (hneg_acc (Or.inr rfl) (Or.inr rfl)).mp
        (by simpa using ((hpos_iff (-v) (-φ)).mp h4).2.2)⟩
  · have hacc' := (hneg_acc hε₁ hε₂).mpr hacc
    rcases hε₁ with rfl | rfl <;> rcases hε₂ with rfl | rfl
    · exact Or.inl (Or.inl ((hpos_iff v φ).mpr ⟨hv0, hφ0, by simpa using hacc'⟩))
    · exact Or.inl (Or.inr ((hpos_iff v (-φ)).mpr
        ⟨hv0, neg_ne_zero.mpr hφ0, by simpa using hacc'⟩))
    · exact Or.inr (Or.inl ((hpos_iff (-v) φ).mpr
        ⟨neg_ne_zero.mpr hv0, hφ0, by simpa using hacc'⟩))
    · exact Or.inr (Or.inr ((hpos_iff (-v) (-φ)).mpr
        ⟨neg_ne_zero.mpr hv0, neg_ne_zero.mpr hφ0, by simpa using hacc'⟩))

end SupportingIncidenceBoundary

/-! ### Benoist–Loftin projective-domain duality and supporting-ray uniqueness -/

section BenoistLoftinCorollaries

/-- Under standard Lean axioms, projective strict-convexity characterization for sharp open convex
cones. -/
theorem IsSharpConvexCone.isStrictlyConvexProjectiveDomain_iff
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {C : Set V} (hC : IsSharpConvexCone C) :
    IsStrictlyConvexProjectiveDomain (projectivizeCone C) ↔ IsStrictlyConvexCone C := by
  refine ⟨fun ⟨C', hSC', hP⟩ ↦ ?_, fun hSC ↦ ⟨C, hSC, rfl⟩⟩
  have hfull : fullCone C = fullCone C' := by
    rw [← hC.fullRadialLift_projectivizeCone, hP, hSC'.1.fullRadialLift_projectivizeCone]
  rcases hC.eq_or_eq_neg_of_fullCone_eq hSC'.1 hfull with rfl | rfl
  · exact hSC'
  · exact hSC'.neg

/-- **Projective-Domain Benoist–Loftin Duality**:
`projectivizeCone C` is strictly convex iff `projectivizeCone (openDualCone C)` is. -/
theorem benoist_loftin_isStrictlyConvexProjectiveDomain_dual_iff
    {n : ℕ} (hn : 1 ≤ n) {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (hdim : Module.finrank ℝ V = n + 1)
    {C : Set V} {Γ : Subgroup (LinearMap.GeneralLinearGroup ℝ V)}
    (hCΓ : IsDivisibleConvexCone C Γ) :
    IsStrictlyConvexProjectiveDomain (projectivizeCone C) ↔
      IsStrictlyConvexProjectiveDomain (projectivizeCone (openDualCone C)) := by
  rw [hCΓ.1.1.isStrictlyConvexProjectiveDomain_iff,
    hCΓ.1.1.isSharpConvexCone_openDualCone.isStrictlyConvexProjectiveDomain_iff]
  exact benoist_loftin_divisible_strict_convexity_iff hn hdim hCΓ

/-- **Unique Positive Supporting Ray**:
For a strictly convex divisible cone `(C, Γ)`, any two positive supporting functionals at the same
nonzero boundary vector differ by a positive scalar multiple. -/
theorem benoist_loftin_unique_posSupportingFunctionalAt_ray
    {n : ℕ} (hn : 1 ≤ n) {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (hdim : Module.finrank ℝ V = n + 1)
    {C : Set V} {Γ : Subgroup (LinearMap.GeneralLinearGroup ℝ V)}
    (hCΓ : IsDivisibleConvexCone C Γ) (hSC : IsStrictlyConvexCone C)
    {v : V} {φ₁ φ₂ : StrongDual ℝ V}
    (h₁ : IsPosSupportingFunctionalAt C v φ₁) (h₂ : IsPosSupportingFunctionalAt C v φ₂) :
    ∃ t : ℝ, 0 < t ∧ φ₁ = t • φ₂ :=
  ((benoist_loftin_divisible_strict_convexity_iff hn hdim hCΓ).mp
    hSC).unique_posSupportingFunctionalAt_ray hCΓ.1.1 h₁ h₂

/-- **Unique Supporting Dual Line**:
For a strictly convex divisible cone `(C, Γ)`, any two supporting functionals of `fullCone C` at
the same nonzero boundary vector span the same one-dimensional dual line. -/
theorem benoist_loftin_unique_supportingFunctionalAt_line
    {n : ℕ} (hn : 1 ≤ n) {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (hdim : Module.finrank ℝ V = n + 1)
    {C : Set V} {Γ : Subgroup (LinearMap.GeneralLinearGroup ℝ V)}
    (hCΓ : IsDivisibleConvexCone C Γ) (hSC : IsStrictlyConvexCone C)
    {v : V} {φ₁ φ₂ : StrongDual ℝ V}
    (h₁ : IsSupportingFunctionalAt C v φ₁) (h₂ : IsSupportingFunctionalAt C v φ₂) :
    ∃ t : ℝ, t ≠ 0 ∧ φ₁ = t • φ₂ :=
  ((benoist_loftin_divisible_strict_convexity_iff hn hdim hCΓ).mp
    hSC).unique_supportingFunctionalAt_line hCΓ.1.1 h₁ h₂

/-- **Non-Divisibility of the 3D Lens Cone**:
By Benoist–Loftin strict-convexity duality, `lensCone3` is not divisible by any subgroup of
`GL(ℝ, ℝ × ℝ × ℝ)`. -/
theorem not_isDivisibleConvexCone_lensCone3
    (Γ : Subgroup (LinearMap.GeneralLinearGroup ℝ (ℝ × ℝ × ℝ))) :
    ¬ IsDivisibleConvexCone lensCone3 Γ := fun hdiv ↦
  not_isStrictlyConvexCone_openDualCone_lensCone3 <|
    (benoist_loftin_divisible_strict_convexity_iff (n := 2) (by decide)
      (by simp [Module.finrank_prod]) hdiv).mp isStrictlyConvexCone_lensCone3

end BenoistLoftinCorollaries

end TauCeti
