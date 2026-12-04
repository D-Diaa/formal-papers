/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.AnalyticMinimalModel.SteinGermRing
public import PaperLib.Geometry.Complex.AlmostComplexHermitian
public import PaperLib.Topology.Maps.ProperFiber
public import Mathlib.Topology.Compactness.SigmaCompact

/-!
# Stein Structures, Holomorphic Hulls, and Tame Families of Stein Manifolds

This module develops the general several-complex-variables theory of `J`-holomorphic hulls, Stein
structures on manifolds, Runge domains, and tame parameter-indexed families `{J_t}_{t ∈ T}` of
complex/Stein structures (all proved under standard Lean axioms `propext`, `Classical.choice`,
`Quot.sound`):

## Main definitions

* `PaperLib.TameSteinFamily.jConvexHull`, `PaperLib.TameSteinFamily.IsJConvex`,
  `PaperLib.TameSteinFamily.jDomainHull`, `PaperLib.TameSteinFamily.IsJRungeDomain`: uniform
  `J`-holomorphic hulls, `J`-convexity, relative hulls in domains, and `J`-Runge domains.
* `PaperLib.TameSteinFamily.IsSteinStructure`: Hausdorff second-countable manifolds equipped with an
  integrable complex structure `J` of complex dimension `n` admitting compact `J`-hulls of compact
  sets, global `J`-holomorphic point separation, and local `J`-holomorphic immersions into `ℂ^n`.
* `PaperLib.TameSteinFamily.IsTameAt`, `PaperLib.TameSteinFamily.IsTameFamily`,
  `PaperLib.TameSteinFamily.familyHullConst`, `PaperLib.TameSteinFamily.familyHull`,
  `PaperLib.TameSteinFamily.IsFamilyConvex`: tame parameter-indexed families `{J_t}_{t ∈ T}` and
  fiberwise `𝒥`-convex hulls in `T × X`.

## Main results

* `PaperLib.TameSteinFamily.image_jConvexHull_eq_jDomainHull`: biholomorphism covariance of
  `J`-convex hulls.
* `PaperLib.TameSteinFamily.exists_compact_nhds_jConvexHull_subset`: compact neighborhood
  separation for `J`-convex hulls on locally compact spaces.
* `PaperLib.TameSteinFamily.isSteinStructure_pi_complex`: `ℂ^n` (`Fin n → ℂ`) is Stein.
* `PaperLib.TameSteinFamily.isTameFamily_iff_isProperMap_familyHullConst`,
  `PaperLib.TameSteinFamily.isTameFamily_iff_isProperOver_familyHullConst`: properness
  characterizations of tame families.
* `PaperLib.TameSteinFamily.isProperOver_familyHull`: stability of `IsProperOver` under
  `familyHull`.
* `PaperLib.TameSteinFamily.isTameFamily_of_runge`: families of biholomorphisms onto `J`-Runge
  domains with open total graph and jointly continuous inverses on the total graph are tame.
* `PaperLib.TameSteinFamily.exists_tame_compact_exhaustion`: existence of normal compact exhaustions
  `K_0 ⊆ K_1 ⊆ ⋯` satisfying `familyHullConst J (K_i) ⊆ Set.univ ×ˢ interior (K_{i+1})` over
  compact Hausdorff parameter spaces `T`.

## References

* F. Forstnerič, *Stein Manifolds and Holomorphic Mappings*, Springer, 2017,
  `doi:10.1007/978-3-319-61058-0`.
* F. Forstnerič, *Oka manifolds*, C. R. Math. Acad. Sci. Paris **347** (2009), 1017–1020,
  `doi:10.1016/j.crma.2009.07.005`.
* F. Forstnerič and J. Prezelj, *Oka's principle for holomorphic submersions with sprays*,
  Math. Ann. **322** (2002), 633–666, `doi:10.1007/s002080100249`.
* M. Gromov, *Oka's principle for holomorphic sections of elliptic bundles*, J. Amer. Math. Soc.
  **2** (1989), 851–897, `doi:10.1090/s0894-0347-1989-1001851-9`.
* R. C. Gunning and H. Rossi, *Analytic Functions of Several Complex Variables*, AMS Chelsea, 2009,
  `doi:10.1090/chel/368`.
-/

public section

namespace PaperLib.TameSteinFamily

open AlmostComplexGeometry ProperFiber Filter Function Set Topology
open scoped ContDiff Manifold

section HullsAndSteinStructures

variable {E H X E' H' Y : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace X] [ChartedSpace H X]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  [TopologicalSpace Y] [ChartedSpace H' Y]

/-- The `J`-holomorphic convex hull `\widehat{K}_J` of a subset `K ⊆ X`, defined as the uniform hull
of `K` with respect to `AlmostComplexGeometry.holomorphicFunctions J`. -/
@[expose]
def jConvexHull (J : AlmostComplexField I X) (K : Set X) : Set X :=
  AlgebraicGeometry.uniformHolomorphicHull (holomorphicFunctions J) K

/-- Definitional unfolding of `jConvexHull`. -/
theorem jConvexHull_def (J : AlmostComplexField I X) (K : Set X) :
    jConvexHull J K = AlgebraicGeometry.uniformHolomorphicHull (holomorphicFunctions J) K :=
  rfl

/-- Pointwise membership characterization of `jConvexHull J K`. -/
theorem mem_jConvexHull_iff {J : AlmostComplexField I X} {K : Set X} {x : X} :
    x ∈ jConvexHull J K ↔
      ∀ f ∈ holomorphicFunctions J, ∀ M : ℝ, (∀ y ∈ K, ‖f y‖ ≤ M) → ‖f x‖ ≤ M :=
  Iff.rfl

theorem subset_jConvexHull (J : AlmostComplexField I X) (K : Set X) :
    K ⊆ jConvexHull J K :=
  AlgebraicGeometry.subset_uniformHolomorphicHull (holomorphicFunctions J) K

theorem jConvexHull_mono {J : AlmostComplexField I X} {K₁ K₂ : Set X} (hK : K₁ ⊆ K₂) :
    jConvexHull J K₁ ⊆ jConvexHull J K₂ :=
  AlgebraicGeometry.uniformHolomorphicHull_mono hK

@[simp]
theorem jConvexHull_idem (J : AlmostComplexField I X) (K : Set X) :
    jConvexHull J (jConvexHull J K) = jConvexHull J K :=
  AlgebraicGeometry.uniformHolomorphicHull_idem (holomorphicFunctions J) K

theorem isClosed_jConvexHull (J : AlmostComplexField I X) (K : Set X) :
    IsClosed (jConvexHull J K) :=
  AlgebraicGeometry.isClosed_uniformHolomorphicHull
    (fun _ hf ↦ continuous_of_mem_holomorphicFunctions hf) K

@[simp]
theorem jConvexHull_empty (J : AlmostComplexField I X) :
    jConvexHull J ∅ = ∅ :=
  AlgebraicGeometry.uniformHolomorphicHull_empty_eq_empty
    ⟨fun _ ↦ 1, const_mem_holomorphicFunctions J 1, 1, one_pos, fun _ ↦ by simp⟩

/-- A subset `K ⊆ X` is *`J`-holomorphically convex* (`IsJConvex J K`) if `jConvexHull J K = K`. -/
@[expose]
def IsJConvex (J : AlmostComplexField I X) (K : Set X) : Prop :=
  jConvexHull J K = K

/-- Definitional unfolding of `IsJConvex`. -/
theorem isJConvex_def (J : AlmostComplexField I X) (K : Set X) :
    IsJConvex J K ↔ jConvexHull J K = K :=
  Iff.rfl

theorem isJConvex_jConvexHull (J : AlmostComplexField I X) (K : Set X) :
    IsJConvex J (jConvexHull J K) :=
  jConvexHull_idem J K

theorem isJConvex_empty (J : AlmostComplexField I X) :
    IsJConvex J ∅ :=
  jConvexHull_empty J

/-- Relative `J`-holomorphic hull of `L ⊆ Ω` inside a domain `Ω ⊆ X`, formed with respect to all
functions `g : X → ℂ` that are `J`-holomorphic on `Ω`. -/
@[expose]
def jDomainHull (J : AlmostComplexField I X) (Ω L : Set X) : Set X :=
  {x ∈ Ω | ∀ g : X → ℂ,
    IsJHolomorphicOn J (AlmostComplexField.ofComplexManifold ℂ ℂ) g Ω →
    ∀ M : ℝ, (∀ y ∈ L, ‖g y‖ ≤ M) → ‖g x‖ ≤ M}

/-- Definitional unfolding of `jDomainHull`. -/
theorem jDomainHull_def (J : AlmostComplexField I X) (Ω L : Set X) :
    jDomainHull J Ω L =
      {x ∈ Ω | ∀ g : X → ℂ,
        IsJHolomorphicOn J (AlmostComplexField.ofComplexManifold ℂ ℂ) g Ω →
        ∀ M : ℝ, (∀ y ∈ L, ‖g y‖ ≤ M) → ‖g x‖ ≤ M} :=
  rfl

/-- An open domain `Ω ⊆ X` is *`J`-Runge* in `(X, J)` if for every compact subset `L ⊆ Ω`, its
hull inside `Ω` agrees with its ambient hull `jConvexHull J L` in `X`. -/
@[expose]
def IsJRungeDomain (J : AlmostComplexField I X) (Ω : Set X) : Prop :=
  IsOpen Ω ∧ ∀ L : Set X, IsCompact L → L ⊆ Ω → jDomainHull J Ω L = jConvexHull J L

/-- Definitional unfolding of `IsJRungeDomain`. -/
theorem isJRungeDomain_def (J : AlmostComplexField I X) (Ω : Set X) :
    IsJRungeDomain J Ω ↔
      IsOpen Ω ∧ ∀ L : Set X, IsCompact L → L ⊆ Ω → jDomainHull J Ω L = jConvexHull J L :=
  Iff.rfl

/-- Covariance of hulls under a `(J, J')`-biholomorphism `Φ : X → Ω ⊆ Y` from `X` onto an open set
`Ω ⊆ Y`: `Φ '' jConvexHull J K = jDomainHull J' Ω (Φ '' K)`. -/
theorem image_jConvexHull_eq_jDomainHull {J : AlmostComplexField I X} {J' : AlmostComplexField I' Y}
    {Φ : X → Y} {Ω : Set Y}
    (hΦ : IsJBiholomorphOn J J' Φ Set.univ Ω) (K : Set X) :
    Φ '' jConvexHull J K = jDomainHull J' Ω (Φ '' K) := by
  rcases hΦ with ⟨_, hΩ_open, hΦ_maps, hΦ_on, Ψ, hΨ_maps, hΨ_on, hleft, hright⟩
  ext w
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨hΦ_maps (mem_univ x), fun g hg M hM ↦ ?_⟩
    have hgΦ_on : IsJHolomorphicOn J (AlmostComplexField.ofComplexManifold ℂ ℂ) (g ∘ Φ) Set.univ :=
      hg.comp hΦ_on hΦ_maps
    have hgΦ : g ∘ Φ ∈ holomorphicFunctions J := by
      rw [mem_holomorphicFunctions_iff, isJHolomorphic_def]
      have h := (isJHolomorphicOn_iff_at_of_isOpen isOpen_univ).mp hgΦ_on
      exact fun z ↦ h z (mem_univ z)
    exact hx (g ∘ Φ) hgΦ M fun y hy ↦ hM (Φ y) ⟨y, hy, rfl⟩
  · rintro ⟨hwΩ, hw⟩
    refine ⟨Ψ w, fun f hf M hM ↦ ?_, hright w hwΩ⟩
    have hf_on : IsJHolomorphicOn J (AlmostComplexField.ofComplexManifold ℂ ℂ) f Set.univ :=
      (isJHolomorphicOn_iff_at_of_isOpen isOpen_univ).mpr fun z _ ↦ hf z
    have hfΨ : IsJHolomorphicOn J' (AlmostComplexField.ofComplexManifold ℂ ℂ) (f ∘ Ψ) Ω :=
      hf_on.comp hΨ_on hΨ_maps
    refine hw (f ∘ Ψ) hfΨ M ?_
    rintro _ ⟨y, hyK, rfl⟩
    change ‖f (Ψ (Φ y))‖ ≤ M
    rw [hleft y (mem_univ y)]
    exact hM y hyK

/-- **Compact neighborhood hull separation**: if `X` is locally compact and every compact subset of
`X` has compact `J`-convex hull, then for every compact `C ⊆ X` and open `U ⊆ X` with
`jConvexHull J C ⊆ U`, there exists a compact set `L ⊆ U` such that `C ⊆ interior L` (indeed
`jConvexHull J C ⊆ interior L`) and `jConvexHull J L ⊆ U`. -/
theorem exists_compact_nhds_jConvexHull_subset [LocallyCompactSpace X]
    {J : AlmostComplexField I X} (hhull : ∀ K : Set X, IsCompact K → IsCompact (jConvexHull J K))
    {C U : Set X} (hC : IsCompact C) (hU : IsOpen U) (hCU : jConvexHull J C ⊆ U) :
    ∃ L : Set X, IsCompact L ∧ L ⊆ U ∧ jConvexHull J C ⊆ interior L ∧ jConvexHull J L ⊆ U := by
  have hHC : IsCompact (jConvexHull J C) := hhull C hC
  have hloc : ∀ x ∈ jConvexHull J C, ∃ S : Set X, x ∈ interior S ∧ S ⊆ U ∧ IsCompact S := by
    intro x hx
    rcases local_compact_nhds (hU.mem_nhds (hCU hx)) with ⟨S, hS_nhds, hSU, hS_comp⟩
    exact ⟨S, mem_interior_iff_mem_nhds.mpr hS_nhds, hSU, hS_comp⟩
  choose! S hxS hSU hS_comp using hloc
  rcases hHC.elim_nhds_subcover (fun x ↦ interior (S x))
      (fun x hx ↦ isOpen_interior.mem_nhds (hxS x hx)) with ⟨F, hF_sub, hF_cov⟩
  let M : Set X := ⋃ x ∈ F, S x
  have hM_comp : IsCompact M := F.isCompact_biUnion fun x hx ↦ hS_comp x (hF_sub x hx)
  have hM_sub : M ⊆ U := iUnion₂_subset fun x hx ↦ hSU x (hF_sub x hx)
  have hHC_intM : jConvexHull J C ⊆ interior M :=
    hF_cov.trans (iUnion₂_subset fun x hx ↦ interior_mono (subset_biUnion_of_mem hx))
  let Q : Set X := jConvexHull J M \ U
  have hQ_comp : IsCompact Q := (hhull M hM_comp).diff hU
  have hsep : ∀ y ∈ Q, ∃ (f : X → ℂ) (c : ℝ),
      f ∈ holomorphicFunctions J ∧ (∀ x ∈ jConvexHull J C, ‖f x‖ < c) ∧ c < ‖f y‖ := by
    intro y ⟨_, hyU⟩
    have hy_not : y ∉ jConvexHull J C := fun hyC ↦ hyU (hCU hyC)
    rw [mem_jConvexHull_iff] at hy_not
    simp only [not_forall] at hy_not
    rcases hy_not with ⟨f, hf, B, hB_le, hB_gt⟩
    replace hB_gt : B < ‖f y‖ := lt_of_not_ge hB_gt
    refine ⟨f, (B + ‖f y‖) / 2, hf, fun x hxC ↦ ?_, by linarith⟩
    have hxB : ‖f x‖ ≤ B := hxC f hf B hB_le
    linarith
  choose! f c hf hfc_lt hcf_gt using hsep
  have hW_open : ∀ y ∈ Q, IsOpen {z : X | c y < ‖f y z‖} := fun y hy ↦
    isOpen_lt continuous_const (continuous_of_mem_holomorphicFunctions (hf y hy)).norm
  rcases hQ_comp.elim_nhds_subcover (fun y ↦ {z : X | c y < ‖f y z‖})
      (fun y hy ↦ (hW_open y hy).mem_nhds (hcf_gt y hy)) with ⟨s, hsQ, hQ_cov⟩
  let L : Set X := M ∩ ⋂ y ∈ s, {z : X | ‖f y z‖ ≤ c y}
  have hL_closed_sub : IsClosed (⋂ y ∈ s, {z : X | ‖f y z‖ ≤ c y}) :=
    isClosed_biInter fun y hy ↦
      isClosed_le (continuous_of_mem_holomorphicFunctions (hf y (hsQ y hy))).norm continuous_const
  have hL_comp : IsCompact L := hM_comp.inter_right hL_closed_sub
  have hL_sub_U : L ⊆ U := inter_subset_left.trans hM_sub
  let G : Set X := interior M ∩ ⋂ y ∈ s, {z : X | ‖f y z‖ < c y}
  have hG_open : IsOpen G :=
    isOpen_interior.inter <| isOpen_biInter_finset fun y hy ↦
      isOpen_lt (continuous_of_mem_holomorphicFunctions (hf y (hsQ y hy))).norm continuous_const
  have hG_sub_L : G ⊆ L := by
    intro z ⟨hzM, hzs⟩
    refine ⟨interior_subset hzM, mem_iInter₂.mpr fun y hy ↦ ?_⟩
    have hlt : ‖f y z‖ < c y := mem_iInter₂.mp hzs y hy
    exact hlt.le
  have hHC_G : jConvexHull J C ⊆ G := fun z hz ↦
    ⟨hHC_intM hz, mem_iInter₂.mpr fun y hy ↦ hfc_lt y (hsQ y hy) z hz⟩
  have hHC_intL : jConvexHull J C ⊆ interior L :=
    hHC_G.trans (interior_maximal hG_sub_L hG_open)
  refine ⟨L, hL_comp, hL_sub_U, hHC_intL, fun z hzL ↦ ?_⟩
  by_contra hzU
  have hzQ : z ∈ Q := ⟨jConvexHull_mono inter_subset_left hzL, hzU⟩
  rcases mem_iUnion₂.mp (hQ_cov hzQ) with ⟨y, hys, hcy⟩
  have hle : ‖f y z‖ ≤ c y :=
    hzL (f y) (hf y (hsQ y hys)) (c y) fun x hxL ↦ mem_iInter₂.mp hxL.2 y hys
  exact not_lt_of_ge hle hcy

/-- `J : AlmostComplexField I X` is a *Stein structure of complex dimension `n`* on `X` if `X` is
Hausdorff and second countable, `J` is an integrable complex structure of complex dimension `n`,
compact subsets of `X` have compact `J`-convex hulls, `𝒪(X, J)` separates points of `X`, and every
point admits global `J`-holomorphic coordinates into `ℂ^n` with injective differential. -/
structure IsSteinStructure (n : ℕ) (J : AlmostComplexField I X) : Prop where
  /-- Hausdorff topology on `X`. -/
  t2 : T2Space X
  /-- Second-countable topology on `X`. -/
  secondCountable : SecondCountableTopology X
  /-- Integrable complex structure of complex dimension `n`. -/
  isComplexStructure : IsComplexStructure n J
  /-- Holomorphic convexity: compact subsets have compact `J`-hulls. -/
  isCompact_jConvexHull : ∀ K : Set X, IsCompact K → IsCompact (jConvexHull J K)
  /-- Point separation by global `J`-holomorphic functions. -/
  separatesPoints : (holomorphicFunctions J).SeparatesPoints
  /-- Global `J`-holomorphic immersions into `Fin n → ℂ` around every point. -/
  exists_immersive_coords :
    ∀ x : X, ∃ Φ : X → (Fin n → ℂ),
      IsJHolomorphic J (AlmostComplexField.ofComplexManifold (Fin n → ℂ) (Fin n → ℂ)) Φ ∧
        Function.Injective (mfderiv I 𝓘(ℝ, Fin n → ℂ) Φ x)

/-- Unfolding characterization of `IsSteinStructure`. -/
theorem isSteinStructure_iff (n : ℕ) (J : AlmostComplexField I X) :
    IsSteinStructure n J ↔
      T2Space X ∧ SecondCountableTopology X ∧ IsComplexStructure n J ∧
        (∀ K : Set X, IsCompact K → IsCompact (jConvexHull J K)) ∧
        (holomorphicFunctions J).SeparatesPoints ∧
        (∀ x : X, ∃ Φ : X → (Fin n → ℂ),
          IsJHolomorphic J (AlmostComplexField.ofComplexManifold (Fin n → ℂ) (Fin n → ℂ)) Φ ∧
            Function.Injective (mfderiv I 𝓘(ℝ, Fin n → ℂ) Φ x)) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5, h.6⟩,
    fun ⟨h1, h2, h3, h4, h5, h6⟩ ↦ ⟨h1, h2, h3, h4, h5, h6⟩⟩

/-- Complex affine space `ℂ^n` (`Fin n → ℂ`) carries a canonical Stein structure of complex
dimension `n`. -/
theorem isSteinStructure_pi_complex (n : ℕ) :
    IsSteinStructure n (AlmostComplexField.ofComplexManifold (Fin n → ℂ) (Fin n → ℂ)) := by
  have hstein := AlgebraicGeometry.isSteinManifold_pi_complex n
  have hhol_eq :
      holomorphicFunctions (AlmostComplexField.ofComplexManifold (Fin n → ℂ) (Fin n → ℂ)) =
        AlgebraicGeometry.globalHolomorphicFunctions (Fin n → ℂ) (Fin n → ℂ) := by
    rw [holomorphicFunctions_ofComplexManifold_eq, AlgebraicGeometry.globalHolomorphicFunctions_def]
  refine
    { t2 := inferInstance
      secondCountable := inferInstance
      isComplexStructure := isComplexStructure_pi_complex n
      isCompact_jConvexHull := fun K hK ↦ by
        rw [jConvexHull_def, hhol_eq]
        exact hstein.isCompact_uniformHolomorphicHull K hK
      separatesPoints := by
        rw [hhol_eq]
        exact hstein.separatesPoints
      exists_immersive_coords := fun x ↦
        ⟨id, isJHolomorphic_id _, by rw [mfderiv_id]; exact Function.injective_id⟩ }

end HullsAndSteinStructures

section TameFamilies

variable {T E H X : Type*} [TopologicalSpace T]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace X] [ChartedSpace H X]

/-- A family `J : T → AlmostComplexField I X` is *tame at `t₀ : T`* if for every compact subset
`K ⊆ X` and every open set `U ⊆ X` containing `jConvexHull (J t₀) K`, we have
`jConvexHull (J t) K ⊆ U` for all `t` in a neighborhood of `t₀` in `T`. -/
@[expose]
def IsTameAt (J : T → AlmostComplexField I X) (t₀ : T) : Prop :=
  ∀ (K U : Set X), IsCompact K → IsOpen U → jConvexHull (J t₀) K ⊆ U →
    ∀ᶠ t in 𝓝 t₀, jConvexHull (J t) K ⊆ U

/-- Definitional unfolding of `IsTameAt`. -/
theorem isTameAt_def (J : T → AlmostComplexField I X) (t₀ : T) :
    IsTameAt J t₀ ↔
      ∀ (K U : Set X), IsCompact K → IsOpen U → jConvexHull (J t₀) K ⊆ U →
        ∀ᶠ t in 𝓝 t₀, jConvexHull (J t) K ⊆ U :=
  Iff.rfl

/-- A family `J : T → AlmostComplexField I X` is *tame* on `T` if it is tame at every `t₀ : T`. -/
@[expose]
def IsTameFamily (J : T → AlmostComplexField I X) : Prop :=
  ∀ t₀ : T, IsTameAt J t₀

/-- Definitional unfolding of `IsTameFamily`. -/
theorem isTameFamily_def (J : T → AlmostComplexField I X) :
    IsTameFamily J ↔ ∀ t₀ : T, IsTameAt J t₀ :=
  Iff.rfl

/-- Equivalence between `IsTameFamily J` and upper hemicontinuity of `t ↦ jConvexHull (J t) K` for
every compact `K ⊆ X`. -/
theorem isTameFamily_iff_upperHemicontinuous (J : T → AlmostComplexField I X) :
    IsTameFamily J ↔
      ∀ K : Set X, IsCompact K → UpperHemicontinuous (fun t ↦ jConvexHull (J t) K) := by
  simp_rw [isTameFamily_def, isTameAt_def, upperHemicontinuous_iff_open]
  exact ⟨fun h K hK t₀ U hU hsub ↦ h t₀ K U hK hU hsub,
    fun h t₀ K U hK hU hsub ↦ h K hK t₀ U hU hsub⟩

/-- Any constant family `fun _ : T ↦ J₀` is tame. -/
theorem isTameFamily_const (J₀ : AlmostComplexField I X) :
    IsTameFamily (fun _ : T ↦ J₀) :=
  fun _ _ _ _ _ hsub ↦ Filter.Eventually.of_forall fun _ ↦ hsub

/-- Family hull `\widehat{K}_{\mathcal{J}} = \bigcup_{t \in T} \{t\} \times \widehat{K}_{J_t} ⊆
T × X` of a fixed subset `K ⊆ X`. -/
@[expose]
def familyHullConst (J : T → AlmostComplexField I X) (K : Set X) : Set (T × X) :=
  fiberGraph (fun t ↦ jConvexHull (J t) K)

omit [TopologicalSpace T] in
/-- Definitional unfolding of `familyHullConst`. -/
theorem familyHullConst_def (J : T → AlmostComplexField I X) (K : Set X) :
    familyHullConst J K = {p : T × X | p.2 ∈ jConvexHull (J p.1) K} :=
  rfl

/-- Family hull `\widehat{K}_{\mathcal{J}} = \{(t, x) \in T × X : x \in
(\widehat{K_t})_{J_t}\}` of a subset `K ⊆ T × X`. -/
@[expose]
def familyHull (J : T → AlmostComplexField I X) (K : Set (T × X)) : Set (T × X) :=
  fiberGraph (fun t ↦ jConvexHull (J t) (fiberSlice K t))

omit [TopologicalSpace T] in
/-- Definitional unfolding of `familyHull`. -/
theorem familyHull_def (J : T → AlmostComplexField I X) (K : Set (T × X)) :
    familyHull J K = {p : T × X | p.2 ∈ jConvexHull (J p.1) (fiberSlice K p.1)} :=
  rfl

omit [TopologicalSpace T] in
/-- For any `K ⊆ X`, `familyHullConst J K` coincides with `familyHull J (Set.univ ×ˢ K)`. -/
@[simp]
theorem familyHull_univ_prod (J : T → AlmostComplexField I X) (K : Set X) :
    familyHull J (Set.univ ×ˢ K) = familyHullConst J K := by
  ext ⟨t, x⟩
  simp [familyHull_def, familyHullConst_def, fiberSlice_prod_of_mem]

omit [TopologicalSpace T] in
theorem subset_familyHull (J : T → AlmostComplexField I X) (K : Set (T × X)) :
    K ⊆ familyHull J K :=
  fun ⟨t, _⟩ hp ↦ subset_jConvexHull (J t) (fiberSlice K t) hp

omit [TopologicalSpace T] in
@[simp]
theorem familyHull_idem (J : T → AlmostComplexField I X) (K : Set (T × X)) :
    familyHull J (familyHull J K) = familyHull J K := by
  ext ⟨t, x⟩
  simp [familyHull, fiberSlice_fiberGraph]

/-- A subset `K ⊆ T × X` is *`𝒥`-convex* (`IsFamilyConvex J K`) if `K` is proper over `T` and
`familyHull J K = K`. -/
@[expose]
def IsFamilyConvex (J : T → AlmostComplexField I X) (K : Set (T × X)) : Prop :=
  IsProperOver K ∧ familyHull J K = K

/-- Definitional unfolding of `IsFamilyConvex`. -/
theorem isFamilyConvex_def (J : T → AlmostComplexField I X) (K : Set (T × X)) :
    IsFamilyConvex J K ↔ IsProperOver K ∧ familyHull J K = K :=
  Iff.rfl

theorem isFamilyConvex_empty (J : T → AlmostComplexField I X) :
    IsFamilyConvex J ∅ := by
  refine ⟨isProperOver_empty, ?_⟩
  ext ⟨t, x⟩
  simp [familyHull_def]

/-- **Proper-projection characterization of tameness**: when every `J t` has compact hulls of
compact sets, `J` is tame if and only if for every compact `K ⊆ X` the first projection
`familyHullConst J K → T` is a proper map. -/
theorem isTameFamily_iff_isProperMap_familyHullConst {J : T → AlmostComplexField I X}
    (hhull : ∀ (t : T) (K : Set X), IsCompact K → IsCompact (jConvexHull (J t) K)) :
    IsTameFamily J ↔
      ∀ K : Set X, IsCompact K → IsProperMap (fun p : familyHullConst J K ↦ p.1.1) := by
  rw [isTameFamily_iff_upperHemicontinuous]
  refine forall₂_congr fun K hK ↦ ?_
  rw [familyHullConst, isProperMap_fst_fiberGraph_iff, and_iff_right (fun t ↦ hhull t K hK)]

/-- Over a Hausdorff fiber `X` where every `J t` has compact hulls of compact sets, `J` is tame if
and only if `familyHullConst J K` is proper over `T` for every compact `K ⊆ X`. -/
theorem isTameFamily_iff_isProperOver_familyHullConst [T2Space X] {J : T → AlmostComplexField I X}
    (hhull : ∀ (t : T) (K : Set X), IsCompact K → IsCompact (jConvexHull (J t) K)) :
    IsTameFamily J ↔
      ∀ K : Set X, IsCompact K → IsProperOver (familyHullConst J K) := by
  rw [isTameFamily_iff_upperHemicontinuous]
  refine forall₂_congr fun K hK ↦ ?_
  rw [familyHullConst, isProperOver_fiberGraph_iff, and_iff_right (fun t ↦ hhull t K hK)]

/-- **Stability of proper subsets under `𝒥`-convex hulls**: if `X` is locally compact Hausdorff,
every `J t` has compact hulls of compact sets, `J` is tame, and `K ⊆ T × X` is proper over `T`,
then `familyHull J K` is proper over `T` (and hence `IsFamilyConvex J (familyHull J K)`). -/
theorem isProperOver_familyHull [T2Space X] [LocallyCompactSpace X]
    {J : T → AlmostComplexField I X}
    (hhull : ∀ (t : T) (C : Set X), IsCompact C → IsCompact (jConvexHull (J t) C))
    (htame : IsTameFamily J) {K : Set (T × X)} (hK : IsProperOver K) :
    IsProperOver (familyHull J K) := by
  rw [familyHull, isProperOver_fiberGraph_iff]
  refine ⟨fun t ↦ hhull t (fiberSlice K t) (hK.isCompact_fiberSlice t), ?_⟩
  rw [upperHemicontinuous_iff_open]
  intro t₀ U hU hsub
  rcases exists_compact_nhds_jConvexHull_subset (hhull t₀) (hK.isCompact_fiberSlice t₀) hU hsub with
    ⟨L, hL_comp, _, hKt₀_intL, hHL_U⟩
  have hK_L : ∀ᶠ t in 𝓝 t₀, fiberSlice K t ⊆ interior L :=
    (upperHemicontinuous_iff_open.mp hK.upperHemicontinuous_fiberSlice) t₀ (interior L)
      isOpen_interior ((subset_jConvexHull (J t₀) _).trans hKt₀_intL)
  have htame_L : ∀ᶠ t in 𝓝 t₀, jConvexHull (J t) L ⊆ U :=
    htame t₀ L U hL_comp hU hHL_U
  filter_upwards [hK_L, htame_L] with t htK htL
  exact (jConvexHull_mono (htK.trans interior_subset)).trans htL

/-- **Families of `J`-Runge domains are tame**: if `(X, J₀)` is locally compact with compact
`J₀`-hulls of compact sets, `{Ω_t ⊆ X}_{t ∈ T}` has open total graph `fiberGraph Ω ⊆ T × X` of
`J₀`-Runge domains, and `{Φ_t : (X, J_t) → (Ω_t, J₀|_{Ω_t})}_{t ∈ T}` is a continuous family of
biholomorphisms whose inverses `Ψ_t : Ω_t → X` are jointly continuous on `fiberGraph Ω`, then the
family `J = {J_t}_{t ∈ T}` is tame. -/
theorem isTameFamily_of_runge [LocallyCompactSpace X]
    {J₀ : AlmostComplexField I X}
    (hhull₀ : ∀ C : Set X, IsCompact C → IsCompact (jConvexHull J₀ C))
    {J : T → AlmostComplexField I X} {Ω : T → Set X} {Φ Ψ : T → X → X}
    (hΦ_cont : Continuous (Function.uncurry Φ))
    (hΩ_open : IsOpen (fiberGraph Ω))
    (hΨ_cont : ContinuousOn (Function.uncurry Ψ) (fiberGraph Ω))
    (hrunge : ∀ t : T, IsJRungeDomain J₀ (Ω t))
    (hbihol : ∀ t : T,
      MapsTo (Φ t) Set.univ (Ω t) ∧
        IsJHolomorphicOn (J t) J₀ (Φ t) Set.univ ∧
        MapsTo (Ψ t) (Ω t) Set.univ ∧
        IsJHolomorphicOn J₀ (J t) (Ψ t) (Ω t) ∧
        (∀ x : X, Ψ t (Φ t x) = x) ∧ (∀ y ∈ Ω t, Φ t (Ψ t y) = y)) :
    IsTameFamily J := by
  intro t₀ K U hK hU hKU
  have hbihol' : ∀ t : T, IsJBiholomorphOn (J t) J₀ (Φ t) Set.univ (Ω t) := fun t ↦
    let ⟨h2, h3, h4, h5, h6, h7⟩ := hbihol t
    ⟨isOpen_univ, (hrunge t).1, h2, h3, Ψ t, h4, h5, fun x _ ↦ h6 x, h7⟩
  have heq_hull : ∀ t : T, jConvexHull (J t) K = Ψ t '' jConvexHull J₀ (Φ t '' K) := by
    intro t
    have hΦt_cont : Continuous (Φ t) := hΦ_cont.comp (Continuous.prodMk_right t)
    have hKt_comp : IsCompact (Φ t '' K) := hK.image hΦt_cont
    have hKt_sub : Φ t '' K ⊆ Ω t := by
      rintro _ ⟨x, _, rfl⟩
      exact (hbihol t).1 (mem_univ x)
    have himg := image_jConvexHull_eq_jDomainHull (hbihol' t) K
    rw [(hrunge t).2 (Φ t '' K) hKt_comp hKt_sub] at himg
    ext x
    constructor
    · intro hx
      have hΦx : Φ t x ∈ jConvexHull J₀ (Φ t '' K) := himg ▸ ⟨x, hx, rfl⟩
      exact ⟨Φ t x, hΦx, (hbihol t).2.2.2.2.1 x⟩
    · rintro ⟨y, hy, rfl⟩
      rcases himg.symm ▸ hy with ⟨z, hz, hzy⟩
      have hΨy : Ψ t y = z := by
        rw [← hzy, (hbihol t).2.2.2.2.1 z]
      rwa [hΨy]
  let H₀ : Set X := jConvexHull J₀ (Φ t₀ '' K)
  have hΦt₀_cont : Continuous (Φ t₀) := hΦ_cont.comp (Continuous.prodMk_right t₀)
  have hKt₀_sub : Φ t₀ '' K ⊆ Ω t₀ := by
    rintro _ ⟨x, _, rfl⟩
    exact (hbihol t₀).1 (mem_univ x)
  have hH₀_comp : IsCompact H₀ := hhull₀ (Φ t₀ '' K) (hK.image hΦt₀_cont)
  have hH₀_sub_Ω : H₀ ⊆ Ω t₀ := by
    intro y hy
    change y ∈ jConvexHull J₀ (Φ t₀ '' K) at hy
    rw [← (hrunge t₀).2 (Φ t₀ '' K) (hK.image hΦt₀_cont) hKt₀_sub] at hy
    exact hy.1
  have hΨ_sub : ∀ y ∈ H₀, (t₀, y) ∈ fiberGraph Ω ∩ Function.uncurry Ψ ⁻¹' U := by
    intro y hy
    refine ⟨hH₀_sub_Ω hy, ?_⟩
    change Ψ t₀ y ∈ U
    apply hKU
    rw [heq_hull t₀]
    exact ⟨y, hy, rfl⟩
  have hΨU_open : IsOpen (fiberGraph Ω ∩ Function.uncurry Ψ ⁻¹' U) :=
    hΨ_cont.isOpen_inter_preimage hΩ_open hU
  have hpt : ∀ y ∈ H₀, ∃ (W₁ : Set T) (B₁ : Set X),
      IsOpen W₁ ∧ t₀ ∈ W₁ ∧ IsOpen B₁ ∧ y ∈ B₁ ∧
        W₁ ×ˢ B₁ ⊆ fiberGraph Ω ∩ Function.uncurry Ψ ⁻¹' U := by
    intro y hy
    rcases isOpen_prod_iff.mp hΨU_open t₀ y (hΨ_sub y hy) with
      ⟨W₁, B₁, hW₁, hB₁, htW₁, hyB₁, hsub⟩
    exact ⟨W₁, B₁, hW₁, htW₁, hB₁, hyB₁, hsub⟩
  choose! W₁ B₁ hW₁ htW₁ hB₁ hyB₁ hWB₁ using hpt
  rcases hH₀_comp.elim_nhds_subcover B₁ (fun y hy ↦ (hB₁ y hy).mem_nhds (hyB₁ y hy)) with
    ⟨s₁, hs₁, hcov₁⟩
  let W_Ψ : Set T := ⋂ y ∈ s₁, W₁ y
  let V_Ω : Set X := ⋃ y ∈ s₁, B₁ y
  have hW_Ψ_open : IsOpen W_Ψ := isOpen_biInter_finset fun y hy ↦ hW₁ y (hs₁ y hy)
  have ht₀_W_Ψ : t₀ ∈ W_Ψ := mem_iInter₂.mpr fun y hy ↦ htW₁ y (hs₁ y hy)
  have hV_Ω_open : IsOpen V_Ω := isOpen_biUnion fun y hy ↦ hB₁ y (hs₁ y hy)
  rcases exists_compact_nhds_jConvexHull_subset hhull₀ (hK.image hΦt₀_cont) hV_Ω_open hcov₁ with
    ⟨L, hL_comp, _, hKt₀_intL, hHL_V⟩
  have hΦ_open : IsOpen (Function.uncurry Φ ⁻¹' interior L) := isOpen_interior.preimage hΦ_cont
  have hΦ_sub : ∀ x ∈ K, (t₀, x) ∈ Function.uncurry Φ ⁻¹' interior L := fun x hx ↦
    hKt₀_intL (subset_jConvexHull J₀ _ ⟨x, hx, rfl⟩)
  have hpt₂ : ∀ x ∈ K, ∃ (W₂ : Set T) (B₂ : Set X),
      IsOpen W₂ ∧ t₀ ∈ W₂ ∧ IsOpen B₂ ∧ x ∈ B₂ ∧
        W₂ ×ˢ B₂ ⊆ Function.uncurry Φ ⁻¹' interior L := by
    intro x hx
    rcases isOpen_prod_iff.mp hΦ_open t₀ x (hΦ_sub x hx) with ⟨W₂, B₂, hW₂, hB₂, htW₂, hxB₂, hsub⟩
    exact ⟨W₂, B₂, hW₂, htW₂, hB₂, hxB₂, hsub⟩
  choose! W₂ B₂ hW₂ htW₂ hB₂ hxB₂ hWB₂ using hpt₂
  rcases hK.elim_nhds_subcover B₂ (fun x hx ↦ (hB₂ x hx).mem_nhds (hxB₂ x hx)) with
    ⟨s₂, hs₂, hcov₂⟩
  let W_Φ : Set T := ⋂ x ∈ s₂, W₂ x
  have hW_Φ_open : IsOpen W_Φ := isOpen_biInter_finset fun x hx ↦ hW₂ x (hs₂ x hx)
  have ht₀_W_Φ : t₀ ∈ W_Φ := mem_iInter₂.mpr fun x hx ↦ htW₂ x (hs₂ x hx)
  filter_upwards [hW_Ψ_open.mem_nhds ht₀_W_Ψ, hW_Φ_open.mem_nhds ht₀_W_Φ] with t htΨ htΦ
  rw [heq_hull t]
  rintro _ ⟨y, hy, rfl⟩
  have hΦtK_L : Φ t '' K ⊆ L := by
    rintro _ ⟨x, hxK, rfl⟩
    rcases mem_iUnion₂.mp (hcov₂ hxK) with ⟨x₁, hx₁s, hxx₁⟩
    have hmem : (t, x) ∈ Function.uncurry Φ ⁻¹' interior L :=
      hWB₂ x₁ (hs₂ x₁ hx₁s) ⟨mem_iInter₂.mp htΦ x₁ hx₁s, hxx₁⟩
    exact interior_subset hmem
  have hyV : y ∈ V_Ω := hHL_V (jConvexHull_mono hΦtK_L hy)
  rcases mem_iUnion₂.mp hyV with ⟨y₁, hy₁s, hyy₁⟩
  have hmemΨ : (t, y) ∈ fiberGraph Ω ∩ Function.uncurry Ψ ⁻¹' U :=
    hWB₁ y₁ (hs₁ y₁ hy₁s) ⟨mem_iInter₂.mp htΨ y₁ hy₁s, hyy₁⟩
  exact hmemΨ.2

/-- **Normal compact exhaustion for a tame family over a compact parameter space**: if `T` is
compact Hausdorff, `X` is locally compact, Hausdorff, and σ-compact (in particular second-countable
locally compact), and `J` is a tame family whose fibers have compact hulls of compact sets, then `X`
admits a sequence of compact subsets `K : ℕ → Set X` exhausting `X` (`⋃ i, K i = Set.univ`) such
that `K i ⊆ interior (K (i + 1))` and `familyHullConst J (K i) ⊆ Set.univ ×ˢ interior (K (i + 1))`
for every `i : ℕ`. -/
theorem exists_tame_compact_exhaustion [CompactSpace T] [T2Space T]
    [T2Space X] [LocallyCompactSpace X] [SigmaCompactSpace X]
    {J : T → AlmostComplexField I X}
    (hhull : ∀ (t : T) (C : Set X), IsCompact C → IsCompact (jConvexHull (J t) C))
    (htame : IsTameFamily J) :
    ∃ K : ℕ → Set X,
      (∀ i, IsCompact (K i)) ∧
      (⋃ i, K i) = Set.univ ∧
      (∀ i, K i ⊆ interior (K (i + 1))) ∧
      (∀ i, familyHullConst J (K i) ⊆ Set.univ ×ˢ interior (K (i + 1))) := by
  let E₀ : CompactExhaustion X := CompactExhaustion.choice X
  have hstep : ∀ C : {S : Set X // IsCompact S}, ∀ i : ℕ,
      ∃ C' : Set X, IsCompact C' ∧
        ((Prod.snd '' familyHullConst J C.1 ∪ C.1) ∪ E₀ (i + 1)) ⊆ interior C' := by
    intro C i
    have hprop : IsProperOver (familyHullConst J C.1) :=
      (isTameFamily_iff_isProperOver_familyHullConst hhull).mp htame C.1 C.2
    have hcomp_prod : IsCompact (familyHullConst J C.1) :=
      isProperOver_iff_isCompact.mp hprop
    have hcomp_union : IsCompact ((Prod.snd '' familyHullConst J C.1 ∪ C.1) ∪ E₀ (i + 1)) :=
      ((hcomp_prod.image continuous_snd).union C.2).union (E₀.isCompact (i + 1))
    exact exists_compact_superset hcomp_union
  let seq : ℕ → {S : Set X // IsCompact S} := fun n ↦
    Nat.recOn n ⟨E₀ 0, E₀.isCompact 0⟩ fun i C ↦
      ⟨(hstep C i).choose, (hstep C i).choose_spec.1⟩
  refine ⟨fun i ↦ (seq i).1, fun i ↦ (seq i).2, ?_, fun i ↦ ?_, fun i ↦ ?_⟩
  · refine eq_univ_iff_forall.mpr fun x ↦ ?_
    rcases E₀.exists_mem x with ⟨n, hxn⟩
    refine mem_iUnion.mpr ⟨n, ?_⟩
    cases n with
    | zero => exact hxn
    | succ k =>
      have hsub := (hstep (seq k) k).choose_spec.2
      exact interior_subset (hsub (Or.inr hxn))
  · intro x hx
    exact (hstep (seq i) i).choose_spec.2 (Or.inl (Or.inr hx))
  · rintro ⟨t, x⟩ htx
    exact ⟨trivial, (hstep (seq i) i).choose_spec.2 (Or.inl (Or.inl ⟨(t, x), htx, rfl⟩))⟩

end TameFamilies

end PaperLib.TameSteinFamily
