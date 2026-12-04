module

public import PaperLib.Geometry.Orbifold.Triangulation.ChartStraightening
public import PaperLib.Geometry.Orbifold.Triangulation.PolytopalSubdivision

import Mathlib.Analysis.Convex.Hull
import PaperLib.AlgebraicTopology.SimplicialComplex.EuclideanRealization
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Coordinates
import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Homeomorph
import TauCeti.Geometry.Manifold.SmoothTriangulation.StarImmersion
import all PaperLib.Geometry.Orbifold.Triangulation.AtlasSubdivision
import all PaperLib.Geometry.Orbifold.Triangulation.BredonQuotient
import all PaperLib.Geometry.Orbifold.Triangulation.ChartTransfer
import all PaperLib.Geometry.Orbifold.Triangulation.SubdivisionExtension

/-!
# Chart Gluing Step for Orbifold Triangulation

This module completes the inductive chart-extension step in the finite-atlas triangulation of
compact effective smooth orbifolds:

1. **Affine star-immersion lift helpers (`GluingHelpers`)**:
   - A vertex whose incident faces all admit affine stratified `C^∞` lifts into a fixed chart
     `C k` automatically satisfies the `HasAtlasStarImmersionLifts` condition at `C k` (combining
     `exists_smul_eq_lift` with `affine_star_deriv_injective`).
   - Affine stratified lifts transport along injective simplicial vertex embeddings, and
     `HasAtlasStarImmersionLifts` transports from `K₁` to `gluedComplex K₁ K₂ j₁ j₂` at every
     vertex outside the gluing interface.
2. **Disjoint chart extension (`exists_chart_extension_disjoint`)**: when the current partial
   triangulation `(K, f)` is disjoint from `P_b (4 / 5)` in chart `C k`, glues the Bredon
   quotient `sd(T) / H` of an equivariant polytopal subdivision of `(4 / 5) • Q k` disjointly
   onto `K`.
3. **Overlap chart extension (`exists_chart_extension_overlap`)**: invokes
   `exists_overlap_straightened_extension` to obtain a straightened triangulation `(K_ext, f_ext)`
   whose closed star around `P_b (4 / 5)` has affine stratified lifts into `C k`, builds a
   common `H`-invariant polytopal subdivision `T` refining `(4 / 5) • Q k` together with all
   `H`-translates of the straightened simplex images, extends the induced full subcomplex
   induced full subcomplex `Q_A ≤ sd(T) / H` across `K_ext` via `subdivExtHomeomorph`, and glues
   the result with `sd(T) / H` along `Q_A`.

## References

* I. Moerdijk and D. A. Pronk, *Simplicial cohomology of orbifolds*, Indag. Math. (N.S.) **10**
  (1999), 269–293, Proposition 1.2.1, doi:10.1016/s0019-3577(99)80021-4.
* J. R. Munkres, *Elementary Differential Topology*, Annals of Mathematics Studies **54**,
  Princeton University Press, 1966.
-/

public section

namespace PaperLib.Geometry.Orbifold

open AbstractSimplicialComplex PreAbstractSimplicialComplex TauCeti.SetLike Set
open scoped Manifold ContDiff Pointwise

universe u v

/-! ### 1. Affine Lift and Gluing Helpers -/

section GluingHelpers

private def mkStandardSimplex {α : Type*} (σ : Finset α) (x : α →₀ ℝ)
    (hnn : ∀ v, 0 ≤ x v) (hsum : x.sum (fun _ c ↦ c) = 1) (hsupp : x.support ⊆ σ) :
    StandardSimplex σ :=
  ⟨x, by
    classical
    convert (mem_standardSimplex_iff (σ := σ) (x := x)).mpr ⟨hnn, hsum, hsupp⟩ using 2
    exact Finset.coe_image⟩

private lemma smul_polytope_subset_self {dim : ℕ} {Q : Set (EuclideanSpace ℝ (Fin dim))}
    (hQpoly : Cslib.Polyhedra.IsPolytope Q) (hQ0 : (0 : EuclideanSpace ℝ (Fin dim)) ∈ interior Q)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) : t • Q ⊆ Q :=
  (smul_polytope_subset_interior hQpoly hQ0 ht0 ht1).trans
    (by rw [one_smul]; exact interior_subset)

private lemma mem_convexHull_range_iff_standardSimplex {α E : Type*} [AddCommGroup E]
    [Module ℝ E] {σ : Finset α} (p : σ → E) (x : E) :
    x ∈ convexHull ℝ (Set.range p) ↔ ∃ z : StandardSimplex σ, ∑ a : σ, z.1 a • p a = x := by
  classical
  constructor
  · intro hx
    let S : Set E := {y | ∃ z : StandardSimplex σ, ∑ a : σ, z.1 a • p a = y}
    have hrS : Set.range p ⊆ S := by
      rintro _ ⟨a, rfl⟩
      refine ⟨mkStandardSimplex σ (Finsupp.single a.1 1)
        (fun w ↦ by by_cases h : a.1 = w <;> simp [h])
        (by simp) (by simp), ?_⟩
      change ∑ b : σ, (Finsupp.single a.1 (1 : ℝ)) b.1 • p b = p a
      rw [Finset.sum_eq_single a]
      · simp
      · intro b _ hba
        have : a.1 ≠ b.1 := fun h ↦ hba (Subtype.ext h).symm
        simp [this]
      · intro h; exact (h (Finset.mem_univ a)).elim
    have hconv : Convex ℝ S := by
      rintro _ ⟨z₁, rfl⟩ _ ⟨z₂, rfl⟩ c₁ c₂ hc₁ hc₂ hsum
      let v : α →₀ ℝ := c₁ • z₁.1 + c₂ • z₂.1
      refine ⟨mkStandardSimplex σ v
        (fun w ↦ add_nonneg (mul_nonneg hc₁ (StandardSimplex.nonneg z₁ w))
          (mul_nonneg hc₂ (StandardSimplex.nonneg z₂ w)))
        (by
          change (c₁ • z₁.1 + c₂ • z₂.1).sum (fun _ r ↦ r) = 1
          rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
            Finsupp.sum_smul_index' (fun _ ↦ rfl), Finsupp.sum_smul_index' (fun _ ↦ rfl)]
          simp only [smul_eq_mul, ← Finsupp.mul_sum,
            StandardSimplex.sum_eq_one z₁, StandardSimplex.sum_eq_one z₂, mul_one]
          exact hsum)
        (Finsupp.support_add.trans (Finset.union_subset
          (Finsupp.support_smul.trans (StandardSimplex.support_subset z₁))
          (Finsupp.support_smul.trans (StandardSimplex.support_subset z₂)))), ?_⟩
      change ∑ a : σ, (c₁ * z₁.1 a + c₂ * z₂.1 a) • p a = _
      simp only [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum]
    exact convexHull_min hrS hconv hx
  · rintro ⟨z, rfl⟩
    have hsum1 : ∑ a : σ, z.1 a = 1 := by
      rw [Finset.sum_coe_sort σ (fun w ↦ z.1 w),
        ← Finsupp.sum_of_support_subset z.1 (StandardSimplex.support_subset z)
          (fun _ r ↦ r) (fun _ _ ↦ rfl)]
      exact StandardSimplex.sum_eq_one z
    exact (convex_convexHull ℝ (Set.range p)).sum_mem (fun a _ ↦ StandardSimplex.nonneg z a)
      hsum1 (fun a _ ↦ subset_convexHull ℝ _ ⟨a, rfl⟩)

/-- If every face containing a vertex `w` admits an affine stratified `C^∞` lift into `C k` and
`f` is injective, then `w` satisfies the `HasAtlasStarImmersionLifts` condition at chart `k`. -/
private lemma hasAtlasStar_vertex_of_affine_lifts
    {B : Type u} [TopologicalSpace B] {dim m : ℕ}
    (C : Fin m → OrbifoldChart.{u, v} B dim)
    (ρ : ∀ j, (C j).IsotropyGroup →*
      (EuclideanSpace ℝ (Fin dim) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin dim)))
    (hρ : ∀ j (g : (C j).IsotropyGroup) (x : (C j).chartSet), (g • x).1 = ρ j g x.1)
    (k : Fin m) {V : Type*} (K : AbstractSimplicialComplex V)
    {f : K.Realization → B} (hf_inj : Function.Injective f) (w : V)
    (haff : ∀ τ : Face K, w ∈ τ.1 →
      ∃ (p : τ.1 → EuclideanSpace ℝ (Fin dim)) (g : StandardSimplex τ.1 → (C k).chartSet),
        (∀ z, (g z).1 = ∑ a : τ.1, z.1 a • p a) ∧
        (∀ z, (C k).proj (g z) = f (K.faceInclusion τ z)) ∧
        TauCeti.IsSimplexImmersion 𝓘(ℝ, EuclideanSpace ℝ (Fin dim)) ∞ (Subtype.val ∘ g) ∧
        (∀ x y : StandardSimplex τ.1, (∀ u ∈ τ.1, 0 < x.1 u) → (∀ u ∈ τ.1, 0 < y.1 u) →
          ∀ h : (C k).IsotropyGroup, h • g x = g x ↔ h • g y = g y)) :
    ∃ j : Fin m,
      (∀ σ : Face K, w ∈ σ.1 →
        ∃ g : StandardSimplex σ.1 → (C j).chartSet,
          (∀ x, (C j).proj (g x) = f (K.faceInclusion σ x)) ∧
          TauCeti.IsSimplexImmersion 𝓘(ℝ, EuclideanSpace ℝ (Fin dim)) ∞ (fun x ↦ (g x).1) ∧
          ∀ x y : StandardSimplex σ.1, (∀ u ∈ σ.1, 0 < x.1 u) → (∀ u ∈ σ.1, 0 < y.1 u) →
            ∀ h : (C j).IsotropyGroup, h • g x = g x → h • g y = g y) ∧
      (∀ (σ τ : Face K), w ∈ σ.1 → w ∈ τ.1 →
        ∀ (gσ : StandardSimplex σ.1 → (C j).chartSet)
          (gτ : StandardSimplex τ.1 → (C j).chartSet),
          (∀ x, (C j).proj (gσ x) = f (K.faceInclusion σ x)) →
          TauCeti.IsSimplexImmersion 𝓘(ℝ, EuclideanSpace ℝ (Fin dim)) ∞ (fun x ↦ (gσ x).1) →
          (∀ x y : StandardSimplex σ.1, (∀ u ∈ σ.1, 0 < x.1 u) → (∀ u ∈ σ.1, 0 < y.1 u) →
            ∀ h : (C j).IsotropyGroup, h • gσ x = gσ x → h • gσ y = gσ y) →
          (∀ x, (C j).proj (gτ x) = f (K.faceInclusion τ x)) →
          TauCeti.IsSimplexImmersion 𝓘(ℝ, EuclideanSpace ℝ (Fin dim)) ∞ (fun x ↦ (gτ x).1) →
          (∀ x y : StandardSimplex τ.1, (∀ u ∈ τ.1, 0 < x.1 u) → (∀ u ∈ τ.1, 0 < y.1 u) →
            ∀ h : (C j).IsotropyGroup, h • gτ x = gτ x → h • gτ y = gτ y) →
          ∀ (b x : StandardSimplex σ.1) (b' y : StandardSimplex τ.1)
            (u : EuclideanSpace ℝ (Fin dim)),
            (b : V →₀ ℝ) = b' → gσ b = gτ b' →
            HasDerivWithinAt
              (Set.IccExtend zero_le_one (fun t ↦ (gσ (StandardSimplex.lineMap b x t)).1))
              u (Set.Icc 0 1) 0 →
            HasDerivWithinAt
              (Set.IccExtend zero_le_one (fun t ↦ (gτ (StandardSimplex.lineMap b' y t)).1))
              u (Set.Icc 0 1) 0 →
            (x : V →₀ ℝ) = y ∧ gσ x = gτ y) := by
  refine ⟨k, fun σ hwσ ↦ ?_, fun σ τ hwσ hwτ gσ gτ hgσp hgσi _ hgτp hgτi _ b x b' y u _ hgb
      hdu₁ hdu₂ ↦ ?_⟩
  · obtain ⟨_, g, _, hgp, hgi, hgs⟩ := haff σ hwσ
    exact ⟨g, hgp, hgi, fun x y hx hy h ↦ (hgs x y hx hy h).1⟩
  · obtain ⟨p₁, g₁, hg₁a, hg₁p, hg₁i, hg₁s⟩ := haff σ hwσ
    obtain ⟨p₂, g₂, hg₂a, hg₂p, hg₂i, hg₂s⟩ := haff τ hwτ
    obtain ⟨h₁, hh₁⟩ := exists_smul_eq_lift (ρ k) (hρ k)
      (continuous_induced_rng.mpr hg₁i.continuous)
      (continuous_induced_rng.mpr hgσi.continuous) hg₁p hgσp hg₁s
    obtain ⟨h₂, hh₂⟩ := exists_smul_eq_lift (ρ k) (hρ k)
      (continuous_induced_rng.mpr hg₂i.continuous)
      (continuous_induced_rng.mpr hgτi.continuous) hg₂p hgτp hg₂s
    have hgσ_aff : ∀ z, (gσ z).1 = ∑ a : σ.1, z.1 a • ρ k h₁ (p₁ a) := fun z ↦ by
      rw [hh₁]; change (h₁ • g₁ z).1 = _; rw [hρ k, hg₁a, map_sum]
      exact Finset.sum_congr rfl fun a _ ↦ map_smul (ρ k h₁) _ _
    have hgτ_aff : ∀ z, (gτ z).1 = ∑ a : τ.1, z.1 a • ρ k h₂ (p₂ a) := fun z ↦ by
      rw [hh₂]; change (h₂ • g₂ z).1 = _; rw [hρ k, hg₂a, map_sum]
      exact Finset.sum_congr rfl fun a _ ↦ map_smul (ρ k h₂) _ _
    exact affine_star_deriv_injective hf_inj (C k) (fun a ↦ ρ k h₁ (p₁ a))
      (fun a ↦ ρ k h₂ (p₂ a)) hgσ_aff hgτ_aff hgσp hgτp (congrArg Subtype.val hgb) hdu₁ hdu₂

/-- Transport an affine stratified `C^∞` lift along an injective vertex map `φ : V₀ → V₁`. -/
private lemma transfer_affine_lift_of_image
    {B : Type u} [TopologicalSpace B] {dim : ℕ} (C : OrbifoldChart.{u, v} B dim)
    {V₀ V₁ : Type*} [DecidableEq V₁]
    {K₀ : AbstractSimplicialComplex V₀} {K₁ : AbstractSimplicialComplex V₁}
    {f₀ : K₀.Realization → B} {f₁ : K₁.Realization → B}
    (φ : V₀ → V₁) (hφ : Function.Injective φ)
    (φ_real : K₀.Realization → K₁.Realization)
    (hφ_val : ∀ x, (φ_real x).1 = Finsupp.mapDomain φ x.1)
    (hf_eq : ∀ x, f₁ (φ_real x) = f₀ x)
    {τ : Face K₀} {σ : Face K₁} (hστ : σ.1 = τ.1.image φ)
    (p : τ.1 → EuclideanSpace ℝ (Fin dim)) (g : StandardSimplex τ.1 → C.chartSet)
    (hg_aff : ∀ z, (g z).1 = ∑ a : τ.1, z.1 a • p a)
    (hg_proj : ∀ z, C.proj (g z) = f₀ (K₀.faceInclusion τ z))
    (hg_imm : TauCeti.IsSimplexImmersion 𝓘(ℝ, EuclideanSpace ℝ (Fin dim)) ∞ (Subtype.val ∘ g))
    (hg_stab : ∀ x y : StandardSimplex τ.1, (∀ u ∈ τ.1, 0 < x.1 u) → (∀ u ∈ τ.1, 0 < y.1 u) →
      ∀ h : C.IsotropyGroup, h • g x = g x ↔ h • g y = g y) :
    ∃ (p' : σ.1 → EuclideanSpace ℝ (Fin dim)) (g' : StandardSimplex σ.1 → C.chartSet),
      (∀ z, (g' z).1 = ∑ a : σ.1, z.1 a • p' a) ∧
      (∀ z, C.proj (g' z) = f₁ (K₁.faceInclusion σ z)) ∧
      TauCeti.IsSimplexImmersion 𝓘(ℝ, EuclideanSpace ℝ (Fin dim)) ∞ (Subtype.val ∘ g') ∧
      (∀ x y : StandardSimplex σ.1, (∀ u ∈ σ.1, 0 < x.1 u) → (∀ u ∈ σ.1, 0 < y.1 u) →
        ∀ h : C.IsotropyGroup, h • g' x = g' x ↔ h • g' y = g' y) := by
  classical
  let eV : τ.1 ≃ σ.1 :=
    Equiv.ofBijective (fun a : τ.1 ↦ ⟨φ a.1, hστ ▸ Finset.mem_image_of_mem φ a.2⟩)
      ⟨fun a b hab ↦ Subtype.ext (hφ (congrArg Subtype.val hab)), fun b ↦ by
        obtain ⟨a, ha, hab⟩ := Finset.mem_image.mp (by rw [← hστ]; exact b.2)
        exact ⟨⟨a, ha⟩, Subtype.ext hab⟩⟩
  let toTau : StandardSimplex σ.1 → StandardSimplex τ.1 := fun z ↦
    mkStandardSimplex τ.1 (Finsupp.comapDomain φ z.1 hφ.injOn)
      (fun a ↦ StandardSimplex.nonneg z (φ a))
      (by
        have hsupp : (Finsupp.comapDomain φ z.1 hφ.injOn).support.image φ = z.1.support := by
          ext w; simp only [Finset.mem_image, Finsupp.mem_support_iff, Finsupp.comapDomain_apply]
          constructor
          · rintro ⟨a, ha, rfl⟩; exact ha
          · intro hw
            have hws := StandardSimplex.support_subset z (Finsupp.mem_support_iff.mpr hw)
            obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp (hστ ▸ hws)
            exact ⟨a, hw, rfl⟩
        calc
          (Finsupp.comapDomain φ z.1 hφ.injOn).sum (fun _ c ↦ c) =
              ∑ a ∈ (Finsupp.comapDomain φ z.1 hφ.injOn).support, z.1 (φ a) := rfl
          _ = ∑ w ∈ (Finsupp.comapDomain φ z.1 hφ.injOn).support.image φ, z.1 w :=
              (Finset.sum_image (fun _ _ _ _ h ↦ hφ h)).symm
          _ = ∑ w ∈ z.1.support, z.1 w := congrArg (fun s ↦ ∑ w ∈ s, z.1 w) hsupp
          _ = 1 := StandardSimplex.sum_eq_one z)
      (fun a ha ↦ by
        have ha' : φ a ∈ z.1.support :=
          Finsupp.mem_support_iff.mpr (by
            simpa only [Finsupp.comapDomain_apply] using Finsupp.mem_support_iff.mp ha)
        obtain ⟨a', ha', heq⟩ := Finset.mem_image.mp (hστ ▸ StandardSimplex.support_subset z ha')
        exact hφ heq ▸ ha')
  let p' : σ.1 → EuclideanSpace ℝ (Fin dim) := fun b ↦ p (eV.symm b)
  let g' : StandardSimplex σ.1 → C.chartSet := g ∘ toTau
  refine ⟨p', g', ?_, ?_, ?_, ?_⟩
  · intro z
    dsimp only [g', Function.comp_apply]
    rw [hg_aff]
    refine Fintype.sum_equiv eV _ _ fun a ↦ ?_
    change z.1 (φ a.1) • p a = z.1 (eV a).1 • p (eV.symm (eV a))
    rw [eV.symm_apply_apply]; rfl
  · intro z
    dsimp only [g', Function.comp_apply]
    rw [hg_proj, ← hf_eq]
    congr 1; apply Subtype.ext
    rw [hφ_val, faceInclusion_val, faceInclusion_val]
    ext w
    by_cases hw : w ∈ Set.range φ
    · obtain ⟨a, rfl⟩ := hw
      exact Finsupp.mapDomain_apply_of_injective hφ _ a
    · rw [Finsupp.mapDomain_of_notMem_range _ _ hw]
      symm; refine Finsupp.notMem_support_iff.mp fun hmem ↦ ?_
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp (hστ ▸ StandardSimplex.support_subset z hmem)
      exact hw ⟨a, rfl⟩
  · let Llin : (σ.1 → ℝ) →ₗ[ℝ] (τ.1 → ℝ) :=
      { toFun := fun c a ↦ c (eV a)
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    refine hg_imm.comp_linear Llin (fun z ↦ funext fun a ↦ rfl) (fun c _ hc ↦ funext fun b ↦ ?_)
    have h1 := congrFun hc (eV.symm b)
    simpa only [Llin, LinearMap.coe_mk, AddHom.coe_mk, eV.apply_symm_apply, Pi.zero_apply] using h1
  · intro x y hx hy h
    exact hg_stab (toTau x) (toTau y)
      (fun a ha ↦ hx (φ a) (hστ ▸ Finset.mem_image_of_mem φ ha))
      (fun a ha ↦ hy (φ a) (hστ ▸ Finset.mem_image_of_mem φ ha)) h

/-- At any vertex `w = glueInl j₂ v` not in `Set.range (glueInr j₁ j₂)`, every incident face of
`gluedComplex K₁ K₂ j₁ j₂` comes purely from `K₁`, so `w` inherits the
`HasAtlasStarImmersionLifts` condition directly from `v` in `K₁`. -/
private lemma transfer_star_vertex_of_glueInl
    {B : Type u} [TopologicalSpace B] {dim m : ℕ}
    (C : Fin m → OrbifoldChart.{u, v} B dim)
    {V₁ V₂ A : Type*} [DecidableEq V₁] [DecidableEq V₂]
    (K₁ : AbstractSimplicialComplex V₁) (K₂ : AbstractSimplicialComplex V₂)
    (j₁ : A → V₁) (j₂ : A → V₂) (hj₁ : Function.Injective j₁) (hj₂ : Function.Injective j₂)
    (f₁ : K₁.Realization → B) (f₂ : K₂.Realization → B)
    (hK₁ : HasAtlasStarImmersionLifts C K₁ f₁)
    (v : V₁) (hv_not : glueInl j₂ v ∉ Set.range (glueInr j₁ j₂)) :
    ∃ j : Fin m,
      (∀ σ : Face (gluedComplex K₁ K₂ j₁ j₂), glueInl j₂ v ∈ σ.1 →
        ∃ g : StandardSimplex σ.1 → (C j).chartSet,
          (∀ x, (C j).proj (g x) =
            gluedMap hj₁ hj₂ f₁ f₂ ((gluedComplex K₁ K₂ j₁ j₂).faceInclusion σ x)) ∧
          TauCeti.IsSimplexImmersion 𝓘(ℝ, EuclideanSpace ℝ (Fin dim)) ∞ (fun x ↦ (g x).1) ∧
          ∀ x y : StandardSimplex σ.1, (∀ u ∈ σ.1, 0 < x.1 u) → (∀ u ∈ σ.1, 0 < y.1 u) →
            ∀ h : (C j).IsotropyGroup, h • g x = g x → h • g y = g y) ∧
      (∀ (σ τ : Face (gluedComplex K₁ K₂ j₁ j₂)),
        glueInl j₂ v ∈ σ.1 → glueInl j₂ v ∈ τ.1 →
        ∀ (gσ : StandardSimplex σ.1 → (C j).chartSet)
          (gτ : StandardSimplex τ.1 → (C j).chartSet),
          (∀ x, (C j).proj (gσ x) =
            gluedMap hj₁ hj₂ f₁ f₂ ((gluedComplex K₁ K₂ j₁ j₂).faceInclusion σ x)) →
          TauCeti.IsSimplexImmersion 𝓘(ℝ, EuclideanSpace ℝ (Fin dim)) ∞ (fun x ↦ (gσ x).1) →
          (∀ x y : StandardSimplex σ.1, (∀ u ∈ σ.1, 0 < x.1 u) → (∀ u ∈ σ.1, 0 < y.1 u) →
            ∀ h : (C j).IsotropyGroup, h • gσ x = gσ x → h • gσ y = gσ y) →
          (∀ x, (C j).proj (gτ x) =
            gluedMap hj₁ hj₂ f₁ f₂ ((gluedComplex K₁ K₂ j₁ j₂).faceInclusion τ x)) →
          TauCeti.IsSimplexImmersion 𝓘(ℝ, EuclideanSpace ℝ (Fin dim)) ∞ (fun x ↦ (gτ x).1) →
          (∀ x y : StandardSimplex τ.1, (∀ u ∈ τ.1, 0 < x.1 u) → (∀ u ∈ τ.1, 0 < y.1 u) →
            ∀ h : (C j).IsotropyGroup, h • gτ x = gτ x → h • gτ y = gτ y) →
          ∀ (b x : StandardSimplex σ.1) (b' y : StandardSimplex τ.1)
            (u : EuclideanSpace ℝ (Fin dim)),
            (b : GluedVertex V₁ V₂ j₂ →₀ ℝ) = b' → gσ b = gτ b' →
            HasDerivWithinAt
              (Set.IccExtend zero_le_one (fun t ↦ (gσ (StandardSimplex.lineMap b x t)).1))
              u (Set.Icc 0 1) 0 →
            HasDerivWithinAt
              (Set.IccExtend zero_le_one (fun t ↦ (gτ (StandardSimplex.lineMap b' y t)).1))
              u (Set.Icc 0 1) 0 →
            (x : GluedVertex V₁ V₂ j₂ →₀ ℝ) = y ∧ gσ x = gτ y) := by
  classical
  let K_g := gluedComplex K₁ K₂ j₁ j₂
  let φ := glueInl (V₁ := V₁) j₂
  have hφ : Function.Injective φ := glueInl_injective j₂
  have hpure : ∀ σ : Face K_g, φ v ∈ σ.1 → ∃ τ : Face K₁, σ.1 = τ.1.image φ ∧ v ∈ τ.1 := by
    intro σ hvσ
    rcases σ.2 with ⟨τ, hτ, hστ⟩ | ⟨τ₂, _, hστ₂⟩
    · refine ⟨⟨τ, hτ⟩, hστ.symm, ?_⟩
      obtain ⟨v', hv', hvv'⟩ := Finset.mem_image.mp (hστ ▸ hvσ)
      exact hφ hvv' ▸ hv'
    · exfalso
      obtain ⟨u, _, hu⟩ := Finset.mem_image.mp (hστ₂ ▸ hvσ)
      exact hv_not ⟨u, hu⟩
  let toLeft : ∀ {σ : Face K_g} {τ : Face K₁}, σ.1 = τ.1.image φ →
      StandardSimplex σ.1 → StandardSimplex τ.1 := fun {σ} {τ} hστ z ↦
    mkStandardSimplex τ.1 (Finsupp.comapDomain φ z.1 hφ.injOn)
      (fun a ↦ StandardSimplex.nonneg z (φ a))
      (by
        have hsupp : (Finsupp.comapDomain φ z.1 hφ.injOn).support.image φ = z.1.support := by
          ext w; simp only [Finset.mem_image, Finsupp.mem_support_iff, Finsupp.comapDomain_apply]
          constructor
          · rintro ⟨a, ha, rfl⟩; exact ha
          · intro hw
            obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp (hστ ▸
              StandardSimplex.support_subset z (Finsupp.mem_support_iff.mpr hw))
            exact ⟨a, hw, rfl⟩
        calc
          (Finsupp.comapDomain φ z.1 hφ.injOn).sum (fun _ c ↦ c) =
              ∑ a ∈ (Finsupp.comapDomain φ z.1 hφ.injOn).support, z.1 (φ a) := rfl
          _ = ∑ w ∈ (Finsupp.comapDomain φ z.1 hφ.injOn).support.image φ, z.1 w :=
              (Finset.sum_image (fun _ _ _ _ h ↦ hφ h)).symm
          _ = ∑ w ∈ z.1.support, z.1 w := congrArg (fun s ↦ ∑ w ∈ s, z.1 w) hsupp
          _ = 1 := StandardSimplex.sum_eq_one z)
      (fun a ha ↦ by
        have ha' : φ a ∈ z.1.support := Finsupp.mem_support_iff.mpr (by
          simpa only [Finsupp.comapDomain_apply] using Finsupp.mem_support_iff.mp ha)
        obtain ⟨a', ha', heq⟩ := Finset.mem_image.mp (hστ ▸ StandardSimplex.support_subset z ha')
        exact hφ heq ▸ ha')
  let fromLeft : ∀ {σ : Face K_g} {τ : Face K₁}, σ.1 = τ.1.image φ →
      StandardSimplex τ.1 → StandardSimplex σ.1 := fun {σ} {τ} hστ z ↦
    mkStandardSimplex σ.1 (Finsupp.mapDomain φ z.1)
      (fun w ↦ by
        by_cases hw : w ∈ Set.range φ
        · obtain ⟨a, rfl⟩ := hw
          rw [Finsupp.mapDomain_apply_of_injective hφ]; exact StandardSimplex.nonneg z a
        · rw [Finsupp.mapDomain_of_notMem_range _ _ hw])
      (by
        rw [Finsupp.sum_mapDomain_index (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]
        exact StandardSimplex.sum_eq_one z)
      (fun w hw ↦ by
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hw)
        exact hστ ▸ Finset.mem_image_of_mem φ (StandardSimplex.support_subset z ha))
  have hfrom_to : ∀ {σ : Face K_g} {τ : Face K₁} (hστ : σ.1 = τ.1.image φ)
      (z : StandardSimplex σ.1), fromLeft hστ (toLeft hστ z) = z := fun {σ} {τ} hστ z ↦
    Subtype.ext <| by
      ext w
      by_cases hw : w ∈ Set.range φ
      · obtain ⟨a, rfl⟩ := hw; exact Finsupp.mapDomain_apply_of_injective hφ _ a
      · change Finsupp.mapDomain φ _ w = z.1 w
        rw [Finsupp.mapDomain_of_notMem_range _ _ hw]
        symm; refine Finsupp.notMem_support_iff.mp fun hmem ↦ ?_
        obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp (hστ ▸ StandardSimplex.support_subset z hmem)
        exact hw ⟨a, rfl⟩
  have hfrom_face : ∀ {σ : Face K_g} {τ : Face K₁} (hστ : σ.1 = τ.1.image φ)
      (z : StandardSimplex τ.1),
      K_g.faceInclusion σ (fromLeft hστ z) = glueMapLeft K₁ K₂ j₁ j₂ (K₁.faceInclusion τ z) :=
    fun _ _ ↦ Subtype.ext (by rw [faceInclusion_val, glueMapLeft_val, faceInclusion_val]; rfl)
  have hfrom_line : ∀ {σ : Face K_g} {τ : Face K₁} (hστ : σ.1 = τ.1.image φ)
      (p₀ q₀ : StandardSimplex σ.1) (t : unitInterval),
      fromLeft hστ (StandardSimplex.lineMap (toLeft hστ p₀) (toLeft hστ q₀) t) =
        StandardSimplex.lineMap p₀ q₀ t := fun {σ} {τ} hστ p₀ q₀ t ↦ Subtype.ext <| by
    ext w
    by_cases hw : w ∈ Set.range φ
    · obtain ⟨a, rfl⟩ := hw
      rw [show (fromLeft hστ _).1 (φ a) =
        (StandardSimplex.lineMap (toLeft hστ p₀) (toLeft hστ q₀) t).1 a from
        Finsupp.mapDomain_apply_of_injective hφ _ a]
      simp only [StandardSimplex.coe_lineMap, AffineMap.lineMap_apply_module,
        Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rfl
    · rw [show (fromLeft hστ _).1 w = 0 from Finsupp.mapDomain_of_notMem_range _ _ hw]
      have hz0 : ∀ z : StandardSimplex σ.1, z.1 w = 0 := fun z ↦
        Finsupp.notMem_support_iff.mp fun hmem ↦ by
          obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp (hστ ▸ StandardSimplex.support_subset z hmem)
          exact hw ⟨a, rfl⟩
      simp [StandardSimplex.coe_lineMap, AffineMap.lineMap_apply_module, hz0 p₀, hz0 q₀]
  obtain ⟨j, hj_lift, hj_star⟩ := hK₁ v
  refine ⟨j, fun σ hvσ ↦ ?_, fun σ₁ σ₂ hv₁ hv₂ g₁ g₂ hg₁p hg₁i hg₁s hg₂p hg₂i hg₂s b x b' y u
      hbb' hgb hdu₁ hdu₂ ↦ ?_⟩
  · obtain ⟨τ, hστ, hvτ⟩ := hpure σ hvσ
    obtain ⟨gτ, hgτp, hgτi, hgτs⟩ := hj_lift τ hvτ
    refine ⟨gτ ∘ toLeft hστ, ?_, ?_, ?_⟩
    · intro z
      rw [Function.comp_apply, hgτp, ← gluedMap_glueMapLeft hj₁ hj₂ f₁ f₂,
        ← hfrom_face hστ (toLeft hστ z), hfrom_to hστ z]
    · let Llin : (σ.1 → ℝ) →ₗ[ℝ] (τ.1 → ℝ) :=
        { toFun := fun c a ↦ c ⟨φ a.1, hστ ▸ Finset.mem_image_of_mem φ a.2⟩
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      refine hgτi.comp_linear Llin (fun _ ↦ funext fun _ ↦ rfl) (fun c _ hc ↦ funext fun w ↦ ?_)
      obtain ⟨a, ha, haw⟩ := Finset.mem_image.mp (by rw [← hστ]; exact w.2)
      have hw_eq : (⟨φ a, hστ ▸ Finset.mem_image_of_mem φ ha⟩ : σ.1) = w := Subtype.ext haw
      simpa only [Llin, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply, hw_eq] using
        congrFun hc ⟨a, ha⟩
    · intro x y hx hy h
      exact hgτs (toLeft hστ x) (toLeft hστ y)
        (fun a ha ↦ hx (φ a) (hστ ▸ Finset.mem_image_of_mem φ ha))
        (fun a ha ↦ hy (φ a) (hστ ▸ Finset.mem_image_of_mem φ ha)) h
  · obtain ⟨τ₁, hστ₁, hvτ₁⟩ := hpure σ₁ hv₁
    obtain ⟨τ₂, hστ₂, hvτ₂⟩ := hpure σ₂ hv₂
    have hcomp_imm : ∀ {σ : Face K_g} {τ : Face K₁} (hστ : σ.1 = τ.1.image φ)
        (g : StandardSimplex σ.1 → (C j).chartSet),
        TauCeti.IsSimplexImmersion 𝓘(ℝ, EuclideanSpace ℝ (Fin dim)) ∞ (fun z ↦ (g z).1) →
        TauCeti.IsSimplexImmersion 𝓘(ℝ, EuclideanSpace ℝ (Fin dim)) ∞
          (fun z ↦ (g (fromLeft hστ z)).1) := fun {σ} {τ} hστ g hgi ↦ by
      let eV : τ.1 ≃ σ.1 :=
        Equiv.ofBijective (fun a : τ.1 ↦ ⟨φ a.1, hστ ▸ Finset.mem_image_of_mem φ a.2⟩)
          ⟨fun a b hab ↦ Subtype.ext (hφ (congrArg Subtype.val hab)), fun w ↦ by
            obtain ⟨a, ha, haw⟩ := Finset.mem_image.mp (by rw [← hστ]; exact w.2)
            exact ⟨⟨a, ha⟩, Subtype.ext haw⟩⟩
      let Llin : (τ.1 → ℝ) →ₗ[ℝ] (σ.1 → ℝ) :=
        { toFun := fun c w ↦ c (eV.symm w)
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      refine hgi.comp_linear Llin (fun z ↦ funext fun w ↦ ?_) (fun c _ hc ↦ funext fun a ↦ ?_)
      · change (Finsupp.mapDomain φ z.1) w.1 = z.1 (eV.symm w).1
        have hw_eq : φ (eV.symm w).1 = w.1 := congrArg Subtype.val (eV.apply_symm_apply w)
        rw [← hw_eq, Finsupp.mapDomain_apply_of_injective hφ]
      · have h1 := congrFun hc (eV a)
        simpa only [Llin, LinearMap.coe_mk, AddHom.coe_mk, eV.symm_apply_apply,
          Pi.zero_apply] using h1
    have hres := hj_star τ₁ τ₂ hvτ₁ hvτ₂ (g₁ ∘ fromLeft hστ₁) (g₂ ∘ fromLeft hστ₂)
      (fun z ↦ by rw [Function.comp_apply, hg₁p, hfrom_face hστ₁, gluedMap_glueMapLeft])
      (hcomp_imm hστ₁ g₁ hg₁i)
      (fun x₁ y₁ hx₁ hy₁ h ↦ hg₁s (fromLeft hστ₁ x₁) (fromLeft hστ₁ y₁)
        (fun w hw ↦ by
          obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp (hστ₁ ▸ hw)
          simpa only [fromLeft, mkStandardSimplex,
            Finsupp.mapDomain_apply_of_injective hφ] using hx₁ a ha)
        (fun w hw ↦ by
          obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp (hστ₁ ▸ hw)
          simpa only [fromLeft, mkStandardSimplex,
            Finsupp.mapDomain_apply_of_injective hφ] using hy₁ a ha) h)
      (fun z ↦ by rw [Function.comp_apply, hg₂p, hfrom_face hστ₂, gluedMap_glueMapLeft])
      (hcomp_imm hστ₂ g₂ hg₂i)
      (fun x₂ y₂ hx₂ hy₂ h ↦ hg₂s (fromLeft hστ₂ x₂) (fromLeft hστ₂ y₂)
        (fun w hw ↦ by
          obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp (hστ₂ ▸ hw)
          simpa only [fromLeft, mkStandardSimplex,
            Finsupp.mapDomain_apply_of_injective hφ] using hx₂ a ha)
        (fun w hw ↦ by
          obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp (hστ₂ ▸ hw)
          simpa only [fromLeft, mkStandardSimplex,
            Finsupp.mapDomain_apply_of_injective hφ] using hy₂ a ha) h)
      (toLeft hστ₁ b) (toLeft hστ₁ x) (toLeft hστ₂ b') (toLeft hστ₂ y) u
      (by ext a; exact congrFun (congrArg DFunLike.coe hbb') (φ a))
      (by simp only [Function.comp_apply, hfrom_to]; exact hgb)
      (by
        have hfun : (fun t ↦ ((g₁ ∘ fromLeft hστ₁)
            (StandardSimplex.lineMap (toLeft hστ₁ b) (toLeft hστ₁ x) t)).1) =
            fun t ↦ (g₁ (StandardSimplex.lineMap b x t)).1 :=
          funext fun t ↦ by dsimp only [Function.comp_apply]; rw [hfrom_line hστ₁]
        rwa [hfun])
      (by
        have hfun : (fun t ↦ ((g₂ ∘ fromLeft hστ₂)
            (StandardSimplex.lineMap (toLeft hστ₂ b') (toLeft hστ₂ y) t)).1) =
            fun t ↦ (g₂ (StandardSimplex.lineMap b' y t)).1 :=
          funext fun t ↦ by dsimp only [Function.comp_apply]; rw [hfrom_line hστ₂]
        rwa [hfun])
    refine ⟨?_, ?_⟩
    · have h1 := congrArg (Finsupp.mapDomain φ) hres.1
      have hfx : Finsupp.mapDomain φ (toLeft hστ₁ x).1 = x.1 :=
        congrArg Subtype.val (hfrom_to hστ₁ x)
      have hfy : Finsupp.mapDomain φ (toLeft hστ₂ y).1 = y.1 :=
        congrArg Subtype.val (hfrom_to hστ₂ y)
      exact hfx.symm.trans (h1.trans hfy)
    · simpa only [Function.comp_apply, hfrom_to] using hres.2

end GluingHelpers

/-! ### 2. Disjoint Chart Extension -/

section DisjointExtension

/-- **Disjoint chart extension**: when the current partial triangulation `(K, f)` is disjoint from
`P_b (4 / 5)` in chart `C k`, glues the Bredon quotient of an equivariant polytopal subdivision of
`(4 / 5) • Q k` disjointly onto `(K, f)`. -/
theorem exists_chart_extension_disjoint
    {B : Type u} [TopologicalSpace B] {dim m : ℕ}
    (C : Fin m → OrbifoldChart.{u, v} B dim)
    (ρ : ∀ j, (C j).IsotropyGroup →*
      (EuclideanSpace ℝ (Fin dim) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin dim)))
    (hρ : ∀ j (g : (C j).IsotropyGroup) (x : (C j).chartSet), (g • x).1 = ρ j g x.1)
    (Q : Fin m → Set (EuclideanSpace ℝ (Fin dim)))
    (hQpoly : ∀ j, Cslib.Polyhedra.IsPolytope (Q j))
    (hQsub : ∀ j, Q j ⊆ (C j).chartSet)
    (hQzero : ∀ j, (0 : EuclideanSpace ℝ (Fin dim)) ∈ interior (Q j))
    (hQinv : ∀ j (g : (C j).IsotropyGroup), ρ j g '' Q j = Q j)
    (k : Fin m)
    {V : Type} [Finite V] (K : AbstractSimplicialComplex V)
    (hKdim : ∀ σ ∈ K, σ.card ≤ dim + 1)
    (f : K.Realization → B) (hf_cont : Continuous f) (hf_inj : Function.Injective f)
    (hK_atlas : HasAtlasStarImmersionLifts C K f)
    (hdisj_K : ∀ x : K.Realization,
      f x ∉ (C k).proj '' {z : (C k).chartSet | z.1 ∈ (4 / 5 : ℝ) • Q k}) :
    ∃ (V_new : Type) (_ : Finite V_new) (K_new : AbstractSimplicialComplex V_new)
      (f_new : K_new.Realization → B),
      (∀ σ ∈ K_new, σ.card ≤ dim + 1) ∧
      Continuous f_new ∧
      Function.Injective f_new ∧
      HasAtlasStarImmersionLifts C K_new f_new ∧
      Set.range f ⊆ Set.range f_new ∧
      (C k).proj '' {z : (C k).chartSet | z.1 ∈ (4 / 5 : ℝ) • Q k} ⊆ Set.range f_new := by
  classical
  let E := EuclideanSpace ℝ (Fin dim)
  let P₀ : Set E := (4 / 5 : ℝ) • Q k
  let ℱ : Set (Set E) := {P₀}
  have hℱ_fin : ℱ.Finite := Set.finite_singleton P₀
  have hℱ_poly : ∀ P ∈ ℱ, Cslib.Polyhedra.IsPolytope P := fun P hP ↦
    (Set.mem_singleton_iff.mp hP) ▸ isPolytope_smul (hQpoly k) (4 / 5 : ℝ)
  have hℱ_inv : ∀ h : (C k).IsotropyGroup, ∀ P ∈ ℱ, ρ k h '' P ∈ ℱ := fun h P hP ↦ by
    rw [Set.mem_singleton_iff.mp hP]
    exact Set.mem_singleton_iff.mpr (image_smul_interior_invariant (ρ k) (hQinv k) (4 / 5 : ℝ) h).1
  obtain ⟨C_H, -, -, -, -, -, hT_space, -, hT_fin, hT_dim, hT_inv, hT_Bredon, hT_iso⟩ :=
    exists_equivariant_polytopal_barycentricSubdivision (ρ k) hℱ_fin hℱ_poly hℱ_inv
  let T := C_H.barycentricSubdivision
  have hT_space' : T.space = P₀ := by simpa [T, ℱ] using hT_space
  have hT_sub : T.space ⊆ (C k).chartSet := by
    rw [hT_space']
    exact (smul_polytope_subset_self (hQpoly k) (hQzero k) (by norm_num) (by norm_num)).trans
      (hQsub k)
  let _ := geometricVertexMulAction (ρ k) T hT_inv
  let K_T := toAbstractSimplicialComplex T
  let hK_T_inv : ∀ h : (C k).IsotropyGroup, ∀ σ ∈ K_T, σ.image (h • ·) ∈ K_T :=
    fun h _ hσ ↦ toAbstract_inv_of_geometric_inv (ρ k) T hT_inv h hσ
  let _ := faceMulAction K_T hK_T_inv
  let V_QT := Quotient (MulAction.orbitRel (C k).IsotropyGroup
    (Face K_T.toPreAbstractSimplicialComplex))
  let Q_T := bredonQuotientComplex K_T hK_T_inv
  have _ : Finite (GeometricVertex T) := finite_geometricVertex hT_fin
  have _ : Finite V_QT := Quotient.finite _
  let f_T : Q_T.Realization → B :=
    bredonQuotientChartMap (C k) (ρ k) (hρ k) T hT_fin hT_sub hT_inv hT_Bredon
  have hf_T_cont : Continuous f_T :=
    bredonQuotientChartMap_continuous (C k) (ρ k) (hρ k) T hT_fin hT_sub hT_inv hT_Bredon
  have hf_T_inj : Function.Injective f_T :=
    bredonQuotientChartMap_injective (C k) (ρ k) (hρ k) T hT_fin hT_sub hT_inv hT_Bredon
  have hf_T_range : Set.range f_T = (C k).proj '' {z : (C k).chartSet | z.1 ∈ P₀} := by
    rw [bredonQuotientChartMap_range, hT_space']
  have hQ_T_dim : ∀ σ ∈ Q_T, σ.card ≤ dim + 1 :=
    fun _ hσ ↦ geometricBredonQuotient_card_le (ρ k) T hT_inv hσ
  -- Disjoint union along `Empty`.
  let j₁ : Empty → V := Empty.elim
  let j₂ : Empty → V_QT := Empty.elim
  have hj₁ : Function.Injective j₁ := fun a ↦ a.elim
  have hj₂ : Function.Injective j₂ := fun a ↦ a.elim
  have hcompat : ∀ s : Finset Empty, s.image j₁ ∈ K ↔ s.image j₂ ∈ Q_T := fun s ↦ by
    have hs : s = ∅ := Finset.eq_empty_of_forall_notMem fun a _ ↦ a.elim
    subst hs
    exact ⟨fun h ↦ ((K.isRelLowerSet_faces.prop_of_mem h).ne_empty rfl).elim,
      fun h ↦ ((Q_T.isRelLowerSet_faces.prop_of_mem h).ne_empty rfl).elim⟩
  let V_new := GluedVertex V V_QT j₂
  let K_new := gluedComplex K Q_T j₁ j₂
  let f_new : K_new.Realization → B := gluedMap hj₁ hj₂ f f_T
  have hagree : ∀ x₁ x₂, glueMapLeft K Q_T j₁ j₂ x₁ = glueMapRight K Q_T j₁ j₂ x₂ →
      f x₁ = f_T x₂ := fun x₁ x₂ h ↦ by
    exfalso
    obtain ⟨v, hv⟩ := K.isRelLowerSet_faces.prop_of_mem (support_mem K x₁)
    have hval := congrFun (congrArg DFunLike.coe (congrArg Subtype.val h)) (glueInl j₂ v)
    rw [glueMapLeft_val, glueMapRight_val,
      Finsupp.mapDomain_apply_of_injective (glueInl_injective j₂),
      Finsupp.mapDomain_of_notMem_range] at hval
    · exact Finsupp.mem_support_iff.mp hv hval
    · rintro ⟨q, hq⟩
      have := (glueInl_eq_glueInr_iff hj₂ v q).mp hq.symm
      exact this.choose.elim
  have hf_new_cont : Continuous f_new := gluedMap_continuous hj₁ hj₂ hf_cont hf_T_cont hagree
  have hf_new_inj : Function.Injective f_new :=
    gluedMap_injective hj₁ hj₂ hcompat hf_inj hf_T_inj hagree fun x₁ x₂ _ _ heq ↦
      hdisj_K x₁ (hf_T_range ▸ ⟨x₂, heq.symm⟩)
  have hK_new_dim : ∀ σ ∈ K_new, σ.card ≤ dim + 1 :=
    gluedComplex_card_le j₁ j₂ hKdim hQ_T_dim
  have hK_new_atlas : HasAtlasStarImmersionLifts C K_new f_new := by
    intro w
    cases w with
    | inl v =>
      refine transfer_star_vertex_of_glueInl C K Q_T j₁ j₂ hj₁ hj₂ f f_T hK_atlas v ?_
      rintro ⟨q, hq⟩
      have := (glueInl_eq_glueInr_iff hj₂ v q).mp hq.symm
      exact this.choose.elim
    | inr q =>
      refine hasAtlasStar_vertex_of_affine_lifts C ρ hρ k K_new hf_new_inj (Sum.inr q) ?_
      intro σ hqσ
      rcases σ.2 with ⟨τ₁, _, hστ₁⟩ | ⟨τ₂, hτ₂, hστ₂⟩
      · exfalso
        obtain ⟨v, _, hv⟩ := Finset.mem_image.mp (hστ₁ ▸ hqσ)
        have hv' : Sum.inl v = Sum.inr q := hv; cases hv'
      · obtain ⟨p_τ, g_τ, hga, hgp, hgi, hgs⟩ :=
          exists_affine_stratifiedLift_bredonQuotientChartMap (C k) (ρ k) (hρ k) T hT_fin
            hT_sub hT_inv hT_Bredon hT_iso ⟨τ₂, hτ₂⟩
        exact transfer_affine_lift_of_image (C k) (glueInr j₁ j₂) (glueInr_injective hj₁ hj₂)
          (glueMapRight K Q_T j₁ j₂) (glueMapRight_val K Q_T j₁ j₂)
          (gluedMap_glueMapRight hj₁ hj₂ f f_T hagree) hστ₂.symm p_τ g_τ hga hgp hgi hgs
  refine ⟨V_new, inferInstance, K_new, f_new, hK_new_dim, hf_new_cont, hf_new_inj, hK_new_atlas,
    ?_, ?_⟩
  · rintro _ ⟨x, rfl⟩
    exact ⟨glueMapLeft K Q_T j₁ j₂ x, gluedMap_glueMapLeft hj₁ hj₂ f f_T x⟩
  · intro b hb
    obtain ⟨q, rfl⟩ := hf_T_range.symm.subset hb
    exact ⟨glueMapRight K Q_T j₁ j₂ q, gluedMap_glueMapRight hj₁ hj₂ f f_T hagree q⟩

end DisjointExtension

/-! ### 3. Overlap Chart Extension -/

section OverlapExtension

/-- Pull back a strictly affine stratified `C^∞` lift along an injective `affineRealizationMap`
`h : |K₁| → |K₂|`, preserving affineness, immersion, and open-simplex isotropy constancy. -/
private lemma affine_lift_comp_affineRealizationMap
    {B : Type u} [TopologicalSpace B] {dim : ℕ} (C₀ : OrbifoldChart.{u, v} B dim)
    {V₁ V₂ : Type*} {K₁ : AbstractSimplicialComplex V₁} {K₂ : AbstractSimplicialComplex V₂}
    (pos : V₁ → K₂.Realization) (hpos : ∀ σ ∈ K₁, ∃ τ ∈ K₂, ∀ v ∈ σ, (pos v).1.support ⊆ τ)
    {f₂ : K₂.Realization → B} (hf₁_inj : Function.Injective (f₂ ∘ affineRealizationMap pos hpos))
    (σ₁ : Face K₁) (S₂ : Face K₂) (hσ₁_S : ∀ v ∈ σ₁.1, (pos v).1.support ⊆ S₂.1)
    (hS_cov : ∀ u ∈ S₂.1, ∃ v ∈ σ₁.1, u ∈ (pos v).1.support)
    (p_e : S₂.1 → EuclideanSpace ℝ (Fin dim)) (g_e : StandardSimplex S₂.1 → C₀.chartSet)
    (hge_a : ∀ z : StandardSimplex S₂.1, (g_e z).1 = ∑ u : S₂.1, z.1 u • p_e u)
    (hge_p : ∀ z : StandardSimplex S₂.1, C₀.proj (g_e z) = f₂ (K₂.faceInclusion S₂ z))
    (hge_s : ∀ x y : StandardSimplex S₂.1, (∀ w ∈ S₂.1, 0 < x.1 w) → (∀ w ∈ S₂.1, 0 < y.1 w) →
      ∀ h : C₀.IsotropyGroup, h • g_e x = g_e x ↔ h • g_e y = g_e y) :
    ∃ (p₁ : σ₁.1 → EuclideanSpace ℝ (Fin dim)) (g₁ : StandardSimplex σ₁.1 → C₀.chartSet),
      (∀ z : StandardSimplex σ₁.1, (g₁ z).1 = ∑ v : σ₁.1, z.1 v • p₁ v) ∧
      (∀ z : StandardSimplex σ₁.1,
        C₀.proj (g₁ z) = (f₂ ∘ affineRealizationMap pos hpos) (K₁.faceInclusion σ₁ z)) ∧
      TauCeti.IsSimplexImmersion 𝓘(ℝ, EuclideanSpace ℝ (Fin dim)) ∞ (Subtype.val ∘ g₁) ∧
      (∀ x y : StandardSimplex σ₁.1, (∀ u ∈ σ₁.1, 0 < x.1 u) → (∀ u ∈ σ₁.1, 0 < y.1 u) →
        ∀ h : C₀.IsotropyGroup, h • g₁ x = g₁ x ↔ h • g₁ y = g₁ y) := by
  classical
  let h_aff := affineRealizationMap pos hpos
  let toExt : StandardSimplex σ₁.1 → StandardSimplex S₂.1 := fun z ↦
    mkStandardSimplex S₂.1 (h_aff (K₁.faceInclusion σ₁ z)).1
      (Realization.nonneg K₂ _) (Realization.sum_eq_one K₂ _)
      (fun u hu ↦ by
        rw [Finsupp.mem_support_iff, affineRealizationMap_val, faceInclusion_val] at hu
        by_contra hnot; apply hu; rw [Finsupp.sum, Finset.sum_apply']
        refine Finset.sum_eq_zero fun v hv ↦ ?_
        have h0 : (pos v).1 u = 0 := Finsupp.notMem_support_iff.mp fun hm ↦
          hnot (hσ₁_S v (StandardSimplex.support_subset z hv) hm)
        simp [h0])
  let p₁ : σ₁.1 → EuclideanSpace ℝ (Fin dim) := fun v ↦ ∑ u : S₂.1, (pos v.1).1 u.1 • p_e u
  let g₁ : StandardSimplex σ₁.1 → C₀.chartSet := g_e ∘ toExt
  have hg₁_aff : ∀ z : StandardSimplex σ₁.1, (g₁ z).1 = ∑ v : σ₁.1, z.1 v • p₁ v := fun z ↦ by
    dsimp only [g₁, Function.comp_apply]; rw [hge_a]
    have hcoord : ∀ u : S₂.1, (toExt z).1 u.1 = ∑ v : σ₁.1, z.1 v.1 * (pos v.1).1 u.1 := fun u ↦ by
      change (h_aff (K₁.faceInclusion σ₁ z)).1 u.1 = _
      rw [affineRealizationMap_val, faceInclusion_val,
        Finsupp.sum_of_support_subset z.1 (StandardSimplex.support_subset z) _
          (fun v _ ↦ zero_smul ℝ (pos v).1), Finset.sum_apply', ← Finset.sum_coe_sort σ₁.1]
      exact Finset.sum_congr rfl fun v _ ↦ by simp [smul_eq_mul]
    calc
      ∑ u : S₂.1, (toExt z).1 u.1 • p_e u =
          ∑ u : S₂.1, ∑ v : σ₁.1, (z.1 v.1 * (pos v.1).1 u.1) • p_e u :=
        Finset.sum_congr rfl fun u _ ↦ by rw [hcoord u, Finset.sum_smul]
      _ = ∑ v : σ₁.1, ∑ u : S₂.1, (z.1 v.1 * (pos v.1).1 u.1) • p_e u := Finset.sum_comm
      _ = ∑ v : σ₁.1, z.1 v.1 • p₁ v := Finset.sum_congr rfl fun v _ ↦ by
        dsimp only [p₁]; rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun u _ ↦ by rw [smul_smul]
  have hg₁_proj : ∀ z : StandardSimplex σ₁.1,
      C₀.proj (g₁ z) = (f₂ ∘ h_aff) (K₁.faceInclusion σ₁ z) := fun z ↦ by
    dsimp only [g₁, Function.comp_apply]; rw [hge_p]
    exact congrArg f₂ (Subtype.ext (by rw [faceInclusion_val]; rfl))
  have hg₁_inj : Function.Injective (Subtype.val ∘ g₁) := fun z₁ z₂ h ↦ by
    have h2 : (f₂ ∘ h_aff) (K₁.faceInclusion σ₁ z₁) = (f₂ ∘ h_aff) (K₁.faceInclusion σ₁ z₂) := by
      rw [← hg₁_proj z₁, ← hg₁_proj z₂, Subtype.ext h]
    have h3 := congrArg Subtype.val (hf₁_inj h2)
    rw [faceInclusion_val, faceInclusion_val] at h3; exact Subtype.ext h3
  have hg₁_imm :
      TauCeti.IsSimplexImmersion 𝓘(ℝ, EuclideanSpace ℝ (Fin dim)) ∞ (Subtype.val ∘ g₁) := by
    have hfn : Subtype.val ∘ g₁ = fun z : StandardSimplex σ₁.1 ↦ ∑ v : σ₁.1, z.1 v • p₁ v :=
      funext hg₁_aff
    rw [hfn]
    exact isSimplexImmersion_of_affine_injective (K₁.isRelLowerSet_faces.prop_of_mem σ₁.2) p₁
      (hfn ▸ hg₁_inj)
  refine ⟨p₁, g₁, hg₁_aff, hg₁_proj, hg₁_imm, fun x y hx hy h ↦ ?_⟩
  have hpos_ext : ∀ z : StandardSimplex σ₁.1, (∀ v ∈ σ₁.1, 0 < z.1 v) →
      ∀ u ∈ S₂.1, 0 < (toExt z).1 u := fun z hz u hu ↦ by
    obtain ⟨v₀, hv₀, huv₀⟩ := hS_cov u hu
    change 0 < (h_aff (K₁.faceInclusion σ₁ z)).1 u
    rw [affineRealizationMap_val, faceInclusion_val,
      Finsupp.sum_of_support_subset z.1 (StandardSimplex.support_subset z) _
        (fun v _ ↦ zero_smul ℝ (pos v).1), Finset.sum_apply']
    refine Finset.sum_pos' (fun v _ ↦ by
      simp only [Finsupp.smul_apply, smul_eq_mul]
      exact mul_nonneg (StandardSimplex.nonneg z v) (Realization.nonneg K₂ _ u))
      ⟨v₀, hv₀, by
        simp only [Finsupp.smul_apply, smul_eq_mul]
        exact mul_pos (hz v₀ hv₀) (Realization.pos_of_mem_support K₂ _ huv₀)⟩
  exact hge_s (toExt x) (toExt y) (hpos_ext x hx) (hpos_ext y hy) h

/-- **Overlap chart extension**: straightens `(K, f)` near `P_b (4 / 5)` via
`exists_overlap_straightened_extension`, constructs a common `H`-invariant polytopal subdivision
refining `(4 / 5) • Q k` and all `H`-translates of the straightened simplex images, extends the
induced Bredon subcomplex `Q_A` across `K_ext` via `subdivExtHomeomorph`, and glues with
`sd(T) / H` along `Q_A`. -/
theorem exists_chart_extension_overlap
    {B : Type u} [TopologicalSpace B] [T2Space B] {dim m : ℕ}
    {Index : Type*} (charts : Index → OrbifoldChart.{u, v} B dim)
    (faithfulSMul : ∀ i : Index, FaithfulSMul (charts i).IsotropyGroup (charts i).chartSet)
    (linearAction : ∀ i : Index, (charts i).IsotropyGroup →*
      (EuclideanSpace ℝ (Fin dim) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin dim)))
    (linearAction_apply : ∀ (i : Index) (g : (charts i).IsotropyGroup) (x : (charts i).chartSet),
      (g • x).1 = linearAction i g x.1)
    (compat : ∀ (i j : Index), ∀ b ∈ (charts i).targetSet ∩ (charts j).targetSet,
      ∃ k : Index, b ∈ (charts k).targetSet ∧
        Nonempty (ChartTransition (charts k) (charts i)) ∧
        Nonempty (ChartTransition (charts k) (charts j)))
    (C : Fin m → OrbifoldChart.{u, v} B dim)
    (hfaith : ∀ j, FaithfulSMul (C j).IsotropyGroup (C j).chartSet)
    (ρ : ∀ j, (C j).IsotropyGroup →*
      (EuclideanSpace ℝ (Fin dim) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin dim)))
    (hρ : ∀ j (g : (C j).IsotropyGroup) (x : (C j).chartSet), (g • x).1 = ρ j g x.1)
    (idx : Fin m → Index) (trans : ∀ j, ChartTransition (C j) (charts (idx j)))
    (Q : Fin m → Set (EuclideanSpace ℝ (Fin dim)))
    (hQpoly : ∀ j, Cslib.Polyhedra.IsPolytope (Q j))
    (hQsub : ∀ j, Q j ⊆ (C j).chartSet)
    (hQzero : ∀ j, (0 : EuclideanSpace ℝ (Fin dim)) ∈ interior (Q j))
    (hQinv : ∀ j (g : (C j).IsotropyGroup), ρ j g '' Q j = Q j)
    (k : Fin m)
    {V : Type} [Finite V] (K : AbstractSimplicialComplex V)
    (hKdim : ∀ σ ∈ K, σ.card ≤ dim + 1)
    (f : K.Realization → B) (hf_cont : Continuous f) (hf_inj : Function.Injective f)
    (hK_atlas : HasAtlasStarImmersionLifts C K f)
    {s : ℕ} (D W_prev : Fin s → Set B)
    (hD_comp : ∀ j, IsCompact (D j)) (hW_open : ∀ j, IsOpen (W_prev j))
    (hDW : ∀ j, D j ⊆ W_prev j) (hW_range : ∀ j, W_prev j ⊆ Set.range f) :
    ∃ (V_new : Type) (_ : Finite V_new) (K_new : AbstractSimplicialComplex V_new)
      (f_new : K_new.Realization → B),
      (∀ σ ∈ K_new, σ.card ≤ dim + 1) ∧
      Continuous f_new ∧
      Function.Injective f_new ∧
      HasAtlasStarImmersionLifts C K_new f_new ∧
      (∀ j : Fin s, D j ⊆ Set.range f_new) ∧
      (C k).proj '' {z : (C k).chartSet | z.1 ∈ (4 / 5 : ℝ) • Q k} ⊆ Set.range f_new := by
  classical
  -- Step 1: Straighten `(K, f)` near `P_b (4 / 5)` inside chart `C k`.
  obtain ⟨V_ext, hV_ext_fin, K_ext, f_ext, hK_ext_dim, hf_ext_cont, hf_ext_inj, hK_ext_atlas,
    hD_range, hA_affine⟩ :=
    exists_overlap_straightened_extension charts faithfulSMul linearAction linearAction_apply
      compat C hfaith ρ hρ idx trans Q hQpoly hQsub hQzero hQinv k K hKdim f hf_cont hf_inj
      hK_atlas D W_prev hD_comp hW_open hDW hW_range
  let E := EuclideanSpace ℝ (Fin dim)
  let P₀ : Set E := (4 / 5 : ℝ) • Q k
  let P_b1 : Set B := (C k).proj '' {z : (C k).chartSet | z.1 ∈ P₀}
  let A_faces : Set (Finset V_ext) :=
    {ρ_f ∈ K_ext.faces | ∃ τ ∈ K_ext.faces, ρ_f ⊆ τ ∧
      ∃ y : K_ext.Realization, y.1.support ⊆ τ ∧ f_ext y ∈ P_b1}
  have hAsub : A_faces ⊆ K_ext.faces := fun _ h ↦ h.1
  have hAlow : IsRelLowerSet A_faces Finset.Nonempty := by
    intro ρ₂ hA₂
    obtain ⟨hρ₂K, τ, hτK, hρ₂τ, y, hyτ, hfy⟩ := hA₂
    refine ⟨K_ext.isRelLowerSet_faces.prop_of_mem hρ₂K, fun ρ₁ h12 hne₁ ↦
      ⟨K_ext.isRelLowerSet_faces.mem_of_le hρ₂K h12 hne₁, τ, hτK, h12.trans hρ₂τ, y, hyτ, hfy⟩⟩
  -- Choose affine stratified lifts `(p_A, g_A)` for every face in `A_faces`.
  let AFace := {τ : Face K_ext // τ.1 ∈ A_faces}
  have hAFace_lift : ∀ τ : AFace,
      ∃ (p : τ.1.1 → E) (g : StandardSimplex τ.1.1 → (C k).chartSet),
        (∀ z, (g z).1 = ∑ a : τ.1.1, z.1 a • p a) ∧
        (∀ z, (C k).proj (g z) = f_ext (K_ext.faceInclusion τ.1 z)) ∧
        TauCeti.IsSimplexImmersion 𝓘(ℝ, E) ∞ (Subtype.val ∘ g) ∧
        (∀ x y : StandardSimplex τ.1.1, (∀ u ∈ τ.1.1, 0 < x.1 u) → (∀ u ∈ τ.1.1, 0 < y.1 u) →
          ∀ h : (C k).IsotropyGroup, h • g x = g x ↔ h • g y = g y) := fun τ ↦ by
    obtain ⟨u, hu⟩ := K_ext.isRelLowerSet_faces.prop_of_mem τ.1.2
    exact hA_affine τ.1 ⟨u, hu, hAlow.mem_of_le τ.2 (Finset.singleton_subset_iff.mpr hu)
      (Finset.singleton_nonempty u)⟩
  let p_A : ∀ τ : AFace, τ.1.1 → E := fun τ ↦ (hAFace_lift τ).choose
  let g_A : ∀ τ : AFace, StandardSimplex τ.1.1 → (C k).chartSet :=
    fun τ ↦ (hAFace_lift τ).choose_spec.choose
  have hg_A_aff : ∀ (τ : AFace) (z : StandardSimplex τ.1.1),
      (g_A τ z).1 = ∑ a : τ.1.1, z.1 a • p_A τ a :=
    fun τ ↦ (hAFace_lift τ).choose_spec.choose_spec.1
  have hg_A_proj : ∀ (τ : AFace) (z : StandardSimplex τ.1.1),
      (C k).proj (g_A τ z) = f_ext (K_ext.faceInclusion τ.1 z) :=
    fun τ ↦ (hAFace_lift τ).choose_spec.choose_spec.2.1
  -- Step 2: Finite `H`-invariant polytope family `ℱ` and equivariant barycentric subdivision `T`.
  let S_A : AFace → Set E := fun τ ↦ convexHull ℝ (Set.range (p_A τ))
  let ℱ : Set (Set E) :=
    {P₀} ∪ Set.range (fun pair : AFace × (C k).IsotropyGroup ↦ ρ k pair.2 '' S_A pair.1)
  have hℱ_fin : ℱ.Finite := (Set.finite_singleton P₀).union (Set.finite_range _)
  have hℱ_poly : ∀ P ∈ ℱ, Cslib.Polyhedra.IsPolytope P := by
    intro P hP
    rcases hP with hP0 | ⟨⟨τ, h⟩, rfl⟩
    · exact (Set.mem_singleton_iff.mp hP0) ▸ isPolytope_smul (hQpoly k) (4 / 5 : ℝ)
    · exact (Cslib.Polyhedra.isPolytope_convexHull (Set.finite_range (p_A τ))).image
        (ρ k h).toLinearEquiv.toLinearMap.toAffineMap
  have hℱ_inv : ∀ h : (C k).IsotropyGroup, ∀ P ∈ ℱ, ρ k h '' P ∈ ℱ := by
    intro h P hP
    rcases hP with hP0 | ⟨⟨τ, h₀⟩, rfl⟩
    · left; rw [Set.mem_singleton_iff.mp hP0]
      exact Set.mem_singleton_iff.mpr
        (image_smul_interior_invariant (ρ k) (hQinv k) (4 / 5 : ℝ) h).1
    · right; refine ⟨⟨τ, h * h₀⟩, ?_⟩
      ext x; simp only [Set.mem_image, map_mul]
      constructor
      · rintro ⟨y, hy, rfl⟩; exact ⟨ρ k h₀ y, ⟨y, hy, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; exact ⟨y, hy, rfl⟩
  have hP₀_sub : P₀ ⊆ (C k).chartSet :=
    (smul_polytope_subset_self (hQpoly k) (hQzero k) (by norm_num) (by norm_num)).trans (hQsub k)
  have hS_A_sub : ∀ (τ : AFace) (h : (C k).IsotropyGroup),
      ρ k h '' S_A τ ⊆ (C k).chartSet := by
    rintro τ h _ ⟨x, hx, rfl⟩
    obtain ⟨z, rfl⟩ := (mem_convexHull_range_iff_standardSimplex (p_A τ) x).mp hx
    rw [← hg_A_aff τ z, ← hρ k h (g_A τ z)]
    exact (h • g_A τ z).2
  obtain ⟨C_H, -, -, -, -, -, hT_space, hT_cov, hT_fin, -, hT_inv, hT_Bredon, hT_iso⟩ :=
    exists_equivariant_polytopal_barycentricSubdivision (ρ k) hℱ_fin hℱ_poly hℱ_inv
  let T := C_H.barycentricSubdivision
  have hT_sub : T.space ⊆ (C k).chartSet := by
    intro x hx
    rw [hT_space] at hx
    obtain ⟨P, hP, hxP⟩ := Set.mem_iUnion₂.mp hx
    rcases hP with hP0 | ⟨⟨τ, h⟩, rfl⟩
    · exact hP₀_sub ((Set.mem_singleton_iff.mp hP0) ▸ hxP)
    · exact hS_A_sub τ h hxP
  let _ := geometricVertexMulAction (ρ k) T hT_inv
  let K_T := toAbstractSimplicialComplex T
  let hK_T_inv : ∀ h : (C k).IsotropyGroup, ∀ σ ∈ K_T, σ.image (h • ·) ∈ K_T :=
    fun h _ hσ ↦ toAbstract_inv_of_geometric_inv (ρ k) T hT_inv h hσ
  let _ := faceMulAction K_T hK_T_inv
  let q_mk : Face K_T.toPreAbstractSimplicialComplex →
      Quotient (MulAction.orbitRel (C k).IsotropyGroup (Face K_T.toPreAbstractSimplicialComplex)) :=
    Quotient.mk''
  let V_QT := Quotient (MulAction.orbitRel (C k).IsotropyGroup
    (Face K_T.toPreAbstractSimplicialComplex))
  let Q_T := bredonQuotientComplex K_T hK_T_inv
  let sdK := TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
    K_T.toPreAbstractSimplicialComplex
  let eSD := AbstractSimplicialComplex.barycentricSubdivisionRealizationHomeomorph K_T
  let eSp := realizationHomeomorphSpace T hT_fin
  let q_real := (bredonQuotientSimplicialMap K_T hK_T_inv).realizationMap
  have _ : Finite (GeometricVertex T) := finite_geometricVertex hT_fin
  have _ : Finite V_QT := Quotient.finite _
  let f_T : Q_T.Realization → B :=
    bredonQuotientChartMap (C k) (ρ k) (hρ k) T hT_fin hT_sub hT_inv hT_Bredon
  have hf_T_cont : Continuous f_T :=
    bredonQuotientChartMap_continuous (C k) (ρ k) (hρ k) T hT_fin hT_sub hT_inv hT_Bredon
  have hf_T_inj : Function.Injective f_T :=
    bredonQuotientChartMap_injective (C k) (ρ k) (hρ k) T hT_fin hT_sub hT_inv hT_Bredon
  have hf_T_range : Set.range f_T = (C k).proj '' {z : (C k).chartSet | z.1 ∈ T.space} :=
    bredonQuotientChartMap_range (C k) (ρ k) (hρ k) T hT_fin hT_sub hT_inv hT_Bredon
  have hQ_T_dim : ∀ σ ∈ Q_T, σ.card ≤ dim + 1 :=
    fun _ hσ ↦ geometricBredonQuotient_card_le (ρ k) T hT_inv hσ
  -- Step 3: `H`-invariant subcomplex `T_A ≤ K_T` and full Bredon subcomplex `Q_A ≤ Q_T`.
  let T_A : PreAbstractSimplicialComplex (GeometricVertex T) :=
    { faces := {σ ∈ K_T.faces | ∃ (τ : AFace) (h : (C k).IsotropyGroup),
        (σ.image Subtype.val : Set E) ⊆ ρ k h '' S_A τ}
      isRelLowerSet_faces := by
        intro σ₂ ⟨hσ₂K, τ, h, hsub⟩
        refine ⟨K_T.isRelLowerSet_faces.prop_of_mem hσ₂K, fun σ₁ h12 hne₁ ↦
          ⟨K_T.isRelLowerSet_faces.mem_of_le hσ₂K h12 hne₁, τ, h,
            (Finset.coe_subset.mpr (Finset.image_subset_image h12)).trans hsub⟩⟩ }
  have hT_A_inv : ∀ h' : (C k).IsotropyGroup, ∀ σ ∈ T_A, σ.image (h' • ·) ∈ T_A := by
    intro h' σ ⟨hσK, τ, h, hsub⟩
    refine ⟨hK_T_inv h' σ hσK, τ, h' * h, ?_⟩
    intro x hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨y, hy, hyw⟩ := hsub (Finset.mem_coe.mpr (Finset.mem_image_of_mem Subtype.val hw))
    refine ⟨y, hy, ?_⟩
    change ρ k (h' * h) y = ρ k h' w.1
    rw [map_mul]; exact congrArg (ρ k h') hyw
  let Q_A_pre : PreAbstractSimplicialComplex V_QT := (K_T.subdivisionSubcomplex T_A).map q_mk
  have hQ_A_full : IsFullSubcomplex Q_A_pre Q_T :=
    bredonQuotient_subdivisionSubcomplex_isFull K_T hK_T_inv hT_A_inv
  let V_QA := {q : V_QT // ({q} : Finset V_QT) ∈ Q_A_pre}
  let Q_A : AbstractSimplicialComplex V_QA :=
    { faces := {ρ_q : Finset V_QA | ρ_q.image Subtype.val ∈ Q_A_pre}
      isRelLowerSet_faces := fun ρ₂ h2 ↦
        ⟨Finset.image_nonempty.mp (Q_A_pre.isRelLowerSet_faces.prop_of_mem h2), fun ρ₁ h12 hne₁ ↦
          Q_A_pre.isRelLowerSet_faces.mem_of_le h2 (Finset.image_subset_image h12) (hne₁.image _)⟩
      singleton_mem := fun q ↦ by simpa using q.2 }
  let ι_QA_sim : PreAbstractSimplicialComplex.SimplicialMap
      Q_A.toPreAbstractSimplicialComplex Q_T.toPreAbstractSimplicialComplex :=
    ⟨Subtype.val, fun _ hρ ↦ hQ_A_full.1 hρ⟩
  let ι_QA : Q_A.Realization → Q_T.Realization := ι_QA_sim.realizationMap
  have hι_QA_inj : Function.Injective ι_QA := fun a₁ a₂ ha ↦ Subtype.ext <| by
    have h1 := congrArg Subtype.val ha
    rw [SimplicialMap.realizationMap_val, SimplicialMap.realizationMap_val] at h1
    ext q
    have h2 : (Finsupp.mapDomain Subtype.val a₁.1) q.1 =
        (Finsupp.mapDomain Subtype.val a₂.1) q.1 := congrFun (congrArg DFunLike.coe h1) q.1
    rwa [Finsupp.mapDomain_apply_of_injective Subtype.val_injective,
      Finsupp.mapDomain_apply_of_injective Subtype.val_injective] at h2
  -- Helper: Euclidean barycenter of a face `σ : Face K_T`.
  let baryE : Face K_T.toPreAbstractSimplicialComplex → E := fun σ ↦
    (eSp (eSD (sdK.vertex σ))).1
  have hbaryE_eq : ∀ σ : Face K_T.toPreAbstractSimplicialComplex,
      baryE σ = ((σ.1.card : ℝ)⁻¹ : ℝ) • ∑ v ∈ σ.1, v.1 := fun σ ↦ by
    dsimp only [baryE]
    have heSD_v : (eSD (sdK.vertex σ)).1 = K_T.faceBarycenter σ := by
      have h1 := congrArg Subtype.val
        (AbstractSimplicialComplex.barycentricSubdivisionRealizationHomeomorph_apply K_T
          (sdK.vertex σ))
      rw [h1, AbstractSimplicialComplex.barycentricSubdivisionRealizationMap_val,
        AbstractSimplicialComplex.barycentricSubdivisionLinearMap_eq_linearCombination,
        Finsupp.linearCombination_apply, AbstractSimplicialComplex.vertex_val,
        Finsupp.sum_single_index (zero_smul ℝ (K_T.faceBarycenter σ)), one_smul]
    rw [realizationHomeomorphSpace_val, heSD_v]
    have hsupp : (K_T.faceBarycenter σ).support ⊆ σ.1 := fun v hv ↦ by
      rw [Finsupp.mem_support_iff, AbstractSimplicialComplex.faceBarycenter_apply] at hv
      by_contra hnot; simp [hnot] at hv
    rw [Finsupp.sum_of_support_subset _ hsupp (fun v s ↦ s • v.1) (fun _ _ ↦ zero_smul ℝ _),
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    simp only [AbstractSimplicialComplex.faceBarycenter_apply, hv, ↓reduceIte]
  have hbaryE_mem : ∀ (σ : Face K_T.toPreAbstractSimplicialComplex) (τ : AFace)
      (h : (C k).IsotropyGroup),
      (σ.1.image Subtype.val : Set E) ⊆ ρ k h '' S_A τ → baryE σ ∈ ρ k h '' S_A τ := by
    intro σ τ h hsub
    rw [hbaryE_eq, Finset.smul_sum]
    have hcard_pos : (0 : ℝ) < (σ.1.card : ℝ) :=
      Nat.cast_pos.mpr (K_T.isRelLowerSet_faces.prop_of_mem σ.2).card_pos
    have hconv : Convex ℝ (ρ k h '' S_A τ) :=
      (convex_convexHull ℝ _).linear_image (ρ k h).toLinearEquiv.toLinearMap
    refine hconv.sum_mem (fun _ _ ↦ inv_nonneg.mpr hcard_pos.le) ?_ (fun v hv ↦
      hsub (Finset.mem_coe.mpr (Finset.mem_image_of_mem Subtype.val hv)))
    rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hcard_pos.ne']
  have hf_T_vertex : ∀ σ : Face K_T.toPreAbstractSimplicialComplex,
      f_T (Q_T.vertex (q_mk σ)) = (C k).proj ⟨baryE σ, hT_sub (eSp (eSD (sdK.vertex σ))).2⟩ := by
    intro σ
    have hq_v : q_real (sdK.vertex σ) = Q_T.vertex (q_mk σ) := Subtype.ext <| by
      rw [SimplicialMap.realizationMap_val, AbstractSimplicialComplex.vertex_val,
        AbstractSimplicialComplex.vertex_val]
      exact Finsupp.mapDomain_single
    rw [← hq_v]
    exact bredonQuotientChartMap_apply_mk (C k) (ρ k) (hρ k) T hT_fin hT_sub hT_inv hT_Bredon _
  -- Step 4: Vertex placement `pos_A : V_QA → K_ext.Realization` and exact properties.
  have hvertex_lift : ∀ q : V_QA, ∃ y : K_ext.Realization,
      f_ext y = f_T (Q_T.vertex q.1) ∧ y.1.support ∈ A_faces := by
    intro q
    obtain ⟨σ, hσT, hqσ⟩ := PreAbstractSimplicialComplex.singleton_mem_map_iff.mp q.2
    have hσA : σ.1 ∈ T_A :=
      ((AbstractSimplicialComplex.mem_subdivisionSubcomplex_iff K_T T_A).mp hσT).2 σ
        (Finset.mem_singleton_self σ)
    obtain ⟨_, τ, h, hsub⟩ := hσA
    obtain ⟨x_E, hx_S, hx_eq⟩ := hbaryE_mem σ τ h hsub
    obtain ⟨z, hz⟩ := (mem_convexHull_range_iff_standardSimplex (p_A τ) x_E).mp hx_S
    refine ⟨K_ext.faceInclusion τ.1 z, ?_, ?_⟩
    · rw [← hg_A_proj τ z, ← hqσ, hf_T_vertex σ]
      have hchart : (⟨baryE σ, hT_sub (eSp (eSD (sdK.vertex σ))).2⟩ : (C k).chartSet) =
          h • g_A τ z := Subtype.ext (by
        rw [hρ k h (g_A τ z), hg_A_aff τ z, hz, hx_eq])
      rw [hchart, (C k).proj_smul]
    · have hsupp : (K_ext.faceInclusion τ.1 z).1.support ⊆ τ.1.1 := by
        rw [faceInclusion_val]; exact StandardSimplex.support_subset z
      exact hAlow.mem_of_le τ.2 hsupp
        (K_ext.isRelLowerSet_faces.prop_of_mem (support_mem K_ext _))
  let pos_A : V_QA → K_ext.Realization := fun q ↦ (hvertex_lift q).choose
  have hpos_A_proj : ∀ q : V_QA, f_ext (pos_A q) = f_T (Q_T.vertex q.1) :=
    fun q ↦ (hvertex_lift q).choose_spec.1
  -- Chain-level compatibility: every face `ρ_q ∈ Q_A` lifts to a single `(τ, h)` in `A_faces`.
  have hQA_face_lift : ∀ ρ_q : Finset V_QA, ρ_q ∈ Q_A →
      ∃ (τ : AFace) (h : (C k).IsotropyGroup)
        (c : Finset (Face K_T.toPreAbstractSimplicialComplex)),
        c ∈ K_T.subdivisionSubcomplex T_A ∧ c.image q_mk = ρ_q.image Subtype.val ∧
        (∀ σ ∈ c, (σ.1.image Subtype.val : Set E) ⊆ ρ k h '' S_A τ) ∧
        (∀ q ∈ ρ_q, (pos_A q).1.support ⊆ τ.1.1) ∧
        (∀ q ∈ ρ_q, ∀ σ ∈ c, q_mk σ = q.1 →
          ρ k h⁻¹ (baryE σ) = ∑ v : τ.1.1, (pos_A q).1 v • p_A τ v) := by
    intro ρ_q hρ_q
    obtain ⟨c, hc_sub, hc_img⟩ := PreAbstractSimplicialComplex.mem_map_iff.mp hρ_q
    obtain ⟨hc_sd, hc_TA⟩ :=
      (AbstractSimplicialComplex.mem_subdivisionSubcomplex_iff K_T T_A).mp hc_sub
    have hc_chain := TauCeti.PreAbstractSimplicialComplex.mem_barycentricSubdivision_iff.mp hc_sd
    obtain ⟨σmax, hσmax_mem, hσmax_top⟩ :=
      Finset.exists_max_image c (fun σ ↦ σ.1.card) hc_chain.1
    have hsub_max : ∀ σ ∈ c, σ.1 ⊆ σmax.1 := fun σ hσ ↦ by
      by_cases heq : σ = σmax
      · exact heq ▸ Finset.Subset.rfl
      · rcases hc_chain.2 hσ hσmax_mem heq with hle | hle
        · exact hle
        · exact (Finset.eq_of_subset_of_card_le hle (hσmax_top σ hσ)).symm ▸ Finset.Subset.rfl
    obtain ⟨_, τ, h, hmax_sub⟩ := hc_TA σmax hσmax_mem
    have hc_in : ∀ σ ∈ c, (σ.1.image Subtype.val : Set E) ⊆ ρ k h '' S_A τ := fun σ hσ ↦
      (Finset.coe_subset.mpr (Finset.image_subset_image (hsub_max σ hσ))).trans hmax_sub
    have hq_pos : ∀ q ∈ ρ_q, ∀ σ ∈ c, q_mk σ = q.1 →
        (pos_A q).1.support ⊆ τ.1.1 ∧
        ρ k h⁻¹ (baryE σ) = ∑ v : τ.1.1, (pos_A q).1 v • p_A τ v := by
      intro q _ σ hσ hqσ
      obtain ⟨x_E, hx_S, hx_eq⟩ := hbaryE_mem σ τ h (hc_in σ hσ)
      obtain ⟨z, hz⟩ := (mem_convexHull_range_iff_standardSimplex (p_A τ) x_E).mp hx_S
      have hpos_eq : pos_A q = K_ext.faceInclusion τ.1 z := hf_ext_inj (by
        rw [hpos_A_proj q, ← hqσ, hf_T_vertex σ, ← hg_A_proj τ z]
        have hchart : (⟨baryE σ, hT_sub (eSp (eSD (sdK.vertex σ))).2⟩ : (C k).chartSet) =
            h • g_A τ z := Subtype.ext (by
          rw [hρ k h (g_A τ z), hg_A_aff τ z, hz, hx_eq])
        rw [hchart, (C k).proj_smul])
      refine ⟨by rw [hpos_eq, faceInclusion_val]; exact StandardSimplex.support_subset z, ?_⟩
      have hinv : ρ k h⁻¹ (baryE σ) = x_E := by
        rw [← hx_eq]
        calc
          ρ k h⁻¹ (ρ k h x_E) = ρ k (h⁻¹ * h) x_E := by rw [map_mul]; rfl
          _ = x_E := by simp
      rw [hinv, ← hz]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [hpos_eq, faceInclusion_val]
    refine ⟨τ, h, c, hc_sub, hc_img, hc_in, fun q hq ↦ ?_, fun q hq σ hσ hqσ ↦
      (hq_pos q hq σ hσ hqσ).2⟩
    obtain ⟨σ, hσ, hqσ⟩ := Finset.mem_image.mp (hc_img.symm ▸ Finset.mem_image_of_mem _ hq)
    exact (hq_pos q hq σ hσ hqσ).1
  have hpos_A_hpos : ∀ ρ_q ∈ Q_A, ∃ τ ∈ A_faces, ∀ q ∈ ρ_q, (pos_A q).1.support ⊆ τ := by
    intro ρ_q hρ_q
    obtain ⟨τ, _, _, _, _, _, hsupp, _⟩ := hQA_face_lift ρ_q hρ_q
    exact ⟨τ.1.1, τ.2, hsupp⟩
  have hpos_A_K : ∀ ρ_q ∈ Q_A, ∃ τ ∈ K_ext, ∀ q ∈ ρ_q, (pos_A q).1.support ⊆ τ :=
    fun ρ_q hρ_q ↦ let ⟨τ, hτ, hs⟩ := hpos_A_hpos ρ_q hρ_q; ⟨τ, hAsub hτ, hs⟩
  -- Key agreement: `f_ext (affineRealizationMap pos_A hpos_A_K a) = f_T (ι_QA a)` for all `a`.
  have haff_eq_fT : ∀ a : Q_A.Realization,
      f_ext (affineRealizationMap pos_A hpos_A_K a) = f_T (ι_QA a) := by
    intro a
    set ρ_q := a.1.support
    have hρ_q : ρ_q ∈ Q_A := support_mem Q_A a
    obtain ⟨τ, h, c, hc_sub, hc_img, _, hsupp, hlin⟩ := hQA_face_lift ρ_q hρ_q
    obtain ⟨hc_sd, _⟩ :=
      (AbstractSimplicialComplex.mem_subdivisionSubcomplex_iff K_T T_A).mp hc_sub
    have hmem_c : ∀ q : ρ_q, ∃ σ ∈ c, q_mk σ = q.1.1 := fun q ↦
      Finset.mem_image.mp (hc_img.symm ▸ Finset.mem_image_of_mem Subtype.val q.2)
    let liftV : ρ_q → Face K_T.toPreAbstractSimplicialComplex := fun q ↦ (hmem_c q).choose
    have hliftV_mem : ∀ q : ρ_q, liftV q ∈ c := fun q ↦ (hmem_c q).choose_spec.1
    have hliftV_q : ∀ q : ρ_q, q_mk (liftV q) = q.1.1 := fun q ↦ (hmem_c q).choose_spec.2
    have hliftV_inj : Function.Injective liftV := fun q₁ q₂ heq ↦
      Subtype.ext (Subtype.ext ((hliftV_q q₁).symm.trans ((congrArg q_mk heq).trans (hliftV_q q₂))))
    let u : sdK.Realization :=
      ⟨Finsupp.mapDomain liftV (Finsupp.subtypeDomain (· ∈ ρ_q) a.1), by
        refine TauCeti.mem_standardGeometricComplex_space_iff.mpr ⟨?_, ?_, ?_⟩
        · intro σ
          by_cases hσ : σ ∈ Set.range liftV
          · obtain ⟨q, rfl⟩ := hσ
            rw [Finsupp.mapDomain_apply_of_injective hliftV_inj]
            exact Realization.nonneg Q_A a q.1
          · rw [Finsupp.mapDomain_of_notMem_range _ _ hσ]
        · rw [Finsupp.sum_mapDomain_index (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]
          calc
            (Finsupp.subtypeDomain (· ∈ ρ_q) a.1).sum (fun _ r ↦ r) =
                ∑ q : ρ_q, a.1 q.1 := by rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]; rfl
            _ = ∑ q ∈ ρ_q, a.1 q := Finset.sum_coe_sort ρ_q (fun q ↦ a.1 q)
            _ = 1 := Realization.sum_eq_one Q_A a
        · refine sdK.isRelLowerSet_faces.mem_of_le hc_sd ?_ ?_
          · intro σ hσ
            obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hσ)
            exact hliftV_mem q
          · obtain ⟨q, hq⟩ := Q_A.isRelLowerSet_faces.prop_of_mem hρ_q
            refine ⟨liftV ⟨q, hq⟩, Finsupp.mem_support_iff.mpr ?_⟩
            rw [Finsupp.mapDomain_apply_of_injective hliftV_inj]
            simpa only [Finsupp.subtypeDomain_apply] using Finsupp.mem_support_iff.mp hq⟩
    have hq_u : q_real u = ι_QA a := Subtype.ext <| by
      rw [SimplicialMap.realizationMap_val, SimplicialMap.realizationMap_val]
      change Finsupp.mapDomain q_mk (Finsupp.mapDomain liftV (Finsupp.subtypeDomain (· ∈ ρ_q) a.1))
        = Finsupp.mapDomain Subtype.val a.1
      rw [← Finsupp.mapDomain_comp]
      ext w
      by_cases hw : ∃ q : ρ_q, q.1.1 = w
      · obtain ⟨q, rfl⟩ := hw
        have hcomp : q_mk ∘ liftV = fun q' : ρ_q ↦ q'.1.1 := funext hliftV_q
        rw [hcomp]
        have hinj_c : Function.Injective (fun q' : ρ_q ↦ q'.1.1) :=
          Subtype.val_injective.comp Subtype.val_injective
        rw [Finsupp.mapDomain_apply_of_injective hinj_c,
          Finsupp.mapDomain_apply_of_injective Subtype.val_injective]
        rfl
      · have hcomp : q_mk ∘ liftV = fun q' : ρ_q ↦ q'.1.1 := funext hliftV_q
        rw [hcomp, Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨q, rfl⟩; exact hw ⟨q, rfl⟩)]
        by_cases hw' : w ∈ Set.range (Subtype.val : V_QA → V_QT)
        · obtain ⟨q, rfl⟩ := hw'
          rw [Finsupp.mapDomain_apply_of_injective Subtype.val_injective]
          symm; refine Finsupp.notMem_support_iff.mp fun hmem ↦ hw ⟨⟨q, hmem⟩, rfl⟩
        · rw [Finsupp.mapDomain_of_notMem_range _ _ hw']
    have heSp_u : (eSp (eSD u)).1 = ∑ q : ρ_q, a.1 q.1 • baryE (liftV q) := by
      have heSD_u : (eSD u).1 = u.1.sum fun σ r ↦ r • K_T.faceBarycenter σ := by
        have h1 := congrArg Subtype.val
          (AbstractSimplicialComplex.barycentricSubdivisionRealizationHomeomorph_apply K_T u)
        rw [h1, AbstractSimplicialComplex.barycentricSubdivisionRealizationMap_val,
          AbstractSimplicialComplex.barycentricSubdivisionLinearMap_eq_linearCombination,
          Finsupp.linearCombination_apply]
        rfl
      rw [realizationHomeomorphSpace_val, heSD_u]
      have hlinE : ∀ (μ : GeometricVertex T →₀ ℝ),
          μ.sum (fun v r ↦ r • v.1) =
            Finsupp.linearCombination ℝ (fun v : GeometricVertex T ↦ v.1) μ :=
        fun _ ↦ (Finsupp.linearCombination_apply ℝ _).symm
      rw [hlinE, map_finsuppSum]
      have h1 : (u.1.sum fun σ r ↦
          Finsupp.linearCombination ℝ (fun v : GeometricVertex T ↦ v.1)
            (r • K_T.faceBarycenter σ)) =
          Finsupp.linearCombination ℝ (fun σ ↦ baryE σ) u.1 := by
        rw [Finsupp.linearCombination_apply]
        refine Finsupp.sum_congr fun σ _ ↦ ?_
        rw [map_smul]; congr 1
        rw [Finsupp.linearCombination_apply, hbaryE_eq σ, Finset.smul_sum]
        have hsupp_b : (K_T.faceBarycenter σ).support ⊆ σ.1 := fun v hv ↦ by
          rw [Finsupp.mem_support_iff, AbstractSimplicialComplex.faceBarycenter_apply] at hv
          by_contra hnot; simp [hnot] at hv
        rw [Finsupp.sum_of_support_subset _ hsupp_b (fun v r ↦ r • v.1) (fun _ _ ↦ zero_smul ℝ _)]
        refine Finset.sum_congr rfl fun v hv ↦ ?_
        simp only [AbstractSimplicialComplex.faceBarycenter_apply, hv, ↓reduceIte]
      rw [h1]
      change Finsupp.linearCombination ℝ (fun σ ↦ baryE σ)
          (Finsupp.mapDomain liftV (Finsupp.subtypeDomain (· ∈ ρ_q) a.1)) = _
      rw [Finsupp.linearCombination_mapDomain, Finsupp.linearCombination_apply,
        Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
      rfl
    let x_aff := affineRealizationMap pos_A hpos_A_K a
    have hx_supp : x_aff.1.support ⊆ τ.1.1 := by
      intro w hw
      rw [Finsupp.mem_support_iff, affineRealizationMap_val] at hw
      by_contra hnot; apply hw
      rw [Finsupp.sum, Finset.sum_apply']
      refine Finset.sum_eq_zero fun q hq ↦ ?_
      have hw0 : (pos_A q).1 w = 0 :=
        Finsupp.notMem_support_iff.mp fun hmem ↦ hnot (hsupp q hq hmem)
      simp [hw0]
    let z_aff : StandardSimplex τ.1.1 :=
      mkStandardSimplex τ.1.1 x_aff.1 (Realization.nonneg K_ext x_aff)
        (Realization.sum_eq_one K_ext x_aff) hx_supp
    have hx_face : x_aff = K_ext.faceInclusion τ.1 z_aff :=
      Subtype.ext (by rw [faceInclusion_val]; rfl)
    change f_ext x_aff = f_T (ι_QA a)
    rw [hx_face, ← hg_A_proj τ z_aff, ← hq_u]
    change (C k).proj (g_A τ z_aff) =
      bredonQuotientChartMap (C k) (ρ k) (hρ k) T hT_fin hT_sub hT_inv hT_Bredon (q_real u)
    rw [bredonQuotientChartMap_apply_mk]
    have hchart_eq : (⟨(eSp (eSD u)).1, hT_sub (eSp (eSD u)).2⟩ : (C k).chartSet) =
        h • g_A τ z_aff := Subtype.ext <| by
      rw [hρ k h (g_A τ z_aff)]
      apply (ρ k h⁻¹).injective
      have hinv_id : ρ k h⁻¹ (ρ k h (g_A τ z_aff).1) = (g_A τ z_aff).1 := by
        calc
          ρ k h⁻¹ (ρ k h (g_A τ z_aff).1) = ρ k (h⁻¹ * h) (g_A τ z_aff).1 := by rw [map_mul]; rfl
          _ = (g_A τ z_aff).1 := by simp
      rw [hinv_id, heSp_u, map_sum, hg_A_aff τ z_aff]
      have hcoord : ∀ v : τ.1.1, z_aff.1 v = ∑ q : ρ_q, a.1 q.1 * (pos_A q.1).1 v := fun v ↦ by
        change x_aff.1 v = _
        rw [affineRealizationMap_val, Finsupp.sum, Finset.sum_apply', ← Finset.sum_coe_sort ρ_q]
        exact Finset.sum_congr rfl fun q _ ↦ by simp [smul_eq_mul]
      calc
        ∑ q : ρ_q, ρ k h⁻¹ (a.1 q.1 • baryE (liftV q)) =
            ∑ q : ρ_q, a.1 q.1 • ∑ v : τ.1.1, (pos_A q.1).1 v • p_A τ v :=
          Finset.sum_congr rfl fun q _ ↦ by
            rw [map_smul, hlin q.1 q.2 (liftV q) (hliftV_mem q) (hliftV_q q)]
        _ = ∑ q : ρ_q, ∑ v : τ.1.1, (a.1 q.1 * (pos_A q.1).1 v) • p_A τ v :=
          Finset.sum_congr rfl fun q _ ↦ by
            rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun v _ ↦ by rw [smul_smul]
        _ = ∑ v : τ.1.1, ∑ q : ρ_q, (a.1 q.1 * (pos_A q.1).1 v) • p_A τ v := Finset.sum_comm
        _ = ∑ v : τ.1.1, z_aff.1 v • p_A τ v :=
          Finset.sum_congr rfl fun v _ ↦ by rw [hcoord v, Finset.sum_smul]
    rw [hchart_eq, (C k).proj_smul]
  have hpos_A_inj : Function.Injective (affineRealizationMap pos_A hpos_A_K) :=
    fun a₁ a₂ ha ↦ hι_QA_inj (hf_T_inj (by rw [← haff_eq_fT a₁, ← haff_eq_fT a₂, ha]))
  have hpos_A_range : Set.range (affineRealizationMap pos_A hpos_A_K) =
      {x : K_ext.Realization | x.1.support ∈ A_faces} := by
    ext x; constructor
    · rintro ⟨a, rfl⟩
      obtain ⟨τ, hτA, hsupp⟩ := hpos_A_hpos a.1.support (support_mem Q_A a)
      have hsub : (affineRealizationMap pos_A hpos_A_K a).1.support ⊆ τ := by
        intro w hw; rw [Finsupp.mem_support_iff, affineRealizationMap_val] at hw
        by_contra hnot; apply hw; rw [Finsupp.sum, Finset.sum_apply']
        refine Finset.sum_eq_zero fun q hq ↦ ?_
        have hw0 : (pos_A q).1 w = 0 :=
          Finsupp.notMem_support_iff.mp fun hmem ↦ hnot (hsupp q hq hmem)
        simp [hw0]
      exact hAlow.mem_of_le hτA hsub (K_ext.isRelLowerSet_faces.prop_of_mem (support_mem K_ext _))
    · intro hxA
      let τ : AFace := ⟨⟨x.1.support, support_mem K_ext x⟩, hxA⟩
      let z_x : StandardSimplex τ.1.1 :=
        mkStandardSimplex τ.1.1 x.1 (Realization.nonneg K_ext x)
          (Realization.sum_eq_one K_ext x) Subset.rfl
      have hx_face : x = K_ext.faceInclusion τ.1 z_x := Subtype.ext (by rw [faceInclusion_val]; rfl)
      have he_mem : (g_A τ z_x).1 ∈ ρ k 1 '' S_A τ :=
        ⟨(g_A τ z_x).1, (mem_convexHull_range_iff_standardSimplex (p_A τ) _).mpr
          ⟨z_x, (hg_A_aff τ z_x).symm⟩, by simp⟩
      obtain ⟨s_T, hs_T, hs_sub, he_hull⟩ :=
        hT_cov (ρ k 1 '' S_A τ) (Or.inr ⟨⟨τ, 1⟩, rfl⟩) (g_A τ z_x).1 he_mem
      have hs_verts : ∀ v ∈ s_T, ({v} : Finset E) ∈ T.faces := fun v hv ↦
        T.down_closed hs_T (Finset.singleton_subset_iff.mpr hv) (Finset.singleton_nonempty v)
      let σ_T_set : Finset (GeometricVertex T) := s_T.attach.image fun v ↦ ⟨v.1, hs_verts v.1 v.2⟩
      have hσ_img : σ_T_set.image Subtype.val = s_T := by
        ext v; simp only [σ_T_set, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
        exact ⟨fun ⟨_, _, ⟨w, hw, hw'⟩, hvw⟩ ↦ by cases hw'; exact hvw ▸ hw,
          fun hv ↦ ⟨v, hs_verts v hv, ⟨v, hv, rfl⟩, rfl⟩⟩
      have hσ_KT : σ_T_set ∈ K_T.faces :=
        (mem_toAbstractSimplicialComplex_iff T).mpr (hσ_img ▸ hs_T)
      have hσ_TA : σ_T_set ∈ T_A := ⟨hσ_KT, τ, 1, hσ_img.symm ▸ hs_sub⟩
      let σ_T : Face K_T := ⟨σ_T_set, hσ_KT⟩
      have hrange_eq : Set.range (fun v : σ_T.1 ↦ v.1.1) = (s_T : Set E) := by
        ext w; simp only [Set.mem_range, Finset.mem_coe, Subtype.exists]
        refine ⟨fun ⟨v, hv_T, hv_σ, hvw⟩ ↦ ?_, fun hw ↦ ?_⟩
        · rw [← hvw, ← hσ_img]; exact Finset.mem_image_of_mem Subtype.val hv_σ
        · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp (hσ_img.symm ▸ hw)
          exact ⟨v.1, v.2, hv, rfl⟩
      obtain ⟨z_T, hz_T⟩ := (mem_convexHull_range_iff_standardSimplex
        (fun v : σ_T.1 ↦ v.1.1) (g_A τ z_x).1).mp (hrange_eq.symm ▸ he_hull)
      let x_T : K_T.Realization := K_T.faceInclusion σ_T z_T
      have heSp_xT : (eSp x_T).1 = (g_A τ z_x).1 := by
        rw [realizationHomeomorphSpace_val, faceInclusion_val,
          Finsupp.sum_of_support_subset z_T.1 (StandardSimplex.support_subset z_T)
            (fun v r ↦ r • v.1) (fun _ _ ↦ zero_smul ℝ _), ← Finset.sum_coe_sort σ_T.1]
        exact hz_T
      let u : sdK.Realization := eSD.symm x_T
      have hu_TA : u.1.support ∈ K_T.subdivisionSubcomplex T_A := by
        refine (AbstractSimplicialComplex.mem_subdivisionSubcomplex_iff K_T T_A).mpr
          ⟨support_mem sdK u, fun σ' hσ' ↦ ?_⟩
        have hσ'_sub : σ'.1 ⊆ σ_T.1 := fun v hv ↦ by
          have heSD_u : (eSD u).1 = u.1.sum fun σ r ↦ r • K_T.faceBarycenter σ := by
            have h1 := congrArg Subtype.val
              (AbstractSimplicialComplex.barycentricSubdivisionRealizationHomeomorph_apply K_T u)
            rw [h1, AbstractSimplicialComplex.barycentricSubdivisionRealizationMap_val,
              AbstractSimplicialComplex.barycentricSubdivisionLinearMap_eq_linearCombination,
              Finsupp.linearCombination_apply]
            rfl
          have hv_pos : 0 < x_T.1 v := by
            have hx_eq : x_T = eSD u := (eSD.apply_symm_apply x_T).symm
            rw [hx_eq, heSD_u, Finsupp.sum, Finset.sum_apply']
            refine Finset.sum_pos' (fun σ _ ↦ ?_) ⟨σ', hσ', ?_⟩
            · simp only [Finsupp.smul_apply, smul_eq_mul]
              refine mul_nonneg (Realization.nonneg sdK u σ) ?_
              rw [AbstractSimplicialComplex.faceBarycenter_apply]
              split_ifs
              · exact inv_nonneg.mpr (Nat.cast_nonneg _)
              · exact le_rfl
            · simp only [Finsupp.smul_apply, smul_eq_mul,
                AbstractSimplicialComplex.faceBarycenter_apply, hv, ↓reduceIte]
              exact mul_pos (Realization.pos_of_mem_support sdK u hσ')
                (inv_pos.mpr (Nat.cast_pos.mpr (K_T.isRelLowerSet_faces.prop_of_mem σ'.2).card_pos))
          have hv_pos' : 0 < z_T.1 v := by simpa [x_T, faceInclusion_val] using hv_pos
          exact StandardSimplex.support_subset z_T (Finsupp.mem_support_iff.mpr hv_pos'.ne')
        exact T_A.isRelLowerSet_faces.mem_of_le hσ_TA hσ'_sub
          (K_T.isRelLowerSet_faces.prop_of_mem σ'.2)
      have hqu_QA : (q_real u).1.support ∈ Q_A_pre := by
        have hsupp_q : (q_real u).1.support ⊆ u.1.support.image q_mk := by
          rw [SimplicialMap.realizationMap_val]; exact Finsupp.mapDomain_support
        exact Q_A_pre.isRelLowerSet_faces.mem_of_le
          (PreAbstractSimplicialComplex.mem_map_iff.mpr ⟨u.1.support, hu_TA, rfl⟩) hsupp_q
          (Q_T.isRelLowerSet_faces.prop_of_mem (support_mem Q_T (q_real u)))
      let a_vec : V_QA →₀ ℝ :=
        Finsupp.comapDomain Subtype.val (q_real u).1 Subtype.val_injective.injOn
      have ha_supp_img : a_vec.support.image Subtype.val = (q_real u).1.support := by
        ext q; simp only [Finset.mem_image, Finsupp.mem_support_iff, a_vec,
          Finsupp.comapDomain_apply]
        refine ⟨fun ⟨q', hq', hqq⟩ ↦ hqq ▸ hq', fun hq ↦ ⟨⟨q, Q_A_pre.isRelLowerSet_faces.mem_of_le
          hqu_QA (Finset.singleton_subset_iff.mpr (Finsupp.mem_support_iff.mpr hq))
          (Finset.singleton_nonempty q)⟩, hq, rfl⟩⟩
      let a : Q_A.Realization :=
        ⟨a_vec, TauCeti.mem_standardGeometricComplex_space_iff.mpr
          ⟨fun q ↦ Realization.nonneg Q_T (q_real u) q.1, by
             calc
               a_vec.sum (fun _ c ↦ c) = ∑ q ∈ a_vec.support, (q_real u).1 q.1 := rfl
               _ = ∑ q ∈ a_vec.support.image Subtype.val, (q_real u).1 q :=
                   (Finset.sum_image (fun _ _ _ _ h ↦ Subtype.ext h)).symm
               _ = ∑ q ∈ (q_real u).1.support, (q_real u).1 q :=
                   congrArg (fun s ↦ ∑ q ∈ s, (q_real u).1 q) ha_supp_img
               _ = 1 := Realization.sum_eq_one Q_T (q_real u),
           show a_vec.support.image Subtype.val ∈ Q_A_pre from ha_supp_img.symm ▸ hqu_QA⟩⟩
      have hι_a : ι_QA a = q_real u := Subtype.ext <| by
        rw [SimplicialMap.realizationMap_val]; ext q
        change (Finsupp.mapDomain Subtype.val a_vec) q = (q_real u).1 q
        by_cases hq : q ∈ Set.range (Subtype.val : V_QA → V_QT)
        · obtain ⟨q', rfl⟩ := hq
          exact Finsupp.mapDomain_apply_of_injective Subtype.val_injective a_vec q'
        · rw [Finsupp.mapDomain_of_notMem_range _ _ hq]
          symm; refine Finsupp.notMem_support_iff.mp fun hmem ↦ ?_
          obtain ⟨q', _, rfl⟩ := Finset.mem_image.mp (ha_supp_img.symm ▸ hmem)
          exact hq ⟨q', rfl⟩
      refine ⟨a, hf_ext_inj ?_⟩
      rw [haff_eq_fT a, hι_a, hx_face, ← hg_A_proj τ z_x]
      change bredonQuotientChartMap (C k) (ρ k) (hρ k) T hT_fin hT_sub hT_inv hT_Bredon
        (q_real u) = (C k).proj (g_A τ z_x)
      rw [bredonQuotientChartMap_apply_mk]
      congr 1; apply Subtype.ext
      change (eSp (eSD (eSD.symm x_T))).1 = (g_A τ z_x).1
      rw [eSD.apply_symm_apply, heSp_xT]
  -- Step 5: Extend `Q_A` across `K_ext` via `subdivExtHomeomorph`, then glue with `Q_T`.
  let K_1 := subdivExtComplex K_ext A_faces Q_A pos_A
  let V_1 := SubdivExtVertex K_ext A_faces V_QA
  have _ : Finite V_1 := inferInstance
  let h_1 : K_1.Realization ≃ₜ K_ext.Realization :=
    subdivExtHomeomorph hAsub hAlow pos_A hpos_A_hpos hpos_A_inj hpos_A_range
  let f_1 : K_1.Realization → B := f_ext ∘ h_1
  have hK_1_dim : ∀ σ ∈ K_1, σ.card ≤ dim + 1 :=
    subdivExtComplex_card_le hAsub hAlow pos_A hpos_A_hpos hpos_A_inj hK_ext_dim
  have hf_1_cont : Continuous f_1 := hf_ext_cont.comp h_1.continuous
  have hf_1_inj : Function.Injective f_1 := hf_ext_inj.comp h_1.injective
  have hK_1_atlas : HasAtlasStarImmersionLifts C K_1 f_1 :=
    hasAtlasStarImmersionLifts_comp_affineRealizationMap C ρ hρ hK_ext_atlas
      (subdivExtPos K_ext A_faces pos_A) (subdivExtPos_hpos hAsub pos_A hpos_A_hpos) h_1.injective
  let j₁ : V_QA → V_1 := Sum.inl
  let j₂ : V_QA → V_QT := Subtype.val
  have hj₁ : Function.Injective j₁ := Sum.inl_injective
  have hj₂ : Function.Injective j₂ := Subtype.val_injective
  have hj₁_map : ∀ s : Finset V_QA, s.image j₁ = s.map Function.Embedding.inl := fun s ↦ by
    ext x; simp only [Finset.mem_image, Finset.mem_map, j₁]; rfl
  have hcompat : ∀ s : Finset V_QA, s.image j₁ ∈ K_1 ↔ s.image j₂ ∈ Q_T := fun s ↦ by
    rw [hj₁_map s, subdivExtComplex_inl_mem_iff]
    exact ⟨fun hs ↦ hQ_A_full.1 hs, fun hs ↦ hQ_A_full.2 (s.image Subtype.val) hs fun q hq ↦
      let ⟨a, _, ha⟩ := Finset.mem_image.mp hq; ha ▸ a.2⟩
  let V_new := GluedVertex V_1 V_QT j₂
  let K_new := gluedComplex K_1 Q_T j₁ j₂
  let f_new : K_new.Realization → B := gluedMap hj₁ hj₂ f_1 f_T
  have hagree : ∀ x₁ x₂, glueMapLeft K_1 Q_T j₁ j₂ x₁ = glueMapRight K_1 Q_T j₁ j₂ x₂ →
      f_1 x₁ = f_T x₂ := by
    intro x₁ x₂ hgl
    have hx₁_inl : ∀ v ∈ x₁.1.support, v ∈ Set.range j₁ := by
      intro v hv; by_contra hnot
      have hval := congrFun (congrArg DFunLike.coe (congrArg Subtype.val hgl)) (glueInl j₂ v)
      rw [glueMapLeft_val, glueMapRight_val,
        Finsupp.mapDomain_apply_of_injective (glueInl_injective j₂),
        Finsupp.mapDomain_of_notMem_range] at hval
      · exact Finsupp.mem_support_iff.mp hv hval
      · rintro ⟨q, hq⟩; obtain ⟨a, rfl, -⟩ := (glueInl_eq_glueInr_iff hj₂ v q).mp hq.symm
        exact hnot ⟨a, rfl⟩
    let a_vec : V_QA →₀ ℝ := Finsupp.comapDomain j₁ x₁.1 hj₁.injOn
    have ha_map : Finsupp.mapDomain j₁ a_vec = x₁.1 :=
      Finsupp.mapDomain_comapDomain j₁ hj₁ x₁.1 hx₁_inl
    have ha_supp : a_vec.support.image j₁ = x₁.1.support := by
      ext v; simp only [Finset.mem_image, Finsupp.mem_support_iff, a_vec, Finsupp.comapDomain_apply]
      exact ⟨fun ⟨a, ha, hv⟩ ↦ hv ▸ ha, fun hv ↦
        let ⟨a, ha⟩ := hx₁_inl v (Finsupp.mem_support_iff.mpr hv); ⟨a, ha ▸ hv, ha⟩⟩
    let a : Q_A.Realization :=
      ⟨a_vec, TauCeti.mem_standardGeometricComplex_space_iff.mpr
        ⟨fun q ↦ Realization.nonneg K_1 x₁ (j₁ q), by
           have hsum := Realization.sum_eq_one K_1 x₁
           rwa [← ha_map, Finsupp.sum_mapDomain_index (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)] at hsum,
         (subdivExtComplex_inl_mem_iff pos_A a_vec.support).mp
           (hj₁_map a_vec.support ▸ ha_supp.symm ▸ support_mem K_1 x₁)⟩⟩
    have hx₁_eq : x₁ = subdivExtInlMap K_ext A_faces Q_A pos_A a := Subtype.ext <| by
      rw [subdivExtInlMap_val]; exact ha_map.symm
    have hx₂_eq : x₂ = ι_QA a := Subtype.ext <| by
      rw [SimplicialMap.realizationMap_val]; ext q
      change x₂.1 q = (Finsupp.mapDomain j₂ a.1) q
      by_cases hq : q ∈ Set.range j₂
      · obtain ⟨q', rfl⟩ := hq
        rw [Finsupp.mapDomain_apply_of_injective hj₂]
        have hval := congrFun (congrArg DFunLike.coe (congrArg Subtype.val hgl))
          (glueInl j₂ (j₁ q'))
        have hgl_eq : glueInl j₂ (j₁ q') = glueInr j₁ j₂ (j₂ q') :=
          (glueInr_apply_eq j₁ hj₂ q').symm
        rw [glueMapLeft_val, glueMapRight_val,
          Finsupp.mapDomain_apply_of_injective (glueInl_injective j₂), hgl_eq,
          Finsupp.mapDomain_apply_of_injective (glueInr_injective hj₁ hj₂)] at hval
        exact hval.symm
      · rw [Finsupp.mapDomain_of_notMem_range _ _ hq]
        have hval := congrFun (congrArg DFunLike.coe (congrArg Subtype.val hgl))
          (glueInr j₁ j₂ q)
        rw [glueMapLeft_val, glueMapRight_val,
          Finsupp.mapDomain_apply_of_injective (glueInr_injective hj₁ hj₂),
          Finsupp.mapDomain_of_notMem_range] at hval
        · exact hval.symm
        · rintro ⟨v, hv⟩; obtain ⟨q', -, rfl⟩ := (glueInl_eq_glueInr_iff hj₂ v q).mp hv
          exact hq ⟨q', rfl⟩
    rw [hx₁_eq, hx₂_eq]
    change f_ext (h_1 (subdivExtInlMap K_ext A_faces Q_A pos_A a)) = f_T (ι_QA a)
    rw [subdivExtHomeomorph_inl]; exact haff_eq_fT a
  have hf_new_cont : Continuous f_new := gluedMap_continuous hj₁ hj₂ hf_1_cont hf_T_cont hagree
  have hf_new_inj : Function.Injective f_new :=
    gluedMap_injective hj₁ hj₂ hcompat hf_1_inj hf_T_inj hagree fun x₁ x₂ hx₁ _ heq ↦ by
      obtain ⟨z, hzT, hzp⟩ := hf_T_range.subset ⟨x₂, heq.symm⟩
      have hx₁_A : (h_1 x₁).1.support ∈ A_faces := by
        rw [hT_space] at hzT
        obtain ⟨P, hP, hzP⟩ := Set.mem_iUnion₂.mp hzT
        rcases hP with hP0 | ⟨⟨τ, h⟩, rfl⟩
        · have hf1_P0 : f_ext (h_1 x₁) ∈ P_b1 :=
            ⟨z, (Set.mem_singleton_iff.mp hP0) ▸ hzP, hzp⟩
          exact ⟨support_mem K_ext (h_1 x₁), (h_1 x₁).1.support, support_mem K_ext (h_1 x₁),
            Subset.rfl, h_1 x₁, Subset.rfl, hf1_P0⟩
        · obtain ⟨x_E, hx_S, hx_eq⟩ := hzP
          obtain ⟨z_τ, hz_τ⟩ := (mem_convexHull_range_iff_standardSimplex (p_A τ) x_E).mp hx_S
          have h1x : h_1 x₁ = K_ext.faceInclusion τ.1 z_τ := hf_ext_inj (by
            rw [← hg_A_proj τ z_τ]; change f_1 x₁ = (C k).proj (g_A τ z_τ); rw [← hzp]
            have hchart : z = h • g_A τ z_τ := Subtype.ext (by
              rw [hρ k h (g_A τ z_τ), hg_A_aff τ z_τ, hz_τ, hx_eq])
            rw [hchart, (C k).proj_smul])
          have hsub : (h_1 x₁).1.support ⊆ τ.1.1 := by
            rw [h1x, faceInclusion_val]; exact StandardSimplex.support_subset z_τ
          exact hAlow.mem_of_le τ.2 hsub
            (K_ext.isRelLowerSet_faces.prop_of_mem (support_mem K_ext _))
      obtain ⟨a, ha⟩ := hpos_A_range.symm.subset hx₁_A
      have hx₁_eq : x₁ = subdivExtInlMap K_ext A_faces Q_A pos_A a := h_1.injective (by
        rw [subdivExtHomeomorph_inl]; exact ha.symm)
      obtain ⟨v, hv, hv_not⟩ := hx₁
      rw [hx₁_eq, subdivExtInlMap_val] at hv
      obtain ⟨a', _, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hv)
      exact hv_not ⟨a', rfl⟩
  have hK_new_dim : ∀ σ ∈ K_new, σ.card ≤ dim + 1 :=
    gluedComplex_card_le j₁ j₂ hK_1_dim hQ_T_dim
  -- Step 6: `HasAtlasStarImmersionLifts C K_new f_new`.
  have hK_new_atlas : HasAtlasStarImmersionLifts C K_new f_new := by
    intro w
    by_cases hw_r : w ∈ Set.range (glueInr j₁ j₂)
    · refine hasAtlasStar_vertex_of_affine_lifts C ρ hρ k K_new hf_new_inj w fun σ hwσ ↦ ?_
      rcases σ.2 with ⟨σ₁, hσ₁, hσσ₁⟩ | ⟨τ₂, hτ₂, hστ₂⟩
      · obtain ⟨q_w, hqw⟩ := hw_r
        obtain ⟨v_w, hv_w, hvw⟩ := Finset.mem_image.mp (hσσ₁ ▸ hwσ)
        obtain ⟨a_w, rfl, -⟩ := (glueInl_eq_glueInr_iff hj₂ v_w q_w).mp (hvw.trans hqw.symm)
        obtain ⟨τ_sup, hτ_sup_K, hτ_sup_sub⟩ := subdivExtPos_hpos hAsub pos_A hpos_A_hpos σ₁ hσ₁
        let S_ext : Finset V_ext :=
          σ₁.biUnion fun v ↦ (subdivExtPos K_ext A_faces pos_A v).1.support
        obtain ⟨u₀, hu₀⟩ := K_ext.isRelLowerSet_faces.prop_of_mem (support_mem K_ext (pos_A a_w))
        have hu₀_S : u₀ ∈ S_ext := Finset.mem_biUnion.mpr ⟨Sum.inl a_w, hv_w, by
          simpa only [subdivExtPos_inl] using hu₀⟩
        have hS_ext_K : S_ext ∈ K_ext.faces :=
          K_ext.isRelLowerSet_faces.mem_of_le hτ_sup_K
            (Finset.biUnion_subset.mpr fun v hv ↦ hτ_sup_sub v hv) ⟨u₀, hu₀_S⟩
        have hu₀_A : ({u₀} : Finset V_ext) ∈ A_faces :=
          hAlow.mem_of_le (hvertex_lift a_w).choose_spec.2 (Finset.singleton_subset_iff.mpr hu₀)
            (Finset.singleton_nonempty u₀)
        obtain ⟨p_e, g_e, hge_a, hge_p, -, hge_s⟩ :=
          hA_affine ⟨S_ext, hS_ext_K⟩ ⟨u₀, hu₀_S, hu₀_A⟩
        have hf_1_eq : f_1 = f_ext ∘ affineRealizationMap (subdivExtPos K_ext A_faces pos_A)
            (subdivExtPos_hpos hAsub pos_A hpos_A_hpos) := funext fun x ↦ by
          change f_ext (h_1 x) = _; rw [subdivExtHomeomorph_apply]; rfl
        obtain ⟨p_1, g_1, hg_1_aff, hg_1_proj, hg_1_imm, hg_1_stab⟩ :=
          affine_lift_comp_affineRealizationMap (C k) (subdivExtPos K_ext A_faces pos_A)
            (subdivExtPos_hpos hAsub pos_A hpos_A_hpos) (hf_1_eq ▸ hf_1_inj) ⟨σ₁, hσ₁⟩
            ⟨S_ext, hS_ext_K⟩
            (fun v hv ↦ Finset.subset_biUnion_of_mem
              (fun v ↦ (subdivExtPos K_ext A_faces pos_A v).1.support) hv)
            (fun u hu ↦ Finset.mem_biUnion.mp hu) p_e g_e hge_a hge_p hge_s
        exact transfer_affine_lift_of_image (C k) (glueInl j₂) (glueInl_injective j₂)
          (glueMapLeft K_1 Q_T j₁ j₂) (glueMapLeft_val K_1 Q_T j₁ j₂)
          (gluedMap_glueMapLeft hj₁ hj₂ f_1 f_T) hσσ₁.symm p_1 g_1 hg_1_aff
          (fun z ↦ (hg_1_proj z).trans (congrFun hf_1_eq.symm _)) hg_1_imm hg_1_stab
      · obtain ⟨p_τ, g_τ, hga, hgp, hgi, hgs⟩ :=
          exists_affine_stratifiedLift_bredonQuotientChartMap (C k) (ρ k) (hρ k) T hT_fin
            hT_sub hT_inv hT_Bredon hT_iso ⟨τ₂, hτ₂⟩
        exact transfer_affine_lift_of_image (C k) (glueInr j₁ j₂) (glueInr_injective hj₁ hj₂)
          (glueMapRight K_1 Q_T j₁ j₂) (glueMapRight_val K_1 Q_T j₁ j₂)
          (gluedMap_glueMapRight hj₁ hj₂ f_1 f_T hagree) hστ₂.symm p_τ g_τ hga hgp hgi hgs
    · cases w with
      | inl v =>
        exact transfer_star_vertex_of_glueInl C K_1 Q_T j₁ j₂ hj₁ hj₂ f_1 f_T hK_1_atlas v hw_r
      | inr q => exfalso; exact hw_r ⟨q.1, glueInr_apply_not_mem j₁ j₂ q.2⟩
  refine ⟨V_new, inferInstance, K_new, f_new, hK_new_dim, hf_new_cont, hf_new_inj, hK_new_atlas,
    ?_, ?_⟩
  · intro j b hb
    obtain ⟨x, rfl⟩ := hD_range j hb
    refine ⟨glueMapLeft K_1 Q_T j₁ j₂ (h_1.symm x), ?_⟩
    change gluedMap hj₁ hj₂ f_1 f_T (glueMapLeft K_1 Q_T j₁ j₂ (h_1.symm x)) = f_ext x
    rw [gluedMap_glueMapLeft]; change f_ext (h_1 (h_1.symm x)) = f_ext x
    rw [h_1.apply_symm_apply]
  · intro b hb
    obtain ⟨z, hzP₀, rfl⟩ := hb
    have hzT : z.1 ∈ T.space := by
      rw [hT_space]
      exact Set.mem_iUnion₂.mpr ⟨P₀, Or.inl (Set.mem_singleton P₀), hzP₀⟩
    obtain ⟨q, hq⟩ := hf_T_range.symm.subset ⟨z, hzT, rfl⟩
    exact ⟨glueMapRight K_1 Q_T j₁ j₂ q,
      (gluedMap_glueMapRight hj₁ hj₂ f_1 f_T hagree q).trans hq⟩

end OverlapExtension

end PaperLib.Geometry.Orbifold
