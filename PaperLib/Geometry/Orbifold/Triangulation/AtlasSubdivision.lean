module

public import PaperLib.Geometry.Orbifold.Triangulation.ChartTransfer
public import PaperLib.Geometry.Orbifold.Triangulation.EquivariantEdgewise
public import PaperLib.Geometry.Orbifold.Triangulation.InductionStep

import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.MetricSpace.HausdorffDistance
import PaperLib.AlgebraicTopology.SimplicialComplex.EuclideanRealization
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Coordinates
import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Homeomorph
import TauCeti.Geometry.Manifold.SmoothTriangulation.StarImmersion
import all PaperLib.Geometry.Orbifold.Triangulation.ChartTransfer

/-!
# Atlas Star-Immersion Lifts, Affine Pullback, and Lebesgue Star-Cover Transfer

This module bridges local single-chart star-immersion lifts (`ChartTransfer`) with global
finite-atlas induction (`OrbifoldInduction`):

1. **Atlas-level star-immersion lifts (`HasAtlasStarImmersionLifts`)**: every vertex `v` of a
   simplicial complex `K` admits a chart `C j` of a finite atlas over which every closed simplex
   containing `v` has a stratified `C^∞` lift and every pair of simplices containing `v` satisfies
   closed-star right-derivative injectivity.
2. **Pullback along injective affine realization maps**: `HasAtlasStarImmersionLifts` (and
   single-chart `HasStarImmersionLifts`) pulls back along any injective `affineRealizationMap`,
   and in particular is preserved by barycentric and iterated barycentric subdivisions as well as
   `subdivExtHomeomorph`.
3. **Lebesgue star-mesh shrinking (`exists_iterBary_star_subset_cover`)**: for any finite complex
   `K`, any open cover of `|K|` (or finite family of open covers), and any `m₀`, there exists
   `m ≥ m₀` such that the entire closed star of every vertex of `iterBaryComplex K m` maps into a
   single member of each open cover.
4. **Local chart transfer on compact targets (`exists_iterBary_chart_transfer`)**: combining
   Lebesgue star-mesh shrinking with `exists_overlap_cover_transfer` and one additional barycentric
   subdivision produces `n ≥ 1` such that every subcomplex of `iterBaryComplex K n` mapping into a
   compact subset `S ⊆ (C k).targetSet` inherits both `HasStarImmersionLifts` and
   `HasTopVertexIsotropy` over `C k`.

## References

* I. Moerdijk and D. A. Pronk, *Simplicial cohomology of orbifolds*, Indag. Math. (N.S.) **10**
  (1999), 269–293, Proposition 1.2.1, doi:10.1016/s0019-3577(99)80021-4.
* J. R. Munkres, *Elementary Differential Topology*, Annals of Mathematics Studies **54**,
  Princeton University Press, 1966.
-/

public section

namespace PaperLib.Geometry.Orbifold

open AbstractSimplicialComplex PreAbstractSimplicialComplex TauCeti.SetLike Set
open scoped Manifold ContDiff

universe u v

/-! ### 1. Atlas-Level Star-Immersion Lifts -/

section AtlasStarLifts

/-- A simplicial complex `K` with map `f : |K| → B` has *atlas star-immersion lifts* over a finite
chart family `C : Fin m → OrbifoldChart B dim` if each vertex `v` admits a chart `C j` over which
every simplex containing `v` has a stratified `C^∞` lift and every pair of simplices containing `v`
satisfies closed-star right-derivative injectivity. -/
def HasAtlasStarImmersionLifts {B : Type u} [TopologicalSpace B] {dim m : ℕ}
    (C : Fin m → OrbifoldChart.{u, v} B dim)
    {V : Type*} (K : AbstractSimplicialComplex V) (f : K.Realization → B) : Prop :=
  ∀ v : V, ∃ j : Fin m,
    (∀ σ : Face K, v ∈ σ.1 →
      ∃ g : StandardSimplex σ.1 → (C j).chartSet,
        (∀ x, (C j).proj (g x) = f (K.faceInclusion σ x)) ∧
        TauCeti.IsSimplexImmersion 𝓘(ℝ, EuclideanSpace ℝ (Fin dim)) ∞ (fun x ↦ (g x).1) ∧
        ∀ x y : StandardSimplex σ.1, (∀ w ∈ σ.1, 0 < x.1 w) → (∀ w ∈ σ.1, 0 < y.1 w) →
          ∀ h : (C j).IsotropyGroup, h • g x = g x → h • g y = g y) ∧
    (∀ (σ τ : Face K), v ∈ σ.1 → v ∈ τ.1 →
      ∀ (gσ : StandardSimplex σ.1 → (C j).chartSet)
        (gτ : StandardSimplex τ.1 → (C j).chartSet),
        (∀ x, (C j).proj (gσ x) = f (K.faceInclusion σ x)) →
        TauCeti.IsSimplexImmersion 𝓘(ℝ, EuclideanSpace ℝ (Fin dim)) ∞ (fun x ↦ (gσ x).1) →
        (∀ x y : StandardSimplex σ.1, (∀ w ∈ σ.1, 0 < x.1 w) → (∀ w ∈ σ.1, 0 < y.1 w) →
          ∀ h : (C j).IsotropyGroup, h • gσ x = gσ x → h • gσ y = gσ y) →
        (∀ x, (C j).proj (gτ x) = f (K.faceInclusion τ x)) →
        TauCeti.IsSimplexImmersion 𝓘(ℝ, EuclideanSpace ℝ (Fin dim)) ∞ (fun x ↦ (gτ x).1) →
        (∀ x y : StandardSimplex τ.1, (∀ w ∈ τ.1, 0 < x.1 w) → (∀ w ∈ τ.1, 0 < y.1 w) →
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
          (x : V →₀ ℝ) = y ∧ gσ x = gτ y)

/-- Single-chart `HasStarImmersionLifts` over `C j` immediately implies
`HasAtlasStarImmersionLifts C`. -/
theorem hasAtlasStarImmersionLifts_of_hasStarImmersionLifts
    {B : Type u} [TopologicalSpace B] {dim m : ℕ}
    (C : Fin m → OrbifoldChart.{u, v} B dim) (j : Fin m)
    {V : Type*} {K : AbstractSimplicialComplex V} {f : K.Realization → B}
    (h : HasStarImmersionLifts K (C j) f) :
    HasAtlasStarImmersionLifts C K f := fun _ ↦
  ⟨j, fun σ _ ↦ by
    obtain ⟨g, hp, hi, hs⟩ := h.1 σ
    exact ⟨g, hp, hi, fun x y hx hy h' ↦ (hs x y hx hy h').1⟩,
    fun σ τ _ _ ↦ h.2 σ τ⟩

end AtlasStarLifts

/-! ### 2. Pullback of Stratified Lifts Along Injective Affine Realization Maps -/

section AffinePullback

variable {B : Type u} [TopologicalSpace B] {dim : ℕ}

/-- Given an affine map `pos : κ → |M|` with `(pos v).1.support ⊆ σ` for all `v ∈ ρ`, the induced
affine simplex map `StandardSimplex ρ → StandardSimplex σ`. -/
private noncomputable def affineFaceSimplexMap {ι κ : Type*} {M : AbstractSimplicialComplex ι}
    (pos : κ → M.Realization) {ρ : Finset κ} (σ : Finset ι)
    (hρσ : ∀ v ∈ ρ, (pos v).1.support ⊆ σ) (x : StandardSimplex ρ) : StandardSimplex σ :=
  ⟨x.1.sum fun v c ↦ c • (pos v).1, by
    classical
    have hmem : (x.1.sum fun v c ↦ c • (pos v).1) ∈
        convexHull ℝ ((fun w ↦ Finsupp.single w (1 : ℝ)) '' (σ : Set ι)) := by
      rw [Finsupp.sum]
      refine (convex_convexHull ℝ _).sum_mem (fun v _ ↦ StandardSimplex.nonneg x v)
        (StandardSimplex.sum_eq_one x) fun v hv ↦ mem_standardSimplex_iff.mpr
          ⟨Realization.nonneg M (pos v), Realization.sum_eq_one M (pos v),
            hρσ v (StandardSimplex.support_subset x hv)⟩
    convert hmem using 2
    exact Finset.coe_image⟩

private theorem affineFaceSimplexMap_apply {ι κ : Type*} {M : AbstractSimplicialComplex ι}
    (pos : κ → M.Realization) {ρ : Finset κ} (σ : Finset ι)
    (hρσ : ∀ v ∈ ρ, (pos v).1.support ⊆ σ) (x : StandardSimplex ρ) (w : ι) :
    (affineFaceSimplexMap pos σ hρσ x : ι →₀ ℝ) w = ∑ v ∈ ρ, x.1 v * (pos v).1 w := by
  change (x.1.sum fun v c ↦ c • (pos v).1) w = _
  rw [Finsupp.sum_of_support_subset x.1 (StandardSimplex.support_subset x)
      (fun v c ↦ c • (pos v).1) (fun _ _ ↦ zero_smul ℝ _), Finset.sum_apply']
  simp only [Finsupp.smul_apply, smul_eq_mul]

private theorem affineFaceSimplexMap_lineMap {ι κ : Type*} {M : AbstractSimplicialComplex ι}
    (pos : κ → M.Realization) {ρ : Finset κ} (σ : Finset ι)
    (hρσ : ∀ v ∈ ρ, (pos v).1.support ⊆ σ) (b x : StandardSimplex ρ) (t : unitInterval) :
    affineFaceSimplexMap pos σ hρσ (StandardSimplex.lineMap b x t) =
      StandardSimplex.lineMap (affineFaceSimplexMap pos σ hρσ b)
        (affineFaceSimplexMap pos σ hρσ x) t := by
  apply Subtype.ext
  ext w
  simp only [affineFaceSimplexMap_apply, StandardSimplex.coe_lineMap,
    AffineMap.lineMap_apply_module, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ ↦ by ring

private theorem faceInclusion_affineFaceSimplexMap {ι κ : Type*}
    {M : AbstractSimplicialComplex ι} {K' : AbstractSimplicialComplex κ}
    (pos : κ → M.Realization)
    (hpos : ∀ ρ ∈ K', ∃ σ ∈ M, ∀ v ∈ ρ, (pos v).1.support ⊆ σ)
    (ρ : Face K') (σ : Face M) (hρσ : ∀ v ∈ ρ.1, (pos v).1.support ⊆ σ.1)
    (x : StandardSimplex ρ.1) :
    M.faceInclusion σ (affineFaceSimplexMap pos σ.1 hρσ x) =
      affineRealizationMap pos hpos (K'.faceInclusion ρ x) := by
  apply Subtype.ext
  rw [faceInclusion_val, affineRealizationMap_val, faceInclusion_val]
  rfl

private noncomputable def affineCoordLinear {ι κ : Type*} {M : AbstractSimplicialComplex ι}
    (pos : κ → M.Realization) (ρ : Finset κ) (σ : Finset ι) : (ρ → ℝ) →ₗ[ℝ] (σ → ℝ) where
  toFun c w := ∑ v : ρ, c v * (pos v.1).1 w.1
  map_add' _ _ := funext fun _ ↦ by simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' _ _ := funext fun _ ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, Finset.mul_sum]

private theorem affineCoordLinear_injective {ι κ : Type*}
    {M : AbstractSimplicialComplex ι} {K' : AbstractSimplicialComplex κ}
    (pos : κ → M.Realization)
    (hpos : ∀ ρ ∈ K', ∃ σ ∈ M, ∀ v ∈ ρ, (pos v).1.support ⊆ σ)
    (hinj : Function.Injective (affineRealizationMap pos hpos))
    {ρ : Finset κ} (hρ : ρ ∈ K') {σ : Finset ι} (hρσ : ∀ v ∈ ρ, (pos v).1.support ⊆ σ) :
    Function.Injective (affineCoordLinear pos ρ σ) := by
  classical
  rw [injective_iff_map_eq_zero]
  intro c hc
  have hsum0 : ∑ v : ρ, c v = 0 := by
    have hsum_map : ∑ w : σ, affineCoordLinear pos ρ σ c w = ∑ v : ρ, c v := by
      change ∑ w : σ, ∑ v : ρ, c v * (pos v.1).1 w.1 = ∑ v : ρ, c v
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [← Finset.mul_sum]
      have h1 : ∑ w : σ, (pos v.1).1 w.1 = 1 := by
        rw [Finset.sum_coe_sort σ (fun w ↦ (pos v.1).1 w),
          ← Finsupp.sum_of_support_subset (pos v.1).1 (hρσ v.1 v.2) (fun _ r ↦ r) (fun _ _ ↦ rfl)]
        exact Realization.sum_eq_one M (pos v.1)
      rw [h1, mul_one]
    rw [← hsum_map, hc]; simp
  have hcard_pos : (0 : ℝ) < (ρ.card : ℝ) :=
    Nat.cast_pos.mpr (K'.isRelLowerSet_faces.prop_of_mem hρ).card_pos
  let bound : ℝ := 1 + ∑ v : ρ, |c v|
  have hBpos : 0 < bound := by positivity
  let ε : ℝ := (ρ.card : ℝ)⁻¹ / bound
  have hεpos : 0 < ε := div_pos (inv_pos.mpr hcard_pos) hBpos
  let mkPt : (ρ → ℝ) → (κ →₀ ℝ) := fun d ↦
    Finsupp.onFinset ρ (fun v ↦ if h : v ∈ ρ then (ρ.card : ℝ)⁻¹ + d ⟨v, h⟩ else 0)
      (fun v hv ↦ by by_contra h; exact hv (by simp [h]))
  have hmk_mem : ∀ d : ρ → ℝ, (∀ v, -(ρ.card : ℝ)⁻¹ ≤ d v) → ∑ v, d v = 0 →
      mkPt d ∈ (standardGeometricComplex K').space := fun d hd hds ↦ by
    refine TauCeti.mem_standardGeometricComplex_space_iff.2 ⟨fun v ↦ ?_, ?_, ?_⟩
    · simp only [mkPt, Finsupp.onFinset_apply]
      split_ifs with hv
      · linarith [hd ⟨v, hv⟩]
      · exact le_rfl
    · rw [Finsupp.sum_of_support_subset (mkPt d) Finsupp.support_onFinset_subset
        (fun _ r ↦ r) (fun _ _ ↦ rfl)]
      have hrew : ∑ v ∈ ρ, mkPt d v = ∑ v : ρ, ((ρ.card : ℝ)⁻¹ + d v) := by
        rw [← Finset.sum_coe_sort ρ]
        exact Finset.sum_congr rfl fun v _ ↦ by simp [mkPt, v.2]
      rw [hrew, Finset.sum_add_distrib, hds, add_zero, Finset.sum_const, Finset.card_univ,
        Fintype.card_coe, nsmul_eq_mul, mul_inv_cancel₀ hcard_pos.ne']
    · refine K'.isRelLowerSet_faces.mem_of_le hρ Finsupp.support_onFinset_subset ?_
      rw [Finsupp.support_nonempty_iff]
      intro h0
      have hsum1 : (mkPt d).sum (fun _ r ↦ r) = 1 := by
        rw [Finsupp.sum_of_support_subset (mkPt d) Finsupp.support_onFinset_subset
          (fun _ r ↦ r) (fun _ _ ↦ rfl)]
        have hrew : ∑ v ∈ ρ, mkPt d v = ∑ v : ρ, ((ρ.card : ℝ)⁻¹ + d v) := by
          rw [← Finset.sum_coe_sort ρ]
          exact Finset.sum_congr rfl fun v _ ↦ by simp [mkPt, v.2]
        rw [hrew, Finset.sum_add_distrib, hds, add_zero, Finset.sum_const, Finset.card_univ,
          Fintype.card_coe, nsmul_eq_mul, mul_inv_cancel₀ hcard_pos.ne']
      rw [h0, Finsupp.sum_zero_index] at hsum1
      exact zero_ne_one hsum1
  let p₁ : K'.Realization := ⟨mkPt (fun v ↦ ε * c v), hmk_mem (fun v ↦ ε * c v) (fun v ↦ by
    have hle : |c v| ≤ bound := by
      dsimp only [bound]
      linarith [Finset.single_le_sum (f := fun u : ρ ↦ |c u|) (fun _ _ ↦ abs_nonneg _)
        (Finset.mem_univ v)]
    have h1 : ε * |c v| ≤ (ρ.card : ℝ)⁻¹ :=
      (mul_le_mul_of_nonneg_left hle hεpos.le).trans_eq (div_mul_cancel₀ _ hBpos.ne')
    have h2 : -(ε * |c v|) ≤ ε * c v := by
      rw [← mul_neg]; exact mul_le_mul_of_nonneg_left (neg_abs_le (c v)) hεpos.le
    linarith) (by rw [← Finset.mul_sum, hsum0, mul_zero])⟩
  let p₂ : K'.Realization :=
    ⟨mkPt 0, hmk_mem 0 (fun _ ↦ neg_nonpos.mpr (by positivity)) (by simp)⟩
  have hsupp_mk : ∀ d, (mkPt d).support ⊆ ρ := fun _ ↦ Finsupp.support_onFinset_subset
  have heq : affineRealizationMap pos hpos p₁ = affineRealizationMap pos hpos p₂ := by
    apply Subtype.ext; ext w
    rw [affineRealizationMap_val, affineRealizationMap_val]
    have hsum_eval : ∀ (y : K'.Realization), y.1.support ⊆ ρ →
        (y.1.sum fun v r ↦ r • (pos v).1) w = ∑ v : ρ, y.1 v.1 * (pos v.1).1 w := fun y hy ↦ by
      rw [Finsupp.sum_of_support_subset y.1 hy (fun v r ↦ r • (pos v).1)
          (fun _ _ ↦ zero_smul ℝ _), Finset.sum_apply', ← Finset.sum_coe_sort ρ]
      simp only [Finsupp.smul_apply, smul_eq_mul]
    rw [hsum_eval p₁ (hsupp_mk (fun v ↦ ε * c v)), hsum_eval p₂ (hsupp_mk 0)]
    by_cases hw : w ∈ σ
    · have hdiff : (∑ v : ρ, p₁.1 v.1 * (pos v.1).1 w) -
          (∑ v : ρ, p₂.1 v.1 * (pos v.1).1 w) = 0 := by
        rw [← Finset.sum_sub_distrib]
        calc
          ∑ v : ρ, (p₁.1 v.1 * (pos v.1).1 w - p₂.1 v.1 * (pos v.1).1 w)
            = ε * ∑ v : ρ, c v * (pos v.1).1 w := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun v _ ↦ ?_
                simp only [p₁, p₂, mkPt, Finsupp.onFinset_apply, v.2, ↓reduceDIte, Pi.zero_apply,
                  add_zero]
                ring
          _ = ε * affineCoordLinear pos ρ σ c ⟨w, hw⟩ := rfl
          _ = 0 := by rw [hc]; simp
      linarith
    · have hzero : ∀ v : ρ, (pos v.1).1 w = 0 := fun v ↦
        Finsupp.notMem_support_iff.mp fun hs ↦ hw (hρσ v.1 v.2 hs)
      simp [hzero]
  have hp : p₁ = p₂ := hinj heq
  funext v
  have hv := congrArg (fun z : K'.Realization ↦ z.1 v.1) hp
  simp only [p₁, p₂, mkPt, Finsupp.onFinset_apply, v.2, ↓reduceDIte, Pi.zero_apply, add_zero] at hv
  exact (mul_eq_zero.mp (by linarith : ε * c v = 0)).resolve_left hεpos.ne'

/-- Pulling back a single stratified lift along an injective affine realization map into the exact
support face `σ₀ := ⋃ v ∈ ρ, (pos v).1.support` of `M`. -/
theorem exists_stratifiedLift_comp_affineRealizationMap
    {ι κ : Type*} {M : AbstractSimplicialComplex ι} {K' : AbstractSimplicialComplex κ}
    {C : OrbifoldChart.{u, v} B dim} {f : M.Realization → B}
    (pos : κ → M.Realization)
    (hpos : ∀ ρ ∈ K', ∃ σ ∈ M, ∀ v ∈ ρ, (pos v).1.support ⊆ σ)
    (hinj : Function.Injective (affineRealizationMap pos hpos))
    (ρ : Face K')
    (hσ₀ : ∃ σ₀ : Face M, (∀ v ∈ ρ.1, (pos v).1.support ⊆ σ₀.1) ∧
      (∀ w ∈ σ₀.1, ∃ v ∈ ρ.1, w ∈ (pos v).1.support) ∧
      ∃ g : StandardSimplex σ₀.1 → C.chartSet,
        (∀ x, C.proj (g x) = f (M.faceInclusion σ₀ x)) ∧
        TauCeti.IsSimplexImmersion 𝓘(ℝ, EuclideanSpace ℝ (Fin dim)) ∞ (fun x ↦ (g x).1) ∧
        ∀ x y : StandardSimplex σ₀.1, (∀ w ∈ σ₀.1, 0 < x.1 w) → (∀ w ∈ σ₀.1, 0 < y.1 w) →
          ∀ h : C.IsotropyGroup, h • g x = g x → h • g y = g y) :
    ∃ g' : StandardSimplex ρ.1 → C.chartSet,
      (∀ x, C.proj (g' x) = f (affineRealizationMap pos hpos (K'.faceInclusion ρ x))) ∧
      TauCeti.IsSimplexImmersion 𝓘(ℝ, EuclideanSpace ℝ (Fin dim)) ∞ (fun x ↦ (g' x).1) ∧
      ∀ x y : StandardSimplex ρ.1, (∀ v ∈ ρ.1, 0 < x.1 v) → (∀ v ∈ ρ.1, 0 < y.1 v) →
        ∀ h : C.IsotropyGroup, h • g' x = g' x → h • g' y = g' y := by
  obtain ⟨σ₀, hρσ₀, hcov, g, hg_proj, hg_imm, hg_stab⟩ := hσ₀
  let φ := affineFaceSimplexMap pos σ₀.1 hρσ₀
  refine ⟨g ∘ φ, fun x ↦ ?_, ?_, fun x y hx hy h hfix ↦ ?_⟩
  · simp only [Function.comp_apply]
    rw [hg_proj, faceInclusion_affineFaceSimplexMap pos hpos ρ σ₀ hρσ₀ x]
  · refine hg_imm.comp_linear (affineCoordLinear pos ρ.1 σ₀.1) (fun x ↦ funext fun w ↦ ?_)
      (fun c _ hc ↦ by
        have hlin : affineCoordLinear pos ρ.1 σ₀.1 c = 0 := hc
        exact affineCoordLinear_injective pos hpos hinj ρ.2 hρσ₀ (hlin.trans (map_zero _).symm))
    exact (affineFaceSimplexMap_apply pos σ₀.1 hρσ₀ x w.1).trans
      (Finset.sum_coe_sort ρ.1 fun v ↦ x.1 v * (pos v).1 w.1).symm
  · have hpos_φ : ∀ z : StandardSimplex ρ.1, (∀ v ∈ ρ.1, 0 < z.1 v) →
        ∀ w ∈ σ₀.1, 0 < (φ z).1 w := fun z hz w hw ↦ by
      rw [affineFaceSimplexMap_apply]
      obtain ⟨v₀, hv₀, hwv₀⟩ := hcov w hw
      exact Finset.sum_pos'
        (fun v _ ↦ mul_nonneg (StandardSimplex.nonneg z v) (Realization.nonneg M (pos v) w))
        ⟨v₀, hv₀, mul_pos (hz v₀ hv₀) (Realization.pos_of_mem_support M (pos v₀) hwv₀)⟩
    exact hg_stab (φ x) (φ y) (hpos_φ x hx) (hpos_φ y hy) h hfix

/-- Pullback of closed-star right-derivative injectivity across two faces `(ρ₁, ρ₂)` of `K'`
along an injective affine realization map `|K'| → |M|`. -/
theorem starDeriv_comp_affineRealizationMap
    {ι κ : Type*} {M : AbstractSimplicialComplex ι} {K' : AbstractSimplicialComplex κ}
    {C : OrbifoldChart.{u, v} B dim}
    (ρ_act : C.IsotropyGroup →* (EuclideanSpace ℝ (Fin dim) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin dim)))
    (hρ_act : ∀ (g : C.IsotropyGroup) (x : C.chartSet), (g • x).1 = ρ_act g x.1)
    {f : M.Realization → B}
    (pos : κ → M.Realization)
    (hpos : ∀ ρ ∈ K', ∃ σ ∈ M, ∀ v ∈ ρ, (pos v).1.support ⊆ σ)
    (hinj : Function.Injective (affineRealizationMap pos hpos))
    {ρ₁ ρ₂ : Face K'} {σ₁ σ₂ : Face M}
    (hρ₁ : ∀ v ∈ ρ₁.1, (pos v).1.support ⊆ σ₁.1)
    (hρ₂ : ∀ v ∈ ρ₂.1, (pos v).1.support ⊆ σ₂.1)
    (hcov₁ : ∀ w ∈ σ₁.1, ∃ v ∈ ρ₁.1, w ∈ (pos v).1.support)
    (hcov₂ : ∀ w ∈ σ₂.1, ∃ v ∈ ρ₂.1, w ∈ (pos v).1.support)
    (hM_lift₁ : ∃ g₁ : StandardSimplex σ₁.1 → C.chartSet,
      (∀ x, C.proj (g₁ x) = f (M.faceInclusion σ₁ x)) ∧
      TauCeti.IsSimplexImmersion 𝓘(ℝ, EuclideanSpace ℝ (Fin dim)) ∞ (fun x ↦ (g₁ x).1) ∧
      ∀ x y : StandardSimplex σ₁.1, (∀ w ∈ σ₁.1, 0 < x.1 w) → (∀ w ∈ σ₁.1, 0 < y.1 w) →
        ∀ h : C.IsotropyGroup, h • g₁ x = g₁ x → h • g₁ y = g₁ y)
    (hM_lift₂ : ∃ g₂ : StandardSimplex σ₂.1 → C.chartSet,
      (∀ x, C.proj (g₂ x) = f (M.faceInclusion σ₂ x)) ∧
      TauCeti.IsSimplexImmersion 𝓘(ℝ, EuclideanSpace ℝ (Fin dim)) ∞ (fun x ↦ (g₂ x).1) ∧
      ∀ x y : StandardSimplex σ₂.1, (∀ w ∈ σ₂.1, 0 < x.1 w) → (∀ w ∈ σ₂.1, 0 < y.1 w) →
        ∀ h : C.IsotropyGroup, h • g₂ x = g₂ x → h • g₂ y = g₂ y)
    (hM_star : ∀ (gσ : StandardSimplex σ₁.1 → C.chartSet)
      (gτ : StandardSimplex σ₂.1 → C.chartSet),
      (∀ x, C.proj (gσ x) = f (M.faceInclusion σ₁ x)) →
      TauCeti.IsSimplexImmersion 𝓘(ℝ, EuclideanSpace ℝ (Fin dim)) ∞ (fun x ↦ (gσ x).1) →
      (∀ x y : StandardSimplex σ₁.1, (∀ w ∈ σ₁.1, 0 < x.1 w) → (∀ w ∈ σ₁.1, 0 < y.1 w) →
        ∀ h : C.IsotropyGroup, h • gσ x = gσ x → h • gσ y = gσ y) →
      (∀ x, C.proj (gτ x) = f (M.faceInclusion σ₂ x)) →
      TauCeti.IsSimplexImmersion 𝓘(ℝ, EuclideanSpace ℝ (Fin dim)) ∞ (fun x ↦ (gτ x).1) →
      (∀ x y : StandardSimplex σ₂.1, (∀ w ∈ σ₂.1, 0 < x.1 w) → (∀ w ∈ σ₂.1, 0 < y.1 w) →
        ∀ h : C.IsotropyGroup, h • gτ x = gτ x → h • gτ y = gτ y) →
      ∀ (b x : StandardSimplex σ₁.1) (b' y : StandardSimplex σ₂.1)
        (u : EuclideanSpace ℝ (Fin dim)),
        (b : ι →₀ ℝ) = b' → gσ b = gτ b' →
        HasDerivWithinAt
          (Set.IccExtend zero_le_one (fun t ↦ (gσ (StandardSimplex.lineMap b x t)).1))
          u (Set.Icc 0 1) 0 →
        HasDerivWithinAt
          (Set.IccExtend zero_le_one (fun t ↦ (gτ (StandardSimplex.lineMap b' y t)).1))
          u (Set.Icc 0 1) 0 →
        (x : ι →₀ ℝ) = y ∧ gσ x = gτ y)
    {g₁' : StandardSimplex ρ₁.1 → C.chartSet}
    {g₂' : StandardSimplex ρ₂.1 → C.chartSet}
    (hg₁'_proj : ∀ x, C.proj (g₁' x) = f (affineRealizationMap pos hpos (K'.faceInclusion ρ₁ x)))
    (hg₁'_imm : TauCeti.IsSimplexImmersion 𝓘(ℝ, EuclideanSpace ℝ (Fin dim)) ∞ (fun x ↦ (g₁' x).1))
    (hg₂'_proj : ∀ x, C.proj (g₂' x) = f (affineRealizationMap pos hpos (K'.faceInclusion ρ₂ x)))
    (hg₂'_imm : TauCeti.IsSimplexImmersion 𝓘(ℝ, EuclideanSpace ℝ (Fin dim)) ∞ (fun x ↦ (g₂' x).1))
    {b x : StandardSimplex ρ₁.1} {b' y : StandardSimplex ρ₂.1}
    {u : EuclideanSpace ℝ (Fin dim)}
    (hbb' : (b : κ →₀ ℝ) = b') (hgb : g₁' b = g₂' b')
    (hdu₁ : HasDerivWithinAt
      (Set.IccExtend zero_le_one (fun t ↦ (g₁' (StandardSimplex.lineMap b x t)).1))
      u (Set.Icc 0 1) 0)
    (hdu₂ : HasDerivWithinAt
      (Set.IccExtend zero_le_one (fun t ↦ (g₂' (StandardSimplex.lineMap b' y t)).1))
      u (Set.Icc 0 1) 0) :
    (x : κ →₀ ℝ) = y ∧ g₁' x = g₂' y := by
  obtain ⟨g₁, hg₁_proj, hg₁_imm, hg₁_stab⟩ := hM_lift₁
  obtain ⟨g₂, hg₂_proj, hg₂_imm, hg₂_stab⟩ := hM_lift₂
  let φ₁ := affineFaceSimplexMap pos σ₁.1 hρ₁
  let φ₂ := affineFaceSimplexMap pos σ₂.1 hρ₂
  have hpos_φ₁ : ∀ z : StandardSimplex ρ₁.1, (∀ v ∈ ρ₁.1, 0 < z.1 v) →
      ∀ w ∈ σ₁.1, 0 < (φ₁ z).1 w := fun z hz w hw ↦ by
    rw [affineFaceSimplexMap_apply]
    obtain ⟨v₀, hv₀, hwv₀⟩ := hcov₁ w hw
    exact Finset.sum_pos'
      (fun v _ ↦ mul_nonneg (StandardSimplex.nonneg z v) (Realization.nonneg M (pos v) w))
      ⟨v₀, hv₀, mul_pos (hz v₀ hv₀) (Realization.pos_of_mem_support M (pos v₀) hwv₀)⟩
  have hpos_φ₂ : ∀ z : StandardSimplex ρ₂.1, (∀ v ∈ ρ₂.1, 0 < z.1 v) →
      ∀ w ∈ σ₂.1, 0 < (φ₂ z).1 w := fun z hz w hw ↦ by
    rw [affineFaceSimplexMap_apply]
    obtain ⟨v₀, hv₀, hwv₀⟩ := hcov₂ w hw
    exact Finset.sum_pos'
      (fun v _ ↦ mul_nonneg (StandardSimplex.nonneg z v) (Realization.nonneg M (pos v) w))
      ⟨v₀, hv₀, mul_pos (hz v₀ hv₀) (Realization.pos_of_mem_support M (pos v₀) hwv₀)⟩
  have hg₁φ_proj : ∀ z, C.proj (g₁ (φ₁ z)) =
      f (affineRealizationMap pos hpos (K'.faceInclusion ρ₁ z)) := fun z ↦ by
    rw [hg₁_proj, faceInclusion_affineFaceSimplexMap]
  have hg₂φ_proj : ∀ z, C.proj (g₂ (φ₂ z)) =
      f (affineRealizationMap pos hpos (K'.faceInclusion ρ₂ z)) := fun z ↦ by
    rw [hg₂_proj, faceInclusion_affineFaceSimplexMap]
  have hg₁φ_cont : Continuous (g₁ ∘ φ₁) :=
    (continuous_induced_rng.mpr hg₁_imm.continuous).comp (by
      refine continuous_induced_rng.mpr (continuous_pi fun w ↦ ?_)
      simp only [Function.comp_apply, φ₁, affineFaceSimplexMap_apply]
      refine continuous_finsetSum _ fun v _ ↦
        ((continuous_apply v).comp (continuous_induced_dom :
          Continuous fun z : StandardSimplex ρ₁.1 ↦ (z.1 : κ → ℝ))).mul continuous_const)
  have hg₂φ_cont : Continuous (g₂ ∘ φ₂) :=
    (continuous_induced_rng.mpr hg₂_imm.continuous).comp (by
      refine continuous_induced_rng.mpr (continuous_pi fun w ↦ ?_)
      simp only [Function.comp_apply, φ₂, affineFaceSimplexMap_apply]
      refine continuous_finsetSum _ fun v _ ↦
        ((continuous_apply v).comp (continuous_induced_dom :
          Continuous fun z : StandardSimplex ρ₂.1 ↦ (z.1 : κ → ℝ))).mul continuous_const)
  obtain ⟨k₁, hk₁⟩ := exists_smul_eq_lift (f := f ∘ affineRealizationMap pos hpos) ρ_act hρ_act
    hg₁φ_cont (continuous_induced_rng.mpr hg₁'_imm.continuous) hg₁φ_proj hg₁'_proj
    (fun a b ha hb h ↦ ⟨hg₁_stab (φ₁ a) (φ₁ b) (hpos_φ₁ a ha) (hpos_φ₁ b hb) h,
      hg₁_stab (φ₁ b) (φ₁ a) (hpos_φ₁ b hb) (hpos_φ₁ a ha) h⟩)
  obtain ⟨k₂, hk₂⟩ := exists_smul_eq_lift (f := f ∘ affineRealizationMap pos hpos) ρ_act hρ_act
    hg₂φ_cont (continuous_induced_rng.mpr hg₂'_imm.continuous) hg₂φ_proj hg₂'_proj
    (fun a b ha hb h ↦ ⟨hg₂_stab (φ₂ a) (φ₂ b) (hpos_φ₂ a ha) (hpos_φ₂ b hb) h,
      hg₂_stab (φ₂ b) (φ₂ a) (hpos_φ₂ b hb) (hpos_φ₂ a ha) h⟩)
  obtain ⟨hg₁s_proj, hg₁s_imm, hg₁s_stab⟩ :=
    smul_stratifiedLift ρ_act hρ_act hg₁_proj hg₁_imm hg₁_stab k₁
  obtain ⟨hg₂s_proj, hg₂s_imm, hg₂s_stab⟩ :=
    smul_stratifiedLift ρ_act hρ_act hg₂_proj hg₂_imm hg₂_stab k₂
  have hφb : (φ₁ b : ι →₀ ℝ) = φ₂ b' := by
    have h1 := congrArg Subtype.val (faceInclusion_affineFaceSimplexMap pos hpos ρ₁ σ₁ hρ₁ b)
    have h2 := congrArg Subtype.val (faceInclusion_affineFaceSimplexMap pos hpos ρ₂ σ₂ hρ₂ b')
    rw [faceInclusion_val] at h1 h2
    rw [h1, h2]
    have hfi : K'.faceInclusion ρ₁ b = K'.faceInclusion ρ₂ b' := Subtype.ext (by
      rw [faceInclusion_val, faceInclusion_val]; exact hbb')
    rw [hfi]
  have hgb_s : k₁ • g₁ (φ₁ b) = k₂ • g₂ (φ₂ b') := by
    rw [hk₁, hk₂] at hgb; exact hgb
  have hdu₁' : HasDerivWithinAt
      (Set.IccExtend zero_le_one (fun t ↦ ((k₁ • g₁ (StandardSimplex.lineMap (φ₁ b) (φ₁ x) t))).1))
      u (Set.Icc 0 1) 0 := by
    have hfn : (fun t : unitInterval ↦ ((k₁ • g₁ (StandardSimplex.lineMap (φ₁ b) (φ₁ x) t))).1) =
        fun t ↦ (g₁' (StandardSimplex.lineMap b x t)).1 := funext fun t ↦ by
      rw [← affineFaceSimplexMap_lineMap pos σ₁.1 hρ₁ b x t, hk₁]; rfl
    rwa [hfn]
  have hdu₂' : HasDerivWithinAt
      (Set.IccExtend zero_le_one
        (fun t ↦ ((k₂ • g₂ (StandardSimplex.lineMap (φ₂ b') (φ₂ y) t))).1))
      u (Set.Icc 0 1) 0 := by
    have hfn : (fun t : unitInterval ↦ ((k₂ • g₂ (StandardSimplex.lineMap (φ₂ b') (φ₂ y) t))).1) =
        fun t ↦ (g₂' (StandardSimplex.lineMap b' y t)).1 := funext fun t ↦ by
      rw [← affineFaceSimplexMap_lineMap pos σ₂.1 hρ₂ b' y t, hk₂]; rfl
    rwa [hfn]
  obtain ⟨hφxy, hgxy⟩ := hM_star (fun z ↦ k₁ • g₁ z) (fun z ↦ k₂ • g₂ z)
    hg₁s_proj hg₁s_imm hg₁s_stab hg₂s_proj hg₂s_imm hg₂s_stab
    (φ₁ b) (φ₁ x) (φ₂ b') (φ₂ y) u hφb hgb_s hdu₁' hdu₂'
  have hfi_eq : K'.faceInclusion ρ₁ x = K'.faceInclusion ρ₂ y := hinj (by
    rw [← faceInclusion_affineFaceSimplexMap pos hpos ρ₁ σ₁ hρ₁ x,
      ← faceInclusion_affineFaceSimplexMap pos hpos ρ₂ σ₂ hρ₂ y]
    exact Subtype.ext (by rw [faceInclusion_val, faceInclusion_val]; exact hφxy))
  refine ⟨?_, ?_⟩
  · rw [← faceInclusion_val K' ρ₁ x, ← faceInclusion_val K' ρ₂ y, hfi_eq]
  · rw [hk₁, hk₂]; exact hgxy

/-- Exact support face `σ₀(ρ) = ⋃ v ∈ ρ, (pos v).1.support` inside `M` for an affine map. -/
private noncomputable def affineSupportFace {ι κ : Type*}
    {M : AbstractSimplicialComplex ι} {K' : AbstractSimplicialComplex κ}
    (pos : κ → M.Realization)
    (hpos : ∀ ρ ∈ K', ∃ σ ∈ M, ∀ v ∈ ρ, (pos v).1.support ⊆ σ)
    (ρ : Face K') : Face M := by
  classical
  refine ⟨ρ.1.biUnion fun v ↦ (pos v).1.support, ?_⟩
  obtain ⟨σ, hσ, hρσ⟩ := hpos ρ.1 ρ.2
  refine M.isRelLowerSet_faces.mem_of_le hσ ?_ ?_
  · intro w hw
    obtain ⟨v, hv, hwv⟩ := Finset.mem_biUnion.mp hw
    exact hρσ v hv hwv
  · obtain ⟨v₀, hv₀⟩ := K'.isRelLowerSet_faces.prop_of_mem ρ.2
    obtain ⟨w₀, hw₀⟩ := M.isRelLowerSet_faces.prop_of_mem (support_mem M (pos v₀))
    exact ⟨w₀, Finset.mem_biUnion.mpr ⟨v₀, hv₀, hw₀⟩⟩

/-- `HasAtlasStarImmersionLifts` pulls back along any injective affine realization map. -/
theorem hasAtlasStarImmersionLifts_comp_affineRealizationMap
    {m : ℕ} (C : Fin m → OrbifoldChart.{u, v} B dim)
    (ρ_act : ∀ j, (C j).IsotropyGroup →*
      (EuclideanSpace ℝ (Fin dim) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin dim)))
    (hρ_act : ∀ j (g : (C j).IsotropyGroup) (x : (C j).chartSet), (g • x).1 = ρ_act j g x.1)
    {ι κ : Type*} {M : AbstractSimplicialComplex ι} {K' : AbstractSimplicialComplex κ}
    {f : M.Realization → B}
    (hM : HasAtlasStarImmersionLifts C M f)
    (pos : κ → M.Realization)
    (hpos : ∀ ρ ∈ K', ∃ σ ∈ M, ∀ v ∈ ρ, (pos v).1.support ⊆ σ)
    (hinj : Function.Injective (affineRealizationMap pos hpos)) :
    HasAtlasStarImmersionLifts C K' (f ∘ affineRealizationMap pos hpos) := by
  classical
  intro v₀
  obtain ⟨w₀, hw₀⟩ := M.isRelLowerSet_faces.prop_of_mem (support_mem M (pos v₀))
  obtain ⟨j, hj_lift, hj_star⟩ := hM w₀
  refine ⟨j, fun ρ hv₀ ↦ ?_, fun ρ₁ ρ₂ hv₁ hv₂ g₁ g₂ hg₁p hg₁i _ hg₂p hg₂i _ b x b' y u hbb'
      hgb hdu₁ hdu₂ ↦ ?_⟩
  · let σ₀ := affineSupportFace pos hpos ρ
    have hw₀_σ₀ : w₀ ∈ σ₀.1 := Finset.mem_biUnion.mpr ⟨v₀, hv₀, hw₀⟩
    exact exists_stratifiedLift_comp_affineRealizationMap pos hpos hinj ρ
      ⟨σ₀, fun v hv ↦ Finset.subset_biUnion_of_mem (fun v ↦ (pos v).1.support) hv,
        fun w hw ↦ Finset.mem_biUnion.mp hw, hj_lift σ₀ hw₀_σ₀⟩
  · let σ₁ := affineSupportFace pos hpos ρ₁
    let σ₂ := affineSupportFace pos hpos ρ₂
    have hw₀_σ₁ : w₀ ∈ σ₁.1 := Finset.mem_biUnion.mpr ⟨v₀, hv₁, hw₀⟩
    have hw₀_σ₂ : w₀ ∈ σ₂.1 := Finset.mem_biUnion.mpr ⟨v₀, hv₂, hw₀⟩
    exact starDeriv_comp_affineRealizationMap (ρ_act j) (hρ_act j) pos hpos hinj
      (fun v hv ↦ Finset.subset_biUnion_of_mem (fun v ↦ (pos v).1.support) hv)
      (fun v hv ↦ Finset.subset_biUnion_of_mem (fun v ↦ (pos v).1.support) hv)
      (fun w hw ↦ Finset.mem_biUnion.mp hw) (fun w hw ↦ Finset.mem_biUnion.mp hw)
      (hj_lift σ₁ hw₀_σ₁) (hj_lift σ₂ hw₀_σ₂) (hj_star σ₁ σ₂ hw₀_σ₁ hw₀_σ₂)
      hg₁p hg₁i hg₂p hg₂i hbb' hgb hdu₁ hdu₂

/-- Single-chart `HasStarImmersionLifts` pulls back along any injective affine realization map. -/
theorem hasStarImmersionLifts_comp_affineRealizationMap
    {C : OrbifoldChart.{u, v} B dim}
    (ρ_act : C.IsotropyGroup →* (EuclideanSpace ℝ (Fin dim) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin dim)))
    (hρ_act : ∀ (g : C.IsotropyGroup) (x : C.chartSet), (g • x).1 = ρ_act g x.1)
    {ι κ : Type*} {M : AbstractSimplicialComplex ι} {K' : AbstractSimplicialComplex κ}
    {f : M.Realization → B}
    (hM : HasStarImmersionLifts M C f)
    (pos : κ → M.Realization)
    (hpos : ∀ ρ ∈ K', ∃ σ ∈ M, ∀ v ∈ ρ, (pos v).1.support ⊆ σ)
    (hinj : Function.Injective (affineRealizationMap pos hpos)) :
    HasStarImmersionLifts K' C (f ∘ affineRealizationMap pos hpos) := by
  classical
  constructor
  · intro ρ
    let σ₀ := affineSupportFace pos hpos ρ
    obtain ⟨g, hp, hi, hs⟩ := hM.1 σ₀
    obtain ⟨g', hp', hi', hs'⟩ := exists_stratifiedLift_comp_affineRealizationMap pos hpos hinj ρ
      ⟨σ₀, fun v hv ↦ Finset.subset_biUnion_of_mem (fun v ↦ (pos v).1.support) hv,
        fun w hw ↦ Finset.mem_biUnion.mp hw, g, hp, hi, fun a b ha hb h' ↦ (hs a b ha hb h').1⟩
    exact ⟨g', hp', hi', fun a b ha hb h' ↦ ⟨hs' a b ha hb h', hs' b a hb ha h'⟩⟩
  · intro ρ₁ ρ₂ g₁ g₂ hg₁p hg₁i _ hg₂p hg₂i _ b x b' y u hbb' hgb hdu₁ hdu₂
    let σ₁ := affineSupportFace pos hpos ρ₁
    let σ₂ := affineSupportFace pos hpos ρ₂
    obtain ⟨g₁M, hp₁, hi₁, hs₁⟩ := hM.1 σ₁
    obtain ⟨g₂M, hp₂, hi₂, hs₂⟩ := hM.1 σ₂
    exact starDeriv_comp_affineRealizationMap ρ_act hρ_act pos hpos hinj
      (fun v hv ↦ Finset.subset_biUnion_of_mem (fun v ↦ (pos v).1.support) hv)
      (fun v hv ↦ Finset.subset_biUnion_of_mem (fun v ↦ (pos v).1.support) hv)
      (fun w hw ↦ Finset.mem_biUnion.mp hw) (fun w hw ↦ Finset.mem_biUnion.mp hw)
      ⟨g₁M, hp₁, hi₁, fun a c ha hc h' ↦ (hs₁ a c ha hc h').1⟩
      ⟨g₂M, hp₂, hi₂, fun a c ha hc h' ↦ (hs₂ a c ha hc h').1⟩
      (hM.2 σ₁ σ₂) hg₁p hg₁i hg₂p hg₂i hbb' hgb hdu₁ hdu₂

/-- Barycentric subdivision preserves `HasAtlasStarImmersionLifts`. -/
theorem hasAtlasStarImmersionLifts_barycentricSubdivision
    {m : ℕ} (C : Fin m → OrbifoldChart.{u, v} B dim)
    (ρ_act : ∀ j, (C j).IsotropyGroup →*
      (EuclideanSpace ℝ (Fin dim) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin dim)))
    (hρ_act : ∀ j (g : (C j).IsotropyGroup) (x : (C j).chartSet), (g • x).1 = ρ_act j g x.1)
    {ι : Type*} {M : AbstractSimplicialComplex ι} {f : M.Realization → B}
    (hM : HasAtlasStarImmersionLifts C M f) :
    let M' := TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
      M.toPreAbstractSimplicialComplex
    HasAtlasStarImmersionLifts C M' (f ∘ M.barycentricSubdivisionRealizationMap) := by
  classical
  intro M'
  let pos : Face M → M.Realization := fun σ ↦
    ⟨M.faceBarycenter σ, TauCeti.mem_standardGeometricComplex_space_iff.2 ⟨fun v ↦ by
      rw [faceBarycenter_apply]; split_ifs <;> positivity, by
      have hsupp : (M.faceBarycenter σ).support ⊆ σ.1 := by
        intro v hv
        rw [Finsupp.mem_support_iff, faceBarycenter_apply] at hv
        by_contra hn; exact hv (ite_eq_right hn)
      rw [Finsupp.sum_of_support_subset _ hsupp (fun _ r ↦ r) (fun _ _ ↦ rfl)]
      have hpos_c : (0 : ℝ) < σ.1.card :=
        Nat.cast_pos.mpr (M.isRelLowerSet_faces.prop_of_mem σ.2).card_pos
      calc
        ∑ v ∈ σ.1, M.faceBarycenter σ v = ∑ _v ∈ σ.1, (σ.1.card : ℝ)⁻¹ :=
          Finset.sum_congr rfl fun v hv ↦ by rw [faceBarycenter_apply, ite_eq_left hv]
        _ = 1 := by rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hpos_c.ne'], by
      have hsupp_eq : (M.faceBarycenter σ).support = σ.1 := by
        ext v; rw [Finsupp.mem_support_iff, faceBarycenter_apply]
        by_cases hv : v ∈ σ.1
        · rw [ite_eq_left hv]
          have hne : (σ.1.card : ℝ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (M.isRelLowerSet_faces.prop_of_mem σ.2).card_pos.ne'
          exact iff_of_true (inv_ne_zero hne) hv
        · rw [ite_eq_right hv]; exact iff_of_false (not_not.mpr rfl) hv
      exact hsupp_eq.symm ▸ σ.2⟩⟩
  have hpos : ∀ ρ ∈ M', ∃ σ ∈ M, ∀ v ∈ ρ, (pos v).1.support ⊆ σ := fun ρ hρ ↦ by
    have hch : ρ.Nonempty ∧ IsChain (· ≤ ·) (ρ : Set (Face M.toPreAbstractSimplicialComplex)) :=
      TauCeti.PreAbstractSimplicialComplex.mem_barycentricSubdivision_iff.mp hρ
    obtain ⟨σ, _, hσmax⟩ := hch.2.exists_isGreatest ρ.finite_toSet hch.1
    refine ⟨σ.1, σ.2, fun τ hτ v hv ↦ ?_⟩
    rw [Finsupp.mem_support_iff, faceBarycenter_apply] at hv
    have hvτ : v ∈ τ.1 := by by_contra hn; exact hv (ite_eq_right hn)
    exact hσmax hτ hvτ
  have heq : affineRealizationMap pos hpos = M.barycentricSubdivisionRealizationMap := by
    funext x; apply Subtype.ext
    rw [affineRealizationMap_val, barycentricSubdivisionRealizationMap_val,
      barycentricSubdivisionLinearMap_eq_linearCombination, Finsupp.linearCombination_apply]
  have hinj : Function.Injective (affineRealizationMap pos hpos) := by
    rw [heq]; exact M.barycentricSubdivisionRealizationMap_injective
  have hres := hasAtlasStarImmersionLifts_comp_affineRealizationMap C ρ_act hρ_act hM pos hpos hinj
  rwa [heq] at hres

/-- Iterated barycentric subdivision preserves `HasAtlasStarImmersionLifts`. -/
theorem hasAtlasStarImmersionLifts_iterBary
    {m : ℕ} (C : Fin m → OrbifoldChart.{u, v} B dim)
    (ρ_act : ∀ j, (C j).IsotropyGroup →*
      (EuclideanSpace ℝ (Fin dim) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin dim)))
    (hρ_act : ∀ j (g : (C j).IsotropyGroup) (x : (C j).chartSet), (g • x).1 = ρ_act j g x.1)
    {V : Type*} (K : AbstractSimplicialComplex V) {f : K.Realization → B}
    (hK : HasAtlasStarImmersionLifts C K f) :
    ∀ n : ℕ, HasAtlasStarImmersionLifts C (iterBaryComplex K n) (f ∘ iterBaryHomeomorph K n)
  | 0 => hK
  | n + 1 => by
      have ih := hasAtlasStarImmersionLifts_iterBary C ρ_act hρ_act K hK n
      have hcomp : f ∘ iterBaryHomeomorph K (n + 1) =
          (f ∘ iterBaryHomeomorph K n) ∘
            (iterBaryComplex K n).barycentricSubdivisionRealizationMap :=
        funext fun x ↦ congrArg f (iterBaryHomeomorph_succ K n x)
      rw [hcomp]
      exact hasAtlasStarImmersionLifts_barycentricSubdivision C ρ_act hρ_act ih

end AffinePullback

/-! ### 3. Lebesgue Star-Mesh Shrink and Chart Transfer on Compact Targets -/

section StarMeshTransfer

/-- **Lebesgue star-mesh shrink**: for any finite abstract simplicial complex `K`, any open cover
`{U i}` of `|K|`, and any `m₀`, there exists `m ≥ m₀` such that the closed star of every vertex of
`iterBaryComplex K m` maps under `iterBaryHomeomorph K m` into a single `U i`. -/
theorem exists_iterBary_star_subset_cover {V : Type*} [Finite V]
    (K : AbstractSimplicialComplex V) {ι : Type*} (U : ι → Set K.Realization)
    (hopen : ∀ i, IsOpen (U i)) (hcover : (Set.univ : Set K.Realization) ⊆ ⋃ i, U i) (m₀ : ℕ) :
    ∃ m ≥ m₀, ∀ v : iterBaryVertex K m, ∃ i : ι,
      ∀ σ : Face (iterBaryComplex K m), v ∈ σ.1 →
        iterBaryHomeomorph K m '' Set.range ((iterBaryComplex K m).faceInclusion σ) ⊆ U i := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let eK := K.realizationHomeomorphEuclidean
  let R := K.toPreAbstractSimplicialComplex.realization
  have hcov_open : ∀ i : ι, IsOpen (eK.symm ⁻¹' U i) :=
    fun i ↦ (hopen i).preimage eK.symm.continuous
  choose W_cov hW_open hW_eq using fun i : ι ↦ isOpen_induced_iff.mp (hcov_open i)
  have hR_cover : R ⊆ ⋃ i, W_cov i := by
    intro r hr
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcover (Set.mem_univ (eK.symm ⟨r, hr⟩)))
    exact Set.mem_iUnion.mpr ⟨i, by
      change (⟨r, hr⟩ : R) ∈ Subtype.val ⁻¹' W_cov i
      rw [hW_eq i]; exact hi⟩
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric
    K.toPreAbstractSimplicialComplex.isCompact_realization hW_open hR_cover
  let B_open : R → Set K.Realization := fun r ↦
    eK ⁻¹' (Subtype.val ⁻¹' Metric.ball r.1 (δ / 4))
  have hB_open : ∀ r : R, IsOpen (B_open r) := fun r ↦
    (Metric.isOpen_ball.preimage continuous_subtype_val).preimage eK.continuous
  have hB_cover : Set.range (id : K.Realization → K.Realization) ⊆ ⋃ r : R, B_open r := by
    rintro y _
    exact Set.mem_iUnion.mpr ⟨eK y, show dist (eK y).1 (eK y).1 < δ / 4 by
      rw [dist_self]; linarith⟩
  obtain ⟨m, hm, hsub⟩ :=
    exists_iterBary_simplex_subset_cover K id continuous_id B_open hB_open hB_cover m₀
  refine ⟨m, hm, fun v ↦ ?_⟩
  let y_v : K.Realization := iterBaryHomeomorph K m ((iterBaryComplex K m).vertex v)
  obtain ⟨i, hi⟩ := hleb (eK y_v).1 (eK y_v).2
  refine ⟨i, fun σ hvσ ↦ ?_⟩
  obtain ⟨r, hr⟩ := hsub σ
  rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
  have hmem_v : y_v ∈ B_open r := by
    refine hr ⟨iterBaryHomeomorph K m ((iterBaryComplex K m).vertex v),
      ⟨(iterBaryComplex K m).vertex v, ?_, rfl⟩, rfl⟩
    exact ⟨stdSimplexVertex σ.1 ⟨v, hvσ⟩, faceInclusion_stdSimplexVertex _ _ _⟩
  have hmem_x : iterBaryHomeomorph K m ((iterBaryComplex K m).faceInclusion σ x) ∈ B_open r :=
    hr ⟨_, ⟨_, ⟨x, rfl⟩, rfl⟩, rfl⟩
  have hdist : dist (eK (iterBaryHomeomorph K m ((iterBaryComplex K m).faceInclusion σ x))).1
      (eK y_v).1 < δ := by
    have d1 : dist (eK (iterBaryHomeomorph K m ((iterBaryComplex K m).faceInclusion σ x))).1
        r.1 < δ / 4 := Metric.mem_ball.mp hmem_x
    have d2 : dist (eK y_v).1 r.1 < δ / 4 := Metric.mem_ball.mp hmem_v
    calc
      dist (eK (iterBaryHomeomorph K m ((iterBaryComplex K m).faceInclusion σ x))).1 (eK y_v).1
        ≤ dist _ r.1 + dist r.1 (eK y_v).1 := dist_triangle _ _ _
      _ = dist _ r.1 + dist (eK y_v).1 r.1 := by rw [dist_comm r.1]
      _ < δ / 4 + δ / 4 := add_lt_add d1 d2
      _ < δ := by linarith
  have hinW : (eK (iterBaryHomeomorph K m ((iterBaryComplex K m).faceInclusion σ x))).1 ∈ W_cov i :=
    hi (Metric.mem_ball.mpr hdist)
  have hinPre : eK (iterBaryHomeomorph K m ((iterBaryComplex K m).faceInclusion σ x)) ∈
      Subtype.val ⁻¹' W_cov i := hinW
  rw [hW_eq i] at hinPre
  simpa only [Set.mem_preimage, Homeomorph.symm_apply_apply] using hinPre

/-- Finite-family version of `exists_iterBary_star_subset_cover`: simultaneously refines finitely
many open covers of `|K|`. -/
theorem exists_iterBary_star_subset_fin_covers {V : Type*} [Finite V]
    (K : AbstractSimplicialComplex V) {N : ℕ} {ι : Fin N → Type*}
    (U : ∀ a : Fin N, ι a → Set K.Realization)
    (hopen : ∀ a i, IsOpen (U a i))
    (hcover : ∀ a : Fin N, (Set.univ : Set K.Realization) ⊆ ⋃ i, U a i) (m₀ : ℕ) :
    ∃ m ≥ m₀, ∀ a : Fin N, ∀ v : iterBaryVertex K m, ∃ i : ι a,
      ∀ σ : Face (iterBaryComplex K m), v ∈ σ.1 →
        iterBaryHomeomorph K m '' Set.range ((iterBaryComplex K m).faceInclusion σ) ⊆ U a i := by
  let Uprod : ((a : Fin N) → ι a) → Set K.Realization := fun p ↦ ⋂ a : Fin N, U a (p a)
  have hopen_prod : ∀ p, IsOpen (Uprod p) := fun p ↦ isOpen_iInter_of_finite fun a ↦ hopen a (p a)
  have hcov_prod : (Set.univ : Set K.Realization) ⊆ ⋃ p, Uprod p := by
    intro y hy
    have hch : ∀ a : Fin N, ∃ i : ι a, y ∈ U a i := fun a ↦ Set.mem_iUnion.mp (hcover a hy)
    exact Set.mem_iUnion.mpr ⟨fun a ↦ (hch a).choose,
      Set.mem_iInter.mpr fun a ↦ (hch a).choose_spec⟩
  obtain ⟨m, hm, hstar⟩ := exists_iterBary_star_subset_cover K Uprod hopen_prod hcov_prod m₀
  refine ⟨m, hm, fun a v ↦ ?_⟩
  obtain ⟨p, hp⟩ := hstar v
  exact ⟨p a, fun σ hv ↦ (hp σ hv).trans (Set.iInter_subset (fun b ↦ U b (p b)) a)⟩

/-- **Subcomplex chart transfer with top-vertex isotropy**: given a finite centered polytope atlas,
a target chart `C k`, a compact set `S ⊆ (C k).targetSet`, a finite complex `K` with
`HasAtlasStarImmersionLifts C K f`, and finitely many auxiliary open covers `{W a}` of `|K|`,
there exists `n ≥ 1` such that `K' = iterBaryComplex K n` preserves `HasAtlasStarImmersionLifts`,
refines every `{W a}` on closed stars, and transfers both `HasStarImmersionLifts` and
`HasTopVertexIsotropy` over `C k` to every subcomplex of `K'` mapping into `S`. -/
theorem exists_iterBary_chart_transfer
    {B : Type u} [TopologicalSpace B] [T2Space B] {dim m : ℕ} {Index : Type*}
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
    (C : Fin m → OrbifoldChart.{u, v} B dim)
    (hfaith : ∀ j, FaithfulSMul (C j).IsotropyGroup (C j).chartSet)
    (ρ : ∀ j, (C j).IsotropyGroup →*
      (EuclideanSpace ℝ (Fin dim) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin dim)))
    (hρ : ∀ j (g : (C j).IsotropyGroup) (x : (C j).chartSet), (g • x).1 = ρ j g x.1)
    (idx : Fin m → Index)
    (trans : ∀ j, ChartTransition (C j) (charts (idx j)))
    (k : Fin m) {S : Set B} (hS_compact : IsCompact S) (hS_sub : S ⊆ (C k).targetSet)
    {V : Type} [Finite V] (K : AbstractSimplicialComplex V)
    {f : K.Realization → B} (hf_cont : Continuous f)
    (hK_atlas : HasAtlasStarImmersionLifts C K f)
    {N : ℕ} {ιW : Fin N → Type} (W : ∀ a : Fin N, ιW a → Set K.Realization)
    (hW_open : ∀ a i, IsOpen (W a i))
    (hW_cov : ∀ a, (Set.univ : Set K.Realization) ⊆ ⋃ i, W a i) :
    ∃ n : ℕ,
      let K' := iterBaryComplex K (n + 1)
      let f' := f ∘ iterBaryHomeomorph K (n + 1)
      HasAtlasStarImmersionLifts C K' f' ∧
      (∀ a : Fin N, ∀ v : iterBaryVertex K (n + 1), ∃ i : ιW a,
        ∀ σ : Face K', v ∈ σ.1 →
          iterBaryHomeomorph K (n + 1) '' Set.range (K'.faceInclusion σ) ⊆ W a i) ∧
      (∀ [DecidableEq (iterBaryVertex K (n + 1))] (V_L : Type) (L : AbstractSimplicialComplex V_L)
        (incl : V_L → iterBaryVertex K (n + 1)), Function.Injective incl →
        ∀ (hincl_face : ∀ σ ∈ L, σ.image incl ∈ K'),
        let ι_real : L.Realization → K'.Realization :=
          (PreAbstractSimplicialComplex.SimplicialMap.mk incl hincl_face).realizationMap
        (∀ σ : Face L, f' '' (ι_real '' Set.range (L.faceInclusion σ)) ⊆ S) →
        HasStarImmersionLifts L (C k) (f' ∘ ι_real) ∧
        HasTopVertexIsotropy L (C k) (f' ∘ ι_real)) := by
  classical
  -- Step 1: Build an open cover of `|K|` where every set meeting `f ⁻¹' S` is `f ⁻¹' U_y ∩ O_v`.
  let _ : Fintype V := Fintype.ofFinite V
  let O_v : V → Set K.Realization := fun v ↦ {z : K.Realization | 0 < z.1 v}
  have hO_open : ∀ v : V, IsOpen (O_v v) := fun v ↦ by
    have hcont : Continuous fun z : K.Realization ↦ z.1 v := by
      have heq : (fun z : K.Realization ↦ z.1 v) =
          fun z ↦ (K.realizationHomeomorphEuclidean z).1 v := funext fun z ↦ by
        rw [AbstractSimplicialComplex.realizationHomeomorphEuclidean_apply]
      rw [heq]
      exact (EuclideanSpace.proj v).continuous.comp
        (continuous_subtype_val.comp K.realizationHomeomorphEuclidean.continuous)
    exact isOpen_lt continuous_const hcont
  have hcover_pt : ∀ y : K.Realization,
      ∃ Ω : Set K.Realization, IsOpen Ω ∧ y ∈ Ω ∧
        (Ω ⊆ f ⁻¹' Sᶜ ∨
          ∃ (v : V) (j : Fin m) (U : Set B),
            Ω = f ⁻¹' U ∩ O_v v ∧ IsOpen U ∧ U ⊆ (C j).targetSet ∩ (C k).targetSet ∧
            (∀ σ : Face K, v ∈ σ.1 →
              ∃ g : StandardSimplex σ.1 → (C j).chartSet,
                (∀ x, (C j).proj (g x) = f (K.faceInclusion σ x)) ∧
                TauCeti.IsSimplexImmersion 𝓘(ℝ, EuclideanSpace ℝ (Fin dim)) ∞ (fun x ↦ (g x).1) ∧
                ∀ x y : StandardSimplex σ.1, (∀ w ∈ σ.1, 0 < x.1 w) → (∀ w ∈ σ.1, 0 < y.1 w) →
                  ∀ h : (C j).IsotropyGroup, h • g x = g x → h • g y = g y) ∧
            (∀ (σ τ : Face K), v ∈ σ.1 → v ∈ τ.1 →
              ∀ (gσ : StandardSimplex σ.1 → (C j).chartSet)
                (gτ : StandardSimplex τ.1 → (C j).chartSet),
                (∀ x, (C j).proj (gσ x) = f (K.faceInclusion σ x)) →
                TauCeti.IsSimplexImmersion 𝓘(ℝ, EuclideanSpace ℝ (Fin dim)) ∞ (fun x ↦ (gσ x).1) →
                (∀ x y : StandardSimplex σ.1, (∀ w ∈ σ.1, 0 < x.1 w) → (∀ w ∈ σ.1, 0 < y.1 w) →
                  ∀ h : (C j).IsotropyGroup, h • gσ x = gσ x → h • gσ y = gσ y) →
                (∀ x, (C j).proj (gτ x) = f (K.faceInclusion τ x)) →
                TauCeti.IsSimplexImmersion 𝓘(ℝ, EuclideanSpace ℝ (Fin dim)) ∞ (fun x ↦ (gτ x).1) →
                (∀ x y : StandardSimplex τ.1, (∀ w ∈ τ.1, 0 < x.1 w) → (∀ w ∈ τ.1, 0 < y.1 w) →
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
                  (x : V →₀ ℝ) = y ∧ gσ x = gτ y) ∧
            (∀ {ι' : Type} (L' : AbstractSimplicialComplex ι') (fL : L'.Realization → B)
              (σ : Face L'), fL '' Set.range (L'.faceInclusion σ) ⊆ U →
              (∃ g₁ : StandardSimplex σ.1 → (C j).chartSet,
                (∀ x, (C j).proj (g₁ x) = fL (L'.faceInclusion σ x)) ∧
                TauCeti.IsSimplexImmersion 𝓘(ℝ, EuclideanSpace ℝ (Fin dim)) ∞ (fun x ↦ (g₁ x).1) ∧
                ∀ x y : StandardSimplex σ.1, (∀ w ∈ σ.1, 0 < x.1 w) → (∀ w ∈ σ.1, 0 < y.1 w) →
                  ∀ h : (C j).IsotropyGroup, h • g₁ x = g₁ x → h • g₁ y = g₁ y) →
              ∃ g₂ : StandardSimplex σ.1 → (C k).chartSet,
                (∀ x, (C k).proj (g₂ x) = fL (L'.faceInclusion σ x)) ∧
                TauCeti.IsSimplexImmersion 𝓘(ℝ, EuclideanSpace ℝ (Fin dim)) ∞ (fun x ↦ (g₂ x).1) ∧
                ∀ x y : StandardSimplex σ.1, (∀ w ∈ σ.1, 0 < x.1 w) → (∀ w ∈ σ.1, 0 < y.1 w) →
                  ∀ h : (C k).IsotropyGroup, h • g₂ x = g₂ x ↔ h • g₂ y = g₂ y) ∧
            (∀ {ι' : Type} (L' : AbstractSimplicialComplex ι') (fL : L'.Realization → B)
              (σ τ : Face L'),
              fL '' Set.range (L'.faceInclusion σ) ⊆ U →
              fL '' Set.range (L'.faceInclusion τ) ⊆ U →
              (∀ (gσ : StandardSimplex σ.1 → (C j).chartSet)
                (gτ : StandardSimplex τ.1 → (C j).chartSet),
                (∀ x, (C j).proj (gσ x) = fL (L'.faceInclusion σ x)) →
                TauCeti.IsSimplexImmersion 𝓘(ℝ, EuclideanSpace ℝ (Fin dim)) ∞ (fun x ↦ (gσ x).1) →
                (∀ x y : StandardSimplex σ.1, (∀ w ∈ σ.1, 0 < x.1 w) → (∀ w ∈ σ.1, 0 < y.1 w) →
                  ∀ h : (C j).IsotropyGroup, h • gσ x = gσ x → h • gσ y = gσ y) →
                (∀ x, (C j).proj (gτ x) = fL (L'.faceInclusion τ x)) →
                TauCeti.IsSimplexImmersion 𝓘(ℝ, EuclideanSpace ℝ (Fin dim)) ∞ (fun x ↦ (gτ x).1) →
                (∀ x y : StandardSimplex τ.1, (∀ w ∈ τ.1, 0 < x.1 w) → (∀ w ∈ τ.1, 0 < y.1 w) →
                  ∀ h : (C j).IsotropyGroup, h • gτ x = gτ x → h • gτ y = gτ y) →
                ∀ (p x : StandardSimplex σ.1) (p' y : StandardSimplex τ.1)
                  (u : EuclideanSpace ℝ (Fin dim)),
                  (p : ι' →₀ ℝ) = p' → gσ p = gτ p' →
                  HasDerivWithinAt
                    (Set.IccExtend zero_le_one (fun t ↦ (gσ (StandardSimplex.lineMap p x t)).1))
                    u (Set.Icc 0 1) 0 →
                  HasDerivWithinAt
                    (Set.IccExtend zero_le_one (fun t ↦ (gτ (StandardSimplex.lineMap p' y t)).1))
                    u (Set.Icc 0 1) 0 →
                  (x : ι' →₀ ℝ) = y ∧ gσ x = gτ y) →
              ∀ (gσ : StandardSimplex σ.1 → (C k).chartSet)
                (gτ : StandardSimplex τ.1 → (C k).chartSet),
                (∀ x, (C k).proj (gσ x) = fL (L'.faceInclusion σ x)) →
                TauCeti.IsSimplexImmersion 𝓘(ℝ, EuclideanSpace ℝ (Fin dim)) ∞ (fun x ↦ (gσ x).1) →
                (∀ x y : StandardSimplex σ.1, (∀ w ∈ σ.1, 0 < x.1 w) → (∀ w ∈ σ.1, 0 < y.1 w) →
                  ∀ h : (C k).IsotropyGroup, h • gσ x = gσ x → h • gσ y = gσ y) →
                (∀ x, (C k).proj (gτ x) = fL (L'.faceInclusion τ x)) →
                TauCeti.IsSimplexImmersion 𝓘(ℝ, EuclideanSpace ℝ (Fin dim)) ∞ (fun x ↦ (gτ x).1) →
                (∀ x y : StandardSimplex τ.1, (∀ w ∈ τ.1, 0 < x.1 w) → (∀ w ∈ τ.1, 0 < y.1 w) →
                  ∀ h : (C k).IsotropyGroup, h • gτ x = gτ x → h • gτ y = gτ y) →
                ∀ (p x : StandardSimplex σ.1) (p' y : StandardSimplex τ.1)
                  (u : EuclideanSpace ℝ (Fin dim)),
                  (p : ι' →₀ ℝ) = p' → gσ p = gτ p' →
                  HasDerivWithinAt
                    (Set.IccExtend zero_le_one (fun t ↦ (gσ (StandardSimplex.lineMap p x t)).1))
                    u (Set.Icc 0 1) 0 →
                  HasDerivWithinAt
                    (Set.IccExtend zero_le_one (fun t ↦ (gτ (StandardSimplex.lineMap p' y t)).1))
                    u (Set.Icc 0 1) 0 →
                  (x : ι' →₀ ℝ) = y ∧ gσ x = gτ y)) := by
    intro y
    by_cases hyS : f y ∈ S
    · obtain ⟨v, hv⟩ := K.isRelLowerSet_faces.prop_of_mem (support_mem K y)
      obtain ⟨j, hj_lift, hj_star⟩ := hK_atlas v
      have hfy_j : f y ∈ (C j).targetSet := by
        let σy : Face K := ⟨y.1.support, support_mem K y⟩
        obtain ⟨g, hg_proj, -, -⟩ := hj_lift σy hv
        let y' : StandardSimplex σy.1 := ⟨y.1, by
          simpa only [σy, carrier_val] using mem_convexHull_carrier K y⟩
        have hy_eq : K.faceInclusion σy y' = y := Subtype.ext (faceInclusion_val K σy y')
        rw [← hy_eq, ← hg_proj y']
        exact (C j).proj_mem_targetSet (g y')
      let _ : FaithfulSMul (C j).IsotropyGroup (C j).chartSet := hfaith j
      let _ : FaithfulSMul (C k).IsotropyGroup (C k).chartSet := hfaith k
      obtain ⟨U, hU_open, hfyU, hU_sub, htr_lift, htr_star⟩ :=
        exists_overlap_cover_transfer charts faithfulSMul linearAction linearAction_apply compat
          (ρ j) (hρ j) (ρ k) (hρ k) (trans j) (trans k) ⟨hfy_j, hS_sub hyS⟩
      refine ⟨f ⁻¹' U ∩ O_v v, (hU_open.preimage hf_cont).inter (hO_open v),
        ⟨hfyU, Realization.pos_of_mem_support K y hv⟩,
        Or.inr ⟨v, j, U, rfl, hU_open, hU_sub, hj_lift, hj_star,
          fun {ι'} L' fL σ hσU hσg ↦ htr_lift L' fL σ hσU hσg,
          fun {ι'} L' fL σ τ hσU hτU hst ↦ htr_star L' fL σ τ hσU hτU hst⟩⟩
    · refine ⟨f ⁻¹' Sᶜ, hS_compact.isClosed.isOpen_compl.preimage hf_cont, hyS, Or.inl Subset.rfl⟩
  choose Ω hΩ_open hΩ_mem hΩ_spec using hcover_pt
  -- Step 2: Combine `{Ω y}` with the `N` auxiliary covers `{W a}` into a `(N + 1)`-family.
  let ιAll : Fin (N + 1) → Type _ := Fin.cases K.Realization ιW
  let UAll : ∀ a : Fin (N + 1), ιAll a → Set K.Realization :=
    Fin.cases (motive := fun a ↦ ιAll a → Set K.Realization) Ω W
  have hUAll_open : ∀ a i, IsOpen (UAll a i) := by
    intro a; refine Fin.cases ?_ ?_ a
    · exact hΩ_open
    · exact hW_open
  have hUAll_cov : ∀ a, (Set.univ : Set K.Realization) ⊆ ⋃ i, UAll a i := by
    intro a; refine Fin.cases ?_ ?_ a
    · intro y _; exact Set.mem_iUnion.mpr ⟨y, hΩ_mem y⟩
    · exact hW_cov
  obtain ⟨n, -, hstar_n⟩ := exists_iterBary_star_subset_fin_covers K UAll hUAll_open hUAll_cov 0
  refine ⟨n, ?_, ?_, ?_⟩
  · exact hasAtlasStarImmersionLifts_iterBary C ρ hρ K hK_atlas (n + 1)
  · intro a v
    -- `v` is a face of `K_n`; pick any vertex `w₀ ∈ v.1` and use `hstar_n a.succ w₀`.
    obtain ⟨w₀, hw₀⟩ := (iterBaryComplex K n).isRelLowerSet_faces.prop_of_mem v.2
    obtain ⟨i, hi⟩ := hstar_n a.succ w₀
    refine ⟨i, fun σ hvσ ↦ ?_⟩
    have ⟨hne, hch⟩ := TauCeti.PreAbstractSimplicialComplex.mem_barycentricSubdivision_iff.mp σ.2
    obtain ⟨τmax, _, hτmax⟩ := IsChain.exists_isGreatest hch σ.1.finite_toSet hne
    have hw₀_τ : w₀ ∈ τmax.1 := hτmax hvσ hw₀
    rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
    refine hi τmax hw₀_τ ⟨(iterBaryComplex K n).faceInclusion τmax
        ((iterBaryComplex K n).barycentricSubdivisionFaceMap τmax hτmax x),
      ⟨_, rfl⟩, ?_⟩
    rw [iterBaryHomeomorph_succ]
    exact congrArg (iterBaryHomeomorph K n)
      (congrFun ((iterBaryComplex K n).barycentricSubdivisionRealizationMap_comp_faceInclusion
        σ τmax hτmax) x).symm
  · intro instDec V_L L incl hincl_inj hincl_face ι_real hL_S
    let K_n := iterBaryComplex K n
    let K' := iterBaryComplex K (n + 1)
    let f_n : K_n.Realization → B := f ∘ iterBaryHomeomorph K n
    let f' : K'.Realization → B := f ∘ iterBaryHomeomorph K (n + 1)
    -- Helper: for any vertex `w` of `K_n` whose closed star meets `f_n ⁻¹' S`, the entire closed
    -- star of `w` in `K_n` transfers to `C k`.
    have hKn_star_transfer : ∀ w : iterBaryVertex K n,
        (∃ τ : Face K_n, w ∈ τ.1 ∧ ∃ z : StandardSimplex τ.1, f_n (K_n.faceInclusion τ z) ∈ S) →
        (∀ τ : Face K_n, w ∈ τ.1 →
          ∃ g : StandardSimplex τ.1 → (C k).chartSet,
            (∀ x, (C k).proj (g x) = f_n (K_n.faceInclusion τ x)) ∧
            TauCeti.IsSimplexImmersion 𝓘(ℝ, EuclideanSpace ℝ (Fin dim)) ∞ (fun x ↦ (g x).1) ∧
            ∀ x y : StandardSimplex τ.1, (∀ u ∈ τ.1, 0 < x.1 u) → (∀ u ∈ τ.1, 0 < y.1 u) →
              ∀ h : (C k).IsotropyGroup, h • g x = g x ↔ h • g y = g y) ∧
        (∀ (τ₁ τ₂ : Face K_n), w ∈ τ₁.1 → w ∈ τ₂.1 →
          ∀ (g₁ : StandardSimplex τ₁.1 → (C k).chartSet)
            (g₂ : StandardSimplex τ₂.1 → (C k).chartSet),
            (∀ x, (C k).proj (g₁ x) = f_n (K_n.faceInclusion τ₁ x)) →
            TauCeti.IsSimplexImmersion 𝓘(ℝ, EuclideanSpace ℝ (Fin dim)) ∞ (fun x ↦ (g₁ x).1) →
            (∀ x y : StandardSimplex τ₁.1, (∀ u ∈ τ₁.1, 0 < x.1 u) → (∀ u ∈ τ₁.1, 0 < y.1 u) →
              ∀ h : (C k).IsotropyGroup, h • g₁ x = g₁ x → h • g₁ y = g₁ y) →
            (∀ x, (C k).proj (g₂ x) = f_n (K_n.faceInclusion τ₂ x)) →
            TauCeti.IsSimplexImmersion 𝓘(ℝ, EuclideanSpace ℝ (Fin dim)) ∞ (fun x ↦ (g₂ x).1) →
            (∀ x y : StandardSimplex τ₂.1, (∀ u ∈ τ₂.1, 0 < x.1 u) → (∀ u ∈ τ₂.1, 0 < y.1 u) →
              ∀ h : (C k).IsotropyGroup, h • g₂ x = g₂ x → h • g₂ y = g₂ y) →
            ∀ (b x : StandardSimplex τ₁.1) (b' y : StandardSimplex τ₂.1)
              (u : EuclideanSpace ℝ (Fin dim)),
              (b : iterBaryVertex K n →₀ ℝ) = b' → g₁ b = g₂ b' →
              HasDerivWithinAt
                (Set.IccExtend zero_le_one (fun t ↦ (g₁ (StandardSimplex.lineMap b x t)).1))
                u (Set.Icc 0 1) 0 →
              HasDerivWithinAt
                (Set.IccExtend zero_le_one (fun t ↦ (g₂ (StandardSimplex.lineMap b' y t)).1))
                u (Set.Icc 0 1) 0 →
              (x : iterBaryVertex K n →₀ ℝ) = y ∧ g₁ x = g₂ y) := by
      intro w ⟨τ₀, hwτ₀, z₀, hz₀S⟩
      obtain ⟨y₀, hy₀_star⟩ := hstar_n 0 w
      have hΩ_cases := hΩ_spec y₀
      rcases hΩ_cases with hcompl | ⟨v, j, U, hΩeq, _, _, hj_lift, hj_star, htr_lift, htr_star⟩
      · exfalso
        have hmem := hy₀_star τ₀ hwτ₀ ⟨K_n.faceInclusion τ₀ z₀, ⟨z₀, rfl⟩, rfl⟩
        exact hcompl hmem hz₀S
      · -- Express `iterBaryHomeomorph K n` as an affine realization map `|K_n| → |K|`!
        have hiter_aff : ∀ m' : ℕ, ∃ (pos_m : iterBaryVertex K m' → K.Realization)
            (hpos_m : ∀ τ ∈ iterBaryComplex K m', ∃ σ ∈ K, ∀ u ∈ τ, (pos_m u).1.support ⊆ σ),
            affineRealizationMap pos_m hpos_m = iterBaryHomeomorph K m' := by
          intro m'
          induction m' with
          | zero =>
              have hpos0 : ∀ τ ∈ iterBaryComplex K 0,
                  ∃ σ ∈ K, ∀ u ∈ τ, (K.vertex u).1.support ⊆ σ := fun τ hτ ↦
                ⟨τ, hτ, fun u hu ↦ by
                  have hval : (K.vertex u).1 = Finsupp.single u (1 : ℝ) :=
                    AbstractSimplicialComplex.vertex_val K u
                  rw [hval]
                  exact Finsupp.support_single_subset.trans (Finset.singleton_subset_iff.mpr hu)⟩
              refine ⟨K.vertex, hpos0, funext fun x ↦ Subtype.ext ?_⟩
              let x0 : K.Realization := x
              have hv : (affineRealizationMap K.vertex hpos0 x).1 =
                  x0.1.sum fun u c ↦ c • (K.vertex u).1 :=
                affineRealizationMap_val K.vertex hpos0 x
              have hid : (iterBaryHomeomorph K 0 x).1 = x0.1 := rfl
              refine hv.trans (Eq.trans ?_ hid.symm)
              have hsum : (x0.1.sum fun u c ↦ c • (K.vertex u).1) =
                  x0.1.sum fun u c ↦ c • Finsupp.single u (1 : ℝ) :=
                Finsupp.sum_congr fun u _ ↦ by rw [AbstractSimplicialComplex.vertex_val K u]
              rw [hsum]
              ext u
              rw [Finsupp.sum_apply, Finsupp.sum_eq_single u (fun _ _ hne ↦ by simp [hne])
                (by simp)]
              simp
          | succ m' ih =>
              obtain ⟨pos_m, hpos_m, hEq_m⟩ := ih
              let Km := iterBaryComplex K m'
              let pos_s : iterBaryVertex K (m' + 1) → K.Realization := fun τ ↦
                iterBaryHomeomorph K m' (Km.barycentricSubdivisionRealizationMap
                  ((iterBaryComplex K (m' + 1)).vertex τ))
              have hpos_s_eq : ∀ τ : Face Km,
                  (pos_s τ).1 = (Km.faceBarycenter τ).sum
                    fun u c ↦ c • (pos_m u).1 := fun τ ↦ by
                have h1 : (pos_s τ).1 =
                    (affineRealizationMap pos_m hpos_m
                      (Km.barycentricSubdivisionRealizationMap
                        ((iterBaryComplex K (m' + 1)).vertex τ))).1 :=
                  congrArg (fun g : (iterBaryComplex K m').Realization → K.Realization ↦
                    (g (Km.barycentricSubdivisionRealizationMap
                      ((iterBaryComplex K (m' + 1)).vertex τ))).1) hEq_m.symm
                have h2 : (Km.barycentricSubdivisionRealizationMap
                    ((iterBaryComplex K (m' + 1)).vertex τ)).1 = Km.faceBarycenter τ := by
                  have hv1 := Km.barycentricSubdivisionRealizationMap_val
                    ((iterBaryComplex K (m' + 1)).vertex τ)
                  have hv2 : ((iterBaryComplex K (m' + 1)).vertex τ).1 =
                      Finsupp.single τ (1 : ℝ) :=
                    AbstractSimplicialComplex.vertex_val (iterBaryComplex K (m' + 1)) τ
                  refine hv1.trans ?_
                  rw [Km.barycentricSubdivisionLinearMap_eq_linearCombination, hv2,
                    Finsupp.linearCombination_single, one_smul]
                exact h1.trans ((affineRealizationMap_val pos_m hpos_m _).trans (by rw [h2]))
              have hpos_s : ∀ ρ ∈ iterBaryComplex K (m' + 1),
                  ∃ σ ∈ K, ∀ τ ∈ ρ, (pos_s τ).1.support ⊆ σ := fun ρ hρ ↦ by
                have ⟨hne, hch⟩ :=
                  TauCeti.PreAbstractSimplicialComplex.mem_barycentricSubdivision_iff.mp hρ
                obtain ⟨τmax, _, hτmax⟩ := IsChain.exists_isGreatest hch ρ.finite_toSet hne
                obtain ⟨σ, hσ, hτmax_σ⟩ := hpos_m τmax.1 τmax.2
                refine ⟨σ, hσ, fun τ hτ u hu ↦ ?_⟩
                let τF : Face Km := τ
                rw [hpos_s_eq τF] at hu
                have hne_u := Finsupp.mem_support_iff.mp hu
                have hex : ∃ v' ∈ (Km.faceBarycenter τF).support, u ∈ (pos_m v').1.support := by
                  by_contra hall; push Not at hall
                  apply hne_u
                  rw [Finsupp.sum_apply]
                  exact Finset.sum_eq_zero fun v' hv' ↦ by
                    dsimp only
                    rw [Finsupp.smul_apply, smul_eq_mul,
                      Finsupp.notMem_support_iff.mp (hall v' hv'), mul_zero]
                obtain ⟨v', hv', huv'⟩ := hex
                have hv'τ : v' ∈ τF.1 := by
                  have hv'F : (Km.faceBarycenter τF) v' ≠ 0 := Finsupp.mem_support_iff.mp hv'
                  rw [AbstractSimplicialComplex.faceBarycenter_apply] at hv'F
                  by_contra hn; exact hv'F (ite_eq_right hn)
                exact hτmax_σ v' (hτmax hτ hv'τ) huv'
              refine ⟨pos_s, hpos_s, funext fun x ↦ Subtype.ext ?_⟩
              have hstep : (iterBaryHomeomorph K (m' + 1) x).1 =
                  (Km.barycentricSubdivisionRealizationMap x).1.sum fun u c ↦ c • (pos_m u).1 := by
                have h0 : iterBaryHomeomorph K (m' + 1) x =
                    affineRealizationMap pos_m hpos_m (Km.barycentricSubdivisionRealizationMap x) :=
                  (iterBaryHomeomorph_succ K m' x).trans (by rw [← hEq_m])
                exact (congrArg Subtype.val h0).trans (affineRealizationMap_val pos_m hpos_m _)
              have hlin_x : (Km.barycentricSubdivisionRealizationMap x).1 =
                  x.1.sum fun τ c ↦ c • Km.faceBarycenter τ := by
                have hv1 := Km.barycentricSubdivisionRealizationMap_val x
                refine hv1.trans ?_
                rw [Km.barycentricSubdivisionLinearMap_eq_linearCombination,
                  Finsupp.linearCombination_apply]
                rfl
              rw [affineRealizationMap_val, hstep, hlin_x]
              have hlin : ∀ μ : iterBaryVertex K m' →₀ ℝ,
                  μ.sum (fun u c ↦ c • (pos_m u).1) =
                    Finsupp.linearCombination ℝ (fun u ↦ (pos_m u).1) μ :=
                fun _ ↦ (Finsupp.linearCombination_apply ℝ _).symm
              rw [hlin, map_finsuppSum]
              refine Finsupp.sum_congr fun τ _ ↦ ?_
              rw [map_smul, ← hlin, ← hpos_s_eq τ]
        obtain ⟨pos_n, hpos_n, hEq_n⟩ := hiter_aff n
        have hinj_n : Function.Injective (affineRealizationMap pos_n hpos_n) := by
          rw [hEq_n]; exact (iterBaryHomeomorph K n).injective
        -- Every face `τ` containing `w` maps into `O_v v` and into `f ⁻¹' U`.
        have hτ_v : ∀ τ : Face K_n, w ∈ τ.1 → v ∈ (affineSupportFace pos_n hpos_n τ).1 := by
          intro τ hwτ
          have hmem : iterBaryHomeomorph K n (K_n.vertex w) ∈ Ω y₀ :=
            hy₀_star τ hwτ ⟨K_n.vertex w, ⟨stdSimplexVertex τ.1 ⟨w, hwτ⟩,
              faceInclusion_stdSimplexVertex _ _ _⟩, rfl⟩
          rw [hΩeq] at hmem
          have hpos_w : 0 < (pos_n w).1 v := by
            have h1 : pos_n w = iterBaryHomeomorph K n (K_n.vertex w) := by
              rw [← hEq_n, affineRealizationMap_vertex]
            rw [h1]; exact hmem.2
          exact Finset.mem_biUnion.mpr ⟨w, hwτ, Finsupp.mem_support_iff.mpr hpos_w.ne'⟩
        have hτ_U : ∀ τ : Face K_n, w ∈ τ.1 → f_n '' Set.range (K_n.faceInclusion τ) ⊆ U := by
          intro τ hwτ
          rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
          have hmem : iterBaryHomeomorph K n (K_n.faceInclusion τ x) ∈ Ω y₀ :=
            hy₀_star τ hwτ ⟨_, ⟨x, rfl⟩, rfl⟩
          rw [hΩeq] at hmem
          exact hmem.1
        have hτ_j_lift : ∀ τ : Face K_n, w ∈ τ.1 →
            ∃ g : StandardSimplex τ.1 → (C j).chartSet,
              (∀ x, (C j).proj (g x) = f_n (K_n.faceInclusion τ x)) ∧
              TauCeti.IsSimplexImmersion 𝓘(ℝ, EuclideanSpace ℝ (Fin dim)) ∞ (fun x ↦ (g x).1) ∧
              ∀ x y : StandardSimplex τ.1, (∀ u ∈ τ.1, 0 < x.1 u) → (∀ u ∈ τ.1, 0 < y.1 u) →
                ∀ h : (C j).IsotropyGroup, h • g x = g x → h • g y = g y := by
          intro τ hwτ
          let σ₀ := affineSupportFace pos_n hpos_n τ
          have hfn : f_n = f ∘ affineRealizationMap pos_n hpos_n := by rw [hEq_n]
          rw [hfn]
          exact exists_stratifiedLift_comp_affineRealizationMap pos_n hpos_n hinj_n τ
            ⟨σ₀, fun u hu ↦ Finset.subset_biUnion_of_mem (fun u ↦ (pos_n u).1.support) hu,
              fun u hu ↦ Finset.mem_biUnion.mp hu, hj_lift σ₀ (hτ_v τ hwτ)⟩
        refine ⟨fun τ hwτ ↦ htr_lift K_n f_n τ (hτ_U τ hwτ) (hτ_j_lift τ hwτ),
          fun τ₁ τ₂ hw₁ hw₂ ↦ htr_star K_n f_n τ₁ τ₂ (hτ_U τ₁ hw₁) (hτ_U τ₂ hw₂) ?_⟩
        intro g₁ g₂ hg₁p hg₁i _ hg₂p hg₂i _ b x b' y u hbb' hgb hdu₁ hdu₂
        let σ₁ := affineSupportFace pos_n hpos_n τ₁
        let σ₂ := affineSupportFace pos_n hpos_n τ₂
        have hfn : f_n = f ∘ affineRealizationMap pos_n hpos_n := by rw [hEq_n]
        rw [hfn] at hg₁p hg₂p
        exact starDeriv_comp_affineRealizationMap (ρ j) (hρ j) pos_n hpos_n hinj_n
          (fun u hu ↦ Finset.subset_biUnion_of_mem (fun u ↦ (pos_n u).1.support) hu)
          (fun u hu ↦ Finset.subset_biUnion_of_mem (fun u ↦ (pos_n u).1.support) hu)
          (fun u hu ↦ Finset.mem_biUnion.mp hu) (fun u hu ↦ Finset.mem_biUnion.mp hu)
          (hj_lift σ₁ (hτ_v τ₁ hw₁)) (hj_lift σ₂ (hτ_v τ₂ hw₂))
          (hj_star σ₁ σ₂ (hτ_v τ₁ hw₁) (hτ_v τ₂ hw₂))
          hg₁p hg₁i hg₂p hg₂i hbb' hgb hdu₁ hdu₂
    -- Now transfer from `K_n` to `L ⊆ sd(K_n) = K'`, getting both `HasStarImmersionLifts` and
    -- `HasTopVertexIsotropy`.
    -- Every simplex `σ : Face L` maps via `incl` to a chain `σ.1.image incl ∈ sd(K_n)`.
    have hface_top : ∀ σ : Face L,
        ∃ (v_top : σ.1), ∀ u ∈ σ.1, (incl u).1 ⊆ (incl v_top.1).1 := by
      intro σ
      have ⟨hne, hch⟩ :=
        TauCeti.PreAbstractSimplicialComplex.mem_barycentricSubdivision_iff.mp
          (hincl_face σ.1 σ.2)
      obtain ⟨τmax, hτmem, hτmax⟩ := IsChain.exists_isGreatest hch (Finset.finite_toSet _) hne
      obtain ⟨u_top, hu_top, hu_eq⟩ := (@Finset.mem_image _ _ instDec _ _ _).mp hτmem
      refine ⟨⟨u_top, hu_top⟩, fun u hu ↦ ?_⟩
      rw [hu_eq]
      exact hτmax ((@Finset.mem_image _ _ instDec _ _ _).mpr ⟨u, hu, rfl⟩)
    -- Express `K_n.barycentricSubdivisionRealizationMap ∘ ι_real : |L| → |K_n|` as an affine map!
    let inclF : V_L → Face K_n := incl
    let posL : V_L → K_n.Realization := fun v ↦
      K_n.barycentricSubdivisionRealizationMap (K'.vertex (incl v))
    have hposL_val : ∀ v : V_L, (posL v).1 = K_n.faceBarycenter (inclF v) := fun v ↦ by
      have hv1 := K_n.barycentricSubdivisionRealizationMap_val (K'.vertex (incl v))
      have hv2 : (K'.vertex (incl v)).1 = Finsupp.single (inclF v) (1 : ℝ) :=
        AbstractSimplicialComplex.vertex_val K' (incl v)
      refine hv1.trans ?_
      rw [K_n.barycentricSubdivisionLinearMap_eq_linearCombination, hv2,
        Finsupp.linearCombination_single, one_smul]
    have hposL_supp : ∀ v : V_L, (posL v).1.support = (incl v).1 := fun v ↦ by
      ext w
      rw [Finsupp.mem_support_iff, hposL_val v, AbstractSimplicialComplex.faceBarycenter_apply]
      by_cases hw : w ∈ (inclF v).1
      · rw [ite_eq_left hw]
        exact iff_of_true (inv_ne_zero (Nat.cast_ne_zero.mpr
          (K_n.isRelLowerSet_faces.prop_of_mem (inclF v).2).card_pos.ne')) hw
      · rw [ite_eq_right hw]; exact iff_of_false (not_not.mpr rfl) hw
    have hposL : ∀ σ ∈ L, ∃ τ ∈ K_n, ∀ v ∈ σ, (posL v).1.support ⊆ τ := fun σ hσ ↦ by
      obtain ⟨v_top, hmax⟩ := hface_top ⟨σ, hσ⟩
      exact ⟨(incl v_top.1).1, (incl v_top.1).2, fun v hv ↦ by
        rw [hposL_supp v]; exact hmax v hv⟩
    have hposL_eq : affineRealizationMap posL hposL =
        K_n.barycentricSubdivisionRealizationMap ∘ ι_real := by
      funext x; apply Subtype.ext
      have h1 : (affineRealizationMap posL hposL x).1 = x.1.sum fun v c ↦ c • (posL v).1 :=
        affineRealizationMap_val posL hposL x
      have h2 : ((K_n.barycentricSubdivisionRealizationMap ∘ ι_real) x).1 =
          Finsupp.linearCombination ℝ K_n.faceBarycenter (Finsupp.mapDomain inclF x.1) := by
        have hv1 := K_n.barycentricSubdivisionRealizationMap_val (ι_real x)
        have hv2 : (ι_real x).1 = Finsupp.mapDomain inclF x.1 :=
          PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val _ x
        refine hv1.trans ?_
        rw [K_n.barycentricSubdivisionLinearMap_eq_linearCombination, hv2]
      refine h1.trans (Eq.trans ?_ h2.symm)
      rw [Finsupp.linearCombination_mapDomain, Finsupp.linearCombination_apply]
      exact Finsupp.sum_congr fun v _ ↦ by rw [hposL_val v]; rfl
    have hinjL : Function.Injective (affineRealizationMap posL hposL) := by
      rw [hposL_eq]
      refine K_n.barycentricSubdivisionRealizationMap_injective.comp fun x y hxy ↦ Subtype.ext ?_
      have h1 := congrArg Subtype.val hxy
      rw [PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val,
        PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val] at h1
      exact Finsupp.mapDomain_injective hincl_inj h1
    have hf'_comp : f' ∘ ι_real = f_n ∘ affineRealizationMap posL hposL := by
      funext x
      change f (iterBaryHomeomorph K (n + 1) (ι_real x)) =
        f (iterBaryHomeomorph K n (affineRealizationMap posL hposL x))
      rw [hposL_eq, iterBaryHomeomorph_succ]; rfl
    -- Every face `σ : Face L` has its top face `incl v_top` meeting `S`.
    have htop_meets_S : ∀ σ : Face L, ∀ (v_top : σ.1),
        (∀ u ∈ σ.1, (incl u).1 ⊆ (incl v_top.1).1) →
        ∃ z : StandardSimplex (incl v_top.1).1,
          f_n (K_n.faceInclusion (incl v_top.1) z) ∈ S := fun σ v_top hmax ↦ by
      have hmemS : (f' ∘ ι_real) (L.faceInclusion σ (stdSimplexVertex σ.1 v_top)) ∈ S :=
        hL_S σ ⟨_, ⟨_, ⟨stdSimplexVertex σ.1 v_top, rfl⟩, rfl⟩, rfl⟩
      rw [hf'_comp] at hmemS
      have hρσ : ∀ u ∈ σ.1, (posL u).1.support ⊆ (incl v_top.1).1 := fun u hu ↦ by
        rw [hposL_supp u]; exact hmax u hu
      refine ⟨affineFaceSimplexMap posL (incl v_top.1).1 hρσ (stdSimplexVertex σ.1 v_top), ?_⟩
      rw [faceInclusion_affineFaceSimplexMap posL hposL σ (incl v_top.1) hρσ]
      exact hmemS
    -- Assemble `HasStarImmersionLifts` and `HasTopVertexIsotropy`.
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro σ
      obtain ⟨v_top, hmax⟩ := hface_top σ
      obtain ⟨w₀, hw₀⟩ := K_n.isRelLowerSet_faces.prop_of_mem (incl v_top.1).2
      obtain ⟨zS, hzS⟩ := htop_meets_S σ v_top hmax
      obtain ⟨h_lift, -⟩ := hKn_star_transfer w₀ ⟨incl v_top.1, hw₀, zS, hzS⟩
      obtain ⟨g, hg_proj, hg_imm, hg_stab⟩ := h_lift (incl v_top.1) hw₀
      rw [hf'_comp]
      obtain ⟨g', hp', hi', hs'⟩ :=
        exists_stratifiedLift_comp_affineRealizationMap posL hposL hinjL σ
          ⟨incl v_top.1, fun u hu ↦ by rw [hposL_supp u]; exact hmax u hu,
            fun w hw ↦ ⟨v_top.1, v_top.2, by rwa [hposL_supp]⟩,
            g, hg_proj, hg_imm, fun x y hx hy h ↦ (hg_stab x y hx hy h).1⟩
      exact ⟨g', hp', hi', fun a c ha hc h' ↦ ⟨hs' a c ha hc h', hs' c a hc ha h'⟩⟩
    · intro σ₁ σ₂ g₁ g₂ hg₁p hg₁i _ hg₂p hg₂i _ b x b' y u hbb' hgb hdu₁ hdu₂
      obtain ⟨v_top₁, hmax₁⟩ := hface_top σ₁
      obtain ⟨v_top₂, hmax₂⟩ := hface_top σ₂
      -- Pick a vertex `u₀ ∈ b.1.support ⊆ σ₁ ∩ σ₂`, then a vertex `w₀ ∈ (incl u₀).1`.
      have hb_ne : b.1.support.Nonempty := by
        by_contra h
        rw [Finset.not_nonempty_iff_eq_empty, Finsupp.support_eq_empty] at h
        have h1 := StandardSimplex.sum_eq_one b
        rw [h, Finsupp.sum_zero_index] at h1
        exact zero_ne_one h1
      obtain ⟨u₀, hu₀⟩ := hb_ne
      have hu₀₁ : u₀ ∈ σ₁.1 := StandardSimplex.support_subset b hu₀
      have hu₀₂ : u₀ ∈ σ₂.1 := StandardSimplex.support_subset b' (hbb' ▸ hu₀)
      obtain ⟨w₀, hw₀⟩ := K_n.isRelLowerSet_faces.prop_of_mem (incl u₀).2
      have hw₀₁ : w₀ ∈ (incl v_top₁.1).1 := hmax₁ u₀ hu₀₁ hw₀
      have hw₀₂ : w₀ ∈ (incl v_top₂.1).1 := hmax₂ u₀ hu₀₂ hw₀
      obtain ⟨zS, hzS⟩ := htop_meets_S σ₁ v_top₁ hmax₁
      obtain ⟨h_lift, h_star⟩ := hKn_star_transfer w₀ ⟨incl v_top₁.1, hw₀₁, zS, hzS⟩
      obtain ⟨g₁M, hg₁Mp, hg₁Mi, hg₁Ms⟩ := h_lift (incl v_top₁.1) hw₀₁
      obtain ⟨g₂M, hg₂Mp, hg₂Mi, hg₂Ms⟩ := h_lift (incl v_top₂.1) hw₀₂
      rw [hf'_comp] at hg₁p hg₂p
      exact starDeriv_comp_affineRealizationMap (ρ k) (hρ k) posL hposL hinjL
        (fun v hv ↦ by rw [hposL_supp v]; exact hmax₁ v hv)
        (fun v hv ↦ by rw [hposL_supp v]; exact hmax₂ v hv)
        (fun w hw ↦ ⟨v_top₁.1, v_top₁.2, by rwa [hposL_supp]⟩)
        (fun w hw ↦ ⟨v_top₂.1, v_top₂.2, by rwa [hposL_supp]⟩)
        ⟨g₁M, hg₁Mp, hg₁Mi, fun a c ha hc h ↦ (hg₁Ms a c ha hc h).1⟩
        ⟨g₂M, hg₂Mp, hg₂Mi, fun a c ha hc h ↦ (hg₂Ms a c ha hc h).1⟩
        (h_star (incl v_top₁.1) (incl v_top₂.1) hw₀₁ hw₀₂)
        hg₁p hg₁i hg₂p hg₂i hbb' hgb hdu₁ hdu₂
    · -- `HasTopVertexIsotropy`: top vertex is `v_top` from `hface_top σ`!
      intro σ
      obtain ⟨v_top, hmax⟩ := hface_top σ
      obtain ⟨w₀, hw₀⟩ := K_n.isRelLowerSet_faces.prop_of_mem (incl v_top.1).2
      obtain ⟨zS, hzS⟩ := htop_meets_S σ v_top hmax
      obtain ⟨h_lift, -⟩ := hKn_star_transfer w₀ ⟨incl v_top.1, hw₀, zS, hzS⟩
      obtain ⟨gM, hgMp, hgMi, hgMs⟩ := h_lift (incl v_top.1) hw₀
      refine ⟨v_top, fun g hg_cont hg_proj x hx h ↦ ?_⟩
      have hρσ : ∀ u ∈ σ.1, (posL u).1.support ⊆ (incl v_top.1).1 := fun u hu ↦ by
        rw [hposL_supp u]; exact hmax u hu
      let φ := affineFaceSimplexMap posL (incl v_top.1).1 hρσ
      have hφ_pos : ∀ z : StandardSimplex σ.1, 0 < z.1 v_top.1 →
          ∀ w ∈ (incl v_top.1).1, 0 < (φ z).1 w := fun z hz w hw ↦ by
        rw [affineFaceSimplexMap_apply]
        refine Finset.sum_pos'
          (fun u _ ↦ mul_nonneg (StandardSimplex.nonneg z u) (Realization.nonneg K_n (posL u) w))
          ⟨v_top.1, v_top.2, mul_pos hz (Realization.pos_of_mem_support K_n (posL v_top.1)
            (by rwa [hposL_supp]))⟩
      have hgMφ_proj : ∀ z, (C k).proj (gM (φ z)) = (f' ∘ ι_real) (L.faceInclusion σ z) :=
        fun z ↦ by
          rw [hf'_comp, Function.comp_apply,
            ← faceInclusion_affineFaceSimplexMap posL hposL σ (incl v_top.1) hρσ z]
          exact hgMp (φ z)
      have hgMφ_cont : Continuous (gM ∘ φ) :=
        (continuous_induced_rng.mpr hgMi.continuous).comp (by
          refine continuous_induced_rng.mpr (continuous_pi fun w ↦ ?_)
          simp only [Function.comp_apply, φ, affineFaceSimplexMap_apply]
          refine continuous_finsetSum _ fun u _ ↦
            ((continuous_apply u).comp (continuous_induced_dom :
              Continuous fun z : StandardSimplex σ.1 ↦ (z.1 : V_L → ℝ))).mul continuous_const)
      obtain ⟨k₀, hk₀⟩ := exists_smul_eq_lift (ρ k) (hρ k) hgMφ_cont hg_cont hgMφ_proj hg_proj
        (fun a c ha hc g₀ ↦ hgMs (φ a) (φ c) (hφ_pos a (ha v_top.1 v_top.2))
          (hφ_pos c (hc v_top.1 v_top.2)) g₀)
      have hconj : ∀ z : StandardSimplex σ.1,
          h • g z = g z ↔ (k₀⁻¹ * h * k₀) • gM (φ z) = gM (φ z) := fun z ↦ by
        rw [hk₀]
        change h • (k₀ • gM (φ z)) = k₀ • gM (φ z) ↔ _
        constructor
        · intro hfix
          calc
            (k₀⁻¹ * h * k₀) • gM (φ z) = k₀⁻¹ • (h • (k₀ • gM (φ z))) := by
              rw [mul_smul, mul_smul]
            _ = k₀⁻¹ • (k₀ • gM (φ z)) := by rw [hfix]
            _ = gM (φ z) := inv_smul_smul k₀ _
        · intro hfix
          calc
            h • (k₀ • gM (φ z)) = k₀ • ((k₀⁻¹ * h * k₀) • gM (φ z)) := by
              rw [mul_smul, mul_smul, smul_inv_smul]
            _ = k₀ • gM (φ z) := by rw [hfix]
      rw [hconj x, hconj (stdSimplexVertex σ.1 v_top)]
      exact hgMs (φ x) (φ (stdSimplexVertex σ.1 v_top))
        (hφ_pos x (hx v_top.1 v_top.2))
        (hφ_pos (stdSimplexVertex σ.1 v_top) (by simp)) (k₀⁻¹ * h * k₀)

end StarMeshTransfer

end PaperLib.Geometry.Orbifold
