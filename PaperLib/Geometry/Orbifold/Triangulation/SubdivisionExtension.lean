module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.Compactness.Compact
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Finite
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Map
public import TauCeti.Geometry.Manifold.SmoothTriangulation.StarImmersion

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Order.Chain

/-!
# Affine Realization Maps, Subdivision Extension, and Simplicial Gluing

This module provides four self-contained combinatorial and topological building blocks for
simplicial triangulations:

1. **Affine extension and `IsStarImmersion` pullback**: given vertex positions `pos : κ → |M|`
   mapping each face of `K'` into a single closed simplex of `M`, extend affinely to a continuous
   map `|K'| → |M|`, bound face cardinalities when injective, and pull back
   `TauCeti.IsStarImmersion` along any injective affine realization map.
2. **Subdivision Extension Lemma** (Munkres Lemma 7.8 / Rourke--Sanderson Lemma 2.9): given a
   subdivision `A'` of a subcomplex `Afaces ⊆ M.faces`, extend `A'` to a triangulation
   `subdivExtComplex` of all of `M` by coning each simplex `σ ∈ M.faces \ Afaces` from its
   barycenter in increasing dimension order, preserving the dimension bound and keeping `A'` as a
   full subcomplex.
3. **Simplicial Gluing along a Common Full Subcomplex**: given two finite simplicial complexes
   `K₁`, `K₂` sharing an isomorphic full subcomplex via injections `j₁ : A → V₁`, `j₂ : A → V₂`,
   construct the glued complex `gluedComplex`, continuous closed embeddings of `|K₁|` and `|K₂|`,
   pasted continuous maps `gluedMap` (with an injectivity criterion), and a star-disjointness lemma.
4. **Universe relabeling**: relabel any finite triangulation into `ULift.{u} (Fin (Fintype.card V))`
   so that its vertex type lives in the same universe as the target space.

## Main definitions

* `PaperLib.Geometry.Orbifold.affineRealizationMap`: affine map `|K'| → |M|` from vertex positions.
* `PaperLib.Geometry.Orbifold.SubdivExtVertex`, `PaperLib.Geometry.Orbifold.subdivExtComplex`,
  `PaperLib.Geometry.Orbifold.subdivExtPos`, `PaperLib.Geometry.Orbifold.subdivExtHomeomorph`:
  the subdivision-extension complex and its homeomorphism onto `|M|`.
* `PaperLib.Geometry.Orbifold.GluedVertex`, `PaperLib.Geometry.Orbifold.glueInl`,
  `PaperLib.Geometry.Orbifold.glueInr`, `PaperLib.Geometry.Orbifold.gluedComplex`,
  `PaperLib.Geometry.Orbifold.glueMapLeft`, `PaperLib.Geometry.Orbifold.glueMapRight`,
  `PaperLib.Geometry.Orbifold.gluedMap`: simplicial gluing along a common full subcomplex.

## Main results

* `PaperLib.Geometry.Orbifold.affineRealizationMap_continuous`,
  `PaperLib.Geometry.Orbifold.affineRealizationMap_vertex`,
  `PaperLib.Geometry.Orbifold.affineRealizationMap_card_le`,
  `PaperLib.Geometry.Orbifold.isStarImmersion_comp_affineRealizationMap`.
* `PaperLib.Geometry.Orbifold.subdivExtComplex_card_le`,
  `PaperLib.Geometry.Orbifold.subdivExtComplex_inl_mem_iff`,
  `PaperLib.Geometry.Orbifold.subdivExtHomeomorph_inl`.
* `PaperLib.Geometry.Orbifold.gluedComplex_card_le`,
  `PaperLib.Geometry.Orbifold.gluedMap_continuous`,
  `PaperLib.Geometry.Orbifold.gluedMap_injective`,
  `PaperLib.Geometry.Orbifold.gluedComplex_star_disjoint`.
* `PaperLib.Geometry.Orbifold.relabel_triangulation_ulift`.

## References

* J. Munkres, *Elementary Differential Topology*, Annals of Math. Studies 54 (1966), Lemma 7.8.
* C. P. Rourke and B. J. Sanderson, *Introduction to Piecewise-Linear Topology*, Springer (1972),
  Lemma 2.9.
-/

public section

noncomputable section

open Set Function AbstractSimplicialComplex TauCeti TauCeti.SetLike
open scoped Manifold ContDiff

namespace PaperLib.Geometry.Orbifold

private theorem mem_realization_of_barycentric {α : Type*} {L : AbstractSimplicialComplex α}
    {σ : Finset α} (hσ : σ ∈ L) {x : α →₀ ℝ}
    (hnn : ∀ v, 0 ≤ x v) (hsum : x.sum (fun _ r => r) = 1) (hsupp : x.support ⊆ σ) :
    x ∈ (standardGeometricComplex L).space := by
  classical
  rw [mem_realization_iff]
  refine ⟨σ, hσ, ?_⟩
  convert (mem_standardSimplex_iff (σ := σ) (x := x)).mpr ⟨hnn, hsum, hsupp⟩ using 2
  exact Finset.coe_image

/-! ### Section 1: Affine extension and `IsStarImmersion` pullback -/

section AffineExtension

variable {ι κ : Type*} {M : AbstractSimplicialComplex ι} {K' : AbstractSimplicialComplex κ}

private theorem affineLinearCombination_mem_closedSimplex
    (pos : κ → M.Realization) {ρ : Finset κ} {σ : Finset ι}
    (hρσ : ∀ v ∈ ρ, (pos v).1.support ⊆ σ) (x : StandardSimplex ρ) :
    (x.1.sum fun v c => c • (pos v).1) ∈
      convexHull ℝ ((fun w => Finsupp.single w (1 : ℝ)) '' (σ : Set ι)) := by
  classical
  rw [Finsupp.sum]
  refine (convex_convexHull ℝ _).sum_mem (fun v _ => StandardSimplex.nonneg x v)
    (StandardSimplex.sum_eq_one x) fun v hv => mem_standardSimplex_iff.mpr
      ⟨Realization.nonneg M (pos v), Realization.sum_eq_one M (pos v),
        hρσ v (StandardSimplex.support_subset x hv)⟩

private def affineFaceMap (pos : κ → M.Realization) {ρ : Finset κ} (σ : Finset ι)
    (hρσ : ∀ v ∈ ρ, (pos v).1.support ⊆ σ) (x : StandardSimplex ρ) : StandardSimplex σ :=
  ⟨x.1.sum fun v c => c • (pos v).1, by
    classical
    convert affineLinearCombination_mem_closedSimplex pos hρσ x using 2; exact Finset.coe_image⟩

private theorem affineFaceMap_apply (pos : κ → M.Realization) {ρ : Finset κ} (σ : Finset ι)
    (hρσ : ∀ v ∈ ρ, (pos v).1.support ⊆ σ) (x : StandardSimplex ρ) (w : ι) :
    (affineFaceMap pos σ hρσ x : ι →₀ ℝ) w = ∑ v ∈ ρ, x.1 v * (pos v).1 w := by
  change (x.1.sum fun v c => c • (pos v).1) w = _
  rw [Finsupp.sum_of_support_subset x.1 (StandardSimplex.support_subset x)
      (fun v c => c • (pos v).1) (fun _ _ => zero_smul ℝ _), Finset.sum_apply']
  simp only [Finsupp.smul_apply, smul_eq_mul]

private theorem continuous_affineFaceMap (pos : κ → M.Realization) {ρ : Finset κ} (σ : Finset ι)
    (hρσ : ∀ v ∈ ρ, (pos v).1.support ⊆ σ) : Continuous (affineFaceMap pos σ hρσ) := by
  refine continuous_induced_rng.mpr (continuous_pi fun w => ?_)
  simp only [Function.comp_apply, affineFaceMap_apply]
  refine continuous_finsetSum _ fun v _ =>
    ((continuous_apply v).comp (continuous_induced_dom :
      Continuous fun x : StandardSimplex ρ => (x.1 : κ → ℝ))).mul continuous_const

/-- The affine map `|K'| → |M|` determined by sending each vertex `v : κ` to `pos v : |M|`,
provided every face of `K'` maps into a single closed simplex of `M`. -/
def affineRealizationMap (pos : κ → M.Realization)
    (hpos : ∀ ρ ∈ K', ∃ σ ∈ M, ∀ v ∈ ρ, (pos v).1.support ⊆ σ) :
    K'.Realization → M.Realization :=
  fun x => ⟨x.1.sum fun v c => c • (pos v).1, by
    classical
    obtain ⟨σ, hσ, hρσ⟩ := hpos x.1.support (support_mem K' x)
    refine mem_realization_iff.mpr ⟨σ, hσ, ?_⟩
    let x' : StandardSimplex x.1.support :=
      ⟨x.1, by simpa only [carrier_val] using mem_convexHull_carrier K' x⟩
    convert affineLinearCombination_mem_closedSimplex pos hρσ x' using 2; exact Finset.coe_image⟩

/-- The underlying finitely supported vector of `affineRealizationMap`. -/
@[simp]
theorem affineRealizationMap_val (pos : κ → M.Realization)
    (hpos : ∀ ρ ∈ K', ∃ σ ∈ M, ∀ v ∈ ρ, (pos v).1.support ⊆ σ) (x : K'.Realization) :
    (affineRealizationMap pos hpos x : ι →₀ ℝ) = x.1.sum fun v c => c • (pos v).1 := by rfl

/-- An affine realization map is continuous for the weak topologies on both realizations. -/
theorem affineRealizationMap_continuous (pos : κ → M.Realization)
    (hpos : ∀ ρ ∈ K', ∃ σ ∈ M, ∀ v ∈ ρ, (pos v).1.support ⊆ σ) :
    Continuous (affineRealizationMap pos hpos) := by
  refine continuous_iff_faceInclusion.mpr fun ρ => ?_
  obtain ⟨σ, hσ, hρσ⟩ := hpos ρ.1 ρ.2
  have hfactor : affineRealizationMap pos hpos ∘ faceInclusion K' ρ =
      faceInclusion M ⟨σ, hσ⟩ ∘ affineFaceMap pos σ hρσ := funext fun x =>
    Subtype.ext (by
      simp only [Function.comp_apply, affineRealizationMap_val, faceInclusion_val]; rfl)
  rw [hfactor]
  exact (continuous_faceInclusion M ⟨σ, hσ⟩).comp (continuous_affineFaceMap pos σ hρσ)

/-- An affine realization map sends each vertex `v` to `pos v`. -/
@[simp]
theorem affineRealizationMap_vertex (pos : κ → M.Realization)
    (hpos : ∀ ρ ∈ K', ∃ σ ∈ M, ∀ v ∈ ρ, (pos v).1.support ⊆ σ) (v : κ) :
    affineRealizationMap pos hpos (K'.vertex v) = pos v := by
  apply Subtype.ext
  rw [affineRealizationMap_val, vertex_val, Finsupp.sum_single_index (zero_smul ℝ (pos v).1),
    one_smul]

private def affineCoordLinearMap (pos : κ → M.Realization) (ρ : Finset κ) (σ : Finset ι) :
    (ρ → ℝ) →ₗ[ℝ] (σ → ℝ) where
  toFun c w := ∑ v : ρ, c v * (pos v.1).1 w.1
  map_add' _ _ := funext fun _ => by simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' _ _ := funext fun _ => by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, Finset.mul_sum]

private theorem sum_affineCoordLinearMap (pos : κ → M.Realization) {ρ : Finset κ} {σ : Finset ι}
    (hρσ : ∀ v ∈ ρ, (pos v).1.support ⊆ σ) (c : ρ → ℝ) :
    ∑ w : σ, affineCoordLinearMap pos ρ σ c w = ∑ v : ρ, c v := by
  change ∑ w : σ, ∑ v : ρ, c v * (pos v.1).1 w.1 = ∑ v : ρ, c v
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← Finset.mul_sum]
  have hsum : ∑ w : σ, (pos v.1).1 w.1 = 1 := by
    rw [Finset.sum_coe_sort σ (fun w => (pos v.1).1 w),
      ← Finsupp.sum_of_support_subset (pos v.1).1 (hρσ v.1 v.2) (fun _ r => r) (fun _ _ => rfl)]
    exact Realization.sum_eq_one M (pos v.1)
  rw [hsum, mul_one]

private theorem affineCoordLinearMap_injective (pos : κ → M.Realization)
    (hpos : ∀ ρ ∈ K', ∃ σ ∈ M, ∀ v ∈ ρ, (pos v).1.support ⊆ σ)
    (hinj : Function.Injective (affineRealizationMap pos hpos))
    {ρ : Finset κ} (hρ : ρ ∈ K') {σ : Finset ι} (hρσ : ∀ v ∈ ρ, (pos v).1.support ⊆ σ) :
    Function.Injective (affineCoordLinearMap pos ρ σ) := by
  classical
  rw [injective_iff_map_eq_zero]
  intro c hc
  have hsum0 : ∑ v : ρ, c v = 0 := by rw [← sum_affineCoordLinearMap pos hρσ c, hc]; simp
  have hcard_pos : (0 : ℝ) < (ρ.card : ℝ) :=
    Nat.cast_pos.mpr (K'.isRelLowerSet_faces.prop_of_mem hρ).card_pos
  let B : ℝ := 1 + ∑ v : ρ, |c v|
  have hBpos : 0 < B := by positivity
  let ε : ℝ := (ρ.card : ℝ)⁻¹ / B
  have hεpos : 0 < ε := div_pos (inv_pos.mpr hcard_pos) hBpos
  let mkPt : (ρ → ℝ) → (κ →₀ ℝ) := fun d =>
    Finsupp.onFinset ρ (fun v => if h : v ∈ ρ then (ρ.card : ℝ)⁻¹ + d ⟨v, h⟩ else 0)
      (fun v hv => by by_contra h; exact hv (by simp [h]))
  have hmk_mem : ∀ d : ρ → ℝ, (∀ v, -(ρ.card : ℝ)⁻¹ ≤ d v) → ∑ v, d v = 0 →
      mkPt d ∈ (standardGeometricComplex K').space := fun d hd hds => by
    refine mem_realization_of_barycentric hρ (fun v => ?_) ?_ Finsupp.support_onFinset_subset
    · simp only [mkPt, Finsupp.onFinset_apply]
      split_ifs with hv
      · linarith [hd ⟨v, hv⟩]
      · exact le_rfl
    · rw [Finsupp.sum_of_support_subset (mkPt d) Finsupp.support_onFinset_subset _ (fun _ _ => rfl)]
      have hrew : ∑ v ∈ ρ, mkPt d v = ∑ v : ρ, ((ρ.card : ℝ)⁻¹ + d v) := by
        rw [← Finset.sum_coe_sort ρ]; exact Finset.sum_congr rfl fun v _ => by simp [mkPt, v.2]
      rw [hrew, Finset.sum_add_distrib, hds, add_zero, Finset.sum_const, Finset.card_univ,
        Fintype.card_coe, nsmul_eq_mul, mul_inv_cancel₀ hcard_pos.ne']
  let p₁ : K'.Realization := ⟨mkPt (fun v => ε * c v), hmk_mem _ (fun v => by
    have hle : |c v| ≤ B := by
      dsimp only [B]
      linarith [Finset.single_le_sum (f := fun u : ρ => |c u|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ v)]
    have h1 : ε * |c v| ≤ (ρ.card : ℝ)⁻¹ :=
      (mul_le_mul_of_nonneg_left hle hεpos.le).trans_eq (div_mul_cancel₀ _ hBpos.ne')
    have h2 : -(ε * |c v|) ≤ ε * c v := by
      rw [← mul_neg]; exact mul_le_mul_of_nonneg_left (neg_abs_le (c v)) hεpos.le
    exact (neg_le_neg h1).trans h2) (by rw [← Finset.mul_sum, hsum0, mul_zero])⟩
  let p₂ : K'.Realization := ⟨mkPt 0, hmk_mem 0 (fun _ => by simp) (by simp)⟩
  have hmk_supp : ∀ d, (mkPt d).support ⊆ ρ := fun _ => Finsupp.support_onFinset_subset
  have hmap_eq : affineRealizationMap pos hpos p₁ = affineRealizationMap pos hpos p₂ := by
    apply Subtype.ext; ext w
    rw [affineRealizationMap_val, affineRealizationMap_val,
      Finsupp.sum_of_support_subset p₁.1 (hmk_supp (fun v => ε * c v)) (fun v c => c • (pos v).1)
        (fun _ _ => zero_smul ℝ _),
      Finsupp.sum_of_support_subset p₂.1 (hmk_supp 0) (fun v c => c • (pos v).1)
        (fun _ _ => zero_smul ℝ _),
      Finset.sum_apply', Finset.sum_apply']
    simp only [Finsupp.smul_apply, smul_eq_mul]
    by_cases hw : w ∈ σ
    · have hsub : (∑ v ∈ ρ, p₁.1 v * (pos v).1 w) - (∑ v ∈ ρ, p₂.1 v * (pos v).1 w) =
          ε * affineCoordLinearMap pos ρ σ c ⟨w, hw⟩ := by
        rw [← Finset.sum_sub_distrib, ← Finset.sum_coe_sort ρ]
        change _ = ε * ∑ v : ρ, c v * (pos v.1).1 w
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => ?_
        simp only [p₁, p₂, mkPt, Finsupp.onFinset_apply, v.2, ↓reduceDIte, Pi.zero_apply, add_zero]
        ring
      have hcw : affineCoordLinearMap pos ρ σ c ⟨w, hw⟩ = 0 := congrFun hc ⟨w, hw⟩
      rw [hcw, mul_zero] at hsub; linarith
    · exact Finset.sum_congr rfl fun v hv => by
        have h0 : (pos v).1 w = 0 := Finsupp.notMem_support_iff.mp fun h => hw (hρσ v hv h)
        rw [h0, mul_zero, mul_zero]
  funext v
  have hv := congrArg (fun p : K'.Realization => p.1 v.1) (hinj hmap_eq)
  simp only [p₁, p₂, mkPt, Finsupp.onFinset_apply, v.2, ↓reduceDIte, Pi.zero_apply, add_zero] at hv
  exact (mul_eq_zero.mp (by linarith : ε * c v = 0)).resolve_left hεpos.ne'

/-- If an affine realization map is injective and sends all vertices of `ρ ∈ K'` into `σ ∈ M`,
then `ρ.card ≤ σ.card`. -/
theorem affineRealizationMap_card_le (pos : κ → M.Realization)
    (hpos : ∀ ρ ∈ K', ∃ σ ∈ M, ∀ v ∈ ρ, (pos v).1.support ⊆ σ)
    (hinj : Function.Injective (affineRealizationMap pos hpos))
    {ρ : Finset κ} (hρ : ρ ∈ K') {σ : Finset ι} (_hσ : σ ∈ M)
    (hρσ : ∀ v ∈ ρ, (pos v).1.support ⊆ σ) : ρ.card ≤ σ.card := by
  have hLinj := affineCoordLinearMap_injective pos hpos hinj hρ hρσ
  simpa only [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] using
    LinearMap.finrank_le_finrank_of_injective hLinj

/-- Pulling back a star immersion along an injective affine realization map preserves
`TauCeti.IsStarImmersion`. -/
theorem isStarImmersion_comp_affineRealizationMap
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : WithTop ℕ∞}
    (pos : κ → M.Realization)
    (hpos : ∀ ρ ∈ K', ∃ σ ∈ M, ∀ v ∈ ρ, (pos v).1.support ⊆ σ)
    (hinj : Function.Injective (affineRealizationMap pos hpos))
    {f : M.Realization → E} (hf : TauCeti.IsStarImmersion n f) :
    TauCeti.IsStarImmersion n (f ∘ affineRealizationMap pos hpos) := by
  obtain ⟨hf₁, hf₂⟩ := TauCeti.isStarImmersion_iff.mp hf
  rw [TauCeti.isStarImmersion_iff]
  refine ⟨fun ρ => ?_, fun ρ₁ ρ₂ b x b' y u hbb' hderiv₁ hderiv₂ => ?_⟩
  · obtain ⟨σ, hσ, hρσ⟩ := hpos ρ.1 ρ.2
    have hfactor : (f ∘ affineRealizationMap pos hpos) ∘ faceInclusion K' ρ =
        (f ∘ faceInclusion M ⟨σ, hσ⟩) ∘ affineFaceMap pos σ hρσ := funext fun z =>
      congrArg f (Subtype.ext (by simp only [affineRealizationMap_val, faceInclusion_val]; rfl))
    rw [hfactor]
    have hLinj := affineCoordLinearMap_injective pos hpos hinj ρ.2 hρσ
    refine (hf₁ ⟨σ, hσ⟩).comp_linear (affineCoordLinearMap pos ρ.1 σ)
      (fun z => funext fun w => by rw [affineFaceMap_apply, ← Finset.sum_coe_sort ρ.1]; rfl)
      (fun v _ hv => hLinj (hv.trans (map_zero _).symm))
  · obtain ⟨σ₁, hσ₁, hρ₁σ₁⟩ := hpos ρ₁.1 ρ₁.2
    obtain ⟨σ₂, hσ₂, hρ₂σ₂⟩ := hpos ρ₂.1 ρ₂.2
    let φ₁ := affineFaceMap pos σ₁ hρ₁σ₁
    let φ₂ := affineFaceMap pos σ₂ hρ₂σ₂
    have hfun : ∀ {ρ : Face K'} {σ : Finset ι} (hσ : σ ∈ M)
        (hρσ : ∀ v ∈ ρ.1, (pos v).1.support ⊆ σ) (a c : StandardSimplex ρ.1),
        (f ∘ affineRealizationMap pos hpos) ∘ faceInclusion K' ρ ∘ StandardSimplex.lineMap a c =
          f ∘ faceInclusion M ⟨σ, hσ⟩ ∘
            StandardSimplex.lineMap (affineFaceMap pos σ hρσ a) (affineFaceMap pos σ hρσ c) := by
      intro ρ σ hσ hρσ a c; funext t; simp only [Function.comp_apply]; congr 1; apply Subtype.ext
      rw [affineRealizationMap_val, faceInclusion_val, faceInclusion_val,
        StandardSimplex.coe_lineMap, StandardSimplex.coe_lineMap,
        AffineMap.lineMap_apply_module, AffineMap.lineMap_apply_module]
      change (Finsupp.linearCombination ℝ fun v => (pos v).1) _ =
        (1 - (t : ℝ)) • (Finsupp.linearCombination ℝ fun v => (pos v).1) a.1 +
          (t : ℝ) • (Finsupp.linearCombination ℝ fun v => (pos v).1) c.1
      rw [map_add, map_smul, map_smul]
    rw [hfun hσ₁ hρ₁σ₁ b x] at hderiv₁; rw [hfun hσ₂ hρ₂σ₂ b' y] at hderiv₂
    have hbb'_map : (φ₁ b : ι →₀ ℝ) = φ₂ b' := by
      change (b.1.sum fun v c => c • (pos v).1) = (b'.1.sum fun v c => c • (pos v).1); rw [hbb']
    have hxy_map : (x.1.sum fun v c => c • (pos v).1) = y.1.sum fun v c => c • (pos v).1 :=
      hf₂ ⟨σ₁, hσ₁⟩ ⟨σ₂, hσ₂⟩ (φ₁ b) (φ₁ x) (φ₂ b') (φ₂ y) u hbb'_map hderiv₁ hderiv₂
    have hxy_real : affineRealizationMap pos hpos (faceInclusion K' ρ₁ x) =
        affineRealizationMap pos hpos (faceInclusion K' ρ₂ y) :=
      Subtype.ext (by simpa only [affineRealizationMap_val, faceInclusion_val] using hxy_map)
    simpa only [faceInclusion_val] using congrArg Subtype.val (hinj hxy_real)

end AffineExtension

/-! ### Section 2: Subdivision Extension Lemma -/

section SubdivisionExtension

variable {ι κ : Type*}

/-- Vertex type for extending a subdivision `A'` (with vertices `κ`) of `Afaces ⊆ M.faces` to all
of `M`: original subdivision vertices `κ` together with one barycenter vertex for each face
`σ ∈ M.faces \ Afaces`. -/
abbrev SubdivExtVertex (M : AbstractSimplicialComplex ι) (Afaces : Set (Finset ι))
    (κ : Type*) : Type _ :=
  κ ⊕ {σ : Finset ι // σ ∈ M.faces ∧ σ ∉ Afaces}

variable {M : AbstractSimplicialComplex ι} {Afaces : Set (Finset ι)}
  {A' : AbstractSimplicialComplex κ}

/-- Vertex position map for `subdivExtComplex`: original vertices of `A'` stay at `pos v`, and
each new vertex `σ ∈ M.faces \ Afaces` is placed at the barycenter of `σ`. -/
def subdivExtPos (M : AbstractSimplicialComplex ι) (Afaces : Set (Finset ι))
    (pos : κ → M.Realization) : SubdivExtVertex M Afaces κ → M.Realization
  | Sum.inl v => pos v
  | Sum.inr σ => ⟨M.faceBarycenter ⟨σ.1, σ.2.1⟩,
      mem_realization_iff.mpr ⟨σ.1, σ.2.1, M.faceBarycenter_mem ⟨σ.1, σ.2.1⟩⟩⟩

@[simp]
theorem subdivExtPos_inl (pos : κ → M.Realization) (v : κ) :
    subdivExtPos M Afaces pos (Sum.inl v) = pos v := by rfl

@[simp]
theorem subdivExtPos_inr (pos : κ → M.Realization)
    (σ : {σ : Finset ι // σ ∈ M.faces ∧ σ ∉ Afaces}) :
    (subdivExtPos M Afaces pos (Sum.inr σ) : ι →₀ ℝ) = M.faceBarycenter ⟨σ.1, σ.2.1⟩ := by rfl

private theorem support_faceBarycenter (σ : Face M) : (M.faceBarycenter σ).support = σ.1 := by
  ext v; rw [Finsupp.mem_support_iff, faceBarycenter_apply]
  split_ifs with hv
  · exact ⟨fun _ => hv, fun _ => inv_ne_zero (Nat.cast_ne_zero.mpr
      (M.isRelLowerSet_faces.prop_of_mem σ.2).card_pos.ne')⟩
  · simp [hv]

private theorem chain_card_le_sub_add_one
    {C : Finset {σ : Finset ι // σ ∈ M.faces ∧ σ ∉ Afaces}}
    (hC : IsChain (· ≤ ·) (C : Set {σ : Finset ι // σ ∈ M.faces ∧ σ ∉ Afaces}))
    {σmin σmax : {σ : Finset ι // σ ∈ M.faces ∧ σ ∉ Afaces}}
    (hmin : ∀ σ ∈ C, σmin ≤ σ) (hmax : ∀ σ ∈ C, σ ≤ σmax) :
    C.card ≤ σmax.1.card - σmin.1.card + 1 := by
  have hinj : Set.InjOn (fun σ : {σ : Finset ι // σ ∈ M.faces ∧ σ ∉ Afaces} => σ.1.card) C := by
    intro a ha b hb hab
    rcases hC.total ha hb with hle | hle
    · exact Subtype.ext (Finset.eq_of_subset_of_card_le hle hab.ge)
    · exact Subtype.ext (Finset.eq_of_subset_of_card_le hle hab.le).symm
  have hsub : C.image (fun σ => σ.1.card) ⊆ Finset.Icc σmin.1.card σmax.1.card := fun k hk => by
    obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp hk
    exact Finset.mem_Icc.mpr ⟨Finset.card_le_card (hmin σ hσ), Finset.card_le_card (hmax σ hσ)⟩
  calc C.card = (C.image (fun σ => σ.1.card)).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.Icc σmin.1.card σmax.1.card).card := Finset.card_le_card hsub
    _ = σmax.1.card + 1 - σmin.1.card := Nat.card_Icc _ _
    _ ≤ σmax.1.card - σmin.1.card + 1 := by omega

private theorem exists_erased_renormalized {V : Type*}
    {L : AbstractSimplicialComplex V} (y : L.Realization) (w₀ : V) (hc : y.1 w₀ < 1) :
    ∃ y' : L.Realization, y'.1 = (1 - y.1 w₀)⁻¹ • y.1.erase w₀ ∧
      y.1 = y.1 w₀ • Finsupp.single w₀ 1 + (1 - y.1 w₀) • y'.1 := by
  classical
  let c := y.1 w₀; have htpos : 0 < 1 - c := sub_pos.mpr hc
  let z : V →₀ ℝ := (1 - c)⁻¹ • y.1.erase w₀
  have hsum_erase : (y.1.erase w₀).sum (fun _ r => r) = 1 - c := by
    have hadd := Finsupp.add_sum_erase' y.1 w₀ (fun _ r => r) (fun _ => rfl)
    rw [Realization.sum_eq_one L y] at hadd; linarith
  have hz_mem : z ∈ (standardGeometricComplex L).space :=
    mem_realization_of_barycentric (support_mem L y) (fun w => by
      simp only [z, Finsupp.smul_apply, smul_eq_mul]
      by_cases hw : w = w₀
      · simp [hw]
      · rw [Finsupp.erase_ne hw]
        exact mul_nonneg (inv_nonneg.mpr htpos.le) (Realization.nonneg L y w))
    (by
      rw [Finsupp.sum_of_support_subset z Finsupp.support_smul _ (fun _ _ => rfl)]
      simp only [z, Finsupp.smul_apply, smul_eq_mul, ← Finset.mul_sum]
      exact (congrArg ((1 - c)⁻¹ * ·) hsum_erase).trans (inv_mul_cancel₀ htpos.ne'))
    (Finsupp.support_smul.trans (Finsupp.support_erase.le.trans (Finset.erase_subset _ _)))
  refine ⟨⟨z, hz_mem⟩, rfl, ?_⟩
  ext w; simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul, z]
  by_cases hw : w = w₀
  · subst hw; simp [c]
  · simp only [Ne.symm hw, ↓reduceIte, mul_zero, zero_add, Finsupp.erase_ne hw]
    exact (mul_inv_cancel_left₀ htpos.ne' (y.1 w)).symm

private theorem support_affineRealizationMap_eq {V : Type*} [DecidableEq ι]
    {L : AbstractSimplicialComplex V} (q : V → M.Realization)
    (hq : ∀ τ ∈ L, ∃ σ ∈ M, ∀ w ∈ τ, (q w).1.support ⊆ σ) (y : L.Realization) :
    (affineRealizationMap q hq y).1.support = y.1.support.biUnion fun w => (q w).1.support := by
  ext u; rw [Finsupp.mem_support_iff, affineRealizationMap_val, Finsupp.sum, Finset.sum_apply',
    Finset.mem_biUnion]; simp only [Finsupp.smul_apply, smul_eq_mul]
  have hnn : ∀ w ∈ y.1.support, 0 ≤ y.1 w * (q w).1 u := fun w _ =>
    mul_nonneg (Realization.nonneg L y w) (Realization.nonneg M (q w) u)
  refine ⟨fun hne => ?_, fun ⟨w, hw, hwu⟩ hzero => mul_ne_zero (Finsupp.mem_support_iff.mp hw)
    (Finsupp.mem_support_iff.mp hwu) ((Finset.sum_eq_zero_iff_of_nonneg hnn).mp hzero w hw)⟩
  have hnot : ¬ ∀ w ∈ y.1.support, y.1 w * (q w).1 u = 0 := fun h => hne (Finset.sum_eq_zero h)
  push Not at hnot; obtain ⟨w, hw, hwu⟩ := hnot
  exact ⟨w, hw, Finsupp.mem_support_iff.mpr (right_ne_zero_of_mul hwu)⟩

section SubdivExtDec

variable [DecidableEq ι] [DecidableEq κ]

private def IsSubdivExtFace (M : AbstractSimplicialComplex ι) (Afaces : Set (Finset ι))
    (A' : AbstractSimplicialComplex κ) (pos : κ → M.Realization)
    (τ : Finset (SubdivExtVertex M Afaces κ)) : Prop :=
  τ.Nonempty ∧
    ∃ (ρ : Finset κ) (C : Finset {σ : Finset ι // σ ∈ M.faces ∧ σ ∉ Afaces}),
      τ = ρ.map Function.Embedding.inl ∪ C.map Function.Embedding.inr ∧
      IsChain (· ≤ ·) (C : Set {σ : Finset ι // σ ∈ M.faces ∧ σ ∉ Afaces}) ∧
      (ρ.Nonempty → ρ ∈ A') ∧
      (ρ.Nonempty → ∀ σ ∈ C, ∀ v ∈ ρ, (pos v).1.support ⊆ σ.1)

/-- The subdivision-extension abstract simplicial complex extending `A'` on `Afaces` to all of `M`
by coning each face `σ ∈ M.faces \ Afaces` from its barycenter. -/
def subdivExtComplex (M : AbstractSimplicialComplex ι) (Afaces : Set (Finset ι))
    (A' : AbstractSimplicialComplex κ) (pos : κ → M.Realization) :
    AbstractSimplicialComplex (SubdivExtVertex M Afaces κ) where
  faces := {τ | IsSubdivExtFace M Afaces A' pos τ}
  isRelLowerSet_faces := by
    rintro τ ⟨hτne, ρ, C, rfl, hC, hρA', hρC⟩
    refine ⟨hτne, fun τ' hτ'sub hτ'ne => ?_⟩
    let ρ' := ρ.filter fun v => Sum.inl v ∈ τ'; let C' := C.filter fun σ => Sum.inr σ ∈ τ'
    have hρ'sub : ρ' ⊆ ρ := Finset.filter_subset _ _
    have hC'sub : C' ⊆ C := Finset.filter_subset _ _
    refine ⟨hτ'ne, ρ', C', ?_, hC.mono (Finset.coe_subset.mpr hC'sub),
      fun h => A'.isRelLowerSet_faces.mem_of_le (hρA' (h.mono hρ'sub)) hρ'sub h,
      fun h σ hσ v hv => hρC (h.mono hρ'sub) σ (hC'sub hσ) v (hρ'sub hv)⟩
    ext w
    simp only [Finset.mem_union, Finset.mem_map, Function.Embedding.inl_apply,
      Function.Embedding.inr_apply, Finset.mem_filter, ρ', C']
    refine ⟨fun hw => ?_, ?_⟩
    · rcases by simpa only [Finset.mem_union, Finset.mem_map, Function.Embedding.inl_apply,
        Function.Embedding.inr_apply] using hτ'sub hw with ⟨v, hv, rfl⟩ | ⟨σ, hσ, rfl⟩
      · exact Or.inl ⟨v, ⟨hv, hw⟩, rfl⟩
      · exact Or.inr ⟨σ, ⟨hσ, hw⟩, rfl⟩
    · rintro (⟨_, ⟨_, hv⟩, rfl⟩ | ⟨_, ⟨_, hσ⟩, rfl⟩) <;> assumption
  singleton_mem := by
    rintro (v | σ)
    · exact ⟨Finset.singleton_nonempty _, {v}, ∅, by simp, by simp, fun _ => A'.singleton_mem v,
        fun _ _ h => by simp at h⟩
    · exact ⟨Finset.singleton_nonempty _, ∅, {σ}, by simp,
        by simp [Set.subsingleton_singleton.isChain], fun h => by simp at h, fun h => by simp at h⟩

/-- Every face of `subdivExtComplex` maps under `subdivExtPos` into a single closed simplex of `M`.
-/
theorem subdivExtPos_hpos (hAsub : Afaces ⊆ M.faces) (pos : κ → M.Realization)
    (hpos : ∀ ρ ∈ A', ∃ σ ∈ Afaces, ∀ v ∈ ρ, (pos v).1.support ⊆ σ) :
    ∀ τ ∈ subdivExtComplex M Afaces A' pos,
      ∃ σ ∈ M, ∀ w ∈ τ, (subdivExtPos M Afaces pos w).1.support ⊆ σ := by
  rintro τ ⟨hτne, ρ, C, rfl, hC, hρA', hρC⟩
  by_cases hCne : C.Nonempty
  · obtain ⟨σmax, hσmaxC, hσmax⟩ :=
      hC.exists_isGreatest C.finite_toSet (Finset.coe_nonempty.mpr hCne)
    refine ⟨σmax.1, σmax.2.1, fun w hw => ?_⟩
    rcases by simpa only [Finset.mem_union, Finset.mem_map, Function.Embedding.inl_apply,
      Function.Embedding.inr_apply] using hw with ⟨v, hv, rfl⟩ | ⟨σ, hσ, rfl⟩
    · exact hρC ⟨v, hv⟩ σmax hσmaxC v hv
    · rw [subdivExtPos_inr, support_faceBarycenter]; exact hσmax hσ
  · rw [Finset.not_nonempty_iff_eq_empty] at hCne; subst hCne
    simp only [Finset.map_empty, Finset.union_empty] at hτne ⊢
    obtain ⟨_, hmem⟩ := hτne; obtain ⟨v₀, hv₀, _⟩ := Finset.mem_map.mp hmem
    obtain ⟨σ, hσA, hρσ⟩ := hpos ρ (hρA' ⟨v₀, hv₀⟩)
    exact ⟨σ, hAsub hσA, fun w hw => let ⟨v, hv, h⟩ := Finset.mem_map.mp hw; h ▸ hρσ v hv⟩

/-- `A'` embeds as a full subcomplex of `subdivExtComplex` via `Sum.inl`. -/
theorem subdivExtComplex_inl_mem_iff (pos : κ → M.Realization) (ρ : Finset κ) :
    ρ.map Function.Embedding.inl ∈ subdivExtComplex M Afaces A' pos ↔ ρ ∈ A' :=
  ⟨fun ⟨hne, ρ', C, heq, _, hρ'A', _⟩ => by
    have hCempty : C = ∅ := by
      by_contra hCne; obtain ⟨σ, hσ⟩ := Finset.nonempty_iff_ne_empty.mpr hCne
      obtain ⟨_, _, hv⟩ := Finset.mem_map.mp
        (heq ▸ Finset.mem_union_right _ (Finset.mem_map.mpr ⟨σ, hσ, rfl⟩))
      exact Sum.inl_ne_inr hv
    subst hCempty; simp only [Finset.map_empty, Finset.union_empty] at heq
    obtain rfl : ρ = ρ' := Finset.map_injective Function.Embedding.inl heq
    obtain ⟨_, hmem⟩ := hne; obtain ⟨v, hv, _⟩ := Finset.mem_map.mp hmem; exact hρ'A' ⟨v, hv⟩,
   fun hρ => ⟨(A'.isRelLowerSet_faces.prop_of_mem hρ).map, ρ, ∅, by simp, by simp, fun _ => hρ,
      fun _ _ h => by simp at h⟩⟩

/-- `subdivExtComplex` preserves the dimension bound `σ.card ≤ dim + 1` of `M`. -/
theorem subdivExtComplex_card_le (hAsub : Afaces ⊆ M.faces)
    (hAlow : IsRelLowerSet Afaces Finset.Nonempty) (pos : κ → M.Realization)
    (hpos : ∀ ρ ∈ A', ∃ σ ∈ Afaces, ∀ v ∈ ρ, (pos v).1.support ⊆ σ)
    (hinj : Function.Injective (affineRealizationMap pos
      (fun ρ hρ => let ⟨σ, hσ, hs⟩ := hpos ρ hρ; ⟨σ, hAsub hσ, hs⟩)))
    {dim : ℕ} (hMdim : ∀ σ ∈ M, σ.card ≤ dim + 1) :
    ∀ τ ∈ subdivExtComplex M Afaces A' pos, τ.card ≤ dim + 1 := by
  rintro τ ⟨hτne, ρ, C, rfl, hC, hρA', hρC⟩
  have hdisj : Disjoint (ρ.map Function.Embedding.inl) (C.map Function.Embedding.inr) :=
    Finset.disjoint_left.mpr fun _ h₁ h₂ =>
      let ⟨_, _, e₁⟩ := Finset.mem_map.mp h₁; let ⟨_, _, e₂⟩ := Finset.mem_map.mp h₂
      Sum.inl_ne_inr (e₁.trans e₂.symm)
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map]
  by_cases hCne : C.Nonempty
  · obtain ⟨σmax, hσmaxC, hσmax⟩ :=
      hC.exists_isGreatest C.finite_toSet (Finset.coe_nonempty.mpr hCne)
    obtain ⟨σmin, hσminC, hσmin⟩ :=
      hC.exists_isLeast C.finite_toSet (Finset.coe_nonempty.mpr hCne)
    have hCcard := chain_card_le_sub_add_one hC hσmin hσmax
    have hσmin_le_max : σmin.1.card ≤ σmax.1.card := Finset.card_le_card (hσmax hσminC)
    have hσmax_dim : σmax.1.card ≤ dim + 1 := hMdim σmax.1 σmax.2.1
    by_cases hρne : ρ.Nonempty
    · obtain ⟨σA, hσA, hρσA⟩ := hpos ρ (hρA' hρne)
      have hρσ₀ : ∀ v ∈ ρ, (pos v).1.support ⊆ σmin.1 ∩ σA := fun v hv =>
        Finset.subset_inter (hρC hρne σmin hσminC v hv) (hρσA v hv)
      rcases hρne with ⟨v₀, hv₀⟩
      have hσ₀A : σmin.1 ∩ σA ∈ Afaces := hAlow.mem_of_le hσA Finset.inter_subset_right
        ((M.isRelLowerSet_faces.prop_of_mem (support_mem M (pos v₀))).mono (hρσ₀ v₀ hv₀))
      have hσ₀_lt : (σmin.1 ∩ σA).card < σmin.1.card := Finset.card_lt_card
        (Finset.ssubset_iff_subset_ne.mpr
          ⟨Finset.inter_subset_left, fun heq => σmin.2.2 (heq ▸ hσ₀A)⟩)
      have hρ_le := affineRealizationMap_card_le pos _ hinj (hρA' ⟨v₀, hv₀⟩) (hAsub hσ₀A) hρσ₀
      omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hρne; subst hρne
      have hσmin_pos : 1 ≤ σmin.1.card := (M.isRelLowerSet_faces.prop_of_mem σmin.2.1).card_pos
      simp only [Finset.card_empty, zero_add]; omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hCne; subst hCne
    simp only [Finset.card_empty, add_zero]
    simp only [Finset.map_empty, Finset.union_empty] at hτne
    obtain ⟨_, hmem⟩ := hτne; obtain ⟨v₀, hv₀, _⟩ := Finset.mem_map.mp hmem
    obtain ⟨σ, hσA, hρσ⟩ := hpos ρ (hρA' ⟨v₀, hv₀⟩)
    exact (affineRealizationMap_card_le pos _ hinj (hρA' ⟨v₀, hv₀⟩) (hAsub hσA) hρσ).trans
      (hMdim σ (hAsub hσA))

/-- Canonical inclusion of `|A'|` into `|subdivExtComplex|` along `Sum.inl`. -/
def subdivExtInlSimplicialMap (M : AbstractSimplicialComplex ι) (Afaces : Set (Finset ι))
    (A' : AbstractSimplicialComplex κ) (pos : κ → M.Realization) :
    PreAbstractSimplicialComplex.SimplicialMap A'.toPreAbstractSimplicialComplex
      (subdivExtComplex M Afaces A' pos).toPreAbstractSimplicialComplex where
  toFun := Sum.inl
  map_face' ρ hρ := by
    have hmap : ρ.image (Sum.inl : κ → SubdivExtVertex M Afaces κ) =
        ρ.map Function.Embedding.inl := by ext w; simp
    rw [hmap]; exact (subdivExtComplex_inl_mem_iff pos ρ).mpr hρ

/-- Continuous map `|A'| → |subdivExtComplex|` induced by `Sum.inl`. -/
def subdivExtInlMap (M : AbstractSimplicialComplex ι) (Afaces : Set (Finset ι))
    (A' : AbstractSimplicialComplex κ) (pos : κ → M.Realization) :
    A'.Realization → (subdivExtComplex M Afaces A' pos).Realization :=
  (subdivExtInlSimplicialMap M Afaces A' pos).realizationMap

@[simp]
theorem subdivExtInlMap_val (pos : κ → M.Realization) (a : A'.Realization) :
    (subdivExtInlMap M Afaces A' pos a : SubdivExtVertex M Afaces κ →₀ ℝ) =
      Finsupp.mapDomain Sum.inl a.1 :=
  (subdivExtInlSimplicialMap M Afaces A' pos).realizationMap_val a

theorem subdivExtInlMap_continuous (pos : κ → M.Realization) :
    Continuous (subdivExtInlMap M Afaces A' pos) :=
  (subdivExtInlSimplicialMap M Afaces A' pos).realizationMap.continuous

private abbrev subdivExtMap (hAsub : Afaces ⊆ M.faces) (pos : κ → M.Realization)
    (hpos : ∀ ρ ∈ A', ∃ σ ∈ Afaces, ∀ v ∈ ρ, (pos v).1.support ⊆ σ) :=
  affineRealizationMap (subdivExtPos M Afaces pos) (subdivExtPos_hpos hAsub pos hpos)

private theorem subdivExt_decompose_support (hAsub : Afaces ⊆ M.faces)
    (hAlow : IsRelLowerSet Afaces Finset.Nonempty) (pos : κ → M.Realization)
    (hpos : ∀ ρ ∈ A', ∃ σ ∈ Afaces, ∀ v ∈ ρ, (pos v).1.support ⊆ σ)
    (y : (subdivExtComplex M Afaces A' pos).Realization) :
    (∀ σ, Sum.inr σ ∉ y.1.support) ∨
      ∃ (σmax : {σ : Finset ι // σ ∈ M.faces ∧ σ ∉ Afaces}),
        Sum.inr σmax ∈ y.1.support ∧ (subdivExtMap hAsub pos hpos y).1.support = σmax.1 ∧
        ∃ u₀ ∈ σmax.1, ∀ w ∈ y.1.support.erase (Sum.inr σmax),
          (subdivExtPos M Afaces pos w).1 u₀ = 0 := by
  obtain ⟨_, ρ, C, hτ, hC, hρA', hρC⟩ := support_mem (subdivExtComplex M Afaces A' pos) y
  by_cases hCne : C.Nonempty
  · right
    obtain ⟨σmax, hσmaxC, hσmax⟩ :=
      hC.exists_isGreatest C.finite_toSet (Finset.coe_nonempty.mpr hCne)
    have hσmax_mem : Sum.inr σmax ∈ y.1.support :=
      hτ ▸ Finset.mem_union_right _ (Finset.mem_map.mpr ⟨σmax, hσmaxC, rfl⟩)
    have hsupp_eq : (subdivExtMap hAsub pos hpos y).1.support = σmax.1 := by
      rw [subdivExtMap, support_affineRealizationMap_eq]
      refine Finset.Subset.antisymm (Finset.biUnion_subset.mpr fun w hw => ?_) fun u hu =>
        Finset.mem_biUnion.mpr ⟨Sum.inr σmax, hσmax_mem, by
          rwa [subdivExtPos_inr, support_faceBarycenter]⟩
      rw [hτ] at hw
      simp only [Finset.mem_union, Finset.mem_map, Function.Embedding.inl_apply,
        Function.Embedding.inr_apply] at hw
      rcases hw with ⟨v, hv, rfl⟩ | ⟨σ, hσ, rfl⟩
      · exact hρC ⟨v, hv⟩ σmax hσmaxC v hv
      · rw [subdivExtPos_inr, support_faceBarycenter]; exact hσmax hσ
    have hother : ∃ u₀ ∈ σmax.1,
        (∀ v ∈ ρ, u₀ ∉ (pos v).1.support) ∧ ∀ σ ∈ C.erase σmax, u₀ ∉ σ.1 := by
      by_cases hC'ne : (C.erase σmax).Nonempty
      · have hC' := hC.mono (Finset.coe_subset.mpr (Finset.erase_subset σmax C))
        obtain ⟨σ', hσ'C', hσ'max⟩ :=
          hC'.exists_isGreatest (C.erase σmax).finite_toSet (Finset.coe_nonempty.mpr hC'ne)
        obtain ⟨hσ'ne, hσ'C⟩ := Finset.mem_erase.mp hσ'C'
        obtain ⟨u₀, hu₀max, hu₀not⟩ := Finset.exists_of_ssubset
          (Finset.ssubset_iff_subset_ne.mpr ⟨hσmax hσ'C, fun h => hσ'ne (Subtype.ext h)⟩)
        exact ⟨u₀, hu₀max, fun v hv h => hu₀not (hρC ⟨v, hv⟩ σ' hσ'C v hv h),
          fun σ hσ h => hu₀not (hσ'max hσ h)⟩
      · rw [Finset.not_nonempty_iff_eq_empty] at hC'ne
        by_cases hρne : ρ.Nonempty
        · obtain ⟨σA, hσA, hρσA⟩ := hpos ρ (hρA' hρne)
          obtain ⟨u₀, hu₀max, hu₀not⟩ := Finset.not_subset.mp fun hsub =>
            σmax.2.2 (hAlow.mem_of_le hσA hsub (M.isRelLowerSet_faces.prop_of_mem σmax.2.1))
          exact ⟨u₀, hu₀max, fun v hv h => hu₀not (hρσA v hv h),
            fun σ hσ => by simp [hC'ne] at hσ⟩
        · rw [Finset.not_nonempty_iff_eq_empty] at hρne
          obtain ⟨u₀, hu₀max⟩ := M.isRelLowerSet_faces.prop_of_mem σmax.2.1
          exact ⟨u₀, hu₀max, fun _ hv => by simp [hρne] at hv, fun _ hσ => by simp [hC'ne] at hσ⟩
    obtain ⟨u₀, hu₀max, hρ0, hC0⟩ := hother
    refine ⟨σmax, hσmax_mem, hsupp_eq, u₀, hu₀max, fun w hw => ?_⟩
    obtain ⟨hwne, hwsupp⟩ := Finset.mem_erase.mp hw; rw [hτ] at hwsupp
    rcases by simpa only [Finset.mem_union, Finset.mem_map, Function.Embedding.inl_apply,
      Function.Embedding.inr_apply] using hwsupp with ⟨v, hv, rfl⟩ | ⟨σ, hσ, rfl⟩
    · exact Finsupp.notMem_support_iff.mp (hρ0 v hv)
    · refine Finsupp.notMem_support_iff.mp fun h => ?_
      rw [subdivExtPos_inr, support_faceBarycenter] at h
      exact hC0 σ (Finset.mem_erase.mpr ⟨fun heq => hwne (congrArg Sum.inr heq), hσ⟩) h
  · left; rw [Finset.not_nonempty_iff_eq_empty] at hCne
    intro σ hmem; rw [hτ, hCne] at hmem
    obtain ⟨_, _, h⟩ := Finset.mem_map.mp (by simpa only [Finset.map_empty,
      Finset.union_empty] using hmem)
    exact Sum.inl_ne_inr h

private theorem exists_preimage_subdivExtInlMap (pos : κ → M.Realization)
    (y : (subdivExtComplex M Afaces A' pos).Realization)
    (hno : ∀ σ, Sum.inr σ ∉ y.1.support) :
    ∃ a : A'.Realization, subdivExtInlMap M Afaces A' pos a = y := by
  let a_vec : κ →₀ ℝ := Finsupp.comapDomain Sum.inl y.1 Sum.inl_injective.injOn
  have hmap : Finsupp.mapDomain Sum.inl a_vec = y.1 :=
    Finsupp.mapDomain_comapDomain Sum.inl Sum.inl_injective y.1 fun w hw =>
      match w with | Sum.inl v => ⟨v, rfl⟩ | Sum.inr σ => (hno σ hw).elim
  have hsupp_eq : a_vec.support.map Function.Embedding.inl = y.1.support := by
    ext w; simp only [Finset.mem_map, Function.Embedding.inl_apply, Finsupp.mem_support_iff]
    exact ⟨fun ⟨v, hv, h⟩ => h ▸ (by
        rwa [← hmap, Finsupp.mapDomain_apply_of_injective Sum.inl_injective]),
      fun hw => match w with
        | Sum.inl v => ⟨v, by simpa [a_vec] using hw, rfl⟩
        | Sum.inr σ => (hno σ (Finsupp.mem_support_iff.mpr hw)).elim⟩
  have ha_face : a_vec.support ∈ A' := by
    rw [← subdivExtComplex_inl_mem_iff (M := M) (Afaces := Afaces) pos, hsupp_eq]
    exact support_mem _ y
  exact ⟨⟨a_vec, mem_realization_of_barycentric ha_face
      (fun v => by simpa [a_vec] using Realization.nonneg _ y (Sum.inl v))
      (by have hsum := Realization.sum_eq_one _ y
          rwa [← hmap, Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)] at hsum)
      Subset.rfl⟩, Subtype.ext ((subdivExtInlMap_val pos _).trans hmap)⟩

private theorem affineRealizationMap_subdivExtPos_inl (hAsub : Afaces ⊆ M.faces)
    (pos : κ → M.Realization)
    (hpos : ∀ ρ ∈ A', ∃ σ ∈ Afaces, ∀ v ∈ ρ, (pos v).1.support ⊆ σ) (a : A'.Realization) :
    subdivExtMap hAsub pos hpos (subdivExtInlMap M Afaces A' pos a) =
      affineRealizationMap pos
        (fun ρ hρ => let ⟨σ, hσ, hs⟩ := hpos ρ hρ; ⟨σ, hAsub hσ, hs⟩) a := by
  apply Subtype.ext
  rw [subdivExtMap, affineRealizationMap_val, affineRealizationMap_val, subdivExtInlMap_val,
    Finsupp.sum_mapDomain_index (f := Sum.inl)
      (h := fun w c => c • (subdivExtPos M Afaces pos w).1)
      (fun _ => zero_smul ℝ _) (fun _ _ _ => add_smul _ _ _)]
  rfl

private theorem subdivExtMap_injective (hAsub : Afaces ⊆ M.faces)
    (hAlow : IsRelLowerSet Afaces Finset.Nonempty) (pos : κ → M.Realization)
    (hpos : ∀ ρ ∈ A', ∃ σ ∈ Afaces, ∀ v ∈ ρ, (pos v).1.support ⊆ σ)
    (hinj : Function.Injective (affineRealizationMap pos
      (fun ρ hρ => let ⟨σ, hσ, hs⟩ := hpos ρ hρ; ⟨σ, hAsub hσ, hs⟩)))
    (hrange : Set.range (affineRealizationMap pos
      (fun ρ hρ => let ⟨σ, hσ, hs⟩ := hpos ρ hρ; ⟨σ, hAsub hσ, hs⟩)) =
      {x : M.Realization | x.1.support ∈ Afaces}) :
    Function.Injective (subdivExtMap hAsub pos hpos) := by
  suffices h : ∀ n (y₁ y₂ : (subdivExtComplex M Afaces A' pos).Realization),
      (subdivExtMap hAsub pos hpos y₁).1.support.card = n →
      subdivExtMap hAsub pos hpos y₁ = subdivExtMap hAsub pos hpos y₂ → y₁ = y₂ from
    fun y₁ y₂ hxy => h _ y₁ y₂ rfl hxy
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro y₁ y₂ hcard hxy
    by_cases hxA : (subdivExtMap hAsub pos hpos y₁).1.support ∈ Afaces
    · have hno₁ := (subdivExt_decompose_support hAsub hAlow pos hpos y₁).resolve_right
        fun ⟨σ, _, hsupp, _⟩ => σ.2.2 (hsupp ▸ hxA)
      have hno₂ := (subdivExt_decompose_support hAsub hAlow pos hpos y₂).resolve_right
        fun ⟨σ, _, hsupp, _⟩ => σ.2.2 (hsupp ▸ hxy ▸ hxA)
      obtain ⟨a₁, rfl⟩ := exists_preimage_subdivExtInlMap pos y₁ hno₁
      obtain ⟨a₂, rfl⟩ := exists_preimage_subdivExtInlMap pos y₂ hno₂
      rw [affineRealizationMap_subdivExtPos_inl hAsub pos hpos,
        affineRealizationMap_subdivExtPos_inl hAsub pos hpos] at hxy
      exact congrArg (subdivExtInlMap M Afaces A' pos) (hinj hxy)
    · have hnot_no : ∀ y : (subdivExtComplex M Afaces A' pos).Realization,
          subdivExtMap hAsub pos hpos y = subdivExtMap hAsub pos hpos y₁ →
          ¬ ∀ σ, Sum.inr σ ∉ y.1.support := fun y hy hno => by
        obtain ⟨a, rfl⟩ := exists_preimage_subdivExtInlMap pos y hno
        rw [affineRealizationMap_subdivExtPos_inl hAsub pos hpos] at hy
        exact hxA (show subdivExtMap hAsub pos hpos y₁ ∈
          {z : M.Realization | z.1.support ∈ Afaces} from hrange ▸ ⟨a, hy⟩)
      obtain ⟨σ₁, hσ₁mem, hσ₁supp, u₁, hu₁mem, hu₁zero⟩ :=
        (subdivExt_decompose_support hAsub hAlow pos hpos y₁).resolve_left (hnot_no y₁ rfl)
      obtain ⟨σ₂, hσ₂mem, hσ₂supp, u₂, hu₂mem, hu₂zero⟩ :=
        (subdivExt_decompose_support hAsub hAlow pos hpos y₂).resolve_left (hnot_no y₂ hxy.symm)
      obtain rfl : σ₁ = σ₂ := Subtype.ext (by rw [← hσ₁supp, ← hσ₂supp, hxy])
      have hcoord : ∀ (y : (subdivExtComplex M Afaces A' pos).Realization)
          (_ : subdivExtMap hAsub pos hpos y = subdivExtMap hAsub pos hpos y₁)
          (_ : Sum.inr σ₁ ∈ y.1.support) (u₀ : ι) (_ : u₀ ∈ σ₁.1)
          (_ : ∀ w ∈ y.1.support.erase (Sum.inr σ₁), (subdivExtPos M Afaces pos w).1 u₀ = 0),
          (∀ u ∈ σ₁.1, y.1 (Sum.inr σ₁) * (σ₁.1.card : ℝ)⁻¹ ≤
            (subdivExtMap hAsub pos hpos y₁).1 u) ∧
          (subdivExtMap hAsub pos hpos y₁).1 u₀ = y.1 (Sum.inr σ₁) * (σ₁.1.card : ℝ)⁻¹ :=
        fun y hFy hmem u₀ hu₀ hu₀z => by
          have hx_apply : ∀ u, (subdivExtMap hAsub pos hpos y₁).1 u =
              y.1 (Sum.inr σ₁) * (if u ∈ σ₁.1 then (σ₁.1.card : ℝ)⁻¹ else 0) +
              ∑ w ∈ y.1.support.erase (Sum.inr σ₁), y.1 w * (subdivExtPos M Afaces pos w).1 u :=
            fun u => by
              rw [← hFy, subdivExtMap, affineRealizationMap_val, Finsupp.sum, Finset.sum_apply',
                ← Finset.add_sum_erase _ _ hmem]
              simp only [Finsupp.smul_apply, smul_eq_mul, subdivExtPos_inr, faceBarycenter_apply]
          refine ⟨fun u hu => ?_, by
            rw [hx_apply u₀, Finset.sum_eq_zero (fun w hw => by rw [hu₀z w hw, mul_zero]), add_zero]
            simp only [hu₀, ↓reduceIte]⟩
          rw [hx_apply u]; simp only [hu, ↓reduceIte]
          have hnn : 0 ≤ ∑ w ∈ y.1.support.erase (Sum.inr σ₁),
              y.1 w * (subdivExtPos M Afaces pos w).1 u := Finset.sum_nonneg fun w _ =>
            mul_nonneg (Realization.nonneg _ y w) (Realization.nonneg M _ u)
          linarith
      obtain ⟨hle₁, heq₁⟩ := hcoord y₁ rfl hσ₁mem u₁ hu₁mem hu₁zero
      obtain ⟨hle₂, heq₂⟩ := hcoord y₂ hxy.symm hσ₂mem u₂ hu₂mem hu₂zero
      have hcard_pos : (0 : ℝ) < (σ₁.1.card : ℝ) :=
        Nat.cast_pos.mpr (M.isRelLowerSet_faces.prop_of_mem σ₁.2.1).card_pos
      have hc_eq : y₁.1 (Sum.inr σ₁) = y₂.1 (Sum.inr σ₁) :=
        mul_right_cancel₀ (inv_ne_zero hcard_pos.ne')
          (le_antisymm (heq₂ ▸ hle₁ u₂ hu₂mem) (heq₁ ▸ hle₂ u₁ hu₁mem))
      set c := y₁.1 (Sum.inr σ₁)
      by_cases hc1 : c = 1
      · exact ((Realization.eq_vertex_iff _ y₁ _).mpr hc1).trans
          ((Realization.eq_vertex_iff _ y₂ _).mpr (hc_eq.symm.trans hc1)).symm
      · have hclt : c < 1 := lt_of_le_of_ne (Realization.le_one _ y₁ _) hc1
        have htpos : 0 < 1 - c := sub_pos.mpr hclt
        obtain ⟨y₁', _, hy₁recon⟩ := exists_erased_renormalized y₁ (Sum.inr σ₁) hclt
        obtain ⟨y₂', _, hy₂recon⟩ := exists_erased_renormalized y₂ (Sum.inr σ₁) (hc_eq ▸ hclt)
        have hF_lin : ∀ (y y' : (subdivExtComplex M Afaces A' pos).Realization),
            y.1 = c • Finsupp.single (Sum.inr σ₁) 1 + (1 - c) • y'.1 →
            (subdivExtMap hAsub pos hpos y').1 = (1 - c)⁻¹ •
              ((subdivExtMap hAsub pos hpos y).1 - c • M.faceBarycenter ⟨σ₁.1, σ₁.2.1⟩) :=
          fun y y' hyrecon => by
            have hL : (subdivExtMap hAsub pos hpos y).1 = c • M.faceBarycenter ⟨σ₁.1, σ₁.2.1⟩ +
                (1 - c) • (subdivExtMap hAsub pos hpos y').1 := by
              rw [subdivExtMap, affineRealizationMap_val, affineRealizationMap_val,
                ← Finsupp.linearCombination_apply, ← Finsupp.linearCombination_apply,
                hyrecon, map_add, map_smul, map_smul, Finsupp.linearCombination_single, one_smul]
              rfl
            rw [hL, add_sub_cancel_left, inv_smul_smul₀ htpos.ne']
        have hFy'eq : subdivExtMap hAsub pos hpos y₁' = subdivExtMap hAsub pos hpos y₂' :=
          Subtype.ext (by rw [hF_lin y₁ y₁' hy₁recon, hF_lin y₂ y₂' (hc_eq ▸ hy₂recon), hxy])
        have hsupp_sub : (subdivExtMap hAsub pos hpos y₁').1.support ⊂
            (subdivExtMap hAsub pos hpos y₁).1.support := by
          rw [hσ₁supp]
          refine Finset.ssubset_iff_subset_ne.mpr ⟨fun u hu => ?_, fun heq_s => ?_⟩
          · rw [Finsupp.mem_support_iff, hF_lin y₁ y₁' hy₁recon] at hu; by_contra hu_not
            have hxu : (subdivExtMap hAsub pos hpos y₁).1 u = 0 :=
              Finsupp.notMem_support_iff.mp (by rwa [hσ₁supp])
            have hbu : M.faceBarycenter ⟨σ₁.1, σ₁.2.1⟩ u = 0 := by
              simp [faceBarycenter_apply, hu_not]
            exact hu (by simp only [Finsupp.smul_apply, Finsupp.sub_apply, smul_eq_mul, hxu, hbu,
              mul_zero, sub_self])
          · have hu₁_in : u₁ ∈ (subdivExtMap hAsub pos hpos y₁').1.support := heq_s.symm ▸ hu₁mem
            rw [Finsupp.mem_support_iff, hF_lin y₁ y₁' hy₁recon] at hu₁_in
            simp only [Finsupp.smul_apply, Finsupp.sub_apply, smul_eq_mul, faceBarycenter_apply,
              hu₁mem, ↓reduceIte] at hu₁_in
            exact hu₁_in (by rw [(by linarith [heq₁] :
              (subdivExtMap hAsub pos hpos y₁).1 u₁ - c * (σ₁.1.card : ℝ)⁻¹ = 0), mul_zero])
        have hy'eq := ih _ (hcard ▸ Finset.card_lt_card hsupp_sub) y₁' y₂' rfl hFy'eq
        exact Subtype.ext (by rw [hy₁recon, hy₂recon, ← hc_eq, hy'eq])

private theorem subdivExtMap_surjective (hAsub : Afaces ⊆ M.faces)
    (pos : κ → M.Realization)
    (hpos : ∀ ρ ∈ A', ∃ σ ∈ Afaces, ∀ v ∈ ρ, (pos v).1.support ⊆ σ)
    (hrange : Set.range (affineRealizationMap pos
      (fun ρ hρ => let ⟨σ, hσ, hs⟩ := hpos ρ hρ; ⟨σ, hAsub hσ, hs⟩)) =
      {x : M.Realization | x.1.support ∈ Afaces}) :
    Function.Surjective (subdivExtMap hAsub pos hpos) := by
  suffices h : ∀ n (x : M.Realization), x.1.support.card = n →
      ∃ y, subdivExtMap hAsub pos hpos y = x from fun x => h _ x rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro x hcard
    by_cases hxA : x.1.support ∈ Afaces
    · obtain ⟨a, ha⟩ := hrange.symm.subset hxA
      exact ⟨subdivExtInlMap M Afaces A' pos a,
        (affineRealizationMap_subdivExtPos_inl hAsub pos hpos a).trans ha⟩
    · set σ := x.1.support
      have hσM : σ ∈ M := support_mem M x
      have hσne : σ.Nonempty := M.isRelLowerSet_faces.prop_of_mem hσM
      let σv : {s : Finset ι // s ∈ M.faces ∧ s ∉ Afaces} := ⟨σ, hσM, hxA⟩
      let m : ℝ := σ.inf' hσne fun u => x.1 u
      have hm_le : ∀ u ∈ σ, m ≤ x.1 u := fun u hu => Finset.inf'_le (fun u => x.1 u) hu
      obtain ⟨u₀, hu₀mem, hu₀eq⟩ := Finset.exists_mem_eq_inf' hσne (fun u => x.1 u)
      have hm_pos : 0 < m := by
        dsimp only [m]; rw [hu₀eq]; exact Realization.pos_of_mem_support M x hu₀mem
      have hcard_pos : (0 : ℝ) < (σ.card : ℝ) := Nat.cast_pos.mpr hσne.card_pos
      let c : ℝ := (σ.card : ℝ) * m; have hc_pos : 0 < c := mul_pos hcard_pos hm_pos
      have hsum1 : ∑ u ∈ σ, x.1 u = 1 := Realization.sum_eq_one M x
      have hc_le_one : c ≤ 1 := by
        have := Finset.sum_le_sum fun u hu => hm_le u hu
        rw [Finset.sum_const, nsmul_eq_mul, hsum1] at this; exact this
      by_cases hc1 : c = 1
      · refine ⟨vertex (subdivExtComplex M Afaces A' pos) (Sum.inr σv), Subtype.ext ?_⟩
        rw [subdivExtMap, affineRealizationMap_vertex, subdivExtPos_inr]
        have hsum0 : ∑ u ∈ σ, (x.1 u - m) = 0 := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hsum1]; linarith
        have hm_eq : m = (σ.card : ℝ)⁻¹ := eq_inv_of_mul_eq_one_right hc1
        ext u; dsimp only [σv]; rw [faceBarycenter_apply]
        by_cases hu : u ∈ σ
        · simp only [hu, ↓reduceIte, ← hm_eq]
          have := (Finset.sum_eq_zero_iff_of_nonneg (fun v hv => sub_nonneg.mpr (hm_le v hv))).mp
            hsum0 u hu
          linarith
        · simp only [hu, ↓reduceIte]; exact (Finsupp.notMem_support_iff.mp hu).symm
      · let t : ℝ := 1 - c; have htpos : 0 < t := sub_pos.mpr (lt_of_le_of_ne hc_le_one hc1)
        let z : ι →₀ ℝ := t⁻¹ • (x.1 - c • M.faceBarycenter ⟨σ, hσM⟩)
        have hz_apply : ∀ u, z u = if u ∈ σ then t⁻¹ * (x.1 u - m) else 0 := fun u => by
          simp only [z, Finsupp.smul_apply, Finsupp.sub_apply, smul_eq_mul, faceBarycenter_apply]
          by_cases hu : u ∈ σ
          · simp only [hu, ↓reduceIte, show c * (σ.card : ℝ)⁻¹ = m by
              simp only [c, mul_comm (σ.card : ℝ) m, mul_assoc, mul_inv_cancel₀ hcard_pos.ne',
                mul_one]]
          · simp only [hu, ↓reduceIte, mul_zero, sub_zero, Finsupp.notMem_support_iff.mp hu]
        have hz_supp : z.support ⊆ σ := fun u hu => by
          rw [Finsupp.mem_support_iff, hz_apply] at hu
          by_contra h; simp only [h, ↓reduceIte] at hu; exact hu rfl
        have hz_mem : z ∈ (standardGeometricComplex M).space :=
          mem_realization_of_barycentric hσM (fun u => by
            rw [hz_apply]; split_ifs with hu
            · exact mul_nonneg (inv_nonneg.mpr htpos.le) (sub_nonneg.mpr (hm_le u hu))
            · exact le_rfl) (by
            rw [Finsupp.sum_of_support_subset z hz_supp _ (fun _ _ => rfl)]
            calc ∑ u ∈ σ, z u = ∑ u ∈ σ, t⁻¹ * (x.1 u - m) :=
                  Finset.sum_congr rfl fun u hu => by rw [hz_apply]; simp only [hu, ↓reduceIte]
              _ = t⁻¹ * ((∑ u ∈ σ, x.1 u) - c) := by
                  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
              _ = 1 := by rw [hsum1]; exact inv_mul_cancel₀ htpos.ne') hz_supp
        let zpt : M.Realization := ⟨z, hz_mem⟩
        have hz_ssub : zpt.1.support ⊂ σ :=
          Finset.ssubset_iff_subset_ne.mpr ⟨hz_supp, fun heq => by
            have hu₀_in : u₀ ∈ z.support := heq.symm ▸ hu₀mem
            rw [Finsupp.mem_support_iff, hz_apply] at hu₀_in
            simp only [hu₀mem, ↓reduceIte] at hu₀_in
            dsimp only [m] at hu₀_in; rw [hu₀eq, sub_self, mul_zero] at hu₀_in; exact hu₀_in rfl⟩
        obtain ⟨y', hy'⟩ := ih _ (hcard ▸ Finset.card_lt_card hz_ssub) zpt rfl
        obtain ⟨_, ρ', C', hy'supp, hC'chain, hρ'A', hρ'C'⟩ :=
          support_mem (subdivExtComplex M Afaces A' pos) y'
        have hw_sub : ∀ w ∈ y'.1.support, (subdivExtPos M Afaces pos w).1.support ⊂ σ := fun w hw =>
          Finset.ssubset_of_subset_of_ssubset (hy' ▸ by
            rw [subdivExtMap, support_affineRealizationMap_eq]
            exact Finset.subset_biUnion_of_mem
              (fun v => (subdivExtPos M Afaces pos v).1.support) hw) hz_ssub
        have hC'_le : ∀ σ' ∈ C', σ' ≤ σv := fun σ' hσ' => by
          have hsub := (hw_sub _ (hy'supp ▸
            Finset.mem_union_right _ (Finset.mem_map.mpr ⟨σ', hσ', rfl⟩))).subset
          simp only [Function.Embedding.inr_apply, subdivExtPos_inr, support_faceBarycenter] at hsub
          exact hsub
        have hface : insert (Sum.inr σv) y'.1.support ∈ subdivExtComplex M Afaces A' pos := by
          refine ⟨Finset.insert_nonempty _ _, ρ', insert σv C',
            by rw [hy'supp, Finset.map_insert, Function.Embedding.inr_apply, Finset.union_insert],
            fun a ha b hb hab => ?_, hρ'A', fun hρ'ne σ' hσ' v hv => ?_⟩
          · simp only [Finset.coe_insert, Set.mem_insert_iff] at ha hb
            rcases ha with rfl | ha <;> rcases hb with rfl | hb
            · exact (hab rfl).elim
            · exact Or.inr (hC'_le b hb)
            · exact Or.inl (hC'_le a ha)
            · exact hC'chain ha hb hab
          · rcases Finset.mem_insert.mp hσ' with rfl | hσ'
            · exact (hw_sub _ (hy'supp ▸
                Finset.mem_union_left _ (Finset.mem_map.mpr ⟨v, hv, rfl⟩))).subset
            · exact hρ'C' hρ'ne σ' hσ' v hv
        let yvec : SubdivExtVertex M Afaces κ →₀ ℝ :=
          c • Finsupp.single (Sum.inr σv) 1 + t • y'.1
        have hy_supp : yvec.support ⊆ insert (Sum.inr σv) y'.1.support :=
          Finsupp.support_add.trans (Finset.union_subset
            (Finsupp.support_smul.trans (Finsupp.support_single_subset.trans
              (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _))))
            (Finsupp.support_smul.trans (Finset.subset_insert _ _)))
        have hy_mem : yvec ∈ (standardGeometricComplex (subdivExtComplex M Afaces A' pos)).space :=
          mem_realization_of_barycentric hface (fun w => by
            simp only [yvec, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.single_apply,
              smul_eq_mul]
            exact add_nonneg (by split_ifs <;> positivity)
              (mul_nonneg htpos.le (Realization.nonneg _ y' w)))
          (by
            change (c • Finsupp.single (Sum.inr σv) (1 : ℝ) + t • y'.1).sum (fun _ r => r) = 1
            rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
              Finsupp.sum_smul_index' (fun _ => rfl), Finsupp.sum_smul_index' (fun _ => rfl),
              Finsupp.sum_single_index (h := fun _ r => c • r) (smul_zero c)]
            simp only [smul_eq_mul, ← Finsupp.mul_sum, Realization.sum_eq_one _ y', mul_one, t]
            ring) hy_supp
        refine ⟨⟨yvec, hy_mem⟩, Subtype.ext ?_⟩
        rw [subdivExtMap, affineRealizationMap_val, ← Finsupp.linearCombination_apply]
        change Finsupp.linearCombination ℝ (fun w => (subdivExtPos M Afaces pos w).1) yvec = x.1
        rw [show yvec = c • Finsupp.single (Sum.inr σv) 1 + t • y'.1 from rfl,
          map_add, map_smul, map_smul, Finsupp.linearCombination_single, one_smul,
          Finsupp.linearCombination_apply, show (y'.1.sum fun w r => r • (subdivExtPos M Afaces
            pos w).1) = z from congrArg Subtype.val hy']
        dsimp only [z, σv]
        rw [smul_inv_smul₀ htpos.ne', subdivExtPos_inr, add_sub_cancel]

section SubdivExtHomeo

variable [Finite ι] [Finite κ] (hAsub : Afaces ⊆ M.faces)
  (hAlow : IsRelLowerSet Afaces Finset.Nonempty) (pos : κ → M.Realization)
  (hpos : ∀ ρ ∈ A', ∃ σ ∈ Afaces, ∀ v ∈ ρ, (pos v).1.support ⊆ σ)
  (hinj : Function.Injective (affineRealizationMap pos
    (fun ρ hρ => let ⟨σ, hσ, hs⟩ := hpos ρ hρ; ⟨σ, hAsub hσ, hs⟩)))
  (hrange : Set.range (affineRealizationMap pos
    (fun ρ hρ => let ⟨σ, hσ, hs⟩ := hpos ρ hρ; ⟨σ, hAsub hσ, hs⟩)) =
    {x : M.Realization | x.1.support ∈ Afaces})

/-- **Subdivision Extension Lemma** (Munkres Lemma 7.8 / Rourke--Sanderson Lemma 2.9):
the affine realization map of `subdivExtComplex` is a homeomorphism onto `|M|`. -/
def subdivExtHomeomorph : (subdivExtComplex M Afaces A' pos).Realization ≃ₜ M.Realization :=
  (affineRealizationMap_continuous (subdivExtPos M Afaces pos)
    (subdivExtPos_hpos hAsub pos hpos)).homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (subdivExtMap hAsub pos hpos)
      ⟨subdivExtMap_injective hAsub hAlow pos hpos hinj hrange,
        subdivExtMap_surjective hAsub pos hpos hrange⟩)

/-- The forward map of `subdivExtHomeomorph` is literally `affineRealizationMap subdivExtPos`. -/
@[simp]
theorem subdivExtHomeomorph_apply (y : (subdivExtComplex M Afaces A' pos).Realization) :
    subdivExtHomeomorph hAsub hAlow pos hpos hinj hrange y =
      affineRealizationMap (subdivExtPos M Afaces pos) (subdivExtPos_hpos hAsub pos hpos) y := by
  rfl

/-- On the subcomplex `A'` embedded via `Sum.inl`, `subdivExtHomeomorph` agrees with
`affineRealizationMap pos`. -/
theorem subdivExtHomeomorph_inl (a : A'.Realization) :
    subdivExtHomeomorph hAsub hAlow pos hpos hinj hrange (subdivExtInlMap M Afaces A' pos a) =
      affineRealizationMap pos
        (fun ρ hρ => let ⟨σ, hσ, hs⟩ := hpos ρ hρ; ⟨σ, hAsub hσ, hs⟩) a :=
  affineRealizationMap_subdivExtPos_inl hAsub pos hpos a

end SubdivExtHomeo

end SubdivExtDec

end SubdivisionExtension

/-! ### Section 3: Simplicial Gluing along a Common Full Subcomplex -/

section SimplicialGluing

variable {V₁ V₂ A : Type*}

/-- Vertex type for gluing two complexes along a common subcomplex via `j₁ : A → V₁`,
`j₂ : A → V₂`: all vertices of `V₁` plus the vertices of `V₂` outside the image of `j₂`. -/
abbrev GluedVertex (V₁ V₂ : Type*) {A : Type*} (j₂ : A → V₂) : Type _ :=
  V₁ ⊕ {v : V₂ // v ∉ Set.range j₂}

/-- Canonical injection of `V₁` into `GluedVertex V₁ V₂ j₂`. -/
def glueInl (j₂ : A → V₂) : V₁ → GluedVertex V₁ V₂ j₂ := Sum.inl

/-- Canonical injection of `V₂` into `GluedVertex V₁ V₂ j₂`, identifying `j₂ a` with `j₁ a`. -/
def glueInr (j₁ : A → V₁) (j₂ : A → V₂) (v : V₂) : GluedVertex V₁ V₂ j₂ := by
  classical
  exact if h : v ∈ Set.range j₂ then Sum.inl (j₁ h.choose) else Sum.inr ⟨v, h⟩

theorem glueInl_injective (j₂ : A → V₂) : Function.Injective (glueInl (V₁ := V₁) j₂) :=
  Sum.inl_injective

theorem glueInr_apply_eq (j₁ : A → V₁) {j₂ : A → V₂} (hj₂ : Function.Injective j₂) (a : A) :
    glueInr j₁ j₂ (j₂ a) = Sum.inl (j₁ a) := by
  classical
  have hmem : j₂ a ∈ Set.range j₂ := ⟨a, rfl⟩
  simp only [glueInr, hmem, ↓reduceDIte]
  congr 2; exact hj₂ hmem.choose_spec

theorem glueInr_apply_not_mem (j₁ : A → V₁) (j₂ : A → V₂) {v : V₂} (hv : v ∉ Set.range j₂) :
    glueInr j₁ j₂ v = Sum.inr ⟨v, hv⟩ := by
  classical
  simp only [glueInr, hv, ↓reduceDIte]

theorem glueInr_injective {j₁ : A → V₁} {j₂ : A → V₂}
    (hj₁ : Function.Injective j₁) (hj₂ : Function.Injective j₂) :
    Function.Injective (glueInr j₁ j₂) := fun v w hvw => by
  by_cases hv : v ∈ Set.range j₂ <;> by_cases hw : w ∈ Set.range j₂
  · obtain ⟨a, rfl⟩ := hv; obtain ⟨b, rfl⟩ := hw
    rw [glueInr_apply_eq j₁ hj₂, glueInr_apply_eq j₁ hj₂] at hvw
    exact congrArg j₂ (hj₁ (Sum.inl.inj hvw))
  · obtain ⟨a, rfl⟩ := hv; rw [glueInr_apply_eq j₁ hj₂, glueInr_apply_not_mem j₁ j₂ hw] at hvw
    exact (Sum.inl_ne_inr hvw).elim
  · obtain ⟨b, rfl⟩ := hw; rw [glueInr_apply_not_mem j₁ j₂ hv, glueInr_apply_eq j₁ hj₂] at hvw
    exact (Sum.inr_ne_inl hvw).elim
  · rw [glueInr_apply_not_mem j₁ j₂ hv, glueInr_apply_not_mem j₁ j₂ hw] at hvw
    exact congrArg Subtype.val (Sum.inr.inj hvw)

theorem glueInl_eq_glueInr_iff {j₁ : A → V₁} {j₂ : A → V₂}
    (hj₂ : Function.Injective j₂) (v₁ : V₁) (v₂ : V₂) :
    glueInl j₂ v₁ = glueInr j₁ j₂ v₂ ↔ ∃ a : A, j₁ a = v₁ ∧ j₂ a = v₂ :=
  ⟨fun h => by
    by_cases hv₂ : v₂ ∈ Set.range j₂
    · obtain ⟨a, rfl⟩ := hv₂; rw [glueInl, glueInr_apply_eq j₁ hj₂] at h
      exact ⟨a, (Sum.inl.inj h).symm, rfl⟩
    · rw [glueInl, glueInr_apply_not_mem j₁ j₂ hv₂] at h; exact (Sum.inl_ne_inr h).elim,
   fun ⟨a, h₁, h₂⟩ => h₁ ▸ h₂ ▸ by rw [glueInl, glueInr_apply_eq j₁ hj₂]⟩

private theorem image_face_lower {α β : Type*} [DecidableEq β]
    {K : AbstractSimplicialComplex α} (f : α → β) {σ : Finset α} (hσ : σ ∈ K)
    {ρ' : Finset β} (hρ'sub : ρ' ⊆ σ.image f) (hρ'ne : ρ'.Nonempty) :
    ∃ σ' ∈ K, σ'.image f = ρ' := by
  let σ' := σ.filter fun v => f v ∈ ρ'
  have himg : σ'.image f = ρ' := by
    ext w; simp only [Finset.mem_image, Finset.mem_filter, σ']
    exact ⟨fun ⟨_, ⟨_, hw⟩, h⟩ => h ▸ hw, fun hw =>
      let ⟨v, hv, h⟩ := Finset.mem_image.mp (hρ'sub hw); ⟨v, ⟨hv, h.symm ▸ hw⟩, h⟩⟩
  have hσ'ne : σ'.Nonempty := by
    obtain ⟨w, hw⟩ := hρ'ne; rw [← himg] at hw
    obtain ⟨v, hv, _⟩ := Finset.mem_image.mp hw; exact ⟨v, hv⟩
  exact ⟨σ', K.isRelLowerSet_faces.mem_of_le hσ (Finset.filter_subset _ _) hσ'ne, himg⟩

private theorem exists_preimage_finset_of_subset_range {α β : Type*} [DecidableEq β]
    (j : α → β) {s : Finset β} (hs : ∀ v ∈ s, v ∈ Set.range j) :
    ∃ t : Finset α, t.image j = s := by
  classical
  let f : s → α := fun v => (hs v.1 v.2).choose
  refine ⟨Finset.univ.image f, ?_⟩
  ext v; simp only [Finset.mem_image, Finset.mem_univ, true_and, f]
  exact ⟨fun ⟨_, ⟨⟨w, hw⟩, rfl⟩, h⟩ => h ▸ (hs w hw).choose_spec.symm ▸ hw,
    fun hv => ⟨(hs v hv).choose, ⟨⟨v, hv⟩, rfl⟩, (hs v hv).choose_spec⟩⟩

section GluedComplexDec

variable [DecidableEq V₁] [DecidableEq V₂]

/-- The simplicial complex obtained by gluing `K₁` and `K₂` along a common full subcomplex
identified via `j₁ : A → V₁` and `j₂ : A → V₂`. -/
def gluedComplex (K₁ : AbstractSimplicialComplex V₁) (K₂ : AbstractSimplicialComplex V₂)
    (j₁ : A → V₁) (j₂ : A → V₂) : AbstractSimplicialComplex (GluedVertex V₁ V₂ j₂) where
  faces := {ρ | (∃ σ ∈ K₁, σ.image (glueInl j₂) = ρ) ∨
      (∃ τ ∈ K₂, τ.image (glueInr j₁ j₂) = ρ)}
  isRelLowerSet_faces := by
    rintro ρ (⟨σ, hσ, rfl⟩ | ⟨τ, hτ, rfl⟩)
    · exact ⟨(K₁.isRelLowerSet_faces.prop_of_mem hσ).image _,
        fun _ hsub hne => Or.inl (image_face_lower (glueInl j₂) hσ hsub hne)⟩
    · exact ⟨(K₂.isRelLowerSet_faces.prop_of_mem hτ).image _,
        fun _ hsub hne => Or.inr (image_face_lower (glueInr j₁ j₂) hτ hsub hne)⟩
  singleton_mem := by
    rintro (v₁ | ⟨v₂, hv₂⟩)
    · exact Or.inl ⟨{v₁}, K₁.singleton_mem v₁, by simp [glueInl]⟩
    · exact Or.inr ⟨{v₂}, K₂.singleton_mem v₂, by simp [glueInr_apply_not_mem j₁ j₂ hv₂]⟩

private theorem glue_shift_face {U U' W : Type*} [DecidableEq U] [DecidableEq U'] [DecidableEq W]
    {K : AbstractSimplicialComplex U} {L : AbstractSimplicialComplex U'}
    {j : A → U} {j' : A → U'} (hmap : ∀ s : Finset A, s.image j ∈ K → s.image j' ∈ L)
    (g : U → W) (g' : U' → W) (hgg' : ∀ a, g' (j' a) = g (j a))
    {σ : Finset U} (hσ : σ ∈ K) (hr : ∀ v ∈ σ, v ∈ Set.range j) :
    ∃ τ ∈ L, τ.image g' = σ.image g := by
  obtain ⟨s, hs⟩ := exists_preimage_finset_of_subset_range j hr
  refine ⟨s.image j', hmap s (hs.symm ▸ hσ), ?_⟩
  rw [← hs, Finset.image_image, Finset.image_image]
  exact Finset.image_congr fun a _ => hgg' a

/-- Under `hcompat`, `K₁` embeds as a full subcomplex of `gluedComplex`. -/
theorem image_glueInl_mem_gluedComplex_iff {K₁ : AbstractSimplicialComplex V₁}
    {K₂ : AbstractSimplicialComplex V₂} {j₁ : A → V₁} {j₂ : A → V₂}
    (hj₂ : Function.Injective j₂)
    (hcompat : ∀ s : Finset A, s.image j₁ ∈ K₁ ↔ s.image j₂ ∈ K₂) (σ : Finset V₁) :
    σ.image (glueInl j₂) ∈ gluedComplex K₁ K₂ j₁ j₂ ↔ σ ∈ K₁ := by
  refine ⟨fun h => ?_, fun hσ => Or.inl ⟨σ, hσ, rfl⟩⟩
  rcases h with ⟨σ', hσ', heq⟩ | ⟨τ, hτ, heq⟩
  · rwa [← Finset.image_injective (glueInl_injective j₂) heq]
  · obtain ⟨σ', hσ', hEq⟩ := glue_shift_face (fun s hs => (hcompat s).mpr hs)
      (glueInr j₁ j₂) (glueInl j₂) (fun a => by simp [glueInl, glueInr_apply_eq j₁ hj₂]) hτ
      (fun v₂ hv₂ => by
        obtain ⟨v₁, _, h⟩ := Finset.mem_image.mp (heq ▸ Finset.mem_image_of_mem _ hv₂)
        obtain ⟨a, _, ha₂⟩ := (glueInl_eq_glueInr_iff hj₂ v₁ v₂).mp h; exact ⟨a, ha₂⟩)
    rwa [← Finset.image_injective (glueInl_injective j₂) (hEq.trans heq)]

/-- Under `hcompat`, `K₂` embeds as a full subcomplex of `gluedComplex`. -/
theorem image_glueInr_mem_gluedComplex_iff {K₁ : AbstractSimplicialComplex V₁}
    {K₂ : AbstractSimplicialComplex V₂} {j₁ : A → V₁} {j₂ : A → V₂}
    (hj₁ : Function.Injective j₁) (hj₂ : Function.Injective j₂)
    (hcompat : ∀ s : Finset A, s.image j₁ ∈ K₁ ↔ s.image j₂ ∈ K₂) (τ : Finset V₂) :
    τ.image (glueInr j₁ j₂) ∈ gluedComplex K₁ K₂ j₁ j₂ ↔ τ ∈ K₂ := by
  refine ⟨fun h => ?_, fun hτ => Or.inr ⟨τ, hτ, rfl⟩⟩
  rcases h with ⟨σ, hσ, heq⟩ | ⟨τ', hτ', heq⟩
  · obtain ⟨τ', hτ', hEq⟩ := glue_shift_face (fun s hs => (hcompat s).mp hs)
      (glueInl j₂) (glueInr j₁ j₂) (fun a => by simp [glueInl, glueInr_apply_eq j₁ hj₂]) hσ
      (fun v₁ hv₁ => by
        obtain ⟨v₂, _, h⟩ := Finset.mem_image.mp (heq ▸ Finset.mem_image_of_mem _ hv₁)
        obtain ⟨a, ha₁, _⟩ := (glueInl_eq_glueInr_iff hj₂ v₁ v₂).mp h.symm; exact ⟨a, ha₁⟩)
    rwa [← Finset.image_injective (glueInr_injective hj₁ hj₂) (hEq.trans heq)]
  · rwa [← Finset.image_injective (glueInr_injective hj₁ hj₂) heq]

/-- `gluedComplex` preserves any common face-cardinality bound of `K₁` and `K₂`. -/
theorem gluedComplex_card_le {K₁ : AbstractSimplicialComplex V₁}
    {K₂ : AbstractSimplicialComplex V₂} (j₁ : A → V₁) (j₂ : A → V₂) {dim : ℕ}
    (h₁ : ∀ σ ∈ K₁, σ.card ≤ dim + 1) (h₂ : ∀ τ ∈ K₂, τ.card ≤ dim + 1) :
    ∀ ρ ∈ gluedComplex K₁ K₂ j₁ j₂, ρ.card ≤ dim + 1 := by
  rintro ρ (⟨σ, hσ, rfl⟩ | ⟨τ, hτ, rfl⟩)
  · exact Finset.card_image_le.trans (h₁ σ hσ)
  · exact Finset.card_image_le.trans (h₂ τ hτ)

/-- Simplicial inclusion of `K₁` into `gluedComplex`. -/
def glueInlSimplicialMap (K₁ : AbstractSimplicialComplex V₁) (K₂ : AbstractSimplicialComplex V₂)
    (j₁ : A → V₁) (j₂ : A → V₂) :
    PreAbstractSimplicialComplex.SimplicialMap K₁.toPreAbstractSimplicialComplex
      (gluedComplex K₁ K₂ j₁ j₂).toPreAbstractSimplicialComplex where
  toFun := glueInl j₂
  map_face' σ hσ := Or.inl ⟨σ, hσ, rfl⟩

/-- Simplicial inclusion of `K₂` into `gluedComplex`. -/
def glueInrSimplicialMap (K₁ : AbstractSimplicialComplex V₁) (K₂ : AbstractSimplicialComplex V₂)
    (j₁ : A → V₁) (j₂ : A → V₂) :
    PreAbstractSimplicialComplex.SimplicialMap K₂.toPreAbstractSimplicialComplex
      (gluedComplex K₁ K₂ j₁ j₂).toPreAbstractSimplicialComplex where
  toFun := glueInr j₁ j₂
  map_face' τ hτ := Or.inr ⟨τ, hτ, rfl⟩

/-- Canonical continuous embedding `|K₁| → |gluedComplex|`. -/
def glueMapLeft (K₁ : AbstractSimplicialComplex V₁) (K₂ : AbstractSimplicialComplex V₂)
    (j₁ : A → V₁) (j₂ : A → V₂) : K₁.Realization → (gluedComplex K₁ K₂ j₁ j₂).Realization :=
  (glueInlSimplicialMap K₁ K₂ j₁ j₂).realizationMap

/-- Canonical continuous embedding `|K₂| → |gluedComplex|`. -/
def glueMapRight (K₁ : AbstractSimplicialComplex V₁) (K₂ : AbstractSimplicialComplex V₂)
    (j₁ : A → V₁) (j₂ : A → V₂) : K₂.Realization → (gluedComplex K₁ K₂ j₁ j₂).Realization :=
  (glueInrSimplicialMap K₁ K₂ j₁ j₂).realizationMap

section GlueMapProps

variable (K₁ : AbstractSimplicialComplex V₁) (K₂ : AbstractSimplicialComplex V₂)
  (j₁ : A → V₁) (j₂ : A → V₂)

@[simp]
theorem glueMapLeft_val (x : K₁.Realization) :
    (glueMapLeft K₁ K₂ j₁ j₂ x : GluedVertex V₁ V₂ j₂ →₀ ℝ) = Finsupp.mapDomain (glueInl j₂) x.1 :=
  (glueInlSimplicialMap K₁ K₂ j₁ j₂).realizationMap_val x

@[simp]
theorem glueMapRight_val (x : K₂.Realization) :
    (glueMapRight K₁ K₂ j₁ j₂ x : GluedVertex V₁ V₂ j₂ →₀ ℝ) =
      Finsupp.mapDomain (glueInr j₁ j₂) x.1 :=
  (glueInrSimplicialMap K₁ K₂ j₁ j₂).realizationMap_val x

theorem glueMapLeft_continuous : Continuous (glueMapLeft K₁ K₂ j₁ j₂) :=
  (glueInlSimplicialMap K₁ K₂ j₁ j₂).realizationMap.continuous

theorem glueMapRight_continuous : Continuous (glueMapRight K₁ K₂ j₁ j₂) :=
  (glueInrSimplicialMap K₁ K₂ j₁ j₂).realizationMap.continuous

theorem glueMapLeft_injective : Function.Injective (glueMapLeft K₁ K₂ j₁ j₂) :=
  ((glueInlSimplicialMap K₁ K₂ j₁ j₂).realizationMap_injective_iff).mpr (glueInl_injective j₂)

theorem glueMapLeft_isClosedEmbedding [Finite V₁] :
    Topology.IsClosedEmbedding (glueMapLeft K₁ K₂ j₁ j₂) :=
  (glueMapLeft_continuous K₁ K₂ j₁ j₂).isClosedEmbedding (glueMapLeft_injective K₁ K₂ j₁ j₂)

end GlueMapProps

theorem glueMapRight_injective (K₁ : AbstractSimplicialComplex V₁)
    (K₂ : AbstractSimplicialComplex V₂) {j₁ : A → V₁} {j₂ : A → V₂}
    (hj₁ : Function.Injective j₁) (hj₂ : Function.Injective j₂) :
    Function.Injective (glueMapRight K₁ K₂ j₁ j₂) :=
  ((glueInrSimplicialMap K₁ K₂ j₁ j₂).realizationMap_injective_iff).mpr
    (glueInr_injective hj₁ hj₂)

theorem glueMapRight_isClosedEmbedding [Finite V₂] (K₁ : AbstractSimplicialComplex V₁)
    (K₂ : AbstractSimplicialComplex V₂) {j₁ : A → V₁} {j₂ : A → V₂}
    (hj₁ : Function.Injective j₁) (hj₂ : Function.Injective j₂) :
    Topology.IsClosedEmbedding (glueMapRight K₁ K₂ j₁ j₂) :=
  (glueMapRight_continuous K₁ K₂ j₁ j₂).isClosedEmbedding
    (glueMapRight_injective K₁ K₂ hj₁ hj₂)

/-- `glueMapLeft` and `glueMapRight` agree on vertices of `A`. -/
theorem glueMapLeft_vertex_eq_glueMapRight_vertex (K₁ : AbstractSimplicialComplex V₁)
    (K₂ : AbstractSimplicialComplex V₂) (j₁ : A → V₁) {j₂ : A → V₂}
    (hj₂ : Function.Injective j₂) (a : A) :
    glueMapLeft K₁ K₂ j₁ j₂ (K₁.vertex (j₁ a)) =
      glueMapRight K₁ K₂ j₁ j₂ (K₂.vertex (j₂ a)) := by
  apply Subtype.ext
  rw [glueMapLeft_val, glueMapRight_val, vertex_val, vertex_val,
    Finsupp.mapDomain_single, Finsupp.mapDomain_single, glueInl, glueInr_apply_eq j₁ hj₂]

private theorem mapDomain_comap_eq {α β : Type*} [DecidableEq β]
    {f : α → β} (hf : Function.Injective f) {σ : Finset α} (z : StandardSimplex (σ.image f)) :
    Finsupp.mapDomain f (StandardSimplex.comap (f := ⟨f, hf⟩) z).1 = z.1 := by
  rw [StandardSimplex.comap_val]
  exact Finsupp.mapDomain_comapDomain f hf z.1 fun w hw =>
    let ⟨v, _, hv⟩ := Finset.mem_image.mp (StandardSimplex.support_subset z hw); ⟨v, hv⟩

/-- Every point of `|gluedComplex|` lies in the image of `glueMapLeft` or `glueMapRight`. -/
theorem mem_range_glueMapLeft_or_right (K₁ : AbstractSimplicialComplex V₁)
    (K₂ : AbstractSimplicialComplex V₂) {j₁ : A → V₁} {j₂ : A → V₂}
    (hj₁ : Function.Injective j₁) (hj₂ : Function.Injective j₂)
    (z : (gluedComplex K₁ K₂ j₁ j₂).Realization) :
    z ∈ Set.range (glueMapLeft K₁ K₂ j₁ j₂) ∨ z ∈ Set.range (glueMapRight K₁ K₂ j₁ j₂) := by
  rcases support_mem (gluedComplex K₁ K₂ j₁ j₂) z with ⟨σ, hσ, heq⟩ | ⟨τ, hτ, heq⟩
  · left
    let z' : StandardSimplex (σ.image (glueInl j₂)) :=
      ⟨z.1, heq ▸ by simpa only [carrier_val] using mem_convexHull_carrier _ z⟩
    exact ⟨faceInclusion K₁ ⟨σ, hσ⟩ (StandardSimplex.comap (f := ⟨glueInl j₂,
      glueInl_injective j₂⟩) z'), Subtype.ext (by
        rw [glueMapLeft_val, faceInclusion_val, mapDomain_comap_eq (glueInl_injective j₂) z'])⟩
  · right
    let z' : StandardSimplex (τ.image (glueInr j₁ j₂)) :=
      ⟨z.1, heq ▸ by simpa only [carrier_val] using mem_convexHull_carrier _ z⟩
    exact ⟨faceInclusion K₂ ⟨τ, hτ⟩ (StandardSimplex.comap (f := ⟨glueInr j₁ j₂,
      glueInr_injective hj₁ hj₂⟩) z'), Subtype.ext (by
        rw [glueMapRight_val, faceInclusion_val,
          mapDomain_comap_eq (glueInr_injective hj₁ hj₂) z'])⟩

section GluedMapTheorems

variable {B : Type*} {K₁ : AbstractSimplicialComplex V₁} {K₂ : AbstractSimplicialComplex V₂}
  {j₁ : A → V₁} {j₂ : A → V₂}

/-- Pasted map on `|gluedComplex|` constructed from `f₁ : |K₁| → B` and `f₂ : |K₂| → B`. -/
def gluedMap (hj₁ : Function.Injective j₁) (hj₂ : Function.Injective j₂)
    (f₁ : K₁.Realization → B) (f₂ : K₂.Realization → B)
    (z : (gluedComplex K₁ K₂ j₁ j₂).Realization) : B := by
  classical
  exact if h : z ∈ Set.range (glueMapLeft K₁ K₂ j₁ j₂) then f₁ h.choose
    else f₂ ((mem_range_glueMapLeft_or_right K₁ K₂ hj₁ hj₂ z).resolve_left h).choose

/-- `gluedMap` restricts to `f₁` along `glueMapLeft`. -/
@[simp]
theorem gluedMap_glueMapLeft (hj₁ : Function.Injective j₁) (hj₂ : Function.Injective j₂)
    (f₁ : K₁.Realization → B) (f₂ : K₂.Realization → B) (x₁ : K₁.Realization) :
    gluedMap hj₁ hj₂ f₁ f₂ (glueMapLeft K₁ K₂ j₁ j₂ x₁) = f₁ x₁ := by
  classical
  have hmem : glueMapLeft K₁ K₂ j₁ j₂ x₁ ∈ Set.range (glueMapLeft K₁ K₂ j₁ j₂) := ⟨x₁, rfl⟩
  simp only [gluedMap, hmem, ↓reduceDIte]
  exact congrArg f₁ (glueMapLeft_injective K₁ K₂ j₁ j₂ hmem.choose_spec)

/-- `gluedMap` restricts to `f₂` along `glueMapRight`, assuming `f₁` and `f₂` agree on the common
subcomplex. -/
theorem gluedMap_glueMapRight (hj₁ : Function.Injective j₁) (hj₂ : Function.Injective j₂)
    (f₁ : K₁.Realization → B) (f₂ : K₂.Realization → B)
    (hagree : ∀ x₁ x₂, glueMapLeft K₁ K₂ j₁ j₂ x₁ = glueMapRight K₁ K₂ j₁ j₂ x₂ → f₁ x₁ = f₂ x₂)
    (x₂ : K₂.Realization) :
    gluedMap hj₁ hj₂ f₁ f₂ (glueMapRight K₁ K₂ j₁ j₂ x₂) = f₂ x₂ := by
  classical
  by_cases hmem : glueMapRight K₁ K₂ j₁ j₂ x₂ ∈ Set.range (glueMapLeft K₁ K₂ j₁ j₂)
  · simp only [gluedMap, hmem, ↓reduceDIte]; exact hagree hmem.choose x₂ hmem.choose_spec
  · simp only [gluedMap, hmem, ↓reduceDIte]
    have hspec := ((mem_range_glueMapLeft_or_right K₁ K₂ hj₁ hj₂
      (glueMapRight K₁ K₂ j₁ j₂ x₂)).resolve_left hmem).choose_spec
    exact congrArg f₂ (glueMapRight_injective K₁ K₂ hj₁ hj₂ hspec)

private theorem gluedMap_continuous_face [TopologicalSpace B] {U : Type*}
    {K : AbstractSimplicialComplex U} {g : U → GluedVertex V₁ V₂ j₂} (hg : Function.Injective g)
    (m : K.Realization → (gluedComplex K₁ K₂ j₁ j₂).Realization)
    (hm : ∀ x, (m x : GluedVertex V₁ V₂ j₂ →₀ ℝ) = Finsupp.mapDomain g x.1)
    {F : (gluedComplex K₁ K₂ j₁ j₂).Realization → B} {f : K.Realization → B}
    (hf : Continuous f) (heq : ∀ x, F (m x) = f x)
    {σ : Finset U} (hσ : σ ∈ K) (hmem : σ.image g ∈ gluedComplex K₁ K₂ j₁ j₂) :
    Continuous (F ∘ faceInclusion (gluedComplex K₁ K₂ j₁ j₂) ⟨σ.image g, hmem⟩) := by
  have hfactor : F ∘ faceInclusion (gluedComplex K₁ K₂ j₁ j₂) ⟨σ.image g, hmem⟩ =
      f ∘ faceInclusion K ⟨σ, hσ⟩ ∘ fun z => StandardSimplex.comap (f := ⟨g, hg⟩) z :=
    funext fun z => by
      have hpt : faceInclusion (gluedComplex K₁ K₂ j₁ j₂) ⟨σ.image g, hmem⟩ z =
          m (faceInclusion K ⟨σ, hσ⟩ (StandardSimplex.comap (f := ⟨g, hg⟩) z)) :=
        Subtype.ext (by rw [faceInclusion_val, hm, faceInclusion_val, mapDomain_comap_eq hg z])
      simp only [Function.comp_apply, hpt, heq]
  exact hfactor ▸ hf.comp ((continuous_faceInclusion K ⟨σ, hσ⟩).comp
    (StandardSimplex.continuous_comap ⟨g, hg⟩))

/-- `gluedMap` is continuous whenever `f₁` and `f₂` are continuous and agree on the common
subcomplex. -/
theorem gluedMap_continuous [TopologicalSpace B]
    (hj₁ : Function.Injective j₁) (hj₂ : Function.Injective j₂)
    {f₁ : K₁.Realization → B} {f₂ : K₂.Realization → B}
    (hf₁ : Continuous f₁) (hf₂ : Continuous f₂)
    (hagree : ∀ x₁ x₂, glueMapLeft K₁ K₂ j₁ j₂ x₁ = glueMapRight K₁ K₂ j₁ j₂ x₂ → f₁ x₁ = f₂ x₂) :
    Continuous (gluedMap hj₁ hj₂ f₁ f₂) := by
  refine continuous_iff_faceInclusion.mpr fun ⟨ρ, hρ⟩ => ?_
  rcases hρ with ⟨σ, hσ, rfl⟩ | ⟨τ, hτ, rfl⟩
  · exact gluedMap_continuous_face (glueInl_injective j₂) (glueMapLeft K₁ K₂ j₁ j₂)
      (glueMapLeft_val K₁ K₂ j₁ j₂) hf₁ (gluedMap_glueMapLeft hj₁ hj₂ f₁ f₂) hσ
      (Or.inl ⟨σ, hσ, rfl⟩)
  · exact gluedMap_continuous_face (glueInr_injective hj₁ hj₂) (glueMapRight K₁ K₂ j₁ j₂)
      (glueMapRight_val K₁ K₂ j₁ j₂) hf₂ (gluedMap_glueMapRight hj₁ hj₂ f₁ f₂ hagree) hτ
      (Or.inr ⟨τ, hτ, rfl⟩)

end GluedMapTheorems

private theorem transfer_realization_of_support_subset_range
    {U U' W : Type*} [DecidableEq U] [DecidableEq U']
    {K : AbstractSimplicialComplex U} {L : AbstractSimplicialComplex U'}
    {j : A → U} {j' : A → U'} (hj : Function.Injective j) (hj' : Function.Injective j')
    (hmap : ∀ s : Finset A, s.image j ∈ K → s.image j' ∈ L)
    (g : U → W) (g' : U' → W) (hgg' : ∀ a, g (j a) = g' (j' a))
    {x : K.Realization} (hx : ∀ v ∈ x.1.support, v ∈ Set.range j) :
    ∃ y : L.Realization, Finsupp.mapDomain g' y.1 = Finsupp.mapDomain g x.1 := by
  classical
  obtain ⟨s, hs⟩ := exists_preimage_finset_of_subset_range j hx
  have hsL : s.image j' ∈ L := hmap s (hs.symm ▸ support_mem K x)
  let a_vec : A →₀ ℝ := Finsupp.comapDomain j x.1 hj.injOn
  let y_vec : U' →₀ ℝ := Finsupp.mapDomain j' a_vec
  have ha_map : Finsupp.mapDomain j a_vec = x.1 := Finsupp.mapDomain_comapDomain j hj x.1 hx
  have hy_mem : y_vec ∈ (standardGeometricComplex L).space :=
    mem_realization_of_barycentric hsL (fun w => by
      by_cases hw' : w ∈ Set.range j'
      · obtain ⟨a, rfl⟩ := hw'
        rw [show y_vec (j' a) = a_vec a from Finsupp.mapDomain_apply_of_injective hj' a_vec a]
        simpa [a_vec] using Realization.nonneg K x (j a)
      · rw [show y_vec w = 0 from Finsupp.mapDomain_of_notMem_range a_vec w hw'])
    (by
      rw [show y_vec.sum (fun _ r => r) = a_vec.sum (fun _ r => r) from
        Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)]
      have hsum := Realization.sum_eq_one K x
      rwa [← ha_map, Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)] at hsum)
    (fun w hw => by
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hw)
      apply Finset.mem_image_of_mem j'
      have hja : j a ∈ x.1.support := by
        rw [Finsupp.mem_support_iff] at ha ⊢; simpa [a_vec] using ha
      obtain ⟨a', ha', haeq⟩ := Finset.mem_image.mp (hs.symm ▸ hja); rwa [← hj haeq])
  refine ⟨⟨y_vec, hy_mem⟩, ?_⟩
  change Finsupp.mapDomain g' (Finsupp.mapDomain j' a_vec) = Finsupp.mapDomain g x.1
  rw [← ha_map, ← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
  congr 1; funext a; exact (hgg' a).symm

/-- `gluedMap` is injective when `f₁` and `f₂` are injective, agree on `A`, and separate points of
`K₁ \ A` from points of `K₂ \ A`. -/
theorem gluedMap_injective {B : Type*} {K₁ : AbstractSimplicialComplex V₁}
    {K₂ : AbstractSimplicialComplex V₂} {j₁ : A → V₁} {j₂ : A → V₂}
    (hj₁ : Function.Injective j₁) (hj₂ : Function.Injective j₂)
    (hcompat : ∀ s : Finset A, s.image j₁ ∈ K₁ ↔ s.image j₂ ∈ K₂)
    {f₁ : K₁.Realization → B} {f₂ : K₂.Realization → B}
    (hf₁ : Function.Injective f₁) (hf₂ : Function.Injective f₂)
    (hagree : ∀ x₁ x₂, glueMapLeft K₁ K₂ j₁ j₂ x₁ = glueMapRight K₁ K₂ j₁ j₂ x₂ → f₁ x₁ = f₂ x₂)
    (hdisj : ∀ (x₁ : K₁.Realization) (x₂ : K₂.Realization),
      (∃ v ∈ x₁.1.support, v ∉ Set.range j₁) →
      (∃ w ∈ x₂.1.support, w ∉ Set.range j₂) → f₁ x₁ ≠ f₂ x₂) :
    Function.Injective (gluedMap hj₁ hj₂ f₁ f₂) := by
  have hcross : ∀ (x₁ : K₁.Realization) (y₂ : K₂.Realization),
      f₁ x₁ = f₂ y₂ → glueMapLeft K₁ K₂ j₁ j₂ x₁ = glueMapRight K₁ K₂ j₁ j₂ y₂ := by
    intro x₁ y₂ hfeq
    by_cases hx₁ : ∃ v ∈ x₁.1.support, v ∉ Set.range j₁
    · by_cases hy₂ : ∃ w ∈ y₂.1.support, w ∉ Set.range j₂
      · exact (hdisj x₁ y₂ hx₁ hy₂ hfeq).elim
      · push Not at hy₂
        obtain ⟨x₂, hx₂⟩ := transfer_realization_of_support_subset_range hj₂ hj₁
          (fun s hs => (hcompat s).mpr hs) (glueInr j₁ j₂) (glueInl j₂)
          (fun a => by simp [glueInl, glueInr_apply_eq j₁ hj₂]) hy₂
        have hgl : glueMapLeft K₁ K₂ j₁ j₂ x₂ = glueMapRight K₁ K₂ j₁ j₂ y₂ := Subtype.ext
          ((glueMapLeft_val K₁ K₂ j₁ j₂ x₂).trans
            (hx₂.trans (glueMapRight_val K₁ K₂ j₁ j₂ y₂).symm))
        exact hgl ▸ congrArg (glueMapLeft K₁ K₂ j₁ j₂) (hf₁ (hfeq.trans (hagree x₂ y₂ hgl).symm))
    · push Not at hx₁
      obtain ⟨y₁, hy₁⟩ := transfer_realization_of_support_subset_range hj₁ hj₂
        (fun s hs => (hcompat s).mp hs) (glueInl j₂) (glueInr j₁ j₂)
        (fun a => by simp [glueInl, glueInr_apply_eq j₁ hj₂]) hx₁
      have hgl : glueMapLeft K₁ K₂ j₁ j₂ x₁ = glueMapRight K₁ K₂ j₁ j₂ y₁ := Subtype.ext
        ((glueMapLeft_val K₁ K₂ j₁ j₂ x₁).trans
          (hy₁.symm.trans (glueMapRight_val K₁ K₂ j₁ j₂ y₁).symm))
      exact hgl.trans (congrArg (glueMapRight K₁ K₂ j₁ j₂)
        (hf₂ ((hagree x₁ y₁ hgl).symm.trans hfeq)))
  intro z₁ z₂ hz
  rcases mem_range_glueMapLeft_or_right K₁ K₂ hj₁ hj₂ z₁ with ⟨x₁, rfl⟩ | ⟨y₁, rfl⟩ <;>
  rcases mem_range_glueMapLeft_or_right K₁ K₂ hj₁ hj₂ z₂ with ⟨x₂, rfl⟩ | ⟨y₂, rfl⟩
  · exact congrArg (glueMapLeft K₁ K₂ j₁ j₂) (hf₁ (by simpa using hz))
  · exact hcross x₁ y₂ (by simpa [gluedMap_glueMapRight hj₁ hj₂ f₁ f₂ hagree] using hz)
  · exact (hcross x₂ y₁
      (by simpa [gluedMap_glueMapRight hj₁ hj₂ f₁ f₂ hagree] using hz.symm)).symm
  · exact congrArg (glueMapRight K₁ K₂ j₁ j₂)
      (hf₂ (by simpa [gluedMap_glueMapRight hj₁ hj₂ f₁ f₂ hagree] using hz))

section StarDisjoint

variable {K₁ : AbstractSimplicialComplex V₁} {K₂ : AbstractSimplicialComplex V₂}
  {j₁ : A → V₁} {j₂ : A → V₂} (hj₂ : Function.Injective j₂)
  (hcompat : ∀ s : Finset A, s.image j₁ ∈ K₁ ↔ s.image j₂ ∈ K₂)
  (hsep : ∀ σ ∈ K₁, ∀ τ ∈ K₂,
    (∃ v ∈ σ, v ∉ Set.range j₁) → (∃ w ∈ τ, w ∉ Set.range j₂) →
    Disjoint (σ.image (glueInl j₂)) (τ.image (glueInr j₁ j₂)))

include hj₂ hcompat hsep

/-- If no face of `K₁` meeting `V₁ \ range j₁` shares a vertex with any face of `K₂` meeting
`V₂ \ range j₂`, then any two faces of `gluedComplex` sharing a vertex both come from `K₁` or both
come from `K₂`. -/
theorem gluedComplex_star_disjoint {ρ₁ ρ₂ : Finset (GluedVertex V₁ V₂ j₂)}
    (hρ₁ : ρ₁ ∈ gluedComplex K₁ K₂ j₁ j₂) (hρ₂ : ρ₂ ∈ gluedComplex K₁ K₂ j₁ j₂)
    (hshare : ∃ u, u ∈ ρ₁ ∧ u ∈ ρ₂) :
    ((∃ σ₁ ∈ K₁, σ₁.image (glueInl j₂) = ρ₁) ∧ (∃ σ₂ ∈ K₁, σ₂.image (glueInl j₂) = ρ₂)) ∨
    ((∃ τ₁ ∈ K₂, τ₁.image (glueInr j₁ j₂) = ρ₁) ∧
      (∃ τ₂ ∈ K₂, τ₂.image (glueInr j₁ j₂) = ρ₂)) := by
  have hshift₁ : ∀ σ ∈ K₁, (∀ v ∈ σ, v ∈ Set.range j₁) →
      ∃ τ ∈ K₂, τ.image (glueInr j₁ j₂) = σ.image (glueInl j₂) := fun σ hσ hr =>
    glue_shift_face (fun s hs => (hcompat s).mp hs) (glueInl j₂) (glueInr j₁ j₂)
      (fun a => by simp [glueInl, glueInr_apply_eq j₁ hj₂]) hσ hr
  have hshift₂ : ∀ τ ∈ K₂, (∀ w ∈ τ, w ∈ Set.range j₂) →
      ∃ σ ∈ K₁, σ.image (glueInl j₂) = τ.image (glueInr j₁ j₂) := fun τ hτ hr =>
    glue_shift_face (fun s hs => (hcompat s).mpr hs) (glueInr j₁ j₂) (glueInl j₂)
      (fun a => by simp [glueInl, glueInr_apply_eq j₁ hj₂]) hτ hr
  rcases hρ₁ with ⟨σ₁, hσ₁, rfl⟩ | ⟨τ₁, hτ₁, rfl⟩ <;>
  rcases hρ₂ with ⟨σ₂, hσ₂, rfl⟩ | ⟨τ₂, hτ₂, rfl⟩
  · exact Or.inl ⟨⟨σ₁, hσ₁, rfl⟩, ⟨σ₂, hσ₂, rfl⟩⟩
  · by_cases h1 : ∃ v ∈ σ₁, v ∉ Set.range j₁
    · by_cases h2 : ∃ w ∈ τ₂, w ∉ Set.range j₂
      · obtain ⟨u, hu₁, hu₂⟩ := hshare
        exact (Finset.disjoint_left.mp (hsep σ₁ hσ₁ τ₂ hτ₂ h1 h2) hu₁ hu₂).elim
      · push Not at h2; exact Or.inl ⟨⟨σ₁, hσ₁, rfl⟩, hshift₂ τ₂ hτ₂ h2⟩
    · push Not at h1; exact Or.inr ⟨hshift₁ σ₁ hσ₁ h1, ⟨τ₂, hτ₂, rfl⟩⟩
  · by_cases h1 : ∃ w ∈ τ₁, w ∉ Set.range j₂
    · by_cases h2 : ∃ v ∈ σ₂, v ∉ Set.range j₁
      · obtain ⟨u, hu₁, hu₂⟩ := hshare
        exact (Finset.disjoint_left.mp (hsep σ₂ hσ₂ τ₁ hτ₁ h2 h1) hu₂ hu₁).elim
      · push Not at h2; exact Or.inr ⟨⟨τ₁, hτ₁, rfl⟩, hshift₁ σ₂ hσ₂ h2⟩
    · push Not at h1; exact Or.inl ⟨hshift₂ τ₁ hτ₁ h1, ⟨σ₂, hσ₂, rfl⟩⟩
  · exact Or.inr ⟨⟨τ₁, hτ₁, rfl⟩, ⟨τ₂, hτ₂, rfl⟩⟩

/-- Point-sharing corollary of `gluedComplex_star_disjoint`: if two faces of `gluedComplex` share a
point in `Realization`, then either both come from `K₁` or both come from `K₂`. -/
theorem gluedComplex_star_disjoint_of_point {ρ₁ ρ₂ : Finset (GluedVertex V₁ V₂ j₂)}
    (hρ₁ : ρ₁ ∈ gluedComplex K₁ K₂ j₁ j₂) (hρ₂ : ρ₂ ∈ gluedComplex K₁ K₂ j₁ j₂)
    (b₁ : StandardSimplex ρ₁) (b₂ : StandardSimplex ρ₂)
    (hb : (b₁ : GluedVertex V₁ V₂ j₂ →₀ ℝ) = b₂) :
    ((∃ σ₁ ∈ K₁, σ₁.image (glueInl j₂) = ρ₁) ∧ (∃ σ₂ ∈ K₁, σ₂.image (glueInl j₂) = ρ₂)) ∨
    ((∃ τ₁ ∈ K₂, τ₁.image (glueInr j₁ j₂) = ρ₁) ∧
      (∃ τ₂ ∈ K₂, τ₂.image (glueInr j₁ j₂) = ρ₂)) := by
  obtain ⟨u, hu⟩ : b₁.1.support.Nonempty := Finsupp.support_nonempty_iff.mpr fun h0 => by
    have hs := StandardSimplex.sum_eq_one b₁; rw [h0] at hs; simp at hs
  exact gluedComplex_star_disjoint hj₂ hcompat hsep hρ₁ hρ₂
    ⟨u, StandardSimplex.support_subset b₁ hu, StandardSimplex.support_subset b₂ (hb ▸ hu)⟩

end StarDisjoint

end GluedComplexDec

end SimplicialGluing

/-! ### Section 4: Relabeling helper -/

section Relabel

universe u v

/-- Relabel any finite triangulation `e : |K| ≃ₜ B` so that the vertex type lives in the same
universe `u` as `B`, preserving the face-cardinality bound `σ.card ≤ dim + 1`. -/
theorem relabel_triangulation_ulift {V : Type v} [Finite V]
    {B : Type u} [TopologicalSpace B] {dim : ℕ}
    (K : AbstractSimplicialComplex V) (hKdim : ∀ σ ∈ K, σ.card ≤ dim + 1)
    (e : K.Realization ≃ₜ B) :
    ∃ (W : Type u) (_ : Fintype W) (_ : DecidableEq W) (L : AbstractSimplicialComplex W),
      (∀ σ ∈ L, σ.card ≤ dim + 1) ∧ Nonempty (L.Realization ≃ₜ B) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let W : Type u := ULift.{u} (Fin (Fintype.card V))
  let eqv : V ≃ W := (Fintype.equivFin V).trans Equiv.ulift.symm
  let L : AbstractSimplicialComplex W :=
    { faces := (K.toPreAbstractSimplicialComplex.map eqv).faces
      isRelLowerSet_faces := (K.toPreAbstractSimplicialComplex.map eqv).isRelLowerSet_faces
      singleton_mem := fun w =>
        PreAbstractSimplicialComplex.mem_map_iff.mpr ⟨{eqv.symm w}, K.singleton_mem _, by simp⟩ }
  let φ : PreAbstractSimplicialComplex.SimplicialMap K.toPreAbstractSimplicialComplex
      L.toPreAbstractSimplicialComplex :=
    ⟨eqv, fun σ hσ => PreAbstractSimplicialComplex.mem_map_iff.mpr ⟨σ, hσ, rfl⟩⟩
  let ψ : PreAbstractSimplicialComplex.SimplicialMap L.toPreAbstractSimplicialComplex
      K.toPreAbstractSimplicialComplex :=
    ⟨eqv.symm, fun τ hτ => let ⟨σ, hσ, h⟩ := PreAbstractSimplicialComplex.mem_map_iff.mp hτ
      h ▸ by simpa [Finset.image_image] using hσ⟩
  exact ⟨W, inferInstance, inferInstance, L, fun τ hτ =>
    let ⟨σ, hσ, h⟩ := PreAbstractSimplicialComplex.mem_map_iff.mp hτ
    h ▸ Finset.card_image_le.trans (hKdim σ hσ),
    ⟨(φ.realizationHomeomorph ψ
      (DFunLike.ext _ _ fun v => by simp [φ, ψ])
      (DFunLike.ext _ _ fun w => by simp [φ, ψ])).symm.trans e⟩⟩

end Relabel

end PaperLib.Geometry.Orbifold
