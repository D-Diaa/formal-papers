module

public import PaperLib.Optimization.LatticeFree.Planar

import PaperLib.Optimization.LatticeFree.CornerRay
import PaperLib.Optimization.LatticeFree.PlanarQuadFacet

/-!
# Planar Extremality Characterization and Density of Extreme CCGFs

Cornuéjols–Margot extremality characterizations for maximal $(b + \mathbb{Z}^2)$-free planar
triangles and quadrilaterals, single-facet tilt perturbation of maximal $(b + \mathbb{Z}^2)$-free
quadrilaterals, and density of extreme continuous cut-generating functions in the set of minimal
continuous cut-generating functions on `Fin 2 → ℝ`:

1. **Maximal planar triangle extremality**: every maximal `(affineLattice b)`-free triangle
   (`IsFullDimSimplex K`) in `Fin 2 → ℝ` with `0 ∈ interior K` induces an extreme continuous CGF
   `gauge K` (`isExtremeCCGF_gauge_of_isFullDimSimplex_planar`).
2. **Maximal planar quadrilateral extremality**: on a maximal `(affineLattice b)`-free ordered
   planar quadrilateral `K` with vertices `r : Fin 4 → Fin 2 → ℝ`, every lattice point on a closed
   edge `[r i, r (i + 1)]` lies strictly in the open edge
   (`IsOrderedPlanarQuad.mem_openSegment_of_maximalLatticeFree`), and when `0 ∈ interior K`,
   `gauge K` is an extreme continuous CGF if and only if the alternating edge-ratio condition
   `HasAlternatingQuadRatio r w` fails (`isExtremeCCGF_gauge_of_isPlanarQuad_iff`).
3. **Single-facet tilt perturbation and planar density**: tilting one facet of a maximal
   `(affineLattice b)`-free planar quadrilateral around its unique edge lattice point yields an
   arbitrarily close extreme maximal `(affineLattice b)`-free planar quadrilateral
   (`exists_isExtremeCCGF_isPlanarQuad_l1SphereSup_lt`), establishing density of extreme CCGFs among
   minimal CCGFs on `Fin 2 → ℝ` in both `l1SphereNorm` and `l1SphereSup`
   (`exists_isExtremeCCGF_l1SphereNorm_lt_planar`, `exists_isExtremeCCGF_l1SphereSup_lt_planar`).
4. **Nontrivial witnesses on `Fin 2 → ℝ`**: explicit maximal `((1/2, 1/2) + ℤ²)`-free planar
   quadrilateral whose gauge is minimal but non-extreme
   (`exists_nonExtreme_isMinimalCCGF_planar_quad_fin_two`) and maximal `((1/2, 1/2) + ℤ²)`-free
   planar triangle whose gauge is both minimal and extreme
   (`exists_extreme_isMinimalCCGF_planar_triangle_fin_two`).

## Main declarations

- `Optimization.LatticeFree.isExtremeCCGF_gauge_of_isFullDimSimplex_planar`
- `Optimization.LatticeFree.IsOrderedPlanarQuad.mem_openSegment_of_maximalLatticeFree`
- `Optimization.LatticeFree.isExtremeCCGF_gauge_of_isPlanarQuad_iff`
- `Optimization.LatticeFree.exists_isExtremeCCGF_isPlanarQuad_l1SphereSup_lt`
- `Optimization.LatticeFree.exists_isExtremeCCGF_l1SphereNorm_lt_planar`
- `Optimization.LatticeFree.exists_isExtremeCCGF_l1SphereSup_lt_planar`
- `Optimization.LatticeFree.exists_nonExtreme_isMinimalCCGF_planar_quad_fin_two`
- `Optimization.LatticeFree.exists_extreme_isMinimalCCGF_planar_triangle_fin_two`
-/

@[expose] public section

open Set PaperLib.Optimization.CutGenerating
open scoped Matrix Topology

namespace Optimization.LatticeFree

/-! ### Private geometric helpers -/

section Helpers

private lemma mem_openSegment_of_mem_segment_ne {E : Type*} [AddCommGroup E] [Module ℝ E]
    {u v x : E} (hx : x ∈ segment ℝ u v) (hxu : x ≠ u) (hxv : x ≠ v) :
    x ∈ openSegment ℝ u v := by
  obtain ⟨α, β, hα, hβ, hαβ, rfl⟩ := hx
  refine ⟨α, β, lt_of_le_of_ne hα fun h0 ↦ hxv ?_, lt_of_le_of_ne hβ fun h0 ↦ hxu ?_, hαβ, rfl⟩
  · have hβ1 : β = 1 := by linarith
    simp [← h0, hβ1]
  · have hα1 : α = 1 := by linarith
    simp [← h0, hα1]

private lemma ordered_quad_vertex_active_strict {K : Set (Fin 2 → ℝ)} {r a : Fin 4 → Fin 2 → ℝ}
    {c : Fin 4 → ℝ} (hord : IsOrderedPlanarQuad K r) (hirr : IsIrredundantHalfspaceRep a c)
    (hK : K = halfspaceInter a c)
    (hfac : ∀ i : Fin 4, halfspaceFacet a c i = segment ℝ (r i) (r (i + 1))) :
    (∀ i : Fin 4, a i ⬝ᵥ r i = c i ∧ a i ⬝ᵥ r (i + 1) = c i) ∧
      (∀ i j : Fin 4, j ≠ i → j ≠ i + 1 → a i ⬝ᵥ r j < c i) := by
  refine ⟨fun i ↦ ⟨(mem_halfspaceFacet_iff.mp (hfac i ▸ left_mem_segment ℝ _ _)).2,
      (mem_halfspaceFacet_iff.mp (hfac i ▸ right_mem_segment ℝ _ _)).2⟩,
    fun i j h1 h2 ↦
      lt_of_le_of_ne (mem_halfspaceInter_iff.mp (hK ▸ hord.mem_vertex j) i) fun heq ↦ ?_⟩
  have hj_ext : r j ∈ (halfspaceFacet a c i).extremePoints ℝ := by
    rw [(Convex.isFacet_iff.mp (halfspaceFacet_isFacet hirr i)).1.extremePoints_eq]
    exact ⟨hK ▸ (hord.extremePoints_eq ▸ ⟨j, rfl⟩),
      mem_halfspaceFacet_iff.mpr ⟨mem_halfspaceInter_iff.mp (hK ▸ hord.mem_vertex j), heq⟩⟩
  have hj_pair : r j ∈ ({r i, r (i + 1)} : Set (Fin 2 → ℝ)) :=
    extremePoints_convexHull_subset (𝕜 := ℝ) (by rw [convexHull_pair, ← hfac i]; exact hj_ext)
  rcases hj_pair with h | h
  · exact h1 (hord.injective h)
  · exact h2 (hord.injective h)

private lemma exists_openSegment_weight {u v w : Fin 2 → ℝ} (hw : w ∈ openSegment ℝ u v) :
    ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ w = (1 - θ) • u + θ • v := by
  obtain ⟨α, β, _, hβ, hαβ, hcomb⟩ := hw
  exact ⟨β, hβ, by linarith, by rw [← hcomb, show 1 - β = α by linarith]⟩

private lemma openSegment_weight_unique {u v : Fin 2 → ℝ} (huv : u ≠ v) {θ₁ θ₂ : ℝ}
    (heq : (1 - θ₁) • u + θ₁ • v = (1 - θ₂) • u + θ₂ • v) : θ₁ = θ₂ := by
  have hsub : (θ₁ - θ₂) • (v - u) = 0 := by
    ext j; have := congrFun heq j
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this ⊢
    linarith
  exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right (sub_ne_zero.mpr huv.symm))

private lemma eq_of_convexComb_left {u u' v : Fin 2 → ℝ} {θ : ℝ} (hθ : θ < 1)
    (heq : (1 - θ) • u + θ • v = (1 - θ) • u' + θ • v) : u = u' := by
  have hsub : (1 - θ) • (u - u') = 0 := by rw [smul_sub, sub_eq_zero]; exact add_right_cancel heq
  exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_left (sub_pos.mpr hθ).ne')

private lemma exists_pos_dotProduct_add_smul_lt_one {a u x : Fin 2 → ℝ} (hx : a ⬝ᵥ x < 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t ≤ δ → (a + t • u) ⬝ᵥ x < 1 := by
  refine ⟨(1 - a ⬝ᵥ x) / (2 * (|u ⬝ᵥ x| + 1)), div_pos (sub_pos.mpr hx) (by positivity),
    fun t ht htle ↦ ?_⟩
  rw [add_dotProduct, smul_dotProduct, smul_eq_mul]
  have h1 : t * (u ⬝ᵥ x) ≤ t * (|u ⬝ᵥ x| + 1) :=
    mul_le_mul_of_nonneg_left (by linarith [le_abs_self (u ⬝ᵥ x)]) ht.le
  have h2 : t * (|u ⬝ᵥ x| + 1) ≤ (1 - a ⬝ᵥ x) / 2 :=
    (mul_le_mul_of_nonneg_right htle (by positivity)).trans_eq (by field_simp)
  linarith

private lemma exists_pos_forall_dotProduct_add_smul_lt_one {ι : Type*} [Finite ι] [Nonempty ι]
    {a u : Fin 2 → ℝ} {x : ι → Fin 2 → ℝ} (hx : ∀ i, a ⬝ᵥ x i < 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t ≤ δ → ∀ i, (a + t • u) ⬝ᵥ x i < 1 := by
  have := Fintype.ofFinite ι
  choose d hd_pos hd using fun i ↦ exists_pos_dotProduct_add_smul_lt_one (u := u) (hx i)
  exact ⟨Finset.univ.inf' Finset.univ_nonempty d,
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hd_pos i,
    fun t ht hle i ↦ hd i t ht (hle.trans (Finset.inf'_le d (Finset.mem_univ i)))⟩

private lemma eq_of_orth_and_dotProduct_eq_one {a w x : Fin 2 → ℝ}
    (hdet : w 0 * x 1 - w 1 * x 0 = 0) (haw : a ⬝ᵥ w = 1) (hax : a ⬝ᵥ x = 1) :
    x = w := by
  simp only [dotProduct, Fin.sum_univ_two] at haw hax
  ext j; match j with
  | 0 => linear_combination -x 0 * haw + w 0 * hax - a 1 * hdet
  | 1 => linear_combination -x 1 * haw + w 1 * hax + a 0 * hdet

private lemma mem_extremePoints_tilted_of_strict_zero {a a' : Fin 4 → Fin 2 → ℝ} {x : Fin 2 → ℝ}
    (hx_ext : x ∈ (halfspaceInter a (fun _ ↦ 1)).extremePoints ℝ)
    (ha'_other : ∀ i : Fin 4, i ≠ 0 → a' i = a i)
    (h0_lt : a 0 ⬝ᵥ x < 1) (h0'_lt : a' 0 ⬝ᵥ x < 1) :
    x ∈ (halfspaceInter a' (fun _ ↦ 1)).extremePoints ℝ := by
  rw [halfspaceInter_def, Matrix.mem_extremePoints_halfspacePolyhedron_iff] at hx_ext ⊢
  refine ⟨fun i ↦ ?_, fun v hv ↦ hx_ext.2 v fun i hi ↦ ?_⟩
  · by_cases hi0 : i = 0
    · subst hi0; exact h0'_lt.le
    · change a' i ⬝ᵥ x ≤ 1; rw [ha'_other i hi0]; exact hx_ext.1 i
  · by_cases hi0 : i = 0
    · subst hi0; exact absurd hi h0_lt.ne
    · change a i ⬝ᵥ v = 0; rw [← ha'_other i hi0]
      exact hv i (by change a' i ⬝ᵥ x = 1; rw [ha'_other i hi0]; exact hi)

end Helpers

/-! ### 1. Extremality of maximal planar triangles and quadrilaterals -/

section PlanarExtremality

/-- **Maximal planar triangle extremality**: every maximal `(b + ℤ²)`-free full-dimensional
triangle `K ⊆ (Fin 2 → ℝ)` with `0 ∈ interior K` induces an extreme continuous cut-generating
function `gauge K` for `affineLattice b`. -/
theorem isExtremeCCGF_gauge_of_isFullDimSimplex_planar {b : Fin 2 → ℝ}
    {K : Set (Fin 2 → ℝ)} (hsimp : IsFullDimSimplex K)
    (hmax : IsMaximalLatticeFreeConvex (affineLattice b) K)
    (h0 : (0 : Fin 2 → ℝ) ∈ interior K) :
    IsExtremeCCGF (affineLattice b) (gauge K) := by
  have hbdd : Bornology.IsBounded K := hsimp.isCompact.isBounded
  obtain ⟨a, c, hirr, hKeq⟩ :=
    (isFullDimSimplex_iff_exists_irredundant_halfspaceInter hbdd).mp hsimp
  obtain ⟨v, hv_aff, hK_hull, hfac_v⟩ :=
    exists_affineIndependent_convexHull_of_isIrredundantHalfspaceRep_fin_succ hirr (hKeq ▸ hbdd)
  have hKv : K = convexHull ℝ (Set.range v) := hKeq.trans hK_hull
  have hr_ext : Set.range v = K.extremePoints ℝ := (hsimp.extremePoints_eq_range hKv).symm
  rw [isExtremeCCGF_gauge_iff_isCutFacet_of_isBounded hmax h0 hbdd hr_ext]
  refine isCutFacet_continuousFeasibleSet_planar_triangle hv_aff hKv h0
    (isLatticeFreeOn_iff.mp hmax.isLatticeFreeOn) fun i ↦ ?_
  have hfac_pt :=
    ((isMaximalLatticeFreeConvex_affineLattice_iff_polyhedron_facets ⟨0, h0⟩).mp hmax).2.2
  let k : Fin 3 := i + 2
  have hF_seg : halfspaceFacet a c k = segment ℝ (v i) (v (i + 1)) := by
    rw [hfac_v k, ← convexHull_pair]
    congr 1; ext x; simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    refine ⟨fun ⟨j, hjk, hjx⟩ ↦ ?_, ?_⟩
    · have hj : j = i ∨ j = i + 1 := by
        change j ≠ i + 2 at hjk
        match i, j with
        | 0, 0 | 0, 1 | 1, 1 | 1, 2 | 2, 2 | 2, 0 => simp
        | 0, 2 | 1, 0 | 2, 1 => exact absurd rfl hjk
      rcases hj with rfl | rfl <;> simp [hjx]
    · rintro (rfl | rfl)
      · exact ⟨i, by fin_cases i <;> decide, rfl⟩
      · exact ⟨i + 1, by fin_cases i <;> decide, rfl⟩
  obtain ⟨w, hw_int, hw_lat⟩ :=
    hfac_pt (halfspaceFacet a c k) (hKeq ▸ halfspaceFacet_isFacet hirr k)
  have hw_seg : w ∈ segment ℝ (v i) (v (i + 1)) := hF_seg ▸ intrinsicInterior_subset hw_int
  have hw_lt : ∀ j : Fin 3, j ≠ k → a j ⬝ᵥ w < c j :=
    ((mem_intrinsicInterior_halfspaceFacet_iff hirr k).mp hw_int).2
  have hv_act : ∀ j l : Fin 3, l ≠ j → a j ⬝ᵥ v l = c j := fun j l hlj ↦
    (mem_halfspaceFacet_iff.mp (hfac_v j ▸ subset_convexHull ℝ _ ⟨l, hlj, rfl⟩)).2
  have hne1 : w ≠ v i := fun heq ↦
    (hw_lt (i + 1) (by fin_cases i <;> decide)).ne (heq ▸ hv_act _ _ (by fin_cases i <;> decide))
  have hne2 : w ≠ v (i + 1) := fun heq ↦
    (hw_lt i (by fin_cases i <;> decide)).ne (heq ▸ hv_act _ _ (by fin_cases i <;> decide))
  exact ⟨w, hw_lat, mem_openSegment_of_mem_segment_ne hw_seg hne1 hne2⟩

/-- On any maximal `(b + ℤ²)`-free cyclically ordered planar quadrilateral `K`, every lattice point
lying on a closed edge `segment ℝ (r i) (r (i + 1))` automatically lies in the open edge
`openSegment ℝ (r i) (r (i + 1))`. -/
theorem IsOrderedPlanarQuad.mem_openSegment_of_maximalLatticeFree {b : Fin 2 → ℝ}
    {K : Set (Fin 2 → ℝ)} {r : Fin 4 → Fin 2 → ℝ} (hord : IsOrderedPlanarQuad K r)
    (hmax : IsMaximalLatticeFreeConvex (affineLattice b) K) {i : Fin 4} {x : Fin 2 → ℝ}
    (hxS : x ∈ affineLattice b) (hxseg : x ∈ segment ℝ (r i) (r (i + 1))) :
    x ∈ openSegment ℝ (r i) (r (i + 1)) := by
  obtain ⟨a, c, hirr, hK, hfac⟩ := hord.exists_ordered_halfspaceRep
  obtain ⟨hact_r, _⟩ := ordered_quad_vertex_active_strict hord hirr hK hfac
  have hfac_pt :=
    ((isMaximalLatticeFreeConvex_affineLattice_iff_polyhedron_facets
      hord.interior_nonempty).mp hmax).2.2
  have hex_w : ∀ j : Fin 4, ∃ w : Fin 2 → ℝ,
      w ∈ affineLattice b ∧ a j ⬝ᵥ w = c j ∧ (∀ l : Fin 4, l ≠ j → a l ⬝ᵥ w < c l) ∧
        w ∈ openSegment ℝ (r j) (r (j + 1)) := fun j ↦ by
    obtain ⟨w, hw_int, hw_lat⟩ :=
      hfac_pt (halfspaceFacet a c j) (hK ▸ halfspaceFacet_isFacet hirr j)
    obtain ⟨hw_eq, hw_lt⟩ := (mem_intrinsicInterior_halfspaceFacet_iff hirr j).mp hw_int
    have hw_seg : w ∈ segment ℝ (r j) (r (j + 1)) := hfac j ▸ intrinsicInterior_subset hw_int
    have hne1 : w ≠ r j := fun heq ↦ by
      have hprev : a (j + 3) ⬝ᵥ r j = c (j + 3) := by
        simpa [(by decide : ∀ k : Fin 4, (k + 3) + 1 = k) j] using (hact_r (j + 3)).2
      exact (hw_lt (j + 3) ((by decide : ∀ k : Fin 4, k + 3 ≠ k) j)).ne (heq ▸ hprev)
    have hne2 : w ≠ r (j + 1) := fun heq ↦
      (hw_lt (j + 1) ((by decide : ∀ k : Fin 4, k + 1 ≠ k) j)).ne (heq ▸ (hact_r (j + 1)).1)
    exact ⟨w, hw_lat, hw_eq, hw_lt, mem_openSegment_of_mem_segment_ne hw_seg hne1 hne2⟩
  choose w hwS hw_act hw_lt hw_open using hex_w
  have hKS := hord.inter_affineLattice_eq_range (isLatticeFreeOn_iff.mp hmax.isLatticeFreeOn)
    hwS hw_open
  have hxK : x ∈ K := hK ▸ halfspaceFacet_subset a c i (hfac i ▸ hxseg)
  obtain ⟨j, hj⟩ := (hKS ▸ ⟨hxK, hxS⟩ : x ∈ Set.range w)
  have hxi_act : a i ⬝ᵥ w j = c i := hj.symm ▸ (mem_halfspaceFacet_iff.mp (hfac i ▸ hxseg)).2
  have hji : j = i := by
    by_contra hne
    exact (hw_lt j i (Ne.symm hne)).ne hxi_act
  exact hj ▸ hji ▸ hw_open i

/-- **Cornuéjols–Margot planar quadrilateral extremality equivalence**: for a maximal
`(b + ℤ²)`-free cyclically ordered planar quadrilateral `K` with `0 ∈ interior K` and edge lattice
points `w i ∈ segment ℝ (r i) (r (i + 1)) ∩ affineLattice b`, `gauge K` is an extreme continuous
cut-generating function for `affineLattice b` if and only if the alternating edge-ratio condition
`HasAlternatingQuadRatio r w` fails. -/
theorem isExtremeCCGF_gauge_of_isPlanarQuad_iff {b : Fin 2 → ℝ}
    {K : Set (Fin 2 → ℝ)} {r w : Fin 4 → Fin 2 → ℝ}
    (hord : IsOrderedPlanarQuad K r)
    (hmax : IsMaximalLatticeFreeConvex (affineLattice b) K)
    (h0 : (0 : Fin 2 → ℝ) ∈ interior K)
    (hwS : ∀ i : Fin 4, w i ∈ affineLattice b)
    (hwseg : ∀ i : Fin 4, w i ∈ segment ℝ (r i) (r (i + 1))) :
    IsExtremeCCGF (affineLattice b) (gauge K) ↔ ¬ HasAlternatingQuadRatio r w := by
  have hw_open : ∀ i : Fin 4, w i ∈ openSegment ℝ (r i) (r (i + 1)) := fun i ↦
    hord.mem_openSegment_of_maximalLatticeFree hmax (hwS i) (hwseg i)
  rw [isExtremeCCGF_gauge_iff_isCutFacet_of_isBounded hmax h0 hord.isBounded
    hord.extremePoints_eq.symm]
  exact isCutFacet_continuousFeasibleSet_planar_quad_iff hord h0
    (isLatticeFreeOn_iff.mp hmax.isLatticeFreeOn) hwS hw_open

end PlanarExtremality

/-! ### 2. Single-facet tilt perturbation and planar density of extreme CCGFs -/

section PlanarDensity

private lemma tilted_quad_dotProduct_zero_r1_eq_one {r r' w a' : Fin 4 → Fin 2 → ℝ}
    {θ θ' : Fin 4 → ℝ} {σ : Fin 4 ≃ Fin 4}
    (hr23_ne : r 2 ≠ r 3) (hθ1 : ∀ i : Fin 4, θ i < 1)
    (hw_eq : ∀ i : Fin 4, w i = (1 - θ i) • r i + θ i • r (i + 1))
    (hw'_eq : ∀ k : Fin 4, w (σ k) = (1 - θ' k) • r' k + θ' k • r' (k + 1))
    (hθ1_eq : θ 1 = 1 - θ 2)
    (hθ'_adj : ∀ k : Fin 4, θ' (k + 1) = 1 - θ' k ∧ θ' (k + 3) = 1 - θ' k)
    (hσ : ∀ k : Fin 4, segment ℝ (r' k) (r' (k + 1)) = halfspaceFacet a' (fun _ ↦ 1) (σ k))
    (hσ_r2 : ∀ k : Fin 4, r 2 ∈ segment ℝ (r' k) (r' (k + 1)) → σ k = 1 ∨ σ k = 2)
    (hσ_r3 : ∀ k : Fin 4, r 3 ∈ segment ℝ (r' k) (r' (k + 1)) → σ k = 2 ∨ σ k = 3)
    (hcase : (r' (σ.symm 2) = r 2 ∧ r' (σ.symm 2 + 1) = r 3) ∨
      (r' (σ.symm 2) = r 3 ∧ r' (σ.symm 2 + 1) = r 2)) :
    a' 0 ⬝ᵥ r 1 = 1 := by
  let k₂ : Fin 4 := σ.symm 2
  have hσk₂ : σ k₂ = 2 := by simp [k₂]
  have hfin4_0 : ∀ v : Fin 4, v ≠ 1 → v ≠ 2 → v ≠ 3 → v = 0 := by decide
  have hk31 : (k₂ + 3) + 1 = k₂ := (by decide : ∀ k : Fin 4, (k + 3) + 1 = k) k₂
  have hk21 : (k₂ + 2) + 1 = k₂ + 3 := (by decide : ∀ k : Fin 4, (k + 2) + 1 = k + 3) k₂
  have hk11 : (k₂ + 1) + 1 = k₂ + 2 := (by decide : ∀ k : Fin 4, (k + 1) + 1 = k + 2) k₂
  have hne1 : k₂ + 1 ≠ k₂ := (by decide : ∀ k : Fin 4, k + 1 ≠ k) k₂
  have hne2 : k₂ + 2 ≠ k₂ := (by decide : ∀ k : Fin 4, k + 2 ≠ k) k₂
  have hne3 : k₂ + 3 ≠ k₂ := (by decide : ∀ k : Fin 4, k + 3 ≠ k) k₂
  have hne21 : k₂ + 2 ≠ k₂ + 1 := (by decide : ∀ k : Fin 4, k + 2 ≠ k + 1) k₂
  have hne23 : k₂ + 2 ≠ k₂ + 3 := (by decide : ∀ k : Fin 4, k + 2 ≠ k + 3) k₂
  rcases hcase with ⟨hk0, hk1⟩ | ⟨hk0, hk1⟩
  · have hσ3 : σ (k₂ + 3) = 1 :=
      (hσ_r2 (k₂ + 3) (by rw [hk31, hk0]; exact right_mem_segment ℝ _ _)).resolve_right
        fun h2 ↦ hne3 (σ.injective (h2.trans hσk₂.symm))
    have hσ1 : σ (k₂ + 1) = 3 :=
      (hσ_r3 (k₂ + 1) (hk1 ▸ left_mem_segment ℝ _ _)).resolve_left
        fun h2 ↦ hne1 (σ.injective (h2.trans hσk₂.symm))
    have hσ2 : σ (k₂ + 2) = 0 := hfin4_0 _
      (fun h ↦ hne23 (σ.injective (h.trans hσ3.symm)))
      (fun h ↦ hne2 (σ.injective (h.trans hσk₂.symm)))
      (fun h ↦ hne21 (σ.injective (h.trans hσ1.symm)))
    have hθ'k₂ : θ' k₂ = θ 2 := openSegment_weight_unique hr23_ne <| by
      have h1 := hw'_eq k₂; rw [hσk₂, hk0, hk1] at h1; exact h1.symm.trans (hw_eq 2)
    have hθ'3 : θ' (k₂ + 3) = θ 1 := by linarith [(hθ'_adj k₂).2]
    have hr'3_eq : r' (k₂ + 3) = r 1 := eq_of_convexComb_left (hθ1 1) <| by
      have h1 := hw'_eq (k₂ + 3); rw [hσ3, hk31, hk0, hθ'3] at h1
      exact h1.symm.trans (hw_eq 1)
    have hmem0 : r 1 ∈ halfspaceFacet a' (fun _ ↦ 1) 0 := by
      rw [← hσ2, ← hσ (k₂ + 2), hk21, hr'3_eq]; exact right_mem_segment ℝ _ _
    exact (mem_halfspaceFacet_iff.mp hmem0).2
  · have hσ1 : σ (k₂ + 1) = 1 :=
      (hσ_r2 (k₂ + 1) (hk1 ▸ left_mem_segment ℝ _ _)).resolve_right
        fun h2 ↦ hne1 (σ.injective (h2.trans hσk₂.symm))
    have hσ3 : σ (k₂ + 3) = 3 :=
      (hσ_r3 (k₂ + 3) (by rw [hk31, hk0]; exact right_mem_segment ℝ _ _)).resolve_left
        fun h2 ↦ hne3 (σ.injective (h2.trans hσk₂.symm))
    have hσ2 : σ (k₂ + 2) = 0 := hfin4_0 _
      (fun h ↦ hne21 (σ.injective (h.trans hσ1.symm)))
      (fun h ↦ hne2 (σ.injective (h.trans hσk₂.symm)))
      (fun h ↦ hne23 (σ.injective (h.trans hσ3.symm)))
    have hθ'k₂ : θ' k₂ = 1 - θ 2 := openSegment_weight_unique hr23_ne.symm <| by
      have h1 := hw'_eq k₂; rw [hσk₂, hk0, hk1] at h1
      calc (1 - θ' k₂) • r 3 + θ' k₂ • r 2 = w 2 := h1.symm
        _ = (1 - θ 2) • r 2 + θ 2 • r 3 := hw_eq 2
        _ = (1 - (1 - θ 2)) • r 3 + (1 - θ 2) • r 2 := by rw [sub_sub_cancel, add_comm]
    have hθ'1 : θ' (k₂ + 1) = 1 - θ 1 := by linarith [(hθ'_adj k₂).1]
    have hr'2_eq : r' (k₂ + 2) = r 1 := eq_of_convexComb_left (hθ1 1) <| by
      have h1 := hw'_eq (k₂ + 1)
      rw [hσ1, hk11, hk1, hθ'1, sub_sub_cancel, add_comm] at h1
      exact h1.symm.trans (hw_eq 1)
    have hmem0 : r 1 ∈ halfspaceFacet a' (fun _ ↦ 1) 0 := by
      rw [← hσ2, ← hσ (k₂ + 2), hr'2_eq]; exact left_mem_segment ℝ _ _
    exact (mem_halfspaceFacet_iff.mp hmem0).2

/-- Perturbing facet `0` of a non-extreme maximal `(b + ℤ²)`-free ordered planar quadrilateral
around its open-edge lattice point `w 0` breaks `HasAlternatingQuadRatio` on the perturbed quad. -/
private lemma not_hasAlternatingQuadRatio_of_tilted_quad {K K' : Set (Fin 2 → ℝ)}
    {r r' w a a' : Fin 4 → Fin 2 → ℝ} {t : ℝ} {u : Fin 2 → ℝ}
    (hord : IsOrderedPlanarQuad K r) (hord' : IsOrderedPlanarQuad K' r')
    (hirr : IsIrredundantHalfspaceRep a (fun _ ↦ 1))
    (hirr' : IsIrredundantHalfspaceRep a' (fun _ ↦ 1))
    (hK : K = halfspaceInter a (fun _ ↦ 1)) (hK' : K' = halfspaceInter a' (fun _ ↦ 1))
    (hfac : ∀ i : Fin 4, halfspaceFacet a (fun _ ↦ 1) i = segment ℝ (r i) (r (i + 1)))
    (hw_open : ∀ i : Fin 4, w i ∈ openSegment ℝ (r i) (r (i + 1)))
    (ht : 0 < t) (ha'0 : a' 0 = a 0 + t • u)
    (ha'_other : ∀ i : Fin 4, i ≠ 0 → a' i = a i)
    (hu_orth : u 0 = -(w 0 1) / ‖(![-(w 0 1), w 0 0] : Fin 2 → ℝ)‖ ∧
      u 1 = w 0 0 / ‖(![-(w 0 1), w 0 0] : Fin 2 → ℝ)‖)
    (hu_norm_pos : 0 < ‖(![-(w 0 1), w 0 0] : Fin 2 → ℝ)‖)
    (hr2_lt0 : a' 0 ⬝ᵥ r 2 < 1) (hr3_lt0 : a' 0 ⬝ᵥ r 3 < 1)
    (halt : HasAlternatingQuadRatio r w)
    {σ : Fin 4 ≃ Fin 4}
    (hσ : ∀ k : Fin 4, segment ℝ (r' k) (r' (k + 1)) = halfspaceFacet a' (fun _ ↦ 1) (σ k))
    (hw'_open : ∀ k : Fin 4, w (σ k) ∈ openSegment ℝ (r' k) (r' (k + 1))) :
    ¬ HasAlternatingQuadRatio r' (fun k ↦ w (σ k)) := by
  intro halt'
  obtain ⟨hact_r, hlt_r⟩ := ordered_quad_vertex_active_strict hord hirr hK hfac
  have ha0_r1 : a 0 ⬝ᵥ r 1 = 1 := (hact_r 0).2
  choose θ hθ0 hθ1 hw_eq using fun i : Fin 4 ↦ exists_openSegment_weight (hw_open i)
  choose θ' hθ'0 hθ'1 hw'_eq using fun k : Fin 4 ↦ exists_openSegment_weight (hw'_open k)
  have hθ_rel := (hasAlternatingQuadRatio_iff_of_openSegment_weights
    (fun i ↦ hord.injective.ne ((by decide : ∀ k : Fin 4, k ≠ k + 1) i))
    (fun i ↦ ⟨hθ0 i, hθ1 i⟩) hw_eq).mp halt
  have hθ'_rel := (hasAlternatingQuadRatio_iff_of_openSegment_weights
    (fun k ↦ hord'.injective.ne ((by decide : ∀ k : Fin 4, k ≠ k + 1) k))
    (fun k ↦ ⟨hθ'0 k, hθ'1 k⟩) hw'_eq).mp halt'
  have hθ'_adj : ∀ k : Fin 4, θ' (k + 1) = 1 - θ' k ∧ θ' (k + 3) = 1 - θ' k := fun k ↦ by
    match k with
    | 0 => change θ' 1 = 1 - θ' 0 ∧ θ' 3 = 1 - θ' 0; exact ⟨by linarith, by linarith⟩
    | 1 => change θ' 2 = 1 - θ' 1 ∧ θ' 0 = 1 - θ' 1; exact ⟨by linarith, by linarith⟩
    | 2 => change θ' 3 = 1 - θ' 2 ∧ θ' 1 = 1 - θ' 2; exact ⟨by linarith, by linarith⟩
    | 3 => change θ' 0 = 1 - θ' 3 ∧ θ' 2 = 1 - θ' 3; exact ⟨by linarith, by linarith⟩
  have hθ1_eq : θ 1 = 1 - θ 2 := by linarith
  -- `r 2` and `r 3` remain extreme points of `K'` lying on facet `2` of `a'`.
  have hr2_ext' : r 2 ∈ K'.extremePoints ℝ := hK'.symm ▸
    mem_extremePoints_tilted_of_strict_zero (hK ▸ hord.extremePoints_eq ▸ ⟨2, rfl⟩) ha'_other
      (hlt_r 0 2 (by decide) (by decide)) hr2_lt0
  have hr3_ext' : r 3 ∈ K'.extremePoints ℝ := hK'.symm ▸
    mem_extremePoints_tilted_of_strict_zero (hK ▸ hord.extremePoints_eq ▸ ⟨3, rfl⟩) ha'_other
      (hlt_r 0 3 (by decide) (by decide)) hr3_lt0
  let k₂ : Fin 4 := σ.symm 2
  have hk₂_seg : segment ℝ (r' k₂) (r' (k₂ + 1)) = halfspaceFacet a' (fun _ ↦ 1) 2 := by
    simpa [k₂] using hσ k₂
  have hmem_pair : ∀ x ∈ K'.extremePoints ℝ, x ∈ halfspaceFacet a' (fun _ ↦ 1) 2 →
      x = r' k₂ ∨ x = r' (k₂ + 1) := fun x hx_ext hx_fac ↦ by
    have hx_fext : x ∈ (halfspaceFacet a' (fun _ ↦ 1) 2).extremePoints ℝ := by
      rw [(Convex.isFacet_iff.mp (halfspaceFacet_isFacet hirr' 2)).1.extremePoints_eq]
      exact ⟨hK' ▸ hx_ext, hx_fac⟩
    exact show x ∈ ({r' k₂, r' (k₂ + 1)} : Set (Fin 2 → ℝ)) from
      extremePoints_convexHull_subset (𝕜 := ℝ) (by rw [convexHull_pair, hk₂_seg]; exact hx_fext)
  have hr2_fac2 : r 2 ∈ halfspaceFacet a' (fun _ ↦ 1) 2 :=
    mem_halfspaceFacet_iff.mpr ⟨mem_halfspaceInter_iff.mp (hK' ▸ extremePoints_subset hr2_ext'),
      by rw [ha'_other 2 (by decide)]; exact (hact_r 2).1⟩
  have hr3_fac2 : r 3 ∈ halfspaceFacet a' (fun _ ↦ 1) 2 :=
    mem_halfspaceFacet_iff.mpr ⟨mem_halfspaceInter_iff.mp (hK' ▸ extremePoints_subset hr3_ext'),
      by rw [ha'_other 2 (by decide)]; exact (hact_r 2).2⟩
  have hr23_ne : r 2 ≠ r 3 := hord.injective.ne (by decide)
  have hσ_r2 : ∀ k : Fin 4, r 2 ∈ segment ℝ (r' k) (r' (k + 1)) → σ k = 1 ∨ σ k = 2 :=
    fun k hk ↦ by
      have heq := (mem_halfspaceFacet_iff.mp (hσ k ▸ hk)).2
      generalize σ k = i at heq ⊢
      match i with
      | 0 => exact absurd heq hr2_lt0.ne
      | 1 => exact Or.inl rfl
      | 2 => exact Or.inr rfl
      | 3 => rw [ha'_other 3 (by decide)] at heq
             exact absurd heq (hlt_r 3 2 (by decide) (by decide)).ne
  have hσ_r3 : ∀ k : Fin 4, r 3 ∈ segment ℝ (r' k) (r' (k + 1)) → σ k = 2 ∨ σ k = 3 :=
    fun k hk ↦ by
      have heq := (mem_halfspaceFacet_iff.mp (hσ k ▸ hk)).2
      generalize σ k = i at heq ⊢
      match i with
      | 0 => exact absurd heq hr3_lt0.ne
      | 1 => rw [ha'_other 1 (by decide)] at heq
             exact absurd heq (hlt_r 1 3 (by decide) (by decide)).ne
      | 2 => exact Or.inl rfl
      | 3 => exact Or.inr rfl
  have hcase : (r' k₂ = r 2 ∧ r' (k₂ + 1) = r 3) ∨ (r' k₂ = r 3 ∧ r' (k₂ + 1) = r 2) := by
    rcases hmem_pair (r 2) hr2_ext' hr2_fac2 with h2 | h2 <;>
      rcases hmem_pair (r 3) hr3_ext' hr3_fac2 with h3 | h3
    · exact absurd (h2.trans h3.symm) hr23_ne
    · exact Or.inl ⟨h2.symm, h3.symm⟩
    · exact Or.inr ⟨h3.symm, h2.symm⟩
    · exact absurd (h2.trans h3.symm) hr23_ne
  -- Both orientations of `[r 2, r 3]` force `r 1 ∈ halfspaceFacet a' 1 0`, so `a' 0 ⬝ᵥ r 1 = 1`.
  have ha'0_r1 : a' 0 ⬝ᵥ r 1 = 1 :=
    tilted_quad_dotProduct_zero_r1_eq_one hr23_ne hθ1 hw_eq hw'_eq hθ1_eq hθ'_adj hσ hσ_r2 hσ_r3
      hcase
  -- From `a' 0 ⬝ᵥ r 1 = 1` and `a 0 ⬝ᵥ r 1 = 1`, `u ⬝ᵥ r 1 = 0`, forcing `r 1 = w 0`.
  rw [ha'0, add_dotProduct, smul_dotProduct, smul_eq_mul, ha0_r1] at ha'0_r1
  have hur1 : u ⬝ᵥ r 1 = 0 :=
    (mul_eq_zero.mp (by linarith : t * (u ⬝ᵥ r 1) = 0)).resolve_left ht.ne'
  have hdet : w 0 0 * r 1 1 - w 0 1 * r 1 0 = 0 := by
    simp only [dotProduct, Fin.sum_univ_two, hu_orth.1, hu_orth.2] at hur1
    field_simp [hu_norm_pos.ne'] at hur1
    linarith
  have haw0 : a 0 ⬝ᵥ w 0 = 1 :=
    (mem_halfspaceFacet_iff.mp (hfac 0 ▸ openSegment_subset_segment ℝ _ _ (hw_open 0))).2
  have hr1_eq_w0 : r 1 = w 0 := eq_of_orth_and_dotProduct_eq_one hdet haw0 ha0_r1
  exact hord.injective.ne (by decide : (0 : Fin 4) ≠ 1) <| eq_of_convexComb_left (hθ1 0) <| by
    rw [← hw_eq 0, ← hr1_eq_w0, zero_add, ← add_smul, sub_add_cancel, one_smul]

private lemma exists_normalized_ordered_quad_lattice_points {b : Fin 2 → ℝ}
    {K : Set (Fin 2 → ℝ)} (hquad : IsPlanarQuad K)
    (hmax : IsMaximalLatticeFreeConvex (affineLattice b) K)
    (h0 : (0 : Fin 2 → ℝ) ∈ interior K) (hne : ¬ IsExtremeCCGF (affineLattice b) (gauge K)) :
    ∃ (r a w : Fin 4 → Fin 2 → ℝ),
      IsOrderedPlanarQuad K r ∧
      IsIrredundantHalfspaceRep a (fun _ ↦ 1) ∧
      K = halfspaceInter a (fun _ ↦ 1) ∧
      (∀ i : Fin 4, halfspaceFacet a (fun _ ↦ 1) i = segment ℝ (r i) (r (i + 1))) ∧
      (∀ i : Fin 4, w i ∈ affineLattice b) ∧
      (∀ i : Fin 4, a i ⬝ᵥ w i = 1) ∧
      (∀ i j : Fin 4, j ≠ i → a j ⬝ᵥ w i < 1) ∧
      (∀ i : Fin 4, w i ∈ openSegment ℝ (r i) (r (i + 1))) ∧
      HasAlternatingQuadRatio r w ∧
      K ∩ affineLattice b = Set.range w := by
  obtain ⟨r, hord⟩ := hquad.exists_isOrderedPlanarQuad
  obtain ⟨a₀, c₀, hirr₀, hK₀, hfac₀⟩ := hord.exists_ordered_halfspaceRep
  have hc₀_pos : ∀ i : Fin 4, 0 < c₀ i := fun i ↦ by
    have h0' : (0 : Fin 2 → ℝ) ∈ interior (halfspaceInter a₀ c₀) := hK₀ ▸ h0
    rw [interior_halfspaceInter_eq hirr₀.2.1] at h0'
    simpa using h0' i
  let a : Fin 4 → Fin 2 → ℝ := fun i ↦ (c₀ i)⁻¹ • a₀ i
  have hirr : IsIrredundantHalfspaceRep a (fun _ ↦ 1) :=
    isIrredundantHalfspaceRep_normalize_one hirr₀ hc₀_pos
  have hK : K = halfspaceInter a (fun _ ↦ 1) :=
    hK₀.trans (halfspaceInter_normalize_one hc₀_pos).symm
  have hfac : ∀ i : Fin 4, halfspaceFacet a (fun _ ↦ 1) i = segment ℝ (r i) (r (i + 1)) :=
    fun i ↦ (halfspaceFacet_normalize_one hc₀_pos i).trans (hfac₀ i)
  have hfac_pt :=
    ((isMaximalLatticeFreeConvex_affineLattice_iff_polyhedron_facets ⟨0, h0⟩).mp hmax).2.2
  have hex_w : ∀ i : Fin 4, ∃ w : Fin 2 → ℝ,
      w ∈ affineLattice b ∧ a i ⬝ᵥ w = 1 ∧ (∀ j : Fin 4, j ≠ i → a j ⬝ᵥ w < 1) ∧
        w ∈ openSegment ℝ (r i) (r (i + 1)) := fun i ↦ by
    obtain ⟨w, hw_int, hw_lat⟩ :=
      hfac_pt (halfspaceFacet a (fun _ ↦ 1) i) (hK ▸ halfspaceFacet_isFacet hirr i)
    obtain ⟨hw_eq, hw_lt⟩ := (mem_intrinsicInterior_halfspaceFacet_iff hirr i).mp hw_int
    have hw_seg : w ∈ segment ℝ (r i) (r (i + 1)) := hfac i ▸ intrinsicInterior_subset hw_int
    exact ⟨w, hw_lat, hw_eq, hw_lt,
      hord.mem_openSegment_of_maximalLatticeFree hmax hw_lat hw_seg⟩
  choose w hwS hw_act hw_lt hw_open using hex_w
  have halt : HasAlternatingQuadRatio r w := by
    by_contra hnot
    exact hne ((isExtremeCCGF_gauge_of_isPlanarQuad_iff hord hmax h0 hwS
      fun i ↦ openSegment_subset_segment ℝ _ _ (hw_open i)).mpr hnot)
  have hKS : K ∩ affineLattice b = Set.range w :=
    hord.inter_affineLattice_eq_range (isLatticeFreeOn_iff.mp hmax.isLatticeFreeOn) hwS hw_open
  exact ⟨r, a, w, hord, hirr, hK, hfac, hwS, hw_act, hw_lt, hw_open, halt, hKS⟩

private lemma isExtremeCCGF_of_tilted_quad {b : Fin 2 → ℝ} {K : Set (Fin 2 → ℝ)}
    {r w a a' : Fin 4 → Fin 2 → ℝ} {t : ℝ} {u : Fin 2 → ℝ}
    (hord : IsOrderedPlanarQuad K r) (hirr : IsIrredundantHalfspaceRep a (fun _ ↦ 1))
    (hirr' : IsIrredundantHalfspaceRep a' (fun _ ↦ 1))
    (hK : K = halfspaceInter a (fun _ ↦ 1))
    (hfac : ∀ i : Fin 4, halfspaceFacet a (fun _ ↦ 1) i = segment ℝ (r i) (r (i + 1)))
    (hwS : ∀ i : Fin 4, w i ∈ affineLattice b)
    (hw_open : ∀ i : Fin 4, w i ∈ openSegment ℝ (r i) (r (i + 1)))
    (hw_act' : ∀ i : Fin 4, a' i ⬝ᵥ w i = 1)
    (hw_lt' : ∀ i j : Fin 4, j ≠ i → a' j ⬝ᵥ w i < 1)
    (hquad' : IsPlanarQuad (halfspaceInter a' (fun _ ↦ 1)))
    (hmax' : IsMaximalLatticeFreeConvex (affineLattice b) (halfspaceInter a' (fun _ ↦ 1)))
    (h0' : (0 : Fin 2 → ℝ) ∈ interior (halfspaceInter a' (fun _ ↦ 1)))
    (ht : 0 < t) (ha'0 : a' 0 = a 0 + t • u) (ha'_other : ∀ i : Fin 4, i ≠ 0 → a' i = a i)
    (hu_coords : u 0 = -(w 0 1) / ‖(![-(w 0 1), w 0 0] : Fin 2 → ℝ)‖ ∧
      u 1 = w 0 0 / ‖(![-(w 0 1), w 0 0] : Fin 2 → ℝ)‖)
    (hu₀_pos : 0 < ‖(![-(w 0 1), w 0 0] : Fin 2 → ℝ)‖)
    (hr2_lt0 : a' 0 ⬝ᵥ r 2 < 1) (hr3_lt0 : a' 0 ⬝ᵥ r 3 < 1)
    (halt : HasAlternatingQuadRatio r w) :
    IsExtremeCCGF (affineLattice b) (gauge (halfspaceInter a' (fun _ ↦ 1))) := by
  obtain ⟨r', hord'⟩ := hquad'.exists_isOrderedPlanarQuad
  obtain ⟨a'', c'', hirr'', hK'', hfac''⟩ := hord'.exists_ordered_halfspaceRep
  choose σ_fun hσ_fun using fun k : Fin 4 ↦
    (isFacet_halfspaceInter_iff hirr').mp (hK'' ▸ halfspaceFacet_isFacet hirr'' k)
  have hσ_inj : Function.Injective σ_fun := fun k₁ k₂ heq ↦
    halfspaceFacet_injective hirr'' ((hσ_fun k₁).trans (heq ▸ (hσ_fun k₂).symm))
  let σ : Fin 4 ≃ Fin 4 :=
    Equiv.ofBijective σ_fun ((Fintype.bijective_iff_injective_and_card σ_fun).mpr ⟨hσ_inj, rfl⟩)
  have hσ_seg : ∀ k : Fin 4, segment ℝ (r' k) (r' (k + 1)) = halfspaceFacet a' (fun _ ↦ 1) (σ k) :=
    fun k ↦ (hfac'' k).symm.trans (hσ_fun k)
  have hw'_seg : ∀ k : Fin 4, w (σ k) ∈ segment ℝ (r' k) (r' (k + 1)) := fun k ↦
    (hσ_seg k).symm ▸ mem_halfspaceFacet_iff.mpr
      ⟨fun j ↦ if hj : j = σ k then hj ▸ (hw_act' (σ k)).le else (hw_lt' (σ k) j hj).le,
        hw_act' (σ k)⟩
  have hw'_open : ∀ k : Fin 4, w (σ k) ∈ openSegment ℝ (r' k) (r' (k + 1)) := fun k ↦
    hord'.mem_openSegment_of_maximalLatticeFree hmax' (hwS (σ k)) (hw'_seg k)
  exact (isExtremeCCGF_gauge_of_isPlanarQuad_iff hord' hmax' h0' (fun k ↦ hwS (σ k)) hw'_seg).mpr <|
    not_hasAlternatingQuadRatio_of_tilted_quad hord hord' hirr hirr' hK rfl hfac hw_open ht ha'0
      ha'_other hu_coords hu₀_pos hr2_lt0 hr3_lt0 halt hσ_seg hw'_open

/-- **Single-facet tilt perturbation of planar quadrilaterals**: for every maximal
`(b + ℤ²)`-free planar quadrilateral `K` with `0 ∈ interior K` and every `ε > 0`, there exists a
maximal `(b + ℤ²)`-free planar quadrilateral `K'` with `0 ∈ interior K'` whose Minkowski gauge is
an extreme continuous CGF for `affineLattice b` within `ε` of `gauge K` in both `l1SphereSup` of
the absolute difference and `l1SphereNorm`. -/
theorem exists_isExtremeCCGF_isPlanarQuad_l1SphereSup_lt {b : Fin 2 → ℝ}
    {K : Set (Fin 2 → ℝ)} (hquad : IsPlanarQuad K)
    (hmax : IsMaximalLatticeFreeConvex (affineLattice b) K)
    (h0 : (0 : Fin 2 → ℝ) ∈ interior K) {ε : ℝ} (hε : 0 < ε) :
    ∃ K' : Set (Fin 2 → ℝ),
      IsPlanarQuad K' ∧
      IsMaximalLatticeFreeConvex (affineLattice b) K' ∧
      (0 : Fin 2 → ℝ) ∈ interior K' ∧
      IsExtremeCCGF (affineLattice b) (gauge K') ∧
      l1SphereSup (fun r ↦ |gauge K r - gauge K' r|) < ε ∧
      l1SphereNorm (gauge K - gauge K') < ε := by
  by_cases hext : IsExtremeCCGF (affineLattice b) (gauge K)
  · have hnorm0 : l1SphereNorm (gauge K - gauge K) < ε :=
      (l1SphereNorm_sub_le_of_forall le_rfl fun r _ ↦ by simp).trans_lt hε
    have hsup0 : l1SphereSup (fun r ↦ |gauge K r - gauge K r|) < ε := by
      rwa [show l1SphereSup (fun r ↦ |gauge K r - gauge K r|) =
        l1SphereNorm (gauge K - gauge K) by rw [l1SphereSup_def, l1SphereNorm_def]; rfl]
    exact ⟨K, hquad, hmax, h0, hext, hsup0, hnorm0⟩
  obtain ⟨r, a, w, hord, hirr, hK, hfac, hwS, hw_act, hw_lt, hw_open, halt, hKS⟩ :=
    exists_normalized_ordered_quad_lattice_points hquad hmax h0 hext
  obtain ⟨_, hlt_r⟩ := ordered_quad_vertex_active_strict hord hirr hK hfac
  -- Construct unit vector `u` orthogonal to `w 0`.
  let u₀ : Fin 2 → ℝ := ![-(w 0 1), w 0 0]
  have hu₀_ne : u₀ ≠ 0 := fun h0' ↦ by
    have h1 : w 0 1 = 0 := by simpa [u₀] using congrFun h0' 0
    have h00 : w 0 0 = 0 := by simpa [u₀] using congrFun h0' 1
    have hw0_zero : w 0 = 0 := funext fun j ↦ match j with | 0 => h00 | 1 => h1
    have := hw_act 0; rw [hw0_zero, dotProduct_zero] at this; norm_num at this
  have hu₀_pos : 0 < ‖u₀‖ := norm_pos_iff.mpr hu₀_ne
  let u : Fin 2 → ℝ := ‖u₀‖⁻¹ • u₀
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu₀_pos.le), inv_mul_cancel₀ hu₀_pos.ne']
  have hu_orth_w0 : u ⬝ᵥ w 0 = 0 := by
    simp only [u, u₀, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  have hu_coords : u 0 = -(w 0 1) / ‖u₀‖ ∧ u 1 = w 0 0 / ‖u₀‖ := by
    simp [u, u₀, inv_mul_eq_div, neg_div]
  -- Choose perturbation scale `t > 0`.
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := exists_pos_perturbed_halfspaceInter_inter_affineLattice_subset
    (b := b) (hK ▸ hquad.isBounded) (hK ▸ ⟨0, interior_subset h0⟩)
  let pts : Fin 5 → Fin 2 → ℝ := ![w 1, w 2, w 3, r 2, r 3]
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := exists_pos_forall_dotProduct_add_smul_lt_one (a := a 0) (u := u)
    (x := pts) fun k ↦ match k with
      | 0 => hw_lt 1 0 (by decide) | 1 => hw_lt 2 0 (by decide) | 2 => hw_lt 3 0 (by decide)
      | 3 => hlt_r 0 2 (by decide) (by decide) | 4 => hlt_r 0 3 (by decide) (by decide)
  let t : ℝ := min (ε / 2) (min δ₁ δ₂)
  have ht_pos : 0 < t := lt_min (half_pos hε) (lt_min hδ₁_pos hδ₂_pos)
  have ht_le_ε2 : t ≤ ε / 2 := min_le_left _ _
  have ht_le_δ₁ : t ≤ δ₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hpts_lt : ∀ k : Fin 5, (a 0 + t • u) ⬝ᵥ pts k < 1 :=
    hδ₂ t ht_pos ((min_le_right _ _).trans (min_le_right _ _))
  -- Define tilted half-space family `a'` and polyhedron `K'`.
  let a' : Fin 4 → Fin 2 → ℝ := fun i ↦ if i = 0 then a 0 + t • u else a i
  set K' : Set (Fin 2 → ℝ) := halfspaceInter a' (fun _ ↦ 1)
  have ha'0 : a' 0 = a 0 + t • u := rfl
  have ha'_other : ∀ i : Fin 4, i ≠ 0 → a' i = a i :=
    fun i hi ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hi
  have ha'_diff : ∀ i : Fin 4, ‖a' i - a i‖ ≤ t := fun i ↦ by
    by_cases hi : i = 0
    · subst hi
      rw [ha'0, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht_pos.le, hu_norm, mul_one]
    · rw [ha'_other i hi, sub_self, norm_zero]; exact ht_pos.le
  obtain ⟨hbdd', hlat_sub⟩ := hδ₁ a' (fun _ ↦ 1) (fun i ↦ (ha'_diff i).trans ht_le_δ₁)
    (fun _ ↦ by simpa using hδ₁_pos.le)
  have hw_act' : ∀ i : Fin 4, a' i ⬝ᵥ w i = 1 := fun i ↦ by
    by_cases hi : i = 0
    · subst hi
      rw [ha'0, add_dotProduct, hw_act 0, smul_dotProduct, smul_eq_mul, hu_orth_w0, mul_zero,
        add_zero]
    · rw [ha'_other i hi, hw_act i]
  have hw_lt' : ∀ i j : Fin 4, j ≠ i → a' j ⬝ᵥ w i < 1 := fun i j hji ↦ by
    by_cases hj : j = 0
    · subst hj
      match i with
      | 0 => exact absurd rfl hji
      | 1 => exact hpts_lt 0
      | 2 => exact hpts_lt 1
      | 3 => exact hpts_lt 2
    · rw [ha'_other j hj]; exact hw_lt i j hji
  have hirr' : IsIrredundantHalfspaceRep a' (fun _ ↦ 1) :=
    isIrredundantHalfspaceRep_iff.mpr
      ⟨fun i h0' ↦ by have := hw_act' i; rw [h0', zero_dotProduct] at this; norm_num at this,
        ⟨0, fun _ ↦ by simp⟩, fun i ↦ ⟨w i, hw_act' i, fun j hji ↦ hw_lt' i j hji⟩⟩
  have hquad' : IsPlanarQuad K' := ⟨hbdd', a', fun _ ↦ 1, hirr', rfl⟩
  have h0' : (0 : Fin 2 → ℝ) ∈ interior K' := zero_mem_interior_halfspaceInter_one a'
  have hlf' : IsLatticeFreeOn (affineLattice b) K' := by
    rw [isLatticeFreeOn_iff, Set.disjoint_left]
    intro s hs_int hs_lat
    have hs_K : s ∈ K ∩ affineLattice b := hK.symm ▸ hlat_sub ⟨interior_subset hs_int, hs_lat⟩
    obtain ⟨i, rfl⟩ := (hKS ▸ hs_K : s ∈ Set.range w)
    rw [interior_halfspaceInter_eq hirr'.2.1] at hs_int
    exact (hs_int i).ne (hw_act' i)
  have hmax' : IsMaximalLatticeFreeConvex (affineLattice b) K' :=
    isMaximalLatticeFreeConvex_halfspaceInter_of_facet_points hirr' hlf' fun i ↦
      ⟨w i, (mem_intrinsicInterior_halfspaceFacet_iff hirr' i).mpr
        ⟨hw_act' i, fun j hji ↦ hw_lt' i j hji⟩, hwS i⟩
  have hext' : IsExtremeCCGF (affineLattice b) (gauge K') :=
    isExtremeCCGF_of_tilted_quad hord hirr hirr' hK hfac hwS hw_open hw_act' hw_lt' hquad' hmax' h0'
      ht_pos ha'0 ha'_other hu_coords hu₀_pos (hpts_lt 3) (hpts_lt 4) halt
  -- Distance bounds in `l1SphereNorm` and `l1SphereSup`.
  have hnorm_lt : l1SphereNorm (gauge K - gauge K') < ε := by
    rw [hK]
    refine (l1SphereNorm_gauge_halfspaceInter_one_sub_le a a' Finset.univ_nonempty).trans_lt ?_
    refine (Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_).trans_lt (by linarith)
    rw [norm_sub_rev]; exact ha'_diff i
  have hsup_lt : l1SphereSup (fun r ↦ |gauge K r - gauge K' r|) < ε := by
    rwa [show l1SphereSup (fun r ↦ |gauge K r - gauge K' r|) =
      l1SphereNorm (gauge K - gauge K') by rw [l1SphereSup_def, l1SphereNorm_def]; rfl]
  exact ⟨K', hquad', hmax', h0', hext', hsup_lt, hnorm_lt⟩

/-- **Planar density of extreme continuous CGFs** (two-sided `l1SphereNorm` form): for every
`b : Fin 2 → ℝ`, every minimal continuous cut-generating function `ψ` for `affineLattice b`, and
every `ε > 0`, there exists an extreme continuous cut-generating function `ψ'` for `affineLattice b`
with `l1SphereNorm (ψ - ψ') < ε`. -/
theorem exists_isExtremeCCGF_l1SphereNorm_lt_planar {b : Fin 2 → ℝ}
    {ψ : (Fin 2 → ℝ) → ℝ} (hψ : IsMinimalCCGF (affineLattice b) ψ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ ψ' : (Fin 2 → ℝ) → ℝ,
      IsExtremeCCGF (affineLattice b) ψ' ∧ l1SphereNorm (ψ - ψ') < ε := by
  obtain ⟨K, hmax, h0, rfl⟩ :=
    isMinimalCCGF_affineLattice_iff_exists_maximalLatticeFree_gauge.mp hψ
  rcases planar_maximalLatticeFree_trichotomy hmax ⟨0, h0⟩ with hsplit | hsimp | hquad
  · exact ⟨gauge K, isExtremeCCGF_gauge_of_isSplitPolyhedron hsplit hmax h0,
      (l1SphereNorm_sub_le_of_forall le_rfl fun r _ ↦ by simp).trans_lt hε⟩
  · exact ⟨gauge K, isExtremeCCGF_gauge_of_isFullDimSimplex_planar hsimp hmax h0,
      (l1SphereNorm_sub_le_of_forall le_rfl fun r _ ↦ by simp).trans_lt hε⟩
  · obtain ⟨K', _, _, _, hext', _, hnorm'⟩ :=
      exists_isExtremeCCGF_isPlanarQuad_l1SphereSup_lt hquad hmax h0 hε
    exact ⟨gauge K', hext', hnorm'⟩

/-- **Planar density of extreme continuous CGFs** (one-sided `l1SphereSup` form): for every
`b : Fin 2 → ℝ`, every minimal continuous cut-generating function `ψ` for `affineLattice b`, and
every `ε > 0`, there exists an extreme continuous cut-generating function `ψ'` for `affineLattice b`
with `l1SphereSup (ψ - ψ') < ε`. -/
theorem exists_isExtremeCCGF_l1SphereSup_lt_planar {b : Fin 2 → ℝ}
    {ψ : (Fin 2 → ℝ) → ℝ} (hψ : IsMinimalCCGF (affineLattice b) ψ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ ψ' : (Fin 2 → ℝ) → ℝ,
      IsExtremeCCGF (affineLattice b) ψ' ∧ l1SphereSup (ψ - ψ') < ε := by
  obtain ⟨ψ', hext', hnorm⟩ := exists_isExtremeCCGF_l1SphereNorm_lt_planar hψ hε
  have hcont : Continuous (ψ - ψ') :=
    (continuous_of_isSublinear (isSublinear_of_isMinimalCCGF hψ)).sub
      (continuous_of_isSublinear (isSublinear_of_isMinimalCCGF hext'.isMinimalCCGF))
  have hbdd : BddAbove ((fun r ↦ |(ψ - ψ') r|) '' l1Sphere) :=
    (isCompact_l1Sphere.image hcont.abs).bddAbove
  exact ⟨ψ', hext', (l1SphereSup_le_l1SphereNorm hbdd).trans_lt hnorm⟩

end PlanarDensity

/-! ### 3. Nontrivial witnesses on `Fin 2 → ℝ` -/

section Witnesses

private def diamondRowsFinTwo : Fin 4 → Fin 2 → ℝ :=
  ![![1, -1], ![1, 1], ![-1, 1], ![-1, -1]]

private def diamondVertsFinTwo : Fin 4 → Fin 2 → ℝ :=
  ![![0, -1], ![1, 0], ![0, 1], ![-1, 0]]

private def triangleRowsFinTwo : Fin 3 → Fin 2 → ℝ :=
  ![![-2, 0], ![0, -2], ![1, 1]]

private lemma mem_diamond_iff (x : Fin 2 → ℝ) :
    x ∈ halfspaceInter diamondRowsFinTwo (fun _ ↦ 1) ↔ |x 0| + |x 1| ≤ 1 := by
  rw [mem_halfspaceInter_iff]
  constructor
  · intro h
    have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
    simp only [diamondRowsFinTwo, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2 h3
    rcases abs_cases (x 0) with ⟨ha0, _⟩ | ⟨ha0, _⟩ <;>
      rcases abs_cases (x 1) with ⟨ha1, _⟩ | ⟨ha1, _⟩ <;> linarith
  · intro h i
    have h0a := le_abs_self (x 0); have h0b := neg_le_abs (x 0)
    have h1a := le_abs_self (x 1); have h1b := neg_le_abs (x 1)
    match i with
    | 0 | 1 | 2 | 3 =>
      simp only [diamondRowsFinTwo, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]
      linarith

private lemma diamond_isOrderedPlanarQuad
    (hirr : IsIrredundantHalfspaceRep diamondRowsFinTwo (fun _ ↦ 1)) :
    IsOrderedPlanarQuad (halfspaceInter diamondRowsFinTwo (fun _ ↦ 1)) diamondVertsFinTwo := by
  set K : Set (Fin 2 → ℝ) := halfspaceInter diamondRowsFinTwo (fun _ ↦ 1)
  have hmem_v : ∀ i : Fin 4, diamondVertsFinTwo i ∈ K := fun i ↦
    (mem_diamond_iff _).mpr (by fin_cases i <;> norm_num [diamondVertsFinTwo])
  have hact_v : ∀ i : Fin 4, diamondRowsFinTwo i ⬝ᵥ diamondVertsFinTwo i = 1 ∧
      diamondRowsFinTwo i ⬝ᵥ diamondVertsFinTwo (i + 1) = 1 := fun i ↦
    ⟨by fin_cases i <;> norm_num [diamondRowsFinTwo, diamondVertsFinTwo, dotProduct,
        Fin.sum_univ_two],
      by fin_cases i <;> norm_num [diamondRowsFinTwo, diamondVertsFinTwo, dotProduct,
        Fin.sum_univ_two]⟩
  have hr_inj : Function.Injective diamondVertsFinTwo := fun i j h ↦ by
    match i, j with
    | 0, 0 | 1, 1 | 2, 2 | 3, 3 => rfl
    | 0, 2 | 2, 0 => exact absurd (congrFun h 1) (by norm_num [diamondVertsFinTwo])
    | 0, 1 | 0, 3 | 1, 0 | 1, 2 | 1, 3 | 2, 1 | 2, 3 | 3, 0 | 3, 1 | 3, 2 =>
      exact absurd (congrFun h 0) (by norm_num [diamondVertsFinTwo])
  have hK_hull : K = convexHull ℝ (Set.range diamondVertsFinTwo) := by
    refine Subset.antisymm (fun x hx ↦ ?_)
      (convexHull_min (by rintro _ ⟨i, rfl⟩; exact hmem_v i) (convex_halfspaceInter _ _))
    have hx1 := (mem_diamond_iff x).mp hx
    let c : Fin 4 → ℝ := ![
      (|x 1| - x 1) / 2 + (1 - |x 0| - |x 1|) / 4, (|x 0| + x 0) / 2 + (1 - |x 0| - |x 1|) / 4,
      (|x 1| + x 1) / 2 + (1 - |x 0| - |x 1|) / 4, (|x 0| - x 0) / 2 + (1 - |x 0| - |x 1|) / 4]
    have hc_nn : ∀ i : Fin 4, 0 ≤ c i := fun i ↦ by
      match i with
      | 0 | 1 | 2 | 3 =>
        simp only [c, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        linarith [le_abs_self (x 0), neg_le_abs (x 0), le_abs_self (x 1), neg_le_abs (x 1)]
    have hc_sum : ∑ i : Fin 4, c i = 1 := by
      simp only [c, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]; ring
    have hc_comb : ∑ i : Fin 4, c i • diamondVertsFinTwo i = x := by
      ext j; match j with
      | 0 | 1 =>
        simp only [c, diamondVertsFinTwo, Fin.sum_univ_four, Finset.sum_apply, Pi.smul_apply,
          smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
    rw [← hc_comb]
    exact (convex_convexHull ℝ _).sum_mem (fun i _ ↦ hc_nn i) hc_sum
      fun i _ ↦ subset_convexHull ℝ _ ⟨i, rfl⟩
  have hK_ext : K.extremePoints ℝ = Set.range diamondVertsFinTwo := by
    refine Subset.antisymm (hK_hull ▸ extremePoints_convexHull_subset) ?_
    rintro _ ⟨i, rfl⟩
    rw [show K = halfspaceInter diamondRowsFinTwo (fun _ ↦ 1) from rfl, halfspaceInter_def,
      Matrix.mem_extremePoints_halfspacePolyhedron_iff]
    refine ⟨fun j ↦ mem_halfspaceInter_iff.mp (hmem_v i) j, fun v hv ↦ ?_⟩
    have hv_dot : ∀ k : Fin 4, diamondRowsFinTwo k ⬝ᵥ diamondVertsFinTwo i = 1 →
        diamondRowsFinTwo k ⬝ᵥ v = 0 := fun k hk ↦ hv k hk
    have h1 := hv_dot i (hact_v i).1
    have h2 := hv_dot (i + 3)
      (by simpa [(by decide : ∀ k : Fin 4, (k + 3) + 1 = k) i] using (hact_v (i + 3)).2)
    match i with
    | 0 | 1 | 2 | 3 =>
      norm_num [diamondRowsFinTwo, dotProduct, Fin.sum_univ_two] at h1 h2
      ext j; match j with | 0 | 1 => simp; linarith
  have hfac_eq : ∀ i : Fin 4, halfspaceFacet diamondRowsFinTwo (fun _ ↦ 1) i =
      segment ℝ (diamondVertsFinTwo i) (diamondVertsFinTwo (i + 1)) := fun i ↦ by
    refine Subset.antisymm (fun x hx ↦ ?_) ((convex_halfspaceFacet _ _ _).segment_subset
      (mem_halfspaceFacet_iff.mpr ⟨hmem_v i, (hact_v i).1⟩)
      (mem_halfspaceFacet_iff.mpr ⟨hmem_v (i + 1), (hact_v i).2⟩))
    have hxK := (mem_diamond_iff x).mp hx.1
    have hxeq := (mem_halfspaceFacet_iff.mp hx).2
    have h0a := le_abs_self (x 0); have h0b := neg_le_abs (x 0); have h0n := abs_nonneg (x 0)
    have h1a := le_abs_self (x 1); have h1b := neg_le_abs (x 1); have h1n := abs_nonneg (x 1)
    match i with
    | 0 =>
      norm_num [diamondRowsFinTwo, dotProduct, Fin.sum_univ_two] at hxeq
      refine ⟨1 - x 0, x 0, by linarith, by linarith, by ring, ?_⟩
      ext j; fin_cases j <;> simp [diamondVertsFinTwo]; linarith
    | 1 =>
      norm_num [diamondRowsFinTwo, dotProduct, Fin.sum_univ_two] at hxeq
      refine ⟨x 0, 1 - x 0, by linarith, by linarith, by ring, ?_⟩
      ext j; fin_cases j <;> simp [diamondVertsFinTwo]; linarith
    | 2 =>
      norm_num [diamondRowsFinTwo, dotProduct, Fin.sum_univ_two] at hxeq
      refine ⟨1 + x 0, -x 0, by linarith, by linarith, by ring, ?_⟩
      ext j; fin_cases j <;> simp [diamondVertsFinTwo]; linarith
    | 3 =>
      norm_num [diamondRowsFinTwo, dotProduct, Fin.sum_univ_two] at hxeq
      refine ⟨-x 0, 1 + x 0, by linarith, by linarith, by ring, ?_⟩
      ext j; fin_cases j <;> simp [diamondVertsFinTwo]; linarith
  exact ⟨hK_hull, hr_inj, hK_ext, fun i ↦ hfac_eq i ▸ halfspaceFacet_isFacet hirr i⟩

/-- Non-extreme minimal planar quadrilateral witness on `Fin 2 → ℝ`: for `b = (1/2, 1/2)`, the
diamond `K = {x | |x 0| + |x 1| ≤ 1}` is a maximal `(b + ℤ²)`-free planar quadrilateral with
`0 ∈ interior K` whose edge lattice points `(±1/2, ±1/2)` bisect its four edges, so `gauge K` is a
minimal but non-extreme continuous CGF for `affineLattice b`. -/
theorem exists_nonExtreme_isMinimalCCGF_planar_quad_fin_two :
    ∃ (b : Fin 2 → ℝ) (K : Set (Fin 2 → ℝ)),
      IsPlanarQuad K ∧
      IsMaximalLatticeFreeConvex (affineLattice b) K ∧
      (0 : Fin 2 → ℝ) ∈ interior K ∧
      IsMinimalCCGF (affineLattice b) (gauge K) ∧
      ¬ IsExtremeCCGF (affineLattice b) (gauge K) := by
  let b : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  set K : Set (Fin 2 → ℝ) := halfspaceInter diamondRowsFinTwo (fun _ ↦ 1)
  let w : Fin 4 → Fin 2 → ℝ :=
    ![![1 / 2, -1 / 2], ![1 / 2, 1 / 2], ![-1 / 2, 1 / 2], ![-1 / 2, -1 / 2]]
  have hw_act : ∀ i : Fin 4, diamondRowsFinTwo i ⬝ᵥ w i = 1 := fun i ↦ by
    fin_cases i <;> norm_num [diamondRowsFinTwo, w, dotProduct, Fin.sum_univ_two]
  have hw_lt : ∀ i j : Fin 4, j ≠ i → diamondRowsFinTwo j ⬝ᵥ w i < 1 := fun i j hji ↦ by
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hji |
      norm_num [diamondRowsFinTwo, w, dotProduct, Fin.sum_univ_two]
  have hbdd : Bornology.IsBounded K :=
    Metric.isBounded_iff_subset_closedBall (c := (0 : Fin 2 → ℝ)).mpr ⟨1, fun x hx ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]
      have h := (mem_diamond_iff x).mp hx
      exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j ↦ by
        rw [Real.norm_eq_abs]; match j with
        | 0 => linarith [abs_nonneg (x 1)]
        | 1 => linarith [abs_nonneg (x 0)]⟩
  have hirr : IsIrredundantHalfspaceRep diamondRowsFinTwo (fun _ ↦ 1) :=
    isIrredundantHalfspaceRep_iff.mpr
      ⟨fun i h0 ↦ by fin_cases i <;> (have := congrFun h0 0; norm_num [diamondRowsFinTwo] at this),
        ⟨0, fun _ ↦ by simp⟩, fun i ↦ ⟨w i, hw_act i, fun j hji ↦ hw_lt i j hji⟩⟩
  have hquad : IsPlanarQuad K := ⟨hbdd, diamondRowsFinTwo, fun _ ↦ 1, hirr, rfl⟩
  have h0 : (0 : Fin 2 → ℝ) ∈ interior K := zero_mem_interior_halfspaceInter_one diamondRowsFinTwo
  have hlf : IsLatticeFreeOn (affineLattice b) K := by
    rw [isLatticeFreeOn_iff, interior_halfspaceInter_eq hirr.2.1, Set.disjoint_left]
    intro x hx hlat
    obtain ⟨z, rfl⟩ := mem_affineLattice_iff.mp hlat
    have h0' := hx 0; have h1' := hx 1; have h2' := hx 2; have h3' := hx 3
    simp only [diamondRowsFinTwo, b, Pi.add_apply, intCastVec_apply, dotProduct, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0' h1' h2' h3'
    have hz_half : ∀ k : ℤ, (1 / 2 : ℝ) ≤ |1 / 2 + (k : ℝ)| := fun k ↦ by
      have h1 : (1 : ℝ) ≤ |(2 * (k : ℝ) + 1)| := by
        exact_mod_cast Int.one_le_abs (by omega : (2 * k + 1 : ℤ) ≠ 0)
      have h2 : |2 * (k : ℝ) + 1| = 2 * |1 / 2 + (k : ℝ)| := by
        rw [show (2 : ℝ) * (k : ℝ) + 1 = 2 * (1 / 2 + (k : ℝ)) by ring, abs_mul,
          abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    have hz0 := hz_half (z 0); have hz1 := hz_half (z 1)
    rcases abs_cases (1 / 2 + (z 0 : ℝ)) with ⟨ha0, _⟩ | ⟨ha0, _⟩ <;>
      rcases abs_cases (1 / 2 + (z 1 : ℝ)) with ⟨ha1, _⟩ | ⟨ha1, _⟩ <;> linarith
  have hwS : ∀ i : Fin 4, w i ∈ affineLattice b := fun i ↦ by
    fin_cases i
    · exact mem_affineLattice_iff.mpr ⟨![0, -1], by ext j; fin_cases j <;> norm_num [b, w]⟩
    · exact mem_affineLattice_iff.mpr ⟨![0, 0], by ext j; fin_cases j <;> norm_num [b, w]⟩
    · exact mem_affineLattice_iff.mpr ⟨![-1, 0], by ext j; fin_cases j <;> norm_num [b, w]⟩
    · exact mem_affineLattice_iff.mpr ⟨![-1, -1], by ext j; fin_cases j <;> norm_num [b, w]⟩
  have hmax : IsMaximalLatticeFreeConvex (affineLattice b) K :=
    isMaximalLatticeFreeConvex_halfspaceInter_of_facet_points hirr hlf fun i ↦
      ⟨w i, (mem_intrinsicInterior_halfspaceFacet_iff hirr i).mpr
        ⟨hw_act i, fun j hji ↦ hw_lt i j hji⟩, hwS i⟩
  have hord : IsOrderedPlanarQuad K diamondVertsFinTwo := diamond_isOrderedPlanarQuad hirr
  have hw_mid : ∀ i : Fin 4, w i =
      (1 - (1 / 2 : ℝ)) • diamondVertsFinTwo i + (1 / 2 : ℝ) • diamondVertsFinTwo (i + 1) :=
    fun i ↦ by fin_cases i <;> ext j <;> fin_cases j <;> norm_num [diamondVertsFinTwo, w]
  have hwseg : ∀ i : Fin 4, w i ∈ segment ℝ (diamondVertsFinTwo i) (diamondVertsFinTwo (i + 1)) :=
    fun i ↦ ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by rw [hw_mid i]; norm_num⟩
  have halt : HasAlternatingQuadRatio diamondVertsFinTwo w :=
    (hasAlternatingQuadRatio_iff_of_openSegment_weights
      (fun i ↦ hord.injective.ne ((by decide : ∀ k : Fin 4, k ≠ k + 1) i))
      (fun _ ↦ by norm_num) hw_mid).mpr (by norm_num)
  refine ⟨b, K, hquad, hmax, h0, isMinimalCCGF_gauge_of_isMaximalLatticeFreeConvex hmax h0, ?_⟩
  rw [isExtremeCCGF_gauge_of_isPlanarQuad_iff hord hmax h0 hwS hwseg]
  exact not_not.mpr halt

/-- Extreme minimal planar triangle witness on `Fin 2 → ℝ`: for `b = (1/2, 1/2)`, the triangle
`K = {(x, y) | -1/2 ≤ x ∧ -1/2 ≤ y ∧ x + y ≤ 1}` is a maximal `(b + ℤ²)`-free full-dimensional
triangle with `0 ∈ interior K`, so `gauge K` is both minimal and extreme for `affineLattice b`. -/
theorem exists_extreme_isMinimalCCGF_planar_triangle_fin_two :
    ∃ (b : Fin 2 → ℝ) (K : Set (Fin 2 → ℝ)),
      IsFullDimSimplex K ∧
      IsMaximalLatticeFreeConvex (affineLattice b) K ∧
      (0 : Fin 2 → ℝ) ∈ interior K ∧
      IsMinimalCCGF (affineLattice b) (gauge K) ∧
      IsExtremeCCGF (affineLattice b) (gauge K) := by
  let b : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  set K : Set (Fin 2 → ℝ) := halfspaceInter triangleRowsFinTwo (fun _ ↦ 1)
  let w : Fin 3 → Fin 2 → ℝ := ![![-1 / 2, 1 / 2], ![1 / 2, -1 / 2], ![1 / 2, 1 / 2]]
  have hw_act : ∀ i : Fin 3, triangleRowsFinTwo i ⬝ᵥ w i = 1 := fun i ↦ by
    fin_cases i <;> norm_num [triangleRowsFinTwo, w, dotProduct, Fin.sum_univ_two]
  have hw_lt : ∀ i j : Fin 3, j ≠ i → triangleRowsFinTwo j ⬝ᵥ w i < 1 := fun i j hji ↦ by
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hji |
      norm_num [triangleRowsFinTwo, w, dotProduct, Fin.sum_univ_two]
  have hirr : IsIrredundantHalfspaceRep triangleRowsFinTwo (fun _ ↦ 1) :=
    isIrredundantHalfspaceRep_iff.mpr
      ⟨fun i h0 ↦ by
        fin_cases i
        · have := congrFun h0 0; norm_num [triangleRowsFinTwo] at this
        · have := congrFun h0 1; norm_num [triangleRowsFinTwo] at this
        · have := congrFun h0 0; norm_num [triangleRowsFinTwo] at this,
        ⟨0, fun _ ↦ by simp⟩, fun i ↦ ⟨w i, hw_act i, fun j hji ↦ hw_lt i j hji⟩⟩
  have hbdd : Bornology.IsBounded K :=
    Metric.isBounded_iff_subset_closedBall (c := (0 : Fin 2 → ℝ)).mpr ⟨3 / 2, fun x hx ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]
      have h0 := mem_halfspaceInter_iff.mp hx 0
      have h1 := mem_halfspaceInter_iff.mp hx 1
      have h2 := mem_halfspaceInter_iff.mp hx 2
      simp only [triangleRowsFinTwo, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2
      exact (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun j ↦ by
        rw [Real.norm_eq_abs, abs_le]; match j with | 0 | 1 => constructor <;> linarith⟩
  have hsimp : IsFullDimSimplex K :=
    (isFullDimSimplex_iff_exists_irredundant_halfspaceInter hbdd).mpr
      ⟨triangleRowsFinTwo, fun _ ↦ 1, hirr, rfl⟩
  have h0 : (0 : Fin 2 → ℝ) ∈ interior K := zero_mem_interior_halfspaceInter_one triangleRowsFinTwo
  have hlf : IsLatticeFreeOn (affineLattice b) K := by
    rw [isLatticeFreeOn_iff, interior_halfspaceInter_eq hirr.2.1, Set.disjoint_left]
    intro x hx hlat
    obtain ⟨z, rfl⟩ := mem_affineLattice_iff.mp hlat
    have h0' := hx 0; have h1' := hx 1; have h2' := hx 2
    simp only [triangleRowsFinTwo, b, Pi.add_apply, intCastVec_apply, dotProduct, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0' h1' h2'
    have hz0 : (-1 : ℤ) < z 0 := by exact_mod_cast (by linarith : (-1 : ℝ) < (z 0 : ℝ))
    have hz1 : (-1 : ℤ) < z 1 := by exact_mod_cast (by linarith : (-1 : ℝ) < (z 1 : ℝ))
    have hsum : z 0 + z 1 < (0 : ℤ) := by exact_mod_cast (by linarith : (z 0 : ℝ) + (z 1 : ℝ) < 0)
    omega
  have hwS : ∀ i : Fin 3, w i ∈ affineLattice b := fun i ↦ by
    fin_cases i
    · exact mem_affineLattice_iff.mpr ⟨![-1, 0], by ext j; fin_cases j <;> norm_num [b, w]⟩
    · exact mem_affineLattice_iff.mpr ⟨![0, -1], by ext j; fin_cases j <;> norm_num [b, w]⟩
    · exact mem_affineLattice_iff.mpr ⟨![0, 0], by ext j; fin_cases j <;> norm_num [b, w]⟩
  have hmax : IsMaximalLatticeFreeConvex (affineLattice b) K :=
    isMaximalLatticeFreeConvex_halfspaceInter_of_facet_points hirr hlf fun i ↦
      ⟨w i, (mem_intrinsicInterior_halfspaceFacet_iff hirr i).mpr
        ⟨hw_act i, fun j hji ↦ hw_lt i j hji⟩, hwS i⟩
  have hext : IsExtremeCCGF (affineLattice b) (gauge K) :=
    isExtremeCCGF_gauge_of_isFullDimSimplex_planar hsimp hmax h0
  exact ⟨b, K, hsimp, hmax, h0, hext.isMinimalCCGF, hext⟩

end Witnesses

end Optimization.LatticeFree
