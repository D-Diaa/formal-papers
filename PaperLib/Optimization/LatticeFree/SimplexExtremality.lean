module

public import PaperLib.Optimization.LatticeFree.SimplexFacetDuality
public import PaperLib.Optimization.LatticeFree.CornerRay

/-!
# Simplex CCGF Extremality and Isolation of Affine-Deficient Simplices

Extremality criteria and perturbation isolation theorems for full-dimensional maximal
affine-lattice-free simplices $K \subseteq \mathbb{R}^n$:

1. **Affine-hull extremality characterization for maximal lattice-free simplices**
   (`\label{thm:extreme-simplices}`): combining the bounded BCCZ cut-facet equivalence
   (`isExtremeCCGF_gauge_iff_isCutFacet_of_isBounded`) with simplex barycentric matrix-rank
   duality (`IsFullDimSimplex.isCutFacet_continuousFeasibleSet_iff_affineSpan_eq_top`), for
   every full-dimensional maximal `(affineLattice b)`-free simplex `K ⊆ (Fin n → ℝ)` with
   `0 ∈ interior K`, `gauge K` is an extreme continuous cut-generating function for
   `affineLattice b` if and only if `affineSpan ℝ (K ∩ affineLattice b) = ⊤`
   (`isExtremeCCGF_gauge_simplex_iff_affineSpan_eq_top`), equivalently
   `Module.finrank ℝ (affineSpan ℝ (K ∩ affineLattice b)).direction = n`
   (`isExtremeCCGF_gauge_simplex_iff_finrank_eq`). Note that this generalizes the paper's
   statement by omitting the superfluous unique-lattice-point-per-facet hypothesis.
2. **Lattice-vertex convex hull extremality**: every maximal `(affineLattice b)`-free convex
   hull `convexHull ℝ (Set.range v)` of finitely many points `v j ∈ affineLattice b` with
   `0 ∈ interior (convexHull ℝ (Set.range v))` has extreme gauge
   (`isExtremeCCGF_gauge_convexHull_of_forall_mem`).
3. **Open-ball isolation of affine-deficient maximal lattice-free simplices**
   (`\label{thm:negative}`): if `K` is a full-dimensional maximal `(affineLattice b)`-free
   simplex with `0 ∈ interior K`, a unique point of `affineLattice b` on each facet, and
   `affineSpan ℝ (frontier K ∩ affineLattice b) < ⊤`, then there exists `ε > 0` such that no
   minimal CCGF `ψ` within one-sided `ℓ₁`-sphere distance `l1SphereSup (gauge K - ψ) < ε` is
   extreme (`exists_pos_not_isExtremeCCGF_of_l1SphereSup_lt`), yielding a uniform positive
   lower bound `ε ≤ l1SphereSup (fun r ↦ |gauge K r - ψ r|)` and
   `ε ≤ l1SphereNorm (gauge K - ψ)` over all extreme CCGFs `ψ`
   (`exists_pos_not_isExtremeCCGF_of_simplex_affineSpan_lt_top`).
4. **Nontrivial witness on `Fin 2 → ℝ`**: the centered maximal `((1/2, 1/2) + ℤ²)`-free
   triangle with facets `-2 x₀ ≤ 1`, `-2 x₁ ≤ 1`, `x₀ + x₁ ≤ 1` has extreme gauge and full
   lattice affine span (`exists_maximalLatticeFree_simplex_extreme_fin_two`).

## Main declarations

- `Optimization.LatticeFree.inter_eq_frontier_inter_of_isMaximalLatticeFreeConvex`
- `Optimization.LatticeFree.isExtremeCCGF_gauge_simplex_iff_affineSpan_eq_top`
- `Optimization.LatticeFree.isExtremeCCGF_gauge_simplex_iff_finrank_eq`
- `Optimization.LatticeFree.isExtremeCCGF_gauge_convexHull_of_forall_mem`
- `Optimization.LatticeFree.exists_pos_not_isExtremeCCGF_of_l1SphereSup_lt`
- `Optimization.LatticeFree.exists_pos_not_isExtremeCCGF_of_simplex_affineSpan_lt_top`
- `Optimization.LatticeFree.exists_maximalLatticeFree_simplex_extreme_fin_two`
-/

@[expose] public section

open Set PaperLib.Optimization.CutGenerating
open scoped Pointwise

namespace Optimization.LatticeFree

/-! ### Private dimension, facet-count, and scaling helpers -/

section Helpers

private lemma neZero_of_isMaximalLatticeFreeConvex_zero_mem_interior {n : ℕ}
    {b : Fin n → ℝ} {K : Set (Fin n → ℝ)}
    (hmax : IsMaximalLatticeFreeConvex (affineLattice b) K)
    (h0 : (0 : Fin n → ℝ) ∈ interior K) : NeZero n := by
  refine ⟨fun hn ↦ ?_⟩
  subst hn
  have h0_lat : (0 : Fin 0 → ℝ) ∈ affineLattice b :=
    mem_affineLattice_iff.mpr ⟨0, Subsingleton.elim _ _⟩
  exact Set.disjoint_left.mp (isLatticeFreeOn_iff.mp hmax.isLatticeFreeOn) h0 h0_lat

/-- Any bounded nonempty polyhedron `halfspaceInter a c` in `Fin n → ℝ` (`[NeZero n]`) requires
at least `n + 1` half-spaces. -/
private lemma succ_le_of_isBounded_halfspaceInter {n m : ℕ} [NeZero n]
    {a : Fin m → Fin n → ℝ} {c : Fin m → ℝ}
    (hbdd : Bornology.IsBounded (halfspaceInter a c))
    (hne : (halfspaceInter a c).Nonempty) :
    n + 1 ≤ m := by
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨R, hR⟩ := Metric.isBounded_iff_subset_closedBall (c := (0 : Fin n → ℝ)).mp hbdd
  by_contra hlt
  have hm_le : m ≤ n := by omega
  let L : (Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ) :=
    { toFun := fun d i ↦ a i ⬝ᵥ d
      map_add' := fun d₁ d₂ ↦ funext fun i ↦ dotProduct_add (a i) d₁ d₂
      map_smul' := fun r d ↦ funext fun i ↦ by simp [dotProduct_smul] }
  have hex_ray : ∃ d : Fin n → ℝ, d ≠ 0 ∧ ∀ i : Fin m, a i ⬝ᵥ d ≤ 0 := by
    by_cases hker : LinearMap.ker L = ⊥
    · have hdim := LinearMap.finrank_range_add_finrank_ker L
      rw [hker, finrank_bot, add_zero, Module.finrank_pi, Fintype.card_fin] at hdim
      have hrange_le : Module.finrank ℝ (LinearMap.range L) ≤ m := by
        simpa [Module.finrank_pi, Fintype.card_fin] using Submodule.finrank_le (LinearMap.range L)
      have hm_eq : m = n := le_antisymm hm_le (hdim ▸ hrange_le)
      have hrange_top : LinearMap.range L = ⊤ :=
        Submodule.eq_top_of_finrank_eq
          (by simpa [Module.finrank_pi, Fintype.card_fin, hm_eq] using hdim)
      have hmem_range : (fun _ : Fin m ↦ (-1 : ℝ)) ∈ LinearMap.range L :=
        hrange_top ▸ Submodule.mem_top
      obtain ⟨d, hd⟩ := hmem_range
      refine ⟨d, fun hd0 ↦ ?_, fun i ↦ ?_⟩
      · have hm_pos : 0 < m := hm_eq.symm ▸ NeZero.pos n
        have h0 := congrFun hd ⟨0, hm_pos⟩
        simp [L, hd0] at h0
      · have hi := congrFun hd i
        change a i ⬝ᵥ d = -1 at hi
        linarith
    · obtain ⟨d, hd_mem, hd_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
      refine ⟨d, hd_ne, fun i ↦ ?_⟩
      have hi := congrFun (LinearMap.mem_ker.mp hd_mem) i
      change a i ⬝ᵥ d = 0 at hi
      exact hi.le
  obtain ⟨d, hd_ne, hd_le⟩ := hex_ray
  have hd_norm : 0 < ‖d‖ := norm_pos_iff.mpr hd_ne
  let t : ℝ := (R + ‖x₀‖ + 1) / ‖d‖
  have ht_nn : 0 ≤ t := by
    have hR_nn : 0 ≤ R := (norm_nonneg x₀).trans (by simpa [Metric.mem_closedBall] using hR hx₀)
    positivity
  have hxt_mem : x₀ + t • d ∈ halfspaceInter a c := by
    rw [mem_halfspaceInter_iff]
    intro i
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
    have h1 : a i ⬝ᵥ x₀ ≤ c i := mem_halfspaceInter_iff.mp hx₀ i
    have h2 : t * (a i ⬝ᵥ d) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht_nn (hd_le i)
    linarith
  have hxt_norm : ‖x₀ + t • d‖ ≤ R := by simpa [Metric.mem_closedBall] using hR hxt_mem
  have htd_norm : ‖t • d‖ = R + ‖x₀‖ + 1 := by
    rw [norm_smul, Real.norm_of_nonneg ht_nn]
    dsimp only [t]
    field_simp [hd_norm.ne']
  have htri : ‖t • d‖ ≤ ‖x₀ + t • d‖ + ‖x₀‖ := by
    simpa using norm_sub_le (x₀ + t • d) x₀
  linarith

private lemma isIrredundantHalfspaceRep_comp_equiv {n m m' : ℕ} (e : Fin m' ≃ Fin m)
    {a : Fin m → Fin n → ℝ} {c : Fin m → ℝ}
    (hirr : IsIrredundantHalfspaceRep a c) :
    IsIrredundantHalfspaceRep (a ∘ e) (c ∘ e) := by
  rw [isIrredundantHalfspaceRep_iff] at hirr ⊢
  refine ⟨fun i ↦ hirr.1 (e i), ?_, fun i ↦ ?_⟩
  · obtain ⟨x₀, hx₀⟩ := hirr.2.1
    exact ⟨x₀, fun i ↦ hx₀ (e i)⟩
  · obtain ⟨x, hxi, hxj⟩ := hirr.2.2 (e i)
    exact ⟨x, hxi, fun j hji ↦ hxj (e j) (fun h ↦ hji (e.injective h))⟩

private lemma halfspaceInter_comp_equiv {n m m' : ℕ} (e : Fin m' ≃ Fin m)
    (a : Fin m → Fin n → ℝ) (c : Fin m → ℝ) :
    halfspaceInter (a ∘ e) (c ∘ e) = halfspaceInter a c := by
  ext x
  simp only [mem_halfspaceInter_iff, Function.comp_apply]
  exact ⟨fun h i ↦ by simpa using h (e.symm i), fun h i ↦ h (e i)⟩

private lemma halfspaceInter_const_eq_smul {n m : ℕ} (a : Fin m → Fin n → ℝ)
    {t : ℝ} (ht : 0 < t) :
    halfspaceInter a (fun _ ↦ t) = t • halfspaceInter a (fun _ ↦ 1) := by
  ext x
  rw [mem_halfspaceInter_iff, Set.mem_smul_set_iff_inv_smul_mem₀ ht.ne', mem_halfspaceInter_iff]
  refine forall_congr' fun i ↦ ?_
  rw [dotProduct_smul, smul_eq_mul, inv_mul_le_iff₀ ht, mul_one]

private lemma finite_and_ncard_le_succ_of_simplex_unique_facet {n : ℕ} [NeZero n]
    {b : Fin n → ℝ} {K : Set (Fin n → ℝ)}
    (hK : IsFullDimSimplex K)
    (hmax : IsMaximalLatticeFreeConvex (affineLattice b) K)
    (h0 : (0 : Fin n → ℝ) ∈ interior K)
    (huniq : ∀ F : Set (Fin n → ℝ), Convex.IsFacet K F → (F ∩ affineLattice b).ncard = 1) :
    (K ∩ affineLattice b).Finite ∧ (K ∩ affineLattice b).ncard ≤ n + 1 := by
  obtain ⟨_, a, _, hirr, _, hKa, _, _, _⟩ := hK.exists_barycentricRep_one_of_zero_mem_interior h0
  have hK_eq : K ∩ affineLattice b =
      ⋃ i : Fin (n + 1), halfspaceFacet a (fun _ ↦ 1) i ∩ affineLattice b := by
    have hfront : K ∩ affineLattice b = frontier K ∩ affineLattice b := by
      ext x
      rw [Set.mem_inter_iff, Set.mem_inter_iff, frontier, hmax.isClosed.closure_eq, Set.mem_sdiff]
      exact ⟨fun ⟨hxK, hxS⟩ ↦
          ⟨⟨hxK, fun hxint ↦ Set.disjoint_left.mp (isLatticeFreeOn_iff.mp hmax.isLatticeFreeOn)
            hxint hxS⟩, hxS⟩,
        fun ⟨⟨hxK, _⟩, hxS⟩ ↦ ⟨hxK, hxS⟩⟩
    rw [hfront, hKa, frontier_halfspaceInter_eq_iUnion_halfspaceFacet hirr, Set.iUnion_inter]
  have hfac_card : ∀ i : Fin (n + 1),
      (halfspaceFacet a (fun _ ↦ 1) i ∩ affineLattice b).ncard = 1 := fun i ↦
    huniq _ (hKa ▸ halfspaceFacet_isFacet hirr i)
  have hfac_fin : ∀ i : Fin (n + 1),
      (halfspaceFacet a (fun _ ↦ 1) i ∩ affineLattice b).Finite := fun i ↦
    Set.finite_of_ncard_ne_zero (by rw [hfac_card i]; exact one_ne_zero)
  have hfin : (K ∩ affineLattice b).Finite := by
    rw [hK_eq]
    exact Set.finite_iUnion hfac_fin
  refine ⟨hfin, ?_⟩
  have hex : ∀ i : Fin (n + 1),
      ∃ y : Fin n → ℝ, halfspaceFacet a (fun _ ↦ 1) i ∩ affineLattice b = {y} := fun i ↦
    Set.ncard_eq_one.mp (hfac_card i)
  choose y hy using hex
  have hsub : K ∩ affineLattice b ⊆ Set.range y := by
    rw [hK_eq]
    rintro x hx
    rw [Set.mem_iUnion] at hx
    obtain ⟨i, hi⟩ := hx
    rw [hy i, Set.mem_singleton_iff] at hi
    exact ⟨i, hi.symm⟩
  calc (K ∩ affineLattice b).ncard
      ≤ (Set.range y).ncard := Set.ncard_le_ncard hsub (Set.finite_range y)
    _ = (y '' Set.univ).ncard := by rw [Set.image_univ]
    _ ≤ (Set.univ : Set (Fin (n + 1))).ncard := Set.ncard_image_le Set.finite_univ
    _ = n + 1 := by simp

end Helpers

/-! ### 1. Simplex CCGF extremality characterization and lattice-vertex convex hulls -/

section SimplexExtremality

/-- For any maximal `S`-free convex set `K` in a finite-dimensional real normed space, every point
of `K ∩ S` lies on `frontier K`, so `K ∩ S = frontier K ∩ S`. -/
theorem inter_eq_frontier_inter_of_isMaximalLatticeFreeConvex {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {S K : Set E}
    (hmax : IsMaximalLatticeFreeConvex S K) :
    K ∩ S = frontier K ∩ S := by
  ext x
  rw [Set.mem_inter_iff, Set.mem_inter_iff, frontier, hmax.isClosed.closure_eq, Set.mem_sdiff]
  exact ⟨fun ⟨hxK, hxS⟩ ↦
      ⟨⟨hxK, fun hxint ↦ Set.disjoint_left.mp (isLatticeFreeOn_iff.mp hmax.isLatticeFreeOn)
        hxint hxS⟩, hxS⟩,
    fun ⟨⟨hxK, _⟩, hxS⟩ ↦ ⟨hxK, hxS⟩⟩

/-- **Affine-hull extremality characterization for maximal lattice-free simplices**: if
`K ⊆ (Fin n → ℝ)` is a full-dimensional maximal `(affineLattice b)`-free simplex containing
`0 ∈ interior K`, then `gauge K` is an extreme continuous CGF for `affineLattice b` if and only if
`affineSpan ℝ (K ∩ affineLattice b) = ⊤`. -/
theorem isExtremeCCGF_gauge_simplex_iff_affineSpan_eq_top {n : ℕ} {b : Fin n → ℝ}
    {K : Set (Fin n → ℝ)} (hK : IsFullDimSimplex K)
    (hmax : IsMaximalLatticeFreeConvex (affineLattice b) K)
    (h0 : (0 : Fin n → ℝ) ∈ interior K) :
    IsExtremeCCGF (affineLattice b) (gauge K) ↔
      affineSpan ℝ (K ∩ affineLattice b) = ⊤ := by
  obtain ⟨v, _, hKv⟩ := isFullDimSimplex_iff.mp hK
  have hmin : IsMinimalCCGF (affineLattice b) (gauge K) :=
    isMinimalCCGF_gauge_of_isMaximalLatticeFreeConvex hmax h0
  have hvalid : IsCutIneq (continuousFeasibleSet (affineLattice b) v) (fun _ ↦ 1) := by
    rw [isCutIneq_iff]
    intro s hs
    have hcgf := isContinuousCGF_iff.mp hmin.isContinuousCGF (n + 1) v s hs
    have hhs := (mem_continuousFeasibleSet_iff.mp hs).1
    have hgle : ∀ i : Fin (n + 1), gauge K (v i) ≤ 1 := fun i ↦
      (gauge_le_one_iff_mem hmax.isClosed hmax.convex h0).mpr
        (hKv ▸ subset_convexHull ℝ (Set.range v) ⟨i, rfl⟩)
    calc (1 : ℝ) ≤ ∑ i : Fin (n + 1), gauge K (v i) * s i := hcgf
      _ ≤ ∑ i : Fin (n + 1), 1 * s i :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hgle i) (hhs i)
      _ = (fun _ : Fin (n + 1) ↦ (1 : ℝ)) ⬝ᵥ s := by simp [dotProduct]
  rw [isExtremeCCGF_gauge_iff_isCutFacet_of_isBounded hmax h0 hK.isCompact.isBounded
      (hK.extremePoints_eq_range hKv).symm,
    hK.isCutFacet_continuousFeasibleSet_iff_affineSpan_eq_top hKv hvalid]

/-- **Direction-finrank extremality characterization for maximal lattice-free simplices**: if
`K ⊆ (Fin n → ℝ)` is a full-dimensional maximal `(affineLattice b)`-free simplex containing
`0 ∈ interior K`, then `gauge K` is an extreme continuous CGF for `affineLattice b` if and only if
`Module.finrank ℝ (affineSpan ℝ (K ∩ affineLattice b)).direction = n`. -/
theorem isExtremeCCGF_gauge_simplex_iff_finrank_eq {n : ℕ} {b : Fin n → ℝ}
    {K : Set (Fin n → ℝ)} (hK : IsFullDimSimplex K)
    (hmax : IsMaximalLatticeFreeConvex (affineLattice b) K)
    (h0 : (0 : Fin n → ℝ) ∈ interior K) :
    IsExtremeCCGF (affineLattice b) (gauge K) ↔
      Module.finrank ℝ (affineSpan ℝ (K ∩ affineLattice b)).direction = n := by
  have : NeZero n := neZero_of_isMaximalLatticeFreeConvex_zero_mem_interior hmax h0
  rw [isExtremeCCGF_gauge_simplex_iff_affineSpan_eq_top hK hmax h0]
  obtain ⟨m, a, c, hirr, hKeq, hfac⟩ :=
    exists_isIrredundantHalfspaceRep_of_isMaximalLatticeFreeConvex hmax ⟨0, h0⟩
  have hm_ge : n + 1 ≤ m :=
    succ_le_of_isBounded_halfspaceInter (hKeq ▸ hK.isCompact.isBounded)
      ⟨0, hKeq ▸ interior_subset h0⟩
  have hne_inter : (K ∩ affineLattice b).Nonempty := by
    obtain ⟨w, hw_int, hw_lat⟩ := hfac ⟨0, by omega⟩
    exact ⟨w, hKeq ▸ halfspaceFacet_subset a c _ (intrinsicInterior_subset hw_int), hw_lat⟩
  have hne_span : (affineSpan ℝ (K ∩ affineLattice b) : Set (Fin n → ℝ)).Nonempty :=
    hne_inter.mono (subset_affineSpan ℝ _)
  constructor
  · intro htop
    rw [htop, AffineSubspace.direction_top, finrank_top, Module.finrank_pi, Fintype.card_fin]
  · intro hdim
    have hdir : (affineSpan ℝ (K ∩ affineLattice b)).direction = ⊤ :=
      Submodule.eq_top_of_finrank_eq
        (by simpa [Module.finrank_pi, Fintype.card_fin] using hdim)
    exact AffineSubspace.eq_of_direction_eq_of_nonempty_of_le
      (by rw [hdir, AffineSubspace.direction_top]) hne_span le_top

/-- **Lattice-vertex convex hull extremality**: if `v : ι → Fin n → ℝ` is a finite family of
points in `affineLattice b` whose convex hull `K = convexHull ℝ (Set.range v)` is maximal
`(affineLattice b)`-free with `0 ∈ interior K`, then `gauge K` is an extreme continuous CGF for
`affineLattice b`. -/
theorem isExtremeCCGF_gauge_convexHull_of_forall_mem {n : ℕ} {ι : Type*} [Finite ι]
    {b : Fin n → ℝ} {v : ι → Fin n → ℝ}
    (hmax : IsMaximalLatticeFreeConvex (affineLattice b) (convexHull ℝ (Set.range v)))
    (h0 : (0 : Fin n → ℝ) ∈ interior (convexHull ℝ (Set.range v)))
    (hv : ∀ j : ι, v j ∈ affineLattice b) :
    IsExtremeCCGF (affineLattice b) (gauge (convexHull ℝ (Set.range v))) := by
  have hbdd : Bornology.IsBounded (convexHull ℝ (Set.range v)) :=
    (Set.Finite.isCompact_convexHull (𝕜 := ℝ) (Set.finite_range v)).isBounded
  have hverts : (convexHull ℝ (Set.range v)).extremePoints ℝ ⊆ affineLattice b :=
    extremePoints_convexHull_subset.trans (by rintro _ ⟨j, rfl⟩; exact hv j)
  exact isExtremeCCGF_gauge_of_isBounded_extremePoints_subset hbdd hmax h0 hverts

end SimplexExtremality

/-! ### 2. Open-ball isolation of affine-deficient maximal lattice-free simplices -/

section AffineDeficientIsolation

/-- **Open-ball isolation of affine-deficient maximal lattice-free simplices** (minimal-CCGF
one-sided form): for any full-dimensional maximal `(affineLattice b)`-free simplex
`K ⊆ (Fin n → ℝ)` with `0 ∈ interior K`, a unique point of `affineLattice b` on each facet, and
`affineSpan ℝ (frontier K ∩ affineLattice b) < ⊤`, there exists `ε > 0` such that every minimal
continuous CGF `ψ` for `affineLattice b` with `l1SphereSup (gauge K - ψ) < ε` is not extreme. -/
theorem exists_pos_not_isExtremeCCGF_of_l1SphereSup_lt {n : ℕ}
    {b : Fin n → ℝ} {K : Set (Fin n → ℝ)} (hK : IsFullDimSimplex K)
    (hmax : IsMaximalLatticeFreeConvex (affineLattice b) K)
    (h0 : (0 : Fin n → ℝ) ∈ interior K)
    (huniq : ∀ F : Set (Fin n → ℝ), Convex.IsFacet K F → (F ∩ affineLattice b).ncard = 1)
    (haff : affineSpan ℝ (frontier K ∩ affineLattice b) < ⊤) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ ψ : (Fin n → ℝ) → ℝ, IsMinimalCCGF (affineLattice b) ψ →
        l1SphereSup (gauge K - ψ) < ε → ¬ IsExtremeCCGF (affineLattice b) ψ := by
  have : NeZero n := neZero_of_isMaximalLatticeFreeConvex_zero_mem_interior hmax h0
  have haff_K : affineSpan ℝ (K ∩ affineLattice b) < ⊤ := by
    rwa [inter_eq_frontier_inter_of_isMaximalLatticeFreeConvex hmax]
  obtain ⟨hK_fin, hK_ncard⟩ :=
    finite_and_ncard_le_succ_of_simplex_unique_facet hK hmax h0 huniq
  obtain ⟨_, a, _, _, _, hKa, _, _, _⟩ := hK.exists_barycentricRep_one_of_zero_mem_interior h0
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    exists_pos_perturbed_halfspaceInter_inter_affineLattice_subset (b := b)
      (hKa ▸ hK.isCompact.isBounded) ⟨0, hKa ▸ interior_subset h0⟩
  have hscale_sub : ((1 + δ) • K) ∩ affineLattice b ⊆ K ∩ affineLattice b := by
    have hpert := hδ a (fun _ ↦ 1 + δ) (fun i ↦ by simp [hδ_pos.le])
      (fun i ↦ by simp [abs_of_pos hδ_pos])
    have h1δ_pos : 0 < 1 + δ := by linarith
    rw [hKa, ← halfspaceInter_const_eq_smul a h1δ_pos]
    exact hpert.2
  obtain ⟨R, hR⟩ :=
    Metric.isBounded_iff_subset_closedBall (c := (0 : Fin n → ℝ)).mp hK.isCompact.isBounded
  let M : ℝ := max ((n : ℝ) * R) 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hM_bound : ∀ y ∈ K, l1Norm y ≤ M := fun y hy ↦ by
    have hy_norm : ‖y‖ ≤ R := by simpa [Metric.mem_closedBall] using hR hy
    calc l1Norm y ≤ (Fintype.card (Fin n) : ℝ) * ‖y‖ := l1Norm_le_card_mul_norm y
      _ = (n : ℝ) * ‖y‖ := by simp
      _ ≤ (n : ℝ) * R := mul_le_mul_of_nonneg_left hy_norm (Nat.cast_nonneg n)
      _ ≤ M := le_max_left _ _
  let ε : ℝ := δ / ((1 + δ) * M)
  have h1δ_pos : 0 < 1 + δ := by linarith
  have hε_pos : 0 < ε := div_pos hδ_pos (mul_pos h1δ_pos hM_pos)
  have hεM_eq : ε * M = δ / (1 + δ) := by
    dsimp only [ε]
    field_simp [h1δ_pos.ne', hM_pos.ne']
  have hεM_lt : ε * M < 1 := by
    rw [hεM_eq, div_lt_one h1δ_pos]
    linarith
  have hinv_eq : (1 - ε * M)⁻¹ = 1 + δ := by
    rw [hεM_eq]
    have h1 : 1 - δ / (1 + δ) = (1 + δ)⁻¹ := by
      field_simp [h1δ_pos.ne']
      ring
    rw [h1, inv_inv]
  refine ⟨ε, hε_pos, fun ψ hmin hlt ↦ ?_⟩
  set K' : Set (Fin n → ℝ) := {x : Fin n → ℝ | ψ x ≤ 1}
  obtain ⟨hmax', h0', hgauge'⟩ := isMaximalLatticeFreeConvex_sublevel_of_isMinimalCCGF hmin
  have hK'_sub : K' ⊆ (1 + δ) • K := by
    rw [← hinv_eq]
    exact sublevel_subset_smul_of_l1SphereSup_sub_le hmax.isClosed hmax.convex h0 hM_bound
      (isSublinear_of_isMinimalCCGF hmin) hε_pos.le hlt.le hεM_lt
  have hK'_bdd : Bornology.IsBounded K' :=
    (hK.isCompact.image (continuous_const_smul (1 + δ))).isBounded.subset hK'_sub
  have hK'_inter_sub : K' ∩ affineLattice b ⊆ K ∩ affineLattice b :=
    (Set.inter_subset_inter_left (affineLattice b) hK'_sub).trans hscale_sub
  obtain ⟨m, a', c', hirr', hK'eq, hfac'⟩ :=
    exists_isIrredundantHalfspaceRep_of_isMaximalLatticeFreeConvex hmax' ⟨0, h0'⟩
  have hm_ge : n + 1 ≤ m :=
    succ_le_of_isBounded_halfspaceInter (hK'eq ▸ hK'_bdd) ⟨0, hK'eq ▸ interior_subset h0'⟩
  choose w' hw'_int hw'_lat using hfac'
  have hw'_inj : Function.Injective w' := by
    intro i j hij
    by_contra hne
    have hlt_ij : a' j ⬝ᵥ w' i < c' j :=
      ((mem_intrinsicInterior_halfspaceFacet_iff hirr' i).mp (hw'_int i)).2 j (Ne.symm hne)
    have heq_j : a' j ⬝ᵥ w' j = c' j :=
      (mem_halfspaceFacet_iff.mp (intrinsicInterior_subset (hw'_int j))).2
    rw [hij] at hlt_ij
    exact hlt_ij.ne heq_j
  have hw'_range_sub : Set.range w' ⊆ K ∩ affineLattice b := by
    rintro _ ⟨i, rfl⟩
    exact hK'_inter_sub
      ⟨hK'eq.ge (halfspaceFacet_subset a' c' i (intrinsicInterior_subset (hw'_int i))), hw'_lat i⟩
  have hm_le : m ≤ n + 1 := by
    calc m = Nat.card (Fin m) := (Nat.card_fin m).symm
      _ = (Set.range w').ncard := (Set.ncard_range_of_injective hw'_inj).symm
      _ ≤ (K ∩ affineLattice b).ncard := Set.ncard_le_ncard hw'_range_sub hK_fin
      _ ≤ n + 1 := hK_ncard
  have hm_eq : m = n + 1 := le_antisymm hm_le hm_ge
  let e : Fin (n + 1) ≃ Fin m := finCongr hm_eq.symm
  have hK'_simplex : IsFullDimSimplex K' :=
    (isFullDimSimplex_iff_exists_irredundant_halfspaceInter hK'_bdd).mpr
      ⟨a' ∘ e, c' ∘ e, isIrredundantHalfspaceRep_comp_equiv e hirr',
        hK'eq.trans (halfspaceInter_comp_equiv e a' c').symm⟩
  rw [← hgauge', isExtremeCCGF_gauge_simplex_iff_affineSpan_eq_top hK'_simplex hmax' h0']
  exact ((affineSpan_mono ℝ hK'_inter_sub).trans_lt haff_K).ne

/-- **Isolation of affine-deficient maximal lattice-free simplices from extreme CCGFs**: for any
full-dimensional maximal `(affineLattice b)`-free simplex `K ⊆ (Fin n → ℝ)` with
`0 ∈ interior K`, a unique point of `affineLattice b` on each facet, and
`affineSpan ℝ (frontier K ∩ affineLattice b) < ⊤`, there exists `ε > 0` such that every extreme
continuous CGF `ψ` for `affineLattice b` stays at distance at least `ε` from `gauge K` in both
`l1SphereSup (fun r ↦ |gauge K r - ψ r|)` and `l1SphereNorm (gauge K - ψ)`. -/
theorem exists_pos_not_isExtremeCCGF_of_simplex_affineSpan_lt_top {n : ℕ} {b : Fin n → ℝ}
    {K : Set (Fin n → ℝ)} (hK : IsFullDimSimplex K)
    (hmax : IsMaximalLatticeFreeConvex (affineLattice b) K)
    (h0 : (0 : Fin n → ℝ) ∈ interior K)
    (huniq : ∀ F : Set (Fin n → ℝ), Convex.IsFacet K F → (F ∩ affineLattice b).ncard = 1)
    (haff : affineSpan ℝ (frontier K ∩ affineLattice b) < ⊤) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ ψ : (Fin n → ℝ) → ℝ, IsExtremeCCGF (affineLattice b) ψ →
        ε ≤ l1SphereSup (fun r ↦ |gauge K r - ψ r|) ∧
        ε ≤ l1SphereNorm (gauge K - ψ) := by
  obtain ⟨ε, hε_pos, hmain⟩ :=
    exists_pos_not_isExtremeCCGF_of_l1SphereSup_lt hK hmax h0 huniq haff
  refine ⟨ε, hε_pos, fun ψ hψ ↦ ?_⟩
  have hge_sup : ε ≤ l1SphereSup (gauge K - ψ) := by
    by_contra hlt
    push Not at hlt
    exact hmain ψ hψ.isMinimalCCGF hlt hψ
  have hcont : Continuous (gauge K - ψ) :=
    (continuous_gauge hmax.convex (mem_interior_iff_mem_nhds.mp h0)).sub
      (continuous_of_isSublinear (isSublinear_of_isMinimalCCGF hψ.isMinimalCCGF))
  have hbdd_abs : BddAbove ((fun r ↦ |(gauge K - ψ) r|) '' l1Sphere) :=
    (isCompact_l1Sphere.image hcont.abs).bddAbove
  have hge_norm : ε ≤ l1SphereNorm (gauge K - ψ) :=
    hge_sup.trans (l1SphereSup_le_l1SphereNorm hbdd_abs)
  have heq_abs : l1SphereSup (fun r ↦ |gauge K r - ψ r|) = l1SphereNorm (gauge K - ψ) := by
    rw [l1SphereSup_def, l1SphereNorm_def]; rfl
  exact ⟨heq_abs ▸ hge_norm, hge_norm⟩

end AffineDeficientIsolation

/-! ### 3. Nontrivial witness on `Fin 2 → ℝ` -/

section Witnesses

private def simplexRowsFinTwo : Fin 3 → Fin 2 → ℝ :=
  ![![-2, 0], ![0, -2], ![1, 1]]

private lemma simplexRowsFinTwo_irredundant :
    IsIrredundantHalfspaceRep simplexRowsFinTwo (fun _ ↦ 1) := by
  rw [isIrredundantHalfspaceRep_iff]
  refine ⟨fun i h0 ↦ ?_, ⟨0, fun i ↦ by simp⟩, fun i ↦ ?_⟩
  · fin_cases i
    · have := congrFun h0 0; norm_num [simplexRowsFinTwo] at this
    · have := congrFun h0 1; norm_num [simplexRowsFinTwo] at this
    · have := congrFun h0 0; norm_num [simplexRowsFinTwo] at this
  · fin_cases i
    · refine ⟨![-1 / 2, 1 / 2],
        by norm_num [simplexRowsFinTwo, dotProduct, Fin.sum_univ_two], fun j hj ↦ ?_⟩
      fin_cases j <;> first | exact absurd rfl hj |
        norm_num [simplexRowsFinTwo, dotProduct, Fin.sum_univ_two]
    · refine ⟨![1 / 2, -1 / 2],
        by norm_num [simplexRowsFinTwo, dotProduct, Fin.sum_univ_two], fun j hj ↦ ?_⟩
      fin_cases j <;> first | exact absurd rfl hj |
        norm_num [simplexRowsFinTwo, dotProduct, Fin.sum_univ_two]
    · refine ⟨![1 / 2, 1 / 2],
        by norm_num [simplexRowsFinTwo, dotProduct, Fin.sum_univ_two], fun j hj ↦ ?_⟩
      fin_cases j <;> first | exact absurd rfl hj |
        norm_num [simplexRowsFinTwo, dotProduct, Fin.sum_univ_two]

/-- Positive witness on `Fin 2 → ℝ`: the centered maximal `((1/2, 1/2) + ℤ²)`-free triangle
`{x | -2 x₀ ≤ 1, -2 x₁ ≤ 1, x₀ + x₁ ≤ 1}` is a full-dimensional simplex with `0 ∈ interior K`,
full affine lattice span `affineSpan ℝ (K ∩ affineLattice b) = ⊤`, and extreme CCGF `gauge K`. -/
theorem exists_maximalLatticeFree_simplex_extreme_fin_two :
    ∃ (b : Fin 2 → ℝ) (K : Set (Fin 2 → ℝ)),
      IsFullDimSimplex K ∧
      IsMaximalLatticeFreeConvex (affineLattice b) K ∧
      (0 : Fin 2 → ℝ) ∈ interior K ∧
      IsExtremeCCGF (affineLattice b) (gauge K) ∧
      affineSpan ℝ (K ∩ affineLattice b) = ⊤ := by
  let b : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  set K : Set (Fin 2 → ℝ) := halfspaceInter simplexRowsFinTwo (fun _ ↦ 1)
  have hbdd : Bornology.IsBounded K := by
    refine (Metric.isBounded_iff_subset_closedBall (c := (0 : Fin 2 → ℝ))).mpr ⟨2, fun x hx ↦ ?_⟩
    have h0 := mem_halfspaceInter_iff.mp hx 0
    have h1 := mem_halfspaceInter_iff.mp hx 1
    have h2 := mem_halfspaceInter_iff.mp hx 2
    norm_num [simplexRowsFinTwo, dotProduct, Fin.sum_univ_two] at h0 h1 h2
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by norm_num)]
    intro j
    rw [Real.norm_eq_abs, abs_le]
    fin_cases j <;> exact ⟨by dsimp; linarith, by dsimp; linarith⟩
  have hsimp : IsFullDimSimplex K :=
    (isFullDimSimplex_iff_exists_irredundant_halfspaceInter hbdd).mpr
      ⟨simplexRowsFinTwo, fun _ ↦ 1, simplexRowsFinTwo_irredundant, rfl⟩
  have hmax : IsMaximalLatticeFreeConvex (affineLattice b) K := by
    refine isMaximalLatticeFreeConvex_halfspaceInter_of_facet_points
      simplexRowsFinTwo_irredundant ?_ ?_
    · rw [isLatticeFreeOn_iff,
        interior_halfspaceInter_eq (isIrredundantHalfspaceRep_iff.mp
          simplexRowsFinTwo_irredundant).2.1, Set.disjoint_left]
      intro x hx hlat
      obtain ⟨z, rfl⟩ := mem_affineLattice_iff.mp hlat
      have h0 := hx 0; have h1 := hx 1; have h2 := hx 2
      norm_num [b, simplexRowsFinTwo, dotProduct, Fin.sum_univ_two] at h0 h1 h2
      have hz0 : (-1 : ℤ) < z 0 := by exact_mod_cast (by linarith : (-1 : ℝ) < (z 0 : ℝ))
      have hz1 : (-1 : ℤ) < z 1 := by exact_mod_cast (by linarith : (-1 : ℝ) < (z 1 : ℝ))
      have hz01 : z 0 + z 1 < (0 : ℤ) := by
        exact_mod_cast (by push_cast; linarith : ((z 0 + z 1 : ℤ) : ℝ) < 0)
      omega
    · intro i; fin_cases i
      · refine ⟨![-1 / 2, 1 / 2],
          (mem_intrinsicInterior_halfspaceFacet_iff simplexRowsFinTwo_irredundant 0).mpr
            ⟨by norm_num [simplexRowsFinTwo, dotProduct, Fin.sum_univ_two], fun j hj ↦ ?_⟩,
          mem_affineLattice_iff.mpr ⟨![-1, 0], by ext k; fin_cases k <;> norm_num [b]⟩⟩
        fin_cases j <;> first | exact absurd rfl hj |
          norm_num [simplexRowsFinTwo, dotProduct, Fin.sum_univ_two]
      · refine ⟨![1 / 2, -1 / 2],
          (mem_intrinsicInterior_halfspaceFacet_iff simplexRowsFinTwo_irredundant 1).mpr
            ⟨by norm_num [simplexRowsFinTwo, dotProduct, Fin.sum_univ_two], fun j hj ↦ ?_⟩,
          mem_affineLattice_iff.mpr ⟨![0, -1], by ext k; fin_cases k <;> norm_num [b]⟩⟩
        fin_cases j <;> first | exact absurd rfl hj |
          norm_num [simplexRowsFinTwo, dotProduct, Fin.sum_univ_two]
      · refine ⟨![1 / 2, 1 / 2],
          (mem_intrinsicInterior_halfspaceFacet_iff simplexRowsFinTwo_irredundant 2).mpr
            ⟨by norm_num [simplexRowsFinTwo, dotProduct, Fin.sum_univ_two], fun j hj ↦ ?_⟩,
          mem_affineLattice_iff.mpr ⟨0, by ext k; fin_cases k <;> norm_num [b]⟩⟩
        fin_cases j <;> first | exact absurd rfl hj |
          norm_num [simplexRowsFinTwo, dotProduct, Fin.sum_univ_two]
  have h0 : (0 : Fin 2 → ℝ) ∈ interior K := zero_mem_interior_halfspaceInter_one simplexRowsFinTwo
  let w : Fin 3 → Fin 2 → ℝ := ![![-1 / 2, 1 / 2], ![1 / 2, -1 / 2], ![1 / 2, 1 / 2]]
  have hw_ind : AffineIndependent ℝ w := by
    rw [affineIndependent_iff_of_fintype]
    intro c hc_sum hc_comb i
    rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ _ _ hc_sum (0 : Fin 2 → ℝ),
      Finset.weightedVSubOfPoint_apply] at hc_comb
    simp only [vsub_eq_sub, sub_zero, Fin.sum_univ_three] at hc_sum hc_comb
    have h0' := congrFun hc_comb 0
    have h1' := congrFun hc_comb 1
    norm_num [w] at h0' h1'
    fin_cases i <;> (dsimp; linarith)
  have hw_sub : Set.range w ⊆ K ∩ affineLattice b := by
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · refine ⟨mem_halfspaceInter_iff.mpr fun j ↦ ?_,
        mem_affineLattice_iff.mpr ⟨![-1, 0], by ext k; fin_cases k <;> norm_num [w, b]⟩⟩
      fin_cases j <;> norm_num [w, simplexRowsFinTwo, dotProduct, Fin.sum_univ_two]
    · refine ⟨mem_halfspaceInter_iff.mpr fun j ↦ ?_,
        mem_affineLattice_iff.mpr ⟨![0, -1], by ext k; fin_cases k <;> norm_num [w, b]⟩⟩
      fin_cases j <;> norm_num [w, simplexRowsFinTwo, dotProduct, Fin.sum_univ_two]
    · refine ⟨mem_halfspaceInter_iff.mpr fun j ↦ ?_,
        mem_affineLattice_iff.mpr ⟨0, by ext k; fin_cases k <;> norm_num [w, b]⟩⟩
      fin_cases j <;> norm_num [w, simplexRowsFinTwo, dotProduct, Fin.sum_univ_two]
  have hspan : affineSpan ℝ (K ∩ affineLattice b) = ⊤ := by
    have hw_top : affineSpan ℝ (Set.range w) = ⊤ :=
      (AffineIndependent.affineSpan_eq_top_iff_card_eq_finrank_add_one hw_ind).mpr (by simp)
    exact top_unique (hw_top.symm ▸ affineSpan_mono ℝ hw_sub)
  exact ⟨b, K, hsimp, hmax, h0,
    (isExtremeCCGF_gauge_simplex_iff_affineSpan_eq_top hsimp hmax h0).mpr hspan, hspan⟩

end Witnesses

end Optimization.LatticeFree
