module

public import PaperLib.Geometry.ScatteringDiagram.Wall

import TauCeti.Data.Finset.Sort

/-!
# Local Wall-Crossing Elements and Transverse Path-Ordered Products
Local order-`k` wall-crossing elements in `NilpotentBCHGroup`, ordered segment and polygonal path
products in `NilpotentBCHGroup` and `PronilpotentGroup`, segment subdivision, cutoff transition
compatibility, and path-reversal inversion.

## Main declarations
* `TauCeti.ScatteringDiagram.localWallCrossing`,
  `TauCeti.ScatteringDiagram.map_truncationMap_localWallCrossing`
* `TauCeti.ScatteringDiagram.orderSegmentProduct`,
  `TauCeti.ScatteringDiagram.map_truncationMap_orderSegmentProduct`,
  `TauCeti.ScatteringDiagram.orderSegmentProduct_symm`,
  `TauCeti.ScatteringDiagram.orderSegmentProduct_subdivide`
* `TauCeti.ScatteringDiagram.orderPathProduct`,
  `TauCeti.ScatteringDiagram.map_truncationMap_orderPathProduct`,
  `TauCeti.ScatteringDiagram.orderPathProduct_reverse`
* `TauCeti.ScatteringDiagram.pathProduct`, `TauCeti.ScatteringDiagram.pathProduct_reverse`,
  `TauCeti.exists_nontrivial_planar_scatteringDiagram_orderPathProduct`
-/

@[expose] public section

open Set
open scoped DirectSum

namespace TauCeti

namespace ScatteringDiagram

/-! ### 1. Local Wall-Crossing Elements -/

section LocalWallCrossingDef
variable {J : Type*} {Γ : Type} [AddCommMonoid Γ] [DecidableEq Γ] {Λ V R L : Type*}
  [AddCommGroup Λ] [NormedAddCommGroup V] [NormedSpace ℝ V] [CommRing R]
  [LieRing L] [LieAlgebra R L] {i : Λ →+ V} {ρ : Γ →+ Λ}
  {ℒ : Γ → Submodule R L} [GradedLieAlgebra ℒ] {d : PositiveDegrees Γ} [IsPositiveGrading d ℒ]
  {hi : Toric.IsIntegralLattice i} {H : DirectedWallSpaces ρ ℒ}
/-- Local order-`k` wall-crossing element
`Θ^{(k)}_𝔇(p, v) = exp(∑_{j ∈ J_{≤ k}(𝔇), p ∈ D_j} ε_{m_j}(v) (f_j)_k) ∈ Exp(𝔤_{≤ k})`. -/
noncomputable def localWallCrossing (D : ScatteringDiagram J d hi H) (k : ℕ) (p v : V) :
    NilpotentBCHGroup (d.truncatedLie ℒ k) :=
  NilpotentBCHGroup.exp (∑ j ∈ D.activeIndicesAt k p,
    wallCrossingSign hi (D.wall j).normal v • ((D.wall j).elem).proj k)

/-- Definitional expansion of `ScatteringDiagram.localWallCrossing`. -/
theorem localWallCrossing_def (D : ScatteringDiagram J d hi H) (k : ℕ) (p v : V) :
    D.localWallCrossing k p v = NilpotentBCHGroup.exp (∑ j ∈ D.activeIndicesAt k p,
      wallCrossingSign hi (D.wall j).normal v • ((D.wall j).elem).proj k) := rfl

/-- Logarithm of `D.localWallCrossing k p v` as the signed sum of active wall elements at `p`. -/
@[simp, grind =] theorem log_localWallCrossing (D : ScatteringDiagram J d hi H) (k : ℕ)
    (p v : V) : (D.localWallCrossing k p v).log =
      ∑ j ∈ D.activeIndicesAt k p,
        wallCrossingSign hi (D.wall j).normal v • ((D.wall j).elem).proj k := rfl

/-- Positive real rescaling of `v` preserves `D.localWallCrossing k p v`. -/
theorem localWallCrossing_smul_pos (D : ScatteringDiagram J d hi H) (k : ℕ) (p : V) {c : ℝ}
    (hc : 0 < c) (v : V) : D.localWallCrossing k p (c • v) = D.localWallCrossing k p v := by
  simp only [localWallCrossing_def, wallCrossingSign_smul_pos hi _ hc]

/-- Single-wall evaluation of `D.localWallCrossing k p v` when `D.activeIndicesAt k p = {j₀}`. -/
theorem localWallCrossing_of_activeIndicesAt_singleton {D : ScatteringDiagram J d hi H} {k : ℕ}
    {p v : V} {j₀ : J} (hj₀ : D.activeIndicesAt k p = {j₀}) :
    D.localWallCrossing k p v = NilpotentBCHGroup.exp
      (wallCrossingSign hi (D.wall j₀).normal v • ((D.wall j₀).elem).proj k) := by
  rw [localWallCrossing_def, hj₀, Finset.sum_singleton]
end LocalWallCrossingDef

/-! ### 2. Ordered Segment Products, Polygonal Path Products, and Reversal -/

section PathProducts
variable {J : Type*} {Γ : Type} [AddCommMonoid Γ] [DecidableEq Γ] {Λ V R L : Type*}
  [AddCommGroup Λ] [NormedAddCommGroup V] [NormedSpace ℝ V] [CommRing R] [Algebra ℚ R]
  [LieRing L] [LieAlgebra R L] [Module ℚ L] [IsScalarTower ℚ R L] {i : Λ →+ V} {ρ : Γ →+ Λ}
  {ℒ : Γ → Submodule R L} [GradedLieAlgebra ℒ] {d : PositiveDegrees Γ} [IsPositiveGrading d ℒ]
  {hi : Toric.IsIntegralLattice i} {H : DirectedWallSpaces ρ ℒ}
/-- Outside `D.orderSupport k`, `D.localWallCrossing k p v = 1`. -/
theorem localWallCrossing_of_notMem_orderSupport {D : ScatteringDiagram J d hi H} {k : ℕ} {p : V}
    (hp : p ∉ D.orderSupport k) (v : V) : D.localWallCrossing k p v = 1 := by
  rw [localWallCrossing_def, D.activeIndicesAt_eq_empty_iff.mpr hp, Finset.sum_empty,
    NilpotentBCHGroup.exp_zero]

/-- Zero velocity produces the trivial local wall-crossing element `1`. -/
@[simp, grind =] theorem localWallCrossing_zero_right (D : ScatteringDiagram J d hi H) (k : ℕ)
    (p : V) : D.localWallCrossing k p 0 = 1 := by simp [localWallCrossing_def]

/-- Negating the crossing velocity inverts `D.localWallCrossing k p v`. -/
@[simp, grind =] theorem localWallCrossing_neg_right (D : ScatteringDiagram J d hi H) (k : ℕ)
    (p v : V) : D.localWallCrossing k p (-v) = (D.localWallCrossing k p v)⁻¹ := by
  rw [localWallCrossing_def, localWallCrossing_def, ← NilpotentBCHGroup.exp_neg,
    ← Finset.sum_neg_distrib]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [wallCrossingSign_neg_right, neg_smul]

/-- Cutoff transition compatibility for `localWallCrossing` (`k ≤ l`). -/
theorem map_truncationMap_localWallCrossing (D : ScatteringDiagram J d hi H) {k l : ℕ}
    (h : k ≤ l) (p v : V) :
    NilpotentBCHGroup.map (d.truncationMap ℒ h) (D.localWallCrossing l p v) =
      D.localWallCrossing k p v := by
  rw [localWallCrossing_def, localWallCrossing_def, NilpotentBCHGroup.map_exp]
  congr 1; rw [map_sum]
  refine (Finset.sum_congr rfl fun j _ ↦ by
    rw [map_zsmul, CompletedLie.truncationMap_proj h]).trans ?_
  symm; refine Finset.sum_subset (D.activeIndicesAt_mono h p) fun j hj_l hj_k ↦ ?_
  have hzero : ((D.wall j).elem).proj k = 0 := by_contra fun hne ↦
    hj_k (mem_activeIndicesAt_iff.mpr ⟨mem_activeIndices_iff.mpr hne,
      (mem_activeIndicesAt_iff.mp hj_l).2⟩)
  rw [hzero, smul_zero]

/-- Ordered segment product `θ^{(k)}_{x, y}(𝔇) ∈ Exp(𝔤_{≤ k})` multiplying
`D.localWallCrossing k (AffineMap.lineMap x y t) (y - x)` in strictly increasing order of
`t ∈ D.crossingParams hxy`. -/
noncomputable def orderSegmentProduct (D : ScatteringDiagram J d hi H) (k : ℕ) (x y : V)
    (hxy : D.IsOrderAdmissibleSegment k x y) : NilpotentBCHGroup (d.truncatedLie ℒ k) :=
  ((D.crossingParams hxy).sort.map fun t ↦
    D.localWallCrossing k (AffineMap.lineMap x y t) (y - x)).prod

/-- Definitional expansion of `ScatteringDiagram.orderSegmentProduct`. -/
theorem orderSegmentProduct_def (D : ScatteringDiagram J d hi H) (k : ℕ) (x y : V)
    (hxy : D.IsOrderAdmissibleSegment k x y) :
    D.orderSegmentProduct k x y hxy = ((D.crossingParams hxy).sort.map fun t ↦
      D.localWallCrossing k (AffineMap.lineMap x y t) (y - x)).prod := rfl

/-- If `D.crossingParams hxy = ∅`, then `D.orderSegmentProduct k x y hxy = 1`. -/
theorem orderSegmentProduct_eq_one_of_crossingParams_empty {D : ScatteringDiagram J d hi H}
    {k : ℕ} {x y : V} {hxy : D.IsOrderAdmissibleSegment k x y} (hemp : D.crossingParams hxy = ∅) :
    D.orderSegmentProduct k x y hxy = 1 := by
  rw [orderSegmentProduct_def, hemp, Finset.sort_empty, List.map_nil, List.prod_nil]

/-- On a degenerate admissible segment `(x, x)`, `D.orderSegmentProduct k x x hxx = 1`. -/
theorem orderSegmentProduct_self {D : ScatteringDiagram J d hi H} {k : ℕ} {x : V}
    (hxx : D.IsOrderAdmissibleSegment k x x) : D.orderSegmentProduct k x x hxx = 1 := by
  refine orderSegmentProduct_eq_one_of_crossingParams_empty (Finset.eq_empty_iff_forall_notMem.mpr
    fun t ht ↦ ?_)
  obtain ⟨_, j, hj, hmem⟩ := mem_crossingParams_iff.mp ht
  have hsame : AffineMap.lineMap (k := ℝ) x x t = x := by rw [AffineMap.lineMap_same_apply]
  exact hxx.1 (mem_orderSupport_iff.mpr ⟨j, hj, hsame ▸ hmem⟩)

/-- Single-crossing formula for `D.orderSegmentProduct` when `D.crossingParams hxy = {t₀}`. -/
theorem orderSegmentProduct_of_crossingParams_singleton {D : ScatteringDiagram J d hi H}
    {k : ℕ} {x y : V} {hxy : D.IsOrderAdmissibleSegment k x y} {t₀ : ℝ}
    (hsing : D.crossingParams hxy = {t₀}) :
    D.orderSegmentProduct k x y hxy =
      D.localWallCrossing k (AffineMap.lineMap x y t₀) (y - x) := by
  rw [orderSegmentProduct_def, hsing, Finset.sort_singleton, List.map_singleton,
    List.prod_singleton]

/-- Two-crossing ordered product formula for `D.orderSegmentProduct` when `t₁ < t₂`. -/
theorem orderSegmentProduct_of_crossingParams_pair {D : ScatteringDiagram J d hi H}
    {k : ℕ} {x y : V} {hxy : D.IsOrderAdmissibleSegment k x y} {t₁ t₂ : ℝ} (hlt : t₁ < t₂)
    (hpair : D.crossingParams hxy = {t₁, t₂}) :
    D.orderSegmentProduct k x y hxy =
      D.localWallCrossing k (AffineMap.lineMap x y t₁) (y - x) *
        D.localWallCrossing k (AffineMap.lineMap x y t₂) (y - x) := by
  rw [orderSegmentProduct_def, hpair, Finset.sort_pair (· ≤ ·) hlt.le hlt.ne, List.map_cons,
    List.map_singleton, List.prod_cons, List.prod_singleton]

/-- Cutoff transition compatibility for `orderSegmentProduct` (`k ≤ l`). -/
theorem map_truncationMap_orderSegmentProduct (D : ScatteringDiagram J d hi H) {k l : ℕ}
    (h : k ≤ l) {x y : V} (hxy : D.IsOrderAdmissibleSegment l x y) :
    NilpotentBCHGroup.map (d.truncationMap ℒ h) (D.orderSegmentProduct l x y hxy) =
      D.orderSegmentProduct k x y (hxy.of_le h) := by
  rw [orderSegmentProduct_def, orderSegmentProduct_def, map_list_prod, List.map_map]
  have hfun : ((NilpotentBCHGroup.map (d.truncationMap ℒ h)) ∘ fun t : ℝ ↦
        D.localWallCrossing l (AffineMap.lineMap x y t) (y - x)) =
      fun t : ℝ ↦ D.localWallCrossing k (AffineMap.lineMap x y t) (y - x) :=
    funext fun t ↦ D.map_truncationMap_localWallCrossing h (AffineMap.lineMap x y t) (y - x)
  rw [hfun]; symm
  refine Finset.prod_map_sort_subset (fun t ht ↦ ?_) _ fun t htl htk ↦
    D.localWallCrossing_of_notMem_orderSupport (fun hsupp ↦ htk
      (mem_crossingParams_iff_mem_orderSupport.mpr
        ⟨Set.Ioo_subset_Icc_self (mem_crossingParams_iff.mp htl).1, hsupp⟩)) _
  rw [mem_crossingParams_iff_mem_orderSupport] at ht ⊢
  exact ⟨ht.1, D.orderSupport_mono h ht.2⟩

/-- Reversing an order-`k` admissible segment inverts `orderSegmentProduct`. -/
theorem orderSegmentProduct_symm (D : ScatteringDiagram J d hi H) {k : ℕ} {x y : V}
    (hxy : D.IsOrderAdmissibleSegment k x y) :
    D.orderSegmentProduct k y x hxy.symm = (D.orderSegmentProduct k x y hxy)⁻¹ := by
  let e : ℝ ↪ ℝ := ⟨fun t ↦ 1 - t, fun a b (h : 1 - a = 1 - b) ↦ by linarith⟩
  have he : ∀ t : ℝ, e t = 1 - t := fun _ ↦ rfl
  have hanti : StrictAntiOn e (D.crossingParams hxy) := fun _ _ _ _ hab ↦ by rw [he, he]; linarith
  have hmap_set : (D.crossingParams hxy).map e = D.crossingParams hxy.symm := by
    ext t; rw [Finset.mem_map, mem_crossingParams_iff_mem_orderSupport]; refine ⟨?_, ?_⟩
    · rintro ⟨s, hs_mem, rfl⟩
      obtain ⟨hs, hsupp⟩ := mem_crossingParams_iff_mem_orderSupport.mp hs_mem
      rw [he, AffineMap.lineMap_apply_one_sub]
      exact ⟨⟨by linarith [hs.2], by linarith [hs.1]⟩, hsupp⟩
    · rintro ⟨ht, hsupp⟩
      refine ⟨1 - t, mem_crossingParams_iff_mem_orderSupport.mpr
        ⟨⟨by linarith [ht.2], by linarith [ht.1]⟩, ?_⟩, by rw [he]; ring⟩
      rwa [← AffineMap.lineMap_apply_one_sub, sub_sub_cancel]
  have hsort : (D.crossingParams hxy.symm).sort = ((D.crossingParams hxy).sort.map e).reverse := by
    rw [← hmap_set, hanti.map_finsetSort, List.reverse_reverse]
  rw [orderSegmentProduct_def, orderSegmentProduct_def, hsort, List.map_reverse, List.map_map,
    List.prod_inv_reverse, List.map_map]
  congr 2; refine List.map_congr_left fun t _ ↦ ?_
  change D.localWallCrossing k (AffineMap.lineMap y x (1 - t)) (x - y) =
    (D.localWallCrossing k (AffineMap.lineMap x y t) (y - x))⁻¹
  rw [AffineMap.lineMap_apply_one_sub, show x - y = -(y - x) by abel, localWallCrossing_neg_right]

/-- Subdividing an order-`k` admissible segment at `s ∈ (0, 1)` outside `D.orderSupport k` factors
`orderSegmentProduct` multiplicatively. -/
theorem orderSegmentProduct_subdivide (D : ScatteringDiagram J d hi H) {k : ℕ} {x y : V}
    (hxy : D.IsOrderAdmissibleSegment k x y) {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1)
    (hz : AffineMap.lineMap x y s ∉ D.orderSupport k) :
    D.orderSegmentProduct k x y hxy =
      D.orderSegmentProduct k x (AffineMap.lineMap x y s) (hxy.subdivide_left hs hz) *
        D.orderSegmentProduct k (AffineMap.lineMap x y s) y (hxy.subdivide_right hs hz) := by
  have hl (u : ℝ) : AffineMap.lineMap x (AffineMap.lineMap x y s) u =
      AffineMap.lineMap x y (u * s) := by
    simp only [AffineMap.lineMap_apply_module']; match_scalars <;> ring
  have hr (u : ℝ) : AffineMap.lineMap (AffineMap.lineMap x y s) y u =
      AffineMap.lineMap x y (s + u * (1 - s)) := by
    simp only [AffineMap.lineMap_apply_module']; match_scalars <;> ring
  have hdl : AffineMap.lineMap x y s - x = s • (y - x) := by
    rw [AffineMap.lineMap_apply_module', smul_sub]; match_scalars <;> ring
  have hdr : y - AffineMap.lineMap x y s = (1 - s) • (y - x) := by
    rw [AffineMap.lineMap_apply_module', smul_sub]; match_scalars <;> ring
  let hxz := hxy.subdivide_left hs hz; let hzy := hxy.subdivide_right hs hz
  have h1s : 0 < 1 - s := sub_pos.mpr hs.2
  let e₁ : ℝ ↪ ℝ := ⟨fun u ↦ u * s, fun a b (h : a * s = b * s) ↦ mul_right_cancel₀ hs.1.ne' h⟩
  let e₂ : ℝ ↪ ℝ := ⟨fun u ↦ s + u * (1 - s),
    fun a b (h : s + a * (1 - s) = s + b * (1 - s)) ↦
      mul_right_cancel₀ h1s.ne' (add_left_cancel h)⟩
  have he₁ : ∀ u : ℝ, e₁ u = u * s := fun _ ↦ rfl
  have he₂ : ∀ u : ℝ, e₂ u = s + u * (1 - s) := fun _ ↦ rfl
  have hmono₁ : StrictMonoOn e₁ (D.crossingParams hxz) :=
    fun _ _ _ _ hab ↦ by rw [he₁, he₁]; exact mul_lt_mul_of_pos_right hab hs.1
  have hmono₂ : StrictMonoOn e₂ (D.crossingParams hzy) :=
    fun _ _ _ _ hab ↦ by rw [he₂, he₂]; linarith [mul_lt_mul_of_pos_right hab h1s]
  let S₁ := (D.crossingParams hxz).map e₁; let S₂ := (D.crossingParams hzy).map e₂
  have hS₁_lt : ∀ t ∈ S₁, t < s := fun t ht ↦ by
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp ht; rw [he₁]
    exact (mul_lt_iff_lt_one_left hs.1).mpr (mem_crossingParams_iff.mp hu).1.2
  have hS₂_gt : ∀ t ∈ S₂, s < t := fun t ht ↦ by
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp ht; rw [he₂]
    linarith [mul_pos (mem_crossingParams_iff.mp hu).1.1 h1s]
  have hsort : (D.crossingParams hxy).sort = S₁.sort ++ S₂.sort := by
    refine List.SortedLT.eq_of_mem_iff (Finset.sortedLT_sort _)
      (List.sortedLT_append.mpr ⟨Finset.sortedLT_sort S₁, Finset.sortedLT_sort S₂,
        fun a ha b hb ↦ (hS₁_lt a ((Finset.mem_sort _).mp ha)).trans
          (hS₂_gt b ((Finset.mem_sort _).mp hb))⟩) fun t ↦ ?_
    rw [Finset.mem_sort, List.mem_append, Finset.mem_sort, Finset.mem_sort]
    refine ⟨fun ht ↦ ?_, fun ht ↦ ?_⟩
    · rcases lt_trichotomy t s with hlt | rfl | hgt
      · refine Or.inl (Finset.mem_map.mpr ⟨t / s, ?_,
          by rw [he₁]; exact div_mul_cancel₀ t hs.1.ne'⟩)
        rw [mem_crossingParams_iff_mem_orderSupport, hl, div_mul_cancel₀ t hs.1.ne']
        exact ⟨⟨div_nonneg (mem_crossingParams_iff.mp ht).1.1.le hs.1.le,
          (div_le_one hs.1).mpr hlt.le⟩, (mem_crossingParams_iff_mem_orderSupport.mp ht).2⟩
      · exact (hz (mem_crossingParams_iff_mem_orderSupport.mp ht).2).elim
      · refine Or.inr (Finset.mem_map.mpr ⟨(t - s) / (1 - s), ?_,
          by rw [he₂, div_mul_cancel₀ _ h1s.ne']; ring⟩)
        rw [mem_crossingParams_iff_mem_orderSupport, hr, div_mul_cancel₀ _ h1s.ne', add_sub_cancel]
        exact ⟨⟨div_nonneg (sub_nonneg.mpr hgt.le) h1s.le,
          (div_le_one h1s).mpr (by linarith [(mem_crossingParams_iff.mp ht).1.2])⟩,
          (mem_crossingParams_iff_mem_orderSupport.mp ht).2⟩
    · rcases ht with ht₁ | ht₂
      · obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp ht₁
        obtain ⟨huIoo, hsupp⟩ := mem_crossingParams_iff.mp hu
        rw [hl] at hsupp; rw [he₁]
        exact mem_crossingParams_iff.mpr ⟨⟨mul_pos huIoo.1 hs.1,
          (mul_lt_of_lt_one_left hs.1 huIoo.2).trans hs.2⟩, hsupp⟩
      · obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp ht₂
        obtain ⟨huIoo, hsupp⟩ := mem_crossingParams_iff.mp hu
        rw [hr] at hsupp; rw [he₂]
        exact mem_crossingParams_iff.mpr ⟨⟨by nlinarith [huIoo.1, hs.1, hs.2],
          by nlinarith [huIoo.2, hs.2]⟩, hsupp⟩
  rw [orderSegmentProduct_def, orderSegmentProduct_def, orderSegmentProduct_def, hsort,
    ← StrictMonoOn.map_finsetSort e₁ _ hmono₁, ← StrictMonoOn.map_finsetSort e₂ _ hmono₂,
    List.map_append, List.prod_append, List.map_map, List.map_map]
  congr 1
  · congr 1; refine List.map_congr_left fun u _ ↦ ?_
    change D.localWallCrossing k (AffineMap.lineMap x y (u * s)) (y - x) =
      D.localWallCrossing k (AffineMap.lineMap x (AffineMap.lineMap x y s) u)
        (AffineMap.lineMap x y s - x)
    rw [hl, hdl, D.localWallCrossing_smul_pos k _ hs.1]
  · congr 1; refine List.map_congr_left fun u _ ↦ ?_
    change D.localWallCrossing k (AffineMap.lineMap x y (s + u * (1 - s))) (y - x) =
      D.localWallCrossing k (AffineMap.lineMap (AffineMap.lineMap x y s) y u)
        (y - AffineMap.lineMap x y s)
    rw [hr, hdr, D.localWallCrossing_smul_pos k _ h1s]

/-- Order-`k` polygonal path product `θ^{(k)}_{γ, 𝔇} ∈ Exp(𝔤_{≤ k})`. -/
noncomputable def orderPathProduct (D : ScatteringDiagram J d hi H) (k : ℕ) :
    ∀ γ : List V, D.IsOrderAdmissiblePath k γ → NilpotentBCHGroup (d.truncatedLie ℒ k)
  | [], hγ => (D.not_isOrderAdmissiblePath_nil k hγ).elim
  | [_], _ => 1
  | p :: q :: rest, hγ =>
      D.orderSegmentProduct k p q (isOrderAdmissiblePath_cons_cons.mp hγ).1 *
        D.orderPathProduct k (q :: rest) (isOrderAdmissiblePath_cons_cons.mp hγ).2

/-- On a single-vertex path `[p]`, `orderPathProduct` is `1`. -/
@[simp, grind =] theorem orderPathProduct_singleton (D : ScatteringDiagram J d hi H) (k : ℕ)
    (p : V) (hp : D.IsOrderAdmissiblePath k [p]) : D.orderPathProduct k [p] hp = 1 := rfl

/-- Recursive factorization of `orderPathProduct` on a path `p :: q :: rest`. -/
@[simp, grind =] theorem orderPathProduct_cons_cons (D : ScatteringDiagram J d hi H) (k : ℕ)
    (p q : V) (rest : List V) (hγ : D.IsOrderAdmissiblePath k (p :: q :: rest)) :
    D.orderPathProduct k (p :: q :: rest) hγ =
      D.orderSegmentProduct k p q (isOrderAdmissiblePath_cons_cons.mp hγ).1 *
        D.orderPathProduct k (q :: rest) (isOrderAdmissiblePath_cons_cons.mp hγ).2 := rfl

/-- On a single-edge path `[p, q]`, `orderPathProduct` agrees with `orderSegmentProduct`. -/
theorem orderPathProduct_pair (D : ScatteringDiagram J d hi H) (k : ℕ) (p q : V)
    (hγ : D.IsOrderAdmissiblePath k [p, q]) :
    D.orderPathProduct k [p, q] hγ =
      D.orderSegmentProduct k p q (isOrderAdmissiblePath_cons_cons.mp hγ).1 := by simp

/-- Multiplicativity of `orderPathProduct` under admissible path concatenation at `p`. -/
theorem orderPathProduct_append (D : ScatteringDiagram J d hi H) (k : ℕ)
    {γ₁ γ₂ : List V} {p : V} (h₁ : D.IsOrderAdmissiblePath k (γ₁ ++ [p]))
    (h₂ : D.IsOrderAdmissiblePath k (p :: γ₂)) :
    D.orderPathProduct k (γ₁ ++ p :: γ₂) (h₁.append h₂) =
      D.orderPathProduct k (γ₁ ++ [p]) h₁ * D.orderPathProduct k (p :: γ₂) h₂ := by
  induction γ₁ with
  | nil => simp
  | cons q rest ih =>
    cases rest with
    | nil => simp
    | cons r tail =>
      have h₁_tail : D.IsOrderAdmissiblePath k ((r :: tail) ++ [p]) :=
        (isOrderAdmissiblePath_cons_cons.mp h₁).2
      change D.orderPathProduct k (q :: r :: (tail ++ p :: γ₂)) (h₁.append h₂) =
        D.orderPathProduct k (q :: r :: (tail ++ [p])) h₁ * D.orderPathProduct k (p :: γ₂) h₂
      rw [orderPathProduct_cons_cons, orderPathProduct_cons_cons]
      have ih_eq := ih h₁_tail
      change D.orderPathProduct k (r :: (tail ++ p :: γ₂)) (h₁_tail.append h₂) =
        D.orderPathProduct k (r :: (tail ++ [p])) h₁_tail * D.orderPathProduct k (p :: γ₂) h₂
        at ih_eq
      rw [ih_eq, mul_assoc]

/-- Cutoff transition compatibility for `orderPathProduct` (`k ≤ l`). -/
theorem map_truncationMap_orderPathProduct (D : ScatteringDiagram J d hi H) {k l : ℕ} (h : k ≤ l)
    (γ : List V) (hγ : D.IsOrderAdmissiblePath l γ) :
    NilpotentBCHGroup.map (d.truncationMap ℒ h) (D.orderPathProduct l γ hγ) =
      D.orderPathProduct k γ (hγ.of_le h) := by
  induction γ with
  | nil => exact (hγ.ne_nil rfl).elim
  | cons p rest ih =>
    cases rest with
    | nil => simp
    | cons q tail =>
      rw [orderPathProduct_cons_cons, orderPathProduct_cons_cons, map_mul,
        D.map_truncationMap_orderSegmentProduct h, ih]

/-- Reversing an order-`k` admissible polygonal path inverts `orderPathProduct`. -/
theorem orderPathProduct_reverse (D : ScatteringDiagram J d hi H) (k : ℕ) (γ : List V)
    (hγ : D.IsOrderAdmissiblePath k γ) :
    D.orderPathProduct k γ.reverse hγ.reverse = (D.orderPathProduct k γ hγ)⁻¹ := by
  induction γ with
  | nil => exact (hγ.ne_nil rfl).elim
  | cons p rest ih =>
    cases rest with
    | nil => simp
    | cons q tail =>
      obtain ⟨hseg, hrest⟩ := isOrderAdmissiblePath_cons_cons.mp hγ
      have h₁ : D.IsOrderAdmissiblePath k (tail.reverse ++ [q]) := by
        simpa [List.reverse_cons] using hrest.reverse
      have h₂ : D.IsOrderAdmissiblePath k [q, p] :=
        isOrderAdmissiblePath_cons_cons.mpr ⟨hseg.symm, isOrderAdmissiblePath_singleton.mpr hseg.1⟩
      have heq : D.orderPathProduct k (p :: q :: tail).reverse hγ.reverse =
          D.orderPathProduct k (tail.reverse ++ q :: [p]) (h₁.append h₂) := by
        congr 1; simp [List.reverse_cons, List.append_assoc]
      have ih_eq : D.orderPathProduct k (tail.reverse ++ [q]) h₁ =
          (D.orderPathProduct k (q :: tail) hrest)⁻¹ := by
        rw [← ih hrest]; congr 1; simp [List.reverse_cons]
      rw [heq, D.orderPathProduct_append k h₁ h₂, D.orderPathProduct_pair,
        D.orderSegmentProduct_symm hseg, ih_eq, orderPathProduct_cons_cons, mul_inv_rev]

/-- Pronilpotent path-ordered product `θ_{γ, 𝔇} ∈ PronilpotentGroup d ℒ`. -/
noncomputable def pathProduct (D : ScatteringDiagram J d hi H) (γ : List V)
    (hγ : D.IsAdmissiblePath γ) : PronilpotentGroup d ℒ :=
  ⟨fun k ↦ D.orderPathProduct k γ (hγ.orderAdmissible k),
    (mem_completedGroup_iff (pronilpotentGroupTower d ℒ) _).mpr fun k l h ↦
      D.map_truncationMap_orderPathProduct (k := k) (l := l) h γ (hγ.orderAdmissible l)⟩

/-- Definitional expansion of `ScatteringDiagram.pathProduct`. -/
theorem pathProduct_def (D : ScatteringDiagram J d hi H) (γ : List V)
    (hγ : D.IsAdmissiblePath γ) :
    (D.pathProduct γ hγ).val = fun m ↦ D.orderPathProduct m γ (hγ.orderAdmissible m) := rfl

/-- Level-`k` projection of `D.pathProduct γ hγ` equals `D.orderPathProduct k γ`. -/
@[grind =] theorem projection_pathProduct (D : ScatteringDiagram J d hi H) (k : ℕ)
    (γ : List V) (hγ : D.IsAdmissiblePath γ) :
    CompletedGroup.projection k (D.pathProduct γ hγ) =
      D.orderPathProduct k γ (hγ.orderAdmissible k) :=
  CompletedGroup.projection_apply k (D.pathProduct γ hγ)

/-- On a single-vertex admissible path `[p]`, `pathProduct` is `1`. -/
@[simp, grind =] theorem pathProduct_singleton (D : ScatteringDiagram J d hi H) (p : V)
    (hp : D.IsAdmissiblePath [p]) : D.pathProduct [p] hp = 1 :=
  Subtype.ext (funext fun k ↦ D.orderPathProduct_singleton k p (hp.orderAdmissible k))

/-- Reversing any `𝔇`-admissible polygonal path inverts `pathProduct` in `PronilpotentGroup d ℒ`. -/
theorem pathProduct_reverse (D : ScatteringDiagram J d hi H) (γ : List V)
    (hγ : D.IsAdmissiblePath γ) :
    D.pathProduct γ.reverse hγ.reverse = (D.pathProduct γ hγ)⁻¹ :=
  Subtype.ext (funext fun k ↦ D.orderPathProduct_reverse k γ (hγ.orderAdmissible k))
end PathProducts

end ScatteringDiagram

/-! ### 3. Domain-Authentic Planar Path-Product Witness -/

section PlanarPathWitness
private def planarPathIntCast : ℤ × ℤ →+ ℝ × ℝ := (Int.castAddHom ℝ).prodMap (Int.castAddHom ℝ)

private lemma isIntegralLattice_planarPathIntCast : Toric.IsIntegralLattice planarPathIntCast :=
  let h1 := Toric.isIntegralLattice_of_basis (.singleton Unit ℤ) (.singleton Unit ℝ) (by simp)
  h1.prod h1

private lemma realCharacter_planarPathFstNormal :
    isIntegralLattice_planarPathIntCast.realCharacter rankTwoFstNormal = LinearMap.snd ℝ ℝ ℝ :=
  (isIntegralLattice_planarPathIntCast.eq_realCharacter fun _ ↦ by simp [planarPathIntCast]).symm

/-- Domain-authentic planar witness (`ℝ × ℝ`, `ℤ × ℤ`, `TropicalVertexLie ℚ`) exhibiting both an
admissible crossing path with non-identity `pathProduct` and trivial `pathProduct` on a singleton
path off the wall. -/
theorem exists_nontrivial_planar_scatteringDiagram_orderPathProduct :
    ∃ (i : ℤ × ℤ →+ ℝ × ℝ) (hi : Toric.IsIntegralLattice i)
      (D : ScatteringDiagram Unit nonnegQuadrantPositiveDegrees hi
        (tropicalDirectedWallSpaces ℚ (AddMonoidHom.id (ℤ × ℤ)) nonnegQuadrant))
      (γ : List (ℝ × ℝ)) (hγ : D.IsAdmissiblePath γ) (h₀ : D.IsAdmissiblePath [(0, -1)]),
      D.pathProduct γ hγ ≠ 1 ∧ D.pathProduct [(0, -1)] h₀ = 1 := by
  let hi := isIntegralLattice_planarPathIntCast; let d := nonnegQuadrantPositiveDegrees
  let H := tropicalDirectedWallSpaces ℚ (AddMonoidHom.id (ℤ × ℤ)) nonnegQuadrant
  have hm : rankTwoFstNormal ≠ 0 := fun h0 ↦ by simpa using DFunLike.congr_fun h0 (0, 1)
  let w : ScatteringWall d hi H := ScatteringWall.ofHyperplane d hi H rankTwoFstNormal hm 0
    (CompletedLie.ofLie rankTwoFstWallGen)
    (proj_ofLie_mem_truncatedTotalWallSubmodule d H rankTwoFstWallGen_mem_wall)
  let D : ScatteringDiagram Unit d hi H := ScatteringDiagram.single w
  have hnot_supp : ∀ p : ℝ × ℝ, p.2 ≠ 0 → ∀ k : ℕ, p ∉ D.orderSupport k := fun p hp2 k hsupp ↦ by
    obtain ⟨_, _, hmem⟩ := D.mem_orderSupport_iff.mp hsupp
    exact hp2 (by simpa [D, w, realCharacter_planarPathFstNormal] using hmem)
  have h₀ : D.IsAdmissiblePath [(0, -1)] := fun k ↦
    D.isOrderAdmissiblePath_singleton.mpr (hnot_supp _ (by norm_num) k)
  have hadm : D.IsAdmissiblePath [(0, -1), (0, 1)] := fun k ↦ by
    refine D.isOrderAdmissiblePath_cons_cons.mpr
      ⟨⟨hnot_supp _ (by norm_num) k, hnot_supp _ (by norm_num) k, fun t _ hsing ↦ ?_,
        fun _ _ _ _ _ ↦ by simp [D, w, realCharacter_planarPathFstNormal]⟩,
       D.isOrderAdmissiblePath_singleton.mpr (hnot_supp _ (by norm_num) k)⟩
    rcases D.mem_orderSingularLocus_iff.mp hsing with ⟨⟨u, _⟩, hfr⟩ | ⟨⟨_, _⟩, ⟨_, _⟩, hne, _⟩
    · rw [ScatteringDiagram.single_wall w u, ScatteringWall.intrinsicFrontier_ofHyperplane] at hfr
      exact Set.notMem_empty _ hfr
    · exact hne rfl
  refine ⟨planarPathIntCast, hi, D, [(0, -1), (0, 1)], hadm, h₀, fun hprod1 ↦ ?_,
    D.pathProduct_singleton (0, -1) h₀⟩
  have hproj1 : D.orderPathProduct 1 [(0, -1), (0, 1)] (hadm.orderAdmissible 1) = 1 :=
    congrFun (congrArg Subtype.val hprod1) 1
  rw [D.orderPathProduct_pair] at hproj1
  have hact1 : () ∈ D.activeIndices 1 :=
    D.mem_activeIndices_iff.mpr rankTwoFstWallGen_proj_one_ne_zero
  have hmid : AffineMap.lineMap ((0 : ℝ), (-1 : ℝ)) (0, 1) (1 / 2 : ℝ) ∈ w.carrier := by
    rw [ScatteringWall.ofHyperplane_carrier, Set.mem_ofPred_eq,
      realCharacter_planarPathFstNormal, AffineMap.lineMap_apply_module']; norm_num
  have hcross : D.crossingParams
      (D.isOrderAdmissiblePath_cons_cons.mp (hadm.orderAdmissible 1)).1 = {1 / 2} := by
    ext t; rw [D.mem_crossingParams_iff, Finset.mem_singleton]
    refine ⟨fun ⟨_, u, _, hm'⟩ ↦ ?_, fun ht ↦ ht ▸ ⟨⟨by norm_num, by norm_num⟩, (), hact1, hmid⟩⟩
    rw [ScatteringDiagram.single_wall w u, ScatteringWall.ofHyperplane_carrier,
      Set.mem_ofPred_eq, realCharacter_planarPathFstNormal, AffineMap.lineMap_apply_module] at hm'
    simp only [LinearMap.snd_apply, Prod.snd_add, Prod.smul_snd, smul_eq_mul] at hm'; linarith
  have hat : D.activeIndicesAt 1 (AffineMap.lineMap (0, -1) (0, 1) (1 / 2 : ℝ)) = {()} := by
    ext u; cases u; rw [D.mem_activeIndicesAt_iff]
    exact ⟨fun _ ↦ Finset.mem_singleton_self (), fun _ ↦ ⟨hact1, hmid⟩⟩
  rw [D.orderSegmentProduct_of_crossingParams_singleton hcross,
    D.localWallCrossing_of_activeIndicesAt_singleton hat, NilpotentBCHGroup.exp_eq_one_iff]
    at hproj1
  have hsign : wallCrossingSign hi (D.wall ()).normal ((0, 1) - (0, -1)) = -1 :=
    wallCrossingSign_of_pos (by simp [D, w, realCharacter_planarPathFstNormal])
  rw [hsign, neg_one_smul, neg_eq_zero] at hproj1
  exact rankTwoFstWallGen_proj_one_ne_zero hproj1
end PlanarPathWitness

end TauCeti
