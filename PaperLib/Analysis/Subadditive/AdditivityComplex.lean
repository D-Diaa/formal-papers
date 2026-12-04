module

public import PaperLib.Analysis.Subadditive.PiecewiseAffine
public import Mathlib.Analysis.Convex.Extreme

import Mathlib.Analysis.Convex.Strict.Extreme

/-!
# Additivity Cell Complexes and Polyhedral Vertex Reduction

Planar polyhedral cell complexes cut out by adjacent breakpoint intervals of a knot set `U ⊆ ℝ`,
characterization of cell extreme points and convex hulls, affine structure of the additivity slack
`Δφ(x, y) = φ(x) + φ(y) - φ(x + y)` on each cell for piecewise affine functions, extreme-face
convexity of the zero-slack additivity domain `E(φ)`, reduction of global and local slack bounds
(and global subadditivity) to the vertex locus `V(U)`, and uniform positive slack separation on
bounded cell families.

## Main declarations

- `Subadditive.additivitySlack`, `Subadditive.additivityDomain`,
  `Subadditive.subadditive_iff_nonneg_additivitySlack`,
  `Subadditive.additivitySlack_pos_iff_notMem_additivityDomain`,
  `Subadditive.abs_additivitySlack_sub_le_three_mul`
- `Subadditive.additivityCell`, `Subadditive.additivityComplex`, `Subadditive.familyVertices`,
  `Subadditive.complexVertices`, `Subadditive.convex_additivityCell`,
  `Subadditive.isCompact_additivityCell`
- `Subadditive.mem_extremePoints_additivityCell_iff`,
  `Subadditive.extremePoints_additivityCell_subset_complexVertices`,
  `Subadditive.IsKnotSet.familyVertices_additivityComplex_eq_complexVertices`,
  `Subadditive.convexHull_extremePoints_additivityCell`,
  `Subadditive.IsKnotSet.sUnion_additivityComplex_eq_univ`
- `Subadditive.IsPiecewiseAffineWith.exists_affine_additivitySlack_on_cell`,
  `Subadditive.IsPiecewiseAffineWith.isExtreme_inter_additivityDomain`,
  `Subadditive.IsPiecewiseAffineWith.inter_additivityDomain_eq_convexHull_extremePoints`
- `Subadditive.IsPiecewiseAffineWith.forall_mem_additivityComplex_le_additivitySlack_iff`,
  `Subadditive.IsPiecewiseAffineWith.forall_mem_additivityComplex_lt_additivitySlack_iff`,
  `Subadditive.IsPiecewiseAffineWith.forall_le_additivitySlack_iff_complexVertices`,
  `Subadditive.IsPiecewiseAffineWith.subadditive_iff_complexVertices`
- `Subadditive.IsKnotSet.finite_complexVertices_inter_isBounded`,
  `Subadditive.IsKnotSet.finite_familyVertices_of_isBounded_sUnion`,
  `Subadditive.IsPiecewiseAffineWith.exists_pos_lt_additivitySlack_of_familyVertices`
-/

public section

namespace Subadditive

open Set

section AdditivityCells

/-- Additivity slack `Δφ(x, y) = φ x + φ y - φ (x + y)` of `φ : ℝ → ℝ` at `(x, y) ∈ ℝ × ℝ`. -/
def additivitySlack (φ : ℝ → ℝ) (x y : ℝ) : ℝ :=
  φ x + φ y - φ (x + y)

/-- Evaluation formula for `additivitySlack`: `additivitySlack φ x y = φ x + φ y - φ (x + y)`. -/
@[simp, grind =]
theorem additivitySlack_apply (φ : ℝ → ℝ) (x y : ℝ) :
    additivitySlack φ x y = φ x + φ y - φ (x + y) := by rfl

/-- Additivity domain `E(φ) = {(x, y) ∈ ℝ × ℝ | additivitySlack φ x y = 0}` of `φ : ℝ → ℝ`. -/
def additivityDomain (φ : ℝ → ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | additivitySlack φ p.1 p.2 = 0}

/-- Definitional set formula for `additivityDomain φ`. -/
theorem additivityDomain_def (φ : ℝ → ℝ) :
    additivityDomain φ = {p : ℝ × ℝ | additivitySlack φ p.1 p.2 = 0} := by rfl

/-- Membership characterization of `additivityDomain φ`: `p ∈ additivityDomain φ` if and only if
`additivitySlack φ p.1 p.2 = 0`. -/
@[simp, grind =]
theorem mem_additivityDomain_iff {φ : ℝ → ℝ} {p : ℝ × ℝ} :
    p ∈ additivityDomain φ ↔ additivitySlack φ p.1 p.2 = 0 := by rfl

/-- A function `φ : ℝ → ℝ` is subadditive if and only if its additivity slack is nonnegative
everywhere on `ℝ × ℝ`. -/
theorem subadditive_iff_nonneg_additivitySlack (φ : ℝ → ℝ) :
    Subadditive φ ↔ ∀ x y : ℝ, 0 ≤ additivitySlack φ x y :=
  ⟨fun h x y ↦ sub_nonneg.mpr (h x y), fun h x y ↦ sub_nonneg.mp (h x y)⟩

/-- For a subadditive function `φ : ℝ → ℝ`, `0 < additivitySlack φ p.1 p.2` holds if and only if
`p ∉ additivityDomain φ`. -/
theorem additivitySlack_pos_iff_notMem_additivityDomain {φ : ℝ → ℝ} (hsub : Subadditive φ)
    (p : ℝ × ℝ) : 0 < additivitySlack φ p.1 p.2 ↔ p ∉ additivityDomain φ :=
  ⟨fun h hp ↦ h.ne' (mem_additivityDomain_iff.mp hp),
    fun hp ↦ lt_of_le_of_ne ((subadditive_iff_nonneg_additivitySlack φ).mp hsub p.1 p.2)
      (Ne.symm (mt mem_additivityDomain_iff.mpr hp))⟩

/-- If `|φ r - ψ r| ≤ ε` for all `r : ℝ`, then
`|additivitySlack φ x y - additivitySlack ψ x y| ≤ 3 * ε` for all `x y : ℝ`. -/
theorem abs_additivitySlack_sub_le_three_mul {φ ψ : ℝ → ℝ} {ε : ℝ}
    (h : ∀ r : ℝ, |φ r - ψ r| ≤ ε) (x y : ℝ) :
    |additivitySlack φ x y - additivitySlack ψ x y| ≤ 3 * ε := by
  have hdiff : additivitySlack φ x y - additivitySlack ψ x y =
      (φ x - ψ x) + (φ y - ψ y) + -(φ (x + y) - ψ (x + y)) := by
    simp only [additivitySlack_apply]; ring
  rw [hdiff]
  have htri := abs_add_three (φ x - ψ x) (φ y - ψ y) (-(φ (x + y) - ψ (x + y)))
  rw [abs_neg] at htri
  linarith [h x, h y, h (x + y)]

/-- Planar polyhedral cell `{(x, y) ∈ ℝ × ℝ | x ∈ [u₁, u₂], y ∈ [v₁, v₂], x + y ∈ [w₁, w₂]}`. -/
def additivityCell (u₁ u₂ v₁ v₂ w₁ w₂ : ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | p.1 ∈ Icc u₁ u₂ ∧ p.2 ∈ Icc v₁ v₂ ∧ p.1 + p.2 ∈ Icc w₁ w₂}

/-- Definitional set formula for `additivityCell u₁ u₂ v₁ v₂ w₁ w₂`. -/
theorem additivityCell_def (u₁ u₂ v₁ v₂ w₁ w₂ : ℝ) :
    additivityCell u₁ u₂ v₁ v₂ w₁ w₂ =
      {p : ℝ × ℝ | p.1 ∈ Icc u₁ u₂ ∧ p.2 ∈ Icc v₁ v₂ ∧ p.1 + p.2 ∈ Icc w₁ w₂} := by rfl

/-- Membership characterization of `additivityCell u₁ u₂ v₁ v₂ w₁ w₂`. -/
@[simp, grind =]
theorem mem_additivityCell_iff {u₁ u₂ v₁ v₂ w₁ w₂ : ℝ} {p : ℝ × ℝ} :
    p ∈ additivityCell u₁ u₂ v₁ v₂ w₁ w₂ ↔
      p.1 ∈ Icc u₁ u₂ ∧ p.2 ∈ Icc v₁ v₂ ∧ p.1 + p.2 ∈ Icc w₁ w₂ := by rfl

/-- Additivity cell complex `Δ𝒫_U` of planar cells cut out by adjacent pairs of `U ⊆ ℝ`. -/
def additivityComplex (U : Set ℝ) : Set (Set (ℝ × ℝ)) :=
  {F : Set (ℝ × ℝ) | ∃ u₁ u₂ v₁ v₂ w₁ w₂ : ℝ,
    IsAdjacentPair U u₁ u₂ ∧ IsAdjacentPair U v₁ v₂ ∧ IsAdjacentPair U w₁ w₂ ∧
      F = additivityCell u₁ u₂ v₁ v₂ w₁ w₂}

/-- Definitional set formula for `additivityComplex U`. -/
theorem additivityComplex_def (U : Set ℝ) :
    additivityComplex U = {F : Set (ℝ × ℝ) | ∃ u₁ u₂ v₁ v₂ w₁ w₂ : ℝ,
      IsAdjacentPair U u₁ u₂ ∧ IsAdjacentPair U v₁ v₂ ∧ IsAdjacentPair U w₁ w₂ ∧
        F = additivityCell u₁ u₂ v₁ v₂ w₁ w₂} := by rfl

/-- Membership characterization of `additivityComplex U` in terms of adjacent pairs of `U`. -/
@[simp, grind =]
theorem mem_additivityComplex_iff {U : Set ℝ} {F : Set (ℝ × ℝ)} :
    F ∈ additivityComplex U ↔ ∃ u₁ u₂ v₁ v₂ w₁ w₂ : ℝ,
      IsAdjacentPair U u₁ u₂ ∧ IsAdjacentPair U v₁ v₂ ∧ IsAdjacentPair U w₁ w₂ ∧
        F = additivityCell u₁ u₂ v₁ v₂ w₁ w₂ := by rfl

/-- Union `⋃ F ∈ ℱ, F.extremePoints ℝ` of `ℝ`-extreme points over a planar set family `ℱ`. -/
def familyVertices (ℱ : Set (Set (ℝ × ℝ))) : Set (ℝ × ℝ) :=
  ⋃ F ∈ ℱ, F.extremePoints ℝ

/-- Definitional union formula for `familyVertices ℱ`. -/
theorem familyVertices_def (ℱ : Set (Set (ℝ × ℝ))) :
    familyVertices ℱ = ⋃ F ∈ ℱ, F.extremePoints ℝ := by rfl

/-- Membership characterization of `familyVertices ℱ`: `p ∈ familyVertices ℱ` if and only if
`p` is an `ℝ`-extreme point of some cell `F ∈ ℱ`. -/
@[simp, grind =]
theorem mem_familyVertices_iff {ℱ : Set (Set (ℝ × ℝ))} {p : ℝ × ℝ} :
    p ∈ familyVertices ℱ ↔ ∃ F ∈ ℱ, p ∈ F.extremePoints ℝ := by
  simp [familyVertices]

/-- Planar vertex locus `V(U)` of points `(x, y) ∈ ℝ × ℝ` where at least two of `x`, `y`, and
`x + y` belong to `U`. -/
def complexVertices (U : Set ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | (p.1 ∈ U ∧ p.2 ∈ U) ∨ (p.1 ∈ U ∧ p.1 + p.2 ∈ U) ∨ (p.2 ∈ U ∧ p.1 + p.2 ∈ U)}

/-- Definitional set formula for `complexVertices U`. -/
theorem complexVertices_def (U : Set ℝ) :
    complexVertices U =
      {p : ℝ × ℝ | (p.1 ∈ U ∧ p.2 ∈ U) ∨ (p.1 ∈ U ∧ p.1 + p.2 ∈ U) ∨
        (p.2 ∈ U ∧ p.1 + p.2 ∈ U)} := by rfl

/-- Membership characterization of `complexVertices U`: at least two of `p.1`, `p.2`, and
`p.1 + p.2` belong to `U`. -/
@[simp, grind =]
theorem mem_complexVertices_iff {U : Set ℝ} {p : ℝ × ℝ} :
    p ∈ complexVertices U ↔
      (p.1 ∈ U ∧ p.2 ∈ U) ∨ (p.1 ∈ U ∧ p.1 + p.2 ∈ U) ∨ (p.2 ∈ U ∧ p.1 + p.2 ∈ U) := by rfl

/-- Every `additivityCell` in `ℝ × ℝ` is convex. -/
theorem convex_additivityCell (u₁ u₂ v₁ v₂ w₁ w₂ : ℝ) :
    Convex ℝ (additivityCell u₁ u₂ v₁ v₂ w₁ w₂) := by
  intro p hp q hq a b ha hb hab
  rw [mem_additivityCell_iff] at hp hq ⊢
  refine ⟨convex_Icc u₁ u₂ hp.1 hq.1 ha hb hab, convex_Icc v₁ v₂ hp.2.1 hq.2.1 ha hb hab, ?_⟩
  have hsum : (a • p + b • q).1 + (a • p + b • q).2 = a • (p.1 + p.2) + b • (q.1 + q.2) := by
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
  rw [hsum]
  exact convex_Icc w₁ w₂ hp.2.2 hq.2.2 ha hb hab

/-- Every `additivityCell` in `ℝ × ℝ` is compact. -/
theorem isCompact_additivityCell (u₁ u₂ v₁ v₂ w₁ w₂ : ℝ) :
    IsCompact (additivityCell u₁ u₂ v₁ v₂ w₁ w₂) := by
  have heq : additivityCell u₁ u₂ v₁ v₂ w₁ w₂ =
      (Icc u₁ u₂ ×ˢ Icc v₁ v₂) ∩ (fun p : ℝ × ℝ ↦ p.1 + p.2) ⁻¹' Icc w₁ w₂ := by
    ext p; simp only [mem_additivityCell_iff, mem_inter_iff, mem_prod, mem_preimage, and_assoc]
  rw [heq]
  exact (isCompact_Icc.prod isCompact_Icc).inter_right
    (isClosed_Icc.preimage (continuous_fst.add continuous_snd))

end AdditivityCells

section AdditivityCellExtremePoints

private lemma mem_extremePoints_additivityCell_of_boundary {u₁ u₂ v₁ v₂ w₁ w₂ : ℝ} {p : ℝ × ℝ}
    (hp : p ∈ additivityCell u₁ u₂ v₁ v₂ w₁ w₂)
    (hb : (p.1 ∈ ({u₁, u₂} : Set ℝ) ∧ p.2 ∈ ({v₁, v₂} : Set ℝ)) ∨
      (p.1 ∈ ({u₁, u₂} : Set ℝ) ∧ p.1 + p.2 ∈ ({w₁, w₂} : Set ℝ)) ∨
      (p.2 ∈ ({v₁, v₂} : Set ℝ) ∧ p.1 + p.2 ∈ ({w₁, w₂} : Set ℝ))) :
    p ∈ (additivityCell u₁ u₂ v₁ v₂ w₁ w₂).extremePoints ℝ := by
  refine ⟨hp, fun q₁ hq₁ q₂ hq₂ ⟨t₁, t₂, ht₁, ht₂, ht, hcomb⟩ ↦ ?_⟩
  rw [mem_additivityCell_iff] at hq₁ hq₂
  have h1 : p.1 ∈ openSegment ℝ q₁.1 q₂.1 := ⟨t₁, t₂, ht₁, ht₂, ht, congr_arg Prod.fst hcomb⟩
  have h2 : p.2 ∈ openSegment ℝ q₁.2 q₂.2 := ⟨t₁, t₂, ht₁, ht₂, ht, congr_arg Prod.snd hcomb⟩
  have h12 : p.1 + p.2 ∈ openSegment ℝ (q₁.1 + q₁.2) (q₂.1 + q₂.2) :=
    ⟨t₁, t₂, ht₁, ht₂, ht, by
      have hf : t₁ * q₁.1 + t₂ * q₂.1 = p.1 := congr_arg Prod.fst hcomb
      have hs : t₁ * q₁.2 + t₂ * q₂.2 = p.2 := congr_arg Prod.snd hcomb
      simp only [smul_eq_mul]; linarith⟩
  rcases hb with ⟨hb1, hb2⟩ | ⟨hb1, hb3⟩ | ⟨hb2, hb3⟩
  · exact Prod.ext
      (((Set.extremePoints_Icc (hq₁.1.1.trans hq₁.1.2)).symm ▸ hb1).2 hq₁.1 hq₂.1 h1)
      (((Set.extremePoints_Icc (hq₁.2.1.1.trans hq₁.2.1.2)).symm ▸ hb2).2 hq₁.2.1 hq₂.2.1 h2)
  · have he1 := ((Set.extremePoints_Icc (hq₁.1.1.trans hq₁.1.2)).symm ▸ hb1).2 hq₁.1 hq₂.1 h1
    have he3 :=
      ((Set.extremePoints_Icc (hq₁.2.2.1.trans hq₁.2.2.2)).symm ▸ hb3).2 hq₁.2.2 hq₂.2.2 h12
    exact Prod.ext he1 (by linarith)
  · have he2 :=
      ((Set.extremePoints_Icc (hq₁.2.1.1.trans hq₁.2.1.2)).symm ▸ hb2).2 hq₁.2.1 hq₂.2.1 h2
    have he3 :=
      ((Set.extremePoints_Icc (hq₁.2.2.1.trans hq₁.2.2.2)).symm ▸ hb3).2 hq₁.2.2 hq₂.2.2 h12
    exact Prod.ext (by linarith) he2

/-- A point `p ∈ ℝ × ℝ` is an `ℝ`-extreme point of `additivityCell u₁ u₂ v₁ v₂ w₁ w₂` iff `p`
belongs to the cell and at least two of `p.1 ∈ {u₁, u₂}`, `p.2 ∈ {v₁, v₂}`, and
`p.1 + p.2 ∈ {w₁, w₂}` hold. -/
theorem mem_extremePoints_additivityCell_iff {u₁ u₂ v₁ v₂ w₁ w₂ : ℝ} {p : ℝ × ℝ} :
    p ∈ (additivityCell u₁ u₂ v₁ v₂ w₁ w₂).extremePoints ℝ ↔
      p ∈ additivityCell u₁ u₂ v₁ v₂ w₁ w₂ ∧
        ((p.1 ∈ ({u₁, u₂} : Set ℝ) ∧ p.2 ∈ ({v₁, v₂} : Set ℝ)) ∨
          (p.1 ∈ ({u₁, u₂} : Set ℝ) ∧ p.1 + p.2 ∈ ({w₁, w₂} : Set ℝ)) ∨
          (p.2 ∈ ({v₁, v₂} : Set ℝ) ∧ p.1 + p.2 ∈ ({w₁, w₂} : Set ℝ))) := by
  refine ⟨fun hext ↦ ⟨hext.1, ?_⟩,
    fun ⟨hp, hb⟩ ↦ mem_extremePoints_additivityCell_of_boundary hp hb⟩
  have hp := mem_additivityCell_iff.mp hext.1
  by_contra hneg
  have hIoo : ∀ {a b z : ℝ}, z ∈ Icc a b → z ∉ ({a, b} : Set ℝ) → a < z ∧ z < b :=
    fun hz hne ↦ ⟨lt_of_le_of_ne hz.1 (Ne.symm fun h ↦ hne (Or.inl h)),
      lt_of_le_of_ne hz.2 fun h ↦ hne (Or.inr h)⟩
  by_cases hx : p.1 ∈ ({u₁, u₂} : Set ℝ)
  · obtain ⟨hy1, hy2⟩ := hIoo hp.2.1 fun hy ↦ hneg (Or.inl ⟨hx, hy⟩)
    obtain ⟨hw1, hw2⟩ := hIoo hp.2.2 fun hxy ↦ hneg (Or.inr (Or.inl ⟨hx, hxy⟩))
    let ε := min (min (p.2 - v₁) (v₂ - p.2)) (min (p.1 + p.2 - w₁) (w₂ - (p.1 + p.2)))
    have hε : 0 < ε := lt_min (lt_min (sub_pos.mpr hy1) (sub_pos.mpr hy2))
      (lt_min (sub_pos.mpr hw1) (sub_pos.mpr hw2))
    have hm : p - (0, ε) ∈ additivityCell u₁ u₂ v₁ v₂ w₁ w₂ := by
      simp only [mem_additivityCell_iff, Prod.fst_sub, Prod.snd_sub, sub_zero, mem_Icc]
      exact ⟨hp.1, ⟨by grind, by grind⟩, ⟨by grind, by grind⟩⟩
    have hpl : p + (0, ε) ∈ additivityCell u₁ u₂ v₁ v₂ w₁ w₂ := by
      simp only [mem_additivityCell_iff, Prod.fst_add, Prod.snd_add, add_zero, mem_Icc]
      exact ⟨hp.1, ⟨by grind, by grind⟩, ⟨by grind, by grind⟩⟩
    exact hε.ne' (congr_arg Prod.snd
      (sub_eq_self.mp (hext.2 hm hpl (mem_openSegment_sub_add p (0, ε)))))
  · by_cases hy : p.2 ∈ ({v₁, v₂} : Set ℝ)
    · obtain ⟨hx1, hx2⟩ := hIoo hp.1 hx
      obtain ⟨hw1, hw2⟩ := hIoo hp.2.2 fun hxy ↦ hneg (Or.inr (Or.inr ⟨hy, hxy⟩))
      let ε := min (min (p.1 - u₁) (u₂ - p.1)) (min (p.1 + p.2 - w₁) (w₂ - (p.1 + p.2)))
      have hε : 0 < ε := lt_min (lt_min (sub_pos.mpr hx1) (sub_pos.mpr hx2))
        (lt_min (sub_pos.mpr hw1) (sub_pos.mpr hw2))
      have hm : p - (ε, 0) ∈ additivityCell u₁ u₂ v₁ v₂ w₁ w₂ := by
        simp only [mem_additivityCell_iff, Prod.fst_sub, Prod.snd_sub, sub_zero, mem_Icc]
        exact ⟨⟨by grind, by grind⟩, hp.2.1, ⟨by grind, by grind⟩⟩
      have hpl : p + (ε, 0) ∈ additivityCell u₁ u₂ v₁ v₂ w₁ w₂ := by
        simp only [mem_additivityCell_iff, Prod.fst_add, Prod.snd_add, add_zero, mem_Icc]
        exact ⟨⟨by grind, by grind⟩, hp.2.1, ⟨by grind, by grind⟩⟩
      exact hε.ne' (congr_arg Prod.fst
        (sub_eq_self.mp (hext.2 hm hpl (mem_openSegment_sub_add p (ε, 0)))))
    · obtain ⟨hx1, hx2⟩ := hIoo hp.1 hx
      obtain ⟨hy1, hy2⟩ := hIoo hp.2.1 hy
      let ε := min (min (p.1 - u₁) (u₂ - p.1)) (min (p.2 - v₁) (v₂ - p.2))
      have hε : 0 < ε := lt_min (lt_min (sub_pos.mpr hx1) (sub_pos.mpr hx2))
        (lt_min (sub_pos.mpr hy1) (sub_pos.mpr hy2))
      have hm : p - (ε, -ε) ∈ additivityCell u₁ u₂ v₁ v₂ w₁ w₂ := by
        simp only [mem_additivityCell_iff, Prod.fst_sub, Prod.snd_sub, sub_neg_eq_add, mem_Icc]
        exact ⟨⟨by grind, by grind⟩, ⟨by grind, by grind⟩,
          ⟨by linarith [hp.2.2.1], by linarith [hp.2.2.2]⟩⟩
      have hpl : p + (ε, -ε) ∈ additivityCell u₁ u₂ v₁ v₂ w₁ w₂ := by
        simp only [mem_additivityCell_iff, Prod.fst_add, Prod.snd_add, mem_Icc]
        exact ⟨⟨by grind, by grind⟩, ⟨by grind, by grind⟩,
          ⟨by linarith [hp.2.2.1], by linarith [hp.2.2.2]⟩⟩
      exact hε.ne' (congr_arg Prod.fst
        (sub_eq_self.mp (hext.2 hm hpl (mem_openSegment_sub_add p (ε, -ε)))))

/-- When all six endpoints lie in `U`, every extreme point of `additivityCell` lies in
`complexVertices U`. -/
theorem extremePoints_additivityCell_subset_complexVertices {U : Set ℝ} {u₁ u₂ v₁ v₂ w₁ w₂ : ℝ}
    (hu₁ : u₁ ∈ U) (hu₂ : u₂ ∈ U) (hv₁ : v₁ ∈ U) (hv₂ : v₂ ∈ U) (hw₁ : w₁ ∈ U) (hw₂ : w₂ ∈ U) :
    (additivityCell u₁ u₂ v₁ v₂ w₁ w₂).extremePoints ℝ ⊆ complexVertices U := by
  intro p hp
  obtain ⟨-, hb⟩ := mem_extremePoints_additivityCell_iff.mp hp
  have hmU : ∀ {a b z : ℝ}, a ∈ U → b ∈ U → z ∈ ({a, b} : Set ℝ) → z ∈ U := by
    rintro a b z ha hb (rfl | rfl) <;> assumption
  rw [mem_complexVertices_iff]
  rcases hb with ⟨h1, h2⟩ | ⟨h1, h3⟩ | ⟨h2, h3⟩
  · exact Or.inl ⟨hmU hu₁ hu₂ h1, hmU hv₁ hv₂ h2⟩
  · exact Or.inr (Or.inl ⟨hmU hu₁ hu₂ h1, hmU hw₁ hw₂ h3⟩)
  · exact Or.inr (Or.inr ⟨hmU hv₁ hv₂ h2, hmU hw₁ hw₂ h3⟩)

/-- For any knot set `U ⊆ ℝ`, `familyVertices (additivityComplex U) = complexVertices U`. -/
theorem IsKnotSet.familyVertices_additivityComplex_eq_complexVertices {U : Set ℝ}
    (hU : IsKnotSet U) : familyVertices (additivityComplex U) = complexVertices U := by
  refine Subset.antisymm (fun p hp ↦ ?_) fun ⟨x, y⟩ hp ↦ ?_
  · rcases mem_familyVertices_iff.mp hp with ⟨F, hF, hpF⟩
    rcases mem_additivityComplex_iff.mp hF with ⟨u₁, u₂, v₁, v₂, w₁, w₂, hu, hv, hw, rfl⟩
    rw [isAdjacentPair_iff] at hu hv hw
    exact extremePoints_additivityCell_subset_complexVertices hu.2.1 hu.2.2.1 hv.2.1 hv.2.2.1
      hw.2.1 hw.2.2.1 hpF
  · rw [mem_complexVertices_iff] at hp
    rw [mem_familyVertices_iff]
    rcases hp with ⟨hxU, hyU⟩ | ⟨hxU, hxyU⟩ | ⟨hyU, hxyU⟩
    · rcases hU.exists_isAdjacentPair_left hxU with ⟨u₂, hu⟩
      rcases hU.exists_isAdjacentPair_left hyU with ⟨v₂, hv⟩
      rcases hU.exists_isAdjacentPair_mem_Icc (x + y) with ⟨w₁, w₂, hw, hw_mem⟩
      exact ⟨additivityCell x u₂ y v₂ w₁ w₂,
        mem_additivityComplex_iff.mpr ⟨x, u₂, y, v₂, w₁, w₂, hu, hv, hw, rfl⟩,
        mem_extremePoints_additivityCell_of_boundary
          (mem_additivityCell_iff.mpr
            ⟨⟨le_rfl, (isAdjacentPair_iff.mp hu).1.le⟩,
              ⟨le_rfl, (isAdjacentPair_iff.mp hv).1.le⟩, hw_mem⟩)
          (Or.inl ⟨Or.inl rfl, Or.inl rfl⟩)⟩
    · rcases hU.exists_isAdjacentPair_left hxU with ⟨u₂, hu⟩
      rcases hU.exists_isAdjacentPair_mem_Icc y with ⟨v₁, v₂, hv, hv_mem⟩
      rcases hU.exists_isAdjacentPair_left hxyU with ⟨w₂, hw⟩
      exact ⟨additivityCell x u₂ v₁ v₂ (x + y) w₂,
        mem_additivityComplex_iff.mpr ⟨x, u₂, v₁, v₂, x + y, w₂, hu, hv, hw, rfl⟩,
        mem_extremePoints_additivityCell_of_boundary
          (mem_additivityCell_iff.mpr
            ⟨⟨le_rfl, (isAdjacentPair_iff.mp hu).1.le⟩, hv_mem,
              ⟨le_rfl, (isAdjacentPair_iff.mp hw).1.le⟩⟩)
          (Or.inr (Or.inl ⟨Or.inl rfl, Or.inl rfl⟩))⟩
    · rcases hU.exists_isAdjacentPair_mem_Icc x with ⟨u₁, u₂, hu, hu_mem⟩
      rcases hU.exists_isAdjacentPair_left hyU with ⟨v₂, hv⟩
      rcases hU.exists_isAdjacentPair_left hxyU with ⟨w₂, hw⟩
      exact ⟨additivityCell u₁ u₂ y v₂ (x + y) w₂,
        mem_additivityComplex_iff.mpr ⟨u₁, u₂, y, v₂, x + y, w₂, hu, hv, hw, rfl⟩,
        mem_extremePoints_additivityCell_of_boundary
          (mem_additivityCell_iff.mpr
            ⟨hu_mem, ⟨le_rfl, (isAdjacentPair_iff.mp hv).1.le⟩,
              ⟨le_rfl, (isAdjacentPair_iff.mp hw).1.le⟩⟩)
          (Or.inr (Or.inr ⟨Or.inl rfl, Or.inl rfl⟩))⟩

end AdditivityCellExtremePoints

section AdditivityCellConvexHull

private lemma mem_convexHull_of_isExtreme_segment {C B S : Set (ℝ × ℝ)} (hExt : IsExtreme ℝ C B)
    {x y z : ℝ × ℝ} (hxC : x ∈ C) (hyC : y ∈ C) (hzB : z ∈ B) (hz : z ∈ segment ℝ x y)
    (hx : x ∈ B → x ∈ convexHull ℝ S) (hy : y ∈ B → y ∈ convexHull ℝ S) :
    z ∈ convexHull ℝ S := by
  rcases hz with ⟨a, b, ha, hb, hab, rfl⟩
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    rw [zero_smul, hb1, one_smul, zero_add] at hzB ⊢
    exact hy hzB
  · rcases eq_or_lt_of_le hb with rfl | hb_pos
    · have ha1 : a = 1 := by linarith
      rw [zero_smul, ha1, one_smul, add_zero] at hzB ⊢
      exact hx hzB
    · have ho : a • x + b • y ∈ openSegment ℝ x y := ⟨a, b, ha_pos, hb_pos, hab, rfl⟩
      exact (convex_convexHull ℝ S).segment_subset
        (hx (hExt.left_mem_of_mem_openSegment hxC hyC hzB ho))
        (hy (hExt.right_mem_of_mem_openSegment hxC hyC hzB ho)) ⟨a, b, ha, hb, hab, rfl⟩

private lemma mem_convexHull_extremePoints_inter_of_fst {u₁ u₂ v₁ v₂ w₁ w₂ : ℝ} {B : Set (ℝ × ℝ)}
    (hB : IsExtreme ℝ (additivityCell u₁ u₂ v₁ v₂ w₁ w₂) B) {q : ℝ × ℝ} (hq : q ∈ B)
    (hq1 : q.1 ∈ ({u₁, u₂} : Set ℝ)) :
    q ∈ convexHull ℝ ((additivityCell u₁ u₂ v₁ v₂ w₁ w₂).extremePoints ℝ ∩ B) := by
  let C := additivityCell u₁ u₂ v₁ v₂ w₁ w₂
  have hqC := mem_additivityCell_iff.mp (hB.subset hq)
  let y₁ := max v₁ (w₁ - q.1)
  let y₂ := min v₂ (w₂ - q.1)
  have hy : q.2 ∈ Icc y₁ y₂ :=
    ⟨max_le hqC.2.1.1 (by linarith [hqC.2.2.1]), le_min hqC.2.1.2 (by linarith [hqC.2.2.2])⟩
  have hy_le : y₁ ≤ y₂ := hy.1.trans hy.2
  have hw1_le : w₁ - q.1 ≤ y₁ := le_max_right v₁ (w₁ - q.1)
  have hy2_le : y₂ ≤ w₂ - q.1 := min_le_right v₂ (w₂ - q.1)
  have h1C : (q.1, y₁) ∈ C := mem_additivityCell_iff.mpr
    ⟨hqC.1, ⟨le_max_left _ _, hy_le.trans (min_le_left _ _)⟩, ⟨by linarith, by linarith⟩⟩
  have h2C : (q.1, y₂) ∈ C := mem_additivityCell_iff.mpr
    ⟨hqC.1, ⟨(le_max_left _ _).trans hy_le, min_le_left _ _⟩, ⟨by linarith, by linarith⟩⟩
  have h1 : (q.1, y₁) ∈ C.extremePoints ℝ := by
    refine mem_extremePoints_additivityCell_of_boundary h1C ?_
    rcases max_cases v₁ (w₁ - q.1) with ⟨hm, _⟩ | ⟨hm, _⟩
    · exact Or.inl ⟨hq1, Or.inl hm⟩
    · have hw1_eq : q.1 + y₁ = w₁ := by dsimp only [y₁]; linarith
      exact Or.inr (Or.inl ⟨hq1, Or.inl hw1_eq⟩)
  have h2 : (q.1, y₂) ∈ C.extremePoints ℝ := by
    refine mem_extremePoints_additivityCell_of_boundary h2C ?_
    rcases min_cases v₂ (w₂ - q.1) with ⟨hm, _⟩ | ⟨hm, _⟩
    · exact Or.inl ⟨hq1, Or.inr hm⟩
    · have hw2_eq : q.1 + y₂ = w₂ := by dsimp only [y₂]; linarith
      exact Or.inr (Or.inl ⟨hq1, Or.inr hw2_eq⟩)
  have hseg : q ∈ segment ℝ (q.1, y₁) (q.1, y₂) := by
    rw [← segment_eq_Icc (hy.1.trans hy.2)] at hy
    rcases hy with ⟨α, β, hα, hβ, hαβ, hcomb⟩
    exact ⟨α, β, hα, hβ, hαβ, Prod.ext
      (by simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]; linear_combination q.1 * hαβ)
      (by simpa using hcomb)⟩
  exact mem_convexHull_of_isExtreme_segment hB h1C h2C hq hseg
    (fun h1B ↦ subset_convexHull ℝ _ ⟨h1, h1B⟩) (fun h2B ↦ subset_convexHull ℝ _ ⟨h2, h2B⟩)

private lemma mem_convexHull_extremePoints_inter_of_snd {u₁ u₂ v₁ v₂ w₁ w₂ : ℝ} {B : Set (ℝ × ℝ)}
    (hB : IsExtreme ℝ (additivityCell u₁ u₂ v₁ v₂ w₁ w₂) B) {q : ℝ × ℝ} (hq : q ∈ B)
    (hq2 : q.2 ∈ ({v₁, v₂} : Set ℝ)) :
    q ∈ convexHull ℝ ((additivityCell u₁ u₂ v₁ v₂ w₁ w₂).extremePoints ℝ ∩ B) := by
  let C := additivityCell u₁ u₂ v₁ v₂ w₁ w₂
  have hqC := mem_additivityCell_iff.mp (hB.subset hq)
  let x₁ := max u₁ (w₁ - q.2)
  let x₂ := min u₂ (w₂ - q.2)
  have hx : q.1 ∈ Icc x₁ x₂ :=
    ⟨max_le hqC.1.1 (by linarith [hqC.2.2.1]), le_min hqC.1.2 (by linarith [hqC.2.2.2])⟩
  have hx_le : x₁ ≤ x₂ := hx.1.trans hx.2
  have hw1_le : w₁ - q.2 ≤ x₁ := le_max_right u₁ (w₁ - q.2)
  have hx2_le : x₂ ≤ w₂ - q.2 := min_le_right u₂ (w₂ - q.2)
  have h1C : (x₁, q.2) ∈ C := mem_additivityCell_iff.mpr
    ⟨⟨le_max_left _ _, hx_le.trans (min_le_left _ _)⟩, hqC.2.1, ⟨by linarith, by linarith⟩⟩
  have h2C : (x₂, q.2) ∈ C := mem_additivityCell_iff.mpr
    ⟨⟨(le_max_left _ _).trans hx_le, min_le_left _ _⟩, hqC.2.1, ⟨by linarith, by linarith⟩⟩
  have h1 : (x₁, q.2) ∈ C.extremePoints ℝ := by
    refine mem_extremePoints_additivityCell_of_boundary h1C ?_
    rcases max_cases u₁ (w₁ - q.2) with ⟨hm, _⟩ | ⟨hm, _⟩
    · exact Or.inl ⟨Or.inl hm, hq2⟩
    · have hw1_eq : x₁ + q.2 = w₁ := by dsimp only [x₁]; linarith
      exact Or.inr (Or.inr ⟨hq2, Or.inl hw1_eq⟩)
  have h2 : (x₂, q.2) ∈ C.extremePoints ℝ := by
    refine mem_extremePoints_additivityCell_of_boundary h2C ?_
    rcases min_cases u₂ (w₂ - q.2) with ⟨hm, _⟩ | ⟨hm, _⟩
    · exact Or.inl ⟨Or.inr hm, hq2⟩
    · have hw2_eq : x₂ + q.2 = w₂ := by dsimp only [x₂]; linarith
      exact Or.inr (Or.inr ⟨hq2, Or.inr hw2_eq⟩)
  have hseg : q ∈ segment ℝ (x₁, q.2) (x₂, q.2) := by
    rw [← segment_eq_Icc (hx.1.trans hx.2)] at hx
    rcases hx with ⟨α, β, hα, hβ, hαβ, hcomb⟩
    exact ⟨α, β, hα, hβ, hαβ,
      Prod.ext (by simpa using hcomb)
        (by simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; linear_combination q.2 * hαβ)⟩
  exact mem_convexHull_of_isExtreme_segment hB h1C h2C hq hseg
    (fun h1B ↦ subset_convexHull ℝ _ ⟨h1, h1B⟩) (fun h2B ↦ subset_convexHull ℝ _ ⟨h2, h2B⟩)

private lemma subset_convexHull_extremePoints_inter {u₁ u₂ v₁ v₂ w₁ w₂ : ℝ} {B : Set (ℝ × ℝ)}
    (hB : IsExtreme ℝ (additivityCell u₁ u₂ v₁ v₂ w₁ w₂) B) :
    B ⊆ convexHull ℝ ((additivityCell u₁ u₂ v₁ v₂ w₁ w₂).extremePoints ℝ ∩ B) := by
  intro p hp
  have hpC := mem_additivityCell_iff.mp (hB.subset hp)
  let t₁ := max (u₁ - p.1) (p.2 - v₂)
  let t₂ := min (u₂ - p.1) (p.2 - v₁)
  have ht0 : (0 : ℝ) ∈ Icc t₁ t₂ :=
    ⟨max_le (by linarith [hpC.1.1]) (by linarith [hpC.2.1.2]),
      le_min (by linarith [hpC.1.2]) (by linarith [hpC.2.1.1])⟩
  have ht_le : t₁ ≤ t₂ := ht0.1.trans ht0.2
  have ht1_u : u₁ - p.1 ≤ t₁ := le_max_left (u₁ - p.1) (p.2 - v₂)
  have ht1_v : p.2 - v₂ ≤ t₁ := le_max_right (u₁ - p.1) (p.2 - v₂)
  have ht2_u : t₂ ≤ u₂ - p.1 := min_le_left (u₂ - p.1) (p.2 - v₁)
  have ht2_v : t₂ ≤ p.2 - v₁ := min_le_right (u₂ - p.1) (p.2 - v₁)
  have hq1C : (p.1 + t₁, p.2 - t₁) ∈ additivityCell u₁ u₂ v₁ v₂ w₁ w₂ :=
    mem_additivityCell_iff.mpr ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
      ⟨by linarith [hpC.2.2.1], by linarith [hpC.2.2.2]⟩⟩
  have hq2C : (p.1 + t₂, p.2 - t₂) ∈ additivityCell u₁ u₂ v₁ v₂ w₁ w₂ :=
    mem_additivityCell_iff.mpr ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
      ⟨by linarith [hpC.2.2.1], by linarith [hpC.2.2.2]⟩⟩
  have hp_seg : p ∈ segment ℝ (p.1 + t₁, p.2 - t₁) (p.1 + t₂, p.2 - t₂) := by
    rw [← segment_eq_Icc ht_le] at ht0
    rcases ht0 with ⟨α, β, hα, hβ, hαβ, hcomb⟩
    simp only [smul_eq_mul] at hcomb
    exact ⟨α, β, hα, hβ, hαβ, Prod.ext
      (by
        simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
        linear_combination p.1 * hαβ + hcomb)
      (by
        simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
        linear_combination p.2 * hαβ - hcomb)⟩
  refine mem_convexHull_of_isExtreme_segment hB hq1C hq2C hp hp_seg (fun hq1B ↦ ?_) (fun hq2B ↦ ?_)
  · rcases max_cases (u₁ - p.1) (p.2 - v₂) with ⟨hm, _⟩ | ⟨hm, _⟩
    · have h1_eq : (p.1 + t₁, p.2 - t₁).1 = u₁ := by dsimp only [t₁]; linarith
      exact mem_convexHull_extremePoints_inter_of_fst hB hq1B (Or.inl h1_eq)
    · have h2_eq : (p.1 + t₁, p.2 - t₁).2 = v₂ := by dsimp only [t₁]; linarith
      exact mem_convexHull_extremePoints_inter_of_snd hB hq1B (Or.inr h2_eq)
  · rcases min_cases (u₂ - p.1) (p.2 - v₁) with ⟨hm, _⟩ | ⟨hm, _⟩
    · have h1_eq : (p.1 + t₂, p.2 - t₂).1 = u₂ := by dsimp only [t₂]; linarith
      exact mem_convexHull_extremePoints_inter_of_fst hB hq2B (Or.inr h1_eq)
    · have h2_eq : (p.1 + t₂, p.2 - t₂).2 = v₁ := by dsimp only [t₂]; linarith
      exact mem_convexHull_extremePoints_inter_of_snd hB hq2B (Or.inl h2_eq)

/-- Every `additivityCell` is contained in the convex hull of its `ℝ`-extreme points. -/
theorem additivityCell_subset_convexHull_extremePoints (u₁ u₂ v₁ v₂ w₁ w₂ : ℝ) :
    additivityCell u₁ u₂ v₁ v₂ w₁ w₂ ⊆
      convexHull ℝ ((additivityCell u₁ u₂ v₁ v₂ w₁ w₂).extremePoints ℝ) :=
  (subset_convexHull_extremePoints_inter
    (IsExtreme.refl ℝ (additivityCell u₁ u₂ v₁ v₂ w₁ w₂))).trans
      (convexHull_mono inter_subset_left)

/-- Every `additivityCell` equals the convex hull of its `ℝ`-extreme points. -/
theorem convexHull_extremePoints_additivityCell (u₁ u₂ v₁ v₂ w₁ w₂ : ℝ) :
    convexHull ℝ ((additivityCell u₁ u₂ v₁ v₂ w₁ w₂).extremePoints ℝ) =
      additivityCell u₁ u₂ v₁ v₂ w₁ w₂ :=
  Subset.antisymm (convexHull_min extremePoints_subset (convex_additivityCell u₁ u₂ v₁ v₂ w₁ w₂))
    (additivityCell_subset_convexHull_extremePoints u₁ u₂ v₁ v₂ w₁ w₂)

/-- When all six endpoints lie in `U`, an `additivityCell` `C` is contained in
`convexHull ℝ (C ∩ complexVertices U)`. -/
theorem additivityCell_subset_convexHull_inter_complexVertices {U : Set ℝ} {u₁ u₂ v₁ v₂ w₁ w₂ : ℝ}
    (hu₁ : u₁ ∈ U) (hu₂ : u₂ ∈ U) (hv₁ : v₁ ∈ U) (hv₂ : v₂ ∈ U) (hw₁ : w₁ ∈ U) (hw₂ : w₂ ∈ U) :
    additivityCell u₁ u₂ v₁ v₂ w₁ w₂ ⊆
      convexHull ℝ (additivityCell u₁ u₂ v₁ v₂ w₁ w₂ ∩ complexVertices U) :=
  (additivityCell_subset_convexHull_extremePoints u₁ u₂ v₁ v₂ w₁ w₂).trans
    (convexHull_mono (subset_inter extremePoints_subset
      (extremePoints_additivityCell_subset_complexVertices hu₁ hu₂ hv₁ hv₂ hw₁ hw₂)))

/-- Given knots `aᵢ < bᵢ` in `U`, every `p ∈ additivityCell a₁ b₁ a₂ b₂ a₃ b₃` lies in some cell
`G ∈ additivityComplex U` with `G ⊆ additivityCell a₁ b₁ a₂ b₂ a₃ b₃`. -/
theorem IsKnotSet.exists_mem_additivityComplex_subset_additivityCell {U : Set ℝ} (hU : IsKnotSet U)
    {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ} (h₁ : a₁ < b₁) (h₂ : a₂ < b₂) (h₃ : a₃ < b₃)
    (ha₁ : a₁ ∈ U) (hb₁ : b₁ ∈ U) (ha₂ : a₂ ∈ U) (hb₂ : b₂ ∈ U) (ha₃ : a₃ ∈ U) (hb₃ : b₃ ∈ U)
    {p : ℝ × ℝ} (hp : p ∈ additivityCell a₁ b₁ a₂ b₂ a₃ b₃) :
    ∃ G ∈ additivityComplex U, p ∈ G ∧ G ⊆ additivityCell a₁ b₁ a₂ b₂ a₃ b₃ := by
  rw [mem_additivityCell_iff] at hp
  obtain ⟨u₁, u₂, hu, hp1, hau₁, hu₂b⟩ := hU.exists_isAdjacentPair_subset_Icc h₁ ha₁ hb₁ hp.1
  obtain ⟨v₁, v₂, hv, hp2, hav₁, hv₂b⟩ := hU.exists_isAdjacentPair_subset_Icc h₂ ha₂ hb₂ hp.2.1
  obtain ⟨w₁, w₂, hw, hp3, haw₁, hw₂b⟩ := hU.exists_isAdjacentPair_subset_Icc h₃ ha₃ hb₃ hp.2.2
  refine ⟨additivityCell u₁ u₂ v₁ v₂ w₁ w₂,
    mem_additivityComplex_iff.mpr ⟨u₁, u₂, v₁, v₂, w₁, w₂, hu, hv, hw, rfl⟩,
    mem_additivityCell_iff.mpr ⟨hp1, hp2, hp3⟩, fun q hq ↦ ?_⟩
  rw [mem_additivityCell_iff] at hq ⊢
  exact ⟨⟨hau₁.trans hq.1.1, hq.1.2.trans hu₂b⟩, ⟨hav₁.trans hq.2.1.1, hq.2.1.2.trans hv₂b⟩,
    ⟨haw₁.trans hq.2.2.1, hq.2.2.2.trans hw₂b⟩⟩

/-- For any knot set `U ⊆ ℝ`, the cells of `additivityComplex U` cover `ℝ × ℝ`. -/
theorem IsKnotSet.sUnion_additivityComplex_eq_univ {U : Set ℝ} (hU : IsKnotSet U) :
    ⋃₀ additivityComplex U = univ := by
  refine eq_univ_iff_forall.mpr fun ⟨x, y⟩ ↦ ?_
  obtain ⟨u₁, u₂, hu, hx⟩ := hU.exists_isAdjacentPair_mem_Icc x
  obtain ⟨v₁, v₂, hv, hy⟩ := hU.exists_isAdjacentPair_mem_Icc y
  obtain ⟨w₁, w₂, hw, hxy⟩ := hU.exists_isAdjacentPair_mem_Icc (x + y)
  exact mem_sUnion.mpr ⟨additivityCell u₁ u₂ v₁ v₂ w₁ w₂,
    mem_additivityComplex_iff.mpr ⟨u₁, u₂, v₁, v₂, w₁, w₂, hu, hv, hw, rfl⟩,
    mem_additivityCell_iff.mpr ⟨hx, hy, hxy⟩⟩

end AdditivityCellConvexHull

section AdditivityComplexSlack

/-- If `φ` satisfies `IsPiecewiseAffineWith U φ`, then on every cell `F ∈ additivityComplex U`,
`additivitySlack φ` agrees with an affine function `p ↦ a * p.1 + b * p.2 + c`. -/
theorem IsPiecewiseAffineWith.exists_affine_additivitySlack_on_cell {U : Set ℝ} {φ : ℝ → ℝ}
    (hφ : IsPiecewiseAffineWith U φ) {F : Set (ℝ × ℝ)} (hF : F ∈ additivityComplex U) :
    ∃ a b c : ℝ, ∀ p ∈ F, additivitySlack φ p.1 p.2 = a * p.1 + b * p.2 + c := by
  rcases mem_additivityComplex_iff.mp hF with ⟨u₁, u₂, v₁, v₂, w₁, w₂, hu, hv, hw, rfl⟩
  rw [isAdjacentPair_iff] at hu hv hw
  obtain ⟨m₁, c₁, h₁⟩ := hφ.exists_affine_on_Icc_of_disjoint_Ioo hu.1.le hu.2.2.2
  obtain ⟨m₂, c₂, h₂⟩ := hφ.exists_affine_on_Icc_of_disjoint_Ioo hv.1.le hv.2.2.2
  obtain ⟨m₃, c₃, h₃⟩ := hφ.exists_affine_on_Icc_of_disjoint_Ioo hw.1.le hw.2.2.2
  refine ⟨m₁ - m₃, m₂ - m₃, c₁ + c₂ - c₃, fun p hp ↦ ?_⟩
  obtain ⟨hp1, hp2, hp3⟩ := mem_additivityCell_iff.mp hp
  rw [additivitySlack_apply, h₁ p.1 hp1, h₂ p.2 hp2, h₃ (p.1 + p.2) hp3]
  ring

/-- For subadditive `φ` satisfying `IsPiecewiseAffineWith U φ` and `F ∈ additivityComplex U`, the
zero-slack face `F ∩ additivityDomain φ` is an `ℝ`-extreme subset of `F`. -/
theorem IsPiecewiseAffineWith.isExtreme_inter_additivityDomain {U : Set ℝ} {φ : ℝ → ℝ}
    (hφ : IsPiecewiseAffineWith U φ) (hsub : Subadditive φ)
    {F : Set (ℝ × ℝ)} (hF : F ∈ additivityComplex U) :
    IsExtreme ℝ F (F ∩ additivityDomain φ) := by
  obtain ⟨a, b, c, hmc⟩ := hφ.exists_affine_additivitySlack_on_cell hF
  refine ⟨inter_subset_left, fun x hxF y hyF z ⟨hzF, hz0⟩ ⟨α, β, hα, hβ, hαβ, hcomb⟩ ↦ ⟨hxF, ?_⟩⟩
  have hz_eq : additivitySlack φ z.1 z.2 = 0 := mem_additivityDomain_iff.mp hz0
  have hx_nn := (subadditive_iff_nonneg_additivitySlack φ).mp hsub x.1 x.2
  have hy_nn := (subadditive_iff_nonneg_additivitySlack φ).mp hsub y.1 y.2
  have h1 : z.1 = α * x.1 + β * y.1 := by simpa using (congr_arg Prod.fst hcomb).symm
  have h2 : z.2 = α * x.2 + β * y.2 := by simpa using (congr_arg Prod.snd hcomb).symm
  have hlin : additivitySlack φ z.1 z.2 =
      α * additivitySlack φ x.1 x.2 + β * additivitySlack φ y.1 y.2 := by
    rw [hmc z hzF, hmc x hxF, hmc y hyF, h1, h2]
    linear_combination c * hαβ.symm
  exact mem_additivityDomain_iff.mpr (by nlinarith)

/-- For subadditive `φ` satisfying `IsPiecewiseAffineWith U φ` and `F ∈ additivityComplex U`,
`F ∩ additivityDomain φ = convexHull ℝ (F.extremePoints ℝ ∩ additivityDomain φ)`. -/
theorem IsPiecewiseAffineWith.inter_additivityDomain_eq_convexHull_extremePoints {U : Set ℝ}
    {φ : ℝ → ℝ} (hφ : IsPiecewiseAffineWith U φ) (hsub : Subadditive φ)
    {F : Set (ℝ × ℝ)} (hF : F ∈ additivityComplex U) :
    F ∩ additivityDomain φ = convexHull ℝ (F.extremePoints ℝ ∩ additivityDomain φ) := by
  have hExt := hφ.isExtreme_inter_additivityDomain hsub hF
  obtain ⟨a, b, c, hmc⟩ := hφ.exists_affine_additivitySlack_on_cell hF
  rcases mem_additivityComplex_iff.mp hF with ⟨u₁, u₂, v₁, v₂, w₁, w₂, -, -, -, rfl⟩
  refine Subset.antisymm ?_ ?_
  · exact (subset_convexHull_extremePoints_inter hExt).trans
      (convexHull_mono fun p hp ↦ ⟨hp.1, hp.2.2⟩)
  · refine convexHull_min (inter_subset_inter_left _ extremePoints_subset) ?_
    intro x ⟨hxF, hx0⟩ y ⟨hyF, hy0⟩ α β hα hβ hαβ
    have hxyF := convex_additivityCell u₁ u₂ v₁ v₂ w₁ w₂ hxF hyF hα hβ hαβ
    refine ⟨hxyF, mem_additivityDomain_iff.mpr ?_⟩
    have hx_eq : additivitySlack φ x.1 x.2 = 0 := mem_additivityDomain_iff.mp hx0
    have hy_eq : additivitySlack φ y.1 y.2 = 0 := mem_additivityDomain_iff.mp hy0
    rw [hmc _ hxyF]
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    have hlin : a * (α * x.1 + β * y.1) + b * (α * x.2 + β * y.2) + c =
        α * (a * x.1 + b * x.2 + c) + β * (a * y.1 + b * y.2 + c) := by
      linear_combination c * hαβ.symm
    rw [hlin, ← hmc x hxF, ← hmc y hyF, hx_eq, hy_eq]
    ring

private lemma forall_mem_additivityComplex_pred_iff {U : Set ℝ} {φ : ℝ → ℝ}
    (hφ : IsPiecewiseAffineWith U φ) {ℱ : Set (Set (ℝ × ℝ))} (hℱ : ℱ ⊆ additivityComplex U)
    {P : ℝ → Prop} (hconv : ∀ a b c : ℝ, Convex ℝ {q : ℝ × ℝ | P (a * q.1 + b * q.2 + c)}) :
    (∀ F ∈ ℱ, ∀ p ∈ F, P (additivitySlack φ p.1 p.2)) ↔
      ∀ p ∈ familyVertices ℱ, P (additivitySlack φ p.1 p.2) := by
  refine ⟨fun h p hp ↦ ?_, fun h F hF p hp ↦ ?_⟩
  · rcases mem_familyVertices_iff.mp hp with ⟨F, hF, hpF⟩
    exact h F hF p (extremePoints_subset hpF)
  · obtain ⟨a, b, c, hmc⟩ := hφ.exists_affine_additivitySlack_on_cell (hℱ hF)
    rcases mem_additivityComplex_iff.mp (hℱ hF) with ⟨u₁, u₂, v₁, v₂, w₁, w₂, -, -, -, rfl⟩
    have hsub : additivityCell u₁ u₂ v₁ v₂ w₁ w₂ ⊆ {q : ℝ × ℝ | P (a * q.1 + b * q.2 + c)} :=
      (additivityCell_subset_convexHull_extremePoints u₁ u₂ v₁ v₂ w₁ w₂).trans
        (convexHull_min (fun q hq ↦ by
          dsimp only [mem_ofPred_eq]
          rw [← hmc q (extremePoints_subset hq)]
          exact h q (mem_familyVertices_iff.mpr ⟨_, hF, hq⟩)) (hconv a b c))
    rw [hmc p hp]
    exact hsub hp

/-- For `φ` satisfying `IsPiecewiseAffineWith U φ` and `ℱ ⊆ additivityComplex U`, `m ≤ Δφ` holds on
all cells in `ℱ` if and only if it holds on `familyVertices ℱ`. -/
theorem IsPiecewiseAffineWith.forall_mem_additivityComplex_le_additivitySlack_iff {U : Set ℝ}
    {φ : ℝ → ℝ} (hφ : IsPiecewiseAffineWith U φ) {ℱ : Set (Set (ℝ × ℝ))}
    (hℱ : ℱ ⊆ additivityComplex U) (m : ℝ) :
    (∀ F ∈ ℱ, ∀ p ∈ F, m ≤ additivitySlack φ p.1 p.2) ↔
      ∀ p ∈ familyVertices ℱ, m ≤ additivitySlack φ p.1 p.2 :=
  forall_mem_additivityComplex_pred_iff hφ hℱ fun a b c x hx y hy α β hα hβ hαβ ↦ by
    simp only [mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul] at hx hy ⊢
    have hm_ab : α * m + β * m = m := by linear_combination m * hαβ
    have hlin : α * (a * x.1 + b * x.2 + c) + β * (a * y.1 + b * y.2 + c) =
        a * (α * x.1 + β * y.1) + b * (α * x.2 + β * y.2) + c := by linear_combination c * hαβ
    linarith [mul_le_mul_of_nonneg_left hx hα, mul_le_mul_of_nonneg_left hy hβ]

/-- For `φ` satisfying `IsPiecewiseAffineWith U φ` and `ℱ ⊆ additivityComplex U`, `m < Δφ` holds on
all cells in `ℱ` if and only if it holds on `familyVertices ℱ`. -/
theorem IsPiecewiseAffineWith.forall_mem_additivityComplex_lt_additivitySlack_iff {U : Set ℝ}
    {φ : ℝ → ℝ} (hφ : IsPiecewiseAffineWith U φ) {ℱ : Set (Set (ℝ × ℝ))}
    (hℱ : ℱ ⊆ additivityComplex U) (m : ℝ) :
    (∀ F ∈ ℱ, ∀ p ∈ F, m < additivitySlack φ p.1 p.2) ↔
      ∀ p ∈ familyVertices ℱ, m < additivitySlack φ p.1 p.2 :=
  forall_mem_additivityComplex_pred_iff hφ hℱ fun a b c x hx y hy α β hα hβ hαβ ↦ by
    simp only [mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul] at hx hy ⊢
    have hm_ab : α * m + β * m = m := by linear_combination m * hαβ
    have hlin : α * (a * x.1 + b * x.2 + c) + β * (a * y.1 + b * y.2 + c) =
        a * (α * x.1 + β * y.1) + b * (α * x.2 + β * y.2) + c := by linear_combination c * hαβ
    rcases eq_or_lt_of_le hα with rfl | hα_pos
    · have hβ1 : β = 1 := by linarith
      subst hβ1; linarith
    · linarith [mul_lt_mul_of_pos_left hx hα_pos, mul_le_mul_of_nonneg_left hy.le hβ]

/-- For a knot set `U` and `φ` satisfying `IsPiecewiseAffineWith U φ`, `m ≤ additivitySlack φ x y`
holds globally on `ℝ × ℝ` if and only if it holds on `complexVertices U`. -/
theorem IsPiecewiseAffineWith.forall_le_additivitySlack_iff_complexVertices {U : Set ℝ}
    (hU : IsKnotSet U) {φ : ℝ → ℝ} (hφ : IsPiecewiseAffineWith U φ) (m : ℝ) :
    (∀ x y : ℝ, m ≤ additivitySlack φ x y) ↔
      ∀ p ∈ complexVertices U, m ≤ additivitySlack φ p.1 p.2 := by
  refine ⟨fun h p _ ↦ h p.1 p.2, fun h x y ↦ ?_⟩
  have hcov : (x, y) ∈ ⋃₀ additivityComplex U := hU.sUnion_additivityComplex_eq_univ ▸ mem_univ _
  rcases mem_sUnion.mp hcov with ⟨F, hF, hxyF⟩
  refine (hφ.forall_mem_additivityComplex_le_additivitySlack_iff Subset.rfl m).mpr ?_ F hF (x, y)
    hxyF
  rwa [hU.familyVertices_additivityComplex_eq_complexVertices]

/-- A function `φ` satisfying `IsPiecewiseAffineWith U φ` on a knot set `U` is globally subadditive
on `ℝ` if and only if `φ (p.1 + p.2) ≤ φ p.1 + φ p.2` holds for all `p ∈ complexVertices U`. -/
theorem IsPiecewiseAffineWith.subadditive_iff_complexVertices {U : Set ℝ} (hU : IsKnotSet U)
    {φ : ℝ → ℝ} (hφ : IsPiecewiseAffineWith U φ) :
    Subadditive φ ↔ ∀ p ∈ complexVertices U, φ (p.1 + p.2) ≤ φ p.1 + φ p.2 := by
  rw [subadditive_iff_nonneg_additivitySlack,
    hφ.forall_le_additivitySlack_iff_complexVertices hU 0]
  exact ⟨fun h p hp ↦ sub_nonneg.mp (h p hp), fun h p hp ↦ sub_nonneg.mpr (h p hp)⟩

/-- For any knot set `U` and bounded `K ⊆ ℝ × ℝ`, `complexVertices U ∩ K` is finite. -/
theorem IsKnotSet.finite_complexVertices_inter_isBounded {U : Set ℝ} (hU : IsKnotSet U)
    {K : Set (ℝ × ℝ)} (hK : Bornology.IsBounded K) :
    (complexVertices U ∩ K).Finite := by
  obtain ⟨R, hR⟩ := hK.subset_closedBall (0 : ℝ × ℝ)
  have hcoord : ∀ p ∈ K,
      p.1 ∈ Icc (-R) R ∧ p.2 ∈ Icc (-R) R ∧ p.1 + p.2 ∈ Icc (-(2 * R)) (2 * R) := fun p hp ↦ by
    have hpB : dist p 0 ≤ R := Metric.mem_closedBall.mp (hR hp)
    rw [Prod.dist_eq, Prod.fst_zero, Prod.snd_zero] at hpB
    have h1 : |p.1| ≤ R := by
      simpa [Real.dist_eq] using (le_max_left (dist p.1 0) (dist p.2 0)).trans hpB
    have h2 : |p.2| ≤ R := by
      simpa [Real.dist_eq] using (le_max_right (dist p.1 0) (dist p.2 0)).trans hpB
    obtain ⟨h1a, h1b⟩ := abs_le.mp h1
    obtain ⟨h2a, h2b⟩ := abs_le.mp h2
    exact ⟨⟨h1a, h1b⟩, ⟨h2a, h2b⟩, ⟨by linarith, by linarith⟩⟩
  have hU_fin := (isKnotSet_iff.mp hU).1
  have hF₁ : (U ∩ Icc (-R) R).Finite := hU_fin _ (Metric.isBounded_Icc (-R) R)
  have hF₂ : (U ∩ Icc (-(2 * R)) (2 * R)).Finite :=
    hU_fin _ (Metric.isBounded_Icc (-(2 * R)) (2 * R))
  refine (((hF₁.prod hF₁).union
    ((hF₁.prod hF₂).image fun q : ℝ × ℝ ↦ (q.1, q.2 - q.1))).union
    ((hF₁.prod hF₂).image fun q : ℝ × ℝ ↦ (q.2 - q.1, q.1))).subset ?_
  rintro ⟨x, y⟩ ⟨hv, hpK⟩
  obtain ⟨hxR, hyR, hxyR⟩ := hcoord (x, y) hpK
  rw [mem_complexVertices_iff] at hv
  rcases hv with ⟨hxU, hyU⟩ | ⟨hxU, hxyU⟩ | ⟨hyU, hxyU⟩
  · exact Or.inl (Or.inl ⟨⟨hxU, hxR⟩, ⟨hyU, hyR⟩⟩)
  · exact Or.inl (Or.inr ⟨(x, x + y), ⟨⟨hxU, hxR⟩, ⟨hxyU, hxyR⟩⟩,
      Prod.ext rfl (add_sub_cancel_left x y)⟩)
  · exact Or.inr ⟨(y, x + y), ⟨⟨hyU, hyR⟩, ⟨hxyU, hxyR⟩⟩,
      Prod.ext (add_sub_cancel_right x y) rfl⟩

/-- Any subcollection `ℱ ⊆ additivityComplex U` of a knot set `U` with bounded union `⋃₀ ℱ` has
finite `familyVertices ℱ`. -/
theorem IsKnotSet.finite_familyVertices_of_isBounded_sUnion {U : Set ℝ} (hU : IsKnotSet U)
    {ℱ : Set (Set (ℝ × ℝ))} (hℱ : ℱ ⊆ additivityComplex U) (hbd : Bornology.IsBounded (⋃₀ ℱ)) :
    (familyVertices ℱ).Finite := by
  refine (hU.finite_complexVertices_inter_isBounded hbd).subset fun p hp ↦ ?_
  rcases mem_familyVertices_iff.mp hp with ⟨F, hF, hpF⟩
  have hv : p ∈ familyVertices (additivityComplex U) := mem_familyVertices_iff.mpr ⟨F, hℱ hF, hpF⟩
  rw [hU.familyVertices_additivityComplex_eq_complexVertices] at hv
  exact ⟨hv, mem_sUnion.mpr ⟨F, hF, extremePoints_subset hpF⟩⟩

/-- If `U` is a knot set, `φ` satisfies `IsPiecewiseAffineWith U φ`, `ℱ ⊆ additivityComplex U` has
bounded union, and `0 < additivitySlack φ` on `familyVertices ℱ`, then there exists `γ > 0` with
`γ < additivitySlack φ` across every cell `F ∈ ℱ`. -/
theorem IsPiecewiseAffineWith.exists_pos_lt_additivitySlack_of_familyVertices {U : Set ℝ}
    (hU : IsKnotSet U) {φ : ℝ → ℝ} (hφ : IsPiecewiseAffineWith U φ) {ℱ : Set (Set (ℝ × ℝ))}
    (hℱ : ℱ ⊆ additivityComplex U) (hbd : Bornology.IsBounded (⋃₀ ℱ))
    (hpos : ∀ p ∈ familyVertices ℱ, 0 < additivitySlack φ p.1 p.2) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ F ∈ ℱ, ∀ p ∈ F, γ < additivitySlack φ p.1 p.2 := by
  have hfin := hU.finite_familyVertices_of_isBounded_sUnion hℱ hbd
  rcases hfin.toFinset.eq_empty_or_nonempty with hemp | hne
  · refine ⟨1, zero_lt_one, (hφ.forall_mem_additivityComplex_lt_additivitySlack_iff hℱ 1).mpr
      fun p hp ↦ ?_⟩
    exact False.elim (Finset.notMem_empty p (hemp ▸ hfin.mem_toFinset.mpr hp))
  · have himg_ne : (hfin.toFinset.image fun p : ℝ × ℝ ↦ additivitySlack φ p.1 p.2).Nonempty :=
      hne.image _
    let m₀ := (hfin.toFinset.image fun p : ℝ × ℝ ↦ additivitySlack φ p.1 p.2).min' himg_ne
    obtain ⟨p₀, hp₀, hm₀_eq⟩ := Finset.mem_image.mp (Finset.min'_mem _ himg_ne)
    have hm₀_pos : 0 < m₀ := by linarith [hm₀_eq, hpos p₀ (hfin.mem_toFinset.mp hp₀)]
    refine ⟨m₀ / 2, half_pos hm₀_pos,
      (hφ.forall_mem_additivityComplex_lt_additivitySlack_iff hℱ (m₀ / 2)).mpr fun p hp ↦ ?_⟩
    have hle : m₀ ≤ additivitySlack φ p.1 p.2 :=
      Finset.min'_le _ _ (Finset.mem_image_of_mem _ (hfin.mem_toFinset.mpr hp))
    linarith

end AdditivityComplexSlack

section Witnesses

/-- Non-vacuity witness: `(0, 0)` is an `ℝ`-extreme point of the unit additivity cell
`additivityCell 0 1 0 1 0 1`. -/
theorem zero_mem_extremePoints_additivityCell_unit :
    ((0 : ℝ), (0 : ℝ)) ∈ (additivityCell 0 1 0 1 0 1).extremePoints ℝ :=
  mem_extremePoints_additivityCell_iff.mpr
    ⟨by simp, Or.inl ⟨Or.inl rfl, Or.inl rfl⟩⟩

/-- Separation witness: `(1 / 4, 1 / 4)` lies in `additivityCell 0 1 0 1 0 1` but is not an
`ℝ`-extreme point of that cell. -/
theorem quarter_mem_additivityCell_notMem_extremePoints_unit :
    ((1 / 4 : ℝ), (1 / 4 : ℝ)) ∈ additivityCell 0 1 0 1 0 1 ∧
      ((1 / 4 : ℝ), (1 / 4 : ℝ)) ∉ (additivityCell 0 1 0 1 0 1).extremePoints ℝ := by
  refine ⟨by rw [mem_additivityCell_iff]; norm_num, fun hext ↦ ?_⟩
  rw [mem_extremePoints_additivityCell_iff] at hext
  norm_num at hext

/-- Non-vacuity and separation witness for `additivityDomain`: `(1, 1) ∈ additivityDomain abs`
whereas `(1, -1) ∉ additivityDomain abs`. -/
theorem mem_and_notMem_additivityDomain_abs :
    ((1 : ℝ), (1 : ℝ)) ∈ additivityDomain abs ∧
      ((1 : ℝ), (-1 : ℝ)) ∉ additivityDomain abs := by
  simp only [mem_additivityDomain_iff, additivitySlack_apply]
  norm_num

/-- Non-vacuity and non-tautology witness for `complexVertices` on `ℤ ⊆ ℝ`: `(0, 0)` belongs to
`complexVertices (Set.range Int.cast)` whereas `(1 / 3, 1 / 3)` does not. -/
theorem zero_mem_and_third_notMem_complexVertices_range_int :
    ((0 : ℝ), (0 : ℝ)) ∈ complexVertices (range (Int.cast : ℤ → ℝ)) ∧
      ((1 / 3 : ℝ), (1 / 3 : ℝ)) ∉ complexVertices (range (Int.cast : ℤ → ℝ)) := by
  refine ⟨mem_complexVertices_iff.mpr (Or.inl ⟨⟨0, Int.cast_zero⟩, ⟨0, Int.cast_zero⟩⟩), ?_⟩
  rw [mem_complexVertices_iff]
  have h13 : (1 / 3 : ℝ) ∉ range (Int.cast : ℤ → ℝ) := by
    rintro ⟨k, hk⟩
    have h0 : (0 : ℤ) < k := by exact_mod_cast (by linarith : (0 : ℝ) < (k : ℝ))
    have h1 : k < (1 : ℤ) := by exact_mod_cast (by linarith : (k : ℝ) < 1)
    omega
  have h23 : (1 / 3 : ℝ) + (1 / 3 : ℝ) ∉ range (Int.cast : ℤ → ℝ) := by
    rintro ⟨k, hk⟩
    have h0 : (0 : ℤ) < k := by exact_mod_cast (by linarith : (0 : ℝ) < (k : ℝ))
    have h1 : k < (1 : ℤ) := by exact_mod_cast (by linarith : (k : ℝ) < 1)
    omega
  rintro (⟨h, -⟩ | ⟨h, -⟩ | ⟨-, h⟩)
  · exact h13 h
  · exact h13 h
  · exact h23 h

/-- Non-vacuity and non-tautology witness for `additivityComplex` on `ℤ ⊆ ℝ`: the unit cell
belongs to `additivityComplex (Set.range Int.cast)` whereas `Set.univ` does not. -/
theorem unit_mem_and_univ_notMem_additivityComplex_range_int :
    additivityCell 0 1 0 1 0 1 ∈ additivityComplex (range (Int.cast : ℤ → ℝ)) ∧
      (univ : Set (ℝ × ℝ)) ∉ additivityComplex (range (Int.cast : ℤ → ℝ)) := by
  refine ⟨mem_additivityComplex_iff.mpr ⟨0, 1, 0, 1, 0, 1, isAdjacentPair_zero_one_range_int,
    isAdjacentPair_zero_one_range_int, isAdjacentPair_zero_one_range_int, rfl⟩, ?_⟩
  rintro h
  rcases mem_additivityComplex_iff.mp h with ⟨u₁, u₂, v₁, v₂, w₁, w₂, -, -, -, heq⟩
  have hbdd : Bornology.IsBounded (univ : Set (ℝ × ℝ)) :=
    heq ▸ (isCompact_additivityCell u₁ u₂ v₁ v₂ w₁ w₂).isBounded
  obtain ⟨R, hR⟩ := hbdd.subset_closedBall (0 : ℝ × ℝ)
  have hmem : (max R 0 + 1, (0 : ℝ)) ∈ Metric.closedBall (0 : ℝ × ℝ) R := hR (mem_univ _)
  rw [Metric.mem_closedBall, Prod.dist_eq, Prod.fst_zero, Real.dist_0_eq_abs] at hmem
  have hpos : 0 ≤ max R 0 + 1 := by positivity
  linarith [(le_max_left (|max R 0 + 1|) (dist (0 : ℝ) 0)).trans hmem, abs_of_nonneg hpos,
    le_max_left R 0]

end Witnesses

end Subadditive
