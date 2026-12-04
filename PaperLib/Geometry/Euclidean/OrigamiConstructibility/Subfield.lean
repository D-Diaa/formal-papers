module

public import PaperLib.Geometry.Euclidean.OrigamiConstructibility.Defs
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.FieldTheory.Minpoly.Field
public import Mathlib.RingTheory.Algebraic.Defs

/-!
# Subfield Closure, Origami Inclusion, and Wantzel's Theorem (`Subfield`)

Algebraic subfield structure for classical straightedge-and-compass and Huzita–Justin–Hatori
origami constructibility, inclusion of straightedge-and-compass inside origami constructibility, and
Wantzel's `2 ^ m` degree-tower theorem:

1. **Coordinate characterizations and constructible subfields**:
   `PaperLib.EuclideanGeometry.isCompassPoint_planarPt_iff`,
   `PaperLib.EuclideanGeometry.isOrigamiPoint_planarPt_iff`, `PaperLib.Real.compassSubfield`, and
   `PaperLib.Real.origamiSubfield`, together with rational-number membership and nonnegative
   `Real.sqrt` closure (`PaperLib.Real.IsCompassConstructible.sqrt`,
   `PaperLib.Real.IsOrigamiConstructible.sqrt`).
2. **Inclusion of compass constructibility in origami constructibility**:
   `PaperLib.EuclideanGeometry.IsCompassPoint.isOrigamiPoint`,
   `PaperLib.Real.IsCompassConstructible.isOrigamiConstructible`, and
   `PaperLib.Real.compassSubfield_le_origamiSubfield`.
3. **Degree-bounded field towers and Wantzel's theorem**:
   `PaperLib.EuclideanGeometry.IsDegBoundTower` (used internally here and in `Algebraicity.lean`),
   `PaperLib.EuclideanGeometry.IsCompassPoint.exists_intermediateField_finrank_two_pow`,
   `PaperLib.Real.IsCompassConstructible.exists_intermediateField_finrank_two_pow`,
   `PaperLib.Real.IsCompassConstructible.isAlgebraic`, and
   `PaperLib.Real.not_isCompassConstructible_of_transcendental`.

## Main definitions

* `PaperLib.Real.compassSubfield`, `PaperLib.Real.origamiSubfield`.
* `PaperLib.EuclideanGeometry.IsDegBoundTower`.

## Main results

* `PaperLib.EuclideanGeometry.isCompassPoint_planarPt_iff`,
  `PaperLib.EuclideanGeometry.isOrigamiPoint_planarPt_iff`.
* `PaperLib.Real.IsCompassConstructible.sqrt`, `PaperLib.Real.IsOrigamiConstructible.sqrt`.
* `PaperLib.EuclideanGeometry.IsCompassPoint.isOrigamiPoint`,
  `PaperLib.Real.IsCompassConstructible.isOrigamiConstructible`,
  `PaperLib.Real.compassSubfield_le_origamiSubfield`.
* `PaperLib.EuclideanGeometry.IsCompassPoint.exists_intermediateField_finrank_two_pow`,
  `PaperLib.Real.IsCompassConstructible.exists_intermediateField_finrank_two_pow`,
  `PaperLib.Real.IsCompassConstructible.isAlgebraic`,
  `PaperLib.Real.not_isCompassConstructible_of_transcendental`.

## References

* R. C. Alperin, *A Mathematical Theory of Origami Constructions and Numbers*, New York Journal of
  Mathematics 6 (2000), 119–133.
* T. C. Hull, *Solving Cubics With Creases: The Work of Beloch and Lill*, The American Mathematical
  Monthly 118 (2011), no. 4, 307–315, DOI `10.4169/amer.math.monthly.118.04.307`.
* G. E. Martin, *Geometric Constructions*, Springer, New York, 1998,
  DOI `10.1007/978-1-4612-0629-3`.
* D. A. Cox, *Galois Theory*, 2nd ed., Wiley, 2012, DOI `10.1002/9781118218457`.
* R. Hartshorne, *Geometry: Euclid and Beyond*, Springer, New York, 2000,
  DOI `10.1007/978-0-387-22676-7`.
-/

public section

open Polynomial Set
open scoped IntermediateField RealInnerProductSpace

namespace PaperLib.EuclideanGeometry

noncomputable section

/-! ### 1. Compass coordinate characterization, subfield, and square-root closure -/

private theorem isCompassPoint_pointReflect {p q : EuclideanSpace ℝ (Fin 2)}
    (hp : IsCompassPoint p) (hq : IsCompassPoint q) (hpq : p ≠ q) :
    IsCompassPoint ((2 : ℝ) • q - p) := by
  have hL : (2 : ℝ) • q - p ∈ PlanarLine.through hpq :=
    (PlanarLine.mem_through_iff hpq).mpr ⟨2, by ext i; simp; ring⟩
  have hC : (2 : ℝ) • q - p ∈ PlanarCircle.through hpq := by
    rw [PlanarCircle.mem_through_iff, dist_eq_norm, dist_eq_norm]
    have heq : (2 : ℝ) • q - p - q = -(p - q) := by ext i; simp; ring
    rw [heq, norm_neg]
  exact IsCompassPoint.line_circle_inter hp hq hq hp hpq hpq hL hC

private theorem equilateral_dist_eq (p q : EuclideanSpace ℝ (Fin 2)) (ε : ℝ) (hε : ε ^ 2 = 1) :
    let s := midpoint ℝ p q + (ε * (√3 / 2)) • perpVec (q - p)
    dist s p = dist q p ∧ dist s q = dist p q := by
  intro s
  have h3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs0 : s 0 = (p 0 + q 0) / 2 + ε * (√3 / 2) * -(q 1 - p 1) := by
    simp [s, midpoint_eq_smul_add]; ring
  have hs1 : s 1 = (p 1 + q 1) / 2 + ε * (√3 / 2) * (q 0 - p 0) := by
    simp [s, midpoint_eq_smul_add]; ring
  have hsp : dist s p ^ 2 = dist q p ^ 2 := by
    rw [dist_sq_eq_coord_sq_add, dist_sq_eq_coord_sq_add, hs0, hs1]
    calc
      ((p 0 + q 0) / 2 + ε * (√3 / 2) * -(q 1 - p 1) - p 0) ^ 2 +
          ((p 1 + q 1) / 2 + ε * (√3 / 2) * (q 0 - p 0) - p 1) ^ 2
        = ((q 0 - p 0) ^ 2 + (q 1 - p 1) ^ 2) * (1 + ε ^ 2 * (√3) ^ 2) / 4 := by ring
      _ = (q 0 - p 0) ^ 2 + (q 1 - p 1) ^ 2 := by rw [hε, h3]; ring
  have hsq : dist s q ^ 2 = dist p q ^ 2 := by
    rw [dist_sq_eq_coord_sq_add, dist_sq_eq_coord_sq_add, hs0, hs1]
    calc
      ((p 0 + q 0) / 2 + ε * (√3 / 2) * -(q 1 - p 1) - q 0) ^ 2 +
          ((p 1 + q 1) / 2 + ε * (√3 / 2) * (q 0 - p 0) - q 1) ^ 2
        = ((q 0 - p 0) ^ 2 + (q 1 - p 1) ^ 2) * (1 + ε ^ 2 * (√3) ^ 2) / 4 := by ring
      _ = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by rw [hε, h3]; ring
  exact ⟨(sq_eq_sq₀ dist_nonneg dist_nonneg).mp hsp, (sq_eq_sq₀ dist_nonneg dist_nonneg).mp hsq⟩

private theorem exists_compass_perpBisector {p q : EuclideanSpace ℝ (Fin 2)}
    (hp : IsCompassPoint p) (hq : IsCompassPoint q) (hpq : p ≠ q) :
    ∃ s₁ s₂ : EuclideanSpace ℝ (Fin 2), ∃ hs : s₁ ≠ s₂,
      IsCompassPoint s₁ ∧ IsCompassPoint s₂ ∧
      PlanarLine.through hs = PlanarLine.perpBisector hpq := by
  let w : EuclideanSpace ℝ (Fin 2) := perpVec (q - p)
  have hw0 : w ≠ 0 := perpVec_eq_zero_iff.not.mpr (sub_ne_zero.mpr hpq.symm)
  let s₁ := midpoint ℝ p q + ((1 : ℝ) * (√3 / 2)) • w
  let s₂ := midpoint ℝ p q + ((-1 : ℝ) * (√3 / 2)) • w
  have hs : s₁ ≠ s₂ := fun heq ↦ by
    have hsub : s₁ - s₂ = √3 • w := by ext i; simp [s₁, s₂]; ring
    rw [heq, sub_self, eq_comm, smul_eq_zero] at hsub
    exact hsub.elim (Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 3)) hw0
  have hc_ne : PlanarCircle.through hpq.symm ≠ PlanarCircle.through hpq := fun hc ↦
    hpq (by simpa using congrArg PlanarCircle.center hc)
  obtain ⟨hd₁p, hd₁q⟩ := equilateral_dist_eq p q 1 (by norm_num)
  obtain ⟨hd₂p, hd₂q⟩ := equilateral_dist_eq p q (-1) (by norm_num)
  have hs₁ : IsCompassPoint s₁ := IsCompassPoint.circle_inter hp hq hq hp hpq.symm hpq hc_ne
    ((PlanarCircle.mem_through_iff hpq.symm).mpr hd₁p)
    ((PlanarCircle.mem_through_iff hpq).mpr hd₁q)
  have hs₂ : IsCompassPoint s₂ := IsCompassPoint.circle_inter hp hq hq hp hpq.symm hpq hc_ne
    ((PlanarCircle.mem_through_iff hpq.symm).mpr hd₂p)
    ((PlanarCircle.mem_through_iff hpq).mpr hd₂q)
  refine ⟨s₁, s₂, hs, hs₁, hs₂, (PlanarLine.eq_through_of_mem hs ?_ ?_).symm⟩
  · rw [PlanarLine.mem_perpBisector_iff, hd₁p, hd₁q, dist_comm]
  · rw [PlanarLine.mem_perpBisector_iff, hd₂p, hd₂q, dist_comm]

private theorem isCompassPoint_midpoint {p q : EuclideanSpace ℝ (Fin 2)}
    (hp : IsCompassPoint p) (hq : IsCompassPoint q) (hpq : p ≠ q) :
    IsCompassPoint (midpoint ℝ p q) := by
  obtain ⟨s₁, s₂, hs, hs₁, hs₂, hbis⟩ := exists_compass_perpBisector hp hq hpq
  have hmL₁ : midpoint ℝ p q ∈ PlanarLine.through hpq :=
    (PlanarLine.mem_through_iff hpq).mpr ⟨1 / 2, by ext i; simp [midpoint_eq_smul_add]; ring⟩
  have hmL₂ : midpoint ℝ p q ∈ PlanarLine.through hs :=
    hbis ▸ PlanarLine.midpoint_mem_perpBisector hpq
  have huniq : ∃! r, r ∈ PlanarLine.through hpq ∧ r ∈ PlanarLine.through hs := by
    rw [hbis, PlanarLine.through_eq_ofNormal, PlanarLine.perpBisector_eq_ofNormal,
      PlanarLine.existsUnique_mem_ofNormal_iff, planarDet_def, perpVec_apply_zero,
      perpVec_apply_one]
    intro h0
    have hsq : (q - p) 0 ^ 2 + (q - p) 1 ^ 2 = 0 := by linarith
    have hc0 : (q - p) 0 = 0 := by nlinarith [hsq]
    have hc1 : (q - p) 1 = 0 := by nlinarith [hsq]
    exact sub_ne_zero.mpr hpq.symm (planar_ext_iff.mpr ⟨by simpa using hc0, by simpa using hc1⟩)
  exact IsCompassPoint.line_inter hp hq hs₁ hs₂ hpq hs huniq hmL₁ hmL₂

private theorem isCompassPoint_neg_unitX : IsCompassPoint (planarPt (-1) 0) := by
  have hne : planarPt 1 0 ≠ planarPt 0 0 := by simp
  have h := isCompassPoint_pointReflect IsCompassPoint.unitX IsCompassPoint.origin hne
  rwa [show (2 : ℝ) • planarPt 0 0 - planarPt 1 0 = planarPt (-1) 0 by ext i; fin_cases i <;> simp]
    at h

private theorem isCompassPoint_unitY : IsCompassPoint (planarPt 0 1) := by
  have hne : planarPt (-1) 0 ≠ planarPt 1 0 := by norm_num [planarPt_ext_iff]
  obtain ⟨s₁, s₂, hs, hs₁, hs₂, hbis⟩ :=
    exists_compass_perpBisector isCompassPoint_neg_unitX IsCompassPoint.unitX hne
  have hbis_vert : PlanarLine.perpBisector hne = vertLine 0 := by
    ext r
    rw [PlanarLine.mem_perpBisector_iff, mem_vertLine, ← sq_eq_sq₀ dist_nonneg dist_nonneg,
      dist_sq_eq_coord_sq_add, dist_sq_eq_coord_sq_add]
    simp only [planarPt_apply_zero, planarPt_apply_one]
    constructor <;> intro h <;> linarith
  have hu0 : planarPt 1 0 ≠ planarPt 0 0 := by simp
  exact IsCompassPoint.line_circle_inter hs₁ hs₂ IsCompassPoint.origin IsCompassPoint.unitX
    hs hu0 (by rw [hbis, hbis_vert, mem_vertLine]; rfl) (by simp)

private theorem isCompassPoint_zero_iff {t : ℝ} :
    IsCompassPoint (planarPt 0 t) ↔ IsCompassPoint (planarPt t 0) := by
  by_cases ht : t = 0
  · subst ht; exact Iff.rfl
  · have h01 : planarPt 0 0 ≠ planarPt 0 1 := by simp
    have h10 : planarPt 0 0 ≠ planarPt 1 0 := by simp
    have hvert : PlanarLine.through h01 = vertLine 0 :=
      (PlanarLine.eq_through_of_mem h01 (by simp) (by simp)).symm
    have hhoriz : PlanarLine.through h10 = horizLine 0 :=
      (PlanarLine.eq_through_of_mem h10 (by simp) (by simp)).symm
    refine ⟨fun hy ↦ ?_, fun hx ↦ ?_⟩
    · have hy0 : planarPt 0 t ≠ planarPt 0 0 := by simp [ht]
      exact IsCompassPoint.line_circle_inter IsCompassPoint.origin IsCompassPoint.unitX
        IsCompassPoint.origin hy h10 hy0 (by rw [hhoriz]; simp) (by simp [add_comm])
    · have hx0 : planarPt t 0 ≠ planarPt 0 0 := by simp [ht]
      exact IsCompassPoint.line_circle_inter IsCompassPoint.origin isCompassPoint_unitY
        IsCompassPoint.origin hx h01 hx0 (by rw [hvert]; simp) (by simp [add_comm])

/-- A planar point `(x, y)` is compass-constructible if and only if both coordinates `x` and `y`
are compass-constructible real numbers. -/
theorem isCompassPoint_planarPt_iff {x y : ℝ} :
    IsCompassPoint (planarPt x y) ↔
      Real.IsCompassConstructible x ∧ Real.IsCompassConstructible y := by
  rw [Real.isCompassConstructible_def, Real.isCompassConstructible_def]
  have h10 : planarPt 0 0 ≠ planarPt 1 0 := by simp
  have h01 : planarPt 0 0 ≠ planarPt 0 1 := by simp
  have hhoriz0 : PlanarLine.through h10 = horizLine 0 :=
    (PlanarLine.eq_through_of_mem h10 (by simp) (by simp)).symm
  have hvert0 : PlanarLine.through h01 = vertLine 0 :=
    (PlanarLine.eq_through_of_mem h01 (by simp) (by simp)).symm
  constructor
  · intro hp
    have hx : IsCompassPoint (planarPt x 0) := by
      by_cases hy0 : y = 0
      · subst hy0; exact hp
      · have hp0 : planarPt x y ≠ planarPt 0 0 := by simp [hy0]
        have hp1 : planarPt x y ≠ planarPt 1 0 := by simp [hy0]
        have hc_ne : PlanarCircle.through hp0 ≠ PlanarCircle.through hp1 := fun hc ↦ by
          have := congrArg PlanarCircle.center hc; simp at this
        have hpy : IsCompassPoint (planarPt x (-y)) :=
          IsCompassPoint.circle_inter IsCompassPoint.origin hp IsCompassPoint.unitX hp
            hp0 hp1 hc_ne (by simp) (by simp)
        have hpp' : planarPt x y ≠ planarPt x (-y) := fun h ↦
          hy0 (by have := (planarPt_ext_iff.mp h).2; linarith)
        have hLx : PlanarLine.through hpp' = vertLine x :=
          (PlanarLine.eq_through_of_mem hpp' (by simp) (by simp)).symm
        have huniq : ∃! s, s ∈ PlanarLine.through hpp' ∧ s ∈ PlanarLine.through h10 := by
          rw [hLx, hhoriz0, vertLine_eq_ofNormal, horizLine_eq_ofNormal,
            PlanarLine.existsUnique_mem_ofNormal_iff]; simp
        exact IsCompassPoint.line_inter hp hpy IsCompassPoint.origin IsCompassPoint.unitX
          hpp' h10 huniq (by rw [hLx]; simp) (by rw [hhoriz0]; simp)
    have hy : IsCompassPoint (planarPt 0 y) := by
      by_cases hx0 : x = 0
      · subst hx0; exact hp
      · have hp0 : planarPt x y ≠ planarPt 0 0 := by simp [hx0]
        have hp1 : planarPt x y ≠ planarPt 0 1 := by simp [hx0]
        have hc_ne : PlanarCircle.through hp0 ≠ PlanarCircle.through hp1 := fun hc ↦ by
          have := congrArg PlanarCircle.center hc; simp at this
        have hpx : IsCompassPoint (planarPt (-x) y) :=
          IsCompassPoint.circle_inter IsCompassPoint.origin hp isCompassPoint_unitY hp
            hp0 hp1 hc_ne (by simp) (by simp)
        have hpp' : planarPt x y ≠ planarPt (-x) y := fun h ↦
          hx0 (by have := (planarPt_ext_iff.mp h).1; linarith)
        have hLy : PlanarLine.through hpp' = horizLine y :=
          (PlanarLine.eq_through_of_mem hpp' (by simp) (by simp)).symm
        have huniq : ∃! s, s ∈ PlanarLine.through hpp' ∧ s ∈ PlanarLine.through h01 := by
          rw [hLy, hvert0, horizLine_eq_ofNormal, vertLine_eq_ofNormal,
            PlanarLine.existsUnique_mem_ofNormal_iff]; simp
        exact IsCompassPoint.line_inter hp hpx IsCompassPoint.origin isCompassPoint_unitY
          hpp' h01 huniq (by rw [hLy]; simp) (by rw [hvert0]; simp)
    exact ⟨hx, isCompassPoint_zero_iff.mp hy⟩
  · rintro ⟨hx, hy⟩
    have hy' : IsCompassPoint (planarPt 0 y) := isCompassPoint_zero_iff.mpr hy
    by_cases hx0 : x = 0
    · subst hx0; exact hy'
    · by_cases hy0 : y = 0
      · subst hy0; exact hx
      · have hx_ne : planarPt 0 0 ≠ planarPt x 0 := by simp [Ne.symm hx0]
        have hy_ne : planarPt 0 0 ≠ planarPt 0 y := by simp [Ne.symm hy0]
        have h2x : IsCompassPoint (planarPt (2 * x) 0) := by
          simpa using isCompassPoint_pointReflect IsCompassPoint.origin hx hx_ne
        have h2y : IsCompassPoint (planarPt 0 (2 * y)) := by
          simpa using isCompassPoint_pointReflect IsCompassPoint.origin hy' hy_ne
        have h2x_ne : planarPt 0 0 ≠ planarPt (2 * x) 0 := fun h ↦
          hx0 (by have := (planarPt_ext_iff.mp h).1; linarith)
        have h2y_ne : planarPt 0 0 ≠ planarPt 0 (2 * y) := fun h ↦
          hy0 (by have := (planarPt_ext_iff.mp h).2; linarith)
        obtain ⟨s₁, s₂, hs, hs₁, hs₂, hbx⟩ :=
          exists_compass_perpBisector IsCompassPoint.origin h2x h2x_ne
        obtain ⟨t₁, t₂, ht, ht₁, ht₂, hby⟩ :=
          exists_compass_perpBisector IsCompassPoint.origin h2y h2y_ne
        have hbx_eq : PlanarLine.perpBisector h2x_ne = vertLine x := by
          ext r
          rw [PlanarLine.mem_perpBisector_iff, mem_vertLine, ← sq_eq_sq₀ dist_nonneg dist_nonneg,
            dist_sq_eq_coord_sq_add, dist_sq_eq_coord_sq_add]
          simp only [planarPt_apply_zero, planarPt_apply_one]
          refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]; ring⟩
          have hmul : 4 * x * (r 0 - x) = 0 := by linarith
          have h4x : 4 * x ≠ 0 := mul_ne_zero (by norm_num) hx0
          linarith [(mul_eq_zero.mp hmul).resolve_left h4x]
        have hby_eq : PlanarLine.perpBisector h2y_ne = horizLine y := by
          ext r
          rw [PlanarLine.mem_perpBisector_iff, mem_horizLine, ← sq_eq_sq₀ dist_nonneg dist_nonneg,
            dist_sq_eq_coord_sq_add, dist_sq_eq_coord_sq_add]
          simp only [planarPt_apply_zero, planarPt_apply_one]
          refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]; ring⟩
          have hmul : 4 * y * (r 1 - y) = 0 := by linarith
          have h4y : 4 * y ≠ 0 := mul_ne_zero (by norm_num) hy0
          linarith [(mul_eq_zero.mp hmul).resolve_left h4y]
        have huniq : ∃! s, s ∈ PlanarLine.through hs ∧ s ∈ PlanarLine.through ht := by
          rw [hbx, hbx_eq, hby, hby_eq, vertLine_eq_ofNormal, horizLine_eq_ofNormal,
            PlanarLine.existsUnique_mem_ofNormal_iff]; simp
        exact IsCompassPoint.line_inter hs₁ hs₂ ht₁ ht₂ hs ht huniq
          (by rw [hbx, hbx_eq]; simp) (by rw [hby, hby_eq]; simp)

end

end PaperLib.EuclideanGeometry

namespace PaperLib.Real

open PaperLib.EuclideanGeometry

theorem IsCompassConstructible.zero : IsCompassConstructible 0 :=
  (isCompassConstructible_def 0).mpr IsCompassPoint.origin

theorem IsCompassConstructible.one : IsCompassConstructible 1 :=
  (isCompassConstructible_def 1).mpr IsCompassPoint.unitX

theorem IsCompassConstructible.neg {x : ℝ} (hx : IsCompassConstructible x) :
    IsCompassConstructible (-x) := by
  rw [isCompassConstructible_def] at hx ⊢
  by_cases hx0 : x = 0
  · subst hx0; simpa using hx
  · have hne : planarPt x 0 ≠ planarPt 0 0 := by simp [hx0]
    simpa using EuclideanGeometry.isCompassPoint_pointReflect hx IsCompassPoint.origin hne

theorem IsCompassConstructible.add {x y : ℝ} (hx : IsCompassConstructible x)
    (hy : IsCompassConstructible y) : IsCompassConstructible (x + y) := by
  rw [isCompassConstructible_def] at hx hy ⊢
  by_cases hxy : x = y
  · subst hxy
    by_cases hx0 : x = 0
    · subst hx0; simpa using IsCompassPoint.origin
    · have hne : planarPt 0 0 ≠ planarPt x 0 := by simp [Ne.symm hx0]
      have h := EuclideanGeometry.isCompassPoint_pointReflect IsCompassPoint.origin hx hne
      rwa [show (2 : ℝ) • planarPt x 0 - planarPt 0 0 = planarPt (x + x) 0 by
        ext i; fin_cases i <;> [(simp; ring); simp]] at h
  · have hne : planarPt x 0 ≠ planarPt y 0 := by simp [hxy]
    have hm := EuclideanGeometry.isCompassPoint_midpoint hx hy hne
    rw [midpoint_planarPt, zero_add, zero_div] at hm
    by_cases hsum : (x + y) / 2 = 0
    · rw [show x + y = 0 by linarith]; exact IsCompassPoint.origin
    · have hm_ne : planarPt 0 0 ≠ planarPt ((x + y) / 2) 0 := by simp [Ne.symm hsum]
      have h := EuclideanGeometry.isCompassPoint_pointReflect IsCompassPoint.origin hm hm_ne
      rwa [show (2 : ℝ) • planarPt ((x + y) / 2) 0 - planarPt 0 0 = planarPt (x + y) 0 by
        ext i; fin_cases i <;> [(simp; ring); simp]] at h

theorem IsCompassConstructible.sub {x y : ℝ} (hx : IsCompassConstructible x)
    (hy : IsCompassConstructible y) : IsCompassConstructible (x - y) := by
  rw [sub_eq_add_neg]; exact hx.add hy.neg

theorem IsCompassConstructible.mul {x y : ℝ} (hx : IsCompassConstructible x)
    (hy : IsCompassConstructible y) : IsCompassConstructible (x * y) := by
  have hp : IsCompassPoint (planarPt 1 x) :=
    isCompassPoint_planarPt_iff.mpr ⟨IsCompassConstructible.one, hx⟩
  have hq₀ : IsCompassPoint (planarPt y 0) := (isCompassConstructible_def y).mp hy
  have hq₁ : IsCompassPoint (planarPt y 1) :=
    isCompassPoint_planarPt_iff.mpr ⟨hy, IsCompassConstructible.one⟩
  have hp_ne : planarPt 0 0 ≠ planarPt 1 x := by simp
  have hq_ne : planarPt y 0 ≠ planarPt y 1 := by simp
  have hL₂ : PlanarLine.through hq_ne = vertLine y :=
    (PlanarLine.eq_through_of_mem hq_ne (by simp) (by simp)).symm
  have huniq : ∃! s, s ∈ PlanarLine.through hp_ne ∧ s ∈ PlanarLine.through hq_ne := by
    rw [PlanarLine.through_eq_ofNormal, hL₂, vertLine_eq_ofNormal,
      PlanarLine.existsUnique_mem_ofNormal_iff]; simp [planarDet_def]
  have hr₁ : planarPt y (x * y) ∈ PlanarLine.through hp_ne :=
    (PlanarLine.mem_through_iff hp_ne).mpr ⟨y, by ext i; fin_cases i <;> simp [mul_comm]⟩
  exact (isCompassPoint_planarPt_iff.mp
    (IsCompassPoint.line_inter IsCompassPoint.origin hp hq₀ hq₁ hp_ne hq_ne huniq hr₁
      (by rw [hL₂]; simp))).2

theorem IsCompassConstructible.inv {x : ℝ} (hx : IsCompassConstructible x) :
    IsCompassConstructible x⁻¹ := by
  by_cases hx0 : x = 0
  · subst hx0; rw [inv_zero]; exact IsCompassConstructible.zero
  · have hp : IsCompassPoint (planarPt x 1) :=
      isCompassPoint_planarPt_iff.mpr ⟨hx, IsCompassConstructible.one⟩
    have hq₁ : IsCompassPoint (planarPt 1 1) :=
      isCompassPoint_planarPt_iff.mpr ⟨IsCompassConstructible.one, IsCompassConstructible.one⟩
    have hp_ne : planarPt 0 0 ≠ planarPt x 1 := by simp
    have hq_ne : planarPt 1 0 ≠ planarPt 1 1 := by simp
    have hL₂ : PlanarLine.through hq_ne = vertLine 1 :=
      (PlanarLine.eq_through_of_mem hq_ne (by simp) (by simp)).symm
    have huniq : ∃! s, s ∈ PlanarLine.through hp_ne ∧ s ∈ PlanarLine.through hq_ne := by
      rw [PlanarLine.through_eq_ofNormal, hL₂, vertLine_eq_ofNormal,
        PlanarLine.existsUnique_mem_ofNormal_iff]; simp [planarDet_def, hx0]
    have hr₁ : planarPt 1 x⁻¹ ∈ PlanarLine.through hp_ne :=
      (PlanarLine.mem_through_iff hp_ne).mpr
        ⟨x⁻¹, by ext i; fin_cases i <;> simp [inv_mul_cancel₀ hx0]⟩
    exact (isCompassPoint_planarPt_iff.mp
      (IsCompassPoint.line_inter IsCompassPoint.origin hp IsCompassPoint.unitX hq₁
        hp_ne hq_ne huniq hr₁ (by rw [hL₂]; simp))).2

/-- The subfield of `ℝ` consisting of straightedge-and-compass constructible real numbers. -/
@[expose] noncomputable def compassSubfield : Subfield ℝ where
  carrier := {x | IsCompassConstructible x}
  zero_mem' := IsCompassConstructible.zero
  one_mem' := IsCompassConstructible.one
  add_mem' hx hy := hx.add hy
  neg_mem' hx := hx.neg
  mul_mem' hx hy := hx.mul hy
  inv_mem' _ hx := hx.inv

@[simp, grind =]
theorem mem_compassSubfield {x : ℝ} : x ∈ compassSubfield ↔ IsCompassConstructible x := Iff.rfl

/-- Every rational number is straightedge-and-compass constructible. -/
theorem ratCast_mem_compassSubfield (q : ℚ) : (q : ℝ) ∈ compassSubfield := by simp

/-- Every rational number satisfies `PaperLib.Real.IsCompassConstructible`. -/
theorem IsCompassConstructible.ratCast (q : ℚ) : IsCompassConstructible (q : ℝ) :=
  ratCast_mem_compassSubfield q

/-- Nonnegative compass-constructible real numbers are closed under `Real.sqrt`. -/
theorem IsCompassConstructible.sqrt {x : ℝ} (hx0 : 0 ≤ x) (hx : IsCompassConstructible x) :
    IsCompassConstructible √x := by
  rcases eq_or_lt_of_le hx0 with rfl | hpos
  · rw [Real.sqrt_zero]; exact IsCompassConstructible.zero
  · have hc_mem : (x - 1) / 2 ∈ compassSubfield :=
      compassSubfield.div_mem (compassSubfield.sub_mem hx compassSubfield.one_mem)
        (ratCast_mem_compassSubfield 2)
    have hc : IsCompassPoint (planarPt ((x - 1) / 2) 0) :=
      (isCompassConstructible_def _).mp hc_mem
    have hq : IsCompassPoint (planarPt x 0) := (isCompassConstructible_def x).mp hx
    have hqc : planarPt x 0 ≠ planarPt ((x - 1) / 2) 0 := fun h ↦ by
      have := (planarPt_ext_iff.mp h).1; linarith
    have h01 : planarPt 0 0 ≠ planarPt 0 1 := by simp
    have hvert : PlanarLine.through h01 = vertLine 0 :=
      (PlanarLine.eq_through_of_mem h01 (by simp) (by simp)).symm
    have hmC : planarPt 0 √x ∈ PlanarCircle.through hqc := by
      rw [PlanarCircle.mem_through_iff, ← sq_eq_sq₀ dist_nonneg dist_nonneg,
        dist_sq_planarPt, dist_sq_planarPt]
      nlinarith [Real.sq_sqrt hx0]
    exact (isCompassPoint_planarPt_iff.mp
      (IsCompassPoint.line_circle_inter IsCompassPoint.origin EuclideanGeometry.isCompassPoint_unitY
        hc hq h01 hqc (by rw [hvert]; simp) hmC)).2

/-- `PaperLib.Real.compassSubfield` is closed under `Real.sqrt` on nonnegative elements. -/
theorem sqrt_mem_compassSubfield {x : ℝ} (hx0 : 0 ≤ x) (hx : x ∈ compassSubfield) :
    √x ∈ compassSubfield := hx.sqrt hx0

end PaperLib.Real

/-! ### 2. Origami coordinate characterization, subfield, and square-root closure -/

namespace PaperLib.EuclideanGeometry

noncomputable section

/-- The horizontal line `y = 0` is origami-constructible. -/
theorem horizLine_zero_isOrigamiLine : (horizLine 0).IsOrigamiLine := by
  have hne : planarPt 0 0 ≠ planarPt 1 0 := by simp
  have heq : PlanarLine.through hne = horizLine 0 :=
    (PlanarLine.eq_through_of_mem hne (by simp) (by simp)).symm
  exact heq ▸ PlanarLine.IsOrigamiLine.o1 IsOrigamiPoint.origin IsOrigamiPoint.unitX hne

private theorem vertLine_isOrigamiLine_of_point {p : EuclideanSpace ℝ (Fin 2)}
    (hp : IsOrigamiPoint p) : (vertLine (p 0)).IsOrigamiLine :=
  PlanarLine.IsOrigamiLine.o4 hp horizLine_zero_isOrigamiLine (by simp)
    (horizLine_ne_vertLine 0 (p 0)).symm (vertLine_reflect_image_horizLine (p 0) 0)

private theorem vertLine_zero_isOrigamiLine : (vertLine 0).IsOrigamiLine := by
  simpa only [planarPt_apply_zero] using vertLine_isOrigamiLine_of_point IsOrigamiPoint.origin

private theorem vertLine_one_isOrigamiLine : (vertLine 1).IsOrigamiLine := by
  simpa only [planarPt_apply_zero] using vertLine_isOrigamiLine_of_point IsOrigamiPoint.unitX

private theorem horizLine_isOrigamiLine_of_point {p : EuclideanSpace ℝ (Fin 2)}
    (hp : IsOrigamiPoint p) : (horizLine (p 1)).IsOrigamiLine :=
  PlanarLine.IsOrigamiLine.o4 hp vertLine_zero_isOrigamiLine (by simp)
    (horizLine_ne_vertLine (p 1) 0) (horizLine_reflect_image_vertLine (p 1) 0)

private def diagPlusLine : PlanarLine :=
  PlanarLine.ofNormal (planarPt 1 (-1)) (planarPt_one_ne_zero (-1)) 0

private def diagMinusLine : PlanarLine :=
  PlanarLine.ofNormal (planarPt 1 1) (planarPt_one_ne_zero 1) 0

private theorem diagPlusLine_isOrigamiLine : diagPlusLine.IsOrigamiLine := by
  refine PlanarLine.IsOrigamiLine.o3 horizLine_zero_isOrigamiLine vertLine_zero_isOrigamiLine
    (horizLine_ne_vertLine 0 0) (PlanarLine.reflect_image_eq_iff.mpr fun p ↦ ?_)
  rw [mem_vertLine, mem_horizLine, diagPlusLine, PlanarLine.reflect_ofNormal_apply,
    norm_sq_planarPt, inner_eq_coord_mul_add]
  simp only [planarPt_apply_zero, planarPt_apply_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  constructor <;> intro h <;> linarith

private theorem diagMinusLine_isOrigamiLine : diagMinusLine.IsOrigamiLine := by
  refine PlanarLine.IsOrigamiLine.o3 horizLine_zero_isOrigamiLine vertLine_zero_isOrigamiLine
    (horizLine_ne_vertLine 0 0) (PlanarLine.reflect_image_eq_iff.mpr fun p ↦ ?_)
  rw [mem_vertLine, mem_horizLine, diagMinusLine, PlanarLine.reflect_ofNormal_apply,
    norm_sq_planarPt, inner_eq_coord_mul_add]
  simp only [planarPt_apply_zero, planarPt_apply_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  constructor <;> intro h <;> linarith

private theorem isOrigamiPoint_one_one : IsOrigamiPoint (planarPt 1 1) := by
  have huniq : ∃! q, q ∈ diagPlusLine ∧ q ∈ vertLine 1 := by
    rw [diagPlusLine, vertLine_eq_ofNormal, PlanarLine.existsUnique_mem_ofNormal_iff]; simp
  exact IsOrigamiPoint.inter diagPlusLine_isOrigamiLine vertLine_one_isOrigamiLine huniq
    (by simp [diagPlusLine]) (by simp)

/-- The horizontal line `y = 1` is origami-constructible. -/
theorem horizLine_one_isOrigamiLine : (horizLine 1).IsOrigamiLine := by
  simpa only [planarPt_apply_one] using horizLine_isOrigamiLine_of_point isOrigamiPoint_one_one

/-- The point `(0, 1)` is origami-constructible. -/
theorem isOrigamiPoint_unitY : IsOrigamiPoint (planarPt 0 1) := by
  have huniq : ∃! q, q ∈ vertLine 0 ∧ q ∈ horizLine 1 := by
    rw [vertLine_eq_ofNormal, horizLine_eq_ofNormal, PlanarLine.existsUnique_mem_ofNormal_iff]; simp
  exact IsOrigamiPoint.inter vertLine_zero_isOrigamiLine horizLine_one_isOrigamiLine huniq
    (by simp) (by simp)

private theorem existsUnique_vertLine_horizLine (x y : ℝ) :
    ∃! q, q ∈ vertLine x ∧ q ∈ horizLine y := by
  rw [vertLine_eq_ofNormal, horizLine_eq_ofNormal, PlanarLine.existsUnique_mem_ofNormal_iff]; simp

/-- A planar point `(x, y)` is origami-constructible if and only if both coordinates `x` and `y`
are origami-constructible real numbers. -/
theorem isOrigamiPoint_planarPt_iff {x y : ℝ} :
    IsOrigamiPoint (planarPt x y) ↔
      Real.IsOrigamiConstructible x ∧ Real.IsOrigamiConstructible y := by
  rw [Real.isOrigamiConstructible_def, Real.isOrigamiConstructible_def]
  constructor
  · intro hp
    have hvx : (vertLine x).IsOrigamiLine := by
      simpa only [planarPt_apply_zero] using vertLine_isOrigamiLine_of_point hp
    have hhy : (horizLine y).IsOrigamiLine := by
      simpa only [planarPt_apply_one] using horizLine_isOrigamiLine_of_point hp
    have hx : IsOrigamiPoint (planarPt x 0) :=
      IsOrigamiPoint.inter hvx horizLine_zero_isOrigamiLine (existsUnique_vertLine_horizLine x 0)
        (by simp) (by simp)
    have huniq_yy : ∃! q, q ∈ horizLine y ∧ q ∈ diagPlusLine := by
      rw [horizLine_eq_ofNormal, diagPlusLine, PlanarLine.existsUnique_mem_ofNormal_iff]; simp
    have hyy : IsOrigamiPoint (planarPt y y) :=
      IsOrigamiPoint.inter hhy diagPlusLine_isOrigamiLine huniq_yy
        (by simp) (by simp [diagPlusLine])
    have hvy : (vertLine y).IsOrigamiLine := by
      simpa only [planarPt_apply_zero] using vertLine_isOrigamiLine_of_point hyy
    exact ⟨hx, IsOrigamiPoint.inter hvy horizLine_zero_isOrigamiLine
      (existsUnique_vertLine_horizLine y 0) (by simp) (by simp)⟩
  · rintro ⟨hx, hy⟩
    have hvx : (vertLine x).IsOrigamiLine := by
      simpa only [planarPt_apply_zero] using vertLine_isOrigamiLine_of_point hx
    have hvy : (vertLine y).IsOrigamiLine := by
      simpa only [planarPt_apply_zero] using vertLine_isOrigamiLine_of_point hy
    have huniq_yy : ∃! q, q ∈ vertLine y ∧ q ∈ diagPlusLine := by
      rw [vertLine_eq_ofNormal, diagPlusLine, PlanarLine.existsUnique_mem_ofNormal_iff]; simp
    have hyy : IsOrigamiPoint (planarPt y y) :=
      IsOrigamiPoint.inter hvy diagPlusLine_isOrigamiLine huniq_yy
        (by simp) (by simp [diagPlusLine])
    have hhy : (horizLine y).IsOrigamiLine := by
      simpa only [planarPt_apply_one] using horizLine_isOrigamiLine_of_point hyy
    exact IsOrigamiPoint.inter hvx hhy (existsUnique_vertLine_horizLine x y) (by simp) (by simp)

/-- For every origami-constructible `y`, `horizLine y` is an origami line. -/
theorem horizLine_isOrigamiLine {y : ℝ} (hy : Real.IsOrigamiConstructible y) :
    (horizLine y).IsOrigamiLine := by
  simpa only [planarPt_apply_one] using horizLine_isOrigamiLine_of_point
    (isOrigamiPoint_planarPt_iff.mpr ⟨(Real.isOrigamiConstructible_def 0).mpr .origin, hy⟩)

/-- For every origami-constructible `x`, `vertLine x` is an origami line. -/
theorem vertLine_isOrigamiLine {x : ℝ} (hx : Real.IsOrigamiConstructible x) :
    (vertLine x).IsOrigamiLine := by
  simpa only [planarPt_apply_zero] using
    vertLine_isOrigamiLine_of_point ((Real.isOrigamiConstructible_def x).mp hx)

end

end PaperLib.EuclideanGeometry

namespace PaperLib.Real

open PaperLib.EuclideanGeometry

theorem IsOrigamiConstructible.zero : IsOrigamiConstructible 0 :=
  (isOrigamiConstructible_def 0).mpr IsOrigamiPoint.origin

theorem IsOrigamiConstructible.one : IsOrigamiConstructible 1 :=
  (isOrigamiConstructible_def 1).mpr IsOrigamiPoint.unitX

theorem IsOrigamiConstructible.neg {x : ℝ} (hx : IsOrigamiConstructible x) :
    IsOrigamiConstructible (-x) := by
  have huniq : ∃! q, q ∈ horizLine x ∧ q ∈ EuclideanGeometry.diagMinusLine := by
    rw [horizLine_eq_ofNormal, EuclideanGeometry.diagMinusLine,
      PlanarLine.existsUnique_mem_ofNormal_iff]; simp
  have hpt : IsOrigamiPoint (planarPt (-x) x) :=
    IsOrigamiPoint.inter (horizLine_isOrigamiLine hx) EuclideanGeometry.diagMinusLine_isOrigamiLine
      huniq (by simp) (by simp [EuclideanGeometry.diagMinusLine])
  exact (isOrigamiPoint_planarPt_iff.mp hpt).1

theorem IsOrigamiConstructible.add {x y : ℝ} (hx : IsOrigamiConstructible x)
    (hy : IsOrigamiConstructible y) : IsOrigamiConstructible (x + y) := by
  have hp : IsOrigamiPoint (planarPt x y) := isOrigamiPoint_planarPt_iff.mpr ⟨hx, hy⟩
  let L : PlanarLine := PlanarLine.ofNormal (planarPt 1 1) (planarPt_one_ne_zero 1) (x + y)
  have hL_ne : L ≠ EuclideanGeometry.diagPlusLine := fun heq ↦ by
    obtain ⟨r, _, hru, _⟩ := PlanarLine.ofNormal_eq_ofNormal_iff.mp heq
    have h0 := congrArg (· 0) hru; have h1 := congrArg (· 1) hru
    simp only [planarPt_apply_zero, planarPt_apply_one, PiLp.smul_apply, smul_eq_mul] at h0 h1
    linarith
  have hrefl_diag : L.reflect '' (EuclideanGeometry.diagPlusLine : Set _) =
      (EuclideanGeometry.diagPlusLine : Set _) := by
    rw [PlanarLine.reflect_image_eq_iff]; intro p
    rw [EuclideanGeometry.diagPlusLine, PlanarLine.mem_ofNormal, PlanarLine.mem_ofNormal,
      PlanarLine.reflect_ofNormal_apply, norm_sq_planarPt, inner_eq_coord_mul_add,
      inner_eq_coord_mul_add, inner_eq_coord_mul_add]
    simp only [planarPt_apply_zero, planarPt_apply_one, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul]
    constructor <;> intro h <;> linarith
  have hL : L.IsOrigamiLine := PlanarLine.IsOrigamiLine.o4 hp
    EuclideanGeometry.diagPlusLine_isOrigamiLine (by simp [L]) hL_ne hrefl_diag
  have huniq : ∃! q, q ∈ L ∧ q ∈ horizLine 0 := by
    rw [horizLine_eq_ofNormal, PlanarLine.existsUnique_mem_ofNormal_iff]; simp
  exact (isOrigamiConstructible_def _).mpr
    (IsOrigamiPoint.inter hL EuclideanGeometry.horizLine_zero_isOrigamiLine huniq
      (by simp [L]) (by simp))

theorem IsOrigamiConstructible.sub {x y : ℝ} (hx : IsOrigamiConstructible x)
    (hy : IsOrigamiConstructible y) : IsOrigamiConstructible (x - y) := by
  rw [sub_eq_add_neg]; exact hx.add hy.neg

theorem IsOrigamiConstructible.mul {x y : ℝ} (hx : IsOrigamiConstructible x)
    (hy : IsOrigamiConstructible y) : IsOrigamiConstructible (x * y) := by
  have hp : IsOrigamiPoint (planarPt 1 x) :=
    isOrigamiPoint_planarPt_iff.mpr ⟨IsOrigamiConstructible.one, hx⟩
  have hp_ne : planarPt 0 0 ≠ planarPt 1 x := by simp
  have huniq : ∃! q, q ∈ PlanarLine.through hp_ne ∧ q ∈ vertLine y := by
    rw [PlanarLine.through_eq_ofNormal, vertLine_eq_ofNormal,
      PlanarLine.existsUnique_mem_ofNormal_iff]; simp [planarDet_def]
  have hr₁ : planarPt y (x * y) ∈ PlanarLine.through hp_ne :=
    (PlanarLine.mem_through_iff hp_ne).mpr ⟨y, by ext i; fin_cases i <;> simp [mul_comm]⟩
  exact (isOrigamiPoint_planarPt_iff.mp
    (IsOrigamiPoint.inter (PlanarLine.IsOrigamiLine.o1 IsOrigamiPoint.origin hp hp_ne)
      (vertLine_isOrigamiLine hy) huniq hr₁ (by simp))).2

theorem IsOrigamiConstructible.inv {x : ℝ} (hx : IsOrigamiConstructible x) :
    IsOrigamiConstructible x⁻¹ := by
  by_cases hx0 : x = 0
  · subst hx0; rw [inv_zero]; exact IsOrigamiConstructible.zero
  · have hp : IsOrigamiPoint (planarPt x 1) :=
      isOrigamiPoint_planarPt_iff.mpr ⟨hx, IsOrigamiConstructible.one⟩
    have hp_ne : planarPt 0 0 ≠ planarPt x 1 := by simp
    have huniq : ∃! q, q ∈ PlanarLine.through hp_ne ∧ q ∈ vertLine 1 := by
      rw [PlanarLine.through_eq_ofNormal, vertLine_eq_ofNormal,
        PlanarLine.existsUnique_mem_ofNormal_iff]; simp [planarDet_def, hx0]
    have hr₁ : planarPt 1 x⁻¹ ∈ PlanarLine.through hp_ne :=
      (PlanarLine.mem_through_iff hp_ne).mpr
        ⟨x⁻¹, by ext i; fin_cases i <;> simp [inv_mul_cancel₀ hx0]⟩
    exact (isOrigamiPoint_planarPt_iff.mp
      (IsOrigamiPoint.inter (PlanarLine.IsOrigamiLine.o1 IsOrigamiPoint.origin hp hp_ne)
        EuclideanGeometry.vertLine_one_isOrigamiLine huniq hr₁ (by simp))).2

/-- The subfield of `ℝ` consisting of Huzita–Justin–Hatori origami-constructible real numbers. -/
@[expose] noncomputable def origamiSubfield : Subfield ℝ where
  carrier := {x | IsOrigamiConstructible x}
  zero_mem' := IsOrigamiConstructible.zero
  one_mem' := IsOrigamiConstructible.one
  add_mem' hx hy := hx.add hy
  neg_mem' hx := hx.neg
  mul_mem' hx hy := hx.mul hy
  inv_mem' _ hx := hx.inv

@[simp, grind =]
theorem mem_origamiSubfield {x : ℝ} : x ∈ origamiSubfield ↔ IsOrigamiConstructible x := Iff.rfl

/-- Every rational number is origami-constructible. -/
theorem ratCast_mem_origamiSubfield (q : ℚ) : (q : ℝ) ∈ origamiSubfield := by simp

/-- Every rational number satisfies `PaperLib.Real.IsOrigamiConstructible`. -/
theorem IsOrigamiConstructible.ratCast (q : ℚ) : IsOrigamiConstructible (q : ℝ) :=
  ratCast_mem_origamiSubfield q

/-- Nonnegative origami-constructible real numbers are closed under `Real.sqrt` (via O5). -/
theorem IsOrigamiConstructible.sqrt {x : ℝ} (hx0 : 0 ≤ x) (hx : IsOrigamiConstructible x) :
    IsOrigamiConstructible √x := by
  rcases eq_or_lt_of_le hx0 with rfl | hpos
  · rw [Real.sqrt_zero]; exact IsOrigamiConstructible.zero
  · have hsq : (√x) ^ 2 = x := Real.sq_sqrt hx0
    have hspos : 0 < √x := Real.sqrt_pos.mpr hpos
    let p₁ := planarPt x 0; let p₂ := planarPt ((x - 1) / 2) 0; let q := planarPt 0 √x
    have hp₁ : IsOrigamiPoint p₁ := (isOrigamiConstructible_def x).mp hx
    have hp₂ : IsOrigamiPoint p₂ := (isOrigamiConstructible_def _).mp
      (origamiSubfield.div_mem (origamiSubfield.sub_mem hx origamiSubfield.one_mem)
        (ratCast_mem_origamiSubfield 2))
    have hp₁₂ : p₁ ≠ p₂ := fun h ↦ by have := (planarPt_ext_iff.mp h).1; linarith
    have hp₁q : p₁ ≠ q := fun h ↦ by have := (planarPt_ext_iff.mp h).2; linarith
    have hp₂_mem_L : p₂ ∈ PlanarLine.perpBisector hp₁q := by
      rw [PlanarLine.mem_perpBisector_iff, ← sq_eq_sq₀ dist_nonneg dist_nonneg,
        dist_sq_planarPt, dist_sq_planarPt]; nlinarith
    have hrefl : (PlanarLine.perpBisector hp₁q).reflect p₁ ∈ vertLine 0 := by
      rw [PlanarLine.reflect_perpBisector_left, mem_vertLine]; rfl
    have hL : (PlanarLine.perpBisector hp₁q).IsOrigamiLine := PlanarLine.IsOrigamiLine.o5 hp₁ hp₂
      EuclideanGeometry.vertLine_zero_isOrigamiLine hp₁₂ hp₂_mem_L hrefl
    have hvx1 : (vertLine ((x + 1) / 2)).IsOrigamiLine := vertLine_isOrigamiLine
      (origamiSubfield.div_mem (origamiSubfield.add_mem hx origamiSubfield.one_mem)
        (ratCast_mem_origamiSubfield 2))
    have huniq : ∃! r, r ∈ PlanarLine.perpBisector hp₁q ∧ r ∈ vertLine ((x + 1) / 2) := by
      rw [PlanarLine.perpBisector_eq_ofNormal, vertLine_eq_ofNormal,
        PlanarLine.existsUnique_mem_ofNormal_iff]; simp [p₁, q, planarDet_def, hspos.ne']
    have hrL : planarPt ((x + 1) / 2) √x ∈ PlanarLine.perpBisector hp₁q := by
      rw [PlanarLine.mem_perpBisector_iff, ← sq_eq_sq₀ dist_nonneg dist_nonneg,
        dist_sq_planarPt, dist_sq_planarPt]; nlinarith
    exact (isOrigamiPoint_planarPt_iff.mp
      (IsOrigamiPoint.inter hL hvx1 huniq hrL (by simp))).2

/-- `PaperLib.Real.origamiSubfield` is closed under `Real.sqrt` on nonnegative elements. -/
theorem sqrt_mem_origamiSubfield {x : ℝ} (hx0 : 0 ≤ x) (hx : x ∈ origamiSubfield) :
    √x ∈ origamiSubfield := hx.sqrt hx0

end PaperLib.Real

/-! ### 3. Quadratic circle intersections, compass-in-origami inclusion, and Wantzel's theorem -/

namespace PaperLib.EuclideanGeometry

noncomputable section

private theorem rat_mem_subfield (S : Subfield ℝ) (q : ℚ) : (q : ℝ) ∈ S := by simp

private theorem inner_mem_subfield {S : Subfield ℝ} {p q : EuclideanSpace ℝ (Fin 2)}
    (hp0 : p 0 ∈ S) (hp1 : p 1 ∈ S) (hq0 : q 0 ∈ S) (hq1 : q 1 ∈ S) : inner ℝ p q ∈ S := by
  rw [inner_eq_coord_mul_add]; exact S.add_mem (S.mul_mem hp0 hq0) (S.mul_mem hp1 hq1)

private theorem norm_sq_mem_subfield {S : Subfield ℝ} {p : EuclideanSpace ℝ (Fin 2)}
    (hp0 : p 0 ∈ S) (hp1 : p 1 ∈ S) : ‖p‖ ^ 2 ∈ S := by
  rw [norm_sq_eq_coord_sq_add]; exact S.add_mem (S.pow_mem hp0 2) (S.pow_mem hp1 2)

/-- Cramér's rule preserves membership in any `Subfield ℝ`. -/
theorem cramer_mem_subfield {S : Subfield ℝ} {u₁ u₂ p : EuclideanSpace ℝ (Fin 2)}
    {hu₁ : u₁ ≠ 0} {hu₂ : u₂ ≠ 0} {c₁ c₂ : ℝ}
    (huniq : ∃! q, q ∈ PlanarLine.ofNormal u₁ hu₁ c₁ ∧ q ∈ PlanarLine.ofNormal u₂ hu₂ c₂)
    (hp : p ∈ PlanarLine.ofNormal u₁ hu₁ c₁ ∧ p ∈ PlanarLine.ofNormal u₂ hu₂ c₂)
    (hu₁0 : u₁ 0 ∈ S) (hu₁1 : u₁ 1 ∈ S) (hc₁ : c₁ ∈ S)
    (hu₂0 : u₂ 0 ∈ S) (hu₂1 : u₂ 1 ∈ S) (hc₂ : c₂ ∈ S) : p 0 ∈ S ∧ p 1 ∈ S := by
  have hdet : planarDet u₁ u₂ ≠ 0 := PlanarLine.existsUnique_mem_ofNormal_iff.mp huniq
  have hpeq := (PlanarLine.mem_ofNormal_and_mem_ofNormal_iff_of_planarDet_ne_zero hdet).mp hp
  have hdetS : planarDet u₁ u₂ ∈ S := S.sub_mem (S.mul_mem hu₁0 hu₂1) (S.mul_mem hu₁1 hu₂0)
  rw [hpeq]
  exact ⟨S.div_mem (S.sub_mem (S.mul_mem hc₁ hu₂1) (S.mul_mem hc₂ hu₁1)) hdetS,
    S.div_mem (S.sub_mem (S.mul_mem hu₁0 hc₂) (S.mul_mem hu₂0 hc₁)) hdetS⟩

private theorem coords_of_line_circle_inter {p₁ p₂ c q r : EuclideanSpace ℝ (Fin 2)}
    (hp : p₁ ≠ p₂) (hqc : q ≠ c) (hrL : r ∈ PlanarLine.through hp)
    (hrC : r ∈ PlanarCircle.through hqc) (S : Subfield ℝ)
    (hp₁0 : p₁ 0 ∈ S) (hp₁1 : p₁ 1 ∈ S) (hp₂0 : p₂ 0 ∈ S) (hp₂1 : p₂ 1 ∈ S)
    (hc0 : c 0 ∈ S) (hc1 : c 1 ∈ S) (hq0 : q 0 ∈ S) (hq1 : q 1 ∈ S) :
    ∃ Δ ∈ S, 0 ≤ Δ ∧ ∀ T : Subfield ℝ, S ≤ T → √Δ ∈ T → r 0 ∈ T ∧ r 1 ∈ T := by
  obtain ⟨t, rfl⟩ := (PlanarLine.mem_through_iff hp).mp hrL
  set vx := p₂ 0 - p₁ 0; set vy := p₂ 1 - p₁ 1
  set dx := p₁ 0 - c 0; set dy := p₁ 1 - c 1
  set rx := q 0 - c 0; set ry := q 1 - c 1
  let A : ℝ := vx ^ 2 + vy ^ 2; let B : ℝ := 2 * (dx * vx + dy * vy)
  let C : ℝ := dx ^ 2 + dy ^ 2 - (rx ^ 2 + ry ^ 2)
  have hA_pos : 0 < A := by
    have hne : vx ≠ 0 ∨ vy ≠ 0 := by
      by_contra h0; push Not at h0
      exact hp (planar_ext_iff.mpr ⟨by linarith [h0.1], by linarith [h0.2]⟩)
    rcases hne with h | h <;> positivity
  have hquad : A * t ^ 2 + B * t + C = 0 := by
    rw [PlanarCircle.mem_through_iff, ← sq_eq_sq₀ dist_nonneg dist_nonneg,
      dist_sq_eq_coord_sq_add, dist_sq_eq_coord_sq_add] at hrC
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul] at hrC
    dsimp only [A, B, C, vx, vy, dx, dy, rx, ry]; linarith
  let Δ : ℝ := B ^ 2 - 4 * A * C
  have hsq : (2 * A * t + B) ^ 2 = Δ := by dsimp only [Δ]; linear_combination 4 * A * hquad
  have hvxS : vx ∈ S := S.sub_mem hp₂0 hp₁0; have hvyS : vy ∈ S := S.sub_mem hp₂1 hp₁1
  have hdxS : dx ∈ S := S.sub_mem hp₁0 hc0; have hdyS : dy ∈ S := S.sub_mem hp₁1 hc1
  have hrxS : rx ∈ S := S.sub_mem hq0 hc0; have hryS : ry ∈ S := S.sub_mem hq1 hc1
  have hAS : A ∈ S := S.add_mem (S.pow_mem hvxS 2) (S.pow_mem hvyS 2)
  have hBS : B ∈ S := S.mul_mem (rat_mem_subfield S 2)
    (S.add_mem (S.mul_mem hdxS hvxS) (S.mul_mem hdyS hvyS))
  have hCS : C ∈ S := S.sub_mem (S.add_mem (S.pow_mem hdxS 2) (S.pow_mem hdyS 2))
    (S.add_mem (S.pow_mem hrxS 2) (S.pow_mem hryS 2))
  have hΔS : Δ ∈ S := S.sub_mem (S.pow_mem hBS 2)
    (S.mul_mem (S.mul_mem (rat_mem_subfield S 4) hAS) hCS)
  refine ⟨Δ, hΔS, hsq ▸ sq_nonneg _, fun T hST hsqrt ↦ ?_⟩
  have ht_abs : |2 * A * t + B| = √Δ := by rw [← Real.sqrt_sq_eq_abs, hsq]
  have h2AT : 2 * A ∈ T := T.mul_mem (rat_mem_subfield T 2) (hST hAS)
  have h2A0 : 2 * A ≠ 0 := by positivity
  have htT : t ∈ T := by
    rcases (abs_eq (Real.sqrt_nonneg Δ)).mp ht_abs with h1 | h1
    · rw [show t = (√Δ - B) / (2 * A) by field_simp [h2A0]; linarith]
      exact T.div_mem (T.sub_mem hsqrt (hST hBS)) h2AT
    · rw [show t = (-√Δ - B) / (2 * A) by field_simp [h2A0]; linarith]
      exact T.div_mem (T.sub_mem (T.neg_mem hsqrt) (hST hBS)) h2AT
  exact ⟨by simpa [vx] using T.add_mem (hST hp₁0) (T.mul_mem htT (hST hvxS)),
    by simpa [vy] using T.add_mem (hST hp₁1) (T.mul_mem htT (hST hvyS))⟩

private theorem coords_of_circle_inter {c₁ q₁ c₂ q₂ r : EuclideanSpace ℝ (Fin 2)}
    (h₁ : q₁ ≠ c₁) (h₂ : q₂ ≠ c₂) (hne : PlanarCircle.through h₁ ≠ PlanarCircle.through h₂)
    (hr₁ : r ∈ PlanarCircle.through h₁) (hr₂ : r ∈ PlanarCircle.through h₂) (S : Subfield ℝ)
    (hc₁0 : c₁ 0 ∈ S) (hc₁1 : c₁ 1 ∈ S) (hq₁0 : q₁ 0 ∈ S) (hq₁1 : q₁ 1 ∈ S)
    (hc₂0 : c₂ 0 ∈ S) (hc₂1 : c₂ 1 ∈ S) (hq₂0 : q₂ 0 ∈ S) (hq₂1 : q₂ 1 ∈ S) :
    ∃ Δ ∈ S, 0 ≤ Δ ∧ ∀ T : Subfield ℝ, S ≤ T → √Δ ∈ T → r 0 ∈ T ∧ r 1 ∈ T := by
  have hc_ne : c₁ ≠ c₂ := fun hce ↦ hne <| PlanarCircle.eq_of_center_eq_of_radius_eq hce <| by
    have d₁ : dist r c₁ = dist q₁ c₁ := (PlanarCircle.mem_through_iff h₁).mp hr₁
    have d₂ : dist r c₂ = dist q₂ c₂ := (PlanarCircle.mem_through_iff h₂).mp hr₂
    simp only [PlanarCircle.radius_through]; rw [← d₁, ← d₂, hce]
  let ux := c₂ 0 - c₁ 0; let uy := c₂ 1 - c₁ 1
  let U : ℝ := ux ^ 2 + uy ^ 2
  have hU_pos : 0 < U := by
    have hne' : ux ≠ 0 ∨ uy ≠ 0 := by
      by_contra h0; push Not at h0
      exact hc_ne (planar_ext_iff.mpr ⟨by linarith [h0.1], by linarith [h0.2]⟩)
    rcases hne' with h | h <;> positivity
  have hU0 : U ≠ 0 := hU_pos.ne'
  let R₁ : ℝ := (q₁ 0 - c₁ 0) ^ 2 + (q₁ 1 - c₁ 1) ^ 2
  let R₂ : ℝ := (q₂ 0 - c₂ 0) ^ 2 + (q₂ 1 - c₂ 1) ^ 2
  have hd₁ : (r 0 - c₁ 0) ^ 2 + (r 1 - c₁ 1) ^ 2 = R₁ := by
    have h := (sq_eq_sq₀ dist_nonneg dist_nonneg).mpr ((PlanarCircle.mem_through_iff h₁).mp hr₁)
    rwa [dist_sq_eq_coord_sq_add, dist_sq_eq_coord_sq_add] at h
  have hd₂ : (r 0 - c₂ 0) ^ 2 + (r 1 - c₂ 1) ^ 2 = R₂ := by
    have h := (sq_eq_sq₀ dist_nonneg dist_nonneg).mpr ((PlanarCircle.mem_through_iff h₂).mp hr₂)
    rwa [dist_sq_eq_coord_sq_add, dist_sq_eq_coord_sq_add] at h
  let α : ℝ := (R₁ - R₂ + U) / (2 * U)
  let β : ℝ := (-(r 0 - c₁ 0) * uy + (r 1 - c₁ 1) * ux) / U
  have hU_def : ux ^ 2 + uy ^ 2 = U := rfl
  have hα_dot : (r 0 - c₁ 0) * ux + (r 1 - c₁ 1) * uy = α * U := by
    have hrad : 2 * ((r 0 - c₁ 0) * ux + (r 1 - c₁ 1) * uy) = R₁ - R₂ + U := by
      dsimp only [U, ux, uy]; linarith
    have hα_mul : α * (2 * U) = R₁ - R₂ + U := div_mul_cancel₀ _ (mul_ne_zero two_ne_zero hU0)
    linarith [hrad, hα_mul]
  have hβ_dot : -(r 0 - c₁ 0) * uy + (r 1 - c₁ 1) * ux = β * U := (div_mul_cancel₀ _ hU0).symm
  have hr0_eq : r 0 = c₁ 0 + α * ux - β * uy := by
    apply mul_right_cancel₀ hU0
    linear_combination ux * hα_dot - uy * hβ_dot - (r 0 - c₁ 0) * hU_def
  have hr1_eq : r 1 = c₁ 1 + α * uy + β * ux := by
    apply mul_right_cancel₀ hU0
    linear_combination uy * hα_dot + ux * hβ_dot - (r 1 - c₁ 1) * hU_def
  let Δ : ℝ := R₁ / U - α ^ 2
  have hβ_sq : β ^ 2 = Δ := by
    have hnorm : (α ^ 2 + β ^ 2) * U = R₁ := by
      have h1 : r 0 - c₁ 0 = α * ux - β * uy := by linarith
      have h2 : r 1 - c₁ 1 = α * uy + β * ux := by linarith
      rw [h1, h2] at hd₁
      linear_combination hd₁ + (α ^ 2 + β ^ 2) * hU_def
    have hdiv : R₁ / U * U = R₁ := div_mul_cancel₀ R₁ hU0
    apply mul_right_cancel₀ hU0
    dsimp only [Δ]; linarith
  have huxS : ux ∈ S := S.sub_mem hc₂0 hc₁0; have huyS : uy ∈ S := S.sub_mem hc₂1 hc₁1
  have hUS : U ∈ S := S.add_mem (S.pow_mem huxS 2) (S.pow_mem huyS 2)
  have hR₁S : R₁ ∈ S := S.add_mem (S.pow_mem (S.sub_mem hq₁0 hc₁0) 2)
    (S.pow_mem (S.sub_mem hq₁1 hc₁1) 2)
  have hR₂S : R₂ ∈ S := S.add_mem (S.pow_mem (S.sub_mem hq₂0 hc₂0) 2)
    (S.pow_mem (S.sub_mem hq₂1 hc₂1) 2)
  have hαS : α ∈ S := S.div_mem (S.add_mem (S.sub_mem hR₁S hR₂S) hUS)
    (S.mul_mem (rat_mem_subfield S 2) hUS)
  have hΔS : Δ ∈ S := S.sub_mem (S.div_mem hR₁S hUS) (S.pow_mem hαS 2)
  refine ⟨Δ, hΔS, hβ_sq ▸ sq_nonneg β, fun T hST hsqrt ↦ ?_⟩
  have hβ_abs : |β| = √Δ := by rw [← Real.sqrt_sq_eq_abs, hβ_sq]
  have hβT : β ∈ T := by
    rcases (abs_eq (Real.sqrt_nonneg Δ)).mp hβ_abs with h | h <;>
      [exact h ▸ hsqrt; exact h ▸ T.neg_mem hsqrt]
  exact ⟨hr0_eq ▸ T.sub_mem (T.add_mem (hST hc₁0) (T.mul_mem (hST hαS) (hST huxS)))
      (T.mul_mem hβT (hST huyS)),
    hr1_eq ▸ T.add_mem (T.add_mem (hST hc₁1) (T.mul_mem (hST hαS) (hST huyS)))
      (T.mul_mem hβT (hST huxS))⟩

/-- Every straightedge-and-compass constructible point is origami-constructible. -/
theorem IsCompassPoint.isOrigamiPoint {p : EuclideanSpace ℝ (Fin 2)} (hp : IsCompassPoint p) :
    IsOrigamiPoint p := by
  induction hp with
  | origin => exact IsOrigamiPoint.origin
  | unitX => exact IsOrigamiPoint.unitX
  | line_inter _ _ _ _ hp' hq' huniq hr₁ hr₂ ihp₁ ihp₂ ihq₁ ihq₂ =>
    exact IsOrigamiPoint.inter (PlanarLine.IsOrigamiLine.o1 ihp₁ ihp₂ hp')
      (PlanarLine.IsOrigamiLine.o1 ihq₁ ihq₂ hq') huniq hr₁ hr₂
  | @line_circle_inter p₁ p₂ c q r _ _ _ _ hp' hqc hrL hrC ihp₁ ihp₂ ihc ihq =>
    rw [← planarPt_eta p₁] at ihp₁; obtain ⟨hp₁0, hp₁1⟩ := isOrigamiPoint_planarPt_iff.mp ihp₁
    rw [← planarPt_eta p₂] at ihp₂; obtain ⟨hp₂0, hp₂1⟩ := isOrigamiPoint_planarPt_iff.mp ihp₂
    rw [← planarPt_eta c] at ihc; obtain ⟨hc0, hc1⟩ := isOrigamiPoint_planarPt_iff.mp ihc
    rw [← planarPt_eta q] at ihq; obtain ⟨hq0, hq1⟩ := isOrigamiPoint_planarPt_iff.mp ihq
    obtain ⟨Δ, hΔ, hΔ0, hcoords⟩ := coords_of_line_circle_inter hp' hqc hrL hrC
      Real.origamiSubfield hp₁0 hp₁1 hp₂0 hp₂1 hc0 hc1 hq0 hq1
    obtain ⟨hr0, hr1⟩ := hcoords Real.origamiSubfield le_rfl (Real.sqrt_mem_origamiSubfield hΔ0 hΔ)
    rw [← planarPt_eta r]; exact isOrigamiPoint_planarPt_iff.mpr ⟨hr0, hr1⟩
  | @circle_inter c₁ q₁ c₂ q₂ r _ _ _ _ h₁ h₂ hne hr₁ hr₂ ihc₁ ihq₁ ihc₂ ihq₂ =>
    rw [← planarPt_eta c₁] at ihc₁; obtain ⟨hc₁0, hc₁1⟩ := isOrigamiPoint_planarPt_iff.mp ihc₁
    rw [← planarPt_eta q₁] at ihq₁; obtain ⟨hq₁0, hq₁1⟩ := isOrigamiPoint_planarPt_iff.mp ihq₁
    rw [← planarPt_eta c₂] at ihc₂; obtain ⟨hc₂0, hc₂1⟩ := isOrigamiPoint_planarPt_iff.mp ihc₂
    rw [← planarPt_eta q₂] at ihq₂; obtain ⟨hq₂0, hq₂1⟩ := isOrigamiPoint_planarPt_iff.mp ihq₂
    obtain ⟨Δ, hΔ, hΔ0, hcoords⟩ := coords_of_circle_inter h₁ h₂ hne hr₁ hr₂
      Real.origamiSubfield hc₁0 hc₁1 hq₁0 hq₁1 hc₂0 hc₂1 hq₂0 hq₂1
    obtain ⟨hr0, hr1⟩ := hcoords Real.origamiSubfield le_rfl (Real.sqrt_mem_origamiSubfield hΔ0 hΔ)
    rw [← planarPt_eta r]; exact isOrigamiPoint_planarPt_iff.mpr ⟨hr0, hr1⟩

/-! ### 4. Degree-bounded field towers and Wantzel's theorem -/

/-- Finite-step field tower over `ℚ` inside `ℝ` where each simple extension has a nonzero
annihilating polynomial of degree at most `d`. -/
inductive IsDegBoundTower (d : ℕ) : IntermediateField ℚ ℝ → Prop where
  /-- The base field `ℚ`. -/
  | bot : IsDegBoundTower d ⊥
  /-- Adjoining a root `α ∈ ℝ` of a nonzero polynomial `P ∈ F[X]` of degree at most `d`. -/
  | step {F : IntermediateField ℚ ℝ} (hF : IsDegBoundTower d F) (α : ℝ)
      {P : Polynomial F} (hP0 : P ≠ 0) (hPdeg : P.natDegree ≤ d)
      (hα : Polynomial.aeval α P = 0) :
      IsDegBoundTower d ((IntermediateField.adjoin F ({α} : Set ℝ)).restrictScalars ℚ)

/-- Compositum (`K₁ ⊔ K₂`) of two degree-`d`-bounded towers is a degree-`d`-bounded tower. -/
theorem IsDegBoundTower.sup {d : ℕ} {K₁ K₂ : IntermediateField ℚ ℝ}
    (h₁ : IsDegBoundTower d K₁) (h₂ : IsDegBoundTower d K₂) :
    IsDegBoundTower d (K₁ ⊔ K₂) := by
  induction h₂ with
  | bot => simpa using h₁
  | @step F _ α P hP0 hPdeg hα ih =>
    rw [IntermediateField.restrictScalars_adjoin_eq_sup, ← sup_assoc,
      ← IntermediateField.restrictScalars_adjoin_eq_sup]
    let ι : F →+* ↥(K₁ ⊔ F) := (IntermediateField.inclusion le_sup_right).toRingHom
    let P' : Polynomial ↥(K₁ ⊔ F) := P.map ι
    have hα' : Polynomial.aeval α P' = 0 := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_map]; exact hα
    exact IsDegBoundTower.step ih α (Polynomial.map_ne_zero hP0)
      (Polynomial.natDegree_map_le.trans hPdeg) hα'

/-- Adjoining `√Δ` for `Δ ∈ K` preserves degree-`d`-bounded towers when `2 ≤ d`. -/
theorem IsDegBoundTower.adjoin_sqrt {d : ℕ} (hd : 2 ≤ d) {K : IntermediateField ℚ ℝ}
    (hK : IsDegBoundTower d K) {Δ : ℝ} (hΔ : Δ ∈ K) :
    IsDegBoundTower d ((IntermediateField.adjoin K ({√Δ} : Set ℝ)).restrictScalars ℚ) := by
  by_cases hΔ0 : 0 ≤ Δ
  · let cΔ : K := ⟨Δ, hΔ⟩
    let P : Polynomial K := X ^ 2 - C cΔ
    have hmonic : P.Monic := Polynomial.monic_X_pow_sub_C cΔ (by decide)
    have hdeg : P.natDegree ≤ d :=
      (Polynomial.natDegree_X_pow_sub_C (n := 2) (a := cΔ)).le.trans hd
    exact IsDegBoundTower.step hK (√Δ) hmonic.ne_zero hdeg (by simp [P, cΔ, Real.sq_sqrt hΔ0])
  · rw [Real.sqrt_eq_zero_of_nonpos (le_of_not_ge hΔ0)]
    exact IsDegBoundTower.step hK 0 Polynomial.X_ne_zero
      (Polynomial.natDegree_X_le.trans (by omega)) (by simp)

/-- Step degree and finite-dimensionality lemma for simple field extensions. -/
theorem IsDegBoundTower.finrank_step {F : IntermediateField ℚ ℝ}
    (α : ℝ) {P : Polynomial F} (hP0 : P ≠ 0) (hα : Polynomial.aeval α P = 0) :
    let E := IntermediateField.adjoin F ({α} : Set ℝ)
    FiniteDimensional ℚ F → FiniteDimensional ℚ ↥(E.restrictScalars ℚ) ∧
      Module.finrank ℚ ↥(E.restrictScalars ℚ) = Module.finrank ℚ F * (minpoly F α).natDegree ∧
      0 < (minpoly F α).natDegree ∧ (minpoly F α).natDegree ≤ P.natDegree := by
  intro E hfdF
  have hInt : IsIntegral F α := IsAlgebraic.isIntegral ⟨P, hP0, hα⟩
  have hfdFE : FiniteDimensional F E := IntermediateField.adjoin.finiteDimensional hInt
  let E' := E.restrictScalars ℚ
  let inc : F →+* E' :=
    { toFun := fun x ↦ ⟨x.1, IntermediateField.algebraMap_mem E x⟩
      map_one' := rfl, map_mul' := fun _ _ ↦ rfl, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  let : Algebra F E' := inc.toAlgebra
  have hst : IsScalarTower ℚ F E' := IsScalarTower.of_algebraMap_eq fun q ↦ Subtype.ext rfl
  let e : E ≃ₗ[F] E' :=
    { toFun := fun x ↦ x, invFun := fun x ↦ x, left_inv := fun _ ↦ rfl,
      right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl,
      map_smul' := fun r x ↦ Subtype.ext rfl }
  have hfdFE' : FiniteDimensional F E' := LinearEquiv.finiteDimensional e
  have hfdQ : FiniteDimensional ℚ E' := Module.Finite.trans F E'
  have hpos : 0 < (minpoly F α).natDegree := minpoly.natDegree_pos hInt
  have hle : (minpoly F α).natDegree ≤ P.natDegree :=
    Polynomial.natDegree_le_of_dvd (minpoly.dvd F α hα) hP0
  have hmul : Module.finrank ℚ E' = Module.finrank ℚ F * (minpoly F α).natDegree := by
    rw [← IntermediateField.adjoin.finrank hInt, e.finrank_eq]
    exact (Module.finrank_mul_finrank ℚ F E').symm
  exact ⟨hfdQ, hmul, hpos, hle⟩

/-- Every degree-`2`-bounded tower has degree `2 ^ m` over `ℚ`. -/
theorem IsDegBoundTower.finrank_two_pow {K : IntermediateField ℚ ℝ}
    (hK : IsDegBoundTower 2 K) :
    FiniteDimensional ℚ K ∧ ∃ m : ℕ, Module.finrank ℚ K = 2 ^ m := by
  induction hK with
  | bot => exact ⟨inferInstance, 0, by simp⟩
  | @step F _ α P hP0 hPdeg hα ih =>
    obtain ⟨hfdF, m, hm⟩ := ih
    obtain ⟨hfdQ, hmul, hpos, hle⟩ := finrank_step α hP0 hα hfdF
    have hcases : (minpoly F α).natDegree = 1 ∨ (minpoly F α).natDegree = 2 := by omega
    rcases hcases with h1 | h2
    · exact ⟨hfdQ, m, by rw [hmul, hm, h1, mul_one]⟩
    · exact ⟨hfdQ, m + 1, by rw [hmul, hm, h2, pow_succ]⟩

private theorem IsCompassPoint.exists_degBoundTower_two {p : EuclideanSpace ℝ (Fin 2)}
    (hp : IsCompassPoint p) :
    ∃ K : IntermediateField ℚ ℝ, IsDegBoundTower 2 K ∧ p 0 ∈ K ∧ p 1 ∈ K := by
  induction hp with
  | origin =>
    exact ⟨⊥, .bot, (⊥ : IntermediateField ℚ ℝ).zero_mem, (⊥ : IntermediateField ℚ ℝ).zero_mem⟩
  | unitX =>
    exact ⟨⊥, .bot, (⊥ : IntermediateField ℚ ℝ).one_mem, (⊥ : IntermediateField ℚ ℝ).zero_mem⟩
  | @line_inter p₁ p₂ q₁ q₂ r _ _ _ _ hp' hq' huniq hr₁ hr₂ ihp₁ ihp₂ ihq₁ ihq₂ =>
    obtain ⟨K₁, hK₁, hp₁0, hp₁1⟩ := ihp₁; obtain ⟨K₂, hK₂, hp₂0, hp₂1⟩ := ihp₂
    obtain ⟨K₃, hK₃, hq₁0, hq₁1⟩ := ihq₁; obtain ⟨K₄, hK₄, hq₂0, hq₂1⟩ := ihq₂
    let K := (K₁ ⊔ K₂) ⊔ (K₃ ⊔ K₄)
    have le₁ : K₁ ≤ K := le_sup_left.trans le_sup_left
    have le₂ : K₂ ≤ K := le_sup_right.trans le_sup_left
    have le₃ : K₃ ≤ K := le_sup_left.trans le_sup_right
    have le₄ : K₄ ≤ K := le_sup_right.trans le_sup_right
    rw [PlanarLine.through_eq_ofNormal hp'] at hr₁ huniq
    rw [PlanarLine.through_eq_ofNormal hq'] at hr₂ huniq
    have hu₁0 : (perpVec (p₂ - p₁)) 0 ∈ K.toSubfield := K.neg_mem (K.sub_mem (le₂ hp₂1) (le₁ hp₁1))
    have hu₁1 : (perpVec (p₂ - p₁)) 1 ∈ K.toSubfield := K.sub_mem (le₂ hp₂0) (le₁ hp₁0)
    have hu₂0 : (perpVec (q₂ - q₁)) 0 ∈ K.toSubfield := K.neg_mem (K.sub_mem (le₄ hq₂1) (le₃ hq₁1))
    have hu₂1 : (perpVec (q₂ - q₁)) 1 ∈ K.toSubfield := K.sub_mem (le₄ hq₂0) (le₃ hq₁0)
    exact ⟨K, (hK₁.sup hK₂).sup (hK₃.sup hK₄), cramer_mem_subfield huniq ⟨hr₁, hr₂⟩ hu₁0 hu₁1
      (inner_mem_subfield (le₁ hp₁0) (le₁ hp₁1) hu₁0 hu₁1) hu₂0 hu₂1
      (inner_mem_subfield (le₃ hq₁0) (le₃ hq₁1) hu₂0 hu₂1)⟩
  | line_circle_inter _ _ _ _ hp' hqc hrL hrC ihp₁ ihp₂ ihc ihq =>
    obtain ⟨K₁, hK₁, hp₁0, hp₁1⟩ := ihp₁; obtain ⟨K₂, hK₂, hp₂0, hp₂1⟩ := ihp₂
    obtain ⟨K₃, hK₃, hc0, hc1⟩ := ihc; obtain ⟨K₄, hK₄, hq0, hq1⟩ := ihq
    let K := (K₁ ⊔ K₂) ⊔ (K₃ ⊔ K₄)
    have le₁ : K₁ ≤ K := le_sup_left.trans le_sup_left
    have le₂ : K₂ ≤ K := le_sup_right.trans le_sup_left
    have le₃ : K₃ ≤ K := le_sup_left.trans le_sup_right
    have le₄ : K₄ ≤ K := le_sup_right.trans le_sup_right
    obtain ⟨Δ, hΔ, _, hcoords⟩ := coords_of_line_circle_inter hp' hqc hrL hrC K.toSubfield
      (le₁ hp₁0) (le₁ hp₁1) (le₂ hp₂0) (le₂ hp₂1) (le₃ hc0) (le₃ hc1) (le₄ hq0) (le₄ hq1)
    let K' := (IntermediateField.adjoin K ({√Δ} : Set ℝ)).restrictScalars ℚ
    have hsub : K.toSubfield ≤ K'.toSubfield := fun x hx ↦
      IntermediateField.algebraMap_mem (IntermediateField.adjoin K ({√Δ} : Set ℝ)) ⟨x, hx⟩
    exact ⟨K', ((hK₁.sup hK₂).sup (hK₃.sup hK₄)).adjoin_sqrt le_rfl hΔ,
      hcoords K'.toSubfield hsub (IntermediateField.mem_adjoin_simple_self K (√Δ))⟩
  | circle_inter _ _ _ _ h₁ h₂ hne hr₁ hr₂ ihc₁ ihq₁ ihc₂ ihq₂ =>
    obtain ⟨K₁, hK₁, hc₁0, hc₁1⟩ := ihc₁; obtain ⟨K₂, hK₂, hq₁0, hq₁1⟩ := ihq₁
    obtain ⟨K₃, hK₃, hc₂0, hc₂1⟩ := ihc₂; obtain ⟨K₄, hK₄, hq₂0, hq₂1⟩ := ihq₂
    let K := (K₁ ⊔ K₂) ⊔ (K₃ ⊔ K₄)
    have le₁ : K₁ ≤ K := le_sup_left.trans le_sup_left
    have le₂ : K₂ ≤ K := le_sup_right.trans le_sup_left
    have le₃ : K₃ ≤ K := le_sup_left.trans le_sup_right
    have le₄ : K₄ ≤ K := le_sup_right.trans le_sup_right
    obtain ⟨Δ, hΔ, _, hcoords⟩ := coords_of_circle_inter h₁ h₂ hne hr₁ hr₂ K.toSubfield
      (le₁ hc₁0) (le₁ hc₁1) (le₂ hq₁0) (le₂ hq₁1) (le₃ hc₂0) (le₃ hc₂1) (le₄ hq₂0) (le₄ hq₂1)
    let K' := (IntermediateField.adjoin K ({√Δ} : Set ℝ)).restrictScalars ℚ
    have hsub : K.toSubfield ≤ K'.toSubfield := fun x hx ↦
      IntermediateField.algebraMap_mem (IntermediateField.adjoin K ({√Δ} : Set ℝ)) ⟨x, hx⟩
    exact ⟨K', ((hK₁.sup hK₂).sup (hK₃.sup hK₄)).adjoin_sqrt le_rfl hΔ,
      hcoords K'.toSubfield hsub (IntermediateField.mem_adjoin_simple_self K (√Δ))⟩

/-- **Wantzel's theorem (planar point form)**: every straightedge-and-compass constructible point
has coordinates lying in a finite-dimensional intermediate field `ℚ ≤ K ≤ ℝ` of degree `2 ^ m`. -/
theorem IsCompassPoint.exists_intermediateField_finrank_two_pow {p : EuclideanSpace ℝ (Fin 2)}
    (hp : IsCompassPoint p) :
    ∃ K : IntermediateField ℚ ℝ, FiniteDimensional ℚ K ∧ p 0 ∈ K ∧ p 1 ∈ K ∧
      ∃ m : ℕ, Module.finrank ℚ K = 2 ^ m := by
  obtain ⟨K, hK, hp0, hp1⟩ := hp.exists_degBoundTower_two
  obtain ⟨hfd, m, hm⟩ := hK.finrank_two_pow
  exact ⟨K, hfd, hp0, hp1, m, hm⟩

end

end PaperLib.EuclideanGeometry

namespace PaperLib.Real

open PaperLib.EuclideanGeometry

/-- Every straightedge-and-compass constructible real number is origami-constructible. -/
theorem IsCompassConstructible.isOrigamiConstructible {x : ℝ} (hx : IsCompassConstructible x) :
    IsOrigamiConstructible x :=
  (isOrigamiConstructible_def x).mpr (((isCompassConstructible_def x).mp hx).isOrigamiPoint)

/-- Inclusion of `PaperLib.Real.compassSubfield` inside `PaperLib.Real.origamiSubfield`. -/
theorem compassSubfield_le_origamiSubfield : compassSubfield ≤ origamiSubfield :=
  fun _ hx ↦ hx.isOrigamiConstructible

/-- **Wantzel's theorem (real number form)**: every straightedge-and-compass constructible real
number lies in a finite-dimensional intermediate field `ℚ ≤ K ≤ ℝ` of degree `2 ^ m`. -/
theorem IsCompassConstructible.exists_intermediateField_finrank_two_pow {x : ℝ}
    (hx : IsCompassConstructible x) :
    ∃ K : IntermediateField ℚ ℝ, FiniteDimensional ℚ K ∧ x ∈ K ∧
      ∃ m : ℕ, Module.finrank ℚ K = 2 ^ m := by
  obtain ⟨K, hfd, hxK, _, m, hm⟩ :=
    ((isCompassConstructible_def x).mp hx).exists_intermediateField_finrank_two_pow
  exact ⟨K, hfd, hxK, m, hm⟩

/-- Every straightedge-and-compass constructible real number is algebraic over `ℚ`. -/
theorem IsCompassConstructible.isAlgebraic {x : ℝ} (hx : IsCompassConstructible x) :
    IsAlgebraic ℚ x := by
  obtain ⟨K, hfd, hxK, _⟩ := hx.exists_intermediateField_finrank_two_pow
  let kx : K := ⟨x, hxK⟩
  have halg : IsAlgebraic ℚ kx := Algebra.IsAlgebraic.isAlgebraic kx
  exact (isAlgebraic_algebraMap_iff (IntermediateField.val K).injective).mpr halg

/-- No transcendental real number over `ℚ` is straightedge-and-compass constructible. -/
theorem not_isCompassConstructible_of_transcendental {x : ℝ} (hx : Transcendental ℚ x) :
    ¬IsCompassConstructible x := fun h ↦ hx h.isAlgebraic

end PaperLib.Real
