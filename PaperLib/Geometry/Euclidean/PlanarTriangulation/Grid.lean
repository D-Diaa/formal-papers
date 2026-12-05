module

public import PaperLib.Geometry.Euclidean.PlanarTriangulation.Basic

import Mathlib.Analysis.Convex.Combination

/-!
# The Standard Square-Grid Planar Triangulation

Concrete `[Nontrivial]` witness `squareGridTriangulation` of a locally finite geometric
triangulation of `ℝ²` (`EuclideanSpace ℝ (Fin 2)`), obtained by splitting each unit square
`[m, m + 1] × [n, n + 1]` (`m, n ∈ ℤ`) along its main diagonal from `(m, n)` to
`(m + 1, n + 1)`.

## Main declarations

* `PaperLib.EuclideanGeometry.squareGridTriangulation`: the standard `ℤ²` square-grid
  triangulation.
* `PaperLib.EuclideanGeometry.vertices_squareGridTriangulation`: vertex characterization as `ℤ²`.
* `PaperLib.EuclideanGeometry.dist_le_sqrt_two_of_squareGrid_adj`: uniform edge-length bound `√2`
  in the 1-skeleton of `squareGridTriangulation`.
-/

public section

namespace PaperLib.EuclideanGeometry

open scoped Real InnerProductSpace

private abbrev R2 := EuclideanSpace ℝ (Fin 2)

private lemma r2_ext {x y : R2} (h0 : x 0 = y 0) (h1 : x 1 = y 1) : x = y := by
  ext i; fin_cases i <;> assumption

private lemma r2_inner (u v : R2) : inner ℝ u v = u 0 * v 0 + u 1 * v 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct, Fin.sum_univ_two, mul_comm]

private lemma r2_norm_sq (u : R2) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, r2_inner]; ring

private def mkR2 (x y : ℝ) : R2 := WithLp.toLp 2 ![x, y]

@[simp] private lemma mkR2_zero (x y : ℝ) : mkR2 x y 0 = x := rfl

@[simp] private lemma mkR2_one (x y : ℝ) : mkR2 x y 1 = y := rfl

private lemma affineIndependent_triple_of_det_ne_zero {p q r : R2}
    (hdet : inner ℝ (rot90 (q - p)) (r - p) ≠ 0) :
    AffineIndependent ℝ (fun v : ({p, q, r} : Finset R2) ↦ (v : R2)) := by
  have hpq : p ≠ q := by rintro rfl; simp at hdet
  have hpr : p ≠ r := by rintro rfl; simp at hdet
  have hqr : q ≠ r := by rintro rfl; exact hdet (inner_rot90_self _)
  have hp : p ∈ ({p, q, r} : Finset R2) := by simp
  rw [affineIndependent_iff_linearIndependent_vsub ℝ _ ⟨p, hp⟩, linearIndependent_iff']
  intro s g hsum i hi
  let iq : {v : ({p, q, r} : Finset R2) // v ≠ ⟨p, hp⟩} :=
    ⟨⟨q, by simp⟩, fun h ↦ hpq (congrArg Subtype.val h).symm⟩
  let ir : {v : ({p, q, r} : Finset R2) // v ≠ ⟨p, hp⟩} :=
    ⟨⟨r, by simp⟩, fun h ↦ hpr (congrArg Subtype.val h).symm⟩
  have hcases : ∀ j : {v : ({p, q, r} : Finset R2) // v ≠ ⟨p, hp⟩}, j = iq ∨ j = ir := fun j ↦ by
    have hj := j.1.2; simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with h | h | h
    · exact False.elim (j.2 (Subtype.ext h))
    · exact Or.inl (Subtype.ext (Subtype.ext h))
    · exact Or.inr (Subtype.ext (Subtype.ext h))
  let a : ℝ := if iq ∈ s then g iq else 0; let b : ℝ := if ir ∈ s then g ir else 0
  have hcomb : a • (q - p) + b • (r - p) = 0 := by
    have hiqr : iq ≠ ir := fun h ↦ hqr (congrArg (fun z ↦ (z.1 : R2)) h)
    have hval : ∑ j ∈ s, g j • ((j.1 : R2) - p) = 0 := by simpa [vsub_eq_sub] using hsum
    have hsum' : ∑ j ∈ ({iq, ir} : Finset _),
        (if j ∈ s then g j else 0) • ((j.1 : R2) - p) = 0 := by
      rw [← Finset.sum_subset (s₁ := s) (fun j _ ↦ by rcases hcases j with rfl | rfl <;> simp)
        (fun j _ hjs ↦ by simp [hjs])]
      exact (Finset.sum_congr rfl fun j hj ↦ by simp [hj]).trans hval
    rw [Finset.sum_pair hiqr] at hsum'; simpa [a, b, iq, ir] using hsum'
  have hb0 : b = 0 := by
    have h := congrArg (inner ℝ (rot90 (q - p))) hcomb
    rw [inner_add_right, inner_smul_right, inner_smul_right, inner_rot90_self, mul_zero,
      zero_add, inner_zero_right] at h
    exact (mul_eq_zero.mp h).resolve_right hdet
  have ha0 : a = 0 := by
    have h := congrArg (inner ℝ (rot90 (r - p))) hcomb
    rw [inner_add_right, inner_smul_right, inner_smul_right, inner_rot90_self, mul_zero,
      add_zero, inner_zero_right, inner_rot90_comm] at h
    exact (mul_eq_zero.mp h).resolve_right (neg_ne_zero.mpr hdet)
  rcases hcases i with rfl | rfl <;> simp_all [a, b]

private def gridPt (m n : ℤ) : R2 := mkR2 (m : ℝ) (n : ℝ)

private lemma gridPt_inj {m₁ n₁ m₂ n₂ : ℤ} (h : gridPt m₁ n₁ = gridPt m₂ n₂) :
    m₁ = m₂ ∧ n₁ = n₂ :=
  ⟨Int.cast_injective (congrArg (fun v : R2 ↦ v 0) h),
    Int.cast_injective (congrArg (fun v : R2 ↦ v 1) h)⟩

private noncomputable def gridTri (m n : ℤ) (b : Bool) : Finset R2 := by
  classical
  exact if b then {gridPt m n, gridPt (m + 1) n, gridPt (m + 1) (n + 1)}
    else {gridPt m n, gridPt m (n + 1), gridPt (m + 1) (n + 1)}

private lemma det_gridTri (m n : ℤ) (b : Bool) :
    inner ℝ (rot90 ((if b then gridPt (m + 1) n else gridPt m (n + 1)) - gridPt m n))
      (gridPt (m + 1) (n + 1) - gridPt m n) = if b then 1 else -1 := by
  cases b <;>
    (rw [inner_rot90_eq_det]
     simp only [↓reduceIte, Bool.false_eq_true, PiLp.sub_apply, gridPt, mkR2_zero, mkR2_one,
       Int.cast_add, Int.cast_one]; ring)

private lemma mem_convexHull_triple_iff_exists {p q r x : R2} (hpq : p ≠ q) (hpr : p ≠ r)
    (hqr : q ≠ r) :
    x ∈ convexHull ℝ (({p, q, r} : Finset R2) : Set R2) ↔
      ∃ a b c : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ a + b + c = 1 ∧ a • p + b • q + c • r = x := by
  classical
  rw [Finset.mem_convexHull']
  refine ⟨fun ⟨w, hw0, hw1, hwx⟩ ↦ ⟨w p, w q, w r, hw0 p (by simp), hw0 q (by simp),
    hw0 r (by simp), ?_, ?_⟩, fun ⟨a, b, c, ha, hb, hc, hsum, hx⟩ ↦ ?_⟩
  · simpa [Finset.sum_insert, hpq, hpr, hqr, add_assoc] using hw1
  · simpa [Finset.sum_insert, hpq, hpr, hqr, add_assoc] using hwx
  · refine ⟨fun v ↦ if v = p then a else if v = q then b else c, fun y hy ↦ ?_, ?_, ?_⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl <;> simp [hpq.symm, hpr.symm, hqr.symm, ha, hb, hc]
    · simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
        hpq, hpr, hqr, or_self, not_false_eq_true, ↓reduceIte, hpq.symm, hpr.symm, hqr.symm]
      linarith
    · simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
        hpq, hpr, hqr, or_self, not_false_eq_true, ↓reduceIte, hpq.symm, hpr.symm, hqr.symm]
      rw [← add_assoc, hx]

private lemma mem_convexHull_gridTri_iff (m n : ℤ) (b : Bool) (x : R2) :
    x ∈ convexHull ℝ (gridTri m n b : Set R2) ↔
      (m : ℝ) ≤ x 0 ∧ x 0 ≤ m + 1 ∧ (n : ℝ) ≤ x 1 ∧ x 1 ≤ n + 1 ∧
      (if b then x 1 - n ≤ x 0 - m else x 0 - m ≤ x 1 - n) := by
  classical
  have hpr : gridPt m n ≠ gridPt (m + 1) (n + 1) := fun h ↦ by have := gridPt_inj h; omega
  cases b
  · have hpq : gridPt m n ≠ gridPt m (n + 1) := fun h ↦ by have := gridPt_inj h; omega
    have hqr : gridPt m (n + 1) ≠ gridPt (m + 1) (n + 1) := fun h ↦ by have := gridPt_inj h; omega
    have htri : gridTri m n false = {gridPt m n, gridPt m (n + 1), gridPt (m + 1) (n + 1)} := by
      ext v; simp [gridTri]
    rw [htri, mem_convexHull_triple_iff_exists hpq hpr hqr]
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine ⟨fun ⟨a, c, d, ha, hc, hd, hsum, hx⟩ ↦ ?_, fun ⟨hm0, hm1, hn0, hn1, hle⟩ ↦ ?_⟩
    · have hx0 := congrArg (fun v : R2 ↦ v 0) hx; have hx1 := congrArg (fun v : R2 ↦ v 1) hx
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, gridPt, mkR2_zero, mkR2_one,
        Int.cast_add, Int.cast_one] at hx0 hx1
      have h0 : x 0 = m + d := by linear_combination -hx0 + m * hsum
      have h1 : x 1 = n + c + d := by linear_combination -hx1 + n * hsum
      exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
    · refine ⟨n + 1 - x 1, (x 1 - n) - (x 0 - m), x 0 - m,
        by linarith, by linarith, by linarith, by ring, r2_ext ?_ ?_⟩ <;>
        (simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, gridPt, mkR2_zero, mkR2_one,
           Int.cast_add, Int.cast_one]; ring)
  · have hpq : gridPt m n ≠ gridPt (m + 1) n := fun h ↦ by have := gridPt_inj h; omega
    have hqr : gridPt (m + 1) n ≠ gridPt (m + 1) (n + 1) := fun h ↦ by have := gridPt_inj h; omega
    have htri : gridTri m n true = {gridPt m n, gridPt (m + 1) n, gridPt (m + 1) (n + 1)} := by
      ext v; simp [gridTri]
    rw [htri, mem_convexHull_triple_iff_exists hpq hpr hqr]; simp only [↓reduceIte]
    refine ⟨fun ⟨a, c, d, ha, hc, hd, hsum, hx⟩ ↦ ?_, fun ⟨hm0, hm1, hn0, hn1, hle⟩ ↦ ?_⟩
    · have hx0 := congrArg (fun v : R2 ↦ v 0) hx; have hx1 := congrArg (fun v : R2 ↦ v 1) hx
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, gridPt, mkR2_zero, mkR2_one,
        Int.cast_add, Int.cast_one] at hx0 hx1
      have h0 : x 0 = m + c + d := by linear_combination -hx0 + m * hsum
      have h1 : x 1 = n + d := by linear_combination -hx1 + n * hsum
      exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
    · refine ⟨m + 1 - x 0, (x 0 - m) - (x 1 - n), x 1 - n,
        by linarith, by linarith, by linarith, by ring, r2_ext ?_ ?_⟩ <;>
        (simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, gridPt, mkR2_zero, mkR2_one,
           Int.cast_add, Int.cast_one]; ring)

private lemma int_eq_of_bounds {a b : ℤ} {x : ℝ}
    (h1 : (a : ℝ) < x) (h2 : x < a + 1) (h3 : (b : ℝ) ≤ x) (h4 : x ≤ b + 1) : b = a := by
  have hlt1 := Int.cast_lt (R := ℝ).mp (by push_cast; linarith : (b : ℝ) < (a + 1 : ℤ))
  have hlt2 := Int.cast_lt (R := ℝ).mp (by push_cast; linarith : (a : ℝ) < (b + 1 : ℤ))
  omega

private lemma int_mem_bounds {a b : ℤ} (h1 : (b : ℝ) ≤ a) (h2 : (a : ℝ) ≤ b + 1) :
    b = a ∨ b = a - 1 := by
  have h1' : b ≤ a := Int.cast_le (R := ℝ).mp h1
  have h2' : a ≤ b + 1 := Int.cast_le (R := ℝ).mp (by exact_mod_cast h2)
  omega

private lemma gridTri_inter_subset {m₁ n₁ m₂ n₂ : ℤ} {b₁ b₂ : Bool} {x : R2}
    (hx₁ : x ∈ convexHull ℝ (gridTri m₁ n₁ b₁ : Set R2))
    (hx₂ : x ∈ convexHull ℝ (gridTri m₂ n₂ b₂ : Set R2)) :
    x ∈ convexHull ℝ ((gridTri m₁ n₁ b₁ ∩ gridTri m₂ n₂ b₂ : Finset R2) : Set R2) := by
  classical
  let m : ℤ := ⌊x 0⌋; let n : ℤ := ⌊x 1⌋
  have hm1 : (m : ℝ) ≤ x 0 := Int.floor_le _; have hm2 : x 0 < m + 1 := Int.lt_floor_add_one _
  have hn1 : (n : ℝ) ≤ x 1 := Int.floor_le _; have hn2 : x 1 < n + 1 := Int.lt_floor_add_one _
  have hseg : ∀ {p q : R2}, p ∈ gridTri m₁ n₁ b₁ → p ∈ gridTri m₂ n₂ b₂ →
      q ∈ gridTri m₁ n₁ b₁ → q ∈ gridTri m₂ n₂ b₂ →
      ∀ s : ℝ, 0 ≤ s → s ≤ 1 → x = (1 - s) • p + s • q →
      x ∈ convexHull ℝ ((gridTri m₁ n₁ b₁ ∩ gridTri m₂ n₂ b₂ : Finset R2) : Set R2) := by
    intro p q hp1 hp2 hq1 hq2 s hs0 hs1 hx
    rw [hx]; exact convex_convexHull ℝ _
      (subset_convexHull ℝ _ (Finset.mem_inter.mpr ⟨hp1, hp2⟩))
      (subset_convexHull ℝ _ (Finset.mem_inter.mpr ⟨hq1, hq2⟩)) (by linarith) hs0 (by ring)
  by_cases hx0 : x 0 = m
  · by_cases hx1 : x 1 = n
    · have hpt : ∀ {a c : ℤ} {b : Bool}, x ∈ convexHull ℝ (gridTri a c b : Set R2) →
          gridPt m n ∈ gridTri a c b := by
        intro a c b hx; rw [mem_convexHull_gridTri_iff] at hx
        rcases int_mem_bounds (hx0 ▸ hx.1) (hx0 ▸ hx.2.1) with rfl | rfl <;>
        rcases int_mem_bounds (hx1 ▸ hx.2.2.1) (hx1 ▸ hx.2.2.2.1) with rfl | rfl <;>
        cases b <;> simp [gridTri] <;>
          (exfalso; simp only [↓reduceIte, Bool.false_eq_true] at hx; push_cast at hx hx0 hx1
           linarith)
      have hxe : x = gridPt m n :=
        r2_ext (by simpa [gridPt] using hx0) (by simpa [gridPt] using hx1)
      exact hxe ▸ subset_convexHull ℝ _ (Finset.mem_inter.mpr ⟨hpt hx₁, hpt hx₂⟩)
    · have h1l : (n : ℝ) < x 1 := lt_of_le_of_ne hn1 (Ne.symm hx1)
      have hvert : ∀ {a c : ℤ} {b : Bool}, x ∈ convexHull ℝ (gridTri a c b : Set R2) →
          gridPt m n ∈ gridTri a c b ∧ gridPt m (n + 1) ∈ gridTri a c b := by
        intro a c b hx; rw [mem_convexHull_gridTri_iff] at hx
        obtain rfl := int_eq_of_bounds h1l hn2 hx.2.2.1 hx.2.2.2.1
        rcases int_mem_bounds (hx0 ▸ hx.1) (hx0 ▸ hx.2.1) with rfl | rfl <;>
        cases b <;> simp [gridTri] <;>
          (exfalso; simp only [↓reduceIte, Bool.false_eq_true] at hx; push_cast at hx hx0; linarith)
      obtain ⟨h1a, h1b⟩ := hvert hx₁; obtain ⟨h2a, h2b⟩ := hvert hx₂
      refine hseg h1a h2a h1b h2b (x 1 - n) (by linarith) (by linarith) (r2_ext ?_ ?_)
      · simp [gridPt]; linarith
      · simp [gridPt]; ring
  · have h0l : (m : ℝ) < x 0 := lt_of_le_of_ne hm1 (Ne.symm hx0)
    by_cases hx1 : x 1 = n
    · have hhoriz : ∀ {a c : ℤ} {b : Bool}, x ∈ convexHull ℝ (gridTri a c b : Set R2) →
          gridPt m n ∈ gridTri a c b ∧ gridPt (m + 1) n ∈ gridTri a c b := by
        intro a c b hx; rw [mem_convexHull_gridTri_iff] at hx
        obtain rfl := int_eq_of_bounds h0l hm2 hx.1 hx.2.1
        rcases int_mem_bounds (hx1 ▸ hx.2.2.1) (hx1 ▸ hx.2.2.2.1) with rfl | rfl <;>
        cases b <;> simp [gridTri] <;>
          (exfalso; simp only [↓reduceIte, Bool.false_eq_true] at hx; push_cast at hx hx1; linarith)
      obtain ⟨h1a, h1b⟩ := hhoriz hx₁; obtain ⟨h2a, h2b⟩ := hhoriz hx₂
      refine hseg h1a h2a h1b h2b (x 0 - m) (by linarith) (by linarith) (r2_ext ?_ ?_)
      · simp [gridPt]; ring
      · simp [gridPt]; linarith
    · have h1l : (n : ℝ) < x 1 := lt_of_le_of_ne hn1 (Ne.symm hx1)
      rw [mem_convexHull_gridTri_iff] at hx₁ hx₂
      obtain rfl := int_eq_of_bounds h0l hm2 hx₁.1 hx₁.2.1
      obtain rfl := int_eq_of_bounds h1l hn2 hx₁.2.2.1 hx₁.2.2.2.1
      obtain rfl := int_eq_of_bounds h0l hm2 hx₂.1 hx₂.2.1
      obtain rfl := int_eq_of_bounds h1l hn2 hx₂.2.2.1 hx₂.2.2.2.1
      by_cases hbb : b₁ = b₂
      · subst hbb; rw [Finset.inter_self, mem_convexHull_gridTri_iff]; exact hx₁
      · have hdiag : x 1 - n = x 0 - m := by
          cases b₁ <;> cases b₂ <;> simp_all; all_goals linarith
        refine hseg (p := gridPt m n) (q := gridPt (m + 1) (n + 1))
          (by cases b₁ <;> simp [gridTri]) (by cases b₂ <;> simp [gridTri])
          (by cases b₁ <;> simp [gridTri]) (by cases b₂ <;> simp [gridTri])
          (x 0 - m) (by linarith) (by linarith) (r2_ext ?_ ?_)
        · simp [gridPt]; ring
        · simp [gridPt]; linarith

private lemma squareGrid_face_eq {t : Finset R2} {m n : ℤ}
    (ht : (∀ v, v ∈ t ↔ v = WithLp.toLp 2 ![(m : ℝ), (n : ℝ)] ∨
        v = WithLp.toLp 2 ![((m + 1 : ℤ) : ℝ), (n : ℝ)] ∨
        v = WithLp.toLp 2 ![((m + 1 : ℤ) : ℝ), ((n + 1 : ℤ) : ℝ)]) ∨
      (∀ v, v ∈ t ↔ v = WithLp.toLp 2 ![(m : ℝ), (n : ℝ)] ∨
        v = WithLp.toLp 2 ![(m : ℝ), ((n + 1 : ℤ) : ℝ)] ∨
        v = WithLp.toLp 2 ![((m + 1 : ℤ) : ℝ), ((n + 1 : ℤ) : ℝ)])) :
    ∃ b : Bool, t = gridTri m n b := by
  rcases ht with h | h
  · exact ⟨true, by ext v; simpa [gridTri, gridPt, mkR2] using h v⟩
  · exact ⟨false, by ext v; simpa [gridTri, gridPt, mkR2] using h v⟩

/-- The standard square-grid triangulation of `ℝ²` with vertices `ℤ²`, obtained by splitting
each unit square `[m, m + 1] × [n, n + 1]` along its diagonal from `(m, n)` to
`(m + 1, n + 1)`. -/
noncomputable def squareGridTriangulation : PlanarTriangulation where
  faces := {t | ∃ m n : ℤ,
    (∀ v, v ∈ t ↔ v = WithLp.toLp 2 ![(m : ℝ), (n : ℝ)] ∨
      v = WithLp.toLp 2 ![((m + 1 : ℤ) : ℝ), (n : ℝ)] ∨
      v = WithLp.toLp 2 ![((m + 1 : ℤ) : ℝ), ((n + 1 : ℤ) : ℝ)]) ∨
    (∀ v, v ∈ t ↔ v = WithLp.toLp 2 ![(m : ℝ), (n : ℝ)] ∨
      v = WithLp.toLp 2 ![(m : ℝ), ((n + 1 : ℤ) : ℝ)] ∨
      v = WithLp.toLp 2 ![((m + 1 : ℤ) : ℝ), ((n + 1 : ℤ) : ℝ)])}
  card_eq_three := by
    classical
    rintro t ⟨m, n, ht⟩; obtain ⟨b, rfl⟩ := squareGrid_face_eq ht
    cases b
    · refine Finset.card_eq_three.mpr ⟨gridPt m n, gridPt m (n + 1), gridPt (m + 1) (n + 1),
        fun h ↦ by have := gridPt_inj h; omega, fun h ↦ by have := gridPt_inj h; omega,
        fun h ↦ by have := gridPt_inj h; omega, by ext v; simp [gridTri]⟩
    · refine Finset.card_eq_three.mpr ⟨gridPt m n, gridPt (m + 1) n, gridPt (m + 1) (n + 1),
        fun h ↦ by have := gridPt_inj h; omega, fun h ↦ by have := gridPt_inj h; omega,
        fun h ↦ by have := gridPt_inj h; omega, by ext v; simp [gridTri]⟩
  affineIndependent := by
    classical
    rintro t ⟨m, n, ht⟩; obtain ⟨b, rfl⟩ := squareGrid_face_eq ht
    have hdet : inner ℝ (rot90 ((if b then gridPt (m + 1) n else gridPt m (n + 1)) - gridPt m n))
        (gridPt (m + 1) (n + 1) - gridPt m n) ≠ 0 := by
      rw [det_gridTri]; cases b <;> norm_num
    have heq : gridTri m n b =
        {gridPt m n, (if b then gridPt (m + 1) n else gridPt m (n + 1)),
          gridPt (m + 1) (n + 1)} := by
      ext v; cases b <;> simp [gridTri]
    rw [heq]; exact affineIndependent_triple_of_det_ne_zero hdet
  iUnion_convexHull := by
    ext x; simp only [Set.mem_iUnion, exists_prop, Set.mem_univ, iff_true]
    let m : ℤ := ⌊x 0⌋; let n : ℤ := ⌊x 1⌋
    rcases le_total (x 1 - n) (x 0 - m) with h | h
    · exact ⟨gridTri m n true, ⟨m, n, Or.inl fun v ↦ by simp [gridTri, gridPt, mkR2]⟩,
        (mem_convexHull_gridTri_iff m n true x).mpr
          ⟨Int.floor_le _, (Int.lt_floor_add_one _).le,
            Int.floor_le _, (Int.lt_floor_add_one _).le, h⟩⟩
    · exact ⟨gridTri m n false, ⟨m, n, Or.inr fun v ↦ by simp [gridTri, gridPt, mkR2]⟩,
        (mem_convexHull_gridTri_iff m n false x).mpr
          ⟨Int.floor_le _, (Int.lt_floor_add_one _).le,
            Int.floor_le _, (Int.lt_floor_add_one _).le, h⟩⟩
  inter_convexHull := by
    rintro t₁ ⟨m₁, n₁, ht₁⟩ t₂ ⟨m₂, n₂, ht₂⟩
    obtain ⟨b₁, rfl⟩ := squareGrid_face_eq ht₁; obtain ⟨b₂, rfl⟩ := squareGrid_face_eq ht₂
    exact Set.Subset.antisymm (fun _ ⟨hx₁, hx₂⟩ ↦ gridTri_inter_subset hx₁ hx₂)
      (fun _ hx ↦ ⟨convexHull_mono (Finset.coe_subset.mpr Finset.inter_subset_left) hx,
        convexHull_mono (Finset.coe_subset.mpr Finset.inter_subset_right) hx⟩)
  locallyFinite := fun K hK ↦ by
    obtain ⟨R, hR⟩ := hK.subset_closedBall (0 : R2)
    let lo : ℤ := ⌊-R⌋ - 1; let hi : ℤ := ⌈R⌉ + 1
    let box : Set (ℤ × ℤ × Bool) := (Set.Icc lo hi) ×ˢ ((Set.Icc lo hi) ×ˢ Set.univ)
    have hbox : box.Finite :=
      (Set.finite_Icc lo hi).prod ((Set.finite_Icc lo hi).prod Set.finite_univ)
    refine (hbox.image fun ⟨m, n, b⟩ ↦ gridTri m n b).subset ?_
    rintro t ⟨⟨m, n, ht⟩, ⟨x, hxt, hxK⟩⟩; obtain ⟨b, rfl⟩ := squareGrid_face_eq ht
    have hnorm : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hxK
    have h0 : -R ≤ x 0 ∧ x 0 ≤ R := abs_le.mp ((PiLp.norm_apply_le x 0).trans hnorm)
    have h1 : -R ≤ x 1 ∧ x 1 ≤ R := abs_le.mp ((PiLp.norm_apply_le x 1).trans hnorm)
    rw [mem_convexHull_gridTri_iff] at hxt
    refine ⟨(m, n, b), ⟨⟨Int.cast_le (R := ℝ).mp ?_, Int.cast_le (R := ℝ).mp ?_⟩,
      ⟨Int.cast_le (R := ℝ).mp ?_, Int.cast_le (R := ℝ).mp ?_⟩, trivial⟩, rfl⟩ <;>
      · push_cast [lo, hi]; linarith [Int.floor_le (-R), Int.le_ceil R]

/-- Characterization of the faces of `squareGridTriangulation`. -/
theorem squareGridTriangulation_faces :
    squareGridTriangulation.faces = {t | ∃ m n : ℤ,
      (∀ v, v ∈ t ↔ v = WithLp.toLp 2 ![(m : ℝ), (n : ℝ)] ∨
        v = WithLp.toLp 2 ![((m + 1 : ℤ) : ℝ), (n : ℝ)] ∨
        v = WithLp.toLp 2 ![((m + 1 : ℤ) : ℝ), ((n + 1 : ℤ) : ℝ)]) ∨
      (∀ v, v ∈ t ↔ v = WithLp.toLp 2 ![(m : ℝ), (n : ℝ)] ∨
        v = WithLp.toLp 2 ![(m : ℝ), ((n + 1 : ℤ) : ℝ)] ∨
        v = WithLp.toLp 2 ![((m + 1 : ℤ) : ℝ), ((n + 1 : ℤ) : ℝ)])} := by rfl

/-- The vertices of `squareGridTriangulation` are precisely the integer lattice points
`(m, n) ∈ ℤ²` in `ℝ²`. -/
theorem vertices_squareGridTriangulation (v : EuclideanSpace ℝ (Fin 2)) :
    v ∈ squareGridTriangulation.vertices ↔ ∃ m n : ℤ, v = WithLp.toLp 2 ![(m : ℝ), (n : ℝ)] := by
  rw [PlanarTriangulation.mem_vertices_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨t, ⟨m, n, ht⟩, hvt⟩
    obtain ⟨b, rfl⟩ := squareGrid_face_eq ht
    cases b <;> simp only [gridTri, Bool.false_eq_true, ↓reduceIte, Finset.mem_insert,
      Finset.mem_singleton] at hvt
    · rcases hvt with rfl | rfl | rfl
      · exact ⟨m, n, rfl⟩
      · exact ⟨m, n + 1, by simp [gridPt, mkR2]⟩
      · exact ⟨m + 1, n + 1, by simp [gridPt, mkR2]⟩
    · rcases hvt with rfl | rfl | rfl
      · exact ⟨m, n, rfl⟩
      · exact ⟨m + 1, n, by simp [gridPt, mkR2]⟩
      · exact ⟨m + 1, n + 1, by simp [gridPt, mkR2]⟩
  · rintro ⟨m, n, rfl⟩
    refine ⟨gridTri m n true, ⟨m, n, Or.inl fun w ↦ by simp [gridTri, gridPt, mkR2]⟩, ?_⟩
    simp [gridTri, gridPt, mkR2]

/-- Every edge of the 1-skeleton of `squareGridTriangulation` has Euclidean length at most `√2`. -/
theorem dist_le_sqrt_two_of_squareGrid_adj (p q : squareGridTriangulation.vertices)
    (h : squareGridTriangulation.oneSkeleton.Adj p q) :
    dist (p : EuclideanSpace ℝ (Fin 2)) q ≤ √2 := by
  obtain ⟨_, t, ⟨m, n, ht⟩, hp, hq⟩ := (squareGridTriangulation.oneSkeleton_adj_iff p q).mp h
  obtain ⟨b, rfl⟩ := squareGrid_face_eq ht
  have hbound : ∀ u ∈ gridTri m n b, ∀ w ∈ gridTri m n b,
      dist u w ≤ √2 := fun u hu w hw ↦ by
    have hsq_mem : ∀ z ∈ gridTri m n b,
        ((m : ℝ) ≤ z 0 ∧ z 0 ≤ m + 1) ∧ ((n : ℝ) ≤ z 1 ∧ z 1 ≤ n + 1) := fun z hz ↦ by
      cases b <;> simp only [gridTri, Bool.false_eq_true, ↓reduceIte, Finset.mem_insert,
        Finset.mem_singleton] at hz <;>
        rcases hz with rfl | rfl | rfl <;>
        simp only [gridPt, mkR2_zero, mkR2_one, Int.cast_add, Int.cast_one] <;>
        constructor <;> constructor <;> linarith
    obtain ⟨⟨hu0_lo, hu0_hi⟩, ⟨hu1_lo, hu1_hi⟩⟩ := hsq_mem u hu
    obtain ⟨⟨hw0_lo, hw0_hi⟩, ⟨hw1_lo, hw1_hi⟩⟩ := hsq_mem w hw
    rw [dist_eq_norm]
    refine Real.le_sqrt_of_sq_le ?_
    rw [r2_norm_sq]
    simp only [PiLp.sub_apply]
    have hdx : (u 0 - w 0) ^ 2 ≤ 1 := by nlinarith
    have hdy : (u 1 - w 1) ^ 2 ≤ 1 := by nlinarith
    linarith
  exact hbound p hp q hq

end PaperLib.EuclideanGeometry
