module

public import PaperLib.Probability.SpinGlassConformalKPZ.TriangularCrossing

/-!
# Hexagonal Dual Lattice and Sharp Voronoi Geometry

Sharp Euclidean geometry of the hexagonal Voronoi tiling of `SimpleGraph.triangularLatticeGraph`,
60-degree rotation and vertical reflection automorphisms, and the dual hexagonal lattice
`HexVertex` with cyclic face/neighbor structure and Eisenstein $\omega$-identities.

## Main declarations

* Lattice symmetries: `triangularRot60`, `triangularRot60Iso`, `triangularVertReflAt`,
  `triangularVertReflAtIso`.
* Sharp Voronoi geometry: `dist_le_div_sqrt_three_of_mem_triangularVoronoiCell`,
  `mem_triangularVoronoiCell_one_zero_iff`, `dist_ge_div_sqrt_three_of_not_adj`,
  `voronoiCell_inter_nonempty_iff`, `isClosed_triangularVoronoiCell`,
  `convex_triangularVoronoiCell`, `isCompact_triangularVoronoiCell`, `common_neighbor_bisector`.
* Dual hexagonal lattice: `HexVertex`, `smirnovOmega`, `hexEmbed`, `hexFace`, `hexNeighbor`,
  `hexEmbed_neighbor_rotate`, `sum_hexEmbed_neighbor_sub`, `hexGraph`,
  `hexEmbed_mem_voronoi_hexFace`, `hexEmbed_injective`.
-/

@[expose] public section
noncomputable section

open Complex Filter MeasureTheory Metric Set Topology

namespace ProbabilityTheory

/-! ### 1. Lattice Symmetries and Sharp Voronoi Geometry -/

section LatticeSymmetriesAndVoronoi

private lemma sqrt3_pos' : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)

private lemma sqrt3_sq' : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)

/-- Counterclockwise $60^\circ$ rotation on the triangular lattice. -/
def triangularRot60 (p : ℤ × ℤ) : ℤ × ℤ := (p.1 - p.2, p.1)

/-- Definitional expansion of `triangularRot60`. -/
theorem triangularRot60_def (p : ℤ × ℤ) : triangularRot60 p = (p.1 - p.2, p.1) := rfl

/-- Inverse of `triangularRot60` (clockwise $60^\circ$ rotation). -/
def triangularRot60Inv (p : ℤ × ℤ) : ℤ × ℤ := (p.2, p.2 - p.1)

/-- Definitional expansion of `triangularRot60Inv`. -/
theorem triangularRot60Inv_def (p : ℤ × ℤ) : triangularRot60Inv p = (p.2, p.2 - p.1) := rfl

/-- `triangularRot60Inv` is a left inverse to `triangularRot60`. -/
@[simp] theorem triangularRot60Inv_rot60 (p : ℤ × ℤ) :
    triangularRot60Inv (triangularRot60 p) = p := by
  rcases p with ⟨m, n⟩; simp [triangularRot60_def, triangularRot60Inv_def]

/-- `triangularRot60Inv` is a right inverse to `triangularRot60`. -/
@[simp] theorem triangularRot60_rot60Inv (p : ℤ × ℤ) :
    triangularRot60 (triangularRot60Inv p) = p := by
  rcases p with ⟨m, n⟩; simp [triangularRot60_def, triangularRot60Inv_def]

/-- `triangularEmbed` intertwines `triangularRot60` with multiplication by $\tau = e^{i\pi/3}$. -/
@[simp] theorem triangularEmbed_triangularRot60 (p : ℤ × ℤ) :
    triangularEmbed (triangularRot60 p) = equilateralTopVertex * triangularEmbed p := by
  apply Complex.ext
  · simp [triangularRot60_def, Complex.mul_re]
    linear_combination (p.2 : ℝ) / 4 * sqrt3_sq'
  · simp [triangularRot60_def, Complex.mul_im]; ring

/-- Graph automorphism of `SimpleGraph.triangularLatticeGraph` induced by $60^\circ$ rotation. -/
def triangularRot60Iso :
    SimpleGraph.triangularLatticeGraph ≃g SimpleGraph.triangularLatticeGraph where
  toFun := triangularRot60
  invFun := triangularRot60Inv
  left_inv := triangularRot60Inv_rot60
  right_inv := triangularRot60_rot60Inv
  map_rel_iff' := by
    intro p q
    simp only [Equiv.coe_fn_mk, triangularLatticeGraph_adj_iff_dist_triangularEmbed_eq_one,
      triangularEmbed_triangularRot60, Complex.dist_eq, ← mul_sub, norm_mul,
      norm_equilateralTopVertex, one_mul]

/-- Application of `triangularRot60Iso`. -/
@[simp] theorem triangularRot60Iso_apply (p : ℤ × ℤ) :
    triangularRot60Iso p = triangularRot60 p := rfl

/-- Vertical reflection across $\mathrm{Re}(z) = s / 2$ on $\mathbb{Z} \times \mathbb{Z}$. -/
def triangularVertReflAt (s : ℤ) (p : ℤ × ℤ) : ℤ × ℤ := (s + p.2 - p.1, p.2)

/-- Definitional expansion of `triangularVertReflAt`. -/
theorem triangularVertReflAt_def (s : ℤ) (p : ℤ × ℤ) :
    triangularVertReflAt s p = (s + p.2 - p.1, p.2) := rfl

/-- `triangularVertReflAt s` is an involution. -/
@[simp] theorem triangularVertReflAt_involutive (s : ℤ) :
    Function.Involutive (triangularVertReflAt s) := fun ⟨m, n⟩ ↦ by
  simp [triangularVertReflAt_def]

/-- Real part of `triangularEmbed (triangularVertReflAt s p)`. -/
theorem re_triangularEmbed_vertReflAt (s : ℤ) (p : ℤ × ℤ) :
    (triangularEmbed (triangularVertReflAt s p)).re = (s : ℝ) - (triangularEmbed p).re := by
  simp [triangularVertReflAt_def]; ring

/-- Imaginary part of `triangularEmbed (triangularVertReflAt s p)`. -/
theorem im_triangularEmbed_vertReflAt (s : ℤ) (p : ℤ × ℤ) :
    (triangularEmbed (triangularVertReflAt s p)).im = (triangularEmbed p).im := by
  simp [triangularVertReflAt_def]

/-- Graph automorphism of `SimpleGraph.triangularLatticeGraph` from `triangularVertReflAt`. -/
def triangularVertReflAtIso (s : ℤ) :
    SimpleGraph.triangularLatticeGraph ≃g SimpleGraph.triangularLatticeGraph where
  toFun := triangularVertReflAt s
  invFun := triangularVertReflAt s
  left_inv := (triangularVertReflAt_involutive s).leftInverse
  right_inv := (triangularVertReflAt_involutive s).rightInverse
  map_rel_iff' := by
    intro p q
    simp only [Equiv.coe_fn_mk, triangularLatticeGraph_adj_iff_dist_triangularEmbed_eq_one,
      Complex.dist_eq]
    have hnorm : ‖triangularEmbed (triangularVertReflAt s p) -
        triangularEmbed (triangularVertReflAt s q)‖ ^ 2 =
        ‖triangularEmbed p - triangularEmbed q‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
      simp only [sub_re, sub_im, re_triangularEmbed_vertReflAt, im_triangularEmbed_vertReflAt]
      ring
    have heq : ‖triangularEmbed (triangularVertReflAt s p) -
        triangularEmbed (triangularVertReflAt s q)‖ =
        ‖triangularEmbed p - triangularEmbed q‖ := by
      nlinarith [norm_nonneg (triangularEmbed (triangularVertReflAt s p) -
        triangularEmbed (triangularVertReflAt s q)),
        norm_nonneg (triangularEmbed p - triangularEmbed q)]
    rw [heq]

/-- Application of `triangularVertReflAtIso`. -/
@[simp] theorem triangularVertReflAtIso_apply (s : ℤ) (p : ℤ × ℤ) :
    triangularVertReflAtIso s p = triangularVertReflAt s p := rfl

/-- Translation invariance of `triangularVoronoiCell`. -/
theorem mem_triangularVoronoiCell_add (δ : ℝ) (v t : ℤ × ℤ) (z : ℂ) :
    z + (δ : ℂ) * triangularEmbed t ∈ triangularVoronoiCell δ (v + t) ↔
      z ∈ triangularVoronoiCell δ v := by
  simp only [mem_triangularVoronoiCell, triangularEmbed_add, mul_add, Complex.dist_eq]
  constructor
  · intro h u
    have hu := h (u + t)
    simp only [triangularEmbed_add, mul_add] at hu
    simpa only [add_sub_add_right_eq_sub] using hu
  · intro h u
    have hu := h (u - t)
    simp only [triangularEmbed_sub, mul_sub] at hu
    simpa only [show z + (δ : ℂ) * triangularEmbed t - ((δ : ℂ) * triangularEmbed v +
        (δ : ℂ) * triangularEmbed t) = z - (δ : ℂ) * triangularEmbed v by ring,
      show z + (δ : ℂ) * triangularEmbed t - (δ : ℂ) * triangularEmbed u =
        z - ((δ : ℂ) * triangularEmbed u - (δ : ℂ) * triangularEmbed t) by ring] using hu

/-- Any nonzero lattice vector not adjacent to `0` has Euclidean norm at least $\sqrt{3}$. -/
theorem sqrt_three_le_norm_triangularEmbed_of_not_adj {p : ℤ × ℤ} (hp0 : p ≠ 0)
    (hnadj : ¬ SimpleGraph.triangularLatticeGraph.Adj 0 p) :
    Real.sqrt 3 ≤ ‖triangularEmbed p‖ := by
  have h1 : 1 ≤ ‖triangularEmbed p‖ := one_le_norm_triangularEmbed_of_ne_zero hp0
  have hne1 : ‖triangularEmbed p‖ ≠ 1 := by
    intro h
    apply hnadj
    rw [triangularLatticeGraph_adj_iff_dist_triangularEmbed_eq_one, Complex.dist_eq,
      triangularEmbed_zero, zero_sub, norm_neg]
    exact h
  have hlt1 : 1 < ‖triangularEmbed p‖ := lt_of_le_of_ne h1 hne1.symm
  have hsq_gt1 : (1 : ℤ) < p.1 ^ 2 - p.1 * p.2 + p.2 ^ 2 := by
    have hr : (1 : ℝ) < (p.1 : ℝ) ^ 2 - (p.1 : ℝ) * (p.2 : ℝ) + (p.2 : ℝ) ^ 2 := by
      rw [← norm_sq_triangularEmbed]; nlinarith
    exact_mod_cast hr
  have hne2 : p.1 ^ 2 - p.1 * p.2 + p.2 ^ 2 ≠ 2 := by
    rcases p with ⟨m, n⟩
    intro h2
    have hsum : m ^ 2 + n ^ 2 + (m - n) ^ 2 = 4 := by linarith
    have h1b : -2 ≤ m ∧ m ≤ 2 := ⟨by nlinarith, by nlinarith⟩
    have h2b : -2 ≤ n ∧ n ≤ 2 := ⟨by nlinarith, by nlinarith⟩
    rcases (show m = -2 ∨ m = -1 ∨ m = 0 ∨ m = 1 ∨ m = 2 by omega) with
      rfl | rfl | rfl | rfl | rfl <;>
    rcases (show n = -2 ∨ n = -1 ∨ n = 0 ∨ n = 1 ∨ n = 2 by omega) with
      rfl | rfl | rfl | rfl | rfl <;> omega
  have hge3 : (3 : ℤ) ≤ p.1 ^ 2 - p.1 * p.2 + p.2 ^ 2 := by omega
  have hsq3 : (3 : ℝ) ≤ ‖triangularEmbed p‖ ^ 2 := by
    rw [norm_sq_triangularEmbed]; exact_mod_cast hge3
  nlinarith [norm_nonneg (triangularEmbed p), sqrt3_sq', sqrt3_pos']

/-- Standard Euclidean inner product inequality for unit Voronoi cell membership. -/
private lemma re_mul_conj_le_half_of_mem_voronoi_zero {z : ℂ}
    (hz : z ∈ triangularVoronoiCell 1 0) {u : ℤ × ℤ}
    (hu : SimpleGraph.triangularLatticeGraph.Adj 0 u) :
    2 * (z.re * (triangularEmbed u).re + z.im * (triangularEmbed u).im) ≤ 1 := by
  have hle := hz u
  simp only [Complex.ofReal_one, one_mul, triangularEmbed_zero, Complex.dist_eq, sub_zero] at hle
  have hsq : ‖z‖ ^ 2 ≤ ‖z - triangularEmbed u‖ ^ 2 := by
    nlinarith [norm_nonneg z, norm_nonneg (z - triangularEmbed u)]
  have hu1 : ‖triangularEmbed u‖ = 1 := by
    have h := (triangularLatticeGraph_adj_iff_dist_triangularEmbed_eq_one 0 u).mp hu
    simpa [Complex.dist_eq] using h
  have hu_sq : (triangularEmbed u).re ^ 2 + (triangularEmbed u).im ^ 2 = 1 := by
    have h := congrArg (· ^ 2) hu1
    rw [Complex.sq_norm, Complex.normSq_apply] at h
    linarith
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply,
    sub_re, sub_im] at hsq
  nlinarith

/-- Sharp Voronoi circumradius bound at scale `1` around `0`: `‖z‖ ≤ 1 / √3`. -/
private lemma norm_le_inv_sqrt_three_of_mem_voronoi_zero {z : ℂ}
    (hz : z ∈ triangularVoronoiCell 1 0) : ‖z‖ ≤ 1 / Real.sqrt 3 := by
  have hadj : ∀ p : ℤ × ℤ, p ∈ ({(1, 0), (-1, 0), (1, 1), (-1, -1), (0, 1), (0, -1)} :
      Set (ℤ × ℤ)) → SimpleGraph.triangularLatticeGraph.Adj 0 p := by
    rintro p (rfl | rfl | rfl | rfl | rfl | rfl) <;>
    · rw [SimpleGraph.triangularLatticeGraph_adj, Combinatorics.Grid.triangularDist_def,
        Combinatorics.Grid.triangularNorm_def]; decide
  have h1 := re_mul_conj_le_half_of_mem_voronoi_zero hz (hadj (1, 0) (by simp))
  have h2 := re_mul_conj_le_half_of_mem_voronoi_zero hz (hadj (-1, 0) (by simp))
  have h3 := re_mul_conj_le_half_of_mem_voronoi_zero hz (hadj (1, 1) (by simp))
  have h4 := re_mul_conj_le_half_of_mem_voronoi_zero hz (hadj (-1, -1) (by simp))
  have h5 := re_mul_conj_le_half_of_mem_voronoi_zero hz (hadj (0, 1) (by simp))
  have h6 := re_mul_conj_le_half_of_mem_voronoi_zero hz (hadj (0, -1) (by simp))
  simp only [re_triangularEmbed, im_triangularEmbed, Int.cast_one, Int.cast_zero, Int.cast_neg]
    at h1 h2 h3 h4 h5 h6
  set a := |z.re|
  set b := |z.im|
  have ha0 : 0 ≤ a := abs_nonneg _
  have hb0 : 0 ≤ b := abs_nonneg _
  have ha : a ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hab : a + Real.sqrt 3 * b ≤ 1 := by
    rcases le_or_gt 0 z.re with hre | hre <;> rcases le_or_gt 0 z.im with him | him
    · rw [show a = z.re from abs_of_nonneg hre, show b = z.im from abs_of_nonneg him]; linarith
    · rw [show a = z.re from abs_of_nonneg hre, show b = -z.im from abs_of_neg him]; linarith
    · rw [show a = -z.re from abs_of_neg hre, show b = z.im from abs_of_nonneg him]; linarith
    · rw [show a = -z.re from abs_of_neg hre, show b = -z.im from abs_of_neg him]; linarith
  have h3sq : 3 * ‖z‖ ^ 2 ≤ 1 := by
    have hnorm : ‖z‖ ^ 2 = a ^ 2 + b ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, sq_abs, sq_abs]; ring
    have hsb : Real.sqrt 3 * b ≤ 1 - a := by linarith
    have hsb2 : 3 * b ^ 2 ≤ (1 - a) ^ 2 := by
      have hsq : (Real.sqrt 3 * b) ^ 2 ≤ (1 - a) ^ 2 := by
        nlinarith [mul_nonneg sqrt3_pos'.le hb0]
      nlinarith [sqrt3_sq']
    nlinarith
  have hinv_sq : (1 / Real.sqrt 3) ^ 2 = 1 / 3 := by
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  have hinv_pos : 0 ≤ 1 / Real.sqrt 3 := by positivity
  nlinarith [norm_nonneg z]

/-- **Sharp Voronoi circumradius**: every point of `triangularVoronoiCell δ v` lies within
distance $\delta / \sqrt{3}$ of its lattice center $\delta \cdot \mathrm{triangularEmbed}(v)$. -/
theorem dist_le_div_sqrt_three_of_mem_triangularVoronoiCell {δ : ℝ} (hδ : 0 < δ) {v : ℤ × ℤ}
    {z : ℂ} (hz : z ∈ triangularVoronoiCell δ v) :
    dist z ((δ : ℂ) * triangularEmbed v) ≤ δ / Real.sqrt 3 := by
  let w : ℂ := (δ : ℂ)⁻¹ * (z - (δ : ℂ) * triangularEmbed v)
  have hδc : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hδ.ne'
  have hw_eq : (δ : ℂ) * w + (δ : ℂ) * triangularEmbed v = z := by
    simp only [w, mul_inv_cancel_left₀ hδc, sub_add_cancel]
  have hw0 : w ∈ triangularVoronoiCell 1 0 := by
    have h1 : (δ : ℂ) * w ∈ triangularVoronoiCell δ 0 := by
      have h2 := (mem_triangularVoronoiCell_add δ 0 v ((δ : ℂ) * w)).mp
      rw [zero_add, hw_eq] at h2
      exact h2 hz
    exact (mem_triangularVoronoiCell_scale hδ 1 0 w).mp (by simpa using h1)
  have hwn := norm_le_inv_sqrt_three_of_mem_voronoi_zero hw0
  rw [Complex.dist_eq, show z - (δ : ℂ) * triangularEmbed v = (δ : ℂ) * w by
      rw [← hw_eq]; ring,
    norm_mul, Complex.norm_real, Real.norm_of_nonneg hδ.le]
  calc δ * ‖w‖ ≤ δ * (1 / Real.sqrt 3) := mul_le_mul_of_nonneg_left hwn hδ.le
    _ = δ / Real.sqrt 3 := by ring

/-- Exact 6-neighbor half-plane characterization of the unit Voronoi cell at `0`. -/
theorem mem_triangularVoronoiCell_one_zero_iff {z : ℂ} :
    z ∈ triangularVoronoiCell 1 0 ↔
      ∀ u ∈ SimpleGraph.triangularNeighbors 0,
        2 * (z.re * (triangularEmbed u).re + z.im * (triangularEmbed u).im) ≤ 1 := by
  constructor
  · intro hz u hu
    rw [SimpleGraph.mem_triangularNeighbors] at hu
    exact re_mul_conj_le_half_of_mem_voronoi_zero hz hu
  · intro h u
    simp only [Complex.ofReal_one, one_mul, triangularEmbed_zero, Complex.dist_eq, sub_zero]
    by_cases hu0 : u = 0
    · subst hu0; simp
    by_cases hadj : SimpleGraph.triangularLatticeGraph.Adj 0 u
    · have hle := h u (SimpleGraph.mem_triangularNeighbors.mpr hadj)
      have hu1 : ‖triangularEmbed u‖ = 1 := by
        have hd := (triangularLatticeGraph_adj_iff_dist_triangularEmbed_eq_one 0 u).mp hadj
        simpa [Complex.dist_eq] using hd
      have hu_sq : (triangularEmbed u).re ^ 2 + (triangularEmbed u).im ^ 2 = 1 := by
        have hsq := congrArg (· ^ 2) hu1
        rw [Complex.sq_norm, Complex.normSq_apply] at hsq
        linarith
      have hsq : ‖z‖ ^ 2 ≤ ‖z - triangularEmbed u‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply,
          sub_re, sub_im]
        nlinarith
      nlinarith [norm_nonneg z, norm_nonneg (z - triangularEmbed u)]
    · have h1 := h (1, 0) (SimpleGraph.mem_triangularNeighbors.mpr (by
        rw [SimpleGraph.triangularLatticeGraph_adj, Combinatorics.Grid.triangularDist_def,
          Combinatorics.Grid.triangularNorm_def]; decide))
      have h2 := h (-1, 0) (SimpleGraph.mem_triangularNeighbors.mpr (by
        rw [SimpleGraph.triangularLatticeGraph_adj, Combinatorics.Grid.triangularDist_def,
          Combinatorics.Grid.triangularNorm_def]; decide))
      have h3 := h (1, 1) (SimpleGraph.mem_triangularNeighbors.mpr (by
        rw [SimpleGraph.triangularLatticeGraph_adj, Combinatorics.Grid.triangularDist_def,
          Combinatorics.Grid.triangularNorm_def]; decide))
      have h4 := h (-1, -1) (SimpleGraph.mem_triangularNeighbors.mpr (by
        rw [SimpleGraph.triangularLatticeGraph_adj, Combinatorics.Grid.triangularDist_def,
          Combinatorics.Grid.triangularNorm_def]; decide))
      have h5 := h (0, 1) (SimpleGraph.mem_triangularNeighbors.mpr (by
        rw [SimpleGraph.triangularLatticeGraph_adj, Combinatorics.Grid.triangularDist_def,
          Combinatorics.Grid.triangularNorm_def]; decide))
      have h6 := h (0, -1) (SimpleGraph.mem_triangularNeighbors.mpr (by
        rw [SimpleGraph.triangularLatticeGraph_adj, Combinatorics.Grid.triangularDist_def,
          Combinatorics.Grid.triangularNorm_def]; decide))
      simp only [re_triangularEmbed, im_triangularEmbed, Int.cast_one, Int.cast_zero, Int.cast_neg]
        at h1 h2 h3 h4 h5 h6
      set a := |z.re|; set b := |z.im|
      have ha : a ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
      have hab : a + Real.sqrt 3 * b ≤ 1 := by
        rcases le_or_gt 0 z.re with hre | hre <;> rcases le_or_gt 0 z.im with him | him
        · rw [show a = z.re from abs_of_nonneg hre, show b = z.im from abs_of_nonneg him]; linarith
        · rw [show a = z.re from abs_of_nonneg hre, show b = -z.im from abs_of_neg him]; linarith
        · rw [show a = -z.re from abs_of_neg hre, show b = z.im from abs_of_nonneg him]; linarith
        · rw [show a = -z.re from abs_of_neg hre, show b = -z.im from abs_of_neg him]; linarith
      have h3sq : 3 * ‖z‖ ^ 2 ≤ 1 := by
        have hnorm : ‖z‖ ^ 2 = a ^ 2 + b ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply, sq_abs, sq_abs]; ring
        have hsb2 : 3 * b ^ 2 ≤ (1 - a) ^ 2 := by
          have hsq : (Real.sqrt 3 * b) ^ 2 ≤ (1 - a) ^ 2 := by
            nlinarith [mul_nonneg sqrt3_pos'.le (abs_nonneg z.im)]
          nlinarith [sqrt3_sq']
        nlinarith [abs_nonneg z.re]
      have hz_le : ‖z‖ ≤ 1 / Real.sqrt 3 := by
        have hinv_sq : (1 / Real.sqrt 3) ^ 2 = 1 / 3 := by
          rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
        have hinv_pos : 0 ≤ 1 / Real.sqrt 3 := by positivity
        nlinarith [norm_nonneg z]
      have hu_ge := sqrt_three_le_norm_triangularEmbed_of_not_adj hu0 hadj
      have htri : ‖triangularEmbed u‖ - ‖z‖ ≤ ‖z - triangularEmbed u‖ := by
        rw [norm_sub_rev]; exact norm_sub_norm_le (triangularEmbed u) z
      have hcmp : 2 * (1 / Real.sqrt 3) ≤ Real.sqrt 3 := by
        rw [show 2 * (1 / Real.sqrt 3) = 2 / Real.sqrt 3 by ring, div_le_iff₀ sqrt3_pos']
        nlinarith [sqrt3_sq']
      linarith

/-- Non-adjacent hexagonal Voronoi cells are separated by at least $\delta / \sqrt{3}$. -/
theorem dist_ge_div_sqrt_three_of_not_adj {δ : ℝ} (hδ : 0 < δ) {u v : ℤ × ℤ} (huv : u ≠ v)
    (hnadj : ¬ SimpleGraph.triangularLatticeGraph.Adj u v) {z₁ z₂ : ℂ}
    (hz₁ : z₁ ∈ triangularVoronoiCell δ u) (hz₂ : z₂ ∈ triangularVoronoiCell δ v) :
    δ / Real.sqrt 3 ≤ dist z₁ z₂ := by
  have hd1 := dist_le_div_sqrt_three_of_mem_triangularVoronoiCell hδ hz₁
  have hd2 := dist_le_div_sqrt_three_of_mem_triangularVoronoiCell hδ hz₂
  have hdiff_ne : v - u ≠ 0 := sub_ne_zero.mpr huv.symm
  have hdiff_nadj : ¬ SimpleGraph.triangularLatticeGraph.Adj 0 (v - u) := by
    intro h
    apply hnadj
    rw [triangularLatticeGraph_adj_iff_dist_triangularEmbed_eq_one] at h ⊢
    simpa [Complex.dist_eq, triangularEmbed_sub, norm_sub_rev] using h
  have hcenters : δ * Real.sqrt 3 ≤ dist ((δ : ℂ) * triangularEmbed u)
      ((δ : ℂ) * triangularEmbed v) := by
    rw [Complex.dist_eq, ← mul_sub, ← triangularEmbed_sub, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hδ.le, show triangularEmbed (u - v) = -triangularEmbed (v - u) by
        rw [← triangularEmbed_neg, neg_sub], norm_neg]
    exact mul_le_mul_of_nonneg_left
      (sqrt_three_le_norm_triangularEmbed_of_not_adj hdiff_ne hdiff_nadj) hδ.le
  have htri : dist ((δ : ℂ) * triangularEmbed u) ((δ : ℂ) * triangularEmbed v) ≤
      dist z₁ ((δ : ℂ) * triangularEmbed u) + dist z₁ z₂ +
        dist z₂ ((δ : ℂ) * triangularEmbed v) := by
    calc dist ((δ : ℂ) * triangularEmbed u) ((δ : ℂ) * triangularEmbed v)
        ≤ dist ((δ : ℂ) * triangularEmbed u) z₁ + dist z₁ ((δ : ℂ) * triangularEmbed v) :=
          dist_triangle _ _ _
      _ ≤ dist z₁ ((δ : ℂ) * triangularEmbed u) +
          (dist z₁ z₂ + dist z₂ ((δ : ℂ) * triangularEmbed v)) := by
            rw [dist_comm ((δ : ℂ) * triangularEmbed u) z₁]
            gcongr; exact dist_triangle _ _ _
      _ = _ := by ring
  have hsqrt : δ * Real.sqrt 3 - 2 * (δ / Real.sqrt 3) = δ / Real.sqrt 3 := by
    field_simp [sqrt3_pos'.ne']; nlinarith [sqrt3_sq']
  linarith

/-- Midpoint of two adjacent lattice centers lies in both Voronoi cells. -/
theorem midpoint_mem_triangularVoronoiCell_of_adj {δ : ℝ} (hδ : 0 < δ) {u v : ℤ × ℤ}
    (hadj : SimpleGraph.triangularLatticeGraph.Adj u v) :
    ((1 / 2 : ℝ) : ℂ) * ((δ : ℂ) * triangularEmbed u + (δ : ℂ) * triangularEmbed v) ∈
      triangularVoronoiCell δ u ∩ triangularVoronoiCell δ v := by
  have hmem_left : ∀ {a b : ℤ × ℤ}, SimpleGraph.triangularLatticeGraph.Adj a b →
      ((1 / 2 : ℝ) : ℂ) * ((δ : ℂ) * triangularEmbed a + (δ : ℂ) * triangularEmbed b) ∈
        triangularVoronoiCell δ a := by
    intro a b hab
    let w : ℂ := ((1 / 2 : ℝ) : ℂ) * triangularEmbed (b - a)
    have heq : ((1 / 2 : ℝ) : ℂ) * ((δ : ℂ) * triangularEmbed a + (δ : ℂ) * triangularEmbed b) =
        (δ : ℂ) * w + (δ : ℂ) * triangularEmbed a := by
      simp only [w, triangularEmbed_sub]; push_cast; ring
    have hw0 : w ∈ triangularVoronoiCell 1 0 := by
      rw [mem_triangularVoronoiCell_one_zero_iff]
      have hw_adj : SimpleGraph.triangularLatticeGraph.Adj 0 (b - a) := by
        rw [triangularLatticeGraph_adj_iff_dist_triangularEmbed_eq_one] at hab ⊢
        simpa [Complex.dist_eq, triangularEmbed_sub, norm_sub_rev] using hab
      have hw_norm : ‖triangularEmbed (b - a)‖ = 1 := by
        have hd := (triangularLatticeGraph_adj_iff_dist_triangularEmbed_eq_one 0 (b - a)).mp hw_adj
        simpa [Complex.dist_eq, norm_sub_rev] using hd
      intro q hq
      rw [SimpleGraph.mem_triangularNeighbors] at hq
      have hq_norm : ‖triangularEmbed q‖ = 1 := by
        have hd := (triangularLatticeGraph_adj_iff_dist_triangularEmbed_eq_one 0 q).mp hq
        simpa [Complex.dist_eq] using hd
      have hcs : w.re * (triangularEmbed q).re + w.im * (triangularEmbed q).im ≤
          ‖w‖ * ‖triangularEmbed q‖ := by
        have h1 : (w.re * (triangularEmbed q).re + w.im * (triangularEmbed q).im) ^ 2 ≤
            (w.re ^ 2 + w.im ^ 2) *
              ((triangularEmbed q).re ^ 2 + (triangularEmbed q).im ^ 2) := by
          nlinarith [sq_nonneg (w.re * (triangularEmbed q).im - w.im * (triangularEmbed q).re)]
        have h2 : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]; ring
        have h3 : ‖triangularEmbed q‖ ^ 2 =
            (triangularEmbed q).re ^ 2 + (triangularEmbed q).im ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]; ring
        nlinarith [mul_nonneg (norm_nonneg w) (norm_nonneg (triangularEmbed q))]
      have hw_half : ‖w‖ = 1 / 2 := by
        simp only [w, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), hw_norm, mul_one]
      rw [hw_half, hq_norm] at hcs
      linarith
    have hδw : (δ : ℂ) * w ∈ triangularVoronoiCell δ 0 := by
      have h := (mem_triangularVoronoiCell_scale hδ 1 0 w).mpr hw0
      simpa using h
    have hadd := (mem_triangularVoronoiCell_add δ 0 a ((δ : ℂ) * w)).mpr hδw
    rw [zero_add, ← heq] at hadd
    exact hadd
  exact ⟨hmem_left hadj, by rw [add_comm]; exact hmem_left hadj.symm⟩

/-- Two hexagonal Voronoi cells intersect if and only if their lattice centers are equal or
adjacent in `SimpleGraph.triangularLatticeGraph`. -/
theorem voronoiCell_inter_nonempty_iff {δ : ℝ} (hδ : 0 < δ) (u v : ℤ × ℤ) :
    (triangularVoronoiCell δ u ∩ triangularVoronoiCell δ v).Nonempty ↔
      u = v ∨ SimpleGraph.triangularLatticeGraph.Adj u v := by
  constructor
  · rintro ⟨z, hzu, hzv⟩
    by_cases huv : u = v
    · exact Or.inl huv
    · right; by_contra hnadj
      have hsep := dist_ge_div_sqrt_three_of_not_adj hδ huv hnadj hzu hzv
      rw [dist_self] at hsep
      have hpos : 0 < δ / Real.sqrt 3 := div_pos hδ sqrt3_pos'
      linarith
  · rintro (rfl | hadj)
    · exact ⟨(δ : ℂ) * triangularEmbed u, by simp, by simp⟩
    · exact ⟨_, midpoint_mem_triangularVoronoiCell_of_adj hδ hadj⟩

/-- Every hexagonal Voronoi cell `triangularVoronoiCell δ v` is closed. -/
theorem isClosed_triangularVoronoiCell (δ : ℝ) (v : ℤ × ℤ) :
    IsClosed (triangularVoronoiCell δ v) := by
  rw [triangularVoronoiCell_def]
  have heq : {z : ℂ | ∀ u : ℤ × ℤ,
      dist z ((δ : ℂ) * triangularEmbed v) ≤ dist z ((δ : ℂ) * triangularEmbed u)} =
      ⋂ u : ℤ × ℤ, {z : ℂ |
        dist z ((δ : ℂ) * triangularEmbed v) ≤ dist z ((δ : ℂ) * triangularEmbed u)} := by
    ext z; simp
  rw [heq]
  exact isClosed_iInter fun u ↦ isClosed_le (continuous_id.dist continuous_const)
    (continuous_id.dist continuous_const)

/-- Every hexagonal Voronoi cell `triangularVoronoiCell δ v` is convex. -/
theorem convex_triangularVoronoiCell (δ : ℝ) (v : ℤ × ℤ) :
    Convex ℝ (triangularVoronoiCell δ v) := by
  intro x hx y hy a b ha hb hab u
  have hlin : ∀ z : ℂ, dist z ((δ : ℂ) * triangularEmbed v) ≤
      dist z ((δ : ℂ) * triangularEmbed u) ↔
      2 * ((z.re * ((δ : ℂ) * triangularEmbed u - (δ : ℂ) * triangularEmbed v).re) +
        (z.im * ((δ : ℂ) * triangularEmbed u - (δ : ℂ) * triangularEmbed v).im)) ≤
      ‖(δ : ℂ) * triangularEmbed u‖ ^ 2 - ‖(δ : ℂ) * triangularEmbed v‖ ^ 2 := by
    intro z
    constructor <;> intro h
    · have hsq : ‖z - (δ : ℂ) * triangularEmbed v‖ ^ 2 ≤
          ‖z - (δ : ℂ) * triangularEmbed u‖ ^ 2 := by
        rw [← Complex.dist_eq, ← Complex.dist_eq]
        nlinarith [dist_nonneg (x := z) (y := (δ : ℂ) * triangularEmbed v),
          dist_nonneg (x := z) (y := (δ : ℂ) * triangularEmbed u)]
      simp only [Complex.sq_norm, Complex.normSq_apply, sub_re, sub_im] at hsq ⊢
      nlinarith
    · have hsq : ‖z - (δ : ℂ) * triangularEmbed v‖ ^ 2 ≤
          ‖z - (δ : ℂ) * triangularEmbed u‖ ^ 2 := by
        simp only [Complex.sq_norm, Complex.normSq_apply, sub_re, sub_im] at h ⊢
        nlinarith
      rw [Complex.dist_eq, Complex.dist_eq]
      nlinarith [norm_nonneg (z - (δ : ℂ) * triangularEmbed v),
        norm_nonneg (z - (δ : ℂ) * triangularEmbed u)]
  rw [hlin]
  have hx' := (hlin x).mp (hx u)
  have hy' := (hlin y).mp (hy u)
  simp only [add_re, add_im, Complex.real_smul, mul_re, mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, add_zero]
  nlinarith

/-- For $\delta > 0$, every hexagonal Voronoi cell is compact. -/
theorem isCompact_triangularVoronoiCell {δ : ℝ} (hδ : 0 < δ) (v : ℤ × ℤ) :
    IsCompact (triangularVoronoiCell δ v) :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_triangularVoronoiCell δ v)
    ((Metric.isBounded_iff_subset_closedBall ((δ : ℂ) * triangularEmbed v)).mpr
      ⟨δ, fun _ hz ↦ dist_le_of_mem_triangularVoronoiCell hδ hz⟩)

/-- Every common neighbor of two vertices `u, v` in `SimpleGraph.triangularLatticeGraph` lies on
the perpendicular bisector of their centers. -/
theorem common_neighbor_bisector {u v w : ℤ × ℤ}
    (huw : SimpleGraph.triangularLatticeGraph.Adj u w)
    (hvw : SimpleGraph.triangularLatticeGraph.Adj v w) :
    ((triangularEmbed w).re - ((triangularEmbed u).re + (triangularEmbed v).re) / 2) *
      ((triangularEmbed v).re - (triangularEmbed u).re) +
    ((triangularEmbed w).im - ((triangularEmbed u).im + (triangularEmbed v).im) / 2) *
      ((triangularEmbed v).im - (triangularEmbed u).im) = 0 := by
  have h1 : ‖triangularEmbed w - triangularEmbed u‖ = 1 := by
    have h := (triangularLatticeGraph_adj_iff_dist_triangularEmbed_eq_one u w).mp huw
    rwa [dist_comm, Complex.dist_eq] at h
  have h2 : ‖triangularEmbed w - triangularEmbed v‖ = 1 := by
    have h := (triangularLatticeGraph_adj_iff_dist_triangularEmbed_eq_one v w).mp hvw
    rwa [dist_comm, Complex.dist_eq] at h
  have hsq : ‖triangularEmbed w - triangularEmbed u‖ ^ 2 =
      ‖triangularEmbed w - triangularEmbed v‖ ^ 2 := by rw [h1, h2]
  simp only [Complex.sq_norm, Complex.normSq_apply, sub_re, sub_im] at hsq
  linarith

end LatticeSymmetriesAndVoronoi

/-! ### 2. Dual Hexagonal Lattice and Eisenstein Cube Root $\omega$ -/

section DualHexLattice

/-- Dual vertices of the hexagonal Voronoi tiling: `(p, true)` is the center of the upward
equilateral triangle `(p, p + (1, 0), p + (1, 1))`, and `(p, false)` is the center of the
downward equilateral triangle `(p, p + (1, 1), p + (0, 1))`. -/
abbrev HexVertex : Type := (ℤ × ℤ) × Bool

/-- Primitive cube root of unity $\omega = e^{2\pi i/3} = -\frac{1}{2} + \frac{\sqrt{3}}{2}i$. -/
def smirnovOmega : ℂ := ⟨-(1 : ℝ) / 2, Real.sqrt 3 / 2⟩

/-- Definitional expansion of `smirnovOmega`. -/
theorem smirnovOmega_def : smirnovOmega = ⟨-(1 : ℝ) / 2, Real.sqrt 3 / 2⟩ := rfl

/-- Real part of `smirnovOmega`. -/
@[simp] theorem re_smirnovOmega : smirnovOmega.re = -(1 : ℝ) / 2 := rfl

/-- Imaginary part of `smirnovOmega`. -/
@[simp] theorem im_smirnovOmega : smirnovOmega.im = Real.sqrt 3 / 2 := rfl

/-- Cyclotomic identity $1 + \omega + \omega^2 = 0$. -/
@[simp] theorem one_add_smirnovOmega_add_sq : 1 + smirnovOmega + smirnovOmega ^ 2 = 0 := by
  apply Complex.ext
  · simp [sq, Complex.mul_re]; nlinarith [sqrt3_sq']
  · simp [sq, Complex.mul_im]; ring

/-- Cube identity $\omega^3 = 1$. -/
@[simp] theorem smirnovOmega_cube : smirnovOmega ^ 3 = 1 := by
  have h := one_add_smirnovOmega_add_sq
  linear_combination (smirnovOmega - 1) * h

/-- Unit modulus $\|\omega\| = 1$. -/
@[simp] theorem norm_smirnovOmega : ‖smirnovOmega‖ = 1 := by
  have hsq : ‖smirnovOmega‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; nlinarith [sqrt3_sq']
  nlinarith [norm_nonneg smirnovOmega]

/-- Complex embedding of a dual hexagonal vertex at unit mesh scale. -/
def hexEmbed : HexVertex → ℂ
  | (p, true) => triangularEmbed p + ⟨(1 : ℝ) / 2, 1 / (2 * Real.sqrt 3)⟩
  | (p, false) => triangularEmbed p + ⟨0, 1 / Real.sqrt 3⟩

/-- Definitional expansion of `hexEmbed` on upward triangles. -/
@[simp] theorem hexEmbed_true (p : ℤ × ℤ) :
    hexEmbed (p, true) = triangularEmbed p + ⟨(1 : ℝ) / 2, 1 / (2 * Real.sqrt 3)⟩ := rfl

/-- Definitional expansion of `hexEmbed` on downward triangles. -/
@[simp] theorem hexEmbed_false (p : ℤ × ℤ) :
    hexEmbed (p, false) = triangularEmbed p + ⟨0, 1 / Real.sqrt 3⟩ := rfl

/-- The three triangular-lattice faces incident to a dual vertex `z`, in counterclockwise order. -/
def hexFace : HexVertex → Fin 3 → ℤ × ℤ
  | (p, true), ⟨0, _⟩ => p + (1, 1)
  | (p, true), ⟨1, _⟩ => p
  | (p, true), ⟨2, _⟩ => p + (1, 0)
  | (p, false), ⟨0, _⟩ => p + (1, 1)
  | (p, false), ⟨1, _⟩ => p + (0, 1)
  | (p, false), ⟨2, _⟩ => p

@[simp] theorem hexFace_true_zero (p : ℤ × ℤ) : hexFace (p, true) 0 = p + (1, 1) := rfl

@[simp] theorem hexFace_true_one (p : ℤ × ℤ) : hexFace (p, true) 1 = p := rfl

@[simp] theorem hexFace_true_two (p : ℤ × ℤ) : hexFace (p, true) 2 = p + (1, 0) := rfl

@[simp] theorem hexFace_false_zero (p : ℤ × ℤ) : hexFace (p, false) 0 = p + (1, 1) := rfl

@[simp] theorem hexFace_false_one (p : ℤ × ℤ) : hexFace (p, false) 1 = p + (0, 1) := rfl

@[simp] theorem hexFace_false_two (p : ℤ × ℤ) : hexFace (p, false) 2 = p := rfl

/-- The three dual neighbors of `z` in counterclockwise order. -/
def hexNeighbor : HexVertex → Fin 3 → HexVertex
  | (p, true), ⟨0, _⟩ => (p + (1, 0), false)
  | (p, true), ⟨1, _⟩ => (p, false)
  | (p, true), ⟨2, _⟩ => (p + (0, -1), false)
  | (p, false), ⟨0, _⟩ => (p, true)
  | (p, false), ⟨1, _⟩ => (p + (0, 1), true)
  | (p, false), ⟨2, _⟩ => (p + (-1, 0), true)

@[simp] theorem hexNeighbor_true_zero (p : ℤ × ℤ) :
    hexNeighbor (p, true) 0 = (p + (1, 0), false) := rfl

@[simp] theorem hexNeighbor_true_one (p : ℤ × ℤ) :
    hexNeighbor (p, true) 1 = (p, false) := rfl

@[simp] theorem hexNeighbor_true_two (p : ℤ × ℤ) :
    hexNeighbor (p, true) 2 = (p + (0, -1), false) := rfl

@[simp] theorem hexNeighbor_false_zero (p : ℤ × ℤ) :
    hexNeighbor (p, false) 0 = (p, true) := rfl

@[simp] theorem hexNeighbor_false_one (p : ℤ × ℤ) :
    hexNeighbor (p, false) 1 = (p + (0, 1), true) := rfl

@[simp] theorem hexNeighbor_false_two (p : ℤ × ℤ) :
    hexNeighbor (p, false) 2 = (p + (-1, 0), true) := rfl

/-- Explicit `hexEmbed` edge vectors from an upward dual vertex. -/
theorem hexEmbed_neighbor_sub_true (p : ℤ × ℤ) :
    (hexEmbed (hexNeighbor (p, true) 0) - hexEmbed (p, true) =
      ⟨(1 : ℝ) / 2, 1 / (2 * Real.sqrt 3)⟩) ∧
    (hexEmbed (hexNeighbor (p, true) 1) - hexEmbed (p, true) =
      ⟨-(1 : ℝ) / 2, 1 / (2 * Real.sqrt 3)⟩) ∧
    (hexEmbed (hexNeighbor (p, true) 2) - hexEmbed (p, true) =
      ⟨0, -(1 / Real.sqrt 3)⟩) := by
  have hne : Real.sqrt 3 ≠ 0 := sqrt3_pos'.ne'
  refine ⟨?_, ?_, ?_⟩
  · apply Complex.ext
    · simp [hexNeighbor]; ring
    · simp [hexNeighbor]; field_simp; ring
  · apply Complex.ext
    · simp [hexNeighbor]; ring
    · simp [hexNeighbor]; field_simp; ring
  · apply Complex.ext
    · simp [hexNeighbor]; ring
    · simp [hexNeighbor]; field_simp; nlinarith [sqrt3_sq']

/-- Explicit `hexEmbed` edge vectors from a downward dual vertex. -/
theorem hexEmbed_neighbor_sub_false (p : ℤ × ℤ) :
    (hexEmbed (hexNeighbor (p, false) 0) - hexEmbed (p, false) =
      ⟨(1 : ℝ) / 2, -(1 / (2 * Real.sqrt 3))⟩) ∧
    (hexEmbed (hexNeighbor (p, false) 1) - hexEmbed (p, false) =
      ⟨0, 1 / Real.sqrt 3⟩) ∧
    (hexEmbed (hexNeighbor (p, false) 2) - hexEmbed (p, false) =
      ⟨-(1 : ℝ) / 2, -(1 / (2 * Real.sqrt 3))⟩) := by
  have hne : Real.sqrt 3 ≠ 0 := sqrt3_pos'.ne'
  refine ⟨?_, ?_, ?_⟩
  · apply Complex.ext
    · simp [hexNeighbor]
    · simp [hexNeighbor]; field_simp; ring
  · apply Complex.ext
    · simp [hexNeighbor]
    · simp [hexNeighbor]; field_simp; nlinarith [sqrt3_sq']
  · apply Complex.ext
    · simp [hexNeighbor]; ring
    · simp [hexNeighbor]; field_simp; ring

/-- Rotating the outgoing dual edge index by `+1` in `Fin 3` multiplies the complex edge vector
by $\omega = e^{2\pi i/3}$. -/
theorem hexEmbed_neighbor_rotate (z : HexVertex) (j : Fin 3) :
    hexEmbed (hexNeighbor z (j + 1)) - hexEmbed z =
      smirnovOmega * (hexEmbed (hexNeighbor z j) - hexEmbed z) := by
  have hne : Real.sqrt 3 ≠ 0 := sqrt3_pos'.ne'
  rcases z with ⟨p, b⟩
  cases b
  · obtain ⟨h0, h1, h2⟩ := hexEmbed_neighbor_sub_false p
    match j with
    | ⟨0, _⟩ =>
      change hexEmbed (hexNeighbor (p, false) 1) - hexEmbed (p, false) =
        smirnovOmega * (hexEmbed (hexNeighbor (p, false) 0) - hexEmbed (p, false))
      rw [h1, h0]
      apply Complex.ext
      · simp [Complex.mul_re]; field_simp; nlinarith [sqrt3_sq']
      · simp [Complex.mul_im]; field_simp; nlinarith [sqrt3_sq']
    | ⟨1, _⟩ =>
      change hexEmbed (hexNeighbor (p, false) 2) - hexEmbed (p, false) =
        smirnovOmega * (hexEmbed (hexNeighbor (p, false) 1) - hexEmbed (p, false))
      rw [h2, h1]
      apply Complex.ext
      · simp [Complex.mul_re]; field_simp
      · simp [Complex.mul_im]; field_simp
    | ⟨2, _⟩ =>
      change hexEmbed (hexNeighbor (p, false) 0) - hexEmbed (p, false) =
        smirnovOmega * (hexEmbed (hexNeighbor (p, false) 2) - hexEmbed (p, false))
      rw [h0, h2]
      apply Complex.ext
      · simp [Complex.mul_re]; field_simp; nlinarith [sqrt3_sq']
      · simp [Complex.mul_im]; field_simp; nlinarith [sqrt3_sq']
  · obtain ⟨h0, h1, h2⟩ := hexEmbed_neighbor_sub_true p
    match j with
    | ⟨0, _⟩ =>
      change hexEmbed (hexNeighbor (p, true) 1) - hexEmbed (p, true) =
        smirnovOmega * (hexEmbed (hexNeighbor (p, true) 0) - hexEmbed (p, true))
      rw [h1, h0]
      apply Complex.ext
      · simp [Complex.mul_re]; field_simp; nlinarith [sqrt3_sq']
      · simp [Complex.mul_im]; field_simp; nlinarith [sqrt3_sq']
    | ⟨1, _⟩ =>
      change hexEmbed (hexNeighbor (p, true) 2) - hexEmbed (p, true) =
        smirnovOmega * (hexEmbed (hexNeighbor (p, true) 1) - hexEmbed (p, true))
      rw [h2, h1]
      apply Complex.ext
      · simp [Complex.mul_re]; field_simp; nlinarith [sqrt3_sq']
      · simp [Complex.mul_im]; field_simp; nlinarith [sqrt3_sq']
    | ⟨2, _⟩ =>
      change hexEmbed (hexNeighbor (p, true) 0) - hexEmbed (p, true) =
        smirnovOmega * (hexEmbed (hexNeighbor (p, true) 2) - hexEmbed (p, true))
      rw [h0, h2]
      apply Complex.ext
      · simp [Complex.mul_re]; field_simp
      · simp [Complex.mul_im]; field_simp

/-- The sum of the three outgoing complex edge vectors at every dual vertex `z` vanishes. -/
theorem sum_hexEmbed_neighbor_sub (z : HexVertex) :
    ∑ j : Fin 3, (hexEmbed (hexNeighbor z j) - hexEmbed z) = 0 := by
  rw [Fin.sum_univ_three]
  have h1 : hexEmbed (hexNeighbor z 1) - hexEmbed z =
      smirnovOmega * (hexEmbed (hexNeighbor z 0) - hexEmbed z) :=
    hexEmbed_neighbor_rotate z 0
  have h2 : hexEmbed (hexNeighbor z 2) - hexEmbed z =
      smirnovOmega ^ 2 * (hexEmbed (hexNeighbor z 0) - hexEmbed z) := by
    rw [show (2 : Fin 3) = 1 + 1 from rfl, hexEmbed_neighbor_rotate z 1, h1, sq, mul_assoc]
  rw [h1, h2, show (hexEmbed (hexNeighbor z 0) - hexEmbed z) +
      smirnovOmega * (hexEmbed (hexNeighbor z 0) - hexEmbed z) +
      smirnovOmega ^ 2 * (hexEmbed (hexNeighbor z 0) - hexEmbed z) =
      (1 + smirnovOmega + smirnovOmega ^ 2) * (hexEmbed (hexNeighbor z 0) - hexEmbed z) by ring,
    one_add_smirnovOmega_add_sq, zero_mul]

/-- Every dual edge has length $1 / \sqrt{3}$. -/
theorem norm_hexEmbed_neighbor_sub (z : HexVertex) (j : Fin 3) :
    ‖hexEmbed (hexNeighbor z j) - hexEmbed z‖ = 1 / Real.sqrt 3 := by
  have h0 : ‖hexEmbed (hexNeighbor z 0) - hexEmbed z‖ = 1 / Real.sqrt 3 := by
    rcases z with ⟨p, b⟩
    cases b
    · obtain ⟨h, -, -⟩ := hexEmbed_neighbor_sub_false p
      rw [h]
      have hsq : ‖(⟨(1 : ℝ) / 2, -(1 / (2 * Real.sqrt 3))⟩ : ℂ)‖ ^ 2 =
          (1 / Real.sqrt 3) ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply, div_pow, one_pow, Real.sq_sqrt (by norm_num)]
        have hne : Real.sqrt 3 ≠ 0 := sqrt3_pos'.ne'
        simp only; field_simp; nlinarith [sqrt3_sq']
      have hpos : 0 ≤ 1 / Real.sqrt 3 := by positivity
      nlinarith [norm_nonneg (⟨(1 : ℝ) / 2, -(1 / (2 * Real.sqrt 3))⟩ : ℂ)]
    · obtain ⟨h, -, -⟩ := hexEmbed_neighbor_sub_true p
      rw [h]
      have hsq : ‖(⟨(1 : ℝ) / 2, 1 / (2 * Real.sqrt 3)⟩ : ℂ)‖ ^ 2 = (1 / Real.sqrt 3) ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply, div_pow, one_pow, Real.sq_sqrt (by norm_num)]
        have hne : Real.sqrt 3 ≠ 0 := sqrt3_pos'.ne'
        simp only; field_simp; nlinarith [sqrt3_sq']
      have hpos : 0 ≤ 1 / Real.sqrt 3 := by positivity
      nlinarith [norm_nonneg (⟨(1 : ℝ) / 2, 1 / (2 * Real.sqrt 3)⟩ : ℂ)]
  match j with
  | ⟨0, _⟩ => exact h0
  | ⟨1, _⟩ =>
    change ‖hexEmbed (hexNeighbor z (0 + 1)) - hexEmbed z‖ = 1 / Real.sqrt 3
    rw [hexEmbed_neighbor_rotate, norm_mul, norm_smirnovOmega, one_mul, h0]
  | ⟨2, _⟩ =>
    change ‖hexEmbed (hexNeighbor z (1 + 1)) - hexEmbed z‖ = 1 / Real.sqrt 3
    rw [hexEmbed_neighbor_rotate, norm_mul, norm_smirnovOmega, one_mul,
      show (1 : Fin 3) = 0 + 1 from rfl, hexEmbed_neighbor_rotate, norm_mul,
      norm_smirnovOmega, one_mul, h0]

/-- Return-index map for reversing a directed dual edge. -/
def hexRevIdx : HexVertex → Fin 3 → Fin 3
  | (_, true), ⟨0, _⟩ => 2
  | (_, true), ⟨1, _⟩ => 0
  | (_, true), ⟨2, _⟩ => 1
  | (_, false), ⟨0, _⟩ => 1
  | (_, false), ⟨1, _⟩ => 2
  | (_, false), ⟨2, _⟩ => 0

@[simp] theorem hexRevIdx_true_zero (p : ℤ × ℤ) : hexRevIdx (p, true) 0 = 2 := rfl

@[simp] theorem hexRevIdx_true_one (p : ℤ × ℤ) : hexRevIdx (p, true) 1 = 0 := rfl

@[simp] theorem hexRevIdx_true_two (p : ℤ × ℤ) : hexRevIdx (p, true) 2 = 1 := rfl

@[simp] theorem hexRevIdx_false_zero (p : ℤ × ℤ) : hexRevIdx (p, false) 0 = 1 := rfl

@[simp] theorem hexRevIdx_false_one (p : ℤ × ℤ) : hexRevIdx (p, false) 1 = 2 := rfl

@[simp] theorem hexRevIdx_false_two (p : ℤ × ℤ) : hexRevIdx (p, false) 2 = 0 := rfl

/-- Reversing a dual edge via `hexRevIdx` returns to the starting dual vertex. -/
@[simp] theorem hexNeighbor_rev (z : HexVertex) (j : Fin 3) :
    hexNeighbor (hexNeighbor z j) (hexRevIdx z j) = z := by
  rcases z with ⟨⟨m, n⟩, b⟩
  cases b <;> fin_cases j <;> simp

/-- Reversing a dual edge swaps the left face `hexFace · j` and right face `hexFace · (j + 2)`. -/
theorem hexFace_rev_left_right (z : HexVertex) (j : Fin 3) :
    hexFace (hexNeighbor z j) (hexRevIdx z j) = hexFace z (j + 2) ∧
    hexFace (hexNeighbor z j) (hexRevIdx z j + 2) = hexFace z j := by
  rcases z with ⟨⟨m, n⟩, b⟩
  cases b <;> fin_cases j <;> simp

/-- The dual hexagonal graph on `HexVertex`. -/
def hexGraph : SimpleGraph HexVertex where
  Adj z w := ∃ j : Fin 3, hexNeighbor z j = w
  symm := ⟨fun z w ⟨j, hj⟩ ↦ ⟨hexRevIdx z j, hj ▸ hexNeighbor_rev z j⟩⟩
  loopless := ⟨fun z ⟨j, hj⟩ ↦ by
    have h := congrArg Prod.snd hj
    rcases z with ⟨p, b⟩
    cases b <;> fin_cases j <;> simp at h⟩

/-- Adjacency characterization for `hexGraph`. -/
@[simp] theorem hexGraph_adj (z w : HexVertex) :
    hexGraph.Adj z w ↔ ∃ j : Fin 3, hexNeighbor z j = w := Iff.rfl

/-- Every incident face of `z` contains `hexEmbed z` in its unit Voronoi cell. -/
theorem hexEmbed_mem_voronoi_hexFace (z : HexVertex) (j : Fin 3) :
    hexEmbed z ∈ triangularVoronoiCell 1 (hexFace z j) := by
  have htrans : hexEmbed z - triangularEmbed (hexFace z j) ∈ triangularVoronoiCell 1 0 := by
    rw [mem_triangularVoronoiCell_one_zero_iff]
    intro u hu
    rw [SimpleGraph.triangularNeighbors_def] at hu
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.fst_zero, Prod.snd_zero, zero_add,
      zero_sub] at hu
    have hne : Real.sqrt 3 ≠ 0 := sqrt3_pos'.ne'
    rcases z with ⟨p, b⟩
    cases b <;> fin_cases j <;>
    · rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;>
      · simp only [hexEmbed_true, hexEmbed_false, hexFace, triangularEmbed_add,
          sub_re, sub_im, add_re, add_im, re_triangularEmbed, im_triangularEmbed,
          Int.cast_one, Int.cast_zero, Int.cast_neg]
        field_simp
        rw [Real.sq_sqrt (by norm_num)]
        linarith
  have h := (mem_triangularVoronoiCell_add 1 0 (hexFace z j)
    (hexEmbed z - triangularEmbed (hexFace z j))).mpr htrans
  simpa using h

/-- `hexEmbed` is injective on `HexVertex`. -/
theorem hexEmbed_injective : Function.Injective hexEmbed := by
  rintro ⟨p, b₁⟩ ⟨q, b₂⟩ h
  have him := congrArg Complex.im h
  have hre := congrArg Complex.re h
  have hne : Real.sqrt 3 ≠ 0 := sqrt3_pos'.ne'
  cases b₁ <;> cases b₂
  · simp only [hexEmbed_false, add_re, add_im, re_triangularEmbed, im_triangularEmbed] at hre him
    have h2 : (p.2 : ℝ) = (q.2 : ℝ) := mul_left_cancel₀ (by positivity : Real.sqrt 3 / 2 ≠ 0)
      (by linarith)
    have h1 : (p.1 : ℝ) = (q.1 : ℝ) := by linarith
    exact Prod.ext (Prod.ext (Int.cast_injective h1) (Int.cast_injective h2)) rfl
  · exfalso
    simp only [hexEmbed_false, hexEmbed_true, add_im, im_triangularEmbed] at him
    have h3 : (3 : ℝ) * ((p.2 : ℝ) - (q.2 : ℝ)) = -1 := by
      have hm := congrArg (· * (2 * Real.sqrt 3)) him
      field_simp at hm
      nlinarith [sqrt3_sq']
    have hint : (3 : ℤ) * (p.2 - q.2) = -1 := by exact_mod_cast h3
    omega
  · exfalso
    simp only [hexEmbed_false, hexEmbed_true, add_im, im_triangularEmbed] at him
    have h3 : (3 : ℝ) * ((p.2 : ℝ) - (q.2 : ℝ)) = 1 := by
      have hm := congrArg (· * (2 * Real.sqrt 3)) him
      field_simp at hm
      nlinarith [sqrt3_sq']
    have hint : (3 : ℤ) * (p.2 - q.2) = 1 := by exact_mod_cast h3
    omega
  · simp only [hexEmbed_true, add_re, add_im, re_triangularEmbed, im_triangularEmbed] at hre him
    have h2 : (p.2 : ℝ) = (q.2 : ℝ) := mul_left_cancel₀ (by positivity : Real.sqrt 3 / 2 ≠ 0)
      (by linarith)
    have h1 : (p.1 : ℝ) = (q.1 : ℝ) := by linarith
    exact Prod.ext (Prod.ext (Int.cast_injective h1) (Int.cast_injective h2)) rfl

end DualHexLattice

end ProbabilityTheory
