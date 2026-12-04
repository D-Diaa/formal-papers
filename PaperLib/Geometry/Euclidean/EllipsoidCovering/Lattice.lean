module

public import PaperLib.Geometry.Euclidean.EllipsoidCovering.Inscribed

import Mathlib.Algebra.Order.Floor.Ring

/-!
# Rectangular, Staggered Hexagonal, and Cuboidal Ellipsoid Lattice Coverings

Periodic lattice coverings of $\mathbb{R}^2$ and $\mathbb{R}^3$ by translates of axis-aligned
ellipses and ellipsoids, together with reference-ellipsoid monotonicity for finite semi-axis
families, proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.EuclideanGeometry.rectGridCenter`: center of the $(m, n)$-th translate in the planar
  rectangular covering lattice with step sizes $\sqrt{2} a$ and $\sqrt{2} b$.
* `PaperLib.EuclideanGeometry.staggeredEvenCenter`,
  `PaperLib.EuclideanGeometry.staggeredOddCenter`: unshifted and half-period shifted centers in
  the planar staggered hexagonal lattice with step sizes $3 a$ and $\sqrt{3} b$.
* `PaperLib.EuclideanGeometry.cuboidGridCenter`: center of the $(m, n, k)$-th translate in the
  three-dimensional cuboidal covering lattice with step sizes $\frac{2}{\sqrt{3}} a$,
  $\frac{2}{\sqrt{3}} b$, and $\frac{2}{\sqrt{3}} d$.
* `PaperLib.EuclideanGeometry.refSemiAxis`: minimum semi-axis $\min_{s \in S} f(s)$ over a
  nonempty finite index set $S$.

## Main results

* `PaperLib.EuclideanGeometry.exists_mem_axisEllipse_rectGrid`,
  `PaperLib.EuclideanGeometry.rectGrid_covolume`,
  `PaperLib.EuclideanGeometry.rectGrid_optimal_covolume`: full planar covering, covolume $2 a b$,
  and optimality of the rectangular covering lattice among axis-aligned rectangular grids.
* `PaperLib.EuclideanGeometry.exists_mem_axisEllipse_staggeredGrid`,
  `PaperLib.EuclideanGeometry.staggeredGrid_covolume`,
  `PaperLib.EuclideanGeometry.rectGrid_covolume_div_staggeredGrid`: full planar covering by the
  staggered hexagonal lattice, fundamental covolume $\frac{3\sqrt{3}}{2} a b$, and covolume ratio
  $\frac{4}{3\sqrt{3}} < 1$.
* `PaperLib.EuclideanGeometry.exists_mem_ellipsoid3D_cuboidGrid`,
  `PaperLib.EuclideanGeometry.cuboidGrid_covolume`,
  `PaperLib.EuclideanGeometry.cuboidGrid_optimal_covolume`: full $\mathbb{R}^3$ cuboidal
  covering, covolume $\frac{8}{3\sqrt{3}} a b d$, and cuboidal grid optimality.
* `PaperLib.EuclideanGeometry.refSemiAxis_le`, `PaperLib.EuclideanGeometry.refSemiAxis_pos`,
  `PaperLib.EuclideanGeometry.refSemiAxis_le_refSemiAxis`,
  `PaperLib.EuclideanGeometry.ellipsoid3D_quad_le_of_le`,
  `PaperLib.EuclideanGeometry.ellipsoid3D_subset_of_le`,
  `PaperLib.EuclideanGeometry.exists_mem_ellipsoid3D_refFamily`: reference-ellipsoid monotonicity
  and spatially varying finite-family covering in $\mathbb{R}^3$.

## References

* J. H. Conway and N. J. A. Sloane, *Sphere Packings, Lattices and Groups*, 3rd ed., Springer,
  1999, `doi:10.1007/978-1-4757-6568-7`.
* R. Schneider, *Convex Bodies: The Brunn–Minkowski Theory*, 2nd ed., Cambridge University Press,
  2013, `doi:10.1017/cbo9781139003858`.
* B. Grünbaum and G. C. Shephard, *Tilings by Regular Polygons*, Mathematics Magazine **50**
  (1977), 227–247, `doi:10.1080/0025570x.1977.11976655`.
* P. Delsarte, J. M. Goethals, and J. J. Seidel, *Spherical codes and designs*, Geometriae
  Dedicata **6** (1977), 363–388, `doi:10.1007/bf03187604`.
-/

public section

open EuclideanGeometry

namespace PaperLib.EuclideanGeometry

/-! ### Internal Rounding and Separation Helpers -/

private lemma abs_sub_int_floor_mul_le {t h : ℝ} (hh : 0 < h) :
    |t - (⌊t / h + 1 / 2⌋ : ℝ) * h| ≤ h / 2 := by
  set k : ℤ := ⌊t / h + 1 / 2⌋
  have hlo : (k : ℝ) ≤ t / h + 1 / 2 := Int.floor_le (t / h + 1 / 2)
  have hhi : t / h + 1 / 2 < (k : ℝ) + 1 := Int.lt_floor_add_one (t / h + 1 / 2)
  have hlo' : (k : ℝ) * h ≤ t + h / 2 := by
    have hmul := mul_le_mul_of_nonneg_right hlo hh.le
    have hrhs : (t / h + 1 / 2) * h = t + h / 2 := by field_simp [hh.ne']
    linarith
  have hhi' : t + h / 2 < ((k : ℝ) + 1) * h := by
    have hmul := mul_lt_mul_of_pos_right hhi hh
    have hlhs : (t / h + 1 / 2) * h = t + h / 2 := by field_simp [hh.ne']
    linarith
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma abs_sub_coord_le_of_div_two {x c₀ g step half : ℝ} (hstep : 0 < step)
    (hhalf : step / 2 = half) (hg : g = c₀ + (⌊(x - c₀) / step + 1 / 2⌋ : ℝ) * step) :
    |x - g| ≤ half := by
  have hdiff : x - g = (x - c₀) - (⌊(x - c₀) / step + 1 / 2⌋ : ℝ) * step := by linarith
  rw [hdiff, ← hhalf]
  exact abs_sub_int_floor_mul_le hstep

private lemma half_le_abs_half_sub_int (m : ℤ) : (1 / 2 : ℝ) ≤ |1 / 2 - (m : ℝ)| := by
  rcases le_or_gt m 0 with hm | hm
  · have hm' : (m : ℝ) ≤ 0 := Int.cast_nonpos.mpr hm
    rw [abs_of_nonneg (by linarith)]
    linarith
  · have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
    rw [abs_of_nonpos (by linarith)]
    linarith

private lemma half_sq_le_half_sub_int_mul_sq (t : ℝ) (m : ℤ) :
    (t / 2) ^ 2 ≤ (t / 2 - (m : ℝ) * t) ^ 2 := by
  have hge := half_le_abs_half_sub_int m
  have hsq : (1 / 2 : ℝ) ^ 2 ≤ (1 / 2 - (m : ℝ)) ^ 2 := by
    rw [← sq_abs (1 / 2 - (m : ℝ))]
    exact pow_le_pow_left₀ (by norm_num) hge 2
  have hid : (t / 2 - (m : ℝ) * t) ^ 2 = t ^ 2 * (1 / 2 - (m : ℝ)) ^ 2 := by ring
  have hlhs : (t / 2) ^ 2 = t ^ 2 * (1 / 2 : ℝ) ^ 2 := by ring
  rw [hlhs, hid]
  exact mul_le_mul_of_nonneg_left hsq (sq_nonneg t)

private lemma div_two_eq_div_sqrt2_iff (x r : ℝ) :
    x / 2 = r / Real.sqrt 2 ↔ x = Real.sqrt 2 * r := by
  have hsqrt2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsqrt2_ne : Real.sqrt 2 ≠ 0 := by positivity
  rw [div_eq_div_iff (by norm_num) hsqrt2_ne]
  constructor <;> intro h
  · have h2 : 2 * x = 2 * (Real.sqrt 2 * r) := by
      linear_combination Real.sqrt 2 * h - x * hsqrt2_sq
    linarith
  · linear_combination Real.sqrt 2 * h + r * hsqrt2_sq

private lemma div_two_eq_div_sqrt3_iff (x r : ℝ) :
    x / 2 = r / Real.sqrt 3 ↔ x = 2 / Real.sqrt 3 * r := by
  rw [div_eq_iff (by norm_num)]
  have hmul : r / Real.sqrt 3 * 2 = 2 / Real.sqrt 3 * r := by ring
  rw [hmul]

private lemma sq_add_sq_le_one_of_linear_sep {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hβ_ub : β ≤ Real.sqrt 3 / 2) (hsep : 3 * α + Real.sqrt 3 * β ≤ 3) :
    α ^ 2 + β ^ 2 ≤ 1 := by
  have hsqrt3_pos : 0 < Real.sqrt 3 := by positivity
  have hsqrt3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hα_le : α ≤ 1 - β / Real.sqrt 3 := by
    rw [le_sub_iff_add_le]
    have hmul : Real.sqrt 3 * (α + β / Real.sqrt 3) ≤ Real.sqrt 3 * 1 := by
      have hlhs : Real.sqrt 3 * (α + β / Real.sqrt 3) = Real.sqrt 3 * α + β := by
        field_simp [hsqrt3_pos.ne']
      have h3 : 3 * α = Real.sqrt 3 * (Real.sqrt 3 * α) := by
        linear_combination -α * hsqrt3_sq
      nlinarith [h3]
    exact le_of_mul_le_mul_left hmul hsqrt3_pos
  have hα_sq : α ^ 2 ≤ (1 - β / Real.sqrt 3) ^ 2 :=
    pow_le_pow_left₀ hα hα_le 2
  have hid : (1 - β / Real.sqrt 3) ^ 2 + β ^ 2 =
      1 - (4 / 3) * β * (Real.sqrt 3 / 2 - β) := by
    field_simp [hsqrt3_pos.ne']
    nlinarith
  have hrem : 0 ≤ (4 / 3) * β * (Real.sqrt 3 / 2 - β) :=
    mul_nonneg (mul_nonneg (by norm_num) hβ) (sub_nonneg.mpr hβ_ub)
  linarith

private lemma sq_div_sq_le_of_pos_le {t r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr : r₁ ≤ r₂) :
    t ^ 2 / r₂ ^ 2 ≤ t ^ 2 / r₁ ^ 2 :=
  div_le_div_of_nonneg_left (sq_nonneg t) (sq_pos_of_pos hr₁) (pow_le_pow_left₀ hr₁.le hr 2)

/-! ### Planar Rectangular Elliptic Lattice Covering -/

section RectangularLattice

/-- Center of the $(m, n)$-th translate in the planar rectangular covering grid centered at $c$
with step sizes $\sqrt{2} a$ and $\sqrt{2} b$. -/
@[expose]
noncomputable def rectGridCenter (c : EuclideanSpace ℝ (Fin 2)) (a b : ℝ) (m n : ℤ) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![c 0 + (m : ℝ) * (Real.sqrt 2 * a), c 1 + (n : ℝ) * (Real.sqrt 2 * b)]

/-- Definitional unfolding lemma for `rectGridCenter`. -/
theorem rectGridCenter_def (c : EuclideanSpace ℝ (Fin 2)) (a b : ℝ) (m n : ℤ) :
    rectGridCenter c a b m n =
      WithLp.toLp 2 ![c 0 + (m : ℝ) * (Real.sqrt 2 * a), c 1 + (n : ℝ) * (Real.sqrt 2 * b)] :=
  rfl

/-- Coordinate evaluation lemma for `rectGridCenter`. -/
@[simp]
theorem rectGridCenter_apply (c : EuclideanSpace ℝ (Fin 2)) (a b : ℝ) (m n : ℤ) (i : Fin 2) :
    rectGridCenter c a b m n i =
      ![c 0 + (m : ℝ) * (Real.sqrt 2 * a), c 1 + (n : ℝ) * (Real.sqrt 2 * b)] i :=
  rfl

/-- Planar rectangular grid covering: for every center $c \in \mathbb{R}^2$, point
$p \in \mathbb{R}^2$, and positive semi-axes $a, b > 0$, there exist $m, n \in \mathbb{Z}$ such
that $p \in \mathrm{axisEllipse}(\mathrm{rectGridCenter}(c, a, b, m, n), a, b)$. -/
theorem exists_mem_axisEllipse_rectGrid (c p : EuclideanSpace ℝ (Fin 2)) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) :
    ∃ m n : ℤ, p ∈ axisEllipse (rectGridCenter c a b m n) a b := by
  have hdx : 0 < Real.sqrt 2 * a := by positivity
  have hdy : 0 < Real.sqrt 2 * b := by positivity
  set m : ℤ := ⌊(p 0 - c 0) / (Real.sqrt 2 * a) + 1 / 2⌋
  set n : ℤ := ⌊(p 1 - c 1) / (Real.sqrt 2 * b) + 1 / 2⌋
  have hsqrt2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsqrt2_ne : Real.sqrt 2 ≠ 0 := by positivity
  have hx : |p 0 - rectGridCenter c a b m n 0| ≤ a / Real.sqrt 2 :=
    abs_sub_coord_le_of_div_two hdx (by field_simp [hsqrt2_ne]; nlinarith)
      (by simp only [rectGridCenter_apply]; rfl)
  have hy : |p 1 - rectGridCenter c a b m n 1| ≤ b / Real.sqrt 2 :=
    abs_sub_coord_le_of_div_two hdy (by field_simp [hsqrt2_ne]; nlinarith)
      (by simp only [rectGridCenter_apply]; rfl)
  have hmem := mem_axisEllipse_of_abs_le_optimalRect ha hb hx hy
  refine ⟨m, n, ?_⟩
  rw [mem_axisEllipse_iff] at hmem ⊢
  simpa using hmem

/-- Fundamental covolume of the planar rectangular elliptic lattice:
$(\sqrt{2} a)(\sqrt{2} b) = 2 a b$. -/
theorem rectGrid_covolume (a b : ℝ) : (Real.sqrt 2 * a) * (Real.sqrt 2 * b) = 2 * a * b := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  calc
    (Real.sqrt 2 * a) * (Real.sqrt 2 * b) = Real.sqrt 2 ^ 2 * a * b := by ring
    _ = 2 * a * b := by rw [hsq]

/-- Optimality of the rectangular grid step sizes $(\sqrt{2} a, \sqrt{2} b)$: if $\delta_x,
\delta_y > 0$ are such that $(\delta_x / 2, \delta_y / 2)$ is covered by some translate
$(m \delta_x, n \delta_y)$ of `axisEllipse 0 a b` ($a, b > 0$), then $\delta_x \delta_y \le 2 a b$,
with equality if and only if $\delta_x = \sqrt{2} a$ and $\delta_y = \sqrt{2} b$. -/
theorem rectGrid_optimal_covolume {a b dx dy : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hdx : 0 < dx) (hdy : 0 < dy)
    (hcov : ∃ m n : ℤ,
      WithLp.toLp 2 ![dx / 2, dy / 2] ∈
        axisEllipse (WithLp.toLp 2 ![(m : ℝ) * dx, (n : ℝ) * dy]) a b) :
    dx * dy ≤ 2 * a * b ∧
      (dx * dy = 2 * a * b ↔ dx = Real.sqrt 2 * a ∧ dy = Real.sqrt 2 * b) := by
  obtain ⟨m, n, hm⟩ := hcov
  rw [mem_axisEllipse_iff] at hm
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one] at hm
  have hdivx : (dx / 2) ^ 2 / a ^ 2 ≤ (dx / 2 - (m : ℝ) * dx) ^ 2 / a ^ 2 :=
    div_le_div_of_nonneg_right (half_sq_le_half_sub_int_mul_sq dx m) (sq_nonneg a)
  have hdivy : (dy / 2) ^ 2 / b ^ 2 ≤ (dy / 2 - (n : ℝ) * dy) ^ 2 / b ^ 2 :=
    div_le_div_of_nonneg_right (half_sq_le_half_sub_int_mul_sq dy n) (sq_nonneg b)
  have hmem0 : WithLp.toLp 2 ![dx / 2, dy / 2] ∈ axisEllipse 0 a b := by
    rw [mem_axisEllipse_iff]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.zero_apply, sub_zero]
    linarith
  have harea_le := rect_area_le_of_mem_axisEllipse ha hb (by positivity) (by positivity) hmem0
  have harea_eq := rect_area_eq_iff_of_mem_axisEllipse ha hb (by positivity) (by positivity) hmem0
  have hprod : 4 * (dx / 2) * (dy / 2) = dx * dy := by ring
  rw [hprod] at harea_le harea_eq
  refine ⟨harea_le, harea_eq.trans ?_⟩
  exact and_congr (div_two_eq_div_sqrt2_iff dx a) (div_two_eq_div_sqrt2_iff dy b)

end RectangularLattice

/-! ### Planar Staggered Hexagonal Elliptic Lattice Covering -/

section StaggeredLattice

/-- Center of the $(m, n)$-th translate in the unshifted sublattice of the planar staggered
hexagonal covering grid centered at $c$ with step sizes $3 a$ and $\sqrt{3} b$. -/
@[expose]
noncomputable def staggeredEvenCenter (c : EuclideanSpace ℝ (Fin 2)) (a b : ℝ) (m n : ℤ) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![c 0 + (m : ℝ) * (3 * a), c 1 + (n : ℝ) * (Real.sqrt 3 * b)]

/-- Definitional unfolding lemma for `staggeredEvenCenter`. -/
theorem staggeredEvenCenter_def (c : EuclideanSpace ℝ (Fin 2)) (a b : ℝ) (m n : ℤ) :
    staggeredEvenCenter c a b m n =
      WithLp.toLp 2 ![c 0 + (m : ℝ) * (3 * a), c 1 + (n : ℝ) * (Real.sqrt 3 * b)] :=
  rfl

/-- Coordinate evaluation lemma for `staggeredEvenCenter`. -/
@[simp]
theorem staggeredEvenCenter_apply (c : EuclideanSpace ℝ (Fin 2)) (a b : ℝ) (m n : ℤ)
    (i : Fin 2) :
    staggeredEvenCenter c a b m n i =
      ![c 0 + (m : ℝ) * (3 * a), c 1 + (n : ℝ) * (Real.sqrt 3 * b)] i :=
  rfl

/-- Center of the $(m, n)$-th translate in the half-period shifted sublattice of the planar
staggered hexagonal covering grid centered at $c$ with step sizes $3 a$ and $\sqrt{3} b$. -/
@[expose]
noncomputable def staggeredOddCenter (c : EuclideanSpace ℝ (Fin 2)) (a b : ℝ) (m n : ℤ) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2
    ![c 0 + ((m : ℝ) + 1 / 2) * (3 * a), c 1 + ((n : ℝ) + 1 / 2) * (Real.sqrt 3 * b)]

/-- Definitional unfolding lemma for `staggeredOddCenter`. -/
theorem staggeredOddCenter_def (c : EuclideanSpace ℝ (Fin 2)) (a b : ℝ) (m n : ℤ) :
    staggeredOddCenter c a b m n =
      WithLp.toLp 2
        ![c 0 + ((m : ℝ) + 1 / 2) * (3 * a), c 1 + ((n : ℝ) + 1 / 2) * (Real.sqrt 3 * b)] :=
  rfl

/-- Coordinate evaluation lemma for `staggeredOddCenter`. -/
@[simp]
theorem staggeredOddCenter_apply (c : EuclideanSpace ℝ (Fin 2)) (a b : ℝ) (m n : ℤ)
    (i : Fin 2) :
    staggeredOddCenter c a b m n i =
      ![c 0 + ((m : ℝ) + 1 / 2) * (3 * a), c 1 + ((n : ℝ) + 1 / 2) * (Real.sqrt 3 * b)] i :=
  rfl

/-- Planar staggered hexagonal lattice covering: for every center $c \in \mathbb{R}^2$, point
$p \in \mathbb{R}^2$, and positive semi-axes $a, b > 0$, there exist $m, n \in \mathbb{Z}$ such
that $p$ lies in `axisEllipse (staggeredEvenCenter c a b m n) a b` or in
`axisEllipse (staggeredOddCenter c a b m n) a b`. -/
theorem exists_mem_axisEllipse_staggeredGrid (c p : EuclideanSpace ℝ (Fin 2)) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) :
    ∃ m n : ℤ,
      p ∈ axisEllipse (staggeredEvenCenter c a b m n) a b ∨
        p ∈ axisEllipse (staggeredOddCenter c a b m n) a b := by
  -- Step 1: Normalize coordinates by semi-axes and reduce modulo the fundamental cell
  -- $[0, 3) \times [0, \sqrt{3})$.
  have hsqrt3_pos : 0 < Real.sqrt 3 := by positivity
  have hsqrt3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  set u : ℝ := (p 0 - c 0) / a
  set v : ℝ := (p 1 - c 1) / b
  set m₀ : ℤ := ⌊u / 3⌋
  set n₀ : ℤ := ⌊v / Real.sqrt 3⌋
  set r : ℝ := u - 3 * (m₀ : ℝ)
  set s : ℝ := v - Real.sqrt 3 * (n₀ : ℝ)
  have hr_nonneg : 0 ≤ r := by
    have hle : (m₀ : ℝ) ≤ u / 3 := Int.floor_le (u / 3)
    dsimp [r]
    linarith
  have hr_lt : r < 3 := by
    have hlt : u / 3 < (m₀ : ℝ) + 1 := Int.lt_floor_add_one (u / 3)
    dsimp [r]
    linarith
  have hs_nonneg : 0 ≤ s := by
    have hle : (n₀ : ℝ) ≤ v / Real.sqrt 3 := Int.floor_le (v / Real.sqrt 3)
    have hmul : (n₀ : ℝ) * Real.sqrt 3 ≤ v := (le_div_iff₀ hsqrt3_pos).mp hle
    dsimp [s]
    linarith
  have hs_lt : s < Real.sqrt 3 := by
    have hlt : v / Real.sqrt 3 < (n₀ : ℝ) + 1 := Int.lt_floor_add_one (v / Real.sqrt 3)
    have hmul : v < ((n₀ : ℝ) + 1) * Real.sqrt 3 := (div_lt_iff₀ hsqrt3_pos).mp hlt
    dsimp [s]
    linarith
  -- Step 2: Fold $(r, s)$ into the quarter-cell $[0, 3/2] \times [0, \sqrt{3}/2]$.
  set r' : ℝ := if r ≤ 3 / 2 then r else 3 - r
  set dm : ℤ := if r ≤ 3 / 2 then 0 else 1
  set s' : ℝ := if s ≤ Real.sqrt 3 / 2 then s else Real.sqrt 3 - s
  set dn : ℤ := if s ≤ Real.sqrt 3 / 2 then 0 else 1
  have hr'_nonneg : 0 ≤ r' := by dsimp [r']; split_ifs <;> linarith
  have hr'_ub : r' ≤ 3 / 2 := by dsimp [r']; split_ifs <;> linarith
  have hs'_nonneg : 0 ≤ s' := by dsimp [s']; split_ifs <;> linarith
  have hs'_ub : s' ≤ Real.sqrt 3 / 2 := by dsimp [s']; split_ifs <;> linarith
  have hpu : p 0 - c 0 = a * u := by dsimp [u]; field_simp [ha.ne']
  have hpv : p 1 - c 1 = b * v := by dsimp [v]; field_simp [hb.ne']
  -- Step 3: Split along the diagonal separator $3 r' + \sqrt{3} s' = 3$ between even and odd
  -- sublattice translates.
  by_cases hsep : 3 * r' + Real.sqrt 3 * s' ≤ 3
  · refine ⟨m₀ + dm, n₀ + dn, Or.inl ?_⟩
    rw [mem_axisEllipse_iff]
    have hterm0 :
        (p 0 - staggeredEvenCenter c a b (m₀ + dm) (n₀ + dn) 0) ^ 2 / a ^ 2 = r' ^ 2 := by
      simp only [staggeredEvenCenter_apply, Matrix.cons_val_zero, Int.cast_add]
      have hdiff0 : p 0 - (c 0 + ((m₀ : ℝ) + (dm : ℝ)) * (3 * a)) =
          a * (r - 3 * (dm : ℝ)) := by
        dsimp [r]
        linear_combination hpu
      rw [hdiff0, mul_pow, mul_div_cancel_left₀ _ (pow_ne_zero 2 ha.ne')]
      dsimp [r', dm]
      split_ifs <;> ring
    have hterm1 :
        (p 1 - staggeredEvenCenter c a b (m₀ + dm) (n₀ + dn) 1) ^ 2 / b ^ 2 = s' ^ 2 := by
      simp only [staggeredEvenCenter_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
        Int.cast_add]
      have hdiff1 : p 1 - (c 1 + ((n₀ : ℝ) + (dn : ℝ)) * (Real.sqrt 3 * b)) =
          b * (s - Real.sqrt 3 * (dn : ℝ)) := by
        dsimp [s]
        linear_combination hpv
      rw [hdiff1, mul_pow, mul_div_cancel_left₀ _ (pow_ne_zero 2 hb.ne')]
      dsimp [s', dn]
      split_ifs <;> ring
    rw [hterm0, hterm1]
    exact sq_add_sq_le_one_of_linear_sep hr'_nonneg hs'_nonneg hs'_ub hsep
  · push Not at hsep
    refine ⟨m₀, n₀, Or.inr ?_⟩
    rw [mem_axisEllipse_iff]
    have hterm0 :
        (p 0 - staggeredOddCenter c a b m₀ n₀ 0) ^ 2 / a ^ 2 = (3 / 2 - r') ^ 2 := by
      simp only [staggeredOddCenter_apply, Matrix.cons_val_zero]
      have hdiff0 : p 0 - (c 0 + ((m₀ : ℝ) + 1 / 2) * (3 * a)) = a * (r - 3 / 2) := by
        dsimp [r]
        linear_combination hpu
      rw [hdiff0, mul_pow, mul_div_cancel_left₀ _ (pow_ne_zero 2 ha.ne')]
      dsimp [r']
      split_ifs <;> ring
    have hterm1 :
        (p 1 - staggeredOddCenter c a b m₀ n₀ 1) ^ 2 / b ^ 2 = (Real.sqrt 3 / 2 - s') ^ 2 := by
      simp only [staggeredOddCenter_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
      have hdiff1 : p 1 - (c 1 + ((n₀ : ℝ) + 1 / 2) * (Real.sqrt 3 * b)) =
          b * (s - Real.sqrt 3 / 2) := by
        dsimp [s]
        linear_combination hpv
      rw [hdiff1, mul_pow, mul_div_cancel_left₀ _ (pow_ne_zero 2 hb.ne')]
      dsimp [s']
      split_ifs <;> ring
    have hsep' : 3 * (3 / 2 - r') + Real.sqrt 3 * (Real.sqrt 3 / 2 - s') ≤ 3 := by
      linarith [hsqrt3_sq]
    rw [hterm0, hterm1]
    exact sq_add_sq_le_one_of_linear_sep (by linarith) (by linarith) (by linarith) hsep'

/-- Fundamental covolume of the planar staggered hexagonal lattice:
$\frac{(3 a)(\sqrt{3} b)}{2} = \frac{3\sqrt{3}}{2} a b$. -/
theorem staggeredGrid_covolume (a b : ℝ) :
    ((3 * a) * (Real.sqrt 3 * b)) / 2 = (3 * Real.sqrt 3 / 2) * a * b := by
  ring

/-- Covolume ratio of the planar rectangular grid relative to the staggered hexagonal lattice:
$\frac{2 a b}{\frac{3\sqrt{3}}{2} a b} = \frac{4}{3\sqrt{3}} < 1$ for $a, b \ne 0$. -/
theorem rectGrid_covolume_div_staggeredGrid {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (2 * a * b) / ((3 * Real.sqrt 3 / 2) * a * b) = 4 / (3 * Real.sqrt 3) ∧
      4 / (3 * Real.sqrt 3) < 1 := by
  have hsqrt3_ne : Real.sqrt 3 ≠ 0 := by positivity
  refine ⟨by field_simp [ha, hb, hsqrt3_ne]; ring, ?_⟩
  rw [div_lt_one (by positivity)]
  have hsq : (4 : ℝ) ^ 2 < (3 * Real.sqrt 3) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  exact (sq_lt_sq₀ (by norm_num) (by positivity)).mp hsq

end StaggeredLattice

/-! ### 3D Cuboidal Ellipsoid Covering and Reference-Ellipsoid Monotonicity -/

section CuboidalAndReferenceLattice

/-- Center of the $(m, n, k)$-th translate in the three-dimensional cuboidal covering grid
centered at $c$ with step sizes $\frac{2}{\sqrt{3}} a$, $\frac{2}{\sqrt{3}} b$, and
$\frac{2}{\sqrt{3}} d$. -/
@[expose]
noncomputable def cuboidGridCenter (c : EuclideanSpace ℝ (Fin 3)) (a b d : ℝ) (m n k : ℤ) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2
    ![c 0 + (m : ℝ) * (2 / Real.sqrt 3 * a), c 1 + (n : ℝ) * (2 / Real.sqrt 3 * b),
      c 2 + (k : ℝ) * (2 / Real.sqrt 3 * d)]

/-- Definitional unfolding lemma for `cuboidGridCenter`. -/
theorem cuboidGridCenter_def (c : EuclideanSpace ℝ (Fin 3)) (a b d : ℝ) (m n k : ℤ) :
    cuboidGridCenter c a b d m n k =
      WithLp.toLp 2
        ![c 0 + (m : ℝ) * (2 / Real.sqrt 3 * a), c 1 + (n : ℝ) * (2 / Real.sqrt 3 * b),
          c 2 + (k : ℝ) * (2 / Real.sqrt 3 * d)] :=
  rfl

/-- Coordinate evaluation lemma for `cuboidGridCenter`. -/
@[simp]
theorem cuboidGridCenter_apply (c : EuclideanSpace ℝ (Fin 3)) (a b d : ℝ) (m n k : ℤ)
    (i : Fin 3) :
    cuboidGridCenter c a b d m n k i =
      ![c 0 + (m : ℝ) * (2 / Real.sqrt 3 * a), c 1 + (n : ℝ) * (2 / Real.sqrt 3 * b),
        c 2 + (k : ℝ) * (2 / Real.sqrt 3 * d)] i :=
  rfl

/-- Three-dimensional cuboidal grid covering: for every center $c \in \mathbb{R}^3$, point
$p \in \mathbb{R}^3$, and positive semi-axes $a, b, d > 0$, there exist $m, n, k \in \mathbb{Z}$
such that $p \in \mathrm{ellipsoid3D}(\mathrm{cuboidGridCenter}(c, a, b, d, m, n, k), a, b, d)$. -/
theorem exists_mem_ellipsoid3D_cuboidGrid (c p : EuclideanSpace ℝ (Fin 3)) {a b d : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) :
    ∃ m n k : ℤ, p ∈ ellipsoid3D (cuboidGridCenter c a b d m n k) a b d := by
  have hdx : 0 < 2 / Real.sqrt 3 * a := by positivity
  have hdy : 0 < 2 / Real.sqrt 3 * b := by positivity
  have hdz : 0 < 2 / Real.sqrt 3 * d := by positivity
  set m : ℤ := ⌊(p 0 - c 0) / (2 / Real.sqrt 3 * a) + 1 / 2⌋
  set n : ℤ := ⌊(p 1 - c 1) / (2 / Real.sqrt 3 * b) + 1 / 2⌋
  set k : ℤ := ⌊(p 2 - c 2) / (2 / Real.sqrt 3 * d) + 1 / 2⌋
  have hx : |p 0 - cuboidGridCenter c a b d m n k 0| ≤ a / Real.sqrt 3 :=
    abs_sub_coord_le_of_div_two hdx (by ring) (by simp only [cuboidGridCenter_apply]; rfl)
  have hy : |p 1 - cuboidGridCenter c a b d m n k 1| ≤ b / Real.sqrt 3 :=
    abs_sub_coord_le_of_div_two hdy (by ring) (by simp only [cuboidGridCenter_apply]; rfl)
  have hz : |p 2 - cuboidGridCenter c a b d m n k 2| ≤ d / Real.sqrt 3 :=
    abs_sub_coord_le_of_div_two hdz (by ring) (by simp only [cuboidGridCenter_apply]; rfl)
  have hmem := mem_ellipsoid3D_of_abs_le_optimalCuboid ha hb hd hx hy hz
  refine ⟨m, n, k, ?_⟩
  rw [mem_ellipsoid3D_iff] at hmem ⊢
  simpa using hmem

/-- Fundamental covolume of the three-dimensional cuboidal covering lattice:
$\left(\frac{2}{\sqrt{3}} a\right)\left(\frac{2}{\sqrt{3}} b\right)
\left(\frac{2}{\sqrt{3}} d\right) = \frac{8}{3\sqrt{3}} a b d$. -/
theorem cuboidGrid_covolume (a b d : ℝ) :
    (2 / Real.sqrt 3 * a) * (2 / Real.sqrt 3 * b) * (2 / Real.sqrt 3 * d) =
      (8 / (3 * Real.sqrt 3)) * a * b * d := by
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  calc
    (2 / Real.sqrt 3 * a) * (2 / Real.sqrt 3 * b) * (2 / Real.sqrt 3 * d)
        = (8 * a * b * d) / (Real.sqrt 3 ^ 2 * Real.sqrt 3) := by ring
    _ = (8 / (3 * Real.sqrt 3)) * a * b * d := by rw [hsq]; ring

/-- Optimality of the cuboidal grid step sizes
$(\frac{2}{\sqrt{3}} a, \frac{2}{\sqrt{3}} b, \frac{2}{\sqrt{3}} d)$: if
$\delta_x, \delta_y, \delta_z > 0$ are such that $(\delta_x / 2, \delta_y / 2, \delta_z / 2)$ is
covered by some translate $(m \delta_x, n \delta_y, k \delta_z)$ of `ellipsoid3D 0 a b d`
($a, b, d > 0$), then $\delta_x \delta_y \delta_z \le \frac{8}{3\sqrt{3}} a b d$, with equality
if and only if $\delta_x = \frac{2}{\sqrt{3}} a$, $\delta_y = \frac{2}{\sqrt{3}} b$, and
$\delta_z = \frac{2}{\sqrt{3}} d$. -/
theorem cuboidGrid_optimal_covolume {a b d dx dy dz : ℝ} (ha : 0 < a) (hb : 0 < b) (hd : 0 < d)
    (hdx : 0 < dx) (hdy : 0 < dy) (hdz : 0 < dz)
    (hcov : ∃ m n k : ℤ,
      WithLp.toLp 2 ![dx / 2, dy / 2, dz / 2] ∈
        ellipsoid3D (WithLp.toLp 2 ![(m : ℝ) * dx, (n : ℝ) * dy, (k : ℝ) * dz]) a b d) :
    dx * dy * dz ≤ (8 / (3 * Real.sqrt 3)) * a * b * d ∧
      (dx * dy * dz = (8 / (3 * Real.sqrt 3)) * a * b * d ↔
        dx = 2 / Real.sqrt 3 * a ∧ dy = 2 / Real.sqrt 3 * b ∧ dz = 2 / Real.sqrt 3 * d) := by
  obtain ⟨m, n, k, hm⟩ := hcov
  have hm' : (dx / 2 - (m : ℝ) * dx) ^ 2 / a ^ 2 + (dy / 2 - (n : ℝ) * dy) ^ 2 / b ^ 2 +
      (dz / 2 - (k : ℝ) * dz) ^ 2 / d ^ 2 ≤ 1 := by
    simpa [mem_ellipsoid3D_iff] using hm
  have hdivx : (dx / 2) ^ 2 / a ^ 2 ≤ (dx / 2 - (m : ℝ) * dx) ^ 2 / a ^ 2 :=
    div_le_div_of_nonneg_right (half_sq_le_half_sub_int_mul_sq dx m) (sq_nonneg a)
  have hdivy : (dy / 2) ^ 2 / b ^ 2 ≤ (dy / 2 - (n : ℝ) * dy) ^ 2 / b ^ 2 :=
    div_le_div_of_nonneg_right (half_sq_le_half_sub_int_mul_sq dy n) (sq_nonneg b)
  have hdivz : (dz / 2) ^ 2 / d ^ 2 ≤ (dz / 2 - (k : ℝ) * dz) ^ 2 / d ^ 2 :=
    div_le_div_of_nonneg_right (half_sq_le_half_sub_int_mul_sq dz k) (sq_nonneg d)
  have hmem0 : WithLp.toLp 2 ![dx / 2, dy / 2, dz / 2] ∈ ellipsoid3D 0 a b d := by
    rw [mem_ellipsoid3D_iff]
    have hsum : (dx / 2) ^ 2 / a ^ 2 + (dy / 2) ^ 2 / b ^ 2 + (dz / 2) ^ 2 / d ^ 2 ≤ 1 := by
      linarith
    simpa using hsum
  have hvol_le :=
    cuboid_volume_le_of_mem_ellipsoid3D ha hb hd
      (by positivity) (by positivity) (by positivity) hmem0
  have hvol_eq :=
    cuboid_volume_eq_iff_of_mem_ellipsoid3D ha hb hd
      (by positivity) (by positivity) (by positivity) hmem0
  have hprod : 8 * (dx / 2) * (dy / 2) * (dz / 2) = dx * dy * dz := by ring
  rw [hprod] at hvol_le hvol_eq
  refine ⟨hvol_le, hvol_eq.trans ?_⟩
  exact and_congr (div_two_eq_div_sqrt3_iff dx a)
    (and_congr (div_two_eq_div_sqrt3_iff dy b) (div_two_eq_div_sqrt3_iff dz d))

/-- Reference semi-axis $\min_{s \in S} f(s)$ for a nonempty finite index set $S$ and semi-axis
function $f \colon \iota \to \mathbb{R}$. -/
@[expose]
noncomputable def refSemiAxis {ι : Type*} (S : Finset ι) (hS : S.Nonempty) (f : ι → ℝ) : ℝ :=
  S.inf' hS f

/-- Definitional evaluation lemma for `refSemiAxis`. -/
theorem refSemiAxis_eq {ι : Type*} (S : Finset ι) (hS : S.Nonempty) (f : ι → ℝ) :
    refSemiAxis S hS f = S.inf' hS f :=
  rfl

/-- Every element $s \in S$ bounds `refSemiAxis S hS f` from above: `refSemiAxis S hS f ≤ f s`. -/
theorem refSemiAxis_le {ι : Type*} (S : Finset ι) (hS : S.Nonempty) (f : ι → ℝ)
    {s : ι} (hs : s ∈ S) :
    refSemiAxis S hS f ≤ f s :=
  Finset.inf'_le f hs

/-- Positivity of `refSemiAxis S hS f` when $f(s) > 0$ for all $s \in S$. -/
theorem refSemiAxis_pos {ι : Type*} (S : Finset ι) (hS : S.Nonempty) (f : ι → ℝ)
    (hf : ∀ s ∈ S, 0 < f s) :
    0 < refSemiAxis S hS f :=
  (Finset.lt_inf'_iff hS).mpr hf

/-- Monotonicity of `refSemiAxis` under pointwise inequality $f(s) \le g(s)$ on $S$. -/
@[gcongr]
theorem refSemiAxis_le_refSemiAxis {ι : Type*} (S : Finset ι) (hS : S.Nonempty)
    (f g : ι → ℝ) (hfg : ∀ s ∈ S, f s ≤ g s) :
    refSemiAxis S hS f ≤ refSemiAxis S hS g :=
  Finset.le_inf' hS _ fun s hs ↦ le_trans (refSemiAxis_le S hS f hs) (hfg s hs)

/-- Antitonicity of the defining quadratic form of `ellipsoid3D` in the positive semi-axes
$(a, b, d)$. -/
theorem ellipsoid3D_quad_le_of_le {a₁ a₂ b₁ b₂ d₁ d₂ : ℝ}
    (ha₁ : 0 < a₁) (ha : a₁ ≤ a₂) (hb₁ : 0 < b₁) (hb : b₁ ≤ b₂)
    (hd₁ : 0 < d₁) (hd : d₁ ≤ d₂) (x y z x₀ y₀ z₀ : ℝ) :
    (x - x₀) ^ 2 / a₂ ^ 2 + (y - y₀) ^ 2 / b₂ ^ 2 + (z - z₀) ^ 2 / d₂ ^ 2 ≤
      (x - x₀) ^ 2 / a₁ ^ 2 + (y - y₀) ^ 2 / b₁ ^ 2 + (z - z₀) ^ 2 / d₁ ^ 2 := by
  linarith [sq_div_sq_le_of_pos_le (t := x - x₀) ha₁ ha,
    sq_div_sq_le_of_pos_le (t := y - y₀) hb₁ hb,
    sq_div_sq_le_of_pos_le (t := z - z₀) hd₁ hd]

/-- Set inclusion monotonicity for `ellipsoid3D` under $0 < a_1 \le a_2$, $0 < b_1 \le b_2$, and
$0 < d_1 \le d_2$: `ellipsoid3D c a₁ b₁ d₁ ⊆ ellipsoid3D c a₂ b₂ d₂`. -/
@[gcongr]
theorem ellipsoid3D_subset_of_le (c : EuclideanSpace ℝ (Fin 3)) {a₁ a₂ b₁ b₂ d₁ d₂ : ℝ}
    (ha₁ : 0 < a₁) (ha : a₁ ≤ a₂) (hb₁ : 0 < b₁) (hb : b₁ ≤ b₂)
    (hd₁ : 0 < d₁) (hd : d₁ ≤ d₂) :
    ellipsoid3D c a₁ b₁ d₁ ⊆ ellipsoid3D c a₂ b₂ d₂ := by
  intro p hp
  rw [mem_ellipsoid3D_iff] at hp ⊢
  exact le_trans
    (ellipsoid3D_quad_le_of_le ha₁ ha hb₁ hb hd₁ hd (p 0) (p 1) (p 2) (c 0) (c 1) (c 2)) hp

/-- Spatially varying reference-ellipsoid covering of $\mathbb{R}^3$: given a nonempty finite
index set $S$, positive semi-axis families $a, b, d \colon \iota \to \mathbb{R}$, any index
assignment $\sigma \colon \mathbb{Z} \times \mathbb{Z} \times \mathbb{Z} \to \iota$ taking values
in $S$, and any center $c \in \mathbb{R}^3$ and point $p \in \mathbb{R}^3$, there exist
$m, n, k \in \mathbb{Z}$ such that $p$ lies in `ellipsoid3D` centered at
`cuboidGridCenter c (refSemiAxis S hS a) (refSemiAxis S hS b) (refSemiAxis S hS d) m n k` with
semi-axes `(a (σ (m, n, k)), b (σ (m, n, k)), d (σ (m, n, k)))`. -/
theorem exists_mem_ellipsoid3D_refFamily {ι : Type*} (S : Finset ι) (hS : S.Nonempty)
    (a b d : ι → ℝ) (ha : ∀ s ∈ S, 0 < a s) (hb : ∀ s ∈ S, 0 < b s)
    (hd : ∀ s ∈ S, 0 < d s) (σ : ℤ × ℤ × ℤ → ι)
    (hσ : ∀ m n k : ℤ, σ (m, n, k) ∈ S)
    (c p : EuclideanSpace ℝ (Fin 3)) :
    ∃ m n k : ℤ,
      p ∈ ellipsoid3D
        (cuboidGridCenter c (refSemiAxis S hS a) (refSemiAxis S hS b)
          (refSemiAxis S hS d) m n k)
        (a (σ (m, n, k))) (b (σ (m, n, k))) (d (σ (m, n, k))) := by
  have ha_pos : 0 < refSemiAxis S hS a := refSemiAxis_pos S hS a ha
  have hb_pos : 0 < refSemiAxis S hS b := refSemiAxis_pos S hS b hb
  have hd_pos : 0 < refSemiAxis S hS d := refSemiAxis_pos S hS d hd
  obtain ⟨m, n, k, hm⟩ := exists_mem_ellipsoid3D_cuboidGrid c p ha_pos hb_pos hd_pos
  exact ⟨m, n, k, ellipsoid3D_subset_of_le _
    ha_pos (refSemiAxis_le S hS a (hσ m n k))
    hb_pos (refSemiAxis_le S hS b (hσ m n k))
    hd_pos (refSemiAxis_le S hS d (hσ m n k)) hm⟩

end CuboidalAndReferenceLattice

/-! ### Non-Vacuity Sanity Examples -/

example (c p : EuclideanSpace ℝ (Fin 2)) :
    ∃ m n : ℤ, p ∈ axisEllipse (rectGridCenter c 2 3 m n) 2 3 :=
  exists_mem_axisEllipse_rectGrid c p (by norm_num) (by norm_num)

example (c p : EuclideanSpace ℝ (Fin 2)) :
    ∃ m n : ℤ,
      p ∈ axisEllipse (staggeredEvenCenter c 2 3 m n) 2 3 ∨
        p ∈ axisEllipse (staggeredOddCenter c 2 3 m n) 2 3 :=
  exists_mem_axisEllipse_staggeredGrid c p (by norm_num) (by norm_num)

example (c p : EuclideanSpace ℝ (Fin 3)) :
    let S : Finset (Fin 2) := Finset.univ
    let hS : S.Nonempty := ⟨0, Finset.mem_univ 0⟩
    let a : Fin 2 → ℝ := ![2, 5]
    let b : Fin 2 → ℝ := ![3, 4]
    let d : Fin 2 → ℝ := ![5, 6]
    let σ : ℤ × ℤ × ℤ → Fin 2 := fun t ↦ if (t.1 + t.2.1 + t.2.2) % 2 = 0 then 0 else 1
    ∃ m n k : ℤ,
      p ∈ ellipsoid3D
        (cuboidGridCenter c (refSemiAxis S hS a) (refSemiAxis S hS b)
          (refSemiAxis S hS d) m n k)
        (a (σ (m, n, k))) (b (σ (m, n, k))) (d (σ (m, n, k))) := by
  intro S hS a b d σ
  exact exists_mem_ellipsoid3D_refFamily S hS a b d
    (fun s _ ↦ by fin_cases s <;> norm_num [a])
    (fun s _ ↦ by fin_cases s <;> norm_num [b])
    (fun s _ ↦ by fin_cases s <;> norm_num [d])
    σ (fun _ _ _ ↦ Finset.mem_univ _) c p

end PaperLib.EuclideanGeometry
