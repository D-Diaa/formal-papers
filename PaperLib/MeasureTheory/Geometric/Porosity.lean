/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Uniformly Porous Sets and Hausdorff Measure Dimension Drop

Under standard Lean axioms, this module develops scale-bounded uniform metric porosity
(`MeasureTheory.IsUniformlyPorousWith` and `MeasureTheory.IsUniformlyPorous`) on arbitrary
pseudometric spaces together with an explicit positive Hausdorff dimension drop
(`MeasureTheory.porosityDimDrop`) in $\mathbb{R}^n$ (`EuclideanSpace ℝ (Fin n)` for `n ≥ 1`):

- **Uniform porosity predicates**: `MeasureTheory.IsUniformlyPorousWith`,
  `MeasureTheory.IsUniformlyPorous`, monotonicity in set, radius threshold, and porosity constant,
  upper bound $\delta < 1$ on nonempty sets, closure invariance, and non-porosity of sets with
  nonempty interior.
- **Explicit dimension drop**: `MeasureTheory.porosityDimDrop n δ := n - log (M^n - 1) / log M`
  with $M := 4 (\lceil \sqrt{n} / \delta \rceil + 1)$, strictly in $(0, n)$ for $n > 0$.
- **Cube-subdivision Hausdorff measure and dimension bounds**: finite-measure bound
  $\mathcal{H}^{n - \Delta(n, \delta)}(E) < \infty$ for bounded uniformly porous sets
  (`MeasureTheory.hausdorffMeasure_sub_porosityDimDrop_lt_top`) and Hausdorff dimension upper bound
  $\dim_{\mathrm{H}}(E) \le n - \Delta(n, \delta) < n$ for arbitrary uniformly porous sets in
  `EuclideanSpace ℝ (Fin n)` (`MeasureTheory.dimH_le_sub_porosityDimDrop`,
  `MeasureTheory.exists_hausdorffMeasure_sub_lt_top_of_isUniformlyPorousWith`,
  `MeasureTheory.dimH_lt_of_isUniformlyPorous`).
- **Examples in $\mathbb{R}^2$**: uniform porosity of the coordinate hyperplane
  $\{x \in \mathbb{R}^2 : x_1 = 0\}$ and non-porosity of the unit open ball $B(0, 1)$.

## Main definitions

- `MeasureTheory.IsUniformlyPorousWith`, `MeasureTheory.IsUniformlyPorous`:
  scale-bounded $(\delta, r_0)$-uniform porosity and uniform porosity on pseudometric spaces.
- `MeasureTheory.porosityDimDrop`: explicit positive Hausdorff dimension drop $\Delta(n, \delta)$
  from $M$-adic cube subdivision in $\mathbb{R}^n$.

## Main results

- `MeasureTheory.IsUniformlyPorousWith.mono_set`,
  `MeasureTheory.IsUniformlyPorousWith.mono_radius`,
  `MeasureTheory.IsUniformlyPorousWith.mono_const`, `MeasureTheory.IsUniformlyPorousWith.lt_one`,
  `MeasureTheory.IsUniformlyPorousWith.le_one`, `MeasureTheory.IsUniformlyPorousWith.closure`,
  `MeasureTheory.isUniformlyPorous_closure_iff`,
  `MeasureTheory.IsUniformlyPorous.interior_eq_empty`,
  `MeasureTheory.not_isUniformlyPorous_of_nonempty_interior`,
  `MeasureTheory.not_isUniformlyPorous_univ`: basic pseudometric properties of uniform porosity.
- `MeasureTheory.porosityDimDrop_pos`, `MeasureTheory.porosityDimDrop_lt`,
  `MeasureTheory.sub_porosityDimDrop_pos`: positivity and range bounds $0 < \Delta(n, \delta) < n$.
- `MeasureTheory.hausdorffMeasure_sub_porosityDimDrop_lt_top`,
  `MeasureTheory.exists_hausdorffMeasure_sub_lt_top_of_isUniformlyPorousWith`,
  `MeasureTheory.dimH_le_sub_porosityDimDrop`, `MeasureTheory.dimH_lt_of_isUniformlyPorous`,
  `MeasureTheory.exists_hausdorffMeasure_sub_eq_zero_of_isUniformlyPorous`:
  Hausdorff measure finiteness, nullity, and dimension drop bounds in `EuclideanSpace ℝ (Fin n)`.
- `MeasureTheory.isUniformlyPorousWith_hyperplane_fin2`,
  `MeasureTheory.isUniformlyPorous_hyperplane_fin2`,
  `MeasureTheory.not_isUniformlyPorous_ball_fin2`: concrete examples in $\mathbb{R}^2$.

## References

- P. Mattila, *Geometry of sets and measures in Euclidean spaces*, Cambridge Stud. Adv. Math. 44,
  Cambridge Univ. Press, 1995, doi:10.1017/CBO9780511623813, ISBN 0-521-46576-1.
- K. J. Falconer, *Fractal Geometry*, Wiley, 2003, doi:10.1002/0470013850.
- J. Heinonen, *Lectures on analysis on metric spaces*, Springer, 2001,
  doi:10.1007/978-1-4613-0131-8, ISBN 0-387-95104-0.
- L. Zajíček, *Porosity and $\sigma$-porosity*, Real Anal. Exchange 13 (1987/88), 314–350,
  doi:10.2307/44151885.
- A. Salli, *On the Minkowski dimension of strongly porous fractal sets in $\mathbb{R}^n$*,
  Proc. London Math. Soc. (3) 62 (1991), 353–372, doi:10.1112/plms/s3-62.2.353.
- E. Järvenpää, M. Järvenpää, A. Käenmäki, T. Rajala, S. Rogovin, and V. Suomala, *Packing
  dimension and Ahlfors regularity of porous sets in metric spaces*, Math. Z. 266 (2010),
  83–105, doi:10.1007/s00209-009-0555-2.
-/

public section

open Bornology Filter Metric Set
open scoped ENNReal MeasureTheory NNReal Topology

namespace MeasureTheory

/-! ### Uniform Porosity on Pseudometric Spaces -/

section UniformPorosity

variable {X : Type*} [PseudoMetricSpace X]

/-- A subset $E \subseteq X$ of a pseudometric space is *uniformly porous with constant
$\delta > 0$ up to scale $r_0 > 0$* if $\delta > 0$, $r_0 > 0$, and for every $x \in E$ and every
$0 < r < r_0$, there exists $y \in X$ such that $B(y, \delta r) \subseteq B(x, r) \setminus E$. -/
def IsUniformlyPorousWith (δ r₀ : ℝ) (E : Set X) : Prop :=
  0 < δ ∧ 0 < r₀ ∧ ∀ x ∈ E, ∀ r : ℝ, 0 < r → r < r₀ →
    ∃ y : X, Metric.ball y (δ * r) ⊆ Metric.ball x r \ E

/-- Definitional unfolding of `MeasureTheory.IsUniformlyPorousWith`. -/
theorem isUniformlyPorousWith_def (δ r₀ : ℝ) (E : Set X) :
    IsUniformlyPorousWith δ r₀ E =
      (0 < δ ∧ 0 < r₀ ∧ ∀ x ∈ E, ∀ r : ℝ, 0 < r → r < r₀ →
        ∃ y : X, Metric.ball y (δ * r) ⊆ Metric.ball x r \ E) := by
  rw [IsUniformlyPorousWith]

/-- Characterization of `MeasureTheory.IsUniformlyPorousWith`. -/
theorem isUniformlyPorousWith_iff {δ r₀ : ℝ} {E : Set X} :
    IsUniformlyPorousWith δ r₀ E ↔
      0 < δ ∧ 0 < r₀ ∧ ∀ x ∈ E, ∀ r : ℝ, 0 < r → r < r₀ →
        ∃ y : X, Metric.ball y (δ * r) ⊆ Metric.ball x r \ E := by
  rw [isUniformlyPorousWith_def]

/-- A subset $E \subseteq X$ of a pseudometric space is *uniformly porous* if there exist
$\delta > 0$ and $r_0 > 0$ such that `MeasureTheory.IsUniformlyPorousWith δ r₀ E`. -/
def IsUniformlyPorous (E : Set X) : Prop :=
  ∃ δ r₀ : ℝ, IsUniformlyPorousWith δ r₀ E

/-- Definitional unfolding of `MeasureTheory.IsUniformlyPorous`. -/
theorem isUniformlyPorous_def (E : Set X) :
    IsUniformlyPorous E = ∃ δ r₀ : ℝ, IsUniformlyPorousWith δ r₀ E := by
  rw [IsUniformlyPorous]

/-- Characterization of `MeasureTheory.IsUniformlyPorous`. -/
theorem isUniformlyPorous_iff {E : Set X} :
    IsUniformlyPorous E ↔ ∃ δ r₀ : ℝ, IsUniformlyPorousWith δ r₀ E := by
  rw [isUniformlyPorous_def]

/-- Positivity of the porosity constant $\delta$. -/
theorem IsUniformlyPorousWith.pos_const {δ r₀ : ℝ} {E : Set X}
    (h : IsUniformlyPorousWith δ r₀ E) : 0 < δ :=
  h.1

/-- Positivity of the upper scale threshold $r_0$. -/
theorem IsUniformlyPorousWith.pos_radius {δ r₀ : ℝ} {E : Set X}
    (h : IsUniformlyPorousWith δ r₀ E) : 0 < r₀ :=
  h.2.1

/-- A set satisfying `IsUniformlyPorousWith δ r₀ E` is uniformly porous. -/
theorem IsUniformlyPorousWith.isUniformlyPorous {δ r₀ : ℝ} {E : Set X}
    (h : IsUniformlyPorousWith δ r₀ E) : IsUniformlyPorous E :=
  ⟨δ, r₀, h⟩

/-- Subset heredity for `IsUniformlyPorousWith`. -/
theorem IsUniformlyPorousWith.mono_set {δ r₀ : ℝ} {E F : Set X}
    (h : IsUniformlyPorousWith δ r₀ F) (hEF : E ⊆ F) : IsUniformlyPorousWith δ r₀ E :=
  ⟨h.1, h.2.1, fun x hx r hr hr₀ ↦
    let ⟨y, hy⟩ := h.2.2 x (hEF hx) r hr hr₀
    ⟨y, hy.trans (sdiff_subset_sdiff_right hEF)⟩⟩

/-- Subset heredity for `IsUniformlyPorous`. -/
theorem IsUniformlyPorous.mono_set {E F : Set X} (h : IsUniformlyPorous F) (hEF : E ⊆ F) :
    IsUniformlyPorous E :=
  let ⟨δ, r₀, hF⟩ := h
  ⟨δ, r₀, hF.mono_set hEF⟩

/-- Shrinking the upper scale threshold $r_0$ preserves `IsUniformlyPorousWith`. -/
theorem IsUniformlyPorousWith.mono_radius {δ r₀ r₀' : ℝ} {E : Set X}
    (h : IsUniformlyPorousWith δ r₀ E) (hr₀' : 0 < r₀') (hr₀ : r₀' ≤ r₀) :
    IsUniformlyPorousWith δ r₀' E :=
  ⟨h.1, hr₀', fun x hx r hr hr' ↦ h.2.2 x hx r hr (hr'.trans_le hr₀)⟩

/-- Shrinking the porosity constant $\delta$ while keeping it positive preserves
`IsUniformlyPorousWith`. -/
theorem IsUniformlyPorousWith.mono_const {δ δ' r₀ : ℝ} {E : Set X}
    (h : IsUniformlyPorousWith δ r₀ E) (hδ' : 0 < δ') (hδ : δ' ≤ δ) :
    IsUniformlyPorousWith δ' r₀ E :=
  ⟨hδ', h.2.1, fun x hx r hr hr₀ ↦
    let ⟨y, hy⟩ := h.2.2 x hx r hr hr₀
    ⟨y, (Metric.ball_subset_ball (mul_le_mul_of_nonneg_right hδ hr.le)).trans hy⟩⟩

/-- On a nonempty set, `IsUniformlyPorousWith δ r₀ E` forces $\delta < 1$. -/
theorem IsUniformlyPorousWith.lt_one {δ r₀ : ℝ} {E : Set X}
    (h : IsUniformlyPorousWith δ r₀ E) (hE : E.Nonempty) : δ < 1 := by
  obtain ⟨x, hx⟩ := hE
  have hr_pos : 0 < r₀ / 2 := half_pos h.2.1
  obtain ⟨y, hy⟩ := h.2.2 x hx (r₀ / 2) hr_pos (half_lt_self h.2.1)
  have hy_mem : y ∈ Metric.ball y (δ * (r₀ / 2)) := Metric.mem_ball_self (mul_pos h.1 hr_pos)
  have hyx : dist y x < r₀ / 2 := Metric.mem_ball.mp (hy hy_mem).1
  have hx_not : ¬ dist x y < δ * (r₀ / 2) := by
    intro hx_lt
    exact (hy (Metric.mem_ball.mpr hx_lt)).2 hx
  rw [not_lt, dist_comm] at hx_not
  have hmul : δ * (r₀ / 2) < 1 * (r₀ / 2) := by linarith
  exact lt_of_mul_lt_mul_right hmul hr_pos.le

/-- On a nonempty set, `IsUniformlyPorousWith δ r₀ E` forces $\delta \le 1$. -/
theorem IsUniformlyPorousWith.le_one {δ r₀ : ℝ} {E : Set X}
    (h : IsUniformlyPorousWith δ r₀ E) (hE : E.Nonempty) : δ ≤ 1 :=
  (h.lt_one hE).le

/-- The empty set satisfies `IsUniformlyPorousWith δ r₀ ∅` for all $\delta > 0$ and $r_0 > 0$. -/
theorem isUniformlyPorousWith_empty {δ r₀ : ℝ} (hδ : 0 < δ) (hr₀ : 0 < r₀) :
    IsUniformlyPorousWith δ r₀ (∅ : Set X) :=
  ⟨hδ, hr₀, fun _ hx ↦ hx.elim⟩

/-- The empty set in any pseudometric space is uniformly porous. -/
theorem isUniformlyPorous_empty : IsUniformlyPorous (∅ : Set X) :=
  ⟨1 / 2, 1, isUniformlyPorousWith_empty (by norm_num) zero_lt_one⟩

/-- If $E$ is uniformly porous with constant $\delta$ up to scale $r_0$, then $\overline{E}$ is
uniformly porous with constant $\delta / 2$ up to scale $r_0$. -/
theorem IsUniformlyPorousWith.closure {δ r₀ : ℝ} {E : Set X}
    (h : IsUniformlyPorousWith δ r₀ E) : IsUniformlyPorousWith (δ / 2) r₀ (closure E) := by
  refine ⟨half_pos h.1, h.2.1, fun x hx r hr hr₀ ↦ ?_⟩
  obtain ⟨x₀, hx₀E, hx₀⟩ := Metric.mem_closure_iff.mp hx (r / 2) (half_pos hr)
  obtain ⟨y, hy⟩ := h.2.2 x₀ hx₀E (r / 2) (half_pos hr) (lt_trans (half_lt_self hr) hr₀)
  refine ⟨y, fun z hz ↦ ?_⟩
  have hz' : z ∈ Metric.ball y (δ * (r / 2)) := by
    simpa [show δ / 2 * r = δ * (r / 2) by ring] using hz
  have hzx₀ : dist z x₀ < r / 2 := Metric.mem_ball.mp (hy hz').1
  refine ⟨Metric.mem_ball.mpr ?_, fun hz_cl ↦ ?_⟩
  · have htri : dist z x ≤ dist z x₀ + dist x₀ x := dist_triangle z x₀ x
    rw [dist_comm x x₀] at hx₀
    linarith
  · obtain ⟨w, hw_ball, hwE⟩ := _root_.mem_closure_iff.mp hz_cl _ Metric.isOpen_ball hz'
    exact (hy hw_ball).2 hwE

/-- Closure invariance of `MeasureTheory.IsUniformlyPorous`. -/
theorem isUniformlyPorous_closure_iff {E : Set X} :
    IsUniformlyPorous (closure E) ↔ IsUniformlyPorous E :=
  ⟨fun h ↦ h.mono_set subset_closure, fun ⟨δ, r₀, h⟩ ↦ ⟨δ / 2, r₀, h.closure⟩⟩

/-- Any uniformly porous set has empty interior. -/
theorem IsUniformlyPorousWith.interior_eq_empty {δ r₀ : ℝ} {E : Set X}
    (h : IsUniformlyPorousWith δ r₀ E) : interior E = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_
  obtain ⟨R, hR, hRE⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
  let r : ℝ := min (r₀ / 2) R
  have hr_pos : 0 < r := lt_min (half_pos h.2.1) hR
  have hr_lt : r < r₀ := (min_le_left _ _).trans_lt (half_lt_self h.2.1)
  obtain ⟨y, hy⟩ := h.2.2 x (interior_subset hx) r hr_pos hr_lt
  have hy_mem : y ∈ Metric.ball y (δ * r) := Metric.mem_ball_self (mul_pos h.1 hr_pos)
  have hy_sub := hy hy_mem
  have hy_ballR : y ∈ Metric.ball x R := Metric.ball_subset_ball (min_le_right _ _) hy_sub.1
  exact hy_sub.2 (interior_subset (hRE hy_ballR))

/-- Any uniformly porous set has empty interior. -/
theorem IsUniformlyPorous.interior_eq_empty {E : Set X} (h : IsUniformlyPorous E) :
    interior E = ∅ :=
  let ⟨_, _, hE⟩ := h
  hE.interior_eq_empty

/-- A subset with nonempty interior is not uniformly porous. -/
theorem not_isUniformlyPorous_of_nonempty_interior {E : Set X}
    (hE : (interior E).Nonempty) : ¬ IsUniformlyPorous E :=
  fun h ↦ hE.ne_empty h.interior_eq_empty

/-- In a nonempty pseudometric space, `Set.univ` is not uniformly porous. -/
theorem not_isUniformlyPorous_univ [Nonempty X] : ¬ IsUniformlyPorous (Set.univ : Set X) :=
  not_isUniformlyPorous_of_nonempty_interior (by simp)

end UniformPorosity

/-! ### Explicit Dimension Drop Parameter -/

section DimDrop

private noncomputable def porosityDivisor (n : ℕ) (δ : ℝ) : ℕ :=
  4 * (Nat.ceil (Real.sqrt n / δ) + 1)

private lemma four_dvd_porosityDivisor (n : ℕ) (δ : ℝ) : 4 ∣ porosityDivisor n δ :=
  ⟨Nat.ceil (Real.sqrt n / δ) + 1, rfl⟩

private lemma four_le_porosityDivisor (n : ℕ) (δ : ℝ) : 4 ≤ porosityDivisor n δ :=
  Nat.le_mul_of_pos_right 4 (Nat.succ_pos _)

private lemma porosityDivisor_pos (n : ℕ) (δ : ℝ) : 0 < porosityDivisor n δ :=
  lt_of_lt_of_le (by norm_num) (four_le_porosityDivisor n δ)

private lemma sqrt_div_porosityDivisor_lt (n : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    Real.sqrt n / (porosityDivisor n δ : ℝ) < δ / 4 := by
  have hM_pos : (0 : ℝ) < porosityDivisor n δ := Nat.cast_pos.mpr (porosityDivisor_pos n δ)
  have hceil : Real.sqrt n / δ < (Nat.ceil (Real.sqrt n / δ) : ℝ) + 1 :=
    (Nat.le_ceil _).trans_lt (lt_add_one _)
  have hmul : Real.sqrt n * 4 < δ * (porosityDivisor n δ : ℝ) := by
    have h4 : 4 * (Real.sqrt n / δ) < (porosityDivisor n δ : ℝ) := by
      dsimp [porosityDivisor]
      push_cast
      linarith
    calc
      Real.sqrt n * 4 = 4 * (Real.sqrt n / δ) * δ := by field_simp [hδ.ne']
      _ < (porosityDivisor n δ : ℝ) * δ := mul_lt_mul_of_pos_right h4 hδ
      _ = δ * (porosityDivisor n δ : ℝ) := mul_comm _ _
  exact (div_lt_div_iff₀ hM_pos (by norm_num)).mpr hmul

/-- Explicit positive Hausdorff dimension drop
$\Delta(n, \delta) := n - \frac{\log(M^n - 1)}{\log M}$ for uniformly $\delta$-porous subsets
of $\mathbb{R}^n$, where $M := 4(\lceil \sqrt{n} / \delta \rceil + 1)$. -/
noncomputable def porosityDimDrop (n : ℕ) (δ : ℝ) : ℝ :=
  let M : ℕ := 4 * (Nat.ceil (Real.sqrt n / δ) + 1)
  (n : ℝ) - Real.log ((M : ℝ) ^ n - 1) / Real.log (M : ℝ)

/-- Definitional unfolding of `MeasureTheory.porosityDimDrop`. -/
theorem porosityDimDrop_def (n : ℕ) (δ : ℝ) :
    porosityDimDrop n δ =
      let M : ℕ := 4 * (Nat.ceil (Real.sqrt n / δ) + 1)
      (n : ℝ) - Real.log ((M : ℝ) ^ n - 1) / Real.log (M : ℝ) := by
  rw [porosityDimDrop]

private lemma porosityDimDrop_eq_divisor (n : ℕ) (δ : ℝ) :
    porosityDimDrop n δ =
      (n : ℝ) - Real.log ((porosityDivisor n δ : ℝ) ^ n - 1) /
        Real.log (porosityDivisor n δ : ℝ) :=
  rfl

private lemma four_le_porosityDivisor_pow {n : ℕ} (hn : 0 < n) (δ : ℝ) :
    4 ≤ porosityDivisor n δ ^ n := by
  calc
    4 = 4 ^ 1 := rfl
    _ ≤ 4 ^ n := Nat.pow_le_pow_right (by norm_num) hn
    _ ≤ porosityDivisor n δ ^ n := Nat.pow_le_pow_left (four_le_porosityDivisor n δ) n

private lemma four_le_porosityDivisor_pow_real {n : ℕ} (hn : 0 < n) (δ : ℝ) :
    (4 : ℝ) ≤ (porosityDivisor n δ : ℝ) ^ n := by
  exact_mod_cast four_le_porosityDivisor_pow hn δ

private lemma log_porosityDivisor_pos (n : ℕ) (δ : ℝ) :
    0 < Real.log (porosityDivisor n δ : ℝ) := by
  have hM_gt1 : (1 : ℝ) < porosityDivisor n δ := by
    exact_mod_cast (by have := four_le_porosityDivisor n δ; omega : 1 < porosityDivisor n δ)
  exact Real.log_pos hM_gt1

/-- For every dimension $n \ge 1$ and $\delta \in \mathbb{R}$, the dimension drop
`MeasureTheory.porosityDimDrop n δ` is strictly positive. -/
theorem porosityDimDrop_pos {n : ℕ} (hn : 0 < n) (δ : ℝ) :
    0 < porosityDimDrop n δ := by
  rw [porosityDimDrop_eq_divisor]
  set M : ℕ := porosityDivisor n δ
  have hMn_ge4 : (4 : ℝ) ≤ (M : ℝ) ^ n := four_le_porosityDivisor_pow_real hn δ
  have hlogM_pos : 0 < Real.log (M : ℝ) := log_porosityDivisor_pos n δ
  have hlog_lt : Real.log ((M : ℝ) ^ n - 1) < Real.log ((M : ℝ) ^ n) :=
    Real.log_lt_log (by linarith) (by linarith)
  rw [Real.log_pow] at hlog_lt
  have hdiv_lt : Real.log ((M : ℝ) ^ n - 1) / Real.log (M : ℝ) < n :=
    (div_lt_iff₀ hlogM_pos).mpr hlog_lt
  linarith

/-- For every dimension $n \ge 1$ and $\delta \in \mathbb{R}$, the dimension drop
`MeasureTheory.porosityDimDrop n δ` is strictly less than $n$. -/
theorem porosityDimDrop_lt {n : ℕ} (hn : 0 < n) (δ : ℝ) :
    porosityDimDrop n δ < n := by
  rw [porosityDimDrop_eq_divisor]
  set M : ℕ := porosityDivisor n δ
  have hMn_ge4 : (4 : ℝ) ≤ (M : ℝ) ^ n := four_le_porosityDivisor_pow_real hn δ
  have hlogM_pos : 0 < Real.log (M : ℝ) := log_porosityDivisor_pos n δ
  have hlog_num_pos : 0 < Real.log ((M : ℝ) ^ n - 1) := Real.log_pos (by linarith)
  have hdiv_pos : 0 < Real.log ((M : ℝ) ^ n - 1) / Real.log (M : ℝ) :=
    div_pos hlog_num_pos hlogM_pos
  linarith

/-- For every $n \ge 1$ and $\delta \in \mathbb{R}$, the reduced exponent $n - \Delta(n, \delta)$ is
strictly positive. -/
theorem sub_porosityDimDrop_pos {n : ℕ} (hn : 0 < n) (δ : ℝ) :
    0 < (n : ℝ) - porosityDimDrop n δ :=
  sub_pos.mpr (porosityDimDrop_lt hn δ)

private lemma pow_sub_one_mul_inv_rpow_eq_one {n : ℕ} (hn : 0 < n) (δ : ℝ) :
    ((porosityDivisor n δ ^ n - 1 : ℕ) : ℝ) *
        ((porosityDivisor n δ : ℝ)⁻¹) ^ ((n : ℝ) - porosityDimDrop n δ) = 1 := by
  set M : ℕ := porosityDivisor n δ
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (porosityDivisor_pos n δ)
  have hMn_ge1 : 1 ≤ M ^ n := le_trans (by norm_num) (four_le_porosityDivisor_pow hn δ)
  have hMn_ge4 : (4 : ℝ) ≤ (M : ℝ) ^ n := four_le_porosityDivisor_pow_real hn δ
  have hsub_pos : (0 : ℝ) < (M : ℝ) ^ n - 1 := by linarith
  have hlogM_pos : 0 < Real.log (M : ℝ) := log_porosityDivisor_pos n δ
  have hd_eq : (n : ℝ) - porosityDimDrop n δ =
      Real.log ((M : ℝ) ^ n - 1) / Real.log (M : ℝ) := by
    rw [porosityDimDrop_eq_divisor]
    ring
  have hrpow : (M : ℝ) ^ ((n : ℝ) - porosityDimDrop n δ) = (M : ℝ) ^ n - 1 := by
    rw [hd_eq, Real.rpow_def_of_pos hM_pos, mul_div_cancel₀ _ hlogM_pos.ne',
      Real.exp_log hsub_pos]
  rw [Nat.cast_sub hMn_ge1, Nat.cast_pow, Nat.cast_one,
    Real.inv_rpow hM_pos.le, hrpow, mul_inv_cancel₀ hsub_pos.ne']

end DimDrop

/-! ### Cube Subdivision and Hausdorff Measure / Dimension Estimates -/

section HausdorffBound

private def box {n : ℕ} (a : Fin n → ℝ) (s : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ i : Fin n, x i ∈ Set.Icc (a i) (a i + s)}

private lemma abs_coord_sub_le_dist {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    |x i - y i| ≤ dist x y := by
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq dist_nonneg]
  refine Real.sqrt_le_sqrt ?_
  rw [EuclideanSpace.dist_sq_eq]
  have hsingle := Finset.single_le_sum (f := fun j : Fin n ↦ dist (x j) (y j) ^ 2)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
  simpa [Real.dist_eq, sq_abs] using hsingle

private lemma dist_le_of_mem_box {n : ℕ} {a : Fin n → ℝ} {s : ℝ} (hs : 0 ≤ s)
    {u v : EuclideanSpace ℝ (Fin n)} (hu : u ∈ box a s) (hv : v ∈ box a s) :
    dist u v ≤ Real.sqrt n * s := by
  rw [EuclideanSpace.dist_eq]
  have hsum : ∑ i : Fin n, dist (u i) (v i) ^ 2 ≤ (n : ℝ) * s ^ 2 := by
    calc
      ∑ i : Fin n, dist (u i) (v i) ^ 2 ≤ ∑ _i : Fin n, s ^ 2 := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [Real.dist_eq, sq_abs]
        have hui := hu i
        have hvi := hv i
        exact sq_le_sq' (by linarith [hui.1, hvi.2]) (by linarith [hui.2, hvi.1])
      _ = (n : ℝ) * s ^ 2 := by simp
  calc
    Real.sqrt (∑ i : Fin n, dist (u i) (v i) ^ 2) ≤ Real.sqrt ((n : ℝ) * s ^ 2) :=
      Real.sqrt_le_sqrt hsum
    _ = Real.sqrt n * Real.sqrt (s ^ 2) := Real.sqrt_mul (Nat.cast_nonneg n) _
    _ = Real.sqrt n * s := by rw [Real.sqrt_sq hs]

private lemma ediam_box_le {n : ℕ} (a : Fin n → ℝ) {s : ℝ} (hs : 0 ≤ s) :
    Metric.ediam (box a s) ≤ ENNReal.ofReal (Real.sqrt n * s) :=
  Metric.ediam_le_of_forall_dist_le fun _ hu _ hv ↦ dist_le_of_mem_box hs hu hv

private lemma box_subset_iUnion_subbox {n M : ℕ} (hM : 0 < M) (a : Fin n → ℝ) {s : ℝ}
    (hs : 0 < s) :
    box a s ⊆ ⋃ m : Fin n → Fin M,
      box (fun i ↦ a i + (m i : ℝ) * (s / M)) (s / M) := by
  intro x hx
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hsM_pos : 0 < s / M := div_pos hs hM_pos
  let idx : Fin n → Fin M := fun i ↦
    ⟨min (Nat.floor ((x i - a i) / (s / M))) (M - 1),
      lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt hM zero_lt_one)⟩
  refine mem_iUnion.mpr ⟨idx, fun i ↦ ?_⟩
  have hxi := hx i
  let q : ℝ := (x i - a i) / (s / M)
  have hq_nonneg : 0 ≤ q := div_nonneg (sub_nonneg.mpr hxi.1) hsM_pos.le
  rcases le_total (Nat.floor q) (M - 1) with hle | hge
  · have hidx_nat : (idx i : ℕ) = Nat.floor q := min_eq_left hle
    have hidx_real : ((idx i : ℕ) : ℝ) = (Nat.floor q : ℝ) := congrArg Nat.cast hidx_nat
    have hlow : ((idx i : ℕ) : ℝ) ≤ q := hidx_real.trans_le (Nat.floor_le hq_nonneg)
    have hhigh : q < ((idx i : ℕ) : ℝ) + 1 := hidx_real ▸ Nat.lt_floor_add_one q
    have hlow_mul := (le_div_iff₀ hsM_pos).mp hlow
    have hhigh_mul := (div_lt_iff₀ hsM_pos).mp hhigh
    exact ⟨by linarith, by linarith⟩
  · have hidx_nat : (idx i : ℕ) = M - 1 := min_eq_right hge
    have hidx_real : ((idx i : ℕ) : ℝ) = (M : ℝ) - 1 := by
      rw [hidx_nat, Nat.cast_sub hM, Nat.cast_one]
    have hlow_nat : ((M - 1 : ℕ) : ℝ) ≤ (Nat.floor q : ℝ) := by exact_mod_cast hge
    have hlow : ((idx i : ℕ) : ℝ) ≤ q := by
      rw [hidx_real, ← Nat.cast_one, ← Nat.cast_sub hM]
      exact hlow_nat.trans (Nat.floor_le hq_nonneg)
    have hlow_mul := (le_div_iff₀ hsM_pos).mp hlow
    have hMR : ((idx i : ℕ) : ℝ) * (s / M) + s / M = s := by
      rw [hidx_real]
      have hM_ne : (M : ℝ) ≠ 0 := hM_pos.ne'
      field_simp [hM_ne]
      ring
    refine ⟨by linarith, ?_⟩
    rw [add_assoc, hMR]
    exact hxi.2

private lemma bounded_subset_iUnion_box {n : ℕ} {E : Set (EuclideanSpace ℝ (Fin n))}
    (hbdd : Bornology.IsBounded E) {s : ℝ} (hs : 0 < s) :
    ∃ corners : Finset (Fin n → ℝ), E ⊆ ⋃ a ∈ corners, box a s := by
  classical
  obtain ⟨R₀, hR₀⟩ := hbdd.subset_closedBall (0 : EuclideanSpace ℝ (Fin n))
  let R : ℝ := max R₀ 1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right R₀ 1)
  let K : ℕ := Nat.ceil (2 * R / s) + 1
  let initCorner : (Fin n → Fin K) → (Fin n → ℝ) := fun k i ↦ -R + (k i : ℝ) * s
  refine ⟨Finset.univ.image initCorner, fun x hx ↦ ?_⟩
  have hx_ball : dist x 0 ≤ R := (Metric.mem_closedBall.mp (hR₀ hx)).trans (le_max_left R₀ 1)
  have hk_lt : ∀ i : Fin n, Nat.floor ((x i + R) / s) < K := fun i ↦ by
    have hxi_abs : |x i| ≤ R := by
      simpa using (abs_coord_sub_le_dist x 0 i).trans hx_ball
    have hxi_ub : x i ≤ R := (abs_le.mp hxi_abs).2
    have hq_le : (x i + R) / s ≤ 2 * R / s := div_le_div_of_nonneg_right (by linarith) hs.le
    have hfl_real : (Nat.floor ((x i + R) / s) : ℝ) < (K : ℝ) := by
      have hfl : (Nat.floor ((x i + R) / s) : ℝ) ≤ (x i + R) / s :=
        Nat.floor_le (div_nonneg (by linarith [(abs_le.mp hxi_abs).1]) hs.le)
      have hceil : 2 * R / s ≤ (Nat.ceil (2 * R / s) : ℝ) := Nat.le_ceil _
      dsimp [K]
      push_cast
      linarith
    exact Nat.cast_lt.mp hfl_real
  let k : Fin n → Fin K := fun i ↦ ⟨Nat.floor ((x i + R) / s), hk_lt i⟩
  refine mem_iUnion₂.mpr ⟨initCorner k,
    Finset.mem_image_of_mem _ (Finset.mem_univ k), fun i ↦ ?_⟩
  have hxi_abs : |x i| ≤ R := by
    simpa using (abs_coord_sub_le_dist x 0 i).trans hx_ball
  have hq_nonneg : 0 ≤ (x i + R) / s := div_nonneg (by linarith [(abs_le.mp hxi_abs).1]) hs.le
  have hlow : ((k i : ℕ) : ℝ) ≤ (x i + R) / s := Nat.floor_le hq_nonneg
  have hhigh : (x i + R) / s < ((k i : ℕ) : ℝ) + 1 := Nat.lt_floor_add_one _
  have hlow_mul := (le_div_iff₀ hs).mp hlow
  have hhigh_mul := (div_lt_iff₀ hs).mp hhigh
  dsimp [initCorner]
  exact ⟨by linarith, by linarith⟩

private lemma exists_porosity_subbox_cover {n : ℕ} {δ r₀ : ℝ}
    {E : Set (EuclideanSpace ℝ (Fin n))} (hpor : IsUniformlyPorousWith δ r₀ E)
    (a : Fin n → ℝ) {s : ℝ} (hs_pos : 0 < s) (hs_le : s ≤ r₀ / 2) :
    ∃ sub : Finset (Fin n → ℝ), sub.card ≤ porosityDivisor n δ ^ n - 1 ∧
      box a s ∩ E ⊆ ⋃ c ∈ sub, box c (s / porosityDivisor n δ) := by
  classical
  set M : ℕ := porosityDivisor n δ
  have hM_ge4 : 4 ≤ M := four_le_porosityDivisor n δ
  have hM_pos : 0 < M := porosityDivisor_pos n δ
  have hM_real_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM_pos
  have h4_dvd : 4 ∣ M := four_dvd_porosityDivisor n δ
  let subCorner : (Fin n → Fin M) → (Fin n → ℝ) := fun m i ↦ a i + (m i : ℝ) * (s / M)
  let Qmid : Set (EuclideanSpace ℝ (Fin n)) := box (fun i ↦ a i + s / 4) (s / 2)
  -- Step 1: Exhibit a subcube disjoint from `E` (via a ball hole or directly inside `Qmid`).
  have hex_disj : ∃ mBad : Fin n → Fin M,
      Disjoint (box (subCorner mBad) (s / M)) E := by
    by_cases hmid : (Qmid ∩ E).Nonempty
    · obtain ⟨x₀, hx₀_mid, hx₀_E⟩ := hmid
      have hball_sub : Metric.ball x₀ (s / 4) ⊆ box a s := fun z hz i ↦ by
        have hzi : |z i - x₀ i| < s / 4 :=
          (abs_coord_sub_le_dist z x₀ i).trans_lt (Metric.mem_ball.mp hz)
        have hzi' := abs_lt.mp hzi
        have hx₀i := hx₀_mid i
        exact ⟨by linarith [hx₀i.1], by linarith [hx₀i.2]⟩
      have hs4_pos : 0 < s / 4 := by linarith
      have hs4_lt : s / 4 < r₀ := by linarith [hpor.2.1]
      obtain ⟨y, hy_ball⟩ := hpor.2.2 x₀ hx₀_E (s / 4) hs4_pos hs4_lt
      have hy_box : y ∈ box a s :=
        hball_sub (hy_ball (Metric.mem_ball_self (mul_pos hpor.1 hs4_pos))).1
      obtain ⟨mBad, hmBad⟩ := mem_iUnion.mp (box_subset_iUnion_subbox hM_pos a hs_pos hy_box)
      refine ⟨mBad, Set.disjoint_left.mpr fun z hz hzE ↦ ?_⟩
      have hdist_zy : dist z y ≤ Real.sqrt n * (s / M) :=
        dist_le_of_mem_box (div_nonneg hs_pos.le hM_real_pos.le) hz hmBad
      have hrad_lt : Real.sqrt n * (s / M) < δ * (s / 4) := by
        have hsqrt : Real.sqrt n / (M : ℝ) < δ / 4 := sqrt_div_porosityDivisor_lt n hpor.1
        calc
          Real.sqrt n * (s / M) = (Real.sqrt n / (M : ℝ)) * s := by ring
          _ < (δ / 4) * s := mul_lt_mul_of_pos_right hsqrt hs_pos
          _ = δ * (s / 4) := by ring
      exact (hy_ball (Metric.mem_ball.mpr (hdist_zy.trans_lt hrad_lt))).2 hzE
    · have hm4_lt : M / 4 < M := Nat.div_lt_self hM_pos (by norm_num)
      let mBad : Fin n → Fin M := fun _ ↦ ⟨M / 4, hm4_lt⟩
      have hm4_real : ((M / 4 : ℕ) : ℝ) * (s / M) = s / 4 := by
        obtain ⟨k, hk⟩ := h4_dvd
        have hk_pos : 0 < k := by
          by_contra hk0
          have hk_eq : k = 0 := by omega
          rw [hk_eq, mul_zero] at hk
          omega
        have hk_ne : (k : ℝ) ≠ 0 := (Nat.cast_pos.mpr hk_pos).ne'
        have hdiv : M / 4 = k := by rw [hk, Nat.mul_div_right _ (by norm_num)]
        rw [hdiv, hk]
        push_cast
        field_simp [hk_ne]
      have hsub_mid : box (subCorner mBad) (s / M) ⊆ Qmid := fun z hz i ↦ by
        have hzi := hz i
        dsimp [subCorner, mBad] at hzi
        rw [hm4_real] at hzi
        have hM4_real : (4 : ℝ) ≤ M := by exact_mod_cast hM_ge4
        have hsM_le : s / M ≤ s / 2 :=
          div_le_div_of_nonneg_left hs_pos.le zero_lt_two (by linarith)
        exact ⟨hzi.1, by linarith [hzi.2]⟩
      refine ⟨mBad, Set.disjoint_left.mpr fun z hz hzE ↦ ?_⟩
      exact hmid ⟨z, hsub_mid hz, hzE⟩
  -- Step 2: Cover `box a s ∩ E` by the remaining at most `M ^ n - 1` subcubes.
  obtain ⟨mBad, hmBad_disj⟩ := hex_disj
  let idxSet : Finset (Fin n → Fin M) := Finset.univ.erase mBad
  refine ⟨idxSet.image subCorner, ?_, ?_⟩
  · calc
      (idxSet.image subCorner).card ≤ idxSet.card := Finset.card_image_le
      _ = M ^ n - 1 := by
        simp [idxSet, Finset.card_erase_of_mem (Finset.mem_univ mBad)]
  · rintro x ⟨hx_box, hxE⟩
    obtain ⟨m, hm_box⟩ := mem_iUnion.mp (box_subset_iUnion_subbox hM_pos a hs_pos hx_box)
    have hm_ne : m ≠ mBad := by
      rintro rfl
      exact Set.disjoint_left.mp hmBad_disj hm_box hxE
    exact mem_iUnion₂.mpr ⟨subCorner m,
      Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hm_ne, Finset.mem_univ m⟩), hm_box⟩

private lemma exists_iterated_box_cover {n : ℕ} {δ r₀ : ℝ}
    {E : Set (EuclideanSpace ℝ (Fin n))} (hpor : IsUniformlyPorousWith δ r₀ E)
    (corners₀ : Finset (Fin n → ℝ)) {s₀ : ℝ} (hs₀_pos : 0 < s₀) (hs₀_le : s₀ ≤ r₀ / 2)
    (hcov₀ : E ⊆ ⋃ a ∈ corners₀, box a s₀) (j : ℕ) :
    ∃ corners : Finset (Fin n → ℝ),
      corners.card ≤ corners₀.card * (porosityDivisor n δ ^ n - 1) ^ j ∧
      E ⊆ ⋃ a ∈ corners, box a (s₀ * (porosityDivisor n δ : ℝ)⁻¹ ^ j) := by
  classical
  set M : ℕ := porosityDivisor n δ
  have hM_ge4 : 4 ≤ M := four_le_porosityDivisor n δ
  have hM_pos : 0 < M := porosityDivisor_pos n δ
  have hM_real_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM_pos
  have hMinv_le1 : (M : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ M))
  induction j with
  | zero =>
    exact ⟨corners₀, by simp, by simpa using hcov₀⟩
  | succ j ih =>
    obtain ⟨corners, hcard, hcov⟩ := ih
    let s : ℝ := s₀ * (M : ℝ)⁻¹ ^ j
    have hs_pos : 0 < s := mul_pos hs₀_pos (pow_pos (inv_pos.mpr hM_real_pos) j)
    have hs_le : s ≤ r₀ / 2 := by
      have hpow_le : (M : ℝ)⁻¹ ^ j ≤ 1 := pow_le_one₀ (inv_nonneg.mpr hM_real_pos.le) hMinv_le1
      calc
        s = s₀ * (M : ℝ)⁻¹ ^ j := rfl
        _ ≤ s₀ * 1 := mul_le_mul_of_nonneg_left hpow_le hs₀_pos.le
        _ = s₀ := mul_one s₀
        _ ≤ r₀ / 2 := hs₀_le
    choose sub hsub_card hsub_cov using fun a : Fin n → ℝ ↦
      exists_porosity_subbox_cover hpor a hs_pos hs_le
    refine ⟨corners.biUnion sub, ?_, ?_⟩
    · calc
        (corners.biUnion sub).card ≤ ∑ a ∈ corners, (sub a).card := Finset.card_biUnion_le
        _ ≤ ∑ _a ∈ corners, (M ^ n - 1) := Finset.sum_le_sum fun a _ ↦ hsub_card a
        _ = corners.card * (M ^ n - 1) := by simp
        _ ≤ corners₀.card * (M ^ n - 1) ^ j * (M ^ n - 1) :=
          Nat.mul_le_mul_right _ hcard
        _ = corners₀.card * (M ^ n - 1) ^ (j + 1) := by rw [mul_assoc, pow_succ]
    · intro x hxE
      obtain ⟨a, ha_mem, hx_box⟩ := mem_iUnion₂.mp (hcov hxE)
      obtain ⟨c, hc_mem, hx_sub⟩ := mem_iUnion₂.mp (hsub_cov a ⟨hx_box, hxE⟩)
      have hs_succ : s / (M : ℝ) = s₀ * (M : ℝ)⁻¹ ^ (j + 1) := by
        dsimp [s]
        rw [div_eq_mul_inv, pow_succ]
        ring
      rw [hs_succ] at hx_sub
      exact mem_iUnion₂.mpr ⟨c, Finset.mem_biUnion.mpr ⟨a, ha_mem, hc_mem⟩, hx_sub⟩

/-- **Porosity Hausdorff measure drop bound**: if $E \subseteq \mathbb{R}^n$ ($n \ge 1$) is
bounded and uniformly $\delta$-porous up to scale $r_0 > 0$, then its
$(n - \Delta(n, \delta))$-dimensional Hausdorff measure is finite. -/
theorem hausdorffMeasure_sub_porosityDimDrop_lt_top {n : ℕ} [NeZero n] {δ r₀ : ℝ}
    {E : Set (EuclideanSpace ℝ (Fin n))} (hbdd : Bornology.IsBounded E)
    (hpor : IsUniformlyPorousWith δ r₀ E) :
    μH[(n : ℝ) - porosityDimDrop n δ] E < ⊤ := by
  classical
  -- Step 1: Cover `E` by finitely many initial cubes of side `s₀ ≤ r₀ / 2` and iterate subdivision.
  have hn : 0 < n := NeZero.pos n
  set M : ℕ := porosityDivisor n δ
  set d : ℝ := (n : ℝ) - porosityDimDrop n δ
  have hd_pos : 0 < d := sub_porosityDimDrop_pos hn δ
  let s₀ : ℝ := min (r₀ / 2) 1
  have hs₀_pos : 0 < s₀ := lt_min (half_pos hpor.pos_radius) zero_lt_one
  have hs₀_le : s₀ ≤ r₀ / 2 := min_le_left _ _
  obtain ⟨corners₀, hcov₀⟩ := bounded_subset_iUnion_box hbdd hs₀_pos
  choose cover hcover_card hcover_cov using fun j : ℕ ↦
    exists_iterated_box_cover hpor corners₀ hs₀_pos hs₀_le hcov₀ j
  -- Step 2: Show cube radii tend to `0` and bound the `j`-th stage `d`-dimensional diameter sum.
  have hM_ge4 : 4 ≤ M := four_le_porosityDivisor n δ
  have hM_real_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (porosityDivisor_pos n δ)
  have hMinv_nonneg : 0 ≤ (M : ℝ)⁻¹ := inv_nonneg.mpr hM_real_pos.le
  have hMinv_lt1 : (M : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast (by omega : 1 < M))
  let side : ℕ → ℝ := fun j ↦ s₀ * (M : ℝ)⁻¹ ^ j
  let rad : ℕ → ℝ≥0∞ := fun j ↦ ENNReal.ofReal (Real.sqrt n * side j)
  have hrad_tendsto : Tendsto rad atTop (𝓝 0) := by
    have hpow : Tendsto (fun j : ℕ ↦ (M : ℝ)⁻¹ ^ j) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hMinv_nonneg hMinv_lt1
    have hreal : Tendsto (fun j : ℕ ↦ Real.sqrt n * side j) atTop (𝓝 0) := by
      simpa [side] using (hpow.const_mul s₀).const_mul (Real.sqrt n)
    simpa [rad, ENNReal.ofReal_zero, Function.comp_def] using
      (ENNReal.continuous_ofReal.tendsto 0).comp hreal
  let t : ∀ j : ℕ, ↥(cover j) → Set (EuclideanSpace ℝ (Fin n)) :=
    fun j a ↦ box a.1 (side j)
  have ht_diam : ∀ᶠ j in atTop, ∀ a : ↥(cover j), Metric.ediam (t j a) ≤ rad j :=
    Eventually.of_forall fun j a ↦
      ediam_box_le a.1 (mul_nonneg hs₀_pos.le (pow_nonneg hMinv_nonneg j))
  have ht_cov : ∀ᶠ j in atTop, E ⊆ ⋃ a : ↥(cover j), t j a := by
    refine Eventually.of_forall fun j x hx ↦ ?_
    obtain ⟨a, ha_mem, hx_box⟩ := mem_iUnion₂.mp (hcover_cov j hx)
    exact mem_iUnion.mpr ⟨⟨a, ha_mem⟩, hx_box⟩
  have hscale : ((M ^ n - 1 : ℕ) : ℝ) * (M : ℝ)⁻¹ ^ d = 1 :=
    pow_sub_one_mul_inv_rpow_eq_one hn δ
  have hbase_pos : 0 < Real.sqrt n * s₀ :=
    mul_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)) hs₀_pos
  have hsum_le : ∀ᶠ j in atTop,
      ∑ a : ↥(cover j), Metric.ediam (t j a) ^ d ≤
        ENNReal.ofReal ((corners₀.card : ℝ) * (Real.sqrt n * s₀) ^ d) := by
    refine Eventually.of_forall fun j ↦ ?_
    have hpowj_pos : 0 < (M : ℝ)⁻¹ ^ j := pow_pos (inv_pos.mpr hM_real_pos) j
    have hrpow_j : (rad j) ^ d =
        ENNReal.ofReal ((Real.sqrt n * s₀) ^ d * ((M : ℝ)⁻¹ ^ d) ^ j) := by
      dsimp [rad, side]
      rw [← mul_assoc, ENNReal.ofReal_rpow_of_pos (mul_pos hbase_pos hpowj_pos),
        Real.mul_rpow hbase_pos.le hpowj_pos.le, ← Real.rpow_natCast ((M : ℝ)⁻¹),
        ← Real.rpow_mul hMinv_nonneg, mul_comm (j : ℝ) d, Real.rpow_mul hMinv_nonneg,
        Real.rpow_natCast]
    calc
      ∑ a : ↥(cover j), Metric.ediam (t j a) ^ d
        ≤ ∑ _a : ↥(cover j), (rad j) ^ d :=
          Finset.sum_le_sum fun a _ ↦ ENNReal.rpow_le_rpow
            (ediam_box_le a.1 (mul_nonneg hs₀_pos.le (pow_nonneg hMinv_nonneg j))) hd_pos.le
      _ = ((cover j).card : ℝ≥0∞) * (rad j) ^ d := by
          simp [Finset.sum_const]
      _ ≤ ((corners₀.card * (M ^ n - 1) ^ j : ℕ) : ℝ≥0∞) * (rad j) ^ d := by
          gcongr
          exact_mod_cast hcover_card j
      _ = ENNReal.ofReal ((corners₀.card : ℝ) * (Real.sqrt n * s₀) ^ d) := by
          rw [hrpow_j, ← ENNReal.ofReal_natCast, Nat.cast_mul, Nat.cast_pow,
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          calc
            (corners₀.card : ℝ) * ((M ^ n - 1 : ℕ) : ℝ) ^ j *
                ((Real.sqrt n * s₀) ^ d * ((M : ℝ)⁻¹ ^ d) ^ j)
              = (corners₀.card : ℝ) * (Real.sqrt n * s₀) ^ d *
                  (((M ^ n - 1 : ℕ) : ℝ) * (M : ℝ)⁻¹ ^ d) ^ j := by
                rw [mul_pow]; ring
            _ = (corners₀.card : ℝ) * (Real.sqrt n * s₀) ^ d := by
                rw [hscale, one_pow, mul_one]
  -- Step 3: Conclude finiteness of `μH[d] E` via the liminf covering bound.
  exact ((Measure.hausdorffMeasure_le_liminf_sum d E rad hrad_tendsto t ht_diam ht_cov).trans
    (liminf_le_of_frequently_le' hsum_le.frequently)).trans_lt ENNReal.ofReal_lt_top

/-- Hausdorff dimension upper bound for uniformly porous sets in $\mathbb{R}^n$:
if $E \subseteq \mathbb{R}^n$ ($n \ge 1$) is uniformly $\delta$-porous up to scale $r_0 > 0$, then
$\dim_{\mathrm{H}}(E) \le n - \Delta(n, \delta)$. -/
theorem dimH_le_sub_porosityDimDrop {n : ℕ} [NeZero n] {δ r₀ : ℝ}
    {E : Set (EuclideanSpace ℝ (Fin n))} (hpor : IsUniformlyPorousWith δ r₀ E) :
    dimH E ≤ ENNReal.ofReal ((n : ℝ) - porosityDimDrop n δ) := by
  have hn : 0 < n := NeZero.pos n
  have hd_pos : 0 < (n : ℝ) - porosityDimDrop n δ := sub_porosityDimDrop_pos hn δ
  let dNN : ℝ≥0 := ⟨(n : ℝ) - porosityDimDrop n δ, hd_pos.le⟩
  have hdNN : (dNN : ℝ) = (n : ℝ) - porosityDimDrop n δ := rfl
  have hd_eq : (dNN : ℝ≥0∞) = ENNReal.ofReal ((n : ℝ) - porosityDimDrop n δ) := by
    rw [← ENNReal.ofReal_coe_nnreal, hdNN]
  have hcov : E = ⋃ k : ℕ, E ∩ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (k : ℝ) := by
    ext x
    simp only [mem_iUnion, mem_inter_iff, Metric.mem_closedBall, dist_zero_right]
    refine ⟨fun hx ↦ ?_, fun ⟨_, hx, _⟩ ↦ hx⟩
    obtain ⟨k, hk⟩ := exists_nat_ge ‖x‖
    exact ⟨k, hx, hk⟩
  rw [hcov, dimH_iUnion]
  refine iSup_le fun k ↦ ?_
  let Ek : Set (EuclideanSpace ℝ (Fin n)) :=
    E ∩ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (k : ℝ)
  have hbdd_k : Bornology.IsBounded Ek :=
    Metric.isBounded_closedBall.subset inter_subset_right
  have hpor_k : IsUniformlyPorousWith δ r₀ Ek := hpor.mono_set inter_subset_left
  have hmeas_lt : μH[(dNN : ℝ)] Ek < ⊤ := by
    rw [hdNN]
    exact hausdorffMeasure_sub_porosityDimDrop_lt_top hbdd_k hpor_k
  exact (dimH_le_of_hausdorffMeasure_ne_top (d := dNN) hmeas_lt.ne).trans_eq hd_eq

private lemma exists_hausdorffMeasure_sub_eq_zero_of_isUniformlyPorousWith {n : ℕ} [NeZero n]
    {δ r₀ : ℝ} {E : Set (EuclideanSpace ℝ (Fin n))} (hpor : IsUniformlyPorousWith δ r₀ E) :
    ∃ ε : ℝ, 0 < ε ∧ ε < n ∧ μH[(n : ℝ) - ε] E = 0 := by
  have hn : 0 < n := NeZero.pos n
  have hdrop_pos : 0 < porosityDimDrop n δ := porosityDimDrop_pos hn δ
  have hdrop_lt : porosityDimDrop n δ < n := porosityDimDrop_lt hn δ
  let ε : ℝ := porosityDimDrop n δ / 2
  have hε_pos : 0 < ε := half_pos hdrop_pos
  have hε_lt : ε < n := (half_lt_self hdrop_pos).trans hdrop_lt
  have hd_pos : 0 < (n : ℝ) - ε := sub_pos.mpr hε_lt
  let dNN : ℝ≥0 := ⟨(n : ℝ) - ε, hd_pos.le⟩
  have hdNN : (dNN : ℝ) = (n : ℝ) - ε := rfl
  have hdim_lt : dimH E < (dNN : ℝ≥0∞) := by
    refine (dimH_le_sub_porosityDimDrop hpor).trans_lt ?_
    rw [← ENNReal.ofReal_coe_nnreal, hdNN]
    refine (ENNReal.ofReal_lt_ofReal_iff hd_pos).mpr ?_
    dsimp [ε]
    linarith
  refine ⟨ε, hε_pos, hε_lt, ?_⟩
  rw [← hdNN]
  exact hausdorffMeasure_of_dimH_lt hdim_lt

/-- Existence of a positive dimension drop $\varepsilon \in (0, n)$ with
$\mathcal{H}^{n - \varepsilon}(E) < \infty$ for any uniformly porous set
$E \subseteq \mathbb{R}^n$ ($n \ge 1$). -/
theorem exists_hausdorffMeasure_sub_lt_top_of_isUniformlyPorousWith {n : ℕ} [NeZero n]
    {δ r₀ : ℝ} {E : Set (EuclideanSpace ℝ (Fin n))} (hpor : IsUniformlyPorousWith δ r₀ E) :
    ∃ ε : ℝ, 0 < ε ∧ ε < n ∧ μH[(n : ℝ) - ε] E < ⊤ := by
  obtain ⟨ε, hε_pos, hε_lt, hzero⟩ :=
    exists_hausdorffMeasure_sub_eq_zero_of_isUniformlyPorousWith hpor
  exact ⟨ε, hε_pos, hε_lt, hzero.symm ▸ ENNReal.zero_lt_top⟩

/-- Every uniformly porous subset of $\mathbb{R}^n$ ($n \ge 1$) has Hausdorff dimension strictly
less than $n$. -/
theorem dimH_lt_of_isUniformlyPorous {n : ℕ} [NeZero n] {E : Set (EuclideanSpace ℝ (Fin n))}
    (hpor : IsUniformlyPorous E) : dimH E < n := by
  obtain ⟨δ, r₀, h⟩ := hpor
  have hn : 0 < n := NeZero.pos n
  have hdrop_pos : 0 < porosityDimDrop n δ := porosityDimDrop_pos hn δ
  refine (dimH_le_sub_porosityDimDrop h).trans_lt ?_
  rw [← ENNReal.ofReal_natCast]
  exact (ENNReal.ofReal_lt_ofReal_iff (Nat.cast_pos.mpr hn)).mpr (by linarith)

/-- Every uniformly porous subset $E \subseteq \mathbb{R}^n$ ($n \ge 1$) has vanishing
$(n - \varepsilon)$-dimensional Hausdorff measure for some $\varepsilon \in (0, n)$. -/
theorem exists_hausdorffMeasure_sub_eq_zero_of_isUniformlyPorous {n : ℕ} [NeZero n]
    {E : Set (EuclideanSpace ℝ (Fin n))} (hpor : IsUniformlyPorous E) :
    ∃ ε : ℝ, 0 < ε ∧ ε < n ∧ μH[(n : ℝ) - ε] E = 0 :=
  let ⟨_, _, h⟩ := hpor
  exists_hausdorffMeasure_sub_eq_zero_of_isUniformlyPorousWith h

end HausdorffBound

/-! ### Concrete Witnesses in `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

/-- The coordinate hyperplane $\{x \in \mathbb{R}^2 : x_1 = 0\}$ is uniformly porous with constant
$1 / 2$ up to scale $1$. -/
theorem isUniformlyPorousWith_hyperplane_fin2 :
    IsUniformlyPorousWith (1 / 2) 1 {x : EuclideanSpace ℝ (Fin 2) | x 1 = 0} := by
  refine ⟨by norm_num, zero_lt_one, fun x hx r hr _ ↦ ?_⟩
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have he₁_norm : ‖e₁‖ = 1 := by simp [e₁]
  let y : EuclideanSpace ℝ (Fin 2) := x + (r / 2) • e₁
  refine ⟨y, fun z hz ↦ ?_⟩
  have hz_ball : dist z y < r / 2 := by
    have h := Metric.mem_ball.mp hz
    linarith
  have hyx : dist y x = r / 2 := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, he₁_norm, mul_one,
      Real.norm_of_nonneg (half_pos hr).le]
  refine ⟨Metric.mem_ball.mpr ?_, fun hz_mem ↦ ?_⟩
  · exact (dist_triangle z y x).trans_lt (by linarith)
  · have hy1 : y 1 = r / 2 := by
      have hx1 : x 1 = 0 := hx
      simp [y, e₁, hx1]
    have hz1_abs : |z 1 - y 1| < r / 2 := (abs_coord_sub_le_dist z y 1).trans_lt hz_ball
    have hz1_zero : z 1 = 0 := hz_mem
    rw [hz1_zero, hy1, zero_sub, abs_neg, abs_of_pos (half_pos hr)] at hz1_abs
    exact lt_irrefl _ hz1_abs

/-- The coordinate hyperplane $\{x \in \mathbb{R}^2 : x_1 = 0\}$ is uniformly porous. -/
theorem isUniformlyPorous_hyperplane_fin2 :
    IsUniformlyPorous {x : EuclideanSpace ℝ (Fin 2) | x 1 = 0} :=
  isUniformlyPorousWith_hyperplane_fin2.isUniformlyPorous

/-- The open unit ball $B(0, 1) \subseteq \mathbb{R}^2$ is not uniformly porous. -/
theorem not_isUniformlyPorous_ball_fin2 :
    ¬ IsUniformlyPorous (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
  not_isUniformlyPorous_of_nonempty_interior
    (by rw [Metric.isOpen_ball.interior_eq]; exact ⟨0, Metric.mem_ball_self zero_lt_one⟩)

end Witnesses

end MeasureTheory

end
