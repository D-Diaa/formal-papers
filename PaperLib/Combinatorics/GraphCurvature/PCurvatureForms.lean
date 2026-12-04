module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Power Optimization Functions and Algebraic $p$-Curvature Forms

Domain-agnostic real-analytic power optimization functions and homogeneous algebraic curvature
forms arising from the discrete $p$-Laplacian $\Delta_p$, $p$-carré du champ $\Gamma_p$, and
iterated $p$-carré du champ $\Gamma_{2,p}$ on unweighted graphs for $p > 1$.

## Main declarations

- Power optimization functions: `SimpleGraph.pathAuxG`, `SimpleGraph.pathAuxH`,
  `SimpleGraph.leafAuxG`, derivative, monotonicity, and global minimum bounds
  (`SimpleGraph.pathAuxG_ge_min`, `SimpleGraph.pathAuxH_ge_min_of_pos`,
  `SimpleGraph.pathAuxH_ge_min`, `SimpleGraph.leafAuxG_ge_min`, `SimpleGraph.leafAuxG_pos`),
  and all-sign two-variable bounds `SimpleGraph.two_var_power_term_ge_of_ne_zero` and
  `SimpleGraph.two_var_power_term_ge`.
- Path and leaf curvature forms: `SimpleGraph.leafGamma2Form`, `SimpleGraph.pathGamma2Form`,
  `SimpleGraph.path4LowerBound`, `SimpleGraph.path3RatioFun`, non-negativity for $p \ge 2$
  (`SimpleGraph.leafGamma2Form_nonneg`, `SimpleGraph.pathGamma2Form_zero_zero_nonneg`,
  `SimpleGraph.path4LowerBound_nonneg`, `SimpleGraph.pathGamma2Form_ge_sum_sq`,
  `SimpleGraph.pathGamma2Form_nonneg`, `SimpleGraph.pathGamma2Form_neg_nonneg`,
  `SimpleGraph.pathGamma2Form_neg_one_one_neg_one_one`), and subquadratic ($1 < p < 2$)
  divergence (`SimpleGraph.tendsto_path3RatioFun_nhdsGT_zero_atBot`,
  `SimpleGraph.tendsto_path4LowerBound_nhdsGT_zero_atBot`,
  `SimpleGraph.exists_pos_pathGamma2Form_div_lt`,
  `SimpleGraph.exists_pos_pathGamma2Form_one_neg_one_zero_div_lt`,
  `SimpleGraph.exists_pos_pathGamma2Form_c4_div_lt`).
- Star-leaf curvature form and formula: `SimpleGraph.starLeafGamma2Form`,
  `SimpleGraph.starLeafCurvatureFormula`, sharp lower bounds and attainment
  (`SimpleGraph.starLeafCurvatureFormula_mul_rpow`,
  `SimpleGraph.starLeafCurvatureFormula_mul_le_starLeafGamma2Form_of_ne_zero`,
  `SimpleGraph.starLeafCurvatureFormula_mul_le_starLeafGamma2Form`,
  `SimpleGraph.starLeafGamma2Form_one_const_one_div`), linear decrease, negativity threshold,
  and $p = 2$ specialization (`SimpleGraph.starLeafCurvatureFormula_succ_sub`,
  `SimpleGraph.strictAnti_starLeafCurvatureFormula`,
  `SimpleGraph.starLeafCurvatureFormula_neg_iff`, `SimpleGraph.starLeafCurvatureFormula_two`).
- Cartesian product difference form: `SimpleGraph.cartesianGamma2DiffForm`, strict negativity
  witness for $p > 2$ (`SimpleGraph.cartesianGamma2DiffForm_one_zero_one_two`,
  `SimpleGraph.cartesianGamma2DiffForm_one_zero_one_two_lt_zero`), and sum-of-squares
  non-negativity at $p = 2$ (`SimpleGraph.cartesianGamma2DiffForm_two_eq_add_sq`,
  `SimpleGraph.cartesianGamma2DiffForm_two_nonneg`).
-/

open Filter Set
open scoped Topology BigOperators

/-! ### Private Algebraic and Analytic Helpers -/

private lemma rpow_sub_two_mul_self {p x : ℝ} (hx : 0 < x) : x ^ (p - 2) * x = x ^ (p - 1) := by
  rw [← Real.rpow_add_one hx.ne']; congr 1; ring

private lemma rpow_div_rpow_eq {a b c x : ℝ} (hx : 0 < x) (h : a - b = c) :
    x ^ a / x ^ b = x ^ c := by rw [← Real.rpow_sub hx, h]

private lemma abs_rpow_mul_self_sq {p : ℝ} (hp : 1 < p) (A : ℝ) :
    (|A| ^ (p - 2) * A) ^ 2 = |A| ^ (2 * p - 2) := by
  by_cases hA : A = 0
  · subst hA; simp [Real.zero_rpow (by linarith : (2 * p - 2 : ℝ) ≠ 0)]
  · have hA_pos : 0 < |A| := abs_pos.mpr hA
    rw [mul_pow, ← sq_abs A, sq, ← Real.rpow_two, ← Real.rpow_add hA_pos, ← Real.rpow_add hA_pos]
    congr 1; ring

private lemma abs_rpow_sub_two_mul_rpow {p : ℝ} (hp : 1 < p) (A : ℝ) :
    |A| ^ (p - 2) * |A| ^ p = |A| ^ (2 * p - 2) := by
  by_cases hA : A = 0
  · subst hA
    simp [Real.zero_rpow (by linarith : p ≠ 0), Real.zero_rpow (by linarith : (2 * p - 2 : ℝ) ≠ 0)]
  · rw [← Real.rpow_add (abs_pos.mpr hA)]; congr 1; ring

private lemma abs_sq_expand {p : ℝ} (hp : 1 < p) (A B : ℝ) :
    (|A| ^ (p - 2) * A + |B| ^ (p - 2) * B) ^ 2 =
      |A| ^ (2 * p - 2) + 2 * |A| ^ (p - 2) * |B| ^ (p - 2) * (A * B) + |B| ^ (2 * p - 2) := by
  rw [add_sq, abs_rpow_mul_self_sq hp A, abs_rpow_mul_self_sq hp B]; ring

private lemma abs_prod_expand {p : ℝ} (hp : 1 < p) (A B : ℝ) :
    (|A| ^ (p - 2) - |B| ^ (p - 2)) * (|A| ^ p - |B| ^ p) =
      |A| ^ (2 * p - 2) - |A| ^ (p - 2) * |B| ^ p - |B| ^ (p - 2) * |A| ^ p +
        |B| ^ (2 * p - 2) := by
  linear_combination abs_rpow_sub_two_mul_rpow hp A + abs_rpow_sub_two_mul_rpow hp B

private lemma rpow_sub_mul_rpow_sub_nonneg {p x y : ℝ} (hp : 2 ≤ p) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ (x ^ (p - 2) - y ^ (p - 2)) * (x ^ p - y ^ p) := by
  rcases le_total x y with hxy | hyx
  · exact mul_nonneg_of_nonpos_of_nonpos
      (sub_nonpos.mpr (Real.rpow_le_rpow hx hxy (by linarith)))
      (sub_nonpos.mpr (Real.rpow_le_rpow hx hxy (by linarith)))
  · exact mul_nonneg
      (sub_nonneg.mpr (Real.rpow_le_rpow hy hyx (by linarith)))
      (sub_nonneg.mpr (Real.rpow_le_rpow hy hyx (by linarith)))

private lemma tendsto_rpow_nhdsGT_zero_zero {r : ℝ} (hr : 0 < r) :
    Tendsto (fun x : ℝ ↦ x ^ r) (𝓝[>] 0) (𝓝 0) := by
  have hcont : Continuous (fun x : ℝ ↦ x ^ r) := Real.continuous_rpow_const hr.le
  simpa [Real.zero_rpow hr.ne'] using
    (hcont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds

private lemma tendsto_neg_div_rpow_nhdsGT_zero_atBot {p : ℝ} (hp1 : 1 < p) (hp2 : p < 2) :
    Tendsto (fun x : ℝ ↦ -(1 / (2 * p)) * x ^ (p - 2)) (𝓝[>] 0) atBot := by
  have h0 : Tendsto (fun x : ℝ ↦ x ^ (2 - p)) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_rpow_nhdsGT_zero_zero (by linarith),
      eventually_nhdsWithin_of_forall fun x hx ↦ Real.rpow_pos_of_pos hx (2 - p)⟩
  have htop : Tendsto (fun x : ℝ ↦ x ^ (p - 2)) (𝓝[>] 0) atTop := by
    refine (Filter.Tendsto.inv_tendsto_nhdsGT_zero h0).congr'
      (eventually_nhdsWithin_of_forall fun x hx ↦ ?_)
    rw [Pi.inv_apply, ← Real.rpow_neg hx.le]; congr 1; ring
  have hpos : 0 < 1 / (2 * p) := by positivity
  exact htop.const_mul_atTop_of_neg (by linarith)

private lemma exists_pos_div_gammaP_rpow_lt {p : ℝ} (hp1 : 1 < p) {f : ℝ → ℝ}
    (hf : Tendsto f (𝓝[>] 0) atBot) (M : ℝ) :
    ∃ x > 0, f x / (((p - 1) / 2) * (1 + x ^ p)) ^ ((2 * p - 2) / p) < M := by
  have hbase_pos : 0 < (p - 1) / 2 := by linarith
  have hbase : Tendsto (fun x : ℝ ↦ ((p - 1) / 2) * (1 + x ^ p)) (𝓝[>] 0) (𝓝 ((p - 1) / 2)) := by
    simpa using (tendsto_const_nhds (x := (p - 1) / 2)).mul
      ((tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_rpow_nhdsGT_zero_zero (by linarith)))
  have hden := (Real.continuousAt_rpow_const _ ((2 * p - 2) / p)
    (Or.inl hbase_pos.ne')).tendsto.comp hbase
  have hden_pos : 0 < ((p - 1) / 2) ^ ((2 * p - 2) / p) := Real.rpow_pos_of_pos hbase_pos _
  have hdiv : Tendsto (fun x : ℝ ↦ f x / (((p - 1) / 2) * (1 + x ^ p)) ^ ((2 * p - 2) / p))
      (𝓝[>] 0) atBot :=
    (hf.atBot_mul_pos (inv_pos.mpr hden_pos) (hden.inv₀ hden_pos.ne')).congr fun _ ↦
      (div_eq_mul_inv _ _).symm
  exact ((eventually_nhdsWithin_of_forall fun _ hx ↦ hx).and
    (hdiv.eventually (eventually_lt_atBot M))).exists

public section

namespace SimpleGraph

/-! ### 1. Real-Analytic Power Optimization Functions -/

section PowerAuxFunctions

/-- Single-variable power optimization function
$g_p(y) = \frac{1}{2p} y^p - \frac{1}{2(p - 1)} y^{p - 1}$. -/
@[expose]
noncomputable def pathAuxG (p y : ℝ) : ℝ :=
  (1 / (2 * p)) * y ^ p - (1 / (2 * (p - 1))) * y ^ (p - 1)

theorem pathAuxG_def (p y : ℝ) :
    pathAuxG p y = (1 / (2 * p)) * y ^ p - (1 / (2 * (p - 1))) * y ^ (p - 1) := rfl

@[simp] theorem pathAuxG_zero {p : ℝ} (hp : 1 < p) : pathAuxG p 0 = 0 := by
  simp [pathAuxG, Real.zero_rpow (by linarith : p ≠ 0), Real.zero_rpow (by linarith : p - 1 ≠ 0)]

/-- Evaluation of `SimpleGraph.pathAuxG` at `1`. -/
theorem pathAuxG_one (p : ℝ) : pathAuxG p 1 = 1 / (2 * p) - 1 / (2 * (p - 1)) := by simp [pathAuxG]

/-- Simplified value $g_p(1) = -\frac{1}{2p(p - 1)}$ for $p > 1$. -/
theorem pathAuxG_one_eq {p : ℝ} (hp : 1 < p) :
    pathAuxG p 1 = -(1 / (2 * p * (p - 1))) := by
  have ⟨hp0, hp1⟩ : p ≠ 0 ∧ p - 1 ≠ 0 := ⟨by linarith, by linarith⟩
  rw [pathAuxG_one]; field_simp [hp0, hp1]; ring

/-- Derivative $g_p'(y) = \frac{1}{2} y^{p - 2} (y - 1)$ at $y > 0$ for $p > 1$. -/
theorem hasDerivAt_pathAuxG {p : ℝ} (hp : 1 < p) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (pathAuxG p) ((1 / 2) * y ^ (p - 2) * (y - 1)) y := by
  have ⟨hp0, hp1⟩ : p ≠ 0 ∧ p - 1 ≠ 0 := ⟨by linarith, by linarith⟩
  have hsub : HasDerivAt (pathAuxG p)
      ((1 / (2 * p)) * (p * y ^ (p - 1)) - (1 / (2 * (p - 1))) * ((p - 1) * y ^ (p - 1 - 1))) y :=
    ((Real.hasDerivAt_rpow_const (p := p) (Or.inl hy.ne')).const_mul _).sub
      ((Real.hasDerivAt_rpow_const (p := p - 1) (Or.inl hy.ne')).const_mul _)
  convert hsub using 1
  rw [← rpow_sub_two_mul_self hy, show p - 1 - 1 = p - 2 by ring]; field_simp [hp0, hp1]

/-- Continuity of `SimpleGraph.pathAuxG p` on $[0, \infty)$ for $p > 1$. -/
theorem continuousOn_pathAuxG {p : ℝ} (hp : 1 < p) : ContinuousOn (pathAuxG p) (Ici 0) :=
  ((continuous_const.mul (Real.continuous_rpow_const (by linarith))).sub
    (continuous_const.mul (Real.continuous_rpow_const (by linarith)))).continuousOn

/-- For $p > 1$, `SimpleGraph.pathAuxG p` is antitone on $[0, 1]$. -/
theorem antitoneOn_pathAuxG {p : ℝ} (hp : 1 < p) : AntitoneOn (pathAuxG p) (Icc 0 1) := by
  refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
    ((continuousOn_pathAuxG hp).mono Icc_subset_Ici_self) ?_ ?_
  · rw [interior_Icc]
    exact fun y hy ↦ (hasDerivAt_pathAuxG hp hy.1).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]; intro y hy; have hy0 : 0 < y := hy.1
    rw [(hasDerivAt_pathAuxG hp hy0).deriv]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith [hy.2])

/-- For $p > 1$, `SimpleGraph.pathAuxG p` is monotone on $[1, \infty)$. -/
theorem monotoneOn_pathAuxG {p : ℝ} (hp : 1 < p) : MonotoneOn (pathAuxG p) (Ici 1) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ici 1)
    ((continuousOn_pathAuxG hp).mono (Ici_subset_Ici.mpr zero_le_one)) ?_ ?_
  · rw [interior_Ici]
    exact fun y hy ↦
      (hasDerivAt_pathAuxG hp (lt_trans zero_lt_one hy)).differentiableAt.differentiableWithinAt
  · rw [interior_Ici]; intro y hy; have hy0 : 0 < y := lt_trans zero_lt_one hy
    rw [(hasDerivAt_pathAuxG hp hy0).deriv]
    exact mul_nonneg (by positivity) (by linarith [hy.out])

/-- Sharp global minimum of `SimpleGraph.pathAuxG p` on $[0, \infty)$, attained at $1$. -/
theorem pathAuxG_ge_min {p : ℝ} (hp : 1 < p) {y : ℝ} (hy : 0 ≤ y) :
    -(1 / (2 * p * (p - 1))) ≤ pathAuxG p y := by
  rw [← pathAuxG_one_eq hp]
  rcases le_total y 1 with hy1 | h1y
  · exact antitoneOn_pathAuxG hp ⟨hy, hy1⟩ ⟨zero_le_one, le_rfl⟩ hy1
  · exact monotoneOn_pathAuxG hp le_rfl h1y h1y

/-- Two-variable homogeneous power optimization function
$h_p(x, z) = \frac{1}{2p} x^{p - 2} z^p - \frac{1}{2(p - 1)} x^{p - 1} z^{p - 1}$. -/
@[expose]
noncomputable def pathAuxH (p x z : ℝ) : ℝ :=
  (1 / (2 * p)) * x ^ (p - 2) * z ^ p - (1 / (2 * (p - 1))) * x ^ (p - 1) * z ^ (p - 1)

theorem pathAuxH_def (p x z : ℝ) :
    pathAuxH p x z =
      (1 / (2 * p)) * x ^ (p - 2) * z ^ p - (1 / (2 * (p - 1))) * x ^ (p - 1) * z ^ (p - 1) := rfl

@[simp] theorem pathAuxH_zero {p : ℝ} (hp : 1 < p) (x : ℝ) : pathAuxH p x 0 = 0 := by
  simp [pathAuxH, Real.zero_rpow (by linarith : p ≠ 0), Real.zero_rpow (by linarith : p - 1 ≠ 0)]

/-- Homogeneity reduction $h_p(x, z) = x^{2p - 2} g_p(z / x)$ for $p > 1$, $x > 0$, $z \ge 0$. -/
theorem pathAuxH_eq_mul_pathAuxG {p : ℝ} (hp : 1 < p) {x : ℝ} (hx : 0 < x) {z : ℝ} (hz : 0 ≤ z) :
    pathAuxH p x z = x ^ (2 * p - 2) * pathAuxG p (z / x) := by
  rcases hz.eq_or_lt with rfl | hz_pos
  · simp [pathAuxH_zero hp, pathAuxG_zero hp]
  · have h1 := rpow_div_rpow_eq hx (show 2 * p - 2 - p = p - 2 by ring)
    have h2 := rpow_div_rpow_eq hx (show 2 * p - 2 - (p - 1) = p - 1 by ring)
    rw [pathAuxH, pathAuxG, Real.div_rpow hz_pos.le hx.le, Real.div_rpow hz_pos.le hx.le]
    linear_combination -(1 / (2 * p)) * z ^ p * h1 + (1 / (2 * (p - 1))) * z ^ (p - 1) * h2

/-- Diagonal evaluation $h_p(x, x) = -\frac{1}{2p(p - 1)} x^{2p - 2}$ for $p > 1$ and $x \ge 0$. -/
theorem pathAuxH_self {p : ℝ} (hp : 1 < p) {x : ℝ} (hx : 0 ≤ x) :
    pathAuxH p x x = -(1 / (2 * p * (p - 1))) * x ^ (2 * p - 2) := by
  rcases hx.eq_or_lt with rfl | hx_pos
  · rw [pathAuxH_zero hp, Real.zero_rpow (by linarith : (2 * p - 2 : ℝ) ≠ 0), mul_zero]
  · rw [pathAuxH_eq_mul_pathAuxG hp hx_pos hx_pos.le, div_self hx_pos.ne', pathAuxG_one_eq hp,
      mul_comm]

/-- Derivative $\partial_z h_p(x, z) = \frac{1}{2} x^{p - 2} z^{p - 2} (z - x)$ for $x, z > 0$. -/
theorem hasDerivAt_pathAuxH {p : ℝ} (hp : 1 < p) {x z : ℝ} (hx : 0 < x) (hz : 0 < z) :
    HasDerivAt (pathAuxH p x) ((1 / 2) * x ^ (p - 2) * z ^ (p - 2) * (z - x)) z := by
  have ⟨hp0, hp1⟩ : p ≠ 0 ∧ p - 1 ≠ 0 := ⟨by linarith, by linarith⟩
  have hsub : HasDerivAt (pathAuxH p x)
      ((1 / (2 * p)) * x ^ (p - 2) * (p * z ^ (p - 1)) -
        (1 / (2 * (p - 1))) * x ^ (p - 1) * ((p - 1) * z ^ (p - 1 - 1))) z :=
    ((Real.hasDerivAt_rpow_const (p := p) (Or.inl hz.ne')).const_mul _).sub
      ((Real.hasDerivAt_rpow_const (p := p - 1) (Or.inl hz.ne')).const_mul _)
  convert hsub using 1
  rw [← rpow_sub_two_mul_self hz, ← rpow_sub_two_mul_self hx, show p - 1 - 1 = p - 2 by ring]
  field_simp [hp0, hp1]

/-- Sharp lower bound on `SimpleGraph.pathAuxH p x z` for $p > 1$, $x > 0$, $z \ge 0$. -/
theorem pathAuxH_ge_min_of_pos {p : ℝ} (hp : 1 < p) {x z : ℝ} (hx : 0 < x) (hz : 0 ≤ z) :
    -(1 / (2 * p * (p - 1))) * x ^ (2 * p - 2) ≤ pathAuxH p x z := by
  rw [pathAuxH_eq_mul_pathAuxG hp hx hz, mul_comm (-(1 / (2 * p * (p - 1))))]
  exact mul_le_mul_of_nonneg_left (pathAuxG_ge_min hp (div_nonneg hz hx.le))
    (Real.rpow_nonneg hx.le _)

/-- Sharp lower bound on `SimpleGraph.pathAuxH p x z` for $p \ge 2$ and all $x, z \ge 0$. -/
theorem pathAuxH_ge_min {p : ℝ} (hp : 2 ≤ p) {x z : ℝ} (hx : 0 ≤ x) (hz : 0 ≤ z) :
    -(1 / (2 * p * (p - 1))) * x ^ (2 * p - 2) ≤ pathAuxH p x z := by
  rcases hx.eq_or_lt with rfl | hx_pos
  · rw [pathAuxH, Real.zero_rpow (by linarith : (2 * p - 2 : ℝ) ≠ 0),
      Real.zero_rpow (by linarith : p - 1 ≠ 0)]
    simp only [mul_zero, zero_mul, sub_zero]; positivity
  · exact pathAuxH_ge_min_of_pos (by linarith) hx_pos hz

/-- Leaf power optimization function
$g_p^{\mathrm{leaf}}(x) = \frac{1}{p - 1} + \frac{1}{2p} |x|^p - \frac{1}{2(p - 1)} |x|^{p-2} x$. -/
@[expose]
noncomputable def leafAuxG (p x : ℝ) : ℝ :=
  (1 / (p - 1)) + (1 / (2 * p)) * |x| ^ p - (1 / (2 * (p - 1))) * |x| ^ (p - 2) * x

theorem leafAuxG_def (p x : ℝ) :
    leafAuxG p x =
      (1 / (p - 1)) + (1 / (2 * p)) * |x| ^ p - (1 / (2 * (p - 1))) * |x| ^ (p - 2) * x := rfl

@[simp] theorem leafAuxG_zero {p : ℝ} (hp : 1 < p) : leafAuxG p 0 = 1 / (p - 1) := by
  simp [leafAuxG, Real.zero_rpow (by linarith : p ≠ 0)]

/-- Evaluation of `SimpleGraph.leafAuxG` at `1`. -/
theorem leafAuxG_one (p : ℝ) :
    leafAuxG p 1 = 1 / (p - 1) + 1 / (2 * p) - 1 / (2 * (p - 1)) := by simp [leafAuxG]

/-- Simplified value $g_p^{\mathrm{leaf}}(1) = \frac{1}{2p} + \frac{1}{2(p - 1)}$ for $p > 1$. -/
theorem leafAuxG_one_eq {p : ℝ} (hp : 1 < p) :
    leafAuxG p 1 = 1 / (2 * p) + 1 / (2 * (p - 1)) := by
  have hp1 : p - 1 ≠ 0 := by linarith
  rw [leafAuxG_one]; field_simp [hp1]; ring

/-- For $p > 1$ and $x \ge 0$, `SimpleGraph.leafAuxG p x` equals $\frac{1}{p - 1} + g_p(x)$. -/
theorem leafAuxG_eq_add_pathAuxG_of_nonneg {p : ℝ} (hp : 1 < p) {x : ℝ} (hx : 0 ≤ x) :
    leafAuxG p x = 1 / (p - 1) + pathAuxG p x := by
  rcases hx.eq_or_lt with rfl | hx_pos
  · simp [leafAuxG_zero hp, pathAuxG_zero hp]
  · rw [leafAuxG, pathAuxG, abs_of_pos hx_pos, mul_assoc (1 / (2 * (p - 1))),
      rpow_sub_two_mul_self hx_pos]; ring

/-- Derivative $(g_p^{\mathrm{leaf}})'(x) = \frac{1}{2} x^{p - 2} (x - 1)$ at $x > 0$. -/
theorem hasDerivAt_leafAuxG_of_pos {p : ℝ} (hp : 1 < p) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (leafAuxG p) ((1 / 2) * x ^ (p - 2) * (x - 1)) x :=
  ((hasDerivAt_pathAuxG hp hx).const_add (1 / (p - 1))).congr_of_eventuallyEq
    (Filter.eventually_of_mem (Ioi_mem_nhds hx) fun _ ht ↦
      leafAuxG_eq_add_pathAuxG_of_nonneg hp ht.le)

/-- Global minimum of `SimpleGraph.leafAuxG p` on $\mathbb{R}$ for $p > 1$, attained at $1$. -/
theorem leafAuxG_ge_min {p : ℝ} (hp : 1 < p) (x : ℝ) :
    1 / (2 * p) + 1 / (2 * (p - 1)) ≤ leafAuxG p x := by
  have ⟨hp0, hp1⟩ : p ≠ 0 ∧ p - 1 ≠ 0 := ⟨by linarith, by linarith⟩
  have hEq : 1 / (2 * p) + 1 / (2 * (p - 1)) = 1 / (p - 1) - 1 / (2 * p * (p - 1)) := by
    field_simp [hp0, hp1]; ring
  rcases le_total 0 x with hx | hx
  · rw [leafAuxG_eq_add_pathAuxG_of_nonneg hp hx]; linarith [pathAuxG_ge_min hp hx]
  · rw [leafAuxG]
    linarith [show 0 ≤ (1 / (2 * p)) * |x| ^ p by positivity,
      show (1 / (2 * (p - 1))) * |x| ^ (p - 2) * x ≤ 0 from
        mul_nonpos_of_nonneg_of_nonpos (by positivity) hx,
      show 0 ≤ 1 / (2 * p * (p - 1)) by positivity]

/-- Strict positivity of `SimpleGraph.leafAuxG p x` for all $p > 1$ and $x \in \mathbb{R}$. -/
theorem leafAuxG_pos {p : ℝ} (hp : 1 < p) (x : ℝ) : 0 < leafAuxG p x :=
  lt_of_lt_of_le (by positivity) (leafAuxG_ge_min hp x)

/-- All-sign two-variable power lower bound for $p > 1$ and $A \ne 0$. -/
theorem two_var_power_term_ge_of_ne_zero {p : ℝ} (hp : 1 < p) {A : ℝ} (hA : A ≠ 0) (C : ℝ) :
    -(1 / (2 * p * (p - 1))) * |A| ^ (2 * p - 2) ≤
      (1 / (2 * p)) * |A| ^ (p - 2) * |C| ^ p -
        (1 / (2 * (p - 1))) * |A| ^ (p - 2) * |C| ^ (p - 2) * (A * C) := by
  rcases le_or_gt (A * C) 0 with hAC | hAC
  · linarith [show 0 ≤ (1 / (2 * p * (p - 1))) * |A| ^ (2 * p - 2) by positivity,
      show 0 ≤ (1 / (2 * p)) * |A| ^ (p - 2) * |C| ^ p by positivity,
      mul_nonpos_of_nonneg_of_nonpos
        (by positivity : 0 ≤ (1 / (2 * (p - 1))) * |A| ^ (p - 2) * |C| ^ (p - 2)) hAC]
  · have hA_pos : 0 < |A| := abs_pos.mpr hA
    have hC_pos : 0 < |C| := abs_pos.mpr fun hC ↦ by subst hC; simp at hAC
    have hR : (1 / (2 * p)) * |A| ^ (p - 2) * |C| ^ p -
        (1 / (2 * (p - 1))) * |A| ^ (p - 2) * |C| ^ (p - 2) * (A * C) = pathAuxH p |A| |C| := by
      rw [pathAuxH, show A * C = |A| * |C| by rw [← abs_mul, abs_of_pos hAC],
        ← rpow_sub_two_mul_self hA_pos, ← rpow_sub_two_mul_self hC_pos]; ring
    rw [hR]; exact pathAuxH_ge_min_of_pos hp hA_pos (abs_nonneg C)

/-- All-sign two-variable power lower bound for $p \ge 2$ and arbitrary $A, C \in \mathbb{R}$. -/
theorem two_var_power_term_ge {p : ℝ} (hp : 2 ≤ p) (A C : ℝ) :
    -(1 / (2 * p * (p - 1))) * |A| ^ (2 * p - 2) ≤
      (1 / (2 * p)) * |A| ^ (p - 2) * |C| ^ p -
        (1 / (2 * (p - 1))) * |A| ^ (p - 2) * |C| ^ (p - 2) * (A * C) := by
  by_cases hA : A = 0
  · subst hA
    simp only [abs_zero, Real.zero_rpow (by linarith : (2 * p - 2 : ℝ) ≠ 0), mul_zero, zero_mul,
      sub_zero]; positivity
  · exact two_var_power_term_ge_of_ne_zero (by linarith) hA C

end PowerAuxFunctions

/-! ### 2. Homogeneous Algebraic Curvature Forms for Leaves, Paths, and Cycles -/

section PathAndLeafForms

/-- Homogeneous $\Gamma_{2,p}$-form at a leaf with incident difference $A$ and second-step $C$. -/
@[expose]
noncomputable def leafGamma2Form (p A C : ℝ) : ℝ :=
  (1 / (p - 1)) * |A| ^ (2 * p - 2) + (1 / (2 * p)) * |A| ^ (p - 2) * |C| ^ p -
    (1 / (2 * (p - 1))) * |A| ^ (p - 2) * |C| ^ (p - 2) * (A * C)

theorem leafGamma2Form_def (p A C : ℝ) :
    leafGamma2Form p A C =
      (1 / (p - 1)) * |A| ^ (2 * p - 2) + (1 / (2 * p)) * |A| ^ (p - 2) * |C| ^ p -
        (1 / (2 * (p - 1))) * |A| ^ (p - 2) * |C| ^ (p - 2) * (A * C) := rfl

/-- Homogeneity: $\Phi_p^{\mathrm{leaf}}(A, C) = |A|^{2p - 2} g_p^{\mathrm{leaf}}(C / A)$. -/
theorem leafGamma2Form_eq_mul_leafAuxG {p : ℝ} (hp : 1 < p) {A : ℝ} (hA : A ≠ 0) (C : ℝ) :
    leafGamma2Form p A C = |A| ^ (2 * p - 2) * leafAuxG p (C / A) := by
  by_cases hC : C = 0
  · subst hC
    simp [leafGamma2Form, leafAuxG_zero hp, Real.zero_rpow (by linarith : p ≠ 0), mul_comm]
  · have hA_pos : 0 < |A| := abs_pos.mpr hA
    have h1 : |A| ^ (2 * p - 2) / |A| ^ p = |A| ^ (p - 2) := rpow_div_rpow_eq hA_pos (by ring)
    have h2 : |A| ^ (2 * p - 2) / |A| ^ (p - 2) = |A| ^ (p - 2) * A ^ 2 := by
      rw [rpow_div_rpow_eq hA_pos (show 2 * p - 2 - (p - 2) = p by ring), ← sq_abs,
        ← Real.rpow_two, ← Real.rpow_add hA_pos]; congr 1; ring
    have h3 : (|A| ^ (p - 2) * A ^ 2) * (C / A) = |A| ^ (p - 2) * (A * C) := by field_simp [hA]
    rw [leafGamma2Form, leafAuxG, abs_div, Real.div_rpow (abs_nonneg C) hA_pos.le,
      Real.div_rpow (abs_nonneg C) hA_pos.le]
    linear_combination -(1 / (2 * p)) * |C| ^ p * h1 +
      (1 / (2 * (p - 1))) * |C| ^ (p - 2) * (C / A) * h2 +
      (1 / (2 * (p - 1))) * |C| ^ (p - 2) * h3

/-- Sharp lower bound on `SimpleGraph.leafGamma2Form` for all $p > 1$ and $A, C \in \mathbb{R}$. -/
theorem leafGamma2Form_ge_mul_rpow {p : ℝ} (hp : 1 < p) (A C : ℝ) :
    (1 / (2 * p) + 1 / (2 * (p - 1))) * |A| ^ (2 * p - 2) ≤ leafGamma2Form p A C := by
  by_cases hA : A = 0
  · subst hA
    simp only [leafGamma2Form, abs_zero, Real.zero_rpow (by linarith : (2 * p - 2 : ℝ) ≠ 0),
      mul_zero, zero_mul, zero_add, sub_zero]; positivity
  · rw [leafGamma2Form_eq_mul_leafAuxG hp hA C, mul_comm _ (|A| ^ (2 * p - 2))]
    exact mul_le_mul_of_nonneg_left (leafAuxG_ge_min hp (C / A)) (Real.rpow_nonneg (abs_nonneg A) _)

/-- Non-negativity of `SimpleGraph.leafGamma2Form` for all $p > 1$ and $A, C \in \mathbb{R}$. -/
theorem leafGamma2Form_nonneg {p : ℝ} (hp : 1 < p) (A C : ℝ) : 0 ≤ leafGamma2Form p A C :=
  le_trans (by positivity) (leafGamma2Form_ge_mul_rpow hp A C)

/-- Homogeneous algebraic $\Gamma_{2,p}$-form at a degree-$2$ vertex on a path or cycle with
first-step edge differences $A, B$ and second-step edge differences $C, D$. -/
@[expose]
noncomputable def pathGamma2Form (p A B C D : ℝ) : ℝ :=
  (1 / (2 * p)) *
      (|A| ^ (p - 2) * |C| ^ p - |A| ^ (p - 2) * |B| ^ p +
        |B| ^ (p - 2) * |D| ^ p - |B| ^ (p - 2) * |A| ^ p) +
    (1 / (2 * (p - 1))) *
      (2 * |A| ^ (2 * p - 2) + 2 * |B| ^ (2 * p - 2) +
        2 * |A| ^ (p - 2) * |B| ^ (p - 2) * (A * B) -
        |A| ^ (p - 2) * |C| ^ (p - 2) * (A * C) -
        |B| ^ (p - 2) * |D| ^ (p - 2) * (B * D))

theorem pathGamma2Form_def (p A B C D : ℝ) :
    pathGamma2Form p A B C D =
      (1 / (2 * p)) *
          (|A| ^ (p - 2) * |C| ^ p - |A| ^ (p - 2) * |B| ^ p +
            |B| ^ (p - 2) * |D| ^ p - |B| ^ (p - 2) * |A| ^ p) +
        (1 / (2 * (p - 1))) *
          (2 * |A| ^ (2 * p - 2) + 2 * |B| ^ (2 * p - 2) +
            2 * |A| ^ (p - 2) * |B| ^ (p - 2) * (A * B) -
            |A| ^ (p - 2) * |C| ^ (p - 2) * (A * C) -
            |B| ^ (p - 2) * |D| ^ (p - 2) * (B * D)) := rfl

/-- Rearrangement of `SimpleGraph.pathGamma2Form` isolating the $(A, C)$ and $(B, D)$ terms. -/
theorem pathGamma2Form_eq_rearranged (p A B C D : ℝ) :
    pathGamma2Form p A B C D =
      (1 / (p - 1)) *
          (|A| ^ (2 * p - 2) + |B| ^ (2 * p - 2) + |A| ^ (p - 2) * |B| ^ (p - 2) * (A * B)) -
        (1 / (2 * p)) * (|A| ^ (p - 2) * |B| ^ p + |B| ^ (p - 2) * |A| ^ p) +
        ((1 / (2 * p)) * |A| ^ (p - 2) * |C| ^ p -
          (1 / (2 * (p - 1))) * |A| ^ (p - 2) * |C| ^ (p - 2) * (A * C)) +
        ((1 / (2 * p)) * |B| ^ (p - 2) * |D| ^ p -
          (1 / (2 * (p - 1))) * |B| ^ (p - 2) * |D| ^ (p - 2) * (B * D)) := by
  have hhalf : (1 : ℝ) / (2 * (p - 1)) * 2 = 1 / (p - 1) := by simp [div_eq_mul_inv, mul_comm]
  rw [pathGamma2Form]
  linear_combination
    (|A| ^ (2 * p - 2) + |B| ^ (2 * p - 2) + |A| ^ (p - 2) * |B| ^ (p - 2) * (A * B)) * hhalf

/-- Specialization of `SimpleGraph.pathGamma2Form` to $C = D = 0$ (middle vertex of $P_3$). -/
theorem pathGamma2Form_zero_zero {p : ℝ} (hp : 1 < p) (A B : ℝ) :
    pathGamma2Form p A B 0 0 =
      (1 / (p - 1)) *
          (|A| ^ (2 * p - 2) + |B| ^ (2 * p - 2) + |A| ^ (p - 2) * |B| ^ (p - 2) * (A * B)) -
        (1 / (2 * p)) * (|A| ^ (p - 2) * |B| ^ p + |B| ^ (p - 2) * |A| ^ p) := by
  rw [pathGamma2Form_eq_rearranged]; simp [Real.zero_rpow (by linarith : p ≠ 0)]

/-- Specialization of `SimpleGraph.pathGamma2Form` to $D = 0$ (middle vertex of $P_4$). -/
theorem pathGamma2Form_zero {p : ℝ} (hp : 1 < p) (A B C : ℝ) :
    pathGamma2Form p A B C 0 =
      (1 / (2 * p)) *
          (|A| ^ (p - 2) * |C| ^ p - |A| ^ (p - 2) * |B| ^ p - |B| ^ (p - 2) * |A| ^ p) +
        (1 / (2 * (p - 1))) *
          (2 * |A| ^ (2 * p - 2) + 2 * |B| ^ (2 * p - 2) +
            2 * |A| ^ (p - 2) * |B| ^ (p - 2) * (A * B) -
            |A| ^ (p - 2) * |C| ^ (p - 2) * (A * C)) := by
  rw [pathGamma2Form]; simp [Real.zero_rpow (by linarith : p ≠ 0)]

/-- Specialization of `SimpleGraph.pathGamma2Form` to $D = -C$ (vertex of the $3$-cycle $C_3$). -/
theorem pathGamma2Form_neg (p A B C : ℝ) :
    pathGamma2Form p A B C (-C) =
      (1 / (2 * p)) *
          (|A| ^ (p - 2) * |C| ^ p + |B| ^ (p - 2) * |C| ^ p -
            |A| ^ (p - 2) * |B| ^ p - |B| ^ (p - 2) * |A| ^ p) +
        (1 / (p - 1)) *
          (|A| ^ (2 * p - 2) + |B| ^ (2 * p - 2) + |A| ^ (p - 2) * |B| ^ (p - 2) * (A * B)) -
        (1 / (2 * (p - 1))) * |A| ^ (p - 2) * |C| ^ (p - 2) * (A * C) +
        (1 / (2 * (p - 1))) * |B| ^ (p - 2) * |C| ^ (p - 2) * (B * C) := by
  rw [pathGamma2Form_eq_rearranged, abs_neg]; ring

/-- For $p > 1$, $p \ne 2$, setting $B = D = 0$ in `pathGamma2Form` yields `leafGamma2Form`. -/
theorem pathGamma2Form_leaf {p : ℝ} (hp : 1 < p) (hp2 : p ≠ 2) (A C : ℝ) :
    pathGamma2Form p A 0 C 0 = leafGamma2Form p A C := by
  rw [pathGamma2Form_eq_rearranged, leafGamma2Form]
  simp [Real.zero_rpow (by linarith : p ≠ 0), Real.zero_rpow (sub_ne_zero.mpr hp2),
    Real.zero_rpow (by linarith : (2 * p - 2 : ℝ) ≠ 0)]
  ring

/-- Three-term decomposition of `SimpleGraph.pathGamma2Form p A B 0 0` for $p > 1$. -/
theorem pathGamma2Form_zero_zero_eq_three_terms {p : ℝ} (hp : 1 < p) (A B : ℝ) :
    pathGamma2Form p A B 0 0 =
      (1 / (2 * (p - 1))) * (|A| ^ (p - 2) * A + |B| ^ (p - 2) * B) ^ 2 +
        (1 / (2 * (p - 1))) * ((|A| ^ (p - 2) - |B| ^ (p - 2)) * (|A| ^ p - |B| ^ p)) +
        (1 / (2 * (p - 1)) - 1 / (2 * p)) *
          (|A| ^ (p - 2) * |B| ^ p + |B| ^ (p - 2) * |A| ^ p) := by
  have hp1 : p - 1 ≠ 0 := by linarith
  rw [pathGamma2Form_zero_zero hp A B, abs_sq_expand hp A B, abs_prod_expand hp A B]
  field_simp [hp1]; ring

/-- Non-negativity of `SimpleGraph.pathGamma2Form p A B 0 0` for $p \ge 2$. -/
theorem pathGamma2Form_zero_zero_nonneg {p : ℝ} (hp : 2 ≤ p) (A B : ℝ) :
    0 ≤ pathGamma2Form p A B 0 0 := by
  have ⟨hp0, hp1⟩ : 0 < p ∧ 0 < p - 1 := ⟨by linarith, by linarith⟩
  rw [pathGamma2Form_zero_zero_eq_three_terms (by linarith) A B]
  have h3c : 0 ≤ 1 / (2 * (p - 1)) - 1 / (2 * p) := by
    rw [show 1 / (2 * (p - 1)) - 1 / (2 * p) = 1 / (2 * p * (p - 1)) by
      field_simp [hp0.ne', hp1.ne']; ring]; positivity
  linarith [show 0 ≤ (1 / (2 * (p - 1))) * (|A| ^ (p - 2) * A + |B| ^ (p - 2) * B) ^ 2 by
      positivity,
    mul_nonneg (by positivity : 0 ≤ 1 / (2 * (p - 1)))
      (rpow_sub_mul_rpow_sub_nonneg hp (abs_nonneg A) (abs_nonneg B)),
    mul_nonneg h3c (by positivity : 0 ≤ |A| ^ (p - 2) * |B| ^ p + |B| ^ (p - 2) * |A| ^ p)]

/-- One-variable lower bound from optimizing $C$ in `SimpleGraph.pathGamma2Form p A B C 0`. -/
@[expose]
noncomputable def path4LowerBound (p x : ℝ) : ℝ :=
  (1 / (p - 1)) * x ^ (2 * p - 2) - (1 / (2 * p)) * x ^ (p - 2) -
    (1 / (p - 1)) * x ^ (p - 1) - (1 / (2 * p)) * x ^ p + 1 / (2 * p) + 1 / (2 * (p - 1))

theorem path4LowerBound_def (p x : ℝ) :
    path4LowerBound p x =
      (1 / (p - 1)) * x ^ (2 * p - 2) - (1 / (2 * p)) * x ^ (p - 2) -
        (1 / (p - 1)) * x ^ (p - 1) - (1 / (2 * p)) * x ^ p +
        1 / (2 * p) + 1 / (2 * (p - 1)) := rfl

/-- Sum-of-squares representation of `SimpleGraph.path4LowerBound` for $p > 1$ and $x \ge 0$. -/
theorem path4LowerBound_eq_sos {p : ℝ} (hp : 1 < p) {x : ℝ} (hx : 0 ≤ x) :
    path4LowerBound p x =
      (1 / (2 * p)) * ((x ^ p - 1) * (x ^ (p - 2) - 1)) +
        (1 / (2 * (p - 1))) * ((x ^ (p - 1) - 1) ^ 2 + (1 / p) * x ^ (2 * p - 2)) := by
  have ⟨hp0, hp1⟩ : p ≠ 0 ∧ p - 1 ≠ 0 := ⟨by linarith, by linarith⟩
  have hprod : x ^ (p - 2) * x ^ p = x ^ (2 * p - 2) := by
    simpa [abs_of_nonneg hx] using abs_rpow_sub_two_mul_rpow hp x
  have hsq : (x ^ (p - 1)) ^ 2 = x ^ (2 * p - 2) := by
    rcases hx.eq_or_lt with rfl | hx_pos
    · simp [Real.zero_rpow hp1, Real.zero_rpow (by linarith : (2 * p - 2 : ℝ) ≠ 0)]
    · rw [sq, ← Real.rpow_add hx_pos]; congr 1; ring
  rw [path4LowerBound,
    show (x ^ p - 1) * (x ^ (p - 2) - 1) = x ^ (2 * p - 2) - x ^ p - x ^ (p - 2) + 1 by
      linear_combination hprod,
    show (x ^ (p - 1) - 1) ^ 2 = x ^ (2 * p - 2) - 2 * x ^ (p - 1) + 1 by rw [sub_sq, hsq]; ring]
  field_simp [hp0, hp1]; ring

/-- Non-negativity of `SimpleGraph.path4LowerBound p x` for $p \ge 2$ and $x \ge 0$. -/
theorem path4LowerBound_nonneg {p : ℝ} (hp : 2 ≤ p) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ path4LowerBound p x := by
  have hp1 : 0 < p - 1 := by linarith
  rw [path4LowerBound_eq_sos (by linarith) hx]
  have h1 : 0 ≤ (x ^ p - 1) * (x ^ (p - 2) - 1) := by
    have := rpow_sub_mul_rpow_sub_nonneg hp hx zero_le_one
    simp only [Real.one_rpow] at this; linarith
  linarith [mul_nonneg (by positivity : 0 ≤ 1 / (2 * p)) h1,
    show 0 ≤ (1 / (2 * (p - 1))) * ((x ^ (p - 1) - 1) ^ 2 + (1 / p) * x ^ (2 * p - 2)) by
      positivity]

/-- Reduction of `pathGamma2Form p A B C 0` to `path4LowerBound` for $p \ge 2$ and $A \ne 0$. -/
theorem mul_path4LowerBound_le_pathGamma2Form_zero {p : ℝ} (hp : 2 ≤ p) {A : ℝ} (hA : A ≠ 0)
    (B C : ℝ) :
    |A| ^ (2 * p - 2) * path4LowerBound p (|B| / |A|) ≤ pathGamma2Form p A B C 0 := by
  have ⟨hp0, hp1⟩ : 0 < p ∧ 0 < p - 1 := ⟨by linarith, by linarith⟩
  have hA_pos : 0 < |A| := abs_pos.mpr hA
  have hAB : -(|A| ^ (p - 1) * |B| ^ (p - 1)) ≤ |A| ^ (p - 2) * |B| ^ (p - 2) * (A * B) := by
    by_cases hB : B = 0
    · subst hB; simp [Real.zero_rpow hp1.ne']
    · have hB_pos : 0 < |B| := abs_pos.mpr hB
      have hmul := mul_le_mul_of_nonneg_left (show -(|A| * |B|) ≤ A * B by
          rw [← abs_mul]; exact neg_abs_le (A * B))
        (mul_nonneg (Real.rpow_nonneg hA_pos.le (p - 2)) (Real.rpow_nonneg hB_pos.le (p - 2)))
      rw [← rpow_sub_two_mul_self hA_pos, ← rpow_sub_two_mul_self hB_pos]; linarith
  have hLHS : |A| ^ (2 * p - 2) * path4LowerBound p (|B| / |A|) =
      (1 / (p - 1)) * (|A| ^ (2 * p - 2) + |B| ^ (2 * p - 2) - |A| ^ (p - 1) * |B| ^ (p - 1)) -
        (1 / (2 * p)) * (|A| ^ (p - 2) * |B| ^ p + |B| ^ (p - 2) * |A| ^ p) -
        (1 / (2 * p * (p - 1))) * |A| ^ (2 * p - 2) := by
    rw [path4LowerBound,
      Real.div_rpow (abs_nonneg B) hA_pos.le, Real.div_rpow (abs_nonneg B) hA_pos.le,
      Real.div_rpow (abs_nonneg B) hA_pos.le, Real.div_rpow (abs_nonneg B) hA_pos.le]
    have hc : 1 / (2 * p) + 1 / (2 * (p - 1)) = 1 / (p - 1) - 1 / (2 * p * (p - 1)) := by
      field_simp [hp0.ne', hp1.ne']; ring
    have h1 := rpow_div_rpow_eq hA_pos (show 2 * p - 2 - (p - 2) = p by ring)
    have h2 := rpow_div_rpow_eq hA_pos (show 2 * p - 2 - (p - 1) = p - 1 by ring)
    have h3 := rpow_div_rpow_eq hA_pos (show 2 * p - 2 - p = p - 2 by ring)
    linear_combination
      (1 / (p - 1)) * |B| ^ (2 * p - 2) * div_self (Real.rpow_pos_of_pos hA_pos (2 * p - 2)).ne' -
      (1 / (2 * p)) * |B| ^ (p - 2) * h1 - (1 / (p - 1)) * |B| ^ (p - 1) * h2 -
      (1 / (2 * p)) * |B| ^ p * h3 + |A| ^ (2 * p - 2) * hc
  rw [hLHS, pathGamma2Form_eq_rearranged]
  simp only [abs_zero, Real.zero_rpow hp0.ne', mul_zero, sub_self, add_zero]
  linarith [two_var_power_term_ge hp A C,
    mul_le_mul_of_nonneg_left hAB (by positivity : 0 ≤ 1 / (p - 1))]

/-- Sum-of-squares and monotone-product lower bound for `pathGamma2Form` when $p \ge 2$. -/
theorem pathGamma2Form_ge_sum_sq {p : ℝ} (hp : 2 ≤ p) (A B C D : ℝ) :
    (1 / (2 * (p - 1))) * (|A| ^ (p - 2) * A + |B| ^ (p - 2) * B) ^ 2 +
        (1 / (2 * p)) * (|A| ^ (p - 2) - |B| ^ (p - 2)) * (|A| ^ p - |B| ^ p) ≤
      pathGamma2Form p A B C D := by
  have ⟨hp0, hp1⟩ : p ≠ 0 ∧ p - 1 ≠ 0 := ⟨by linarith, by linarith⟩
  have hp_gt : 1 < p := by linarith
  rw [pathGamma2Form_eq_rearranged]
  have hId : (1 / (2 * (p - 1))) * (|A| ^ (p - 2) * A + |B| ^ (p - 2) * B) ^ 2 +
      (1 / (2 * p)) * (|A| ^ (p - 2) - |B| ^ (p - 2)) * (|A| ^ p - |B| ^ p) =
      (1 / (p - 1)) *
          (|A| ^ (2 * p - 2) + |B| ^ (2 * p - 2) + |A| ^ (p - 2) * |B| ^ (p - 2) * (A * B)) -
        (1 / (2 * p)) * (|A| ^ (p - 2) * |B| ^ p + |B| ^ (p - 2) * |A| ^ p) -
        (1 / (2 * p * (p - 1))) * |A| ^ (2 * p - 2) -
        (1 / (2 * p * (p - 1))) * |B| ^ (2 * p - 2) := by
    rw [abs_sq_expand hp_gt A B, mul_assoc (1 / (2 * p)), abs_prod_expand hp_gt A B]
    field_simp [hp0, hp1]; ring
  linarith [two_var_power_term_ge hp A C, two_var_power_term_ge hp B D]

/-- Non-negativity of `SimpleGraph.pathGamma2Form` for $p \ge 2$ and arbitrary $A, B, C, D$. -/
theorem pathGamma2Form_nonneg {p : ℝ} (hp : 2 ≤ p) (A B C D : ℝ) :
    0 ≤ pathGamma2Form p A B C D := by
  have hp1 : 0 < p - 1 := by linarith
  have h2 : 0 ≤ (1 / (2 * p)) * (|A| ^ (p - 2) - |B| ^ (p - 2)) * (|A| ^ p - |B| ^ p) := by
    rw [mul_assoc]
    exact mul_nonneg (by positivity) (rpow_sub_mul_rpow_sub_nonneg hp (abs_nonneg A) (abs_nonneg B))
  linarith [pathGamma2Form_ge_sum_sq hp A B C D,
    show 0 ≤ (1 / (2 * (p - 1))) * (|A| ^ (p - 2) * A + |B| ^ (p - 2) * B) ^ 2 by positivity]

/-- Non-negativity of `SimpleGraph.pathGamma2Form p A B C (-C)` for $p \ge 2$. -/
theorem pathGamma2Form_neg_nonneg {p : ℝ} (hp : 2 ≤ p) (A B C : ℝ) :
    0 ≤ pathGamma2Form p A B C (-C) := pathGamma2Form_nonneg hp A B C (-C)

/-- Exact vanishing witness `SimpleGraph.pathGamma2Form p (-1) 1 (-1) 1 = 0` for $p > 1$. -/
theorem pathGamma2Form_neg_one_one_neg_one_one {p : ℝ} (hp : 1 < p) :
    pathGamma2Form p (-1) 1 (-1) 1 = 0 := by
  have ⟨hp0, hp1⟩ : p ≠ 0 ∧ p - 1 ≠ 0 := ⟨by linarith, by linarith⟩
  rw [pathGamma2Form]; simp only [abs_neg, abs_one, Real.one_rpow]; field_simp [hp0, hp1]; ring

/-- Ratio function for the middle vertex of $P_3$ evaluated at $A = 1$, $B = x > 0$, $C = D = 0$. -/
@[expose]
noncomputable def path3RatioFun (p x : ℝ) : ℝ :=
  (1 / (p - 1)) * (1 + x ^ (2 * p - 2) + x ^ (p - 1)) - (1 / (2 * p)) * (x ^ p + x ^ (p - 2))

theorem path3RatioFun_def (p x : ℝ) :
    path3RatioFun p x =
      (1 / (p - 1)) * (1 + x ^ (2 * p - 2) + x ^ (p - 1)) -
        (1 / (2 * p)) * (x ^ p + x ^ (p - 2)) := rfl

/-- Evaluation `pathGamma2Form p 1 x 0 0 = path3RatioFun p x` for $p > 1$ and $x > 0$. -/
theorem pathGamma2Form_one_pos_zero_zero {p : ℝ} (hp : 1 < p) {x : ℝ} (hx : 0 < x) :
    pathGamma2Form p 1 x 0 0 = path3RatioFun p x := by
  rw [pathGamma2Form_zero_zero hp 1 x, path3RatioFun, abs_one, abs_of_pos hx]
  simp only [Real.one_rpow, one_mul, mul_one]; rw [rpow_sub_two_mul_self hx]

/-- Evaluation `pathGamma2Form p 1 (-x) 1 0 = path4LowerBound p x` for $p > 1$ and $x > 0$. -/
theorem pathGamma2Form_one_neg_one_zero {p : ℝ} (hp : 1 < p) {x : ℝ} (hx : 0 < x) :
    pathGamma2Form p 1 (-x) 1 0 = path4LowerBound p x := by
  have hp1 : p - 1 ≠ 0 := by linarith
  rw [pathGamma2Form_zero hp 1 (-x) 1, path4LowerBound, abs_one, abs_neg, abs_of_pos hx]
  simp only [Real.one_rpow, one_mul, mul_one]
  rw [mul_assoc 2 (x ^ (p - 2)) (-x), mul_neg, rpow_sub_two_mul_self hx]
  field_simp [hp1]; ring

/-- For $1 < p < 2$, `SimpleGraph.path3RatioFun p` diverges to $-\infty$ as $x \to 0^+$. -/
theorem tendsto_path3RatioFun_nhdsGT_zero_atBot {p : ℝ} (hp1 : 1 < p) (hp2 : p < 2) :
    Tendsto (path3RatioFun p) (𝓝[>] 0) atBot := by
  have hfin := ((tendsto_const_nhds (x := 1 / (p - 1))).mul
      (((tendsto_const_nhds (x := (1 : ℝ))).add
        (tendsto_rpow_nhdsGT_zero_zero (by linarith : 0 < 2 * p - 2))).add
        (tendsto_rpow_nhdsGT_zero_zero (by linarith : 0 < p - 1)))).sub
    ((tendsto_const_nhds (x := 1 / (2 * p))).mul
      (tendsto_rpow_nhdsGT_zero_zero (by linarith : 0 < p)))
  refine (hfin.add_atBot (tendsto_neg_div_rpow_nhdsGT_zero_atBot hp1 hp2)).congr fun x ↦ ?_
  rw [path3RatioFun]; ring

/-- For $1 < p < 2$, `SimpleGraph.path4LowerBound p` diverges to $-\infty$ as $x \to 0^+$. -/
theorem tendsto_path4LowerBound_nhdsGT_zero_atBot {p : ℝ} (hp1 : 1 < p) (hp2 : p < 2) :
    Tendsto (path4LowerBound p) (𝓝[>] 0) atBot := by
  have hfin := (((((tendsto_const_nhds (x := 1 / (p - 1))).mul
      (tendsto_rpow_nhdsGT_zero_zero (by linarith : 0 < 2 * p - 2))).sub
    ((tendsto_const_nhds (x := 1 / (p - 1))).mul
      (tendsto_rpow_nhdsGT_zero_zero (by linarith : 0 < p - 1)))).sub
    ((tendsto_const_nhds (x := 1 / (2 * p))).mul
      (tendsto_rpow_nhdsGT_zero_zero (by linarith : 0 < p)))).add
    (tendsto_const_nhds (x := 1 / (2 * p)))).add (tendsto_const_nhds (x := 1 / (2 * (p - 1))))
  refine (hfin.add_atBot (tendsto_neg_div_rpow_nhdsGT_zero_atBot hp1 hp2)).congr fun x ↦ ?_
  rw [path4LowerBound]; ring

/-- For $1 < p < 2$, the normalized $P_3$ curvature ratio takes arbitrarily negative values. -/
theorem exists_pos_pathGamma2Form_div_lt {p : ℝ} (hp1 : 1 < p) (hp2 : p < 2) (M : ℝ) :
    ∃ x > 0,
      pathGamma2Form p 1 x 0 0 / (((p - 1) / 2) * (1 + x ^ p)) ^ ((2 * p - 2) / p) < M :=
  exists_pos_div_gammaP_rpow_lt hp1
    ((tendsto_path3RatioFun_nhdsGT_zero_atBot hp1 hp2).congr'
      (eventually_nhdsWithin_of_forall fun _ hx ↦ (pathGamma2Form_one_pos_zero_zero hp1 hx).symm))
    M

/-- For $1 < p < 2$, the normalized $P_4$ curvature ratio takes arbitrarily negative values. -/
theorem exists_pos_pathGamma2Form_one_neg_one_zero_div_lt {p : ℝ} (hp1 : 1 < p) (hp2 : p < 2)
    (M : ℝ) :
    ∃ x > 0,
      pathGamma2Form p 1 (-x) 1 0 / (((p - 1) / 2) * (1 + x ^ p)) ^ ((2 * p - 2) / p) < M :=
  exists_pos_div_gammaP_rpow_lt hp1
    ((tendsto_path4LowerBound_nhdsGT_zero_atBot hp1 hp2).congr'
      (eventually_nhdsWithin_of_forall fun _ hx ↦ (pathGamma2Form_one_neg_one_zero hp1 hx).symm))
    M

/-- For $1 < p < 2$, the normalized $C_4$-compatible ratio takes arbitrarily negative values. -/
theorem exists_pos_pathGamma2Form_c4_div_lt {p : ℝ} (hp1 : 1 < p) (hp2 : p < 2) (M : ℝ) :
    ∃ x > 0,
      pathGamma2Form p 1 x (x - 1) 0 / (((p - 1) / 2) * (1 + x ^ p)) ^ ((2 * p - 2) / p) < M := by
  have habs : Tendsto (fun x : ℝ ↦ |x - 1|) (𝓝[>] 0) (𝓝 (|(0 : ℝ) - 1|)) :=
    ((continuous_id.sub continuous_const).abs.continuousAt.tendsto).mono_left nhdsWithin_le_nhds
  have hne : |(0 : ℝ) - 1| ≠ 0 := by norm_num
  have hc1 := (Real.continuousAt_rpow_const _ p (Or.inl hne)).tendsto.comp habs
  have hc2 : Tendsto (fun x : ℝ ↦ |x - 1| ^ (p - 2) * (x - 1)) (𝓝[>] 0)
      (𝓝 (|(0 : ℝ) - 1| ^ (p - 2) * ((0 : ℝ) - 1))) :=
    ((Real.continuousAt_rpow_const _ (p - 2) (Or.inl hne)).tendsto.comp habs).mul
      ((continuous_id.sub continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  have hfin := (tendsto_const_nhds (x := 1 / (2 * p)) |>.mul
      (hc1.sub (tendsto_rpow_nhdsGT_zero_zero (by linarith : 0 < p)))).add
    (tendsto_const_nhds (x := 1 / (2 * (p - 1))) |>.mul (((tendsto_const_nhds (x := (2 : ℝ)) |>.add
      (tendsto_const_nhds (x := (2 : ℝ)) |>.mul
        (tendsto_rpow_nhdsGT_zero_zero (by linarith : 0 < 2 * p - 2)))).add
      (tendsto_const_nhds (x := (2 : ℝ)) |>.mul
        (tendsto_rpow_nhdsGT_zero_zero (by linarith : 0 < p - 1)))).sub hc2))
  refine exists_pos_div_gammaP_rpow_lt hp1
    ((hfin.add_atBot (tendsto_neg_div_rpow_nhdsGT_zero_atBot hp1 hp2)).congr'
      (eventually_nhdsWithin_of_forall fun x hx ↦ ?_)) M
  rw [pathGamma2Form_zero hp1 1 x (x - 1), abs_one, abs_of_pos hx]
  simp only [Function.comp_apply, Real.one_rpow, one_mul, mul_one]
  rw [mul_assoc 2 (x ^ (p - 2)) x, rpow_sub_two_mul_self hx]; ring

end PathAndLeafForms

/-! ### 3. Star-Leaf Curvature Form and Cartesian Product Difference Form -/

section StarAndCartesianForms

/-- Homogeneous $\Gamma_{2,p}$-form at a star leaf with stem $A$ and other leaf differences $B$. -/
@[expose]
noncomputable def starLeafGamma2Form {ι : Type*} (s : Finset ι) (p A : ℝ) (B : ι → ℝ) : ℝ :=
  (1 / (p - 1)) * |A| ^ (2 * p - 2) +
    (1 / (2 * p)) * (∑ i ∈ s, |A| ^ (p - 2) * |B i| ^ p) -
    (1 / (2 * (p - 1))) * (∑ i ∈ s, |A| ^ (p - 2) * |B i| ^ (p - 2) * (A * B i))

theorem starLeafGamma2Form_def {ι : Type*} (s : Finset ι) (p A : ℝ) (B : ι → ℝ) :
    starLeafGamma2Form s p A B =
      (1 / (p - 1)) * |A| ^ (2 * p - 2) +
        (1 / (2 * p)) * (∑ i ∈ s, |A| ^ (p - 2) * |B i| ^ p) -
        (1 / (2 * (p - 1))) * (∑ i ∈ s, |A| ^ (p - 2) * |B i| ^ (p - 2) * (A * B i)) := rfl

/-- Closed-form infinite-dimensional $p$-curvature at a leaf of a star with $\ell$ leaves. -/
@[expose]
noncomputable def starLeafCurvatureFormula (p : ℝ) (ℓ : ℕ) : ℝ :=
  (4 / (p - 1) ^ 2) * ((p - 1) / 2) ^ (2 / p) *
    (1 / (p - 1) - ((ℓ : ℝ) - 1) / (2 * p * (p - 1)))

theorem starLeafCurvatureFormula_def (p : ℝ) (ℓ : ℕ) :
    starLeafCurvatureFormula p ℓ =
      (4 / (p - 1) ^ 2) * ((p - 1) / 2) ^ (2 / p) *
        (1 / (p - 1) - ((ℓ : ℝ) - 1) / (2 * p * (p - 1))) := rfl

/-- Scaling identity cancelling the prefactor in `SimpleGraph.starLeafCurvatureFormula` against
$\left(\frac{p - 1}{2} |A|^p\right)^{(2p - 2)/p}$ for all $p > 1$, $\ell \in \mathbb{N}$, $A$. -/
theorem starLeafCurvatureFormula_mul_rpow {p : ℝ} (hp : 1 < p) (ℓ : ℕ) (A : ℝ) :
    starLeafCurvatureFormula p ℓ * (((p - 1) / 2) * |A| ^ p) ^ ((2 * p - 2) / p) =
      (1 / (p - 1) - ((ℓ : ℝ) - 1) / (2 * p * (p - 1))) * |A| ^ (2 * p - 2) := by
  have ⟨hp0, hp1⟩ : p ≠ 0 ∧ p - 1 ≠ 0 := ⟨by linarith, by linarith⟩
  have hbase_pos : 0 < (p - 1) / 2 := by linarith
  rw [starLeafCurvatureFormula,
    Real.mul_rpow hbase_pos.le (Real.rpow_nonneg (abs_nonneg A) p),
    ← Real.rpow_mul (abs_nonneg A),
    show p * ((2 * p - 2) / p) = 2 * p - 2 by field_simp [hp0]]
  have hconst : (4 / (p - 1) ^ 2) *
      (((p - 1) / 2) ^ (2 / p) * ((p - 1) / 2) ^ ((2 * p - 2) / p)) = 1 := by
    rw [← Real.rpow_add hbase_pos, show 2 / p + (2 * p - 2) / p = 2 by field_simp [hp0]; ring,
      Real.rpow_two]
    field_simp [hp1]; ring
  linear_combination (1 / (p - 1) - ((ℓ : ℝ) - 1) / (2 * p * (p - 1))) * |A| ^ (2 * p - 2) * hconst

/-- Sharp star-leaf curvature lower bound for $p > 1$ and $A \ne 0$. -/
theorem starLeafCurvatureFormula_mul_le_starLeafGamma2Form_of_ne_zero {ι : Type*}
    {p : ℝ} (hp : 1 < p) {A : ℝ} (hA : A ≠ 0) (s : Finset ι) (B : ι → ℝ) :
    starLeafCurvatureFormula p (s.card + 1) * (((p - 1) / 2) * |A| ^ p) ^ ((2 * p - 2) / p) ≤
      starLeafGamma2Form s p A B := by
  rw [starLeafCurvatureFormula_mul_rpow hp (s.card + 1) A, starLeafGamma2Form,
    show (((s.card + 1 : ℕ) : ℝ) - 1) = (s.card : ℝ) by push_cast; ring]
  have hsum : (s.card : ℝ) * (-(1 / (2 * p * (p - 1))) * |A| ^ (2 * p - 2)) ≤
      (1 / (2 * p)) * (∑ i ∈ s, |A| ^ (p - 2) * |B i| ^ p) -
        (1 / (2 * (p - 1))) * (∑ i ∈ s, |A| ^ (p - 2) * |B i| ^ (p - 2) * (A * B i)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← nsmul_eq_mul,
      ← Finset.sum_const]
    exact Finset.sum_le_sum fun i _ ↦ by
      simpa [mul_assoc] using two_var_power_term_ge_of_ne_zero hp hA (B i)
  have hrew : (1 / (p - 1) - (s.card : ℝ) / (2 * p * (p - 1))) * |A| ^ (2 * p - 2) =
      (1 / (p - 1)) * |A| ^ (2 * p - 2) +
        (s.card : ℝ) * (-(1 / (2 * p * (p - 1))) * |A| ^ (2 * p - 2)) := by ring
  linarith

/-- Sharp star-leaf curvature lower bound for $p \ge 2$ and arbitrary $A \in \mathbb{R}$. -/
theorem starLeafCurvatureFormula_mul_le_starLeafGamma2Form {ι : Type*}
    {p : ℝ} (hp : 2 ≤ p) (A : ℝ) (s : Finset ι) (B : ι → ℝ) :
    starLeafCurvatureFormula p (s.card + 1) * (((p - 1) / 2) * |A| ^ p) ^ ((2 * p - 2) / p) ≤
      starLeafGamma2Form s p A B := by
  by_cases hA : A = 0
  · subst hA
    rw [starLeafCurvatureFormula_mul_rpow (by linarith) (s.card + 1) 0, starLeafGamma2Form]
    simp only [abs_zero, Real.zero_rpow (by linarith : (2 * p - 2 : ℝ) ≠ 0), mul_zero, zero_mul,
      Finset.sum_const_zero, zero_add, sub_zero]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ by positivity)
  · exact starLeafCurvatureFormula_mul_le_starLeafGamma2Form_of_ne_zero (by linarith) hA s B

/-- Exact attainment of `starLeafCurvatureFormula p (s.card + 1)` at $A = 1$, $B \equiv 1$. -/
theorem starLeafGamma2Form_one_const_one_div {ι : Type*} {p : ℝ} (hp : 1 < p) (s : Finset ι) :
    starLeafGamma2Form s p 1 (fun _ ↦ 1) / ((p - 1) / 2) ^ ((2 * p - 2) / p) =
      starLeafCurvatureFormula p (s.card + 1) := by
  have ⟨hp0, hp1⟩ : p ≠ 0 ∧ p - 1 ≠ 0 := ⟨by linarith, by linarith⟩
  rw [div_eq_iff (Real.rpow_pos_of_pos (by linarith : 0 < (p - 1) / 2) _).ne']
  have hscale := starLeafCurvatureFormula_mul_rpow hp (s.card + 1) 1
  simp only [abs_one, Real.one_rpow, mul_one] at hscale
  rw [hscale, starLeafGamma2Form]
  simp only [abs_one, Real.one_rpow, mul_one, Finset.sum_const, nsmul_eq_mul]
  rw [show (((s.card + 1 : ℕ) : ℝ) - 1) = (s.card : ℝ) by push_cast; ring]
  field_simp [hp0, hp1]; ring

/-- Constant negative first difference of `SimpleGraph.starLeafCurvatureFormula p` for $p > 1$. -/
theorem starLeafCurvatureFormula_succ_sub {p : ℝ} (hp : 1 < p) (ℓ : ℕ) :
    starLeafCurvatureFormula p (ℓ + 1) - starLeafCurvatureFormula p ℓ =
      -((4 / (p - 1) ^ 2) * ((p - 1) / 2) ^ (2 / p) * (1 / (2 * p * (p - 1)))) := by
  have ⟨hp0, hp1⟩ : p ≠ 0 ∧ p - 1 ≠ 0 := ⟨by linarith, by linarith⟩
  rw [starLeafCurvatureFormula, starLeafCurvatureFormula]; push_cast; field_simp [hp0, hp1]; ring

/-- For $p > 1$, `SimpleGraph.starLeafCurvatureFormula p` is strictly decreasing in $\ell$. -/
theorem strictAnti_starLeafCurvatureFormula {p : ℝ} (hp : 1 < p) :
    StrictAnti (starLeafCurvatureFormula p) :=
  strictAnti_nat_of_succ_lt fun ℓ ↦ by
    linarith [starLeafCurvatureFormula_succ_sub hp ℓ,
      mul_pos (mul_pos (by positivity : 0 < 4 / (p - 1) ^ 2)
        (Real.rpow_pos_of_pos (by linarith : 0 < (p - 1) / 2) (2 / p)))
        (by positivity : 0 < 1 / (2 * p * (p - 1)))]

/-- Negativity threshold $\mathcal{K}_p(\ell) < 0 \iff 2p + 1 < \ell$ for $p > 1$. -/
theorem starLeafCurvatureFormula_neg_iff {p : ℝ} (hp : 1 < p) (ℓ : ℕ) :
    starLeafCurvatureFormula p ℓ < 0 ↔ 2 * p + 1 < (ℓ : ℝ) := by
  have ⟨hp0, hp1⟩ : p ≠ 0 ∧ p - 1 ≠ 0 := ⟨by linarith, by linarith⟩
  have hpref : 0 < (4 / (p - 1) ^ 2) * ((p - 1) / 2) ^ (2 / p) :=
    mul_pos (by positivity) (Real.rpow_pos_of_pos (by linarith) _)
  rw [starLeafCurvatureFormula, ← mul_zero ((4 / (p - 1) ^ 2) * ((p - 1) / 2) ^ (2 / p)),
    mul_lt_mul_iff_right₀ hpref,
    show 1 / (p - 1) - ((ℓ : ℝ) - 1) / (2 * p * (p - 1)) =
      (2 * p + 1 - (ℓ : ℝ)) / (2 * p * (p - 1)) by field_simp [hp0, hp1]; ring,
    div_lt_iff₀ (by positivity : 0 < 2 * p * (p - 1)), zero_mul]
  constructor <;> intro h <;> linarith

/-- Classical $p = 2$ specialization $\mathcal{K}_2(\ell) = 2 - \frac{\ell - 1}{2}$. -/
theorem starLeafCurvatureFormula_two (ℓ : ℕ) :
    starLeafCurvatureFormula 2 ℓ = 2 - ((ℓ : ℝ) - 1) / 2 := by
  rw [starLeafCurvatureFormula]; norm_num; ring

/-- Local four-difference summand in
$\Gamma_{2,p}^{G_1 \square G_2} f(x, y) - \Gamma_{2,p}^{G_2} f^x(y) - \Gamma_{2,p}^{G_1} f_y(x)$
associated to a $4$-cycle square with differences $A, B, C, D$. -/
@[expose]
noncomputable def cartesianGamma2DiffForm (p A B C D : ℝ) : ℝ :=
  (1 / (2 * p)) * |A| ^ (p - 2) * |C| ^ p - (1 / (2 * p)) * |A| ^ (p - 2) * |B| ^ p +
    (1 / (2 * p)) * |B| ^ (p - 2) * |D| ^ p - (1 / (2 * p)) * |A| ^ p * |B| ^ (p - 2) -
    ((1 / (2 * (p - 1))) * |A| ^ (p - 2) * A * |C| ^ (p - 2) * C -
      (1 / (2 * (p - 1))) * |A| ^ (p - 2) * A * |B| ^ (p - 2) * B) -
    ((1 / (2 * (p - 1))) * |B| ^ (p - 2) * B * |D| ^ (p - 2) * D -
      (1 / (2 * (p - 1))) * |A| ^ (p - 2) * A * |B| ^ (p - 2) * B)

theorem cartesianGamma2DiffForm_def (p A B C D : ℝ) :
    cartesianGamma2DiffForm p A B C D =
      (1 / (2 * p)) * |A| ^ (p - 2) * |C| ^ p - (1 / (2 * p)) * |A| ^ (p - 2) * |B| ^ p +
        (1 / (2 * p)) * |B| ^ (p - 2) * |D| ^ p - (1 / (2 * p)) * |A| ^ p * |B| ^ (p - 2) -
        ((1 / (2 * (p - 1))) * |A| ^ (p - 2) * A * |C| ^ (p - 2) * C -
          (1 / (2 * (p - 1))) * |A| ^ (p - 2) * A * |B| ^ (p - 2) * B) -
        ((1 / (2 * (p - 1))) * |B| ^ (p - 2) * B * |D| ^ (p - 2) * D -
          (1 / (2 * (p - 1))) * |A| ^ (p - 2) * A * |B| ^ (p - 2) * B) := rfl

/-- Evaluation of `SimpleGraph.cartesianGamma2DiffForm` on $(1, 0, 1, 2)$ for $p > 2$. -/
theorem cartesianGamma2DiffForm_one_zero_one_two {p : ℝ} (hp : 2 < p) :
    cartesianGamma2DiffForm p 1 0 1 2 = -(1 / (2 * p * (p - 1))) := by
  have ⟨hp0, hp1, hp2⟩ : p ≠ 0 ∧ p - 1 ≠ 0 ∧ p - 2 ≠ 0 := ⟨by linarith, by linarith, by linarith⟩
  rw [cartesianGamma2DiffForm]
  simp only [abs_one, abs_zero, Real.one_rpow, Real.zero_rpow hp0, Real.zero_rpow hp2]
  field_simp [hp0, hp1]; ring

/-- Strict negativity of `SimpleGraph.cartesianGamma2DiffForm p 1 0 1 2` for $p > 2$. -/
theorem cartesianGamma2DiffForm_one_zero_one_two_lt_zero {p : ℝ} (hp : 2 < p) :
    cartesianGamma2DiffForm p 1 0 1 2 < 0 := by
  rw [cartesianGamma2DiffForm_one_zero_one_two hp]
  have hp1 : 0 < p - 1 := by linarith
  linarith [show 0 < 1 / (2 * p * (p - 1)) by positivity]

/-- Sum-of-squares identity for `cartesianGamma2DiffForm` at $p = 2$ under $C - B = D - A$. -/
theorem cartesianGamma2DiffForm_two_eq_add_sq {A B C D : ℝ} (h : C - B = D - A) :
    cartesianGamma2DiffForm 2 A B C D = (1 / 4) * ((A - D) ^ 2 + (C - B) ^ 2) := by
  rw [cartesianGamma2DiffForm]
  simp only [show (2 : ℝ) - 2 = 0 by norm_num, Real.rpow_zero, Real.rpow_two, sq_abs]
  have hD : D = A + C - B := by linarith
  subst hD; ring

/-- Non-negativity of `SimpleGraph.cartesianGamma2DiffForm` at $p = 2$ under $C - B = D - A$. -/
theorem cartesianGamma2DiffForm_two_nonneg {A B C D : ℝ} (h : C - B = D - A) :
    0 ≤ cartesianGamma2DiffForm 2 A B C D := by
  rw [cartesianGamma2DiffForm_two_eq_add_sq h]; positivity

end StarAndCartesianForms

end SimpleGraph
