module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Matrix.Mul

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv

/-!
# The SCAD Penalty, Local Quadratic Approximation, and BIC Model Selection

This module develops the analytical, variational, and model-selection theory of the Smoothly
Clipped Absolute Deviation (SCAD) folded-concave penalty of Fan and Li (2001), its Local Quadratic
Approximation (LQA) majorizer and Majorize–Minimize (MM) descent guarantee, its Euclidean and
weighted matrix group-SCAD extensions, and the Bayesian Information Criterion (BIC).

## Main declarations

- `Real.scadDeriv`, `Real.scadPenalty`: Fan–Li SCAD derivative and piecewise-quadratic penalty,
  continuity, exact derivative on $\mathbb{R} \setminus \{0\}$, cusp singularity at $0$,
  monotonicity, concavity on $[0, \infty)$, and global subadditivity.
- `Real.scadLqaMajorizer`, `Real.scadPenalty_le_scadLqaMajorizer`,
  `Real.deriv_scadLqaMajorizer_eq_deriv_scadPenalty`, `Real.scadLqa_mm_descent`: LQA majorizer,
  zeroth- and first-order tangency, convexity, global majorization, and MM descent.
- `Real.proximal_scad_unique_min_of_ge`, `Real.exists_proximal_scad_biased_of_lt_two`,
  `Real.exists_scad_vs_lasso_unbiased_separation`: comparison against $\ell_1$, unique unbiased
  proximal optimality for $a > 2$ and $|y| \ge a\lambda$, sharpness at $a = 3/2$, and separation.
- `EuclideanSpace.groupScadPenalty`, `EuclideanSpace.groupScadLqaMajorizer`,
  `Matrix.groupScadNorm`, `Matrix.groupScadPenalty`, `Matrix.groupScadLqaMajorizer`,
  `Matrix.groupScadNorm_empirical_scale`: Euclidean and matrix group-SCAD penalties and LQA.
- `Real.bicCriterion`, `Real.normalizedBicCriterion`, `Real.bicCriterion_le_iff_log_rss`,
  `Real.bicCriterion_strictMono_rss`, `Real.bicCriterion_strictMono_df`,
  `Real.bicCriterion_lt_iff_mul_exp`, `Real.exists_bicCriterion_parsimony_separation`:
  BIC objectives, formulation equivalences, monotonicity, parsimony threshold, and sharpness.
-/

@[expose] public section

open Set

namespace Real

/-! ### 1. The SCAD penalty derivative -/

/-- Continuous piecewise-linear derivative of the Fan–Li SCAD penalty,
$p'_{\lambda, a}(|\theta|) = \min(\lambda, \max(a\lambda - |\theta|, 0) / (a - 1))$. -/
noncomputable def scadDeriv (a lam θ : ℝ) : ℝ :=
  min lam (max (a * lam - |θ|) 0 / (a - 1))

lemma scadDeriv_def (a lam θ : ℝ) :
    scadDeriv a lam θ = min lam (max (a * lam - |θ|) 0 / (a - 1)) := rfl

@[simp, grind =] lemma scadDeriv_neg (a lam θ : ℝ) :
    scadDeriv a lam (-θ) = scadDeriv a lam θ := by simp only [scadDeriv_def, abs_neg]

@[simp, grind =] lemma scadDeriv_abs (a lam θ : ℝ) :
    scadDeriv a lam |θ| = scadDeriv a lam θ := by simp only [scadDeriv_def, abs_abs]

@[simp, grind =] lemma scadDeriv_zero_mid (a θ : ℝ) : scadDeriv a 0 θ = 0 := by
  have hle : 0 - |θ| ≤ 0 := by linarith [abs_nonneg θ]
  simp only [scadDeriv_def, mul_zero, max_eq_right hle, zero_div, min_self]

/-- The SCAD derivative never exceeds $\lambda$. -/
theorem scadDeriv_le_lam (a lam θ : ℝ) : scadDeriv a lam θ ≤ lam := min_le_left _ _

/-- Linear region: for $a > 1$, $\lambda \ge 0$, and $|\theta| \le \lambda$. -/
theorem scadDeriv_eq_lam_of_le {a lam θ : ℝ} (ha : 1 < a) (hlam : 0 ≤ lam) (hθ : |θ| ≤ lam) :
    scadDeriv a lam θ = lam := by
  have ha1 : 0 < a - 1 := by linarith
  have h1 : (a - 1) * lam ≤ a * lam - |θ| := by nlinarith
  rw [scadDeriv_def, max_eq_left (le_trans (by positivity) h1), min_eq_left]
  exact (le_div_iff₀ ha1).mpr (by linarith)

lemma scadDeriv_zero_right {a lam : ℝ} (ha : 1 < a) (hlam : 0 ≤ lam) : scadDeriv a lam 0 = lam :=
  scadDeriv_eq_lam_of_le ha hlam (by simpa only [abs_zero] using hlam)

/-- Transition region: for $a > 1$ and $\lambda \le |\theta| \le a\lambda$. -/
theorem scadDeriv_eq_mid_of_le {a lam θ : ℝ} (ha : 1 < a) (hlo : lam ≤ |θ|)
    (hhi : |θ| ≤ a * lam) : scadDeriv a lam θ = (a * lam - |θ|) / (a - 1) := by
  rw [scadDeriv_def, max_eq_left (by linarith), min_eq_right]
  exact (div_le_iff₀ (by linarith)).mpr (by nlinarith)

/-- Flat (unbiased) region: for $\lambda \ge 0$ and $a\lambda \le |\theta|$. -/
theorem scadDeriv_eq_zero_of_ge {a lam θ : ℝ} (hlam : 0 ≤ lam) (hθ : a * lam ≤ |θ|) :
    scadDeriv a lam θ = 0 := by
  rw [scadDeriv_def, max_eq_right (by linarith), zero_div, min_eq_right hlam]

/-- Exact equivalence with the Fan–Li (2001) indicator representation for $a > 1$, $\lambda > 0$. -/
theorem scadDeriv_eq_indicator {a lam θ : ℝ} (ha : 1 < a) (hlam : 0 < lam) :
    scadDeriv a lam θ =
      lam * ((if |θ| ≤ lam then (1 : ℝ) else 0) +
        (max (a * lam - |θ|) 0 / ((a - 1) * lam)) * (if lam < |θ| then (1 : ℝ) else 0)) := by
  have ha1 : 0 < a - 1 := by linarith
  split_ifs with h1 h2 h3
  · exact False.elim (not_lt.mpr h1 h2)
  · rw [scadDeriv_eq_lam_of_le ha hlam.le h1]; ring
  · rcases le_or_gt |θ| (a * lam) with hmid | hbig
    · rw [scadDeriv_eq_mid_of_le ha h3.le hmid, max_eq_left (by linarith)]; field_simp; ring
    · rw [scadDeriv_eq_zero_of_ge hlam.le hbig.le, max_eq_right (by linarith)]; ring
  · exact False.elim (h3 (lt_of_not_ge h1))

/-- Nonnegativity of `Real.scadDeriv` for $a > 1$ and $\lambda \ge 0$. -/
theorem scadDeriv_nonneg {a lam : ℝ} (ha : 1 < a) (hlam : 0 ≤ lam) (θ : ℝ) :
    0 ≤ scadDeriv a lam θ := by
  rw [scadDeriv_def]; exact le_min hlam (div_nonneg (le_max_right _ _) (by linarith))

/-- For $a > 1$, `Real.scadDeriv a lam` is nonincreasing in $|\theta|$. -/
theorem scadDeriv_antitone_abs {a lam θ₁ θ₂ : ℝ} (ha : 1 < a) (h : |θ₁| ≤ |θ₂|) :
    scadDeriv a lam θ₂ ≤ scadDeriv a lam θ₁ := by
  rw [scadDeriv_def, scadDeriv_def]
  exact min_le_min_left lam
    (div_le_div_of_nonneg_right (max_le_max_right 0 (by linarith)) (by linarith))

/-- For $a > 1$, `Real.scadDeriv a lam` is antitone on $[0, \infty)$. -/
theorem antitoneOn_scadDeriv {a lam : ℝ} (ha : 1 < a) : AntitoneOn (scadDeriv a lam) (Ici 0) :=
  fun _ hx _ hy hxy ↦ scadDeriv_antitone_abs ha (by rwa [abs_of_nonneg hx, abs_of_nonneg hy])

/-- `Real.scadDeriv a lam` is continuous on $\mathbb{R}$. -/
@[continuity, fun_prop]
theorem continuous_scadDeriv (a lam : ℝ) : Continuous (scadDeriv a lam) := by
  rw [show scadDeriv a lam = _ from funext (scadDeriv_def a lam)]; fun_prop

/-- For $a > 1$ and $\lambda \ge 0$, $t \mapsto p'_{\lambda, a}(t) / t$ is antitone on
$(0, \infty)$. -/
theorem antitoneOn_scadDeriv_div_self {a lam : ℝ} (ha : 1 < a) (hlam : 0 ≤ lam) :
    AntitoneOn (fun t ↦ scadDeriv a lam t / t) (Ioi 0) := fun x hx y hy hxy ↦ by
  dsimp only
  calc scadDeriv a lam y / y ≤ scadDeriv a lam y / x :=
        div_le_div_of_nonneg_left (scadDeriv_nonneg ha hlam y) hx hxy
    _ ≤ scadDeriv a lam x / x :=
        div_le_div_of_nonneg_right (antitoneOn_scadDeriv ha hx.le hy.le hxy) hx.le

/-! ### 2. The SCAD penalty: continuity, exact derivative, concavity, and subadditivity -/

/-- The Fan–Li (2001) Smoothly Clipped Absolute Deviation (SCAD) penalty. -/
noncomputable def scadPenalty (a lam θ : ℝ) : ℝ :=
  if |θ| ≤ lam then lam * |θ|
  else if |θ| ≤ a * lam then -(|θ| ^ 2 - 2 * a * lam * |θ| + lam ^ 2) / (2 * (a - 1))
  else (a + 1) * lam ^ 2 / 2

lemma scadPenalty_def (a lam θ : ℝ) : scadPenalty a lam θ =
    if |θ| ≤ lam then lam * |θ|
    else if |θ| ≤ a * lam then -(|θ| ^ 2 - 2 * a * lam * |θ| + lam ^ 2) / (2 * (a - 1))
    else (a + 1) * lam ^ 2 / 2 := rfl

@[simp, grind =] lemma scadPenalty_neg (a lam θ : ℝ) :
    scadPenalty a lam (-θ) = scadPenalty a lam θ := by simp only [scadPenalty_def, abs_neg]

@[simp, grind =] lemma scadPenalty_abs (a lam θ : ℝ) :
    scadPenalty a lam |θ| = scadPenalty a lam θ := by simp only [scadPenalty_def, abs_abs]

@[simp, grind =] lemma scadPenalty_zero_mid (a θ : ℝ) : scadPenalty a 0 θ = 0 := by
  rw [scadPenalty_def]; split_ifs with h1 h2
  · ring
  · rw [le_antisymm (by simpa using h2) (abs_nonneg θ)]; ring
  · ring

lemma scadPenalty_zero {a lam : ℝ} (hlam : 0 ≤ lam) : scadPenalty a lam 0 = 0 := by
  rw [scadPenalty_def, abs_zero, ite_eq_left hlam, mul_zero]

/-- Linear region: for $|\theta| \le \lambda$, $p_{\lambda, a}(\theta) = \lambda |\theta|$. -/
theorem scadPenalty_eq_mul_abs_of_le {a lam θ : ℝ} (hθ : |θ| ≤ lam) :
    scadPenalty a lam θ = lam * |θ| := by rw [scadPenalty_def, ite_eq_left hθ]

/-- Transition region: for $a > 1$ and $\lambda \le |\theta| \le a\lambda$. -/
theorem scadPenalty_eq_mid_of_le {a lam θ : ℝ} (ha : 1 < a) (hlo : lam ≤ |θ|)
    (hhi : |θ| ≤ a * lam) :
    scadPenalty a lam θ = -(|θ| ^ 2 - 2 * a * lam * |θ| + lam ^ 2) / (2 * (a - 1)) := by
  have ha1 : a - 1 ≠ 0 := by linarith
  rw [scadPenalty_def]; by_cases h1 : |θ| ≤ lam
  · rw [ite_eq_left h1, le_antisymm h1 hlo]; field_simp; ring
  · rw [ite_eq_right h1, ite_eq_left hhi]

/-- Constant (unbiased) region: for $a > 1$, $\lambda \ge 0$, $a\lambda \le |\theta|$. -/
theorem scadPenalty_eq_const_of_ge {a lam θ : ℝ} (ha : 1 < a) (hlam : 0 ≤ lam)
    (hθ : a * lam ≤ |θ|) : scadPenalty a lam θ = (a + 1) * lam ^ 2 / 2 := by
  have ha1 : a - 1 ≠ 0 := by linarith
  rw [scadPenalty_def]; rcases eq_or_lt_of_le hlam with rfl | hlam_pos
  · split_ifs with h1 h2
    · ring
    · rw [le_antisymm (by simpa using h2) (abs_nonneg θ)]; ring
    · ring
  · by_cases h1 : |θ| ≤ lam
    · exfalso; nlinarith
    · rw [ite_eq_right h1]; by_cases h2 : |θ| ≤ a * lam
      · rw [ite_eq_left h2, le_antisymm h2 hθ]; field_simp; ring
      · rw [ite_eq_right h2]

/-- Branch-free clamped representation of `Real.scadPenalty` for $a > 1$ and $\lambda \ge 0$. -/
theorem scadPenalty_eq_clamped {a lam θ : ℝ} (ha : 1 < a) (hlam : 0 ≤ lam) :
    scadPenalty a lam θ = lam * min |θ| lam +
      (((a - 1) * lam) ^ 2 - (a * lam - min (max |θ| lam) (a * lam)) ^ 2) / (2 * (a - 1)) := by
  have ha1 : a - 1 ≠ 0 := by linarith
  have hlam_le : lam ≤ a * lam := by nlinarith
  rcases le_or_gt |θ| lam with h1 | h1
  · rw [scadPenalty_eq_mul_abs_of_le h1, min_eq_left h1, max_eq_right h1, min_eq_left hlam_le]
    field_simp; ring
  · rcases le_or_gt |θ| (a * lam) with h2 | h2
    · rw [scadPenalty_eq_mid_of_le ha h1.le h2, min_eq_right h1.le, max_eq_left h1.le,
        min_eq_left h2]; field_simp; ring
    · rw [scadPenalty_eq_const_of_ge ha hlam h2.le, min_eq_right (hlam_le.trans h2.le),
        max_eq_left h1.le, min_eq_right h2.le]; field_simp; ring

/-- For $a > 1$ and $\lambda \ge 0$, `Real.scadPenalty a lam` is continuous on $\mathbb{R}$. -/
theorem continuous_scadPenalty {a lam : ℝ} (ha : 1 < a) (hlam : 0 ≤ lam) :
    Continuous (scadPenalty a lam) := by
  rw [show scadPenalty a lam = fun θ ↦ lam * min |θ| lam +
      (((a - 1) * lam) ^ 2 - (a * lam - min (max |θ| lam) (a * lam)) ^ 2) / (2 * (a - 1)) from
    funext fun _ ↦ scadPenalty_eq_clamped ha hlam]; fun_prop

private lemma hasDerivAt_mid_poly (a lam θ : ℝ) (ha : 1 < a) :
    HasDerivAt (fun t ↦ -(t ^ 2 - 2 * a * lam * t + lam ^ 2) / (2 * (a - 1)))
      ((a * lam - θ) / (a - 1)) θ := by
  have ha1 : a - 1 ≠ 0 := by linarith
  have h1 : HasDerivAt (fun t : ℝ ↦ -(t ^ 2 - 2 * a * lam * t + lam ^ 2))
      (-(2 * θ - 2 * a * lam)) θ := by
    have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * θ) θ := by simpa using hasDerivAt_pow 2 θ
    have hlin : HasDerivAt (fun t : ℝ ↦ 2 * a * lam * t) (2 * a * lam) θ := by
      simpa using (hasDerivAt_id θ).const_mul (2 * a * lam)
    convert ((hsq.sub hlin).add_const (lam ^ 2)).neg using 1
  convert h1.div_const (2 * (a - 1)) using 1; field_simp; ring

private lemma hasDerivAt_scadPenalty_at_lam {a lam : ℝ} (ha : 1 < a) (hlam : 0 < lam) :
    HasDerivAt (scadPenalty a lam) lam lam := by
  have hlam_lt : lam < a * lam := by nlinarith
  have ha1 : a - 1 ≠ 0 := by linarith
  have hleft : HasDerivWithinAt (scadPenalty a lam) lam (Iic lam) lam := by
    refine (by simpa using ((hasDerivAt_id lam).const_mul lam).hasDerivWithinAt :
      HasDerivWithinAt (fun t : ℝ ↦ lam * t) lam (Iic lam) lam).congr_of_eventuallyEq ?_ (by
        rw [scadPenalty_eq_mul_abs_of_le (by rw [abs_of_pos hlam]), abs_of_pos hlam])
    filter_upwards [inter_mem_nhdsWithin (Iic lam) (Ioi_mem_nhds hlam)] with t ⟨ht_le, ht_pos⟩
    rw [scadPenalty_eq_mul_abs_of_le (by rwa [abs_of_pos ht_pos]), abs_of_pos ht_pos]
  have hright : HasDerivWithinAt (scadPenalty a lam) lam (Ici lam) lam := by
    have hbase : HasDerivWithinAt
        (fun t ↦ -(t ^ 2 - 2 * a * lam * t + lam ^ 2) / (2 * (a - 1))) lam (Ici lam) lam := by
      convert (hasDerivAt_mid_poly a lam lam ha).hasDerivWithinAt (s := Ici lam) using 1; field_simp
    refine hbase.congr_of_eventuallyEq ?_ (by
      rw [scadPenalty_eq_mid_of_le ha (by rw [abs_of_pos hlam])
        (by rw [abs_of_pos hlam]; exact hlam_lt.le), abs_of_pos hlam])
    filter_upwards [inter_mem_nhdsWithin (Ici lam) (Iio_mem_nhds hlam_lt)] with t ⟨ht_ge, ht_lt⟩
    have hpos : 0 < t := lt_of_lt_of_le hlam ht_ge
    rw [scadPenalty_eq_mid_of_le ha (by rwa [abs_of_pos hpos])
      (by rw [abs_of_pos hpos]; exact ht_lt.le), abs_of_pos hpos]
  exact hasDerivWithinAt_univ.mp (by simpa only [Iic_union_Ici] using hleft.union hright)

private lemma hasDerivAt_scadPenalty_at_mul {a lam : ℝ} (ha : 1 < a) (hlam : 0 < lam) :
    HasDerivAt (scadPenalty a lam) 0 (a * lam) := by
  have hlam_lt : lam < a * lam := by nlinarith
  have hal_pos : 0 < a * lam := lt_trans hlam hlam_lt
  have hleft : HasDerivWithinAt (scadPenalty a lam) 0 (Iic (a * lam)) (a * lam) := by
    have hbase : HasDerivWithinAt
        (fun t ↦ -(t ^ 2 - 2 * a * lam * t + lam ^ 2) / (2 * (a - 1)))
        0 (Iic (a * lam)) (a * lam) := by
      simpa [sub_self, zero_div] using
        (hasDerivAt_mid_poly a lam (a * lam) ha).hasDerivWithinAt (s := Iic (a * lam))
    refine hbase.congr_of_eventuallyEq ?_ (by
      rw [scadPenalty_eq_mid_of_le ha (by rw [abs_of_pos hal_pos]; exact hlam_lt.le)
        (by rw [abs_of_pos hal_pos]), abs_of_pos hal_pos])
    filter_upwards [inter_mem_nhdsWithin (Iic (a * lam)) (Ioi_mem_nhds hlam_lt)] with t ⟨ht_le, ht⟩
    have hpos : 0 < t := lt_trans hlam ht
    rw [scadPenalty_eq_mid_of_le ha (by rw [abs_of_pos hpos]; exact ht.le)
      (by rwa [abs_of_pos hpos]), abs_of_pos hpos]
  have hright : HasDerivWithinAt (scadPenalty a lam) 0 (Ici (a * lam)) (a * lam) := by
    have hbase : HasDerivWithinAt (fun _ : ℝ ↦ (a + 1) * lam ^ 2 / 2) 0
        (Ici (a * lam)) (a * lam) := (hasDerivAt_const (a * lam) _).hasDerivWithinAt
    refine hbase.congr_of_eventuallyEq ?_
      (by rw [scadPenalty_eq_const_of_ge ha hlam.le (by rw [abs_of_pos hal_pos])])
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact scadPenalty_eq_const_of_ge ha hlam.le (by rwa [abs_of_pos (lt_of_lt_of_le hal_pos ht)])
  exact hasDerivWithinAt_univ.mp (by simpa only [Iic_union_Ici] using hleft.union hright)

/-- Exact derivative of the SCAD penalty on $(0, \infty)$ for $a > 1$ and $\lambda \ge 0$. -/
theorem hasDerivAt_scadPenalty_of_pos {a lam θ : ℝ} (ha : 1 < a) (hlam : 0 ≤ lam) (hθ : 0 < θ) :
    HasDerivAt (scadPenalty a lam) (scadDeriv a lam θ) θ := by
  rcases eq_or_lt_of_le hlam with rfl | hlam_pos
  · rw [show scadPenalty a 0 = fun _ ↦ (0 : ℝ) from funext (scadPenalty_zero_mid a),
      scadDeriv_zero_mid]; exact hasDerivAt_const θ 0
  · rcases lt_trichotomy θ lam with h1 | rfl | h1
    · rw [scadDeriv_eq_lam_of_le ha hlam (by rw [abs_of_pos hθ]; exact h1.le)]
      refine (by simpa using (hasDerivAt_id θ).const_mul lam :
        HasDerivAt (fun t : ℝ ↦ lam * t) lam θ).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hθ h1] with t ⟨ht0, htl⟩
      rw [scadPenalty_eq_mul_abs_of_le (by rw [abs_of_pos ht0]; exact htl.le), abs_of_pos ht0]
    · rw [scadDeriv_eq_lam_of_le ha hlam (by rw [abs_of_pos hlam_pos])]
      exact hasDerivAt_scadPenalty_at_lam ha hlam_pos
    · rcases lt_trichotomy θ (a * lam) with h2 | rfl | h2
      · rw [scadDeriv_eq_mid_of_le ha (by rw [abs_of_pos hθ]; exact h1.le)
          (by rw [abs_of_pos hθ]; exact h2.le), abs_of_pos hθ]
        refine (hasDerivAt_mid_poly a lam θ ha).congr_of_eventuallyEq ?_
        filter_upwards [Ioo_mem_nhds h1 h2] with t ⟨ht1, ht2⟩
        have ht0 : 0 < t := lt_trans hlam_pos ht1
        rw [scadPenalty_eq_mid_of_le ha (by rw [abs_of_pos ht0]; exact ht1.le)
          (by rw [abs_of_pos ht0]; exact ht2.le), abs_of_pos ht0]
      · rw [scadDeriv_eq_zero_of_ge hlam (by rw [abs_of_pos hθ])]
        exact hasDerivAt_scadPenalty_at_mul ha hlam_pos
      · rw [scadDeriv_eq_zero_of_ge hlam (by rw [abs_of_pos hθ]; exact h2.le)]
        refine (hasDerivAt_const θ ((a + 1) * lam ^ 2 / 2)).congr_of_eventuallyEq ?_
        filter_upwards [Ioi_mem_nhds h2] with t ht
        exact scadPenalty_eq_const_of_ge ha hlam
          (by rw [abs_of_pos (lt_trans (by nlinarith) ht)]; exact ht.le)

/-- Exact derivative of the SCAD penalty on $(-\infty, 0)$ by symmetry. -/
theorem hasDerivAt_scadPenalty_of_neg {a lam θ : ℝ} (ha : 1 < a) (hlam : 0 ≤ lam) (hθ : θ < 0) :
    HasDerivAt (scadPenalty a lam) (-scadDeriv a lam θ) θ := by
  have hd : HasDerivAt (fun x ↦ scadPenalty a lam (-x)) (scadDeriv a lam (-θ) * (-1)) θ :=
    HasDerivAt.comp (x := θ) (hasDerivAt_scadPenalty_of_pos ha hlam (neg_pos.mpr hθ))
      (hasDerivAt_neg θ)
  rw [show (fun x ↦ scadPenalty a lam (-x)) = scadPenalty a lam from
      funext (scadPenalty_neg a lam), scadDeriv_neg, mul_neg_one] at hd; exact hd

/-- Value of `deriv (scadPenalty a lam) θ` for $a > 1$, $\lambda \ge 0$, and $\theta > 0$. -/
theorem deriv_scadPenalty_of_pos {a lam θ : ℝ} (ha : 1 < a) (hlam : 0 ≤ lam) (hθ : 0 < θ) :
    deriv (scadPenalty a lam) θ = scadDeriv a lam θ :=
  (hasDerivAt_scadPenalty_of_pos ha hlam hθ).deriv

/-- Singularity at $0$: for $\lambda > 0$, `scadPenalty a lam` is not differentiable at $0$. -/
theorem not_differentiableAt_scadPenalty_zero {a lam : ℝ} (hlam : 0 < lam) :
    ¬ DifferentiableAt ℝ (scadPenalty a lam) 0 := by
  intro hd
  have hright : HasDerivWithinAt (scadPenalty a lam) lam (Ici 0) 0 := by
    refine (by simpa using ((hasDerivAt_id 0).const_mul lam).hasDerivWithinAt :
      HasDerivWithinAt (fun t : ℝ ↦ lam * t) lam (Ici 0) 0).congr_of_eventuallyEq ?_
        (by rw [scadPenalty_zero hlam.le, mul_zero])
    filter_upwards [inter_mem_nhdsWithin (Ici 0) (Iio_mem_nhds hlam)] with t ⟨ht0, htl⟩
    rw [scadPenalty_eq_mul_abs_of_le (by rw [abs_of_nonneg ht0]; exact htl.le), abs_of_nonneg ht0]
  have hleft : HasDerivWithinAt (scadPenalty a lam) (-lam) (Iic 0) 0 := by
    refine (by simpa using ((hasDerivAt_id 0).const_mul (-lam)).hasDerivWithinAt :
      HasDerivWithinAt (fun t : ℝ ↦ (-lam) * t) (-lam) (Iic 0) 0).congr_of_eventuallyEq ?_
        (by rw [scadPenalty_zero hlam.le, mul_zero])
    filter_upwards [inter_mem_nhdsWithin (Iic 0) (Ioi_mem_nhds (neg_lt_zero.mpr hlam))]
      with t ⟨ht0, htl⟩
    have ht_le : t ≤ 0 := ht0; have htl' : -lam < t := htl
    rw [scadPenalty_eq_mul_abs_of_le (by rw [abs_of_nonpos ht_le]; linarith), abs_of_nonpos ht_le]
    ring
  have h1 := (hd.hasDerivAt.hasDerivWithinAt (s := Ici 0)).derivWithin (uniqueDiffWithinAt_Ici 0)
  have h2 := hright.derivWithin (uniqueDiffWithinAt_Ici 0)
  have h3 := (hd.hasDerivAt.hasDerivWithinAt (s := Iic 0)).derivWithin (uniqueDiffWithinAt_Iic 0)
  have h4 := hleft.derivWithin (uniqueDiffWithinAt_Iic 0); linarith

/-- Monotonicity of `Real.scadPenalty a lam` on $[0, \infty)$ for $a > 1$ and $\lambda \ge 0$. -/
theorem scadPenalty_monoOn {a lam : ℝ} (ha : 1 < a) (hlam : 0 ≤ lam) :
    MonotoneOn (scadPenalty a lam) (Ici 0) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (continuous_scadPenalty ha hlam).continuousOn
    (by rw [interior_Ici]; exact fun _ hx ↦
      (hasDerivAt_scadPenalty_of_pos ha hlam hx).differentiableAt.differentiableWithinAt) ?_
  rw [interior_Ici]; intro x hx; rw [deriv_scadPenalty_of_pos ha hlam hx]
  exact scadDeriv_nonneg ha hlam x

/-- Monotonicity of `Real.scadPenalty a lam` in $|\theta|$ for $a > 1$ and $\lambda \ge 0$. -/
theorem scadPenalty_mono_abs {a lam θ₁ θ₂ : ℝ} (ha : 1 < a) (hlam : 0 ≤ lam) (h : |θ₁| ≤ |θ₂|) :
    scadPenalty a lam θ₁ ≤ scadPenalty a lam θ₂ := by
  rw [← scadPenalty_abs a lam θ₁, ← scadPenalty_abs a lam θ₂]
  exact scadPenalty_monoOn ha hlam (abs_nonneg θ₁) (abs_nonneg θ₂) h

/-- Nonnegativity of `Real.scadPenalty` for $a > 1$ and $\lambda \ge 0$. -/
theorem scadPenalty_nonneg {a lam : ℝ} (ha : 1 < a) (hlam : 0 ≤ lam) (θ : ℝ) :
    0 ≤ scadPenalty a lam θ := by
  have h := scadPenalty_mono_abs (θ₁ := 0) (θ₂ := θ) ha hlam (by rw [abs_zero]; exact abs_nonneg θ)
  rwa [scadPenalty_zero hlam] at h

/-- Exact zero characterization: for $a > 1$, $\lambda > 0$,
$p_{\lambda, a}(\theta) = 0 \iff \theta = 0$. -/
theorem scadPenalty_eq_zero_iff {a lam θ : ℝ} (ha : 1 < a) (hlam : 0 < lam) :
    scadPenalty a lam θ = 0 ↔ θ = 0 := by
  constructor
  · intro h0; by_contra hne
    set t := min |θ| lam; have ht_pos : 0 < t := lt_min (abs_pos.mpr hne) hlam
    have hlt : 0 < scadPenalty a lam t := by
      rw [scadPenalty_eq_mul_abs_of_le (by rw [abs_of_pos ht_pos]; exact min_le_right _ _),
        abs_of_pos ht_pos]; exact mul_pos hlam ht_pos
    have hle : scadPenalty a lam t ≤ scadPenalty a lam θ :=
      scadPenalty_mono_abs ha hlam.le (by rw [abs_of_pos ht_pos]; exact min_le_left _ _)
    linarith
  · rintro rfl; exact scadPenalty_zero hlam.le

/-- Global upper bound $p_{\lambda, a}(\theta) \le (a + 1)\lambda^2 / 2$. -/
theorem scadPenalty_le_const {a lam : ℝ} (ha : 1 < a) (hlam : 0 ≤ lam) (θ : ℝ) :
    scadPenalty a lam θ ≤ (a + 1) * lam ^ 2 / 2 := by
  have hal_nn : 0 ≤ a * lam := by nlinarith
  rcases le_total |θ| (a * lam) with hle | hge
  · have hmono := scadPenalty_monoOn ha hlam (abs_nonneg θ) hal_nn hle
    rw [scadPenalty_abs,
      scadPenalty_eq_const_of_ge (θ := a * lam) ha hlam (by rw [abs_of_nonneg hal_nn])] at hmono
    exact hmono
  · rw [scadPenalty_eq_const_of_ge ha hlam hge]

/-- Concavity of the SCAD penalty on $[0, \infty)$ for $a > 1$ and $\lambda \ge 0$. -/
theorem scadPenalty_concaveOn {a lam : ℝ} (ha : 1 < a) (hlam : 0 ≤ lam) :
    ConcaveOn ℝ (Ici 0) (scadPenalty a lam) := by
  refine AntitoneOn.concaveOn_of_deriv (convex_Ici 0) (continuous_scadPenalty ha hlam).continuousOn
    (by rw [interior_Ici]; exact fun _ hx ↦
      (hasDerivAt_scadPenalty_of_pos ha hlam hx).differentiableAt.differentiableWithinAt) ?_
  rw [interior_Ici]; intro x hx y hy hxy
  rw [deriv_scadPenalty_of_pos ha hlam hx, deriv_scadPenalty_of_pos ha hlam hy]
  exact antitoneOn_scadDeriv ha hx.le hy.le hxy

/-- Subadditivity of `Real.scadPenalty` on $\mathbb{R}$ for $a > 1$ and $\lambda \ge 0$. -/
theorem scadPenalty_subadditive {a lam : ℝ} (ha : 1 < a) (hlam : 0 ≤ lam) (x y : ℝ) :
    scadPenalty a lam (x + y) ≤ scadPenalty a lam x + scadPenalty a lam y := by
  refine (scadPenalty_mono_abs ha hlam (by
    rw [abs_of_nonneg (add_nonneg (abs_nonneg x) (abs_nonneg y))]; exact abs_add_le x y)).trans ?_
  set u := |x|; set v := |y|; have hu : 0 ≤ u := abs_nonneg x; have hv : 0 ≤ v := abs_nonneg y
  rw [← scadPenalty_abs a lam x, ← scadPenalty_abs a lam y]
  rcases eq_or_lt_of_le (add_nonneg hu hv) with h0 | hpos
  · have hu0 : u = 0 := by linarith
    have hv0 : v = 0 := by linarith
    rw [show |x| = 0 from hu0, show |y| = 0 from hv0, hu0, hv0, add_zero,
      scadPenalty_zero hlam, add_zero]
  · have hc := (scadPenalty_concaveOn ha hlam).2
    have h1 := hc (le_rfl : (0 : ℝ) ∈ Ici 0) (le_of_lt hpos : u + v ∈ Ici 0)
      (div_nonneg hv hpos.le) (div_nonneg hu hpos.le) (by field_simp; ring)
    have h2 := hc (le_rfl : (0 : ℝ) ∈ Ici 0) (le_of_lt hpos : u + v ∈ Ici 0)
      (div_nonneg hu hpos.le) (div_nonneg hv hpos.le) (by field_simp)
    simp only [smul_eq_mul, mul_zero, zero_add, scadPenalty_zero hlam] at h1 h2
    rw [div_mul_cancel₀ u hpos.ne'] at h1; rw [div_mul_cancel₀ v hpos.ne'] at h2
    have hsum : u / (u + v) + v / (u + v) = 1 := by field_simp
    calc scadPenalty a lam (u + v) =
            (u / (u + v) + v / (u + v)) * scadPenalty a lam (u + v) := by rw [hsum, one_mul]
      _ = u / (u + v) * scadPenalty a lam (u + v) +
            v / (u + v) * scadPenalty a lam (u + v) := by ring
      _ ≤ scadPenalty a lam u + scadPenalty a lam v := add_le_add h1 h2

/-! ### 3. Local Quadratic Approximation (LQA) majorizer and MM descent -/

/-- Fan–Li (2001) Local Quadratic Approximation (LQA) majorizer anchored at $\theta_0$. -/
noncomputable def scadLqaMajorizer (a lam θ₀ θ : ℝ) : ℝ :=
  scadPenalty a lam θ₀ + (scadDeriv a lam |θ₀| / (2 * |θ₀|)) * (θ ^ 2 - θ₀ ^ 2)

lemma scadLqaMajorizer_def (a lam θ₀ θ : ℝ) : scadLqaMajorizer a lam θ₀ θ =
    scadPenalty a lam θ₀ + (scadDeriv a lam |θ₀| / (2 * |θ₀|)) * (θ ^ 2 - θ₀ ^ 2) := rfl

@[simp, grind =] lemma scadLqaMajorizer_self (a lam θ₀ : ℝ) :
    scadLqaMajorizer a lam θ₀ θ₀ = scadPenalty a lam θ₀ := by
  simp only [scadLqaMajorizer_def, sub_self, mul_zero, add_zero]

@[simp, grind =] lemma scadLqaMajorizer_neg (a lam θ₀ θ : ℝ) :
    scadLqaMajorizer a lam θ₀ (-θ) = scadLqaMajorizer a lam θ₀ θ := by
  simp only [scadLqaMajorizer_def, neg_sq]

@[simp, grind =] lemma scadLqaMajorizer_neg_left (a lam θ₀ θ : ℝ) :
    scadLqaMajorizer a lam (-θ₀) θ = scadLqaMajorizer a lam θ₀ θ := by
  simp only [scadLqaMajorizer_def, scadPenalty_neg, abs_neg, neg_sq]

/-- Exact derivative of `Real.scadLqaMajorizer a lam θ₀` at any $\theta \in \mathbb{R}$. -/
theorem hasDerivAt_scadLqaMajorizer (a lam θ₀ θ : ℝ) :
    HasDerivAt (scadLqaMajorizer a lam θ₀) ((scadDeriv a lam |θ₀| / |θ₀|) * θ) θ := by
  rw [show scadLqaMajorizer a lam θ₀ = fun t ↦
      scadPenalty a lam θ₀ + (scadDeriv a lam |θ₀| / (2 * |θ₀|)) * (t ^ 2 - θ₀ ^ 2) from
    funext (scadLqaMajorizer_def a lam θ₀)]
  have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2 - θ₀ ^ 2) (2 * θ) θ := by
    simpa using (hasDerivAt_pow 2 θ).sub_const (θ₀ ^ 2)
  convert (hsq.const_mul (scadDeriv a lam |θ₀| / (2 * |θ₀|))).const_add
    (scadPenalty a lam θ₀) using 1
  rcases eq_or_ne |θ₀| 0 with h0 | hne
  · simp [h0]
  · field_simp

/-- Exact derivative tangency at $\theta_0 \ne 0$ for $a > 1$ and $\lambda \ge 0$. -/
theorem deriv_scadLqaMajorizer_eq_deriv_scadPenalty {a lam θ₀ : ℝ} (ha : 1 < a) (hlam : 0 ≤ lam)
    (hθ₀ : θ₀ ≠ 0) :
    deriv (scadLqaMajorizer a lam θ₀) θ₀ = deriv (scadPenalty a lam) θ₀ := by
  rw [(hasDerivAt_scadLqaMajorizer a lam θ₀ θ₀).deriv]
  rcases lt_or_gt_of_ne hθ₀ with hneg | hpos
  · rw [(hasDerivAt_scadPenalty_of_neg ha hlam hneg).deriv, scadDeriv_abs, abs_of_neg hneg]
    field_simp
  · rw [(hasDerivAt_scadPenalty_of_pos ha hlam hpos).deriv, abs_of_pos hpos,
      div_mul_cancel₀ _ hpos.ne']

/-- Global convexity of `Real.scadLqaMajorizer a lam θ₀` for $a > 1$ and $\lambda \ge 0$. -/
theorem convexOn_scadLqaMajorizer {a lam : ℝ} (ha : 1 < a) (hlam : 0 ≤ lam) (θ₀ : ℝ) :
    ConvexOn ℝ univ (scadLqaMajorizer a lam θ₀) := by
  have hc_nn : 0 ≤ scadDeriv a lam |θ₀| / |θ₀| :=
    div_nonneg (scadDeriv_nonneg ha hlam |θ₀|) (abs_nonneg θ₀)
  have hcont : Continuous (scadLqaMajorizer a lam θ₀) := by
    rw [show scadLqaMajorizer a lam θ₀ = _ from funext (scadLqaMajorizer_def a lam θ₀)]; fun_prop
  refine MonotoneOn.convexOn_of_deriv convex_univ hcont.continuousOn
    (by rw [interior_univ]; exact fun x _ ↦
      (hasDerivAt_scadLqaMajorizer a lam θ₀ x).differentiableAt.differentiableWithinAt) ?_
  rw [interior_univ]; intro x _ y _ hxy
  rw [(hasDerivAt_scadLqaMajorizer a lam θ₀ x).deriv,
    (hasDerivAt_scadLqaMajorizer a lam θ₀ y).deriv]
  exact mul_le_mul_of_nonneg_left hxy hc_nn

/-- Global LQA majorization inequality (Fan–Li 2001, Hunter–Li 2005). -/
theorem scadPenalty_le_scadLqaMajorizer {a lam θ₀ : ℝ} (ha : 1 < a) (hlam : 0 ≤ lam)
    (hθ₀ : θ₀ ≠ 0) (θ : ℝ) : scadPenalty a lam θ ≤ scadLqaMajorizer a lam θ₀ θ := by
  set t₀ := |θ₀|; set t := |θ|; have ht₀ : 0 < t₀ := abs_pos.mpr hθ₀
  have h1 : scadLqaMajorizer a lam θ₀ θ = scadLqaMajorizer a lam t₀ t := by
    simp only [scadLqaMajorizer_def, t₀, t, scadPenalty_abs, abs_abs, sq_abs]
  rw [← sub_nonneg, h1, ← scadPenalty_abs a lam θ]
  set g : ℝ → ℝ := fun s ↦ scadLqaMajorizer a lam t₀ s - scadPenalty a lam s
  have hg_cont : Continuous g := by
    refine Continuous.sub ?_ (continuous_scadPenalty ha hlam)
    rw [show scadLqaMajorizer a lam t₀ = _ from funext (scadLqaMajorizer_def a lam t₀)]; fun_prop
  have hg_deriv : ∀ s : ℝ, 0 < s →
      HasDerivAt g ((scadDeriv a lam t₀ / t₀) * s - scadDeriv a lam s) s := fun s hs ↦ by
    have hd := hasDerivAt_scadLqaMajorizer a lam t₀ s; rw [abs_of_pos ht₀] at hd
    exact hd.sub (hasDerivAt_scadPenalty_of_pos ha hlam hs)
  have hg_zero : g t₀ = 0 := by simp [g]
  rcases le_total t t₀ with hle | hge
  · have hanti : AntitoneOn g (Icc 0 t₀) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc 0 t₀) hg_cont.continuousOn
        (by rw [interior_Icc]
            exact fun s hs ↦ (hg_deriv s hs.1).differentiableAt.differentiableWithinAt) ?_
      rw [interior_Icc]; intro s hs; rw [(hg_deriv s hs.1).deriv]
      have hmul := mul_le_mul_of_nonneg_right
        (antitoneOn_scadDeriv_div_self ha hlam hs.1 ht₀ hs.2.le) hs.1.le
      rw [div_mul_cancel₀ _ hs.1.ne'] at hmul; linarith
    have h := hanti ⟨abs_nonneg θ, hle⟩ ⟨ht₀.le, le_rfl⟩ hle; rwa [hg_zero] at h
  · have hmono : MonotoneOn g (Ici t₀) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici t₀) hg_cont.continuousOn
        (by rw [interior_Ici]; exact fun s hs ↦
          (hg_deriv s (lt_trans ht₀ hs)).differentiableAt.differentiableWithinAt) ?_
      rw [interior_Ici]; intro s hs; have hs0 : 0 < s := lt_trans ht₀ hs
      rw [(hg_deriv s hs0).deriv]
      have hmul := mul_le_mul_of_nonneg_right
        (antitoneOn_scadDeriv_div_self ha hlam ht₀ hs0 hs.le) hs0.le
      rw [div_mul_cancel₀ _ hs0.ne'] at hmul; linarith
    have h := hmono (le_rfl : t₀ ∈ Ici t₀) hge hge; rwa [hg_zero] at h

/-- Majorize–Minimize (MM) descent guarantee of the LQA algorithm. -/
theorem scadLqa_mm_descent {a lam θ₀ θ₁ : ℝ} {loss : ℝ → ℝ} (ha : 1 < a) (hlam : 0 ≤ lam)
    (hθ₀ : θ₀ ≠ 0)
    (hstep : loss θ₁ + scadLqaMajorizer a lam θ₀ θ₁ ≤ loss θ₀ + scadLqaMajorizer a lam θ₀ θ₀) :
    loss θ₁ + scadPenalty a lam θ₁ ≤ loss θ₀ + scadPenalty a lam θ₀ := by
  have hmaj := scadPenalty_le_scadLqaMajorizer ha hlam hθ₀ θ₁
  rw [scadLqaMajorizer_self] at hstep; linarith

/-! ### 4. Comparison with $\ell_1$, large-signal unbiasedness, and separation witnesses -/

/-- Exact excess of $\ell_1$ over SCAD in $\lambda \le |\theta| \le a\lambda$ ($a > 1$). -/
theorem lasso_sub_scadPenalty_mid {a lam θ : ℝ} (ha : 1 < a) (hlo : lam ≤ |θ|)
    (hhi : |θ| ≤ a * lam) :
    lam * |θ| - scadPenalty a lam θ = (|θ| - lam) ^ 2 / (2 * (a - 1)) := by
  have ha1 : a - 1 ≠ 0 := by linarith
  rw [scadPenalty_eq_mid_of_le ha hlo hhi]; field_simp; ring

/-- Global domination by $\ell_1$: $p_{\lambda, a}(\theta) \le \lambda |\theta|$. -/
theorem scadPenalty_le_mul_abs {a lam : ℝ} (ha : 1 < a) (hlam : 0 ≤ lam) (θ : ℝ) :
    scadPenalty a lam θ ≤ lam * |θ| := by
  have ha1 : 0 < a - 1 := by linarith
  rcases le_or_gt |θ| lam with h1 | h1
  · rw [scadPenalty_eq_mul_abs_of_le h1]
  · rcases le_or_gt |θ| (a * lam) with h2 | h2
    · have := lasso_sub_scadPenalty_mid ha h1.le h2
      have hnn : 0 ≤ (|θ| - lam) ^ 2 / (2 * (a - 1)) := by positivity
      linarith
    · rw [scadPenalty_eq_const_of_ge ha hlam h2.le]; nlinarith

/-- Strict domination by $\ell_1$ beyond the linear region ($\lambda > 0$, $|\theta| > \lambda$). -/
theorem scadPenalty_lt_mul_abs {a lam θ : ℝ} (ha : 1 < a) (hlam : 0 < lam) (hθ : lam < |θ|) :
    scadPenalty a lam θ < lam * |θ| := by
  have ha1 : 0 < a - 1 := by linarith
  rcases le_or_gt |θ| (a * lam) with h2 | h2
  · have := lasso_sub_scadPenalty_mid ha hθ.le h2
    have hpos : 0 < (|θ| - lam) ^ 2 / (2 * (a - 1)) :=
      div_pos (sq_pos_of_pos (by linarith)) (by linarith)
    linarith
  · rw [scadPenalty_eq_const_of_ge ha hlam.le h2.le]; nlinarith

/-- Exact deficit from the saturation ceiling in $\lambda \le |\theta| \le a\lambda$ ($a > 1$). -/
theorem scadPenalty_const_sub_mid {a lam θ : ℝ} (ha : 1 < a) (hlo : lam ≤ |θ|)
    (hhi : |θ| ≤ a * lam) :
    (a + 1) * lam ^ 2 / 2 - scadPenalty a lam θ = (a * lam - |θ|) ^ 2 / (2 * (a - 1)) := by
  have ha1 : a - 1 ≠ 0 := by linarith
  rw [scadPenalty_eq_mid_of_le ha hlo hhi]; field_simp; ring

private lemma proximal_scad_gap_of_ge_nonneg {a lam y θ : ℝ} (ha : 2 < a) (hlam : 0 ≤ lam)
    (hy : a * lam ≤ y) :
    (1 / 2) * (y - θ) ^ 2 + scadPenalty a lam θ ≥ scadPenalty a lam y ∧
      ((1 / 2) * (y - θ) ^ 2 + scadPenalty a lam θ = scadPenalty a lam y → θ = y) := by
  have ha1 : 1 < a := by linarith
  have hy0 : 0 ≤ y := le_trans (by nlinarith) hy
  rw [scadPenalty_eq_const_of_ge (θ := y) ha1 hlam (by rwa [abs_of_nonneg hy0])]
  have hsq_abs : (y - |θ|) ^ 2 ≤ (y - θ) ^ 2 := by
    rcases le_total 0 θ with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h]; nlinarith
  rcases le_or_gt |θ| lam with h1 | h1
  · rw [scadPenalty_eq_mul_abs_of_le h1]
    have hdiff : (a * lam - |θ|) ^ 2 ≤ (y - |θ|) ^ 2 :=
      pow_le_pow_left₀ (by nlinarith) (by linarith) 2
    have hid : (a * lam - |θ|) ^ 2 + 2 * lam * |θ| - (a + 1) * lam ^ 2 =
        (|θ| - (a - 1) * lam) ^ 2 + (a - 2) * lam ^ 2 := by ring
    refine ⟨by nlinarith [sq_nonneg (|θ| - (a - 1) * lam), sq_nonneg lam], fun heq ↦ ?_⟩
    have hlam0 : lam = 0 := by
      by_contra hne
      have : 0 < (a - 2) * lam ^ 2 := mul_pos (by linarith) (sq_pos_of_ne_zero hne)
      nlinarith [sq_nonneg (|θ| - (a - 1) * lam)]
    subst hlam0
    have hθz : θ = 0 := abs_eq_zero.mp (le_antisymm h1 (abs_nonneg θ))
    subst hθz
    simp only [sub_zero, zero_mul, mul_zero, add_zero, zero_pow (by norm_num : 2 ≠ 0),
      zero_div] at heq
    exact (sq_eq_zero_iff.mp (by linarith : y ^ 2 = 0)).symm
  · rcases le_or_gt |θ| (a * lam) with h2 | h2
    · have hdef := scadPenalty_const_sub_mid ha1 h1.le h2
      have hsq_le : (a * lam - |θ|) ^ 2 ≤ (y - |θ|) ^ 2 :=
        pow_le_pow_left₀ (by linarith) (by linarith) 2
      have hgap : (a - 2) / (2 * (a - 1)) * (a * lam - |θ|) ^ 2 =
          (1 / 2) * (a * lam - |θ|) ^ 2 - (a * lam - |θ|) ^ 2 / (2 * (a - 1)) := by
        have ha1' : a - 1 ≠ 0 := by linarith
        field_simp; ring
      have hcoef_pos : 0 < (a - 2) / (2 * (a - 1)) := div_pos (by linarith) (by linarith)
      refine ⟨by nlinarith [sq_nonneg (a * lam - |θ|)], fun heq ↦ ?_⟩
      have hzero : (a * lam - |θ|) ^ 2 = 0 := by nlinarith [sq_nonneg (a * lam - |θ|)]
      have hdef0 : (a + 1) * lam ^ 2 / 2 - scadPenalty a lam θ = 0 := by
        rw [hdef, hzero, zero_div]
      linarith [sq_eq_zero_iff.mp (by linarith : (y - θ) ^ 2 = 0)]
    · rw [scadPenalty_eq_const_of_ge ha1 hlam h2.le]
      refine ⟨by nlinarith [sq_nonneg (y - θ)], fun heq ↦ ?_⟩
      linarith [sq_eq_zero_iff.mp (by linarith : (y - θ) ^ 2 = 0)]

/-- Large-signal unbiasedness of SCAD: for $a > 2$, $\lambda \ge 0$, and $|y| \ge a\lambda$,
$\theta = y$ attains the global minimum of the SCAD proximal objective. -/
theorem proximal_scad_le_of_ge {a lam y : ℝ} (ha : 2 < a) (hlam : 0 ≤ lam) (hy : a * lam ≤ |y|)
    (θ : ℝ) : (1 / 2) * (y - y) ^ 2 + scadPenalty a lam y ≤
      (1 / 2) * (y - θ) ^ 2 + scadPenalty a lam θ := by
  simp only [sub_self, zero_pow (by norm_num : 2 ≠ 0), mul_zero, zero_add]
  rcases le_total 0 y with hy0 | hy0
  · rw [abs_of_nonneg hy0] at hy; exact (proximal_scad_gap_of_ge_nonneg ha hlam hy (θ := θ)).1
  · rw [abs_of_nonpos hy0] at hy
    have h := (proximal_scad_gap_of_ge_nonneg ha hlam (y := -y) hy (θ := -θ)).1
    have hsq : (-y - -θ) ^ 2 = (y - θ) ^ 2 := by ring
    rwa [hsq, scadPenalty_neg, scadPenalty_neg] at h

/-- Exact unique global optimality of $\theta = y$ for $a > 2$, $\lambda \ge 0$,
$|y| \ge a\lambda$. -/
theorem proximal_scad_unique_min_of_ge {a lam y θ : ℝ} (ha : 2 < a) (hlam : 0 ≤ lam)
    (hy : a * lam ≤ |y|) :
    (1 / 2) * (y - θ) ^ 2 + scadPenalty a lam θ ≤
        (1 / 2) * (y - y) ^ 2 + scadPenalty a lam y ↔ θ = y := by
  refine ⟨fun hle ↦ ?_, fun h ↦ h ▸ le_rfl⟩
  have hge := proximal_scad_le_of_ge ha hlam hy θ
  have heq : (1 / 2) * (y - θ) ^ 2 + scadPenalty a lam θ = scadPenalty a lam y := by
    have : (1 / 2 : ℝ) * (y - y) ^ 2 = 0 := by ring
    linarith
  rcases le_total 0 y with hy0 | hy0
  · rw [abs_of_nonneg hy0] at hy; exact (proximal_scad_gap_of_ge_nonneg ha hlam hy (θ := θ)).2 heq
  · rw [abs_of_nonpos hy0] at hy
    have h := (proximal_scad_gap_of_ge_nonneg ha hlam (y := -y) hy (θ := -θ)).2
    have hsq : (-y - -θ) ^ 2 = (y - θ) ^ 2 := by ring
    rw [hsq, scadPenalty_neg, scadPenalty_neg] at h; linarith [h heq]

/-- `y` is a global minimizer on `Set.univ` of the SCAD proximal objective when $a > 2$,
$\lambda \ge 0$, and $|y| \ge a\lambda$. -/
theorem isMinOn_proximal_scad_of_ge {a lam y : ℝ} (ha : 2 < a) (hlam : 0 ≤ lam)
    (hy : a * lam ≤ |y|) :
    IsMinOn (fun θ ↦ (1 / 2) * (y - θ) ^ 2 + scadPenalty a lam θ) univ y :=
  isMinOn_univ_iff.mpr fun θ ↦ proximal_scad_le_of_ge ha hlam hy θ

/-- Sharpness of $a > 2$: at $a = 3/2$, $\lambda = 1$, $y = 3/2$, $\theta = 1$ strictly beats
$\theta = y$ ($9/8 < 5/4$). -/
theorem exists_proximal_scad_biased_of_lt_two :
    ∃ a lam y θ : ℝ, 1 < a ∧ a < 2 ∧ 0 < lam ∧ |y| = a * lam ∧
      (1 / 2) * (y - θ) ^ 2 + scadPenalty a lam θ <
        (1 / 2) * (y - y) ^ 2 + scadPenalty a lam y := by
  refine ⟨3 / 2, 1, 3 / 2, 1, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [scadPenalty_eq_mul_abs_of_le (by norm_num),
    scadPenalty_eq_const_of_ge (by norm_num) (by norm_num) (by norm_num)]; norm_num

/-- Separation witness comparing SCAD ($a = 3.7$, $\lambda = 1$) against $\ell_1$ at $y = 5$. -/
theorem exists_scad_vs_lasso_unbiased_separation :
    ∃ a lam y : ℝ, 2 < a ∧ 0 < lam ∧ a * lam < |y| ∧
      scadDeriv a lam y = 0 ∧
      IsMinOn (fun θ ↦ (1 / 2) * (y - θ) ^ 2 + scadPenalty a lam θ) univ y ∧
      scadPenalty a lam y < lam * |y| ∧
      (1 / 2) * (y - (y - lam)) ^ 2 + lam * |y - lam| <
        (1 / 2) * (y - y) ^ 2 + lam * |y| := by
  refine ⟨37 / 10, 1, 5, by norm_num, by norm_num, by norm_num,
    scadDeriv_eq_zero_of_ge (by norm_num) (by norm_num),
    isMinOn_proximal_scad_of_ge (by norm_num) (by norm_num) (by norm_num),
    scadPenalty_lt_mul_abs (by norm_num) (by norm_num) (by norm_num), by norm_num⟩

end Real

/-! ### 5. Group-SCAD penalty: Euclidean and weighted matrix forms -/

namespace EuclideanSpace

variable {ι : Type*} [Fintype ι]

/-- Unweighted Euclidean group-SCAD penalty $p_{\lambda, a}(\|w\|_2)$ on `EuclideanSpace ℝ ι`. -/
noncomputable def groupScadPenalty (a lam : ℝ) (w : EuclideanSpace ℝ ι) : ℝ :=
  Real.scadPenalty a lam ‖w‖

lemma groupScadPenalty_def (a lam : ℝ) (w : EuclideanSpace ℝ ι) :
    groupScadPenalty a lam w = Real.scadPenalty a lam ‖w‖ := rfl

@[simp, grind =] lemma groupScadPenalty_neg (a lam : ℝ) (w : EuclideanSpace ℝ ι) :
    groupScadPenalty a lam (-w) = groupScadPenalty a lam w := by
  simp only [groupScadPenalty_def, norm_neg]

@[simp, grind =] lemma groupScadPenalty_zero_mid (a : ℝ) (w : EuclideanSpace ℝ ι) :
    groupScadPenalty a 0 w = 0 := by simp only [groupScadPenalty_def, Real.scadPenalty_zero_mid]

lemma groupScadPenalty_zero {a lam : ℝ} (hlam : 0 ≤ lam) :
    groupScadPenalty a lam (0 : EuclideanSpace ℝ ι) = 0 := by
  rw [groupScadPenalty_def, norm_zero, Real.scadPenalty_zero hlam]

lemma groupScadPenalty_nonneg {a lam : ℝ} (ha : 1 < a) (hlam : 0 ≤ lam)
    (w : EuclideanSpace ℝ ι) : 0 ≤ groupScadPenalty a lam w := Real.scadPenalty_nonneg ha hlam ‖w‖

theorem groupScadPenalty_eq_zero_iff {a lam : ℝ} (ha : 1 < a) (hlam : 0 < lam)
    (w : EuclideanSpace ℝ ι) : groupScadPenalty a lam w = 0 ↔ w = 0 := by
  rw [groupScadPenalty_def, Real.scadPenalty_eq_zero_iff ha hlam, norm_eq_zero]

/-- Group-norm monotonicity of `EuclideanSpace.groupScadPenalty`. -/
theorem groupScadPenalty_mono_norm {a lam : ℝ} (ha : 1 < a) (hlam : 0 ≤ lam)
    {w₁ w₂ : EuclideanSpace ℝ ι} (h : ‖w₁‖ ≤ ‖w₂‖) :
    groupScadPenalty a lam w₁ ≤ groupScadPenalty a lam w₂ :=
  Real.scadPenalty_monoOn ha hlam (norm_nonneg w₁) (norm_nonneg w₂) h

/-- Continuity of `EuclideanSpace.groupScadPenalty` for $a > 1$ and $\lambda \ge 0$. -/
theorem continuous_groupScadPenalty {a lam : ℝ} (ha : 1 < a) (hlam : 0 ≤ lam) :
    Continuous (groupScadPenalty a lam : EuclideanSpace ℝ ι → ℝ) :=
  (Real.continuous_scadPenalty ha hlam).comp continuous_norm

/-- Quadratic LQA majorizer for `EuclideanSpace.groupScadPenalty` anchored at $w_0$. -/
noncomputable def groupScadLqaMajorizer (a lam : ℝ) (w₀ w : EuclideanSpace ℝ ι) : ℝ :=
  Real.scadLqaMajorizer a lam ‖w₀‖ ‖w‖

lemma groupScadLqaMajorizer_def (a lam : ℝ) (w₀ w : EuclideanSpace ℝ ι) :
    groupScadLqaMajorizer a lam w₀ w = Real.scadLqaMajorizer a lam ‖w₀‖ ‖w‖ := rfl

@[simp, grind =] lemma groupScadLqaMajorizer_self (a lam : ℝ) (w₀ : EuclideanSpace ℝ ι) :
    groupScadLqaMajorizer a lam w₀ w₀ = groupScadPenalty a lam w₀ :=
  Real.scadLqaMajorizer_self a lam ‖w₀‖

/-- Explicit coordinate-quadratic form of `EuclideanSpace.groupScadLqaMajorizer`. -/
theorem groupScadLqaMajorizer_eq_sum_sq (a lam : ℝ) (w₀ w : EuclideanSpace ℝ ι) :
    groupScadLqaMajorizer a lam w₀ w = groupScadPenalty a lam w₀ +
      (Real.scadDeriv a lam ‖w₀‖ / (2 * ‖w₀‖)) *
        ((∑ j : ι, w j ^ 2) - (∑ j : ι, w₀ j ^ 2)) := by
  rw [groupScadLqaMajorizer_def, Real.scadLqaMajorizer_def, groupScadPenalty_def,
    abs_of_nonneg (norm_nonneg w₀), EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]

/-- Global LQA majorization inequality for `EuclideanSpace.groupScadPenalty`. -/
theorem groupScadPenalty_le_lqaMajorizer {a lam : ℝ} (ha : 1 < a) (hlam : 0 ≤ lam)
    {w₀ : EuclideanSpace ℝ ι} (hw₀ : w₀ ≠ 0) (w : EuclideanSpace ℝ ι) :
    groupScadPenalty a lam w ≤ groupScadLqaMajorizer a lam w₀ w :=
  Real.scadPenalty_le_scadLqaMajorizer ha hlam (norm_ne_zero_iff.mpr hw₀) ‖w‖

end EuclideanSpace

namespace Matrix

variable {m ι : Type*} [Fintype m] [Fintype ι]

/-- Weighted Euclidean group seminorm $\|M w\|_2 = \sqrt{\sum_{i \in m} (M w)_i^2}$. -/
noncomputable def groupScadNorm (M : Matrix m ι ℝ) (w : ι → ℝ) : ℝ :=
  Real.sqrt (∑ i : m, (M.mulVec w i) ^ 2)

lemma groupScadNorm_def (M : Matrix m ι ℝ) (w : ι → ℝ) :
    groupScadNorm M w = Real.sqrt (∑ i : m, (M.mulVec w i) ^ 2) := rfl

lemma groupScadNorm_nonneg (M : Matrix m ι ℝ) (w : ι → ℝ) : 0 ≤ groupScadNorm M w :=
  Real.sqrt_nonneg _

lemma sq_groupScadNorm (M : Matrix m ι ℝ) (w : ι → ℝ) :
    (groupScadNorm M w) ^ 2 = ∑ i : m, (M.mulVec w i) ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

@[simp, grind =] lemma groupScadNorm_zero (M : Matrix m ι ℝ) : groupScadNorm M 0 = 0 := by
  simp [groupScadNorm_def]

@[simp, grind =] lemma groupScadNorm_neg (M : Matrix m ι ℝ) (w : ι → ℝ) :
    groupScadNorm M (-w) = groupScadNorm M w := by
  simp only [groupScadNorm_def, Matrix.mulVec_neg, Pi.neg_apply, neg_sq]

lemma groupScadNorm_one [DecidableEq ι] (w : ι → ℝ) :
    groupScadNorm (1 : Matrix ι ι ℝ) w = Real.sqrt (∑ j : ι, w j ^ 2) := by
  simp only [groupScadNorm_def, Matrix.one_mulVec]

lemma groupScadNorm_smul_left (c : ℝ) (M : Matrix m ι ℝ) (w : ι → ℝ) :
    groupScadNorm (c • M) w = |c| * groupScadNorm M w := by
  rw [groupScadNorm_def, groupScadNorm_def]
  have hsum : ∑ i : m, ((c • M).mulVec w i) ^ 2 = c ^ 2 * ∑ i : m, (M.mulVec w i) ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by simp [Matrix.smul_mulVec, mul_pow]
  rw [hsum, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

lemma groupScadNorm_smul_right (c : ℝ) (M : Matrix m ι ℝ) (w : ι → ℝ) :
    groupScadNorm M (c • w) = |c| * groupScadNorm M w := by
  rw [groupScadNorm_def, groupScadNorm_def]
  have hsum : ∑ i : m, (M.mulVec (c • w) i) ^ 2 = c ^ 2 * ∑ i : m, (M.mulVec w i) ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by simp [Matrix.mulVec_smul, mul_pow]
  rw [hsum, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

/-- Empirical basis-norm scaling (Fan–Ma–Dai 2014): scaling $B$ by $|m|^{-1/2}$ yields
$\|w\|_B = \sqrt{\frac{1}{|m|} \sum_{i \in m} (B w)_i^2}$. -/
theorem groupScadNorm_empirical_scale (B : Matrix m ι ℝ) (w : ι → ℝ) :
    groupScadNorm ((Real.sqrt (Fintype.card m : ℝ))⁻¹ • B) w =
      Real.sqrt ((1 / (Fintype.card m : ℝ)) * ∑ i : m, (B.mulVec w i) ^ 2) := by
  rw [groupScadNorm_smul_left, groupScadNorm_def,
    abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
    ← Real.sqrt_inv, ← Real.sqrt_mul (inv_nonneg.mpr (Nat.cast_nonneg _)), one_div]

/-- Weighted matrix group-SCAD penalty $p_{\lambda, a}(\|M w\|_2)$. -/
noncomputable def groupScadPenalty (a lam : ℝ) (M : Matrix m ι ℝ) (w : ι → ℝ) : ℝ :=
  Real.scadPenalty a lam (groupScadNorm M w)

lemma groupScadPenalty_def (a lam : ℝ) (M : Matrix m ι ℝ) (w : ι → ℝ) :
    groupScadPenalty a lam M w = Real.scadPenalty a lam (groupScadNorm M w) := rfl

@[simp, grind =] lemma groupScadPenalty_neg (a lam : ℝ) (M : Matrix m ι ℝ) (w : ι → ℝ) :
    groupScadPenalty a lam M (-w) = groupScadPenalty a lam M w := by
  simp only [groupScadPenalty_def, groupScadNorm_neg]

@[simp, grind =] lemma groupScadPenalty_zero_mid (a : ℝ) (M : Matrix m ι ℝ) (w : ι → ℝ) :
    groupScadPenalty a 0 M w = 0 := by simp only [groupScadPenalty_def, Real.scadPenalty_zero_mid]

lemma groupScadPenalty_zero {a lam : ℝ} (hlam : 0 ≤ lam) (M : Matrix m ι ℝ) :
    groupScadPenalty a lam M 0 = 0 := by
  rw [groupScadPenalty_def, groupScadNorm_zero, Real.scadPenalty_zero hlam]

lemma groupScadPenalty_nonneg {a lam : ℝ} (ha : 1 < a) (hlam : 0 ≤ lam) (M : Matrix m ι ℝ)
    (w : ι → ℝ) : 0 ≤ groupScadPenalty a lam M w :=
  Real.scadPenalty_nonneg ha hlam (groupScadNorm M w)

/-- Global upper bound $(a + 1)\lambda^2 / 2$ for the weighted matrix group-SCAD penalty. -/
theorem groupScadPenalty_le_const {a lam : ℝ} (ha : 1 < a) (hlam : 0 ≤ lam) (M : Matrix m ι ℝ)
    (w : ι → ℝ) : groupScadPenalty a lam M w ≤ (a + 1) * lam ^ 2 / 2 :=
  Real.scadPenalty_le_const ha hlam (groupScadNorm M w)

/-- Constant saturation region for the weighted matrix group-SCAD penalty. -/
theorem groupScadPenalty_eq_const_of_ge {a lam : ℝ} (ha : 1 < a) (hlam : 0 ≤ lam)
    (M : Matrix m ι ℝ) {w : ι → ℝ} (hw : a * lam ≤ groupScadNorm M w) :
    groupScadPenalty a lam M w = (a + 1) * lam ^ 2 / 2 :=
  Real.scadPenalty_eq_const_of_ge ha hlam (by rwa [abs_of_nonneg (groupScadNorm_nonneg M w)])

/-- Group-norm monotonicity of the weighted matrix group-SCAD penalty. -/
theorem groupScadPenalty_mono_norm {a lam : ℝ} (ha : 1 < a) (hlam : 0 ≤ lam) (M : Matrix m ι ℝ)
    {w₁ w₂ : ι → ℝ} (h : groupScadNorm M w₁ ≤ groupScadNorm M w₂) :
    groupScadPenalty a lam M w₁ ≤ groupScadPenalty a lam M w₂ :=
  Real.scadPenalty_monoOn ha hlam (groupScadNorm_nonneg M w₁) (groupScadNorm_nonneg M w₂) h

/-- Quadratic LQA majorizer for the weighted matrix group-SCAD penalty anchored at $w_0$. -/
noncomputable def groupScadLqaMajorizer (a lam : ℝ) (M : Matrix m ι ℝ) (w₀ w : ι → ℝ) : ℝ :=
  Real.scadLqaMajorizer a lam (groupScadNorm M w₀) (groupScadNorm M w)

lemma groupScadLqaMajorizer_def (a lam : ℝ) (M : Matrix m ι ℝ) (w₀ w : ι → ℝ) :
    groupScadLqaMajorizer a lam M w₀ w =
      Real.scadLqaMajorizer a lam (groupScadNorm M w₀) (groupScadNorm M w) := rfl

@[simp, grind =] lemma groupScadLqaMajorizer_self (a lam : ℝ) (M : Matrix m ι ℝ) (w₀ : ι → ℝ) :
    groupScadLqaMajorizer a lam M w₀ w₀ = groupScadPenalty a lam M w₀ :=
  Real.scadLqaMajorizer_self a lam (groupScadNorm M w₀)

/-- Explicit quadratic form of `Matrix.groupScadLqaMajorizer` in $M w$. -/
theorem groupScadLqaMajorizer_eq_quadratic (a lam : ℝ) (M : Matrix m ι ℝ) (w₀ w : ι → ℝ) :
    groupScadLqaMajorizer a lam M w₀ w = groupScadPenalty a lam M w₀ +
      (Real.scadDeriv a lam (groupScadNorm M w₀) / (2 * groupScadNorm M w₀)) *
        ((∑ i : m, (M.mulVec w i) ^ 2) - (∑ i : m, (M.mulVec w₀ i) ^ 2)) := by
  rw [groupScadLqaMajorizer_def, Real.scadLqaMajorizer_def, groupScadPenalty_def,
    abs_of_nonneg (groupScadNorm_nonneg M w₀), sq_groupScadNorm, sq_groupScadNorm]

/-- Global LQA majorization inequality for the weighted matrix group-SCAD penalty. -/
theorem groupScadPenalty_le_lqaMajorizer {a lam : ℝ} (ha : 1 < a) (hlam : 0 ≤ lam)
    (M : Matrix m ι ℝ) {w₀ : ι → ℝ} (hw₀ : groupScadNorm M w₀ ≠ 0) (w : ι → ℝ) :
    groupScadPenalty a lam M w ≤ groupScadLqaMajorizer a lam M w₀ w :=
  Real.scadPenalty_le_scadLqaMajorizer ha hlam hw₀ (groupScadNorm M w)

/-- Majorize–Minimize (MM) descent guarantee for the weighted matrix group-SCAD LQA update. -/
theorem groupScadLqa_mm_descent {a lam : ℝ} (ha : 1 < a) (hlam : 0 ≤ lam) (M : Matrix m ι ℝ)
    {loss : (ι → ℝ) → ℝ} {w₀ w₁ : ι → ℝ} (hw₀ : groupScadNorm M w₀ ≠ 0)
    (hstep : loss w₁ + groupScadLqaMajorizer a lam M w₀ w₁ ≤
      loss w₀ + groupScadLqaMajorizer a lam M w₀ w₀) :
    loss w₁ + groupScadPenalty a lam M w₁ ≤ loss w₀ + groupScadPenalty a lam M w₀ := by
  have hmaj := groupScadPenalty_le_lqaMajorizer ha hlam M hw₀ w₁
  rw [groupScadLqaMajorizer_self] at hstep; linarith

end Matrix

/-! ### 6. Bayesian Information Criterion (BIC) model selection -/

namespace Real

/-- Standard Gaussian BIC: $\mathrm{BIC}(\mathrm{rss}, \mathrm{df}, n) =
n \log(\mathrm{rss} / n) + \mathrm{df} \cdot \log n$. -/
noncomputable def bicCriterion (rss df n : ℝ) : ℝ := n * Real.log (rss / n) + df * Real.log n

lemma bicCriterion_def (rss df n : ℝ) :
    bicCriterion rss df n = n * Real.log (rss / n) + df * Real.log n := rfl

/-- Per-observation normalized BIC: $\log(\mathrm{rss} / n) + \mathrm{df} \cdot \log n / n$. -/
noncomputable def normalizedBicCriterion (rss df n : ℝ) : ℝ :=
  Real.log (rss / n) + df * Real.log n / n

lemma normalizedBicCriterion_def (rss df n : ℝ) :
    normalizedBicCriterion rss df n = Real.log (rss / n) + df * Real.log n / n := rfl

/-- Exact scaling relation between standard and normalized BIC for $n \ne 0$. -/
theorem bicCriterion_eq_mul_normalizedBicCriterion {rss df n : ℝ} (hn : n ≠ 0) :
    bicCriterion rss df n = n * normalizedBicCriterion rss df n := by
  rw [bicCriterion_def, normalizedBicCriterion_def]; field_simp

/-- Variance-estimate form of BIC: $\mathrm{rss} = n \hat{\sigma}^2$ ($n \ne 0$). -/
theorem bicCriterion_mul_sigmaSq {σSq df n : ℝ} (hn : n ≠ 0) :
    bicCriterion (n * σSq) df n = n * Real.log σSq + df * Real.log n := by
  rw [bicCriterion_def, mul_div_cancel_left₀ σSq hn]

/-- Relation between normalized BIC and $\log(\mathrm{rss}) + \mathrm{df}\cdot\log n / n$. -/
theorem normalizedBicCriterion_eq_log_rss_sub {rss df n : ℝ} (hrss : 0 < rss) (hn : 0 < n) :
    normalizedBicCriterion rss df n = (Real.log rss + df * Real.log n / n) - Real.log n := by
  rw [normalizedBicCriterion_def, Real.log_div hrss.ne' hn.ne']; ring

/-- Difference formula between two models at fixed $n > 0$ with $\mathrm{rss}_1,
\mathrm{rss}_2 > 0$. -/
theorem bicCriterion_sub_bicCriterion {rss₁ rss₂ df₁ df₂ n : ℝ}
    (h₁ : 0 < rss₁) (h₂ : 0 < rss₂) (hn : 0 < n) :
    bicCriterion rss₁ df₁ n - bicCriterion rss₂ df₂ n =
      n * Real.log (rss₁ / rss₂) + (df₁ - df₂) * Real.log n := by
  rw [bicCriterion_def, bicCriterion_def, Real.log_div h₁.ne' hn.ne',
    Real.log_div h₂.ne' hn.ne', Real.log_div h₁.ne' h₂.ne']; ring

/-- Equivalence of model comparison under `bicCriterion` and `normalizedBicCriterion` ($n > 0$). -/
theorem bicCriterion_le_iff_normalized {rss₁ rss₂ df₁ df₂ n : ℝ} (hn : 0 < n) :
    bicCriterion rss₁ df₁ n ≤ bicCriterion rss₂ df₂ n ↔
      normalizedBicCriterion rss₁ df₁ n ≤ normalizedBicCriterion rss₂ df₂ n := by
  rw [bicCriterion_eq_mul_normalizedBicCriterion hn.ne',
    bicCriterion_eq_mul_normalizedBicCriterion hn.ne']
  exact mul_le_mul_iff_right₀ hn

/-- Equivalence of model comparison under `bicCriterion` and
$\log(\mathrm{rss}) + \mathrm{df}\cdot\log n / n$ for $\mathrm{rss}_1, \mathrm{rss}_2, n > 0$. -/
theorem bicCriterion_le_iff_log_rss {rss₁ rss₂ df₁ df₂ n : ℝ}
    (h₁ : 0 < rss₁) (h₂ : 0 < rss₂) (hn : 0 < n) :
    bicCriterion rss₁ df₁ n ≤ bicCriterion rss₂ df₂ n ↔
      Real.log rss₁ + df₁ * Real.log n / n ≤ Real.log rss₂ + df₂ * Real.log n / n := by
  rw [bicCriterion_le_iff_normalized hn, normalizedBicCriterion_eq_log_rss_sub h₁ hn,
    normalizedBicCriterion_eq_log_rss_sub h₂ hn]
  exact sub_le_sub_iff_right _

/-- Strict monotonicity of `Real.bicCriterion` in $\mathrm{rss} > 0$ for $n > 0$. -/
theorem bicCriterion_strictMono_rss {rss₁ rss₂ df n : ℝ} (hn : 0 < n) (h₁ : 0 < rss₁)
    (hlt : rss₁ < rss₂) : bicCriterion rss₁ df n < bicCriterion rss₂ df n := by
  rw [bicCriterion_def, bicCriterion_def]
  have hlog := Real.log_lt_log (div_pos h₁ hn) (div_lt_div_of_pos_right hlt hn)
  linarith [mul_lt_mul_of_pos_left hlog hn]

/-- Monotonicity of `Real.bicCriterion` in $\mathrm{rss} > 0$ for $n > 0$. -/
theorem bicCriterion_mono_rss {rss₁ rss₂ df n : ℝ} (hn : 0 < n) (h₁ : 0 < rss₁)
    (hle : rss₁ ≤ rss₂) : bicCriterion rss₁ df n ≤ bicCriterion rss₂ df n :=
  (eq_or_lt_of_le hle).elim (fun h ↦ h ▸ le_rfl) fun h ↦ (bicCriterion_strictMono_rss hn h₁ h).le

/-- Strict monotonicity of `Real.bicCriterion` in degrees of freedom when $n > 1$. -/
theorem bicCriterion_strictMono_df {rss df₁ df₂ n : ℝ} (hn : 1 < n) (hlt : df₁ < df₂) :
    bicCriterion rss df₁ n < bicCriterion rss df₂ n := by
  rw [bicCriterion_def, bicCriterion_def]; linarith [mul_lt_mul_of_pos_right hlt (Real.log_pos hn)]

/-- Monotonicity of `Real.bicCriterion` in degrees of freedom when $n \ge 1$. -/
theorem bicCriterion_mono_df {rss df₁ df₂ n : ℝ} (hn : 1 ≤ n) (hle : df₁ ≤ df₂) :
    bicCriterion rss df₁ n ≤ bicCriterion rss df₂ n := by
  rw [bicCriterion_def, bicCriterion_def]
  linarith [mul_le_mul_of_nonneg_right hle (Real.log_nonneg hn)]

/-- Exact logarithmic parsimony threshold for $\mathrm{rss}_1, \mathrm{rss}_2, n > 0$. -/
theorem bicCriterion_lt_iff_log_ratio {rss₁ rss₂ df₁ df₂ n : ℝ}
    (h₁ : 0 < rss₁) (h₂ : 0 < rss₂) (hn : 0 < n) :
    bicCriterion rss₁ df₁ n < bicCriterion rss₂ df₂ n ↔
      Real.log (rss₁ / rss₂) < (df₂ - df₁) * Real.log n / n := by
  rw [← sub_lt_zero, bicCriterion_sub_bicCriterion h₁ h₂ hn, lt_div_iff₀ hn]
  constructor <;> intro h <;> linarith

/-- Exact multiplicative parsimony threshold for $\mathrm{rss}_1, \mathrm{rss}_2, n > 0$. -/
theorem bicCriterion_lt_iff_mul_exp {rss₁ rss₂ df₁ df₂ n : ℝ}
    (h₁ : 0 < rss₁) (h₂ : 0 < rss₂) (hn : 0 < n) :
    bicCriterion rss₁ df₁ n < bicCriterion rss₂ df₂ n ↔
      rss₁ < rss₂ * Real.exp ((df₂ - df₁) * Real.log n / n) := by
  rw [bicCriterion_lt_iff_log_ratio h₁ h₂ hn,
    Real.log_lt_iff_lt_exp (div_pos h₁ h₂), div_lt_iff₀ h₂, mul_comm]

/-- Sharpness of $n > 1$: at $n = 1$, $\log 1 = 0$, so BIC is independent of $\mathrm{df}$. -/
@[simp, grind =] lemma bicCriterion_one_eq_log (rss df : ℝ) :
    bicCriterion rss df 1 = Real.log rss := by simp [bicCriterion_def]

/-- Concrete parsimony separation witness for BIC: a sparser model ($\mathrm{df}_1 = 1 < 2 =
\mathrm{df}_2$) with strictly larger RSS ($\mathrm{rss}_1 = e^{e^{-2}} > 1 = \mathrm{rss}_2$)
still attains strictly lower BIC at $n = e^2 > 1$. -/
theorem exists_bicCriterion_parsimony_separation :
    ∃ rss₁ rss₂ df₁ df₂ n : ℝ,
      1 < n ∧ 0 < rss₂ ∧ rss₂ < rss₁ ∧ df₁ < df₂ ∧
      bicCriterion rss₁ df₁ n < bicCriterion rss₂ df₂ n := by
  set n : ℝ := Real.exp 2; have hn_gt : 1 < n := by simp [n]
  have hn_pos : 0 < n := lt_trans zero_lt_one hn_gt
  set rss₁ : ℝ := Real.exp (1 / n)
  have hrss₁_gt : 1 < rss₁ := Real.one_lt_exp_iff.mpr (div_pos zero_lt_one hn_pos)
  refine ⟨rss₁, 1, 1, 2, n, hn_gt, zero_lt_one, hrss₁_gt, by norm_num, ?_⟩
  rw [bicCriterion_lt_iff_log_ratio (lt_trans zero_lt_one hrss₁_gt) zero_lt_one hn_pos]
  simp only [div_one, rss₁, Real.log_exp, n]
  exact div_lt_div_of_pos_right (by norm_num) (Real.exp_pos 2)

end Real
