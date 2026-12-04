module

public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Method of Moving Asymptotes and Separable Rational Surrogates

This module develops the mathematical foundations of Svanberg's Method of Moving Asymptotes (MMA)
and Globally Convergent MMA (GCMMA) rational convex separable approximations on coordinate spaces
`ι → ℝ`:

1. **One-dimensional MMA coefficients and centered rational term**:
   `PaperLib.Optimization.mmaPosCoeff`, `PaperLib.Optimization.mmaNegCoeff`, and
   `PaperLib.Optimization.mmaCoordTerm`, together with nonnegativity, mutual orthogonality, exact
   second-order rational residual identities, supporting-hyperplane lower bounds and equality
   characterization, derivatives and exact first-order tangency at the expansion point, convexity
   and strict convexity on `Set.Ioo L U`, and asymptote-tightening monotonicity.
2. **Multivariate separable MMA approximations**:
   `PaperLib.Optimization.mmaResidual`, `PaperLib.Optimization.mmaApprox`, and
   `PaperLib.Optimization.asymptoteOpenBox`, with centered-sum decomposition, Fréchet
   differentiability at interior points and exact first-order tangency at `z₀`,
   supporting-hyperplane lower bounds, unconditional convexity and continuity on
   `asymptoteOpenBox L U`, strict convexity under nonzero coordinate derivatives, and
   asymptote-tightening monotonicity.
3. **Move-limit boxes and MMA subproblem well-posedness**:
   `PaperLib.Optimization.moveLimitBox` and `PaperLib.Optimization.mmaFeasibleSet`, compactness,
   convexity, and interior box containment, global attainment
   (`PaperLib.Optimization.exists_isMinOn_mmaSubproblem`,
   `PaperLib.Optimization.exists_isMinOn_mmaSubproblem_of_mem`), and strict-convexity uniqueness
   (`PaperLib.Optimization.eq_of_isMinOn_mmaSubproblem`).
4. **Private non-vacuity and sharpness witnesses on `Fin 2`**:
   concrete mixed-sign strict asymptote-tightening non-vacuity witness and single-zero-derivative
   non-uniqueness sharpness witness.

## Main declarations

All public declarations below live in `namespace PaperLib.Optimization`:

- `mmaPosCoeff`, `mmaPosCoeff_def`, `mmaNegCoeff`, `mmaNegCoeff_def`, `mmaPosCoeff_nonneg`,
  `mmaNegCoeff_nonneg`, `mmaPosCoeff_mul_mmaNegCoeff_eq_zero`, `mmaPosCoeff_of_pos`,
  `mmaPosCoeff_of_nonpos`, `mmaNegCoeff_of_neg`, `mmaNegCoeff_of_nonneg`, `mmaPosCoeff_zero`,
  `mmaNegCoeff_zero`, `mmaPosCoeff_eq_max`, `mmaNegCoeff_eq_max`.
- `mmaCoordTerm`, `mmaCoordTerm_def`, `mmaCoordTerm_self`, `mmaCoordTerm_zero`,
  `mmaCoordTerm_sub_linear_of_nonneg`, `mmaCoordTerm_sub_linear_of_nonpos`,
  `mmaCoordTerm_eq_linear_add_residual`, `linear_le_mmaCoordTerm`, `mmaCoordTerm_eq_linear_iff`,
  `hasDerivAt_mmaCoordTerm`, `hasDerivAt_mmaCoordTerm_self`, `continuousOn_mmaCoordTerm`,
  `convexOn_mmaCoordTerm`, `strictConvexOn_mmaCoordTerm`, `mmaCoordTerm_mono_asymptotes`.
- `mmaResidual`, `mmaResidual_def`, `mmaApprox`, `mmaApprox_def`,
  `mmaApprox_eq_add_sum_mmaCoordTerm`, `mmaApprox_self`, `asymptoteOpenBox`,
  `asymptoteOpenBox_def`, `mem_asymptoteOpenBox_iff`, `convex_asymptoteOpenBox`,
  `hasFDerivAt_mmaApprox`, `hasFDerivAt_mmaApprox_self`, `continuousOn_mmaApprox`,
  `mmaApprox_ge_linear`, `convexOn_mmaApprox`, `strictConvexOn_mmaApprox`,
  `mmaApprox_mono_asymptotes`.
- `moveLimitBox`, `moveLimitBox_def`, `mem_moveLimitBox_iff`, `moveLimitBox_eq_Icc`,
  `self_mem_moveLimitBox`, `moveLimitBox_subset_Icc`, `isCompact_moveLimitBox`,
  `convex_moveLimitBox`, `moveLimitBox_subset_asymptoteOpenBox`, `mmaFeasibleSet`,
  `mmaFeasibleSet_def`, `mem_mmaFeasibleSet_iff`, `mmaFeasibleSet_subset`,
  `self_mem_mmaFeasibleSet`, `convex_mmaFeasibleSet`, `isCompact_mmaFeasibleSet`,
  `exists_isMinOn_mmaSubproblem`, `exists_isMinOn_mmaSubproblem_of_mem`,
  `eq_of_isMinOn_mmaSubproblem`.
-/

public section

namespace PaperLib.Optimization

/-! ### 1. One-dimensional MMA coefficients and centered rational term -/

section CoordTerm

/-- Positive-slope MMA coefficient $(U - z_0)^2 \max(d, 0)$ for the upper asymptote $U$. -/
noncomputable def mmaPosCoeff (U z₀ df : ℝ) : ℝ :=
  if 0 < df then (U - z₀) ^ 2 * df else 0

/-- Negative-slope MMA coefficient $(z_0 - L)^2 \max(-d, 0)$ for the lower asymptote $L$. -/
noncomputable def mmaNegCoeff (L z₀ df : ℝ) : ℝ :=
  if df < 0 then -(z₀ - L) ^ 2 * df else 0

/-- Definitional equality for `PaperLib.Optimization.mmaPosCoeff`. -/
lemma mmaPosCoeff_def (U z₀ df : ℝ) :
    mmaPosCoeff U z₀ df = if 0 < df then (U - z₀) ^ 2 * df else 0 := by rfl

/-- Definitional equality for `PaperLib.Optimization.mmaNegCoeff`. -/
lemma mmaNegCoeff_def (L z₀ df : ℝ) :
    mmaNegCoeff L z₀ df = if df < 0 then -(z₀ - L) ^ 2 * df else 0 := by rfl

/-- Evaluating `mmaPosCoeff` at zero derivative gives $0$. -/
@[simp, grind =] lemma mmaPosCoeff_zero (U z₀ : ℝ) : mmaPosCoeff U z₀ 0 = 0 := by
  rw [mmaPosCoeff_def, ite_eq_right (lt_irrefl 0)]

/-- Evaluating `mmaNegCoeff` at zero derivative gives $0$. -/
@[simp, grind =] lemma mmaNegCoeff_zero (L z₀ : ℝ) : mmaNegCoeff L z₀ 0 = 0 := by
  rw [mmaNegCoeff_def, ite_eq_right (lt_irrefl 0)]

/-- Closed form of `mmaPosCoeff` when $0 < d$. -/
lemma mmaPosCoeff_of_pos {U z₀ df : ℝ} (hdf : 0 < df) :
    mmaPosCoeff U z₀ df = (U - z₀) ^ 2 * df := by
  rw [mmaPosCoeff_def, ite_eq_left hdf]

/-- Vanishing of `mmaPosCoeff` when $d \le 0$. -/
lemma mmaPosCoeff_of_nonpos {U z₀ df : ℝ} (hdf : df ≤ 0) :
    mmaPosCoeff U z₀ df = 0 := by
  rw [mmaPosCoeff_def, ite_eq_right (not_lt.mpr hdf)]

/-- Closed form of `mmaNegCoeff` when $d < 0$. -/
lemma mmaNegCoeff_of_neg {L z₀ df : ℝ} (hdf : df < 0) :
    mmaNegCoeff L z₀ df = -(z₀ - L) ^ 2 * df := by
  rw [mmaNegCoeff_def, ite_eq_left hdf]

/-- Vanishing of `mmaNegCoeff` when $0 \le d$. -/
lemma mmaNegCoeff_of_nonneg {L z₀ df : ℝ} (hdf : 0 ≤ df) :
    mmaNegCoeff L z₀ df = 0 := by
  rw [mmaNegCoeff_def, ite_eq_right (not_lt.mpr hdf)]

/-- `mmaPosCoeff` is always nonnegative. -/
lemma mmaPosCoeff_nonneg (U z₀ df : ℝ) : 0 ≤ mmaPosCoeff U z₀ df := by
  rw [mmaPosCoeff_def]
  split_ifs with h
  · positivity
  · exact le_rfl

/-- `mmaNegCoeff` is always nonnegative. -/
lemma mmaNegCoeff_nonneg (L z₀ df : ℝ) : 0 ≤ mmaNegCoeff L z₀ df := by
  rw [mmaNegCoeff_def]
  split_ifs with h
  · have : 0 < -df := neg_pos.mpr h
    have heq : -(z₀ - L) ^ 2 * df = (z₀ - L) ^ 2 * (-df) := by ring
    rw [heq]
    positivity
  · exact le_rfl

/-- Mutual complementarity of `mmaPosCoeff` and `mmaNegCoeff`: their product is always $0$. -/
@[simp, grind =] lemma mmaPosCoeff_mul_mmaNegCoeff_eq_zero (L U z₀ df : ℝ) :
    mmaPosCoeff U z₀ df * mmaNegCoeff L z₀ df = 0 := by
  rcases le_or_gt df 0 with h | h
  · rw [mmaPosCoeff_of_nonpos h, zero_mul]
  · rw [mmaNegCoeff_of_nonneg h.le, mul_zero]

/-- Expression of `mmaPosCoeff` via $\max(d, 0)$. -/
lemma mmaPosCoeff_eq_max (U z₀ df : ℝ) :
    mmaPosCoeff U z₀ df = (U - z₀) ^ 2 * max df 0 := by
  rcases lt_or_ge 0 df with h | h
  · rw [mmaPosCoeff_of_pos h, max_eq_left h.le]
  · rw [mmaPosCoeff_of_nonpos h, max_eq_right h, mul_zero]

/-- Expression of `mmaNegCoeff` via $\max(-d, 0)$. -/
lemma mmaNegCoeff_eq_max (L z₀ df : ℝ) :
    mmaNegCoeff L z₀ df = (z₀ - L) ^ 2 * max (-df) 0 := by
  rcases lt_or_ge df 0 with h | h
  · rw [mmaNegCoeff_of_neg h, max_eq_left (neg_nonneg.mpr h.le)]; ring
  · rw [mmaNegCoeff_of_nonneg h, max_eq_right (neg_nonpos.mpr h), mul_zero]

/-- Centered one-dimensional MMA rational surrogate term at expansion point $z_0$ with
asymptotes $(L, U)$ and derivative $d$:
$\bigl(\frac{p^+}{U - z} + \frac{p^-}{z - L}\bigr) -
\bigl(\frac{p^+}{U - z_0} + \frac{p^-}{z_0 - L}\bigr)$. -/
noncomputable def mmaCoordTerm (L U z₀ df z : ℝ) : ℝ :=
  (mmaPosCoeff U z₀ df / (U - z) + mmaNegCoeff L z₀ df / (z - L)) -
    (mmaPosCoeff U z₀ df / (U - z₀) + mmaNegCoeff L z₀ df / (z₀ - L))

/-- Definitional equality for `PaperLib.Optimization.mmaCoordTerm`. -/
lemma mmaCoordTerm_def (L U z₀ df z : ℝ) :
    mmaCoordTerm L U z₀ df z =
      (mmaPosCoeff U z₀ df / (U - z) + mmaNegCoeff L z₀ df / (z - L)) -
        (mmaPosCoeff U z₀ df / (U - z₀) + mmaNegCoeff L z₀ df / (z₀ - L)) := by rfl

/-- `mmaCoordTerm` vanishes at the expansion point $z = z_0$. -/
@[simp, grind =] theorem mmaCoordTerm_self (L U z₀ df : ℝ) :
    mmaCoordTerm L U z₀ df z₀ = 0 := by
  rw [mmaCoordTerm_def, sub_self]

/-- `mmaCoordTerm` vanishes identically when the derivative parameter is $0$. -/
@[simp, grind =] theorem mmaCoordTerm_zero (L U z₀ z : ℝ) :
    mmaCoordTerm L U z₀ 0 z = 0 := by
  rw [mmaCoordTerm_def, mmaPosCoeff_zero, mmaNegCoeff_zero]
  simp

/-- Exact second-order rational residual identity for `mmaCoordTerm` when $0 \le d$:
$\phi_{L, U, z_0, d}(z) - d(z - z_0) = d(z - z_0)^2 / (U - z)$ for $z_0 < U$ and $z < U$. -/
theorem mmaCoordTerm_sub_linear_of_nonneg {L U z₀ df z : ℝ}
    (hU : z₀ < U) (hz : z < U) (hdf : 0 ≤ df) :
    mmaCoordTerm L U z₀ df z - df * (z - z₀) = df * (z - z₀) ^ 2 / (U - z) := by
  have hU' : U - z₀ ≠ 0 := sub_ne_zero.mpr hU.ne'
  have hz' : U - z ≠ 0 := sub_ne_zero.mpr hz.ne'
  rw [mmaCoordTerm_def, mmaNegCoeff_of_nonneg hdf, zero_div, zero_div, add_zero, add_zero,
    mmaPosCoeff_eq_max, max_eq_left hdf]
  field_simp [hU', hz']
  ring

/-- Exact second-order rational residual identity for `mmaCoordTerm` when $d \le 0$:
$\phi_{L, U, z_0, d}(z) - d(z - z_0) = (-d)(z - z_0)^2 / (z - L)$ for $L < z_0$ and $L < z$. -/
theorem mmaCoordTerm_sub_linear_of_nonpos {L U z₀ df z : ℝ}
    (hL : L < z₀) (hz : L < z) (hdf : df ≤ 0) :
    mmaCoordTerm L U z₀ df z - df * (z - z₀) = (-df) * (z - z₀) ^ 2 / (z - L) := by
  have hL' : z₀ - L ≠ 0 := sub_ne_zero.mpr hL.ne'
  have hz' : z - L ≠ 0 := sub_ne_zero.mpr hz.ne'
  rw [mmaCoordTerm_def, mmaPosCoeff_of_nonpos hdf, zero_div, zero_div, zero_add, zero_add,
    mmaNegCoeff_eq_max, max_eq_left (neg_nonneg.mpr hdf)]
  field_simp [hL', hz']
  ring

/-- Unified exact residual identity for `mmaCoordTerm` on $(L, U)$ when $L < z_0 < U$:
$\phi(z) = d(z - z_0) + \max(d, 0)\frac{(z - z_0)^2}{U - z} +
\max(-d, 0)\frac{(z - z_0)^2}{z - L}$. -/
theorem mmaCoordTerm_eq_linear_add_residual {L U z₀ df z : ℝ}
    (hL : L < z₀) (hU : z₀ < U) (hz : z ∈ Set.Ioo L U) :
    mmaCoordTerm L U z₀ df z =
      df * (z - z₀) + max df 0 * (z - z₀) ^ 2 / (U - z) +
        max (-df) 0 * (z - z₀) ^ 2 / (z - L) := by
  rcases le_total 0 df with hdf | hdf
  · have hres := mmaCoordTerm_sub_linear_of_nonneg (L := L) hU hz.2 hdf
    rw [max_eq_left hdf, max_eq_right (neg_nonpos.mpr hdf), zero_mul, zero_div, add_zero]
    linarith
  · have hres := mmaCoordTerm_sub_linear_of_nonpos (U := U) hL hz.1 hdf
    rw [max_eq_right hdf, max_eq_left (neg_nonneg.mpr hdf), zero_mul, zero_div, add_zero]
    linarith

/-- Supporting-hyperplane lower bound for `mmaCoordTerm` on $(L, U)$ when $L < z_0 < U$:
$d(z - z_0) \le \phi_{L, U, z_0, d}(z)$. -/
theorem linear_le_mmaCoordTerm {L U z₀ df z : ℝ}
    (hL : L < z₀) (hU : z₀ < U) (hz : z ∈ Set.Ioo L U) :
    df * (z - z₀) ≤ mmaCoordTerm L U z₀ df z := by
  rw [mmaCoordTerm_eq_linear_add_residual hL hU hz]
  have h1 : 0 ≤ max df 0 * (z - z₀) ^ 2 / (U - z) :=
    div_nonneg (mul_nonneg (le_max_right df 0) (sq_nonneg _)) (sub_nonneg.mpr hz.2.le)
  have h2 : 0 ≤ max (-df) 0 * (z - z₀) ^ 2 / (z - L) :=
    div_nonneg (mul_nonneg (le_max_right (-df) 0) (sq_nonneg _)) (sub_nonneg.mpr hz.1.le)
  linarith

/-- Equality characterization in the supporting-hyperplane bound on $(L, U)$ when $L < z_0 < U$:
$\phi_{L, U, z_0, d}(z) = d(z - z_0)$ if and only if $d = 0$ or $z = z_0$. -/
theorem mmaCoordTerm_eq_linear_iff {L U z₀ df z : ℝ}
    (hL : L < z₀) (hU : z₀ < U) (hz : z ∈ Set.Ioo L U) :
    mmaCoordTerm L U z₀ df z = df * (z - z₀) ↔ df = 0 ∨ z = z₀ := by
  rw [mmaCoordTerm_eq_linear_add_residual hL hU hz]
  have hUpos : 0 < U - z := sub_pos.mpr hz.2
  have hLpos : 0 < z - L := sub_pos.mpr hz.1
  have h1 : 0 ≤ max df 0 * (z - z₀) ^ 2 / (U - z) := by positivity
  have h2 : 0 ≤ max (-df) 0 * (z - z₀) ^ 2 / (z - L) := by positivity
  constructor
  · intro heq
    have hsum : max df 0 * (z - z₀) ^ 2 / (U - z) +
        max (-df) 0 * (z - z₀) ^ 2 / (z - L) = 0 := by linarith
    have hz1 : max df 0 * (z - z₀) ^ 2 / (U - z) = 0 := by linarith
    have hz2 : max (-df) 0 * (z - z₀) ^ 2 / (z - L) = 0 := by linarith
    by_cases hzz : z = z₀
    · exact Or.inr hzz
    · have hsq : (z - z₀) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hzz)
      have hm1 : max df 0 = 0 :=
        ((mul_eq_zero.mp ((div_eq_zero_iff.mp hz1).resolve_right hUpos.ne')).resolve_right hsq)
      have hm2 : max (-df) 0 = 0 :=
        ((mul_eq_zero.mp ((div_eq_zero_iff.mp hz2).resolve_right hLpos.ne')).resolve_right hsq)
      exact Or.inl (le_antisymm (le_trans (le_max_left df 0) hm1.le)
        (neg_nonpos.mp (le_trans (le_max_left (-df) 0) hm2.le)))
  · rintro (rfl | rfl)
    · simp
    · simp

/-- Derivative of `mmaCoordTerm L U z₀ df` at any point $z \in (L, U)$. -/
theorem hasDerivAt_mmaCoordTerm {L U z₀ df z : ℝ} (hz : z ∈ Set.Ioo L U) :
    HasDerivAt (mmaCoordTerm L U z₀ df)
      (mmaPosCoeff U z₀ df / (U - z) ^ 2 - mmaNegCoeff L z₀ df / (z - L) ^ 2) z := by
  have hU : U - z ≠ 0 := sub_ne_zero.mpr hz.2.ne'
  have hL : z - L ≠ 0 := sub_ne_zero.mpr hz.1.ne'
  have hd1 : HasDerivAt (fun t ↦ mmaPosCoeff U z₀ df / (U - t))
      (mmaPosCoeff U z₀ df / (U - z) ^ 2) z := by
    have hsub : HasDerivAt (fun t ↦ U - t) (-1) z := (hasDerivAt_id z).const_sub U
    have hinv : HasDerivAt (fun t ↦ (U - t)⁻¹) (1 / (U - z) ^ 2) z := by
      simpa only [neg_neg] using hsub.fun_inv hU
    simpa only [div_eq_mul_inv, one_mul] using
      HasDerivAt.const_mul (mmaPosCoeff U z₀ df) hinv
  have hd2 : HasDerivAt (fun t ↦ mmaNegCoeff L z₀ df / (t - L))
      (-mmaNegCoeff L z₀ df / (z - L) ^ 2) z := by
    have hsub : HasDerivAt (fun t ↦ t - L) 1 z := (hasDerivAt_id z).sub_const L
    have hinv : HasDerivAt (fun t ↦ (t - L)⁻¹) (-1 / (z - L) ^ 2) z := by
      simpa only [neg_div] using hsub.fun_inv hL
    simpa only [div_eq_mul_inv, mul_neg, neg_mul, one_mul] using
      HasDerivAt.const_mul (mmaNegCoeff L z₀ df) hinv
  have hc := hasDerivAt_const z
    (mmaPosCoeff U z₀ df / (U - z₀) + mmaNegCoeff L z₀ df / (z₀ - L))
  convert (hd1.fun_add hd2).fun_sub hc using 1
  · ext t; exact (mmaCoordTerm_def L U z₀ df t).symm
  · ring

/-- Exact first-order tangency of `mmaCoordTerm L U z₀ df` at $z_0$ when $L < z_0 < U$. -/
theorem hasDerivAt_mmaCoordTerm_self {L U z₀ df : ℝ} (hL : L < z₀) (hU : z₀ < U) :
    HasDerivAt (mmaCoordTerm L U z₀ df) df z₀ := by
  have hd := hasDerivAt_mmaCoordTerm (L := L) (U := U) (z₀ := z₀) (df := df) ⟨hL, hU⟩
  have hU' : U - z₀ ≠ 0 := sub_ne_zero.mpr hU.ne'
  have hL' : z₀ - L ≠ 0 := sub_ne_zero.mpr hL.ne'
  convert hd using 1
  rw [mmaPosCoeff_eq_max, mmaNegCoeff_eq_max]
  field_simp [hU', hL']
  rcases le_total 0 df with h | h
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
  · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_sub, neg_neg]

/-- `mmaCoordTerm L U z₀ df` is continuous on $(L, U)$. -/
theorem continuousOn_mmaCoordTerm (L U z₀ df : ℝ) :
    ContinuousOn (mmaCoordTerm L U z₀ df) (Set.Ioo L U) :=
  fun _ hz ↦ (hasDerivAt_mmaCoordTerm hz).continuousAt.continuousWithinAt

private lemma inv_convex_combo_sub_inv {a b s t : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1) :
    s / a + t / b - 1 / (s * a + t * b) =
      s * t * (a - b) ^ 2 / (a * b * (s * a + t * b)) := by
  have hpos : 0 < s * a + t * b := by
    rcases lt_or_eq_of_le hs with hs_pos | rfl
    · positivity
    · rw [zero_add] at hst; subst hst; positivity
  field_simp [ha.ne', hb.ne', hpos.ne']
  rw [show s = 1 - t by linarith]
  ring

private lemma strictConvexOn_sub_inv_right (L U : ℝ) :
    StrictConvexOn ℝ (Set.Ioo L U) (fun z ↦ 1 / (U - z)) := by
  refine ⟨convex_Ioo L U, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  have hax : 0 < U - x := sub_pos.mpr hx.2
  have hby : 0 < U - y := sub_pos.mpr hy.2
  have hcomb : U - (a • x + b • y) = a * (U - x) + b * (U - y) := by
    simp only [smul_eq_mul]
    calc U - (a * x + b * y) = (a + b) * U - (a * x + b * y) := by rw [hab, one_mul]
      _ = a * (U - x) + b * (U - y) := by ring
  have hdiff_ne : (U - x) - (U - y) ≠ 0 := by
    intro h
    apply hxy
    linarith
  have hid := inv_convex_combo_sub_inv hax hby ha.le hb.le hab
  have hpos_diff : 0 < a * b * ((U - x) - (U - y)) ^ 2 /
      ((U - x) * (U - y) * (a * (U - x) + b * (U - y))) := by
    have hcomb_pos : 0 < a * (U - x) + b * (U - y) := by positivity
    have hsq : 0 < ((U - x) - (U - y)) ^ 2 := sq_pos_of_ne_zero hdiff_ne
    positivity
  have hlt : 1 / (U - (a • x + b • y)) < a / (U - x) + b / (U - y) := by
    rw [hcomb]
    linarith
  simpa only [smul_eq_mul, mul_one_div] using hlt

private lemma strictConvexOn_inv_sub_left (L U : ℝ) :
    StrictConvexOn ℝ (Set.Ioo L U) (fun z ↦ 1 / (z - L)) := by
  refine ⟨convex_Ioo L U, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  have hax : 0 < x - L := sub_pos.mpr hx.1
  have hby : 0 < y - L := sub_pos.mpr hy.1
  have hcomb : (a • x + b • y) - L = a * (x - L) + b * (y - L) := by
    simp only [smul_eq_mul]
    calc (a * x + b * y) - L = (a * x + b * y) - (a + b) * L := by rw [hab, one_mul]
      _ = a * (x - L) + b * (y - L) := by ring
  have hdiff_ne : (x - L) - (y - L) ≠ 0 := by
    intro h
    apply hxy
    linarith
  have hid := inv_convex_combo_sub_inv hax hby ha.le hb.le hab
  have hpos_diff : 0 < a * b * ((x - L) - (y - L)) ^ 2 /
      ((x - L) * (y - L) * (a * (x - L) + b * (y - L))) := by
    have hcomb_pos : 0 < a * (x - L) + b * (y - L) := by positivity
    have hsq : 0 < ((x - L) - (y - L)) ^ 2 := sq_pos_of_ne_zero hdiff_ne
    positivity
  have hlt : 1 / ((a • x + b • y) - L) < a / (x - L) + b / (y - L) := by
    rw [hcomb]
    linarith
  simpa only [smul_eq_mul, mul_one_div] using hlt

private lemma strictConvexOn_smul_of_pos {s : Set ℝ} {f : ℝ → ℝ} {c : ℝ}
    (hc : 0 < c) (hf : StrictConvexOn ℝ s f) :
    StrictConvexOn ℝ s (fun z ↦ c * f z) :=
  ⟨hf.1, fun x hx y hy hxy a b ha hb hab ↦ by
    have hlt := mul_lt_mul_of_pos_left (hf.2 hx hy hxy ha hb hab) hc
    simpa only [smul_eq_mul, mul_add, mul_left_comm] using hlt⟩

/-- `mmaCoordTerm L U z₀ df` is convex on $(L, U)$ for all parameters
$L, U, z_0, d \in \mathbb{R}$. -/
theorem convexOn_mmaCoordTerm (L U z₀ df : ℝ) :
    ConvexOn ℝ (Set.Ioo L U) (mmaCoordTerm L U z₀ df) := by
  have h1 : ConvexOn ℝ (Set.Ioo L U) (fun z ↦ mmaPosCoeff U z₀ df / (U - z)) := by
    simpa only [smul_eq_mul, mul_one_div] using
      (strictConvexOn_sub_inv_right L U).convexOn.smul (mmaPosCoeff_nonneg U z₀ df)
  have h2 : ConvexOn ℝ (Set.Ioo L U) (fun z ↦ mmaNegCoeff L z₀ df / (z - L)) := by
    simpa only [smul_eq_mul, mul_one_div] using
      (strictConvexOn_inv_sub_left L U).convexOn.smul (mmaNegCoeff_nonneg L z₀ df)
  have hsum := (h1.add h2).add_const
    (-(mmaPosCoeff U z₀ df / (U - z₀) + mmaNegCoeff L z₀ df / (z₀ - L)))
  refine hsum.congr fun z _ ↦ ?_
  simp [mmaCoordTerm_def, sub_eq_add_neg]

/-- `mmaCoordTerm L U z₀ df` is strictly convex on $(L, U)$ whenever $L < z_0 < U$ and
$d \ne 0$. -/
theorem strictConvexOn_mmaCoordTerm {L U z₀ df : ℝ}
    (hL : L < z₀) (hU : z₀ < U) (hdf : df ≠ 0) :
    StrictConvexOn ℝ (Set.Ioo L U) (mmaCoordTerm L U z₀ df) := by
  have hstrict : StrictConvexOn ℝ (Set.Ioo L U)
      (fun z ↦ mmaPosCoeff U z₀ df / (U - z) + mmaNegCoeff L z₀ df / (z - L)) := by
    rcases hdf.lt_or_gt with hneg | hpos
    · have hc1 : ConvexOn ℝ (Set.Ioo L U) (fun z ↦ mmaPosCoeff U z₀ df / (U - z)) := by
        simpa only [smul_eq_mul, mul_one_div] using
          (strictConvexOn_sub_inv_right L U).convexOn.smul (mmaPosCoeff_nonneg U z₀ df)
      have hc2_pos : 0 < mmaNegCoeff L z₀ df := by
        rw [mmaNegCoeff_of_neg hneg]
        have h1 : 0 < (z₀ - L) ^ 2 := sq_pos_of_pos (sub_pos.mpr hL)
        have h2 : 0 < -df := neg_pos.mpr hneg
        nlinarith
      have hc2 : StrictConvexOn ℝ (Set.Ioo L U) (fun z ↦ mmaNegCoeff L z₀ df / (z - L)) := by
        simpa only [mul_one_div] using
          strictConvexOn_smul_of_pos hc2_pos (strictConvexOn_inv_sub_left L U)
      exact hc1.add_strictConvexOn hc2
    · have hc1_pos : 0 < mmaPosCoeff U z₀ df := by
        rw [mmaPosCoeff_of_pos hpos]
        exact mul_pos (sq_pos_of_pos (sub_pos.mpr hU)) hpos
      have hc1 : StrictConvexOn ℝ (Set.Ioo L U) (fun z ↦ mmaPosCoeff U z₀ df / (U - z)) := by
        simpa only [mul_one_div] using
          strictConvexOn_smul_of_pos hc1_pos (strictConvexOn_sub_inv_right L U)
      have hc2 : ConvexOn ℝ (Set.Ioo L U) (fun z ↦ mmaNegCoeff L z₀ df / (z - L)) := by
        simpa only [smul_eq_mul, mul_one_div] using
          (strictConvexOn_inv_sub_left L U).convexOn.smul (mmaNegCoeff_nonneg L z₀ df)
      exact hc1.add_convexOn hc2
  have hadd := hstrict.add_const
    (-(mmaPosCoeff U z₀ df / (U - z₀) + mmaNegCoeff L z₀ df / (z₀ - L)))
  refine ⟨hadd.1, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  have hlt := hadd.2 hx hy hxy ha hb hab
  simpa only [Pi.add_apply, mmaCoordTerm_def, sub_eq_add_neg] using hlt

/-- Asymptote-tightening monotonicity (Svanberg 2002 GCMMA): if $L \le L' < z_0 < U' \le U$
and $z \in (L', U')$, then $\phi_{L, U, z_0, d}(z) \le \phi_{L', U', z_0, d}(z)$. -/
theorem mmaCoordTerm_mono_asymptotes {L L' U' U z₀ df z : ℝ}
    (hL : L ≤ L') (hL' : L' < z₀) (hU' : z₀ < U') (hU : U' ≤ U) (hz : z ∈ Set.Ioo L' U') :
    mmaCoordTerm L U z₀ df z ≤ mmaCoordTerm L' U' z₀ df z := by
  rw [mmaCoordTerm_eq_linear_add_residual (lt_of_le_of_lt hL hL') (lt_of_lt_of_le hU' hU)
    ⟨lt_of_le_of_lt hL hz.1, lt_of_lt_of_le hz.2 hU⟩]
  rw [mmaCoordTerm_eq_linear_add_residual hL' hU' hz]
  have hU_inv : (U - z)⁻¹ ≤ (U' - z)⁻¹ := by
    simpa only [one_div] using
      one_div_le_one_div_of_le (sub_pos.mpr hz.2) (sub_le_sub_right hU z)
  have hL_inv : (z - L)⁻¹ ≤ (z - L')⁻¹ := by
    simpa only [one_div] using
      one_div_le_one_div_of_le (sub_pos.mpr hz.1) (sub_le_sub_left hL z)
  have h1 : max df 0 * (z - z₀) ^ 2 / (U - z) ≤ max df 0 * (z - z₀) ^ 2 / (U' - z) := by
    simpa only [div_eq_mul_inv] using
      mul_le_mul_of_nonneg_left hU_inv (mul_nonneg (le_max_right df 0) (sq_nonneg (z - z₀)))
  have h2 : max (-df) 0 * (z - z₀) ^ 2 / (z - L) ≤
      max (-df) 0 * (z - z₀) ^ 2 / (z - L') := by
    simpa only [div_eq_mul_inv] using
      mul_le_mul_of_nonneg_left hL_inv (mul_nonneg (le_max_right (-df) 0) (sq_nonneg (z - z₀)))
  linarith

end CoordTerm

/-! ### 2. Multivariate separable MMA approximations -/

section MultivariateApprox

variable {ι : Type*}

/-- Open asymptote box $\mathcal{B}(L, U) = \{z \in \mathbb{R}^\iota : L_j < z_j < U_j\
\forall j\}$. -/
def asymptoteOpenBox (L U : ι → ℝ) : Set (ι → ℝ) :=
  {z | ∀ j, z j ∈ Set.Ioo (L j) (U j)}

/-- Definitional equality for `PaperLib.Optimization.asymptoteOpenBox`. -/
lemma asymptoteOpenBox_def (L U : ι → ℝ) :
    asymptoteOpenBox L U = {z | ∀ j, z j ∈ Set.Ioo (L j) (U j)} := by rfl

/-- Membership characterization for `PaperLib.Optimization.asymptoteOpenBox`. -/
@[grind =] lemma mem_asymptoteOpenBox_iff {L U z : ι → ℝ} :
    z ∈ asymptoteOpenBox L U ↔ ∀ j, z j ∈ Set.Ioo (L j) (U j) := Iff.rfl

/-- The open asymptote box `asymptoteOpenBox L U` is convex. -/
theorem convex_asymptoteOpenBox (L U : ι → ℝ) : Convex ℝ (asymptoteOpenBox L U) := by
  intro x hx y hy a b ha hb hab j
  exact (convex_Ioo (L j) (U j)) (hx j) (hy j) ha hb hab

variable [Fintype ι]

/-- Constant residual term $r_0(L, U, z_0, f_0, g)$ centering the multivariate MMA surrogate
at $z_0$ with value $f_0$. -/
noncomputable def mmaResidual (L U z₀ : ι → ℝ) (f₀ : ℝ) (grad : ι → ℝ) : ℝ :=
  f₀ - ∑ j, (mmaPosCoeff (U j) (z₀ j) (grad j) / (U j - z₀ j) +
    mmaNegCoeff (L j) (z₀ j) (grad j) / (z₀ j - L j))

/-- Definitional equality for `PaperLib.Optimization.mmaResidual`. -/
lemma mmaResidual_def (L U z₀ : ι → ℝ) (f₀ : ℝ) (grad : ι → ℝ) :
    mmaResidual L U z₀ f₀ grad =
      f₀ - ∑ j, (mmaPosCoeff (U j) (z₀ j) (grad j) / (U j - z₀ j) +
        mmaNegCoeff (L j) (z₀ j) (grad j) / (z₀ j - L j)) := by rfl

/-- Separable multivariate MMA rational approximation at expansion point $z_0$ with asymptotes
$(L, U)$, function value $f_0$, and gradient $g$. -/
noncomputable def mmaApprox (L U z₀ : ι → ℝ) (f₀ : ℝ) (grad : ι → ℝ) (z : ι → ℝ) : ℝ :=
  mmaResidual L U z₀ f₀ grad +
    ∑ j, (mmaPosCoeff (U j) (z₀ j) (grad j) / (U j - z j) +
      mmaNegCoeff (L j) (z₀ j) (grad j) / (z j - L j))

/-- Definitional equality for `PaperLib.Optimization.mmaApprox`. -/
lemma mmaApprox_def (L U z₀ : ι → ℝ) (f₀ : ℝ) (grad : ι → ℝ) (z : ι → ℝ) :
    mmaApprox L U z₀ f₀ grad z =
      mmaResidual L U z₀ f₀ grad +
        ∑ j, (mmaPosCoeff (U j) (z₀ j) (grad j) / (U j - z j) +
          mmaNegCoeff (L j) (z₀ j) (grad j) / (z j - L j)) := by rfl

/-- Centered coordinate-sum decomposition of `mmaApprox`. -/
theorem mmaApprox_eq_add_sum_mmaCoordTerm (L U z₀ : ι → ℝ) (f₀ : ℝ) (grad z : ι → ℝ) :
    mmaApprox L U z₀ f₀ grad z =
      f₀ + ∑ j, mmaCoordTerm (L j) (U j) (z₀ j) (grad j) (z j) := by
  rw [mmaApprox_def, mmaResidual_def]
  simp only [mmaCoordTerm_def, Finset.sum_sub_distrib]
  ring

/-- `mmaApprox` matches $f_0$ at the expansion point $z_0$. -/
@[simp, grind =] theorem mmaApprox_self (L U z₀ : ι → ℝ) (f₀ : ℝ) (grad : ι → ℝ) :
    mmaApprox L U z₀ f₀ grad z₀ = f₀ := by
  simp [mmaApprox_eq_add_sum_mmaCoordTerm]

/-- Fréchet derivative of `mmaApprox L U z₀ f₀ grad` at any interior point
$z \in \mathcal{B}(L, U)$. -/
theorem hasFDerivAt_mmaApprox {L U z₀ : ι → ℝ} {f₀ : ℝ} {grad z : ι → ℝ}
    (hz : z ∈ asymptoteOpenBox L U) :
    HasFDerivAt (mmaApprox L U z₀ f₀ grad)
      (∑ j : ι, (mmaPosCoeff (U j) (z₀ j) (grad j) / (U j - z j) ^ 2 -
        mmaNegCoeff (L j) (z₀ j) (grad j) / (z j - L j) ^ 2) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) j) z := by
  have hterm : ∀ j ∈ (Finset.univ : Finset ι),
      HasFDerivAt (fun w : ι → ℝ ↦ mmaCoordTerm (L j) (U j) (z₀ j) (grad j) (w j))
        ((mmaPosCoeff (U j) (z₀ j) (grad j) / (U j - z j) ^ 2 -
          mmaNegCoeff (L j) (z₀ j) (grad j) / (z j - L j) ^ 2) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) j) z := fun j _ ↦ by
    simpa only [Function.comp_def] using
      (hasDerivAt_mmaCoordTerm (hz j)).comp_hasFDerivAt z
        (hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : ι ↦ ℝ) j z)
  have hsum := (HasFDerivAt.sum hterm).const_add f₀
  convert hsum using 1
  ext w
  rw [mmaApprox_eq_add_sum_mmaCoordTerm]
  simp only [Finset.sum_apply]

/-- Exact first-order Fréchet tangency of `mmaApprox` at $z_0$ when $L_j < z_{0,j} < U_j$ for all
$j \in \iota$. -/
theorem hasFDerivAt_mmaApprox_self {L U z₀ : ι → ℝ} {f₀ : ℝ} {grad : ι → ℝ}
    (hLU : ∀ j, L j < z₀ j ∧ z₀ j < U j) :
    HasFDerivAt (mmaApprox L U z₀ f₀ grad)
      (∑ j : ι, grad j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) j) z₀ := by
  have hterm : ∀ j ∈ (Finset.univ : Finset ι),
      HasFDerivAt (fun w : ι → ℝ ↦ mmaCoordTerm (L j) (U j) (z₀ j) (grad j) (w j))
        (grad j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) j) z₀ :=
    fun j _ ↦ by
      simpa only [Function.comp_def] using
        (hasDerivAt_mmaCoordTerm_self (hLU j).1 (hLU j).2).comp_hasFDerivAt z₀
          (hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : ι ↦ ℝ) j z₀)
  have hsum := (HasFDerivAt.sum hterm).const_add f₀
  convert hsum using 1
  ext w
  rw [mmaApprox_eq_add_sum_mmaCoordTerm]
  simp only [Finset.sum_apply]

/-- Continuity of `mmaApprox L U z₀ f₀ grad` on the open asymptote box `asymptoteOpenBox L U`. -/
theorem continuousOn_mmaApprox (L U z₀ : ι → ℝ) (f₀ : ℝ) (grad : ι → ℝ) :
    ContinuousOn (mmaApprox L U z₀ f₀ grad) (asymptoteOpenBox L U) :=
  fun _ hz ↦ (hasFDerivAt_mmaApprox hz).continuousAt.continuousWithinAt

/-- Supporting-hyperplane lower bound for `mmaApprox` on `asymptoteOpenBox L U` when
$L_j < z_{0,j} < U_j$ for all $j \in \iota$. -/
theorem mmaApprox_ge_linear {L U z₀ : ι → ℝ} {f₀ : ℝ} {grad z : ι → ℝ}
    (hLU : ∀ j, L j < z₀ j ∧ z₀ j < U j) (hz : z ∈ asymptoteOpenBox L U) :
    f₀ + ∑ j, grad j * (z j - z₀ j) ≤ mmaApprox L U z₀ f₀ grad z := by
  rw [mmaApprox_eq_add_sum_mmaCoordTerm]
  exact add_le_add_right
    (Finset.sum_le_sum fun j _ ↦ linear_le_mmaCoordTerm (hLU j).1 (hLU j).2 (hz j)) f₀

/-- Convexity of `mmaApprox L U z₀ f₀ grad` on `asymptoteOpenBox L U`. -/
theorem convexOn_mmaApprox (L U z₀ : ι → ℝ) (f₀ : ℝ) (grad : ι → ℝ) :
    ConvexOn ℝ (asymptoteOpenBox L U) (mmaApprox L U z₀ f₀ grad) := by
  refine ⟨convex_asymptoteOpenBox L U, fun x hx y hy a b ha hb hab ↦ ?_⟩
  rw [mmaApprox_eq_add_sum_mmaCoordTerm, mmaApprox_eq_add_sum_mmaCoordTerm,
    mmaApprox_eq_add_sum_mmaCoordTerm]
  have hcoord : ∀ j, mmaCoordTerm (L j) (U j) (z₀ j) (grad j) (a * x j + b * y j) ≤
      a * mmaCoordTerm (L j) (U j) (z₀ j) (grad j) (x j) +
        b * mmaCoordTerm (L j) (U j) (z₀ j) (grad j) (y j) := fun j ↦
    (convexOn_mmaCoordTerm (L j) (U j) (z₀ j) (grad j)).2 (hx j) (hy j) ha hb hab
  have hsum : ∑ j, mmaCoordTerm (L j) (U j) (z₀ j) (grad j) ((a • x + b • y) j) ≤
      a * ∑ j, mmaCoordTerm (L j) (U j) (z₀ j) (grad j) (x j) +
        b * ∑ j, mmaCoordTerm (L j) (U j) (z₀ j) (grad j) (y j) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ ↦ by
      simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hcoord j
  have hf₀ : f₀ = a * f₀ + b * f₀ := by rw [← add_mul, hab, one_mul]
  simp only [smul_eq_mul]
  linarith

/-- Strict convexity of `mmaApprox L U z₀ f₀ grad` on `asymptoteOpenBox L U` when
$L_j < z_{0,j} < U_j$ and $g_j \ne 0$ for all $j \in \iota$. -/
theorem strictConvexOn_mmaApprox {L U z₀ : ι → ℝ} (f₀ : ℝ) {grad : ι → ℝ}
    (hLU : ∀ j, L j < z₀ j ∧ z₀ j < U j) (hgrad : ∀ j, grad j ≠ 0) :
    StrictConvexOn ℝ (asymptoteOpenBox L U) (mmaApprox L U z₀ f₀ grad) := by
  refine ⟨convex_asymptoteOpenBox L U, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hxy
  rw [mmaApprox_eq_add_sum_mmaCoordTerm, mmaApprox_eq_add_sum_mmaCoordTerm,
    mmaApprox_eq_add_sum_mmaCoordTerm]
  have hle : ∀ j ∈ (Finset.univ : Finset ι),
      mmaCoordTerm (L j) (U j) (z₀ j) (grad j) ((a • x + b • y) j) ≤
        a * mmaCoordTerm (L j) (U j) (z₀ j) (grad j) (x j) +
          b * mmaCoordTerm (L j) (U j) (z₀ j) (grad j) (y j) := fun j _ ↦ by
    simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using
      (convexOn_mmaCoordTerm (L j) (U j) (z₀ j) (grad j)).2 (hx j) (hy j) ha.le hb.le hab
  have hlt : mmaCoordTerm (L j₀) (U j₀) (z₀ j₀) (grad j₀) ((a • x + b • y) j₀) <
      a * mmaCoordTerm (L j₀) (U j₀) (z₀ j₀) (grad j₀) (x j₀) +
        b * mmaCoordTerm (L j₀) (U j₀) (z₀ j₀) (grad j₀) (y j₀) := by
    simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using
      (strictConvexOn_mmaCoordTerm (hLU j₀).1 (hLU j₀).2 (hgrad j₀)).2
        (hx j₀) (hy j₀) hj₀ ha hb hab
  have hsum : ∑ j, mmaCoordTerm (L j) (U j) (z₀ j) (grad j) ((a • x + b • y) j) <
      a * ∑ j, mmaCoordTerm (L j) (U j) (z₀ j) (grad j) (x j) +
        b * ∑ j, mmaCoordTerm (L j) (U j) (z₀ j) (grad j) (y j) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_lt_sum hle ⟨j₀, Finset.mem_univ j₀, hlt⟩
  have hf₀ : f₀ = a * f₀ + b * f₀ := by rw [← add_mul, hab, one_mul]
  simp only [smul_eq_mul]
  linarith

/-- Multivariate asymptote-tightening monotonicity (Svanberg 2002 GCMMA): tightening
$L \le L' < z_0 < U' \le U$ pointwise increases `mmaApprox` throughout
`asymptoteOpenBox L' U'`. -/
theorem mmaApprox_mono_asymptotes {L L' U' U z₀ : ι → ℝ} (f₀ : ℝ) (grad : ι → ℝ)
    {z : ι → ℝ} (hL : L ≤ L') (hL' : ∀ j, L' j < z₀ j) (hU' : ∀ j, z₀ j < U' j)
    (hU : U' ≤ U) (hz : z ∈ asymptoteOpenBox L' U') :
    mmaApprox L U z₀ f₀ grad z ≤ mmaApprox L' U' z₀ f₀ grad z := by
  rw [mmaApprox_eq_add_sum_mmaCoordTerm, mmaApprox_eq_add_sum_mmaCoordTerm]
  exact add_le_add_right
    (Finset.sum_le_sum fun j _ ↦
      mmaCoordTerm_mono_asymptotes (hL j) (hL' j) (hU' j) (hU j) (hz j)) f₀

end MultivariateApprox

/-! ### 3. Move-limit boxes and MMA subproblem attainment and uniqueness -/

section Subproblem

variable {ι : Type*}

/-- MMA move-limit box $\mathcal{M}_\tau(z^\flat, z^\sharp, z_0)$ intersecting variable bounds
$[z^\flat, z^\sharp]$ with the $\ell_\infty$ trust-region box $[z_0 - \tau, z_0 + \tau]$. -/
def moveLimitBox (zLow zHigh z₀ : ι → ℝ) (τ : ℝ) : Set (ι → ℝ) :=
  {z | ∀ j, max (zLow j) (z₀ j - τ) ≤ z j ∧ z j ≤ min (zHigh j) (z₀ j + τ)}

/-- Definitional equality for `PaperLib.Optimization.moveLimitBox`. -/
lemma moveLimitBox_def (zLow zHigh z₀ : ι → ℝ) (τ : ℝ) :
    moveLimitBox zLow zHigh z₀ τ =
      {z | ∀ j, max (zLow j) (z₀ j - τ) ≤ z j ∧ z j ≤ min (zHigh j) (z₀ j + τ)} := by rfl

/-- Membership characterization for `PaperLib.Optimization.moveLimitBox`. -/
@[grind =] lemma mem_moveLimitBox_iff {zLow zHigh z₀ : ι → ℝ} {τ : ℝ} {z : ι → ℝ} :
    z ∈ moveLimitBox zLow zHigh z₀ τ ↔
      ∀ j, max (zLow j) (z₀ j - τ) ≤ z j ∧ z j ≤ min (zHigh j) (z₀ j + τ) := Iff.rfl

/-- Characterization of `moveLimitBox` as a closed box interval `Set.Icc`. -/
theorem moveLimitBox_eq_Icc (zLow zHigh z₀ : ι → ℝ) (τ : ℝ) :
    moveLimitBox zLow zHigh z₀ τ =
      Set.Icc (fun j ↦ max (zLow j) (z₀ j - τ)) (fun j ↦ min (zHigh j) (z₀ j + τ)) := by
  ext z
  simp only [mem_moveLimitBox_iff, Set.mem_Icc, Pi.le_def, forall_and]

/-- The expansion center $z_0$ belongs to `moveLimitBox zLow zHigh z₀ τ` whenever
$z_0 \in [z^\flat, z^\sharp]$ and $0 \le \tau$. -/
theorem self_mem_moveLimitBox {zLow zHigh z₀ : ι → ℝ} {τ : ℝ}
    (hz₀ : z₀ ∈ Set.Icc zLow zHigh) (hτ : 0 ≤ τ) :
    z₀ ∈ moveLimitBox zLow zHigh z₀ τ := fun j ↦
  ⟨max_le (hz₀.1 j) (by linarith), le_min (hz₀.2 j) (by linarith)⟩

/-- `moveLimitBox zLow zHigh z₀ τ` is contained in the variable-bound box `[zLow, zHigh]`. -/
theorem moveLimitBox_subset_Icc (zLow zHigh z₀ : ι → ℝ) (τ : ℝ) :
    moveLimitBox zLow zHigh z₀ τ ⊆ Set.Icc zLow zHigh := fun _ hz ↦
  ⟨fun j ↦ le_trans (le_max_left _ _) (hz j).1,
   fun j ↦ le_trans (hz j).2 (min_le_left _ _)⟩

/-- `moveLimitBox zLow zHigh z₀ τ` is compact. -/
theorem isCompact_moveLimitBox (zLow zHigh z₀ : ι → ℝ) (τ : ℝ) :
    IsCompact (moveLimitBox zLow zHigh z₀ τ) :=
  moveLimitBox_eq_Icc zLow zHigh z₀ τ ▸ isCompact_Icc

/-- `moveLimitBox zLow zHigh z₀ τ` is convex. -/
theorem convex_moveLimitBox (zLow zHigh z₀ : ι → ℝ) (τ : ℝ) :
    Convex ℝ (moveLimitBox zLow zHigh z₀ τ) :=
  moveLimitBox_eq_Icc zLow zHigh z₀ τ ▸ convex_Icc _ _

/-- Strict separation of the move-limit bounds from the asymptotes guarantees
`moveLimitBox zLow zHigh z₀ τ ⊆ asymptoteOpenBox L U`. -/
theorem moveLimitBox_subset_asymptoteOpenBox {L U zLow zHigh z₀ : ι → ℝ} {τ : ℝ}
    (hL : ∀ j, L j < max (zLow j) (z₀ j - τ))
    (hU : ∀ j, min (zHigh j) (z₀ j + τ) < U j) :
    moveLimitBox zLow zHigh z₀ τ ⊆ asymptoteOpenBox L U := fun _ hz j ↦
  ⟨lt_of_lt_of_le (hL j) (hz j).1, lt_of_le_of_lt (hz j).2 (hU j)⟩

variable [Fintype ι]

/-- Feasible set of an inequality-constrained MMA subproblem over a base set `K`, with
constraint values `g₀` and constraint gradients `dg` expanded at `z₀` with asymptotes `(L, U)`. -/
def mmaFeasibleSet {κ : Type*} (K : Set (ι → ℝ)) (L U z₀ : ι → ℝ)
    (g₀ : κ → ℝ) (dg : κ → ι → ℝ) : Set (ι → ℝ) :=
  {z ∈ K | ∀ i, mmaApprox L U z₀ (g₀ i) (dg i) z ≤ 0}

/-- Definitional equality for `PaperLib.Optimization.mmaFeasibleSet`. -/
lemma mmaFeasibleSet_def {κ : Type*} (K : Set (ι → ℝ)) (L U z₀ : ι → ℝ)
    (g₀ : κ → ℝ) (dg : κ → ι → ℝ) :
    mmaFeasibleSet K L U z₀ g₀ dg =
      {z ∈ K | ∀ i, mmaApprox L U z₀ (g₀ i) (dg i) z ≤ 0} := by rfl

/-- Membership characterization for `PaperLib.Optimization.mmaFeasibleSet`. -/
@[grind =] lemma mem_mmaFeasibleSet_iff {κ : Type*} {K : Set (ι → ℝ)}
    {L U z₀ : ι → ℝ} {g₀ : κ → ℝ} {dg : κ → ι → ℝ} {z : ι → ℝ} :
    z ∈ mmaFeasibleSet K L U z₀ g₀ dg ↔
      z ∈ K ∧ ∀ i, mmaApprox L U z₀ (g₀ i) (dg i) z ≤ 0 := Iff.rfl

/-- `mmaFeasibleSet` is contained in the base domain `K`. -/
theorem mmaFeasibleSet_subset {κ : Type*} (K : Set (ι → ℝ)) (L U z₀ : ι → ℝ)
    (g₀ : κ → ℝ) (dg : κ → ι → ℝ) :
    mmaFeasibleSet K L U z₀ g₀ dg ⊆ K := fun _ hz ↦ hz.1

/-- If $z_0 \in K$ and all constraint values satisfy $g_{0,i} \le 0$, then
$z_0 \in \mathcal{F}_{\mathrm{MMA}}$. -/
theorem self_mem_mmaFeasibleSet {κ : Type*} {K : Set (ι → ℝ)} {L U z₀ : ι → ℝ}
    {g₀ : κ → ℝ} {dg : κ → ι → ℝ} (hz₀ : z₀ ∈ K) (hg₀ : ∀ i, g₀ i ≤ 0) :
    z₀ ∈ mmaFeasibleSet K L U z₀ g₀ dg :=
  ⟨hz₀, fun i ↦ by simpa only [mmaApprox_self] using hg₀ i⟩

/-- Convexity of `mmaFeasibleSet` when `K` is convex and contained in `asymptoteOpenBox L U`. -/
theorem convex_mmaFeasibleSet {κ : Type*} {K : Set (ι → ℝ)} {L U z₀ : ι → ℝ}
    {g₀ : κ → ℝ} {dg : κ → ι → ℝ}
    (hK : Convex ℝ K) (hK_sub : K ⊆ asymptoteOpenBox L U) :
    Convex ℝ (mmaFeasibleSet K L U z₀ g₀ dg) := by
  have heq : mmaFeasibleSet K L U z₀ g₀ dg =
      K ∩ ⋂ i, {z ∈ asymptoteOpenBox L U | mmaApprox L U z₀ (g₀ i) (dg i) z ≤ 0} := by
    ext z
    simp only [mem_mmaFeasibleSet_iff, Set.mem_inter_iff, Set.mem_iInter,
      Set.mem_ofPred_eq]
    exact ⟨fun ⟨hzK, hzi⟩ ↦ ⟨hzK, fun i ↦ ⟨hK_sub hzK, hzi i⟩⟩,
      fun ⟨hzK, hzi⟩ ↦ ⟨hzK, fun i ↦ (hzi i).2⟩⟩
  rw [heq]
  exact hK.inter (convex_iInter fun i ↦ (convexOn_mmaApprox L U z₀ (g₀ i) (dg i)).convex_le 0)

/-- Compactness of `mmaFeasibleSet` when `K` is compact and contained in `asymptoteOpenBox L U`. -/
theorem isCompact_mmaFeasibleSet {κ : Type*} {K : Set (ι → ℝ)} {L U z₀ : ι → ℝ}
    {g₀ : κ → ℝ} {dg : κ → ι → ℝ}
    (hK : IsCompact K) (hK_sub : K ⊆ asymptoteOpenBox L U) :
    IsCompact (mmaFeasibleSet K L U z₀ g₀ dg) := by
  have heq : mmaFeasibleSet K L U z₀ g₀ dg =
      K ∩ ⋂ i, (K ∩ mmaApprox L U z₀ (g₀ i) (dg i) ⁻¹' Set.Iic 0) := by
    ext z
    simp only [mem_mmaFeasibleSet_iff, Set.mem_inter_iff, Set.mem_iInter,
      Set.mem_preimage, Set.mem_Iic]
    exact ⟨fun ⟨hzK, hzi⟩ ↦ ⟨hzK, fun i ↦ ⟨hzK, hzi i⟩⟩,
      fun ⟨hzK, hzi⟩ ↦ ⟨hzK, fun i ↦ (hzi i).2⟩⟩
  have hclosed_sub : ∀ i, IsClosed (K ∩ mmaApprox L U z₀ (g₀ i) (dg i) ⁻¹' Set.Iic 0) := fun i ↦
    ((continuousOn_mmaApprox L U z₀ (g₀ i) (dg i)).mono hK_sub).preimage_isClosed_of_isClosed
      hK.isClosed isClosed_Iic
  rw [heq]
  exact hK.of_isClosed_subset (hK.isClosed.inter (isClosed_iInter hclosed_sub))
    Set.inter_subset_left

/-- Existence of a global minimizer for the MMA subproblem over a nonempty feasible set when
`K` is compact and `K ⊆ asymptoteOpenBox L U`. -/
theorem exists_isMinOn_mmaSubproblem {κ : Type*} {K : Set (ι → ℝ)} {L U z₀ : ι → ℝ}
    {f₀ : ℝ} {df : ι → ℝ} {g₀ : κ → ℝ} {dg : κ → ι → ℝ}
    (hK : IsCompact K) (hK_sub : K ⊆ asymptoteOpenBox L U)
    (hne : (mmaFeasibleSet K L U z₀ g₀ dg).Nonempty) :
    ∃ zStar ∈ mmaFeasibleSet K L U z₀ g₀ dg,
      IsMinOn (mmaApprox L U z₀ f₀ df) (mmaFeasibleSet K L U z₀ g₀ dg) zStar :=
  (isCompact_mmaFeasibleSet hK hK_sub).exists_isMinOn hne
    ((continuousOn_mmaApprox L U z₀ f₀ df).mono
      ((mmaFeasibleSet_subset K L U z₀ g₀ dg).trans hK_sub))

/-- Existence of a global minimizer for the MMA subproblem when $z_0 \in K$ is constraint-feasible
($g_{0,i} \le 0$ for all $i$), `K` is compact, and `K ⊆ asymptoteOpenBox L U`. -/
theorem exists_isMinOn_mmaSubproblem_of_mem {κ : Type*} {K : Set (ι → ℝ)} {L U z₀ : ι → ℝ}
    {f₀ : ℝ} {df : ι → ℝ} {g₀ : κ → ℝ} {dg : κ → ι → ℝ}
    (hK : IsCompact K) (hK_sub : K ⊆ asymptoteOpenBox L U)
    (hz₀ : z₀ ∈ K) (hg₀ : ∀ i, g₀ i ≤ 0) :
    ∃ zStar ∈ mmaFeasibleSet K L U z₀ g₀ dg,
      IsMinOn (mmaApprox L U z₀ f₀ df) (mmaFeasibleSet K L U z₀ g₀ dg) zStar :=
  exists_isMinOn_mmaSubproblem hK hK_sub ⟨z₀, self_mem_mmaFeasibleSet hz₀ hg₀⟩

/-- Uniqueness of the MMA subproblem minimizer when `K` is convex, `K ⊆ asymptoteOpenBox L U`,
$L_j < z_{0,j} < U_j$, and $(\nabla f)_j \ne 0$ for all $j \in \iota$. -/
theorem eq_of_isMinOn_mmaSubproblem {κ : Type*} {K : Set (ι → ℝ)} {L U z₀ : ι → ℝ}
    {f₀ : ℝ} {df : ι → ℝ} {g₀ : κ → ℝ} {dg : κ → ι → ℝ} {z₁ z₂ : ι → ℝ}
    (hK : Convex ℝ K) (hK_sub : K ⊆ asymptoteOpenBox L U)
    (hLU : ∀ j, L j < z₀ j ∧ z₀ j < U j) (hdf : ∀ j, df j ≠ 0)
    (hz₁ : z₁ ∈ mmaFeasibleSet K L U z₀ g₀ dg)
    (hmin₁ : IsMinOn (mmaApprox L U z₀ f₀ df) (mmaFeasibleSet K L U z₀ g₀ dg) z₁)
    (hz₂ : z₂ ∈ mmaFeasibleSet K L U z₀ g₀ dg)
    (hmin₂ : IsMinOn (mmaApprox L U z₀ f₀ df) (mmaFeasibleSet K L U z₀ g₀ dg) z₂) :
    z₁ = z₂ := by
  have hstrict : StrictConvexOn ℝ (mmaFeasibleSet K L U z₀ g₀ dg) (mmaApprox L U z₀ f₀ df) := by
    refine ⟨convex_mmaFeasibleSet hK hK_sub, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
    exact (strictConvexOn_mmaApprox f₀ hLU hdf).2
      (hK_sub hx.1) (hK_sub hy.1) hxy ha hb hab
  exact hstrict.eq_of_isMinOn hmin₁ hmin₂ hz₁ hz₂

end Subproblem

/-! ### 4. Concrete `Fin 2` non-vacuity and sharpness witnesses -/

section Witnesses

/-- Concrete `Fin 2` non-vacuity witness with mixed-sign derivatives, strict supporting-hyperplane
separation, strict asymptote-tightening monotonicity, a nontrivial proper constrained feasible set
inside a move-limit box, and unique global subproblem attainment. -/
private theorem mmaApprox_strict_asymptote_fin_two_witness :
    ∃ (L L' z₀ U' U grad z : Fin 2 → ℝ) (f₀ : ℝ)
      (g₀ : Fin 1 → ℝ) (dg : Fin 1 → Fin 2 → ℝ),
      (∀ j, L j ≤ L' j ∧ L' j < z₀ j ∧ z₀ j < U' j ∧ U' j ≤ U j) ∧
      z ∈ asymptoteOpenBox L' U' ∧
      f₀ + ∑ j, grad j * (z j - z₀ j) < mmaApprox L U z₀ f₀ grad z ∧
      mmaApprox L U z₀ f₀ grad z < mmaApprox L' U' z₀ f₀ grad z ∧
      StrictConvexOn ℝ (asymptoteOpenBox L U) (mmaApprox L U z₀ f₀ grad) ∧
      z₀ ∈ mmaFeasibleSet (moveLimitBox L U z₀ (1 / 2)) L U z₀ g₀ dg ∧
      mmaFeasibleSet (moveLimitBox L U z₀ (1 / 2)) L U z₀ g₀ dg ⊂
        moveLimitBox L U z₀ (1 / 2) ∧
      ∃! zStar,
        zStar ∈ mmaFeasibleSet (moveLimitBox L U z₀ (1 / 2)) L U z₀ g₀ dg ∧
        IsMinOn (mmaApprox L U z₀ f₀ grad)
          (mmaFeasibleSet (moveLimitBox L U z₀ (1 / 2)) L U z₀ g₀ dg) zStar := by
  let L : Fin 2 → ℝ := ![0, 0]
  let L' : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  let z₀ : Fin 2 → ℝ := ![1, 1]
  let U' : Fin 2 → ℝ := ![3 / 2, 3 / 2]
  let U : Fin 2 → ℝ := ![2, 2]
  let grad : Fin 2 → ℝ := ![1, -2]
  let z : Fin 2 → ℝ := ![5 / 4, 3 / 4]
  let f₀ : ℝ := 1
  let g₀ : Fin 1 → ℝ := ![-1]
  let dg : Fin 1 → Fin 2 → ℝ := fun _ ↦ ![-1, 1]
  let K : Set (Fin 2 → ℝ) := moveLimitBox L U z₀ (1 / 2)
  have hord : ∀ j, L j ≤ L' j ∧ L' j < z₀ j ∧ z₀ j < U' j ∧ U' j ≤ U j := by
    intro j; fin_cases j <;> norm_num [L, L', z₀, U', U]
  have hLU : ∀ j, L j < z₀ j ∧ z₀ j < U j := fun j ↦
    ⟨lt_of_le_of_lt (hord j).1 (hord j).2.1, lt_of_lt_of_le (hord j).2.2.1 (hord j).2.2.2⟩
  have hgrad_ne : ∀ j, grad j ≠ 0 := by intro j; fin_cases j <;> norm_num [grad]
  have hz_mem : z ∈ asymptoteOpenBox L' U' := by
    intro j; fin_cases j <;> norm_num [L', U', z]
  have hlin_val : f₀ + ∑ j, grad j * (z j - z₀ j) = 7 / 4 := by
    simp [Fin.sum_univ_two, f₀, grad, z, z₀]; norm_num
  have hm1_val : mmaApprox L U z₀ f₀ grad z = 2 := by
    rw [mmaApprox_eq_add_sum_mmaCoordTerm, Fin.sum_univ_two]
    have h0 : mmaCoordTerm (L 0) (U 0) (z₀ 0) (grad 0) (z 0) = 1 / 3 := by
      have hdf0 : (0 : ℝ) ≤ grad 0 := by norm_num [grad]
      have hres := mmaCoordTerm_sub_linear_of_nonneg (L := L 0) (hLU 0).2
        (lt_of_lt_of_le (hz_mem 0).2 (hord 0).2.2.2) hdf0
      simp only [L, U, z₀, grad, z, Matrix.cons_val_zero] at hres ⊢
      linarith
    have h1 : mmaCoordTerm (L 1) (U 1) (z₀ 1) (grad 1) (z 1) = 2 / 3 := by
      have hdf1 : grad 1 ≤ 0 := by norm_num [grad]
      have hres := mmaCoordTerm_sub_linear_of_nonpos (U := U 1) (hLU 1).1
        (lt_of_le_of_lt (hord 1).1 (hz_mem 1).1) hdf1
      simp only [L, U, z₀, grad, z, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hres ⊢
      linarith
    rw [h0, h1]
    norm_num [f₀]
  have hm2_val : mmaApprox L' U' z₀ f₀ grad z = 5 / 2 := by
    rw [mmaApprox_eq_add_sum_mmaCoordTerm, Fin.sum_univ_two]
    have h0 : mmaCoordTerm (L' 0) (U' 0) (z₀ 0) (grad 0) (z 0) = 1 / 2 := by
      have hdf0 : (0 : ℝ) ≤ grad 0 := by norm_num [grad]
      have hres := mmaCoordTerm_sub_linear_of_nonneg (L := L' 0) (hord 0).2.2.1
        (hz_mem 0).2 hdf0
      simp only [L', U', z₀, grad, z, Matrix.cons_val_zero] at hres ⊢
      linarith
    have h1 : mmaCoordTerm (L' 1) (U' 1) (z₀ 1) (grad 1) (z 1) = 1 := by
      have hdf1 : grad 1 ≤ 0 := by norm_num [grad]
      have hres := mmaCoordTerm_sub_linear_of_nonpos (U := U' 1) (hord 1).2.1
        (hz_mem 1).1 hdf1
      simp only [L', U', z₀, grad, z, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hres ⊢
      linarith
    rw [h0, h1]
    norm_num [f₀]
  have hK_sub : K ⊆ asymptoteOpenBox L U := moveLimitBox_subset_asymptoteOpenBox
    (fun j ↦ by fin_cases j <;> norm_num [L, z₀])
    (fun j ↦ by fin_cases j <;> norm_num [U, z₀])
  have hz₀_K : z₀ ∈ K := self_mem_moveLimitBox
    ⟨fun j ↦ by fin_cases j <;> norm_num [L, z₀],
     fun j ↦ by fin_cases j <;> norm_num [U, z₀]⟩ (by norm_num)
  have hg₀_nonpos : ∀ i, g₀ i ≤ 0 := fun i ↦ by fin_cases i; norm_num [g₀]
  have hz₀_feas : z₀ ∈ mmaFeasibleSet K L U z₀ g₀ dg :=
    self_mem_mmaFeasibleSet hz₀_K hg₀_nonpos
  have hssub : mmaFeasibleSet K L U z₀ g₀ dg ⊂ K := by
    refine ⟨mmaFeasibleSet_subset K L U z₀ g₀ dg, ?_⟩
    intro hK_sub_feas
    let bad : Fin 2 → ℝ := ![1 / 2, 3 / 2]
    have hbad_K : bad ∈ K := by
      intro j; fin_cases j <;> norm_num [K, L, U, z₀, bad]
    have hbad_feas := (hK_sub_feas hbad_K).2 0
    have hc0 : mmaCoordTerm (L 0) (U 0) (z₀ 0) (dg 0 0) (bad 0) = 1 := by
      have hdg0 : dg 0 0 ≤ 0 := by norm_num [dg]
      have hres := mmaCoordTerm_sub_linear_of_nonpos (U := U 0) (hLU 0).1
        (hK_sub hbad_K 0).1 hdg0
      simp only [L, U, z₀, dg, bad, Matrix.cons_val_zero] at hres ⊢
      linarith
    have hval : mmaApprox L U z₀ (g₀ 0) (dg 0) bad = 1 := by
      rw [mmaApprox_eq_add_sum_mmaCoordTerm, Fin.sum_univ_two]
      have hbad1 : mmaCoordTerm (L 1) (U 1) (z₀ 1) (dg 0 1) (bad 1) = 1 := by
        have hdg1 : (0 : ℝ) ≤ dg 0 1 := by norm_num [dg]
        have hres := mmaCoordTerm_sub_linear_of_nonneg (L := L 1) (hLU 1).2
          (hK_sub hbad_K 1).2 hdg1
        simp only [L, U, z₀, dg, bad, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hres ⊢
        linarith
      rw [hc0, hbad1]
      norm_num [g₀]
    linarith
  obtain ⟨zStar, hzStar_mem, hzStar_min⟩ := exists_isMinOn_mmaSubproblem_of_mem
    (isCompact_moveLimitBox L U z₀ (1 / 2)) hK_sub hz₀_K hg₀_nonpos
  refine ⟨L, L', z₀, U', U, grad, z, f₀, g₀, dg, hord, hz_mem,
    by linarith, by linarith, strictConvexOn_mmaApprox f₀ hLU hgrad_ne,
    hz₀_feas, hssub, zStar, ⟨hzStar_mem, hzStar_min⟩, fun y ⟨hy_mem, hy_min⟩ ↦ ?_⟩
  exact eq_of_isMinOn_mmaSubproblem (convex_moveLimitBox L U z₀ (1 / 2)) hK_sub hLU hgrad_ne
    hy_mem hy_min hzStar_mem hzStar_min

/-- Sharpness witness on `Fin 2` for `eq_of_isMinOn_mmaSubproblem` and
`strictConvexOn_mmaApprox`: when only one coordinate derivative vanishes (`df 0 ≠ 0`,
`df 1 = 0`), strict convexity fails and the MMA subproblem admits distinct global minimizers. -/
private theorem mmaSubproblem_nonunique_zero_grad_witness :
    ∃ (L U z₀ df : Fin 2 → ℝ) (f₀ : ℝ) (K : Set (Fin 2 → ℝ))
      (g₀ : Fin 1 → ℝ) (dg : Fin 1 → Fin 2 → ℝ) (z₁ z₂ : Fin 2 → ℝ),
      (∀ j, L j < z₀ j ∧ z₀ j < U j) ∧
      Convex ℝ K ∧ IsCompact K ∧ K ⊆ asymptoteOpenBox L U ∧
      df 0 ≠ 0 ∧ df 1 = 0 ∧
      z₁ ∈ mmaFeasibleSet K L U z₀ g₀ dg ∧
      z₂ ∈ mmaFeasibleSet K L U z₀ g₀ dg ∧
      z₁ ≠ z₂ ∧
      IsMinOn (mmaApprox L U z₀ f₀ df) (mmaFeasibleSet K L U z₀ g₀ dg) z₁ ∧
      IsMinOn (mmaApprox L U z₀ f₀ df) (mmaFeasibleSet K L U z₀ g₀ dg) z₂ ∧
      ¬ StrictConvexOn ℝ (asymptoteOpenBox L U) (mmaApprox L U z₀ f₀ df) := by
  let L : Fin 2 → ℝ := ![0, 0]
  let U : Fin 2 → ℝ := ![2, 2]
  let z₀ : Fin 2 → ℝ := ![1, 1]
  let df : Fin 2 → ℝ := ![1, 0]
  let f₀ : ℝ := 1
  let K : Set (Fin 2 → ℝ) := moveLimitBox L U z₀ (1 / 2)
  let g₀ : Fin 1 → ℝ := ![-1]
  let dg : Fin 1 → Fin 2 → ℝ := fun _ ↦ ![0, 0]
  let z₁ : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  let z₂ : Fin 2 → ℝ := ![1 / 2, 3 / 2]
  have hLU : ∀ j, L j < z₀ j ∧ z₀ j < U j := by
    intro j; fin_cases j <;> norm_num [L, U, z₀]
  have hK_conv : Convex ℝ K := convex_moveLimitBox L U z₀ (1 / 2)
  have hK_comp : IsCompact K := isCompact_moveLimitBox L U z₀ (1 / 2)
  have hK_sub : K ⊆ asymptoteOpenBox L U := moveLimitBox_subset_asymptoteOpenBox
    (fun j ↦ by fin_cases j <;> norm_num [L, z₀])
    (fun j ↦ by fin_cases j <;> norm_num [U, z₀])
  have happrox_val : ∀ w ∈ asymptoteOpenBox L U,
      mmaApprox L U z₀ f₀ df w = 1 / (2 - w 0) := by
    intro w hw
    rw [mmaApprox_eq_add_sum_mmaCoordTerm, Fin.sum_univ_two]
    have hdf1 : df 1 = 0 := by norm_num [df]
    rw [hdf1, mmaCoordTerm_zero, add_zero]
    have hdf0 : (0 : ℝ) ≤ df 0 := by norm_num [df]
    have h0 := mmaCoordTerm_sub_linear_of_nonneg (L := L 0) (hLU 0).2 (hw 0).2 hdf0
    simp only [L, U, z₀, df, Matrix.cons_val_zero] at h0
    have h2w : 2 - w 0 ≠ 0 := by
      have hw2 : w 0 < 2 := by simpa [U] using (hw 0).2
      linarith
    have hval0 : mmaCoordTerm (L 0) (U 0) (z₀ 0) (df 0) (w 0) = 1 / (2 - w 0) - 1 := by
      have : 1 * (w 0 - 1) + 1 * (w 0 - 1) ^ 2 / (2 - w 0) = 1 / (2 - w 0) - 1 := by
        field_simp [h2w]; ring
      simp only [L, U, z₀, df, Matrix.cons_val_zero] at h0 ⊢
      linarith
    rw [hval0]
    norm_num [f₀]
  have hfeas_eq : mmaFeasibleSet K L U z₀ g₀ dg = K := by
    ext w
    simp only [mem_mmaFeasibleSet_iff, and_iff_left_iff_imp]
    intro _ i
    rw [mmaApprox_eq_add_sum_mmaCoordTerm, Fin.sum_univ_two]
    have hdg0 : dg i 0 = 0 := by norm_num [dg]
    have hdg1 : dg i 1 = 0 := by norm_num [dg]
    rw [hdg0, hdg1, mmaCoordTerm_zero, mmaCoordTerm_zero]
    fin_cases i; norm_num [g₀]
  have hz₁_K : z₁ ∈ K := by
    intro j; fin_cases j <;> norm_num [K, L, U, z₀, z₁]
  have hz₂_K : z₂ ∈ K := by
    intro j; fin_cases j <;> norm_num [K, L, U, z₀, z₂]
  have hmin_of_half : ∀ z ∈ K, z 0 = 1 / 2 →
      IsMinOn (mmaApprox L U z₀ f₀ df) (mmaFeasibleSet K L U z₀ g₀ dg) z := by
    intro z hzK hz0 w hw
    rw [hfeas_eq] at hw
    change mmaApprox L U z₀ f₀ df z ≤ mmaApprox L U z₀ f₀ df w
    rw [happrox_val z (hK_sub hzK), happrox_val w (hK_sub hw), hz0]
    have hw0_ge : 1 / 2 ≤ w 0 := by
      have := (hw 0).1
      norm_num [L, z₀] at this
      exact this
    have hw0_lt : w 0 < 2 := by simpa [U] using (hK_sub hw 0).2
    exact one_div_le_one_div_of_le (sub_pos.mpr hw0_lt) (by linarith)
  have hne : z₁ ≠ z₂ := by
    intro heq
    have := congr_fun heq 1
    norm_num [z₁, z₂] at this
  have hnot_strict : ¬ StrictConvexOn ℝ (asymptoteOpenBox L U) (mmaApprox L U z₀ f₀ df) := by
    intro hsc
    have hmid := hsc.2 (hK_sub hz₁_K) (hK_sub hz₂_K) hne
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    have hmem_mid : ((1 / 2 : ℝ) • z₁ + (1 / 2 : ℝ) • z₂) ∈ asymptoteOpenBox L U :=
      (convex_asymptoteOpenBox L U) (hK_sub hz₁_K) (hK_sub hz₂_K)
        (by norm_num) (by norm_num) (by norm_num)
    rw [happrox_val _ hmem_mid, happrox_val _ (hK_sub hz₁_K), happrox_val _ (hK_sub hz₂_K)] at hmid
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, z₁, z₂, Matrix.cons_val_zero] at hmid
    linarith
  have hz₁_feas : z₁ ∈ mmaFeasibleSet K L U z₀ g₀ dg := by rw [hfeas_eq]; exact hz₁_K
  have hz₂_feas : z₂ ∈ mmaFeasibleSet K L U z₀ g₀ dg := by rw [hfeas_eq]; exact hz₂_K
  exact ⟨L, U, z₀, df, f₀, K, g₀, dg, z₁, z₂, hLU, hK_conv, hK_comp, hK_sub,
    by norm_num [df], by norm_num [df], hz₁_feas, hz₂_feas, hne,
    hmin_of_half z₁ hz₁_K (by norm_num [z₁]), hmin_of_half z₂ hz₂_K (by norm_num [z₂]),
    hnot_strict⟩

end Witnesses

end PaperLib.Optimization
