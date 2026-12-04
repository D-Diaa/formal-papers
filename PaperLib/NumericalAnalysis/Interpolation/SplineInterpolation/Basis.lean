module

public import PaperLib.NumericalAnalysis.Approximation.BSplineCalculus
public import PaperLib.NumericalAnalysis.Approximation.KnotVector
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.NumericalAnalysis.Approximation.BSplineInsertion
import PaperLib.NumericalAnalysis.Approximation.BSplineRiesz.Marsden

/-!
# Open Knot Vector B-Spline Basis Functions (`PaperLib.BSpline.KnotVector.basisFun`)

This module constructs the clamped Cox–de Boor B-spline basis functions
`PaperLib.BSpline.KnotVector.basisFun` indexed by `Fin Ξ.numBasis` on an arbitrary open knot
vector `Ξ : BSpline.KnotVector`, and establishes their analytic and algebraic properties:

1. **Open knot vector structure**: `degree + 1 ≤ numBasis`, positivity of `numBasis`, strict
   ordering of endpoints `firstKnot < lastKnot`, left/right clamping of `expandedKnot`, and
   nondegeneracy of support intervals `expandedKnot j < expandedKnot (j + degree + 1)`.
2. **Basis function API (`PaperLib.BSpline.KnotVector.basisFun`)**: global `[0, 1]` bounds,
   closed-interval partition of unity on `paramInterval`, Kronecker-delta endpoint values at
   `firstKnot` and `lastKnot`, continuity on `paramInterval` (for `1 ≤ degree`), exact
   open/half-open positivity support characterizations, linear independence on `paramInterval`,
   interval integrability, and exact integral formula.

## Main declarations

* `PaperLib.BSpline.basis_pos_of_monotone_mem_Ioo`,
  `PaperLib.BSpline.knot_add_eq_of_basis_left_ne_zero`.
* `PaperLib.BSpline.KnotVector.basisFun`, `PaperLib.BSpline.KnotVector.basisFun_def`,
  `PaperLib.BSpline.KnotVector.basisFun_apply`,
  `PaperLib.BSpline.KnotVector.IsOpen.degree_add_one_le_numBasis`,
  `PaperLib.BSpline.KnotVector.IsOpen.numBasis_pos`,
  `PaperLib.BSpline.KnotVector.IsOpen.firstKnot_lt_lastKnot`,
  `PaperLib.BSpline.KnotVector.IsOpen.expandedKnot_eq_firstKnot_of_le`,
  `PaperLib.BSpline.KnotVector.IsOpen.prevCumMult_last`,
  `PaperLib.BSpline.KnotVector.IsOpen.expandedKnot_eq_lastKnot_of_ge`,
  `PaperLib.BSpline.KnotVector.IsOpen.firstKnot_lt_expandedKnot_degree_add_one`,
  `PaperLib.BSpline.KnotVector.IsOpen.expandedKnot_numBasis_sub_one_lt_lastKnot`,
  `PaperLib.BSpline.KnotVector.IsOpen.expandedKnot_lt_add_degree_add_one`,
  `PaperLib.BSpline.KnotVector.IsOpen.expandedKnot_lt_add_degree_of_pos`,
  `PaperLib.BSpline.KnotVector.zKnot`, `PaperLib.BSpline.KnotVector.zKnot_def`,
  `PaperLib.BSpline.KnotVector.zKnot_shift_eq`,
  `PaperLib.BSpline.KnotVector.isClampedKnotVector_zKnot`,
  `PaperLib.BSpline.KnotVector.IsOpen.expandedKnot_numBasis_eq_lastKnot`,
  `PaperLib.BSpline.KnotVector.basisFun_eq_zBasis_of_ne_last`,
  `PaperLib.BSpline.KnotVector.basisFun_nonneg`, `PaperLib.BSpline.KnotVector.basisFun_le_one`,
  `PaperLib.BSpline.KnotVector.sum_basisFun_eq_one`,
  `PaperLib.BSpline.KnotVector.basisFun_firstKnot`,
  `PaperLib.BSpline.KnotVector.basisFun_lastKnot`,
  `PaperLib.BSpline.KnotVector.continuousOn_basisFun`,
  `PaperLib.BSpline.KnotVector.basisFun_pos_iff_of_eq_zero`,
  `PaperLib.BSpline.KnotVector.basisFun_pos_iff_of_interior`,
  `PaperLib.BSpline.KnotVector.basisFun_pos_iff_of_eq_last`,
  `PaperLib.BSpline.KnotVector.linearIndependent_basisFun_restrict`,
  `PaperLib.BSpline.KnotVector.intervalIntegrable_basisFun`,
  `PaperLib.BSpline.KnotVector.integral_basisFun_eq`,
  `PaperLib.BSpline.KnotVector.integral_basisFun_pos`.

## References

* Carl de Boor, *On calculating with B-splines*, J. Approximation Theory **6** (1972), 50–62,
  `doi:10.1016/0021-9045(72)90080-9`.
* M. G. Cox, *The numerical evaluation of B-splines*, IMA J. Appl. Math. **10** (1972), 134–149,
  `doi:10.1093/imamat/10.2.134`.
* Carl de Boor, *A Practical Guide to Splines*, Applied Mathematical Sciences **27**, Springer,
  New York, 1978, `doi:10.1007/978-1-4612-6333-3`.
* Larry L. Schumaker, *Spline Functions: Basic Theory*, 3rd ed., Cambridge University Press,
  Cambridge, 2007, `doi:10.1017/cbo9780511618994`.
-/

public section

namespace PaperLib.BSpline

open _root_.BSpline

/-! ### 1. Cox–de Boor Pointwise Helpers -/

private lemma basis_eq_one_of_const_lt {k : ℕ → ℝ} (hk : Monotone k) {q m : ℕ}
    (hconst : k (m + q) = k m) (hlt : k m < k (m + q + 1)) :
    basis k q m (k m) = 1 := by
  induction q generalizing m with
  | zero =>
    rw [basis_zero_apply]
    exact ite_eq_left ⟨le_rfl, by simpa using hlt⟩
  | succ q ih =>
    have hm1 : k (m + 1) = k m := le_antisymm ((hk (by omega)).trans hconst.le) (hk (by omega))
    have hconst' : k (m + 1 + q) = k (m + 1) := by
      rw [show m + 1 + q = m + (q + 1) by omega]
      exact hconst.trans hm1.symm
    have hlt' : k (m + 1) < k (m + 1 + q + 1) := by
      rw [hm1, show m + 1 + q + 1 = m + (q + 1) + 1 by omega]
      exact hlt
    have hne : k (m + q + 2) ≠ k (m + 1) := by
      rw [show m + q + 2 = m + 1 + q + 1 by omega]
      exact ne_of_gt hlt'
    have hq_eq : k (m + q + 1) = k m := by
      rw [show m + q + 1 = m + (q + 1) by omega]
      exact hconst
    rw [basis_succ_apply, ite_eq_left hq_eq, zero_add, ite_eq_right hne, ← hm1,
      div_self (sub_ne_zero.mpr hne), one_mul]
    exact ih hconst' hlt'

/-- Strict positivity of `BSpline.basis k p j x` on the open support `(k j, k (j + p + 1))`. -/
theorem basis_pos_of_monotone_mem_Ioo {k : ℕ → ℝ} (hk : Monotone k) (p j : ℕ) {x : ℝ}
    (hx : x ∈ Set.Ioo (k j) (k (j + p + 1))) :
    0 < basis k p j x := by
  induction p generalizing j with
  | zero =>
    rw [basis_zero_apply, ite_eq_left ⟨hx.1.le, hx.2⟩]
    exact zero_lt_one
  | succ p ih =>
    rw [basis_succ_apply]
    by_cases h1 : x < k (j + p + 1)
    · have hb : 0 < basis k p j x := ih j ⟨hx.1, h1⟩
      have hden : k (j + p + 1) ≠ k j := ne_of_gt (hx.1.trans h1)
      have hterm1 : 0 < (if k (j + p + 1) = k j then 0 else
          ((x - k j) / (k (j + p + 1) - k j)) * basis k p j x) := by
        rw [ite_eq_right hden]
        exact mul_pos (div_pos (sub_pos.mpr hx.1) (sub_pos.mpr (hx.1.trans h1))) hb
      have hterm2 : 0 ≤ (if k (j + p + 2) = k (j + 1) then 0 else
          ((k (j + p + 2) - x) / (k (j + p + 2) - k (j + 1))) * basis k p (j + 1) x) := by
        split_ifs with heq
        · exact le_rfl
        · by_cases hx2 : k (j + p + 2) ≤ x
          · rw [basis_eq_zero_of_le hk (by simpa [Nat.add_assoc, Nat.add_left_comm] using hx2),
              mul_zero]
          · have hlt2 : k (j + 1) < k (j + p + 2) :=
              lt_of_le_of_ne (hk (by omega)) (Ne.symm heq)
            exact mul_nonneg (div_nonneg (sub_nonneg.mpr (not_le.mp hx2).le) (sub_pos.mpr hlt2).le)
              (basis_nonneg hk p (j + 1) x)
      exact add_pos_of_pos_of_nonneg hterm1 hterm2
    · by_cases h2 : k (j + 1) < x
      · have hx' : x ∈ Set.Ioo (k (j + 1)) (k (j + 1 + p + 1)) :=
          ⟨h2, by simpa [Nat.add_assoc, Nat.add_left_comm] using hx.2⟩
        have hb : 0 < basis k p (j + 1) x := ih (j + 1) hx'
        have hlt2 : k (j + 1) < k (j + p + 2) :=
          h2.trans (by simpa [Nat.add_assoc] using hx.2)
        have hterm2 : 0 < (if k (j + p + 2) = k (j + 1) then 0 else
            ((k (j + p + 2) - x) / (k (j + p + 2) - k (j + 1))) * basis k p (j + 1) x) := by
          rw [ite_eq_right (ne_of_gt hlt2)]
          exact mul_pos (div_pos (sub_pos.mpr (by simpa [Nat.add_assoc] using hx.2))
            (sub_pos.mpr hlt2)) hb
        have hterm1 : 0 ≤ (if k (j + p + 1) = k j then 0 else
            ((x - k j) / (k (j + p + 1) - k j)) * basis k p j x) := by
          split_ifs with heq
          · exact le_rfl
          · have hlt1 : k j < k (j + p + 1) := lt_of_le_of_ne (hk (by omega)) (Ne.symm heq)
            exact mul_nonneg (div_nonneg (sub_nonneg.mpr hx.1.le) (sub_pos.mpr hlt1).le)
              (basis_nonneg hk p j x)
        exact add_pos_of_nonneg_of_pos hterm1 hterm2
      · have hle1 : k (j + p + 1) ≤ x := not_lt.mp h1
        have hle2 : x ≤ k (j + 1) := not_lt.mp h2
        have heq1 : k (j + 1) = x := le_antisymm ((hk (by omega)).trans hle1) hle2
        have heq2 : k (j + 1 + p) = k (j + 1) := by
          rw [show j + 1 + p = j + p + 1 by omega]
          exact le_antisymm (hle1.trans hle2) (hk (by omega))
        have hlt2 : k (j + 1) < k (j + p + 2) := by
          rw [heq1, show j + p + 2 = j + (p + 1) + 1 by omega]
          exact hx.2
        have hb1 : basis k p (j + 1) x = 1 := by
          rw [← heq1]
          exact basis_eq_one_of_const_lt hk heq2 (by
            rw [show j + 1 + p + 1 = j + p + 2 by omega]; exact hlt2)
        have hb0 : basis k p j x = 0 := basis_eq_zero_of_le hk hle1
        rw [hb0, mul_zero, ite_self, zero_add, ite_eq_right (ne_of_gt hlt2), hb1, mul_one, ← heq1,
          div_self (sub_ne_zero.mpr (ne_of_gt hlt2))]
        exact zero_lt_one

/-- If `basis k p j (k j) ≠ 0` on a monotone knot sequence `k`, then `k (j + p) = k j`. -/
theorem knot_add_eq_of_basis_left_ne_zero {k : ℕ → ℝ} (hk : Monotone k) {p j : ℕ}
    (hne : basis k p j (k j) ≠ 0) :
    k (j + p) = k j := by
  induction p generalizing j with
  | zero => simp
  | succ p ih =>
    rw [basis_succ_apply] at hne
    have hfirst : (if k (j + p + 1) = k j then 0 else
        ((k j - k j) / (k (j + p + 1) - k j)) * basis k p j (k j)) = 0 := by simp
    rw [hfirst, zero_add] at hne
    have hb : basis k p (j + 1) (k j) ≠ 0 := by
      intro hz; apply hne; split_ifs <;> simp [hz]
    have hj1 : k (j + 1) = k j :=
      le_antisymm (mem_Ico_of_basis_ne_zero hk hb).1 (hk (Nat.le_succ j))
    rw [← hj1] at hb
    have hrec := ih hb
    rw [hj1, show j + 1 + p = j + (p + 1) by omega] at hrec
    exact hrec

private lemma continuousAt_zBasis_of_no_mult {t : ℤ → ℝ} (ht : Monotone t) (p : ℕ) (x : ℝ)
    (hmult : ∀ m : ℤ, ¬ (t m = x ∧ t (m + (p : ℤ)) = x)) (j : ℤ) :
    ContinuousAt (zBasis t p j) x := by
  induction p generalizing j with
  | zero =>
    have hne1 : t (j - 1) ≠ x := fun h ↦ hmult (j - 1) ⟨h, by simpa using h⟩
    have hne2 : t j ≠ x := fun h ↦ hmult j ⟨h, by simpa using h⟩
    refine continuousAt_const.congr (f := fun _ ↦ zBasis t 0 j x) ?_
    have h1 : ∀ᶠ y in nhds x, (t (j - 1) ≤ y) ↔ (t (j - 1) ≤ x) := by
      rcases lt_or_gt_of_ne hne1 with hlt | hgt
      · filter_upwards [Ioi_mem_nhds hlt] with y hy
        exact ⟨fun _ ↦ hlt.le, fun _ ↦ hy.le⟩
      · filter_upwards [Iio_mem_nhds hgt] with y hy
        exact ⟨fun hle ↦ absurd (hy.trans_le hle) (lt_irrefl _),
          fun hle ↦ absurd (hgt.trans_le hle) (lt_irrefl _)⟩
    have h2 : ∀ᶠ y in nhds x, (y < t j) ↔ (x < t j) := by
      rcases lt_or_gt_of_ne hne2.symm with hlt | hgt
      · filter_upwards [Iio_mem_nhds hlt] with y hy
        exact ⟨fun _ ↦ hlt, fun _ ↦ hy⟩
      · filter_upwards [Ioi_mem_nhds hgt] with y hy
        exact ⟨fun hlt' ↦ absurd (hy.trans hlt') (lt_irrefl _),
          fun hlt' ↦ absurd (hgt.trans hlt') (lt_irrefl _)⟩
    filter_upwards [h1, h2] with y hy1 hy2
    simp only [zBasis_zero]
    by_cases hc : t (j - 1) ≤ x ∧ x < t j
    · rw [ite_eq_left hc, ite_eq_left ⟨hy1.mpr hc.1, hy2.mpr hc.2⟩]
    · rw [ite_eq_right hc, ite_eq_right fun hy ↦ hc ⟨hy1.mp hy.1, hy2.mp hy.2⟩]
  | succ p ih =>
    by_cases hprev : ∀ m : ℤ, ¬ (t m = x ∧ t (m + (p : ℤ)) = x)
    · rw [show zBasis t (p + 1) j = fun y ↦
          ((y - t (j - 1)) / (t (j + (p : ℤ)) - t (j - 1))) * zBasis t p j y +
            ((t (j + (p : ℤ) + 1) - y) / (t (j + (p : ℤ) + 1) - t j)) * zBasis t p (j + 1) y
        from funext (zBasis_succ t p j)]
      exact ((((continuous_id.sub continuous_const).div_const _).continuousAt).mul (ih hprev j)).add
        ((((continuous_const.sub continuous_id).div_const _).continuousAt).mul (ih hprev (j + 1)))
    · push Not at hprev
      obtain ⟨i₀, hi₀_l, hi₀_r⟩ := hprev
      have hlt_l : t (i₀ - 1) < x := lt_of_le_of_ne (hi₀_l ▸ ht (by omega)) fun heq ↦
        hmult (i₀ - 1) ⟨heq, by simpa [show i₀ - 1 + ((p + 1 : ℕ) : ℤ) = i₀ + (p : ℤ) by omega]
          using hi₀_r⟩
      have hlt_r : x < t (i₀ + ((p + 1 : ℕ) : ℤ)) :=
        lt_of_le_of_ne (hi₀_l ▸ ht (by omega)) fun heq ↦ hmult i₀ ⟨hi₀_l, heq.symm⟩
      have hblk : ∀ k ∈ Finset.Icc i₀ (i₀ + (p : ℤ)), t k = x := fun k hk ↦
        le_antisymm ((ht (Finset.mem_Icc.mp hk).2).trans hi₀_r.le)
          (hi₀_l.symm.le.trans (ht (Finset.mem_Icc.mp hk).1))
      have hblk' : ∀ k ∈ Finset.Icc i₀ (i₀ + ((p + 1 : ℕ) : ℤ) - 1), t k = x := fun k hk ↦
        hblk k (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1,
          by have := (Finset.mem_Icc.mp hk).2; omega⟩)
      have hright_cont : ContinuousWithinAt (zBasis t (p + 1) j) (Set.Ici x) x :=
        continuousWithinAt_Ici_zBasis t (p + 1) j x
      have hlim_i₀ : Filter.Tendsto (zBasis t (p + 1) i₀) (nhdsWithin x (Set.Iio x)) (nhds 1) :=
        tendsto_zBasis_nhdsWithin_Iio_of_mult_eq_one ht p i₀ x hlt_l hblk
      have hleft_lim : Filter.Tendsto (zBasis t (p + 1) j) (nhdsWithin x (Set.Iio x))
          (nhds (zBasis t (p + 1) j x)) := by
        by_cases hji : j = i₀
        · subst hji
          rwa [zBasis_eval_knot_of_mult_eq_one ht (p + 1) j x hlt_l.le hblk' hlt_r]
        · rw [zBasis_eval_knot_eq_zero_of_ne ht (p + 1) x hlt_l.le hblk' hlt_r hji]
          have h1 : Filter.Tendsto (fun y ↦ 1 - zBasis t (p + 1) i₀ y)
              (nhdsWithin x (Set.Iio x)) (nhds 0) := by
            simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hlim_i₀
          refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
            (Filter.Eventually.of_forall fun y ↦ zBasis_nonneg ht (p + 1) j y) ?_
          filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds hlt_l)] with
            y hy1 hy2
          have hy_span : y ∈ Set.Ico (t (i₀ - 1)) (t i₀) := ⟨hy2.le, hi₀_l.symm ▸ hy1⟩
          by_cases hj_mem : j ∈ Finset.Icc (i₀ - ((p + 1 : ℕ) : ℤ)) i₀
          · have hsum := sum_zBasis_eq_one_of_mem_Ico ht (p + 1) i₀ hy_span
            rw [← Finset.add_sum_erase _ _
              (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩ : i₀ ∈ _)] at hsum
            have hle := Finset.single_le_sum (f := fun k ↦ zBasis t (p + 1) k y)
              (fun k _ ↦ zBasis_nonneg ht (p + 1) k y) (Finset.mem_erase.mpr ⟨hji, hj_mem⟩)
            linarith
          · have hz : zBasis t (p + 1) j y = 0 := by
              by_contra hne
              exact hj_mem (mem_Icc_of_zBasis_ne_zero_of_mem_Ico ht hy_span hne)
            linarith [zBasis_le_one ht (p + 1) i₀ y]
      have hleft_cont : ContinuousWithinAt (zBasis t (p + 1) j) (Set.Iic x) x := by
        rw [ContinuousWithinAt, ← Set.insert_Iio, nhdsWithin_insert, Filter.tendsto_sup]
        exact ⟨tendsto_pure_nhds _ _, hleft_lim⟩
      exact continuousAt_iff_continuous_left_right.mpr ⟨hleft_cont, hright_cont⟩

/-! ### 2. Open Knot Vector Basis API (`PaperLib.BSpline.KnotVector.basisFun`) -/

namespace KnotVector

open _root_.BSpline.KnotVector

/-- The `i`-th clamped Cox–de Boor B-spline basis function $B_{i,p}$ on `Ξ : KnotVector`, defined
via `BSpline.clampedBasis Ξ.expandedKnot Ξ.degree (Ξ.numBasis - 1) i.val`. -/
@[expose] noncomputable def basisFun (Ξ : KnotVector) (i : Fin Ξ.numBasis) (x : ℝ) : ℝ :=
  _root_.BSpline.clampedBasis Ξ.expandedKnot Ξ.degree (Ξ.numBasis - 1) i.val x

/-- Definitional formula for `PaperLib.BSpline.KnotVector.basisFun`. -/
theorem basisFun_def (Ξ : KnotVector) (i : Fin Ξ.numBasis) :
    basisFun Ξ i = fun x ↦
      _root_.BSpline.clampedBasis Ξ.expandedKnot Ξ.degree (Ξ.numBasis - 1) i.val x := rfl

/-- Evaluation formula for `PaperLib.BSpline.KnotVector.basisFun`. -/
@[grind =]
theorem basisFun_apply (Ξ : KnotVector) (i : Fin Ξ.numBasis) (x : ℝ) :
    basisFun Ξ i x =
      _root_.BSpline.clampedBasis Ξ.expandedKnot Ξ.degree (Ξ.numBasis - 1) i.val x := rfl

/-- Every open knot vector has at least `Ξ.degree + 1` basis functions. -/
theorem IsOpen.degree_add_one_le_numBasis {Ξ : KnotVector} (hΞ : Ξ.IsOpen) :
    Ξ.degree + 1 ≤ Ξ.numBasis := by
  have h1 := hΞ.two_mul_degree_add_one_le_totalKnots
  have h2 := hΞ.totalKnots_eq_numBasis_add
  omega

/-- Every open knot vector has a positive number of basis functions `0 < Ξ.numBasis`. -/
theorem IsOpen.numBasis_pos {Ξ : KnotVector} (hΞ : Ξ.IsOpen) : 0 < Ξ.numBasis := by
  have h := IsOpen.degree_add_one_le_numBasis hΞ
  omega

/-- Every open knot vector has strictly ordered endpoints `Ξ.firstKnot < Ξ.lastKnot`. -/
theorem IsOpen.firstKnot_lt_lastKnot {Ξ : KnotVector} (hΞ : Ξ.IsOpen) :
    Ξ.firstKnot < Ξ.lastKnot := by
  rw [firstKnot_def, lastKnot_def]
  exact hΞ.isAdmissible.strictMono_knot
    (Fin.lt_def.mpr (by simpa using hΞ.isAdmissible.numIntervals_pos))

/-- Left clamping of `expandedKnot` on `idx ≤ Ξ.degree` for an open knot vector. -/
theorem IsOpen.expandedKnot_eq_firstKnot_of_le {Ξ : KnotVector} (hΞ : Ξ.IsOpen) {idx : ℕ}
    (hidx : idx ≤ Ξ.degree) :
    Ξ.expandedKnot idx = Ξ.firstKnot := by
  rw [firstKnot_def]
  exact Ξ.expandedKnot_eq_of_mem_block (by simp)
    (by rw [cumMult_zero, hΞ.mult_zero]; omega)

/-- Preceding cumulative multiplicity at the final breakpoint equals `Ξ.numBasis`. -/
theorem IsOpen.prevCumMult_last {Ξ : KnotVector} (hΞ : Ξ.IsOpen) :
    Ξ.prevCumMult (Fin.last Ξ.numIntervals) = Ξ.numBasis := by
  have h1 := Ξ.prevCumMult_add_mult (Fin.last Ξ.numIntervals)
  rw [cumMult_last, hΞ.mult_last, hΞ.totalKnots_eq_numBasis_add] at h1
  omega

/-- Right clamping of `expandedKnot` on `Ξ.numBasis ≤ idx` for an open knot vector. -/
theorem IsOpen.expandedKnot_eq_lastKnot_of_ge {Ξ : KnotVector} (hΞ : Ξ.IsOpen) {idx : ℕ}
    (hidx : Ξ.numBasis ≤ idx) :
    Ξ.expandedKnot idx = Ξ.lastKnot := by
  rw [lastKnot_def]
  by_cases hlt : idx < Ξ.totalKnots
  · exact Ξ.expandedKnot_eq_of_mem_block (by rw [IsOpen.prevCumMult_last hΞ]; exact hidx)
      (by rwa [cumMult_last])
  · exact Ξ.expandedKnot_eq_last_of_ge (not_lt.mp hlt)

/-- For an open knot vector, `Ξ.firstKnot < Ξ.expandedKnot (Ξ.degree + 1)`. -/
theorem IsOpen.firstKnot_lt_expandedKnot_degree_add_one {Ξ : KnotVector} (hΞ : Ξ.IsOpen) :
    Ξ.firstKnot < Ξ.expandedKnot (Ξ.degree + 1) := by
  have h0 : (0 : Fin (Ξ.numIntervals + 1)) < Fin.last Ξ.numIntervals :=
    Fin.lt_def.mpr (by simpa using hΞ.isAdmissible.numIntervals_pos)
  rw [firstKnot_def]
  exact lt_of_not_ge fun hle ↦ by
    have hlt := (Ξ.expandedKnot_le_knot_iff hΞ.isAdmissible h0 (Ξ.degree + 1)).mp hle
    rw [cumMult_zero, hΞ.mult_zero] at hlt
    omega

/-- For an open knot vector, `Ξ.expandedKnot (Ξ.numBasis - 1) < Ξ.lastKnot`. -/
theorem IsOpen.expandedKnot_numBasis_sub_one_lt_lastKnot {Ξ : KnotVector} (hΞ : Ξ.IsOpen) :
    Ξ.expandedKnot (Ξ.numBasis - 1) < Ξ.lastKnot := by
  have hpos := IsOpen.numBasis_pos hΞ
  have hle : Ξ.expandedKnot (Ξ.numBasis - 1) ≤ Ξ.lastKnot := by
    rw [← IsOpen.expandedKnot_eq_lastKnot_of_ge hΞ le_rfl]
    exact (Ξ.expandedKnot_monotone hΞ.isAdmissible) (by omega)
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  rw [lastKnot_def] at heq
  have hge := (Ξ.knot_le_expandedKnot_iff hΞ.isAdmissible (Fin.last Ξ.numIntervals)
    (Ξ.numBasis - 1)).mp heq.symm.le
  rw [IsOpen.prevCumMult_last hΞ] at hge
  omega

/-- Every basis index `j < Ξ.numBasis` of an open knot vector has nondegenerate support
`Ξ.expandedKnot j < Ξ.expandedKnot (j + Ξ.degree + 1)`. -/
theorem IsOpen.expandedKnot_lt_add_degree_add_one {Ξ : KnotVector} (hΞ : Ξ.IsOpen) {j : ℕ}
    (hj : j < Ξ.numBasis) :
    Ξ.expandedKnot j < Ξ.expandedKnot (j + Ξ.degree + 1) := by
  have hmono := Ξ.expandedKnot_monotone hΞ.isAdmissible
  refine lt_of_le_of_ne (hmono (by omega)) fun heq ↦ ?_
  have hj_lt_last : Ξ.expandedKnot j < Ξ.lastKnot :=
    (hmono (by omega : j ≤ Ξ.numBasis - 1)).trans_lt
      (IsOpen.expandedKnot_numBasis_sub_one_lt_lastKnot hΞ)
  have hex : ∃ b : Fin (Ξ.numIntervals + 1), Ξ.prevCumMult b ≤ j ∧ j < Ξ.cumMult b := by
    let S := Finset.univ.filter (fun b : Fin (Ξ.numIntervals + 1) ↦ j < Ξ.cumMult b)
    have hS : S.Nonempty := ⟨Fin.last Ξ.numIntervals, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      by rw [cumMult_last, hΞ.totalKnots_eq_numBasis_add]; omega⟩⟩
    let b := S.min' hS
    refine ⟨b, ?_, (Finset.mem_filter.mp (Finset.min'_mem S hS)).2⟩
    by_cases hb0 : b.val = 0
    · rw [show b = 0 from Fin.ext hb0, prevCumMult_zero]; omega
    · let e : Fin Ξ.numIntervals := ⟨b.val - 1, by omega⟩
      have he_succ : e.succ = b := by ext; simp [e]; omega
      have he_lt : e.castSucc < b := he_succ ▸ Fin.castSucc_lt_succ
      have hnot : e.castSucc ∉ S := fun hm ↦ not_le_of_gt he_lt (Finset.min'_le S _ hm)
      rw [← he_succ, prevCumMult_succ]
      exact Nat.le_of_not_lt fun hlt ↦ hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
  obtain ⟨b, hb_lo, hb_hi⟩ := hex
  have hkb : Ξ.expandedKnot j = Ξ.knot b := Ξ.expandedKnot_eq_of_mem_block hb_lo hb_hi
  have hb_last : b < Fin.last Ξ.numIntervals := by
    refine lt_of_le_of_ne (Fin.le_last b) fun hbl ↦ ?_
    rw [hbl, ← lastKnot_def] at hkb
    exact (ne_of_lt hj_lt_last) hkb
  have hlt_cum := (Ξ.expandedKnot_le_knot_iff hΞ.isAdmissible hb_last (j + Ξ.degree + 1)).mp
    (heq.symm.trans hkb).le
  have hm_le := hΞ.isAdmissible.mult_le b
  have hsum := Ξ.prevCumMult_add_mult b
  omega

/-- Every positive index `0 < j < Ξ.numBasis` of an open knot vector satisfies
`Ξ.expandedKnot j < Ξ.expandedKnot (j + Ξ.degree)`. -/
theorem IsOpen.expandedKnot_lt_add_degree_of_pos {Ξ : KnotVector} (hΞ : Ξ.IsOpen) {j : ℕ}
    (hj0 : 0 < j) (hj : j < Ξ.numBasis) :
    Ξ.expandedKnot j < Ξ.expandedKnot (j + Ξ.degree) := by
  have hmono := Ξ.expandedKnot_monotone hΞ.isAdmissible
  by_cases hj_le : j ≤ Ξ.degree
  · rw [IsOpen.expandedKnot_eq_firstKnot_of_le hΞ hj_le]
    exact (IsOpen.firstKnot_lt_expandedKnot_degree_add_one hΞ).trans_le (hmono (by omega))
  · refine lt_of_le_of_ne (hmono (by omega)) fun heq ↦ ?_
    have hj_lt_last : Ξ.expandedKnot j < Ξ.lastKnot :=
      (hmono (by omega : j ≤ Ξ.numBasis - 1)).trans_lt
        (IsOpen.expandedKnot_numBasis_sub_one_lt_lastKnot hΞ)
    let S := Finset.univ.filter (fun b : Fin (Ξ.numIntervals + 1) ↦ j < Ξ.cumMult b)
    have hS : S.Nonempty := ⟨Fin.last Ξ.numIntervals, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      by rw [cumMult_last, hΞ.totalKnots_eq_numBasis_add]; omega⟩⟩
    let b := S.min' hS
    have hb_hi : j < Ξ.cumMult b := (Finset.mem_filter.mp (Finset.min'_mem S hS)).2
    have hb0 : 0 < b.val := by
      by_contra h0
      have hb_eq : b = 0 := Fin.ext (Nat.eq_zero_of_not_pos h0)
      rw [hb_eq, cumMult_zero, hΞ.mult_zero] at hb_hi
      omega
    let e : Fin Ξ.numIntervals := ⟨b.val - 1, by omega⟩
    have he_succ : e.succ = b := by ext; simp [e]; omega
    have he_lt : e.castSucc < b := he_succ ▸ Fin.castSucc_lt_succ
    have hnot : e.castSucc ∉ S := fun hm ↦ not_le_of_gt he_lt (Finset.min'_le S _ hm)
    have hb_lo : Ξ.prevCumMult b ≤ j := by
      rw [← he_succ, prevCumMult_succ]
      exact Nat.le_of_not_lt fun hlt ↦ hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
    have hkb : Ξ.expandedKnot j = Ξ.knot b := Ξ.expandedKnot_eq_of_mem_block hb_lo hb_hi
    have hb_last : b < Fin.last Ξ.numIntervals := by
      refine lt_of_le_of_ne (Fin.le_last b) fun hbl ↦ ?_
      rw [hbl, ← lastKnot_def] at hkb
      exact (ne_of_lt hj_lt_last) hkb
    have hlt_cum := (Ξ.expandedKnot_le_knot_iff hΞ.isAdmissible hb_last (j + Ξ.degree)).mp
      (heq.symm.trans hkb).le
    have hm_le := hΞ.mult_interior_le hb0 hb_last
    have hsum := Ξ.prevCumMult_add_mult b
    omega

/-- Bi-infinite clamped knot sequence associated with `Ξ : KnotVector`:
`zKnot Ξ k = Ξ.expandedKnot (k + Ξ.degree).toNat`. -/
@[expose] def zKnot (Ξ : KnotVector) (k : ℤ) : ℝ :=
  Ξ.expandedKnot (k + (Ξ.degree : ℤ)).toNat

/-- Definitional formula for `PaperLib.BSpline.KnotVector.zKnot`. -/
theorem zKnot_def (Ξ : KnotVector) (k : ℤ) :
    zKnot Ξ k = Ξ.expandedKnot (k + (Ξ.degree : ℤ)).toNat := rfl

/-- Shifted index identity relating `zKnot Ξ` to `Ξ.expandedKnot`. -/
@[simp]
theorem zKnot_shift_eq (Ξ : KnotVector) (j : ℕ) :
    zKnot Ξ ((1 - (Ξ.degree : ℤ)) + (j : ℤ) - 1) = Ξ.expandedKnot j := by
  simp only [zKnot]
  congr 1
  omega

/-- Clamped knot-vector witness for `zKnot Ξ` whenever `Ξ` is open. -/
theorem isClampedKnotVector_zKnot {Ξ : KnotVector} (hΞ : Ξ.IsOpen) :
    IsClampedKnotVector (zKnot Ξ) Ξ.degree Ξ.numBasis Ξ.firstKnot Ξ.lastKnot := by
  have hpN := IsOpen.degree_add_one_le_numBasis hΞ
  refine (isClampedKnotVector_iff _ _ _ _ _).mpr ⟨hpN, IsOpen.firstKnot_lt_lastKnot hΞ,
    fun i j hij ↦ (Ξ.expandedKnot_monotone hΞ.isAdmissible) (by omega),
    fun k hk ↦ IsOpen.expandedKnot_eq_firstKnot_of_le hΞ (by
      have hk_le : k ≤ 0 := (Finset.mem_Icc.mp hk).2
      omega),
    ?_, ?_, fun k hk ↦ IsOpen.expandedKnot_eq_lastKnot_of_ge hΞ
      (by have hk_ge : (Ξ.numBasis : ℤ) - (Ξ.degree : ℤ) ≤ k := (Finset.mem_Icc.mp hk).1; omega)⟩
  · rw [zKnot, show (1 : ℤ) + (Ξ.degree : ℤ) = ((Ξ.degree + 1 : ℕ) : ℤ) by omega, Int.toNat_natCast]
    exact IsOpen.firstKnot_lt_expandedKnot_degree_add_one hΞ
  · rw [zKnot, show ((Ξ.numBasis : ℤ) - (Ξ.degree : ℤ) - 1 + (Ξ.degree : ℤ)).toNat =
        Ξ.numBasis - 1 by omega]
    exact IsOpen.expandedKnot_numBasis_sub_one_lt_lastKnot hΞ

/-- Right-clamped knot evaluation `Ξ.expandedKnot (Ξ.numBasis - 1 + 1) = Ξ.lastKnot` for an open
knot vector. -/
theorem IsOpen.expandedKnot_numBasis_eq_lastKnot {Ξ : KnotVector} (hΞ : Ξ.IsOpen) :
    Ξ.expandedKnot (Ξ.numBasis - 1 + 1) = Ξ.lastKnot := by
  have hp := IsOpen.numBasis_pos hΞ
  rw [show Ξ.numBasis - 1 + 1 = Ξ.numBasis by omega]
  exact IsOpen.expandedKnot_eq_lastKnot_of_ge hΞ le_rfl

/-- Bridge from `basisFun Ξ i x` to `BSpline.zBasis (zKnot Ξ)` away from `Ξ.lastKnot`. -/
theorem basisFun_eq_zBasis_of_ne_last {Ξ : KnotVector} (hΞ : Ξ.IsOpen)
    (i : Fin Ξ.numBasis) {x : ℝ} (hx : x ≠ Ξ.lastKnot) :
    basisFun Ξ i x = zBasis (zKnot Ξ) Ξ.degree ((1 - (Ξ.degree : ℤ)) + (i.val : ℤ)) x := by
  rw [basisFun_apply,
    clampedBasis_eq_basis_of_ne _ _ _ _
      ((IsOpen.expandedKnot_numBasis_eq_lastKnot hΞ).symm ▸ hx),
    zBasis_eq_basis_shift]
  simp_rw [zKnot_shift_eq]

/-- Global nonnegativity `0 ≤ basisFun Ξ i x` on an open knot vector. -/
theorem basisFun_nonneg {Ξ : KnotVector} (hΞ : Ξ.IsOpen) (i : Fin Ξ.numBasis) (x : ℝ) :
    0 ≤ basisFun Ξ i x := by
  rw [basisFun_apply]
  exact clampedBasis_nonneg (Ξ.expandedKnot_monotone hΞ.isAdmissible) _ _ _ _

/-- Global upper bound `basisFun Ξ i x ≤ 1` on an open knot vector. -/
theorem basisFun_le_one {Ξ : KnotVector} (hΞ : Ξ.IsOpen) (i : Fin Ξ.numBasis) (x : ℝ) :
    basisFun Ξ i x ≤ 1 := by
  rw [basisFun_apply]
  exact clampedBasis_le_one (Ξ.expandedKnot_monotone hΞ.isAdmissible) _ _ _ _

/-- **Closed-interval partition of unity**: on `Ξ.paramInterval`, the `Ξ.numBasis` clamped B-spline
basis functions sum to `1`. -/
theorem sum_basisFun_eq_one {Ξ : KnotVector} (hΞ : Ξ.IsOpen) {x : ℝ} (hx : x ∈ Ξ.paramInterval) :
    ∑ i : Fin Ξ.numBasis, basisFun Ξ i x = 1 := by
  have hpN := IsOpen.degree_add_one_le_numBasis hΞ
  have hkp := IsOpen.expandedKnot_eq_firstKnot_of_le hΞ le_rfl
  have hkn := IsOpen.expandedKnot_numBasis_eq_lastKnot hΞ
  have hlen : Ξ.numBasis = (Ξ.numBasis - 1) + 1 := by omega
  simp_rw [basisFun_apply]
  rw [paramInterval_def] at hx
  have hsum := sum_clampedBasis_eq_one (Ξ.expandedKnot_monotone hΞ.isAdmissible)
    (n := Ξ.numBasis - 1) (p := Ξ.degree) (by omega)
    (by rw [hkp, hkn]; exact IsOpen.firstKnot_lt_lastKnot hΞ) (by rwa [hkp, hkn])
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ clampedBasis Ξ.expandedKnot Ξ.degree
      (Ξ.numBasis - 1) i x) Ξ.numBasis, hlen]
  exact hsum

/-- Kronecker-delta evaluation at the left endpoint `Ξ.firstKnot`. -/
@[simp]
theorem basisFun_firstKnot {Ξ : KnotVector} (hΞ : Ξ.IsOpen) (i : Fin Ξ.numBasis) :
    basisFun Ξ i Ξ.firstKnot = if i.val = 0 then 1 else 0 := by
  rw [basisFun_eq_zBasis_of_ne_last hΞ i (ne_of_lt (IsOpen.firstKnot_lt_lastKnot hΞ))]
  have hcl := isClampedKnotVector_zKnot hΞ
  by_cases hi : i.val = 0
  · rw [ite_eq_left hi, hi]
    simp [zBasis_clamped_left_endpoint hcl]
  · rw [ite_eq_right hi]
    exact zBasis_clamped_left_endpoint_eq_zero_of_ne hcl (by omega)

/-- Kronecker-delta evaluation at the right endpoint `Ξ.lastKnot`. -/
@[simp]
theorem basisFun_lastKnot {Ξ : KnotVector} (hΞ : Ξ.IsOpen) (i : Fin Ξ.numBasis) :
    basisFun Ξ i Ξ.lastKnot = if i.val = Ξ.numBasis - 1 then 1 else 0 := by
  have hkp := IsOpen.expandedKnot_eq_firstKnot_of_le hΞ le_rfl
  have hkn := IsOpen.expandedKnot_numBasis_eq_lastKnot hΞ
  rw [basisFun_apply, ← hkn]
  exact clampedBasis_right (by rw [hkp, hkn]; exact IsOpen.firstKnot_lt_lastKnot hΞ) i.val

/-- Every basis function `basisFun Ξ i` of an open knot vector of degree `1 ≤ Ξ.degree` is
continuous on `Ξ.paramInterval`. -/
theorem continuousOn_basisFun {Ξ : KnotVector} (hΞ : Ξ.IsOpen) (hp : 1 ≤ Ξ.degree)
    (i : Fin Ξ.numBasis) :
    ContinuousOn (basisFun Ξ i) Ξ.paramInterval := by
  have hcl := isClampedKnotVector_zKnot hΞ
  intro x hx
  rw [paramInterval_def] at hx
  rcases eq_or_lt_of_le hx.2 with rfl | hx_lt
  · have hsub : Ξ.paramInterval ⊆ insert Ξ.lastKnot (Set.Iio Ξ.lastKnot) := by
      rw [paramInterval_def]
      intro y hy
      rcases eq_or_lt_of_le hy.2 with rfl | hlt
      · exact Or.inl rfl
      · exact Or.inr hlt
    refine ContinuousWithinAt.mono ?_ hsub
    rw [ContinuousWithinAt, nhdsWithin_insert, Filter.tendsto_sup]
    refine ⟨tendsto_pure_nhds _ _, ?_⟩
    have hlim : Filter.Tendsto
        (zBasis (zKnot Ξ) Ξ.degree ((1 - (Ξ.degree : ℤ)) + (i.val : ℤ)))
        (nhdsWithin Ξ.lastKnot (Set.Iio Ξ.lastKnot)) (nhds (basisFun Ξ i Ξ.lastKnot)) := by
      rw [basisFun_lastKnot hΞ i]
      by_cases hi : i.val = Ξ.numBasis - 1
      · have hpos := IsOpen.numBasis_pos hΞ
        rw [ite_eq_left hi, show (1 - (Ξ.degree : ℤ)) + (i.val : ℤ) =
            (Ξ.numBasis : ℤ) - (Ξ.degree : ℤ) by omega]
        exact tendsto_zBasis_clamped_right_endpoint hcl
      · rw [ite_eq_right hi]
        exact tendsto_zBasis_clamped_right_endpoint_eq_zero_of_ne hcl
          (by have := IsOpen.numBasis_pos hΞ; omega)
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact (basisFun_eq_zBasis_of_ne_last hΞ i (ne_of_lt hy)).symm
  · have heq : basisFun Ξ i =ᶠ[nhds x]
        zBasis (zKnot Ξ) Ξ.degree ((1 - (Ξ.degree : ℤ)) + (i.val : ℤ)) := by
      filter_upwards [Iio_mem_nhds hx_lt] with y hy
      exact basisFun_eq_zBasis_of_ne_last hΞ i (ne_of_lt hy)
    rcases eq_or_lt_of_le hx.1 with rfl | hx_gt
    · have hcont : ContinuousWithinAt
          (zBasis (zKnot Ξ) Ξ.degree ((1 - (Ξ.degree : ℤ)) + (i.val : ℤ)))
          (Set.Ici Ξ.firstKnot) Ξ.firstKnot := continuousWithinAt_Ici_zBasis _ _ _ _
      have hcw : ContinuousWithinAt (basisFun Ξ i) (Set.Ici Ξ.firstKnot) Ξ.firstKnot :=
        hcont.congr_of_eventuallyEq (heq.filter_mono nhdsWithin_le_nhds)
          (basisFun_eq_zBasis_of_ne_last hΞ i (ne_of_lt hx_lt))
      refine hcw.mono ?_
      rw [paramInterval_def]
      exact fun _ hy ↦ hy.1
    · refine (ContinuousAt.congr ?_ heq.symm).continuousWithinAt
      refine continuousAt_zBasis_of_no_mult hcl.monotone Ξ.degree x (fun m ⟨hm1, hm2⟩ ↦ ?_) _
      have hm_pos : 0 < m := by
        by_contra hle
        push Not at hle
        have h0 := hcl.eval_zero
        have hle' : zKnot Ξ m ≤ Ξ.firstKnot := h0 ▸ hcl.monotone hle
        linarith
      have hidx_pos : 0 < (m + (Ξ.degree : ℤ)).toNat := by omega
      have hidx_lt : (m + (Ξ.degree : ℤ)).toNat < Ξ.numBasis := by
        by_contra hge
        have hlast := IsOpen.expandedKnot_eq_lastKnot_of_ge hΞ (not_lt.mp hge)
        rw [zKnot] at hm1
        linarith
      have hlt_deg := IsOpen.expandedKnot_lt_add_degree_of_pos hΞ hidx_pos hidx_lt
      rw [zKnot] at hm1 hm2
      rw [show (m + (Ξ.degree : ℤ) + (Ξ.degree : ℤ)).toNat =
          (m + (Ξ.degree : ℤ)).toNat + Ξ.degree by omega] at hm2
      linarith

/-- Positivity characterization on `Ξ.paramInterval` for the left-boundary basis function
(`i.val = 0`) when `1 ≤ Ξ.degree`. -/
theorem basisFun_pos_iff_of_eq_zero {Ξ : KnotVector} (hΞ : Ξ.IsOpen) (hp : 1 ≤ Ξ.degree)
    {i : Fin Ξ.numBasis} (hi : i.val = 0) {x : ℝ} (hx : x ∈ Ξ.paramInterval) :
    0 < basisFun Ξ i x ↔ x ∈ Set.Ico Ξ.firstKnot (Ξ.expandedKnot (Ξ.degree + 1)) := by
  have hpN := IsOpen.degree_add_one_le_numBasis hΞ
  rw [paramInterval_def] at hx
  rcases eq_or_lt_of_le hx.2 with rfl | hx_lt
  · rw [basisFun_lastKnot hΞ i, ite_eq_right (by omega)]
    have hle : Ξ.expandedKnot (Ξ.degree + 1) ≤ Ξ.lastKnot := by
      rw [← IsOpen.expandedKnot_eq_lastKnot_of_ge hΞ le_rfl]
      exact (Ξ.expandedKnot_monotone hΞ.isAdmissible) hpN
    exact ⟨fun h ↦ absurd h (lt_irrefl 0), fun h ↦ absurd h.2 (not_lt_of_ge hle)⟩
  · rcases eq_or_lt_of_le hx.1 with rfl | hx_gt
    · rw [basisFun_firstKnot hΞ i, ite_eq_left hi]
      exact ⟨fun _ ↦ ⟨le_rfl, IsOpen.firstKnot_lt_expandedKnot_degree_add_one hΞ⟩,
        fun _ ↦ zero_lt_one⟩
    · rw [basisFun_apply, clampedBasis_eq_basis_of_lt _ _ _ _
        ((IsOpen.expandedKnot_numBasis_eq_lastKnot hΞ).symm ▸ hx_lt), hi]
      have hk0 : Ξ.expandedKnot 0 = Ξ.firstKnot :=
        IsOpen.expandedKnot_eq_firstKnot_of_le hΞ (by omega)
      refine ⟨fun hpos ↦ ?_, fun hmem ↦ basis_pos_of_monotone_mem_Ioo
        (Ξ.expandedKnot_monotone hΞ.isAdmissible) Ξ.degree 0
        ⟨hk0.symm ▸ hx_gt, by simpa using hmem.2⟩⟩
      have hmem := mem_Ico_of_basis_ne_zero (Ξ.expandedKnot_monotone hΞ.isAdmissible)
        (ne_of_gt hpos)
      exact ⟨hx.1, by simpa using hmem.2⟩

/-- Positivity characterization on `Ξ.paramInterval` for every interior basis function
(`0 < i.val < Ξ.numBasis - 1`). -/
theorem basisFun_pos_iff_of_interior {Ξ : KnotVector} (hΞ : Ξ.IsOpen)
    {i : Fin Ξ.numBasis} (hi0 : 0 < i.val) (hi1 : i.val < Ξ.numBasis - 1) {x : ℝ}
    (hx : x ∈ Ξ.paramInterval) :
    0 < basisFun Ξ i x ↔
      x ∈ Set.Ioo (Ξ.expandedKnot i.val) (Ξ.expandedKnot (i.val + Ξ.degree + 1)) := by
  rw [paramInterval_def] at hx
  rcases eq_or_lt_of_le hx.2 with rfl | hx_lt
  · rw [basisFun_lastKnot hΞ i, ite_eq_right (by omega)]
    have hle : Ξ.expandedKnot (i.val + Ξ.degree + 1) ≤ Ξ.lastKnot := by
      rcases le_or_gt (i.val + Ξ.degree + 1) Ξ.numBasis with h | h
      · rw [← IsOpen.expandedKnot_eq_lastKnot_of_ge hΞ le_rfl]
        exact (Ξ.expandedKnot_monotone hΞ.isAdmissible) h
      · exact (IsOpen.expandedKnot_eq_lastKnot_of_ge hΞ h.le).le
    exact ⟨fun h ↦ absurd h (lt_irrefl 0), fun h ↦ absurd h.2 (not_lt_of_ge hle)⟩
  · rw [basisFun_apply, clampedBasis_eq_basis_of_lt _ _ _ _
      ((IsOpen.expandedKnot_numBasis_eq_lastKnot hΞ).symm ▸ hx_lt)]
    refine ⟨fun hpos ↦ ?_,
      basis_pos_of_monotone_mem_Ioo (Ξ.expandedKnot_monotone hΞ.isAdmissible) Ξ.degree i.val⟩
    have hmem := mem_Ico_of_basis_ne_zero (Ξ.expandedKnot_monotone hΞ.isAdmissible) (ne_of_gt hpos)
    refine ⟨lt_of_le_of_ne hmem.1 fun heq ↦ ?_, hmem.2⟩
    subst heq
    have hkeq := knot_add_eq_of_basis_left_ne_zero (Ξ.expandedKnot_monotone hΞ.isAdmissible)
      (ne_of_gt hpos)
    exact (ne_of_lt (IsOpen.expandedKnot_lt_add_degree_of_pos hΞ hi0 i.isLt)) hkeq.symm

/-- Positivity characterization on `Ξ.paramInterval` for the right-boundary basis function
(`i.val = Ξ.numBasis - 1`) when `1 ≤ Ξ.degree`. -/
theorem basisFun_pos_iff_of_eq_last {Ξ : KnotVector} (hΞ : Ξ.IsOpen) (hp : 1 ≤ Ξ.degree)
    {i : Fin Ξ.numBasis} (hi : i.val = Ξ.numBasis - 1) {x : ℝ} (hx : x ∈ Ξ.paramInterval) :
    0 < basisFun Ξ i x ↔ x ∈ Set.Ioc (Ξ.expandedKnot (Ξ.numBasis - 1)) Ξ.lastKnot := by
  have hpN := IsOpen.degree_add_one_le_numBasis hΞ
  rw [paramInterval_def] at hx
  rcases eq_or_lt_of_le hx.2 with rfl | hx_lt
  · rw [basisFun_lastKnot hΞ i, ite_eq_left hi]
    exact ⟨fun _ ↦ ⟨IsOpen.expandedKnot_numBasis_sub_one_lt_lastKnot hΞ, le_rfl⟩,
      fun _ ↦ zero_lt_one⟩
  · have hkr : Ξ.expandedKnot (Ξ.numBasis - 1 + Ξ.degree + 1) = Ξ.lastKnot :=
      IsOpen.expandedKnot_eq_lastKnot_of_ge hΞ (by omega)
    rw [basisFun_apply, clampedBasis_eq_basis_of_lt _ _ _ _
      ((IsOpen.expandedKnot_numBasis_eq_lastKnot hΞ).symm ▸ hx_lt), hi]
    refine ⟨fun hpos ↦ ?_, fun hmem ↦ basis_pos_of_monotone_mem_Ioo
      (Ξ.expandedKnot_monotone hΞ.isAdmissible) Ξ.degree (Ξ.numBasis - 1)
      ⟨hmem.1, hkr.symm ▸ hx_lt⟩⟩
    have hmem := mem_Ico_of_basis_ne_zero (Ξ.expandedKnot_monotone hΞ.isAdmissible) (ne_of_gt hpos)
    refine ⟨lt_of_le_of_ne hmem.1 fun heq ↦ ?_, hx_lt.le⟩
    subst heq
    have hkeq := knot_add_eq_of_basis_left_ne_zero (Ξ.expandedKnot_monotone hΞ.isAdmissible)
      (ne_of_gt hpos)
    exact (ne_of_lt (IsOpen.expandedKnot_lt_add_degree_of_pos hΞ (by omega) (by omega))) hkeq.symm

/-- Linear independence of the restricted B-spline basis functions on `Ξ.paramInterval`. -/
theorem linearIndependent_basisFun_restrict {Ξ : KnotVector} (hΞ : Ξ.IsOpen) :
    LinearIndependent ℝ
      (fun i : Fin Ξ.numBasis ↦ Set.domRestrict Ξ.paramInterval (basisFun Ξ i)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hcl := isClampedKnotVector_zKnot hΞ
  have hsupp : ∀ j ∈ Finset.Icc (1 - (Ξ.degree : ℤ)) ((Ξ.numBasis : ℤ) - (Ξ.degree : ℤ)),
      zKnot Ξ (j - 1) < zKnot Ξ (j + (Ξ.degree : ℤ)) := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    let idx : ℕ := (j - 1 + (Ξ.degree : ℤ)).toNat
    have hidx : idx < Ξ.numBasis := by dsimp [idx]; omega
    have hlt := IsOpen.expandedKnot_lt_add_degree_add_one hΞ hidx
    simpa [zKnot, idx, show (j + (Ξ.degree : ℤ) + (Ξ.degree : ℤ)).toNat =
      (j - 1 + (Ξ.degree : ℤ)).toNat + Ξ.degree + 1 by omega] using hlt
  let cz : ℤ → ℝ := fun j ↦
    if hj : 0 ≤ j - (1 - (Ξ.degree : ℤ)) ∧ (j - (1 - (Ξ.degree : ℤ))).toNat < Ξ.numBasis then
      c ⟨(j - (1 - (Ξ.degree : ℤ))).toNat, hj.2⟩
    else 0
  have hzero := eq_zero_of_sum_zBasis_clamped_eq_zero hcl hsupp cz fun x hx ↦ by
    have hx_mem : x ∈ Ξ.paramInterval := by
      rw [paramInterval_def]; exact ⟨hx.1, hx.2.le⟩
    have hval := congrFun hc ⟨x, hx_mem⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hval
    rw [← hval]
    symm
    refine Finset.sum_bij (fun (i : Fin Ξ.numBasis) _ ↦ (1 - (Ξ.degree : ℤ)) + (i.val : ℤ))
      (fun i _ ↦ Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      (fun _ _ _ _ h ↦ Fin.ext (by omega))
      (fun j hj ↦ ?_)
      (fun i _ ↦ ?_)
    · rw [Finset.mem_Icc] at hj
      refine ⟨⟨(j - (1 - (Ξ.degree : ℤ))).toNat, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩
    · dsimp only [cz]
      have hcond : 0 ≤ (1 - (Ξ.degree : ℤ)) + (i.val : ℤ) - (1 - (Ξ.degree : ℤ)) ∧
          ((1 - (Ξ.degree : ℤ)) + (i.val : ℤ) - (1 - (Ξ.degree : ℤ))).toNat < Ξ.numBasis :=
        ⟨by omega, by simp⟩
      rw [dite_eq_left hcond, ← basisFun_eq_zBasis_of_ne_last hΞ i (ne_of_lt hx.2)]
      have hc_eq : c ⟨((1 - (Ξ.degree : ℤ)) + (i.val : ℤ) - (1 - (Ξ.degree : ℤ))).toNat,
          hcond.2⟩ = c i := by
        congr 1; ext; simp
      rw [hc_eq, Set.domRestrict_apply]
  intro i
  have hi := hzero ((1 - (Ξ.degree : ℤ)) + (i.val : ℤ)) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  dsimp only [cz] at hi
  have hcond : 0 ≤ (1 - (Ξ.degree : ℤ)) + (i.val : ℤ) - (1 - (Ξ.degree : ℤ)) ∧
      ((1 - (Ξ.degree : ℤ)) + (i.val : ℤ) - (1 - (Ξ.degree : ℤ))).toNat < Ξ.numBasis :=
    ⟨by omega, by simp⟩
  rw [dite_eq_left hcond] at hi
  have hc_eq : c ⟨((1 - (Ξ.degree : ℤ)) + (i.val : ℤ) - (1 - (Ξ.degree : ℤ))).toNat,
      hcond.2⟩ = c i := by
    congr 1; ext; simp
  exact hc_eq ▸ hi

/-- Interval integrability of `basisFun Ξ i` on any compact interval. -/
theorem intervalIntegrable_basisFun {Ξ : KnotVector} (hΞ : Ξ.IsOpen) (i : Fin Ξ.numBasis)
    (a b : ℝ) :
    IntervalIntegrable (basisFun Ξ i) MeasureTheory.volume a b := by
  rw [basisFun_def]
  exact intervalIntegrable_clampedBasis (Ξ.expandedKnot_monotone hΞ.isAdmissible) _ _ _ a b

/-- **Exact B-spline integral formula** on `[Ξ.firstKnot, Ξ.lastKnot]`. -/
theorem integral_basisFun_eq {Ξ : KnotVector} (hΞ : Ξ.IsOpen) (i : Fin Ξ.numBasis) :
    ∫ x in Ξ.firstKnot..Ξ.lastKnot, basisFun Ξ i x =
      (Ξ.expandedKnot (i.val + Ξ.degree + 1) - Ξ.expandedKnot i.val) / ((Ξ.degree : ℝ) + 1) := by
  have hpN := IsOpen.degree_add_one_le_numBasis hΞ
  have hkp := IsOpen.expandedKnot_eq_firstKnot_of_le hΞ le_rfl
  have hkn := IsOpen.expandedKnot_numBasis_eq_lastKnot hΞ
  simp_rw [basisFun_apply]
  rw [← hkp, ← hkn]
  have hint := integral_clampedBasis_eq (Ξ.expandedKnot_monotone hΞ.isAdmissible)
    (n := Ξ.numBasis - 1) (p := Ξ.degree) (m := i.val) (by omega) (by omega)
    (fun j hj ↦ by rw [hkp]; exact IsOpen.expandedKnot_eq_firstKnot_of_le hΞ hj)
    (fun j hj1 _ ↦ by rw [hkn]; exact IsOpen.expandedKnot_eq_lastKnot_of_ge hΞ (by omega))
  simpa [Nat.cast_add, Nat.cast_one] using hint

/-- Strict positivity of the integral of every basis function `basisFun Ξ i` over
`[Ξ.firstKnot, Ξ.lastKnot]`. -/
theorem integral_basisFun_pos {Ξ : KnotVector} (hΞ : Ξ.IsOpen) (i : Fin Ξ.numBasis) :
    0 < ∫ x in Ξ.firstKnot..Ξ.lastKnot, basisFun Ξ i x := by
  rw [integral_basisFun_eq hΞ i]
  exact div_pos (sub_pos.mpr (IsOpen.expandedKnot_lt_add_degree_add_one hΞ i.isLt)) (by positivity)

end KnotVector

end PaperLib.BSpline
