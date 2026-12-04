/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.FixedTimeDifferentiator.Defs

import PaperLib.Analysis.ODE.Caratheodory
import PaperLib.Analysis.ODE.SqrtDissipation
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli

/-!
# Levant Higher-Order Sliding-Mode Filippov Existence and Regularized Nonlinearities

General analytical regularization tools, compact-interval Arzelà–Ascoli extraction, and finite-
and infinite-horizon Filippov existence for the canonical $m$-th order Levant higher-order
sliding-mode differentiator differential inclusion in `PaperLib.ODE`, proved under standard Lean
axioms:

1. **Regularized sublinear signed powers and saturation signum** (`PaperLib.ODE.regSignedRpow`,
   `PaperLib.ODE.satSgn`):
   smoothing the sublinear signed power `PaperLib.ODE.signedRpow q` (`0 < q < 1`) via
   `u * (max ε |u|) ^ (q - 1)` and the discontinuous signum via piecewise-linear saturation
   `max (-1) (min 1 (x / ε))` yields globally Lipschitz continuous approximations with uniform
   `O(ε ^ q)` accuracy and `ε`-independent linear growth.
2. **Compact-interval Arzelà–Ascoli extraction**
   (`PaperLib.ODE.exists_subseq_tendstoUniformlyOn_Icc`):
   any sequence of uniformly `M`-Lipschitz curves mapping `[a, b]` into a compact subset `K` of a
   normed additive commutative group admits a uniformly convergent subsequence whose limit is
   `M`-Lipschitz and remains in `K`.
3. **Canonical Levant sliding-mode differential inclusion and Filippov existence**
   (`PaperLib.ODE.levantDifferentiatorField`, `PaperLib.ODE.exists_levantDifferentiatorSolOn`,
   `PaperLib.ODE.exists_levantDifferentiatorSolFrom`):
   forward $L^1$-Grönwall bounds on Carathéodory–Lipschitz regularizations, Arzelà–Ascoli
   extraction, Lebesgue-point slope passing, and unit-step concatenation yield Filippov solutions
   on compact intervals `[a, b]` and half-lines `[t₀, ∞)` for arbitrary measurable locally bounded
   inputs `yHat`.
4. **Post-switching bridge to `ODE.uniformDifferentiatorField`**
   (`PaperLib.ODE.uniformDifferentiatorField_eq_levantDifferentiatorField_of_gt`,
   `PaperLib.ODE.isNonautDiffInclusionSolOn_uniformDifferentiatorField_of_levant`,
   `PaperLib.ODE.isNonautDiffInclusionSolFrom_uniformDifferentiatorField_of_levant`):
   for `t > Tu`, `ODE.uniformDifferentiatorField` coincides with
   `PaperLib.ODE.levantDifferentiatorField`, lifting Levant Filippov solutions on `[a, b]`
   (`Tu ≤ a`) and `[Tu, ∞)` directly to `ODE.uniformDifferentiatorField`.

## Main declarations

- `PaperLib.ODE.regSignedRpow`, `PaperLib.ODE.regSignedRpow_def`,
  `PaperLib.ODE.continuous_regSignedRpow`, `PaperLib.ODE.regSignedRpow_neg`,
  `PaperLib.ODE.regSignedRpow_eq_signedRpow_of_le`,
  `PaperLib.ODE.abs_regSignedRpow_sub_signedRpow_le`,
  `PaperLib.ODE.abs_regSignedRpow_le_abs_add_one`,
  `PaperLib.ODE.abs_regSignedRpow_sub_le`, `PaperLib.ODE.lipschitzWith_regSignedRpow`.
- `PaperLib.ODE.satSgn`, `PaperLib.ODE.satSgn_def`, `PaperLib.ODE.continuous_satSgn`,
  `PaperLib.ODE.abs_satSgn_le_one`, `PaperLib.ODE.satSgn_neg`,
  `PaperLib.ODE.satSgn_eq_one_of_le`, `PaperLib.ODE.satSgn_eq_neg_one_of_le`,
  `PaperLib.ODE.abs_satSgn_sub_le`, `PaperLib.ODE.lipschitzWith_satSgn`.
- `PaperLib.ODE.exists_subseq_tendstoUniformlyOn_Icc`.
- `PaperLib.ODE.levantDifferentiatorField`, `PaperLib.ODE.levantDifferentiatorField_def`,
  `PaperLib.ODE.mem_levantDifferentiatorField_iff`,
  `PaperLib.ODE.levantDifferentiatorField_nonempty`,
  `PaperLib.ODE.convex_levantDifferentiatorField`,
  `PaperLib.ODE.exists_levantDifferentiatorSolOn`,
  `PaperLib.ODE.exists_levantDifferentiatorSolFrom`.
- `PaperLib.ODE.uniformDifferentiatorField_eq_levantDifferentiatorField_of_gt`,
  `PaperLib.ODE.isNonautDiffInclusionSolOn_uniformDifferentiatorField_of_levant`,
  `PaperLib.ODE.isNonautDiffInclusionSolFrom_uniformDifferentiatorField_of_levant`.

## References

- A. Levant, *Higher-order sliding modes, differentiation and output-feedback control*,
  Internat. J. Control 76 (2003), no. 9–10, 924–941.
- A. F. Filippov, *Differential Equations with Discontinuous Righthand Sides*, Mathematics and its
  Applications, vol. 18, Kluwer Academic Publishers, Dordrecht, 1988.
- M. T. Angulo, J. A. Moreno, and L. Fridman, *Robust exact uniformly convergent arbitrary order
  differentiator*, Automatica J. IFAC 49 (2013), no. 8, 2489–2495.
-/

public section

open Filter Function intervalIntegral MeasureTheory Metric ODE Set
open scoped BoundedContinuousFunction NNReal Topology

namespace PaperLib.ODE

/-! ## 1. Regularized Sublinear Signed Power, Saturation Signum, and Compactness Helpers -/

section RegularizedNonlinearities

private lemma ae_ne_point (c a b : ℝ) : ∀ᵐ t ∂(volume.restrict (Icc a b)), t ≠ c :=
  (ae_restrict_iff' measurableSet_Icc).mpr <|
    (show ∀ᵐ t : ℝ, t ≠ c by simp [ae_iff, measure_singleton]).mono fun _ h _ ↦ h

private lemma abs_max_sub_max_le (c x y : ℝ) : |max c x - max c y| ≤ |x - y| := by
  rw [abs_le]; have hxy := abs_le.mp (le_rfl : |x - y| ≤ |x - y|)
  rcases le_total c x with hx | hx <;> rcases le_total c y with hy | hy
  · simp only [max_eq_right hx, max_eq_right hy]; exact hxy
  · rw [max_eq_right hx, max_eq_left hy]; constructor <;> linarith [abs_nonneg (x - y)]
  · rw [max_eq_left hx, max_eq_right hy]; constructor <;> linarith [abs_nonneg (x - y)]
  · rw [max_eq_left hx, max_eq_left hy, sub_self]; constructor <;> linarith [abs_nonneg (x - y)]

private lemma abs_min_sub_min_le (c x y : ℝ) : |min c x - min c y| ≤ |x - y| := by
  have h1 : min c x = -max (-c) (-x) := (le_total c x).elim
    (fun h ↦ by rw [min_eq_left h, max_eq_left (neg_le_neg h), neg_neg])
    (fun h ↦ by rw [min_eq_right h, max_eq_right (neg_le_neg h), neg_neg])
  have h2 : min c y = -max (-c) (-y) := (le_total c y).elim
    (fun h ↦ by rw [min_eq_left h, max_eq_left (neg_le_neg h), neg_neg])
    (fun h ↦ by rw [min_eq_right h, max_eq_right (neg_le_neg h), neg_neg])
  rw [h1, h2, show -max (-c) (-x) - -max (-c) (-y) = -(max (-c) (-x) - max (-c) (-y)) by ring,
    abs_neg]
  exact (abs_max_sub_max_le (-c) (-x) (-y)).trans_eq
    (by rw [show -x - -y = -(x - y) by ring, abs_neg])

private lemma lipschitz_of_split_point {f : ℝ → ℝ} {c K : ℝ}
    (hle : ∀ x y, x ≤ c → y ≤ c → |f x - f y| ≤ K * |x - y|)
    (hge : ∀ x y, c ≤ x → c ≤ y → |f x - f y| ≤ K * |x - y|) :
    ∀ x y : ℝ, |f x - f y| ≤ K * |x - y| := by
  have hord : ∀ x y, x ≤ y → |f x - f y| ≤ K * |x - y| := fun x y hxy ↦ by
    rcases le_total y c with hyc | hcy
    · exact hle x y (hxy.trans hyc) hyc
    · rcases le_total c x with hcx | hxc
      · exact hge x y hcx hcy
      · have h1 := hle x c hxc le_rfl
        have h2 := hge c y le_rfl hcy
        rw [abs_of_nonpos (sub_nonpos.mpr hxc)] at h1
        rw [abs_of_nonpos (sub_nonpos.mpr hcy)] at h2
        rw [abs_of_nonpos (sub_nonpos.mpr hxy)]
        calc |f x - f y| = |(f x - f c) + (f c - f y)| := by ring_nf
          _ ≤ |f x - f c| + |f c - f y| := abs_add_le _ _
          _ ≤ K * -(x - c) + K * -(c - y) := add_le_add h1 h2
          _ = K * -(x - y) := by ring
  intro x y
  rcases le_total x y with hxy | hyx
  · exact hord x y hxy
  · rw [abs_sub_comm, abs_sub_comm x y]; exact hord y x hyx

/-- Regularized signed power $u \mapsto u \cdot \max(\varepsilon, |u|)^{q - 1}$, coinciding with
`PaperLib.ODE.signedRpow q u` for $|u| \ge \varepsilon$ and linear on
$[-\varepsilon, \varepsilon]$. -/
@[expose] noncomputable def regSignedRpow (q ε u : ℝ) : ℝ :=
  u * (max ε |u|) ^ (q - 1)

/-- Definitional unfolding of `PaperLib.ODE.regSignedRpow`. -/
theorem regSignedRpow_def (q ε u : ℝ) :
    regSignedRpow q ε u = u * (max ε |u|) ^ (q - 1) := rfl

/-- Continuity of `PaperLib.ODE.regSignedRpow q ε` on `ℝ` for `0 < ε`. -/
theorem continuous_regSignedRpow (q : ℝ) {ε : ℝ} (hε : 0 < ε) :
    Continuous (regSignedRpow q ε) := by
  have hpos : ∀ u : ℝ, max ε |u| ≠ 0 := fun u ↦ (lt_of_lt_of_le hε (le_max_left _ _)).ne'
  exact continuous_id.mul
    ((continuous_const.max continuous_abs).rpow_const fun u ↦ Or.inl (hpos u))

/-- Oddness of `PaperLib.ODE.regSignedRpow q ε`. -/
@[simp] theorem regSignedRpow_neg (q ε u : ℝ) :
    regSignedRpow q ε (-u) = -regSignedRpow q ε u := by
  simp [regSignedRpow, abs_neg, neg_mul]

/-- Outside `(-ε, ε)`, `PaperLib.ODE.regSignedRpow q ε` coincides with
`PaperLib.ODE.signedRpow q`. -/
theorem regSignedRpow_eq_signedRpow_of_le {q ε u : ℝ} (hq0 : 0 < q) (hε : 0 < ε)
    (hu : ε ≤ |u|) : regSignedRpow q ε u = signedRpow q u := by
  have hu_ne : u ≠ 0 := abs_pos.mp (hε.trans_le hu)
  rw [regSignedRpow, max_eq_right hu]
  rcases lt_trichotomy u 0 with hneg | rfl | hpos
  · rw [abs_of_neg hneg, signedRpow_of_neg hneg]
    calc u * (-u) ^ (q - 1) = -((-u) * (-u) ^ (q - 1)) := by ring
      _ = -((-u) ^ q) := by
          rw [← Real.rpow_one_add' (neg_pos.mpr hneg).le (by linarith),
            show 1 + (q - 1) = q by ring]
  · exact absurd rfl hu_ne
  · rw [abs_of_pos hpos, signedRpow_of_pos hpos,
      ← Real.rpow_one_add' hpos.le (by linarith), show 1 + (q - 1) = q by ring]

/-- Global uniform approximation bound `|regSignedRpow q ε u - signedRpow q u| ≤ 2 * ε ^ q`
for `0 < q` and `0 < ε`. -/
theorem abs_regSignedRpow_sub_signedRpow_le {q ε : ℝ} (hq0 : 0 < q) (hε : 0 < ε) (u : ℝ) :
    |regSignedRpow q ε u - signedRpow q u| ≤ 2 * ε ^ q := by
  rcases le_or_gt ε |u| with hge | hlt
  · rw [regSignedRpow_eq_signedRpow_of_le hq0 hε hge, sub_self, abs_zero]
    positivity
  · have h1 : |regSignedRpow q ε u| ≤ ε ^ q := by
      rw [regSignedRpow, max_eq_left hlt.le, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hε _)]
      calc |u| * ε ^ (q - 1) ≤ ε * ε ^ (q - 1) :=
            mul_le_mul_of_nonneg_right hlt.le (Real.rpow_nonneg hε.le _)
        _ = ε ^ q := by
            rw [← Real.rpow_one_add' hε.le (by linarith), show 1 + (q - 1) = q by ring]
    have h2 : |signedRpow q u| ≤ ε ^ q := by
      rw [abs_signedRpow hq0]
      exact Real.rpow_le_rpow (abs_nonneg u) hlt.le hq0.le
    have htri := abs_add_le (regSignedRpow q ε u) (-signedRpow q u)
    rw [← sub_eq_add_neg, abs_neg] at htri
    linarith

/-- Uniform linear growth bound `|regSignedRpow q ε u| ≤ |u| + 1` for `0 < q < 1` and
`0 < ε ≤ 1`. -/
theorem abs_regSignedRpow_le_abs_add_one {q ε : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (u : ℝ) :
    |regSignedRpow q ε u| ≤ |u| + 1 := by
  rcases le_or_gt ε |u| with hge | hlt
  · rw [regSignedRpow_eq_signedRpow_of_le hq0 hε hge, abs_signedRpow hq0]
    rcases le_or_gt |u| 1 with hu1 | hu1
    · exact (Real.rpow_le_one (abs_nonneg u) hu1 hq0.le).trans (by linarith [abs_nonneg u])
    · exact (Real.rpow_le_rpow_of_exponent_le hu1.le hq1.le).trans
        (by rw [Real.rpow_one]; linarith)
  · rw [regSignedRpow, max_eq_left hlt.le, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hε _)]
    have h1 : |u| * ε ^ (q - 1) ≤ ε ^ q := by
      calc |u| * ε ^ (q - 1) ≤ ε * ε ^ (q - 1) :=
            mul_le_mul_of_nonneg_right hlt.le (Real.rpow_nonneg hε.le _)
        _ = ε ^ q := by
            rw [← Real.rpow_one_add' hε.le (by linarith), show 1 + (q - 1) = q by ring]
    have h2 : ε ^ q ≤ 1 := Real.rpow_le_one hε.le hε1 hq0.le
    linarith [abs_nonneg u]

/-- Global Lipschitz bound `|regSignedRpow q ε x - regSignedRpow q ε y| ≤ ε ^ (q - 1) * |x - y|`
for `0 < q < 1` and `0 < ε`. -/
theorem abs_regSignedRpow_sub_le {q ε : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hε : 0 < ε)
    (x y : ℝ) : |regSignedRpow q ε x - regSignedRpow q ε y| ≤ ε ^ (q - 1) * |x - y| := by
  have hge_ε : ∀ u₁ u₂ : ℝ, ε ≤ u₁ → ε ≤ u₂ →
      |regSignedRpow q ε u₁ - regSignedRpow q ε u₂| ≤ ε ^ (q - 1) * |u₁ - u₂| := by
    intro u₁ u₂ hu₁ hu₂
    have heq : ∀ u ≥ ε, regSignedRpow q ε u = u ^ q := fun u hu ↦ by
      have hu_pos : 0 < u := hε.trans_le hu
      rw [regSignedRpow_eq_signedRpow_of_le hq0 hε (hu.trans_eq (abs_of_pos hu_pos).symm),
        signedRpow_of_pos hu_pos]
    rw [heq u₁ hu₁, heq u₂ hu₂]
    simpa only [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun u : ℝ ↦ u ^ q) (f' := fun u : ℝ ↦ q * u ^ (q - 1)) (s := Ici ε)
      (fun u hu ↦ (Real.hasDerivAt_rpow_const (p := q)
        (Or.inl (hε.trans_le hu).ne')).hasDerivWithinAt)
      (fun u hu ↦ by
        have hu_pos : 0 < u := hε.trans_le hu
        rw [Real.norm_eq_abs, abs_of_pos (mul_pos hq0 (Real.rpow_pos_of_pos hu_pos _))]
        have hpow_le : u ^ (q - 1) ≤ ε ^ (q - 1) := by
          rw [show q - 1 = -(1 - q) by ring, Real.rpow_neg hu_pos.le, Real.rpow_neg hε.le]
          exact inv_anti₀ (Real.rpow_pos_of_pos hε _)
            (Real.rpow_le_rpow hε.le hu (sub_pos.mpr hq1).le)
        calc q * u ^ (q - 1) ≤ 1 * u ^ (q - 1) :=
              mul_le_mul_of_nonneg_right hq1.le (Real.rpow_nonneg hu_pos.le _)
          _ ≤ ε ^ (q - 1) := by linarith)
      (convex_Ici ε) hu₂ hu₁
  have hmid : ∀ u₁ u₂ : ℝ, -ε ≤ u₁ → u₁ ≤ ε → -ε ≤ u₂ → u₂ ≤ ε →
      |regSignedRpow q ε u₁ - regSignedRpow q ε u₂| ≤ ε ^ (q - 1) * |u₁ - u₂| := by
    intro u₁ u₂ hu₁a hu₁b hu₂a hu₂b
    have h1 : |u₁| ≤ ε := abs_le.mpr ⟨hu₁a, hu₁b⟩
    have h2 : |u₂| ≤ ε := abs_le.mpr ⟨hu₂a, hu₂b⟩
    rw [regSignedRpow, regSignedRpow, max_eq_left h1, max_eq_left h2,
      show u₁ * ε ^ (q - 1) - u₂ * ε ^ (q - 1) = ε ^ (q - 1) * (u₁ - u₂) by ring,
      abs_mul, abs_of_pos (Real.rpow_pos_of_pos hε _)]
  have hle_negε : ∀ u₁ u₂ : ℝ, u₁ ≤ -ε → u₂ ≤ -ε →
      |regSignedRpow q ε u₁ - regSignedRpow q ε u₂| ≤ ε ^ (q - 1) * |u₁ - u₂| := by
    intro u₁ u₂ hu₁ hu₂
    have h := hge_ε (-u₁) (-u₂) (by linarith) (by linarith)
    rwa [regSignedRpow_neg, regSignedRpow_neg,
      show -regSignedRpow q ε u₁ - -regSignedRpow q ε u₂ =
        -(regSignedRpow q ε u₁ - regSignedRpow q ε u₂) by ring,
      show -u₁ - -u₂ = -(u₁ - u₂) by ring, abs_neg, abs_neg] at h
  have hge_negε : ∀ u₁ u₂ : ℝ, -ε ≤ u₁ → -ε ≤ u₂ →
      |regSignedRpow q ε u₁ - regSignedRpow q ε u₂| ≤ ε ^ (q - 1) * |u₁ - u₂| := by
    intro u₁ u₂ hu₁ hu₂
    exact lipschitz_of_split_point (c := ε)
      (f := fun u ↦ regSignedRpow q ε (max (-ε) u))
      (fun a b ha hb ↦ by
        rcases le_total (-ε) a with ha' | ha' <;> rcases le_total (-ε) b with hb' | hb'
        · rw [max_eq_right ha', max_eq_right hb']; exact hmid a b ha' ha hb' hb
        · rw [max_eq_right ha', max_eq_left hb']
          exact (hmid a (-ε) ha' ha le_rfl (by linarith)).trans
            (mul_le_mul_of_nonneg_left (by rw [abs_of_nonneg (by linarith),
              abs_of_nonneg (by linarith)]; linarith) (Real.rpow_nonneg hε.le _))
        · rw [max_eq_left ha', max_eq_right hb']
          exact (hmid (-ε) b le_rfl (by linarith) hb' hb).trans
            (mul_le_mul_of_nonneg_left (by rw [abs_of_nonpos (by linarith),
              abs_of_nonpos (by linarith)]; linarith) (Real.rpow_nonneg hε.le _))
        · rw [max_eq_left ha', max_eq_left hb', sub_self, abs_zero]
          exact mul_nonneg (Real.rpow_nonneg hε.le _) (abs_nonneg _))
      (fun a b ha hb ↦ by
        rw [max_eq_right ((by linarith : -ε ≤ ε).trans ha),
          max_eq_right ((by linarith : -ε ≤ ε).trans hb)]
        exact hge_ε a b ha hb) u₁ u₂ |> fun h ↦ by
      rwa [max_eq_right hu₁, max_eq_right hu₂] at h
  exact lipschitz_of_split_point (c := -ε) hle_negε hge_negε x y

/-- Global `LipschitzWith` bound for `PaperLib.ODE.regSignedRpow q ε` (`0 < q < 1`, `0 < ε`). -/
theorem lipschitzWith_regSignedRpow {q ε : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hε : 0 < ε) :
    LipschitzWith (ε ^ (q - 1)).toNNReal (regSignedRpow q ε) :=
  lipschitzWith_iff_dist_le_mul.mpr fun x y ↦ by
    simpa only [Real.dist_eq, Real.coe_toNNReal _ (Real.rpow_nonneg hε.le _)] using
      abs_regSignedRpow_sub_le hq0 hq1 hε x y

/-- Piecewise-linear saturation approximation $x \mapsto \max(-1, \min(1, x / \varepsilon))$ of
the scalar signum function with boundary-layer width `ε`. -/
@[expose] noncomputable def satSgn (ε x : ℝ) : ℝ := max (-1) (min 1 (x / ε))

/-- Definitional unfolding of `PaperLib.ODE.satSgn`. -/
theorem satSgn_def (ε x : ℝ) : satSgn ε x = max (-1) (min 1 (x / ε)) := rfl

/-- Continuity of `PaperLib.ODE.satSgn ε` on `ℝ`. -/
theorem continuous_satSgn (ε : ℝ) : Continuous (satSgn ε) :=
  continuous_const.max (continuous_const.min (continuous_id.div_const ε))

/-- Uniform unit bound `|satSgn ε x| ≤ 1`. -/
theorem abs_satSgn_le_one (ε x : ℝ) : |satSgn ε x| ≤ 1 :=
  abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

/-- Oddness of `PaperLib.ODE.satSgn ε`. -/
@[simp] theorem satSgn_neg (ε x : ℝ) : satSgn ε (-x) = -satSgn ε x := by
  rw [satSgn, satSgn, neg_div]
  set y : ℝ := x / ε
  rcases lt_or_ge y (-1) with h1 | h1
  · rw [min_eq_left (by linarith : 1 ≤ -y), max_eq_right (by norm_num),
      min_eq_right (by linarith : y ≤ 1), max_eq_left h1.le]; ring
  · rcases le_or_gt y 1 with h2 | h2
    · rw [min_eq_right (by linarith : -y ≤ 1), max_eq_right (by linarith : -1 ≤ -y),
        min_eq_right h2, max_eq_right h1]
    · rw [min_eq_right (by linarith : -y ≤ 1), max_eq_left (by linarith : -y ≤ -1),
        min_eq_left h2.le, max_eq_right (by norm_num)]

/-- For `0 < ε` and `ε ≤ x`, `PaperLib.ODE.satSgn ε x = 1`. -/
theorem satSgn_eq_one_of_le {ε x : ℝ} (hε : 0 < ε) (hx : ε ≤ x) : satSgn ε x = 1 := by
  rw [satSgn, min_eq_left ((one_le_div hε).mpr hx), max_eq_right (by norm_num)]

/-- For `0 < ε` and `x ≤ -ε`, `PaperLib.ODE.satSgn ε x = -1`. -/
theorem satSgn_eq_neg_one_of_le {ε x : ℝ} (hε : 0 < ε) (hx : x ≤ -ε) : satSgn ε x = -1 := by
  have hdiv : x / ε ≤ -1 := (div_le_iff₀ hε).mpr (by linarith)
  rw [satSgn, min_eq_right (by linarith), max_eq_left hdiv]

/-- Global Lipschitz estimate `|satSgn ε x₁ - satSgn ε x₂| ≤ ε⁻¹ * |x₁ - x₂|` for `0 < ε`. -/
theorem abs_satSgn_sub_le {ε : ℝ} (hε : 0 < ε) (x₁ x₂ : ℝ) :
    |satSgn ε x₁ - satSgn ε x₂| ≤ ε⁻¹ * |x₁ - x₂| := by
  rw [satSgn, satSgn]
  calc |max (-1) (min 1 (x₁ / ε)) - max (-1) (min 1 (x₂ / ε))|
      ≤ |x₁ / ε - x₂ / ε| :=
        (abs_max_sub_max_le (-1) _ _).trans (abs_min_sub_min_le 1 (x₁ / ε) (x₂ / ε))
    _ = ε⁻¹ * |x₁ - x₂| := by rw [← sub_div, abs_div, abs_of_pos hε, div_eq_inv_mul]

/-- Global `LipschitzWith` bound for `PaperLib.ODE.satSgn ε` (`0 < ε`). -/
theorem lipschitzWith_satSgn {ε : ℝ} (hε : 0 < ε) :
    LipschitzWith ε⁻¹.toNNReal (satSgn ε) :=
  lipschitzWith_iff_dist_le_mul.mpr fun x₁ x₂ ↦ by
    simpa only [Real.dist_eq, Real.coe_toNNReal _ (inv_nonneg.mpr hε.le)] using
      abs_satSgn_sub_le hε x₁ x₂

/-- **Compact-interval Arzelà–Ascoli extraction for uniformly Lipschitz curves**:
any sequence `zn : ℕ → ℝ → E` of `M`-Lipschitz curves mapping `[a, b]` into a compact set `K`
admits a strictly increasing subsequence converging uniformly on `[a, b]` to an `M`-Lipschitz
curve `z` taking values in `K` on `[a, b]`. -/
theorem exists_subseq_tendstoUniformlyOn_Icc {E : Type*} [NormedAddCommGroup E] {a b : ℝ}
    {M : ℝ≥0} {K : Set E} (hK : IsCompact K) {zn : ℕ → ℝ → E}
    (hmem : ∀ j, ∀ t ∈ Icc a b, zn j t ∈ K)
    (hlip : ∀ j, LipschitzOnWith M (zn j) (Icc a b)) :
    ∃ (φ : ℕ → ℕ) (z : ℝ → E), StrictMono φ ∧ (∀ t ∈ Icc a b, z t ∈ K) ∧
      LipschitzOnWith M z (Icc a b) ∧
      TendstoUniformlyOn (fun k ↦ zn (φ k)) z atTop (Icc a b) := by
  classical
  let f : ℕ → (Icc a b) →ᵇ E := fun j ↦ BoundedContinuousFunction.mkOfCompact
    ⟨fun t ↦ zn j t.1, (hlip j).continuousOn.comp_continuous continuous_subtype_val fun t ↦ t.2⟩
  have heq : Equicontinuous (fun (p : range f) (t : Icc a b) ↦ p.1 t) := fun t ↦
    Metric.equicontinuousAt_iff.mpr fun ε hε ↦
      ⟨ε / ((M : ℝ) + 1), by positivity, fun s hst ⟨_, j, rfl⟩ ↦ by
        have h1 := (lipschitzOnWith_iff_dist_le_mul.mp (hlip j)) t.1 t.2 s.1 s.2
        have hpos : 0 < (M : ℝ) + 1 := by positivity
        have hst' : dist t.1 s.1 < ε / ((M : ℝ) + 1) := by
          simpa only [Subtype.dist_eq, dist_comm] using hst
        exact h1.trans_lt <| (mul_le_mul_of_nonneg_right (by linarith) dist_nonneg).trans_lt <|
          (mul_lt_mul_of_pos_left hst' hpos).trans_eq (by field_simp [hpos.ne'])⟩
  obtain ⟨f_lim, _, φ, hφ, hlim⟩ := (BoundedContinuousFunction.arzela_ascoli K hK (range f)
    (by rintro _ t ⟨j, rfl⟩; exact hmem j t.1 t.2) heq).tendsto_subseq
    fun j ↦ subset_closure ⟨j, rfl⟩
  let z : ℝ → E := fun t ↦ if ht : t ∈ Icc a b then f_lim ⟨t, ht⟩ else 0
  have hunif : TendstoUniformlyOn (fun k ↦ zn (φ k)) z atTop (Icc a b) :=
    Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ by
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim ε hε
      refine eventually_atTop.mpr ⟨N, fun k hk t ht ↦ ?_⟩
      have hdist : dist (f (φ k) ⟨t, ht⟩) (f_lim ⟨t, ht⟩) < ε :=
        (BoundedContinuousFunction.dist_coe_le_dist ⟨t, ht⟩).trans_lt (hN k hk)
      rw [dist_comm] at hdist
      simpa only [z, dite_eq_left ht, f, BoundedContinuousFunction.mkOfCompact_apply,
        ContinuousMap.coe_mk] using hdist
  exact ⟨φ, z, hφ,
    fun t ht ↦ hK.isClosed.mem_of_tendsto (hunif.tendsto_at ht)
      (Eventually.of_forall fun k ↦ hmem (φ k) t ht),
    lipschitzOnWith_iff_dist_le_mul.mpr fun s hs t ht ↦
      le_of_tendsto ((hunif.tendsto_at hs).dist (hunif.tendsto_at ht))
        (Eventually.of_forall fun k ↦ (lipschitzOnWith_iff_dist_le_mul.mp (hlip (φ k))) s hs t ht),
    hunif⟩

private lemma aestronglyMeasurable_pi_fin {m : ℕ} {μ : Measure ℝ} {g : ℝ → Fin m → ℝ}
    (hg : ∀ i : Fin m, AEStronglyMeasurable (fun t ↦ g t i) μ) :
    AEStronglyMeasurable g μ := by
  classical
  have heq : g = ∑ i : Fin m, fun t ↦ (g t i) • (Pi.single i (1 : ℝ) : Fin m → ℝ) := by
    ext t j; simp [Pi.single_apply]
  rw [heq]
  exact Finset.aestronglyMeasurable_sum Finset.univ
    fun i _ ↦ (hg i).smul_const (Pi.single i (1 : ℝ) : Fin m → ℝ)

private lemma integrableOn_pi_fin {m : ℕ} {a b : ℝ} {g : ℝ → Fin m → ℝ}
    (hg : ∀ i : Fin m, IntegrableOn (fun t ↦ g t i) (Icc a b)) :
    IntegrableOn g (Icc a b) :=
  integrable_pi_iff.mpr hg

private lemma intervalIntegrable_proj {m : ℕ} {g : ℝ → Fin m → ℝ} {a t : ℝ}
    (hle : a ≤ t) (hg : IntervalIntegrable g volume a t) (i : Fin m) :
    IntervalIntegrable (fun s ↦ g s i) volume a t :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le hle).mpr <|
    (integrable_pi_iff.mp ((intervalIntegrable_iff_integrableOn_Icc_of_le hle).mp hg)) i

private lemma intervalIntegral_proj {m : ℕ} {g : ℝ → Fin m → ℝ} {a t : ℝ}
    (hg : IntervalIntegrable g volume a t) (i : Fin m) :
    (∫ s in a..t, g s) i = ∫ s in a..t, g s i :=
  ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) i).intervalIntegral_comp_comm
    hg).symm

end RegularizedNonlinearities

/-! ## 2. Canonical Levant Sliding-Mode Differential Inclusion and Filippov Existence -/

section LevantExistence

/-- Canonical $m$-th order Levant higher-order sliding-mode differentiator differential inclusion
field with gains `κ : Fin m → ℝ` and measured input `yHat : ℝ → ℝ`:
for `i + 1 < m`,
$\dot{z}_i = -\kappa_i \lfloor z_0 - \hat{y}(t) \rceil^{(m - (i + 1)) / m} + z_{i + 1}$;
for `i = m - 1`, $\dot{z}_{m - 1} \in -\kappa_{m - 1} \mathrm{Sgn}(z_0 - \hat{y}(t))$. -/
@[expose] noncomputable def levantDifferentiatorField (m : ℕ) (κ : Fin m → ℝ)
    (yHat : ℝ → ℝ) (t : ℝ) (z : Fin m → ℝ) : Set (Fin m → ℝ) :=
  {v : Fin m → ℝ | ∀ i : Fin m,
    let e₁ := z ⟨0, i.pos⟩ - yHat t
    if h : i.val + 1 < m then
      v i = -κ i * signedRpow (((m - (i.val + 1) : ℕ) : ℝ) / (m : ℝ)) e₁ + z ⟨i.val + 1, h⟩
    else
      ∃ s ∈ setValuedSgn e₁, v i = -κ i * s}

/-- Definitional unfolding of `PaperLib.ODE.levantDifferentiatorField`. -/
theorem levantDifferentiatorField_def (m : ℕ) (κ : Fin m → ℝ) (yHat : ℝ → ℝ)
    (t : ℝ) (z : Fin m → ℝ) :
    levantDifferentiatorField m κ yHat t z =
      {v : Fin m → ℝ | ∀ i : Fin m,
        let e₁ := z ⟨0, i.pos⟩ - yHat t
        if h : i.val + 1 < m then
          v i = -κ i * signedRpow (((m - (i.val + 1) : ℕ) : ℝ) / (m : ℝ)) e₁ + z ⟨i.val + 1, h⟩
        else
          ∃ s ∈ setValuedSgn e₁, v i = -κ i * s} := rfl

/-- Membership characterization for `PaperLib.ODE.levantDifferentiatorField`. -/
theorem mem_levantDifferentiatorField_iff {m : ℕ} {κ : Fin m → ℝ} {yHat : ℝ → ℝ}
    {t : ℝ} {z v : Fin m → ℝ} :
    v ∈ levantDifferentiatorField m κ yHat t z ↔
      ∀ i : Fin m,
        let e₁ := z ⟨0, i.pos⟩ - yHat t
        if h : i.val + 1 < m then
          v i = -κ i * signedRpow (((m - (i.val + 1) : ℕ) : ℝ) / (m : ℝ)) e₁ + z ⟨i.val + 1, h⟩
        else
          ∃ s ∈ setValuedSgn e₁, v i = -κ i * s := Iff.rfl

/-- Every value `PaperLib.ODE.levantDifferentiatorField m κ yHat t z` is nonempty. -/
theorem levantDifferentiatorField_nonempty (m : ℕ) (κ : Fin m → ℝ) (yHat : ℝ → ℝ)
    (t : ℝ) (z : Fin m → ℝ) :
    (levantDifferentiatorField m κ yHat t z).Nonempty := by
  refine ⟨fun i ↦
    let e₁ := z ⟨0, i.pos⟩ - yHat t
    if h : i.val + 1 < m then
      -κ i * signedRpow (((m - (i.val + 1) : ℕ) : ℝ) / (m : ℝ)) e₁ + z ⟨i.val + 1, h⟩
    else -κ i * scalarSgn e₁, ?_⟩
  rw [mem_levantDifferentiatorField_iff]; intro i
  by_cases h : i.val + 1 < m
  · simp [h]
  · simp only [dite_eq_right h]
    exact ⟨scalarSgn (z ⟨0, i.pos⟩ - yHat t), scalarSgn_mem_setValuedSgn _, rfl⟩

/-- Every value `PaperLib.ODE.levantDifferentiatorField m κ yHat t z` is convex. -/
theorem convex_levantDifferentiatorField (m : ℕ) (κ : Fin m → ℝ) (yHat : ℝ → ℝ)
    (t : ℝ) (z : Fin m → ℝ) :
    Convex ℝ (levantDifferentiatorField m κ yHat t z) := by
  intro u hu w hw a b ha hb hab
  rw [mem_levantDifferentiatorField_iff] at hu hw ⊢; intro i
  have hui := hu i; have hwi := hw i; dsimp only at hui hwi ⊢
  by_cases h : i.val + 1 < m
  · simp only [dite_eq_left h] at hui hwi ⊢
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hui, hwi]
    linear_combination
      (-κ i * signedRpow (((m - (i.val + 1) : ℕ) : ℝ) / (m : ℝ)) (z ⟨0, i.pos⟩ - yHat t) +
        z ⟨i.val + 1, h⟩) * hab
  · simp only [dite_eq_right h] at hui hwi ⊢
    obtain ⟨su, hsu_mem, hsu_eq⟩ := hui; obtain ⟨sw, hsw_mem, hsw_eq⟩ := hwi
    refine ⟨a * su + b * sw,
      convex_setValuedSgn (z ⟨0, i.pos⟩ - yHat t) hsu_mem hsw_mem ha hb hab, ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hsu_eq, hsw_eq]
    ring

private lemma slope_eq_neg_kappa_sensor_of_gt {a b κ_last : ℝ} (hκ : 0 < κ_last)
    {g u0 w : ℝ → ℝ} {u0Seq wSeq : ℕ → ℝ → ℝ} {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hunif_u0 : TendstoUniformlyOn u0Seq u0 atTop (Icc a b))
    (hunif_w : TendstoUniformlyOn wSeq w atTop (Icc a b))
    (hu0_cont : ContinuousOn u0 (Icc a b))
    (hf_int : ∀ k, IntervalIntegrable
      (fun s ↦ -κ_last * satSgn (((φ k : ℝ) + 1)⁻¹) (u0Seq k s - g s)) volume a b)
    (hwSeq_diff : ∀ k t₁ t₂, t₁ ∈ Icc a b → t₂ ∈ Icc a b → t₁ ≤ t₂ →
      wSeq k t₂ - wSeq k t₁ =
        ∫ s in t₁..t₂, (-κ_last * satSgn (((φ k : ℝ) + 1)⁻¹) (u0Seq k s - g s)))
    (hpos_int : ∀ q : ℚ, IntervalIntegrable (fun s ↦ max 0 (g s - (q : ℝ))) volume a b)
    {t vt : ℝ} (htmem : t ∈ Icc a b) (htb : t < b) (hdw : HasDerivAt w vt t)
    (hd_pos : ∀ q : ℚ,
      HasDerivAt (fun r ↦ ∫ s in a..r, max 0 (g s - (q : ℝ))) (max 0 (g t - (q : ℝ))) t)
    (hgt : g t < u0 t) : vt = -κ_last := by
  have hab : a ≤ b := htmem.1.trans htmem.2
  obtain ⟨q, hq_gt, _⟩ := exists_rat_btwn hgt
  set δ : ℝ := (u0 t - (q : ℝ)) / 4; have hδ : 0 < δ := by dsimp only [δ]; linarith
  let P : ℝ → ℝ := fun s ↦ max 0 (g s - (q : ℝ))
  have hdP0 : HasDerivAt (fun r ↦ ∫ s in a..r, P s) 0 t :=
    (max_eq_left (sub_nonpos.mpr hq_gt.le) : P t = 0) ▸ hd_pos q
  obtain ⟨ρ, hρ, hball⟩ := Metric.continuousWithinAt_iff.mp (hu0_cont t htmem) δ hδ
  have hbound_h : ∀ᶠ h in 𝓝[>] (0 : ℝ), 0 ≤ h⁻¹ * (w (t + h) - w t) + κ_last ∧
      h⁻¹ * (w (t + h) - w t) + κ_last ≤
        (2 * κ_last / δ) * (h⁻¹ * ((∫ s in a..(t + h), P s) - ∫ s in a..t, P s)) := by
    filter_upwards [self_mem_nhdsWithin,
      Filter.Eventually.mono (Ioo_mem_nhdsGT (lt_min (sub_pos.mpr htb) hρ)) fun _ hh ↦ hh.2]
      with h (hh0 : 0 < h) hh_lt
    have htle : t ≤ t + h := by linarith
    have hth_mem : t + h ∈ Icc a b := ⟨by linarith [htmem.1], by linarith [lt_min_iff.mp hh_lt]⟩
    have hu0_near : ∀ s ∈ Icc t (t + h), (q : ℝ) + 3 * δ < u0 s := fun s hs ↦ by
      have hds : dist s t < ρ := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1)]
        linarith [hs.2, (lt_min_iff.mp hh_lt).2]
      have h1 := abs_lt.mp (by
        simpa [Real.dist_eq] using hball ⟨htmem.1.trans hs.1, hs.2.trans hth_mem.2⟩ hds)
      dsimp only [δ] at h1 ⊢; linarith [h1.1]
    have hsub_at : uIcc a t ⊆ uIcc a b := by
      rw [uIcc_of_le htmem.1, uIcc_of_le hab]; exact Icc_subset_Icc_right htmem.2
    have hsub_th : uIcc t (t + h) ⊆ uIcc a b := by
      rw [uIcc_of_le htle, uIcc_of_le hab]; exact Icc_subset_Icc htmem.1 hth_mem.2
    have hP_th := (hpos_int q).mono_set hsub_th
    have hP_diff : (∫ s in a..(t + h), P s) - ∫ s in a..t, P s = ∫ s in t..(t + h), P s := by
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        ((hpos_int q).mono_set hsub_at) hP_th
      linarith
    rw [hP_diff]
    have hφ_big : ∀ᶠ k in atTop, 1 / δ ≤ (φ k : ℝ) + 1 := by
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
      exact eventually_atTop.mpr ⟨N, fun k hk ↦ by
        linarith [show (N : ℝ) ≤ (φ k : ℝ) by exact_mod_cast hk.trans (hφ.id_le k)]⟩
    have hk_bounds : ∀ᶠ k in atTop, 0 ≤ (wSeq k (t + h) - wSeq k t) + κ_last * h ∧
        (wSeq k (t + h) - wSeq k t) + κ_last * h ≤ (2 * κ_last / δ) * ∫ s in t..(t + h), P s := by
      filter_upwards [Metric.tendstoUniformlyOn_iff.mp hunif_u0 δ hδ, hφ_big] with k hk_u hk_φ
      have hf_th := (hf_int k).mono_set hsub_th
      have hconst_int : ∫ _s in t..(t + h), κ_last = κ_last * h := by
        rw [intervalIntegral.integral_const, add_sub_cancel_left, smul_eq_mul, mul_comm]
      have hint_eq : (wSeq k (t + h) - wSeq k t) + κ_last * h =
          ∫ s in t..(t + h),
            ((-κ_last * satSgn (((φ k : ℝ) + 1)⁻¹) (u0Seq k s - g s)) + κ_last) := by
        rw [hwSeq_diff k t (t + h) htmem hth_mem htle, ← hconst_int,
          ← intervalIntegral.integral_add hf_th intervalIntegrable_const]
      have hpt : ∀ s ∈ Icc t (t + h),
          0 ≤ (-κ_last * satSgn (((φ k : ℝ) + 1)⁻¹) (u0Seq k s - g s)) + κ_last ∧
          (-κ_last * satSgn (((φ k : ℝ) + 1)⁻¹) (u0Seq k s - g s)) + κ_last ≤
            (2 * κ_last / δ) * P s :=
        fun s hs ↦ by
          have hs_b := abs_le.mp (abs_satSgn_le_one (((φ k : ℝ) + 1)⁻¹) (u0Seq k s - g s))
          refine ⟨by nlinarith, ?_⟩
          by_cases hgs : g s ≤ (q : ℝ) + δ
          · have hku := abs_lt.mp (by
              simpa [Real.dist_eq] using hk_u s ⟨htmem.1.trans hs.1, hs.2.trans hth_mem.2⟩)
            have hε_le : ((φ k : ℝ) + 1)⁻¹ ≤ u0Seq k s - g s := by
              have hinv : ((φ k : ℝ) + 1)⁻¹ ≤ δ := by
                rw [inv_le_iff_one_le_mul₀' (by positivity)]
                calc (1 : ℝ) = (1 / δ) * δ := by field_simp [hδ.ne']
                  _ ≤ ((φ k : ℝ) + 1) * δ := mul_le_mul_of_nonneg_right hk_φ hδ.le
              linarith [hu0_near s hs, hku.2]
            have hsat1 : satSgn (((φ k : ℝ) + 1)⁻¹) (u0Seq k s - g s) = 1 :=
              satSgn_eq_one_of_le (inv_pos.mpr (by positivity)) hε_le
            rw [hsat1, mul_one, neg_add_cancel]
            exact mul_nonneg (div_nonneg (by positivity) hδ.le) (le_max_left 0 _)
          · push Not at hgs
            have hPs : δ < P s := lt_of_lt_of_le (by linarith) (le_max_right 0 (g s - (q : ℝ)))
            have hle1 : (-κ_last * satSgn (((φ k : ℝ) + 1)⁻¹) (u0Seq k s - g s)) + κ_last ≤
                2 * κ_last := by nlinarith [hs_b.1]
            have hlt2 : 2 * κ_last < (2 * κ_last / δ) * P s := by
              calc 2 * κ_last = (2 * κ_last / δ) * δ := by field_simp [hδ.ne']
                _ < (2 * κ_last / δ) * P s := mul_lt_mul_of_pos_left hPs (by positivity)
            linarith
      rw [hint_eq]
      refine ⟨intervalIntegral.integral_nonneg htle fun s hs ↦ (hpt s hs).1, ?_⟩
      exact (intervalIntegral.integral_mono_on htle (hf_th.add intervalIntegrable_const)
        (hP_th.const_mul _) fun s hs ↦ (hpt s hs).2).trans_eq
        (intervalIntegral.integral_const_mul _ _)
    have hlim_w : Tendsto (fun k ↦ (wSeq k (t + h) - wSeq k t) + κ_last * h) atTop
        (𝓝 ((w (t + h) - w t) + κ_last * h)) :=
      ((hunif_w.tendsto_at hth_mem).sub (hunif_w.tendsto_at htmem)).add tendsto_const_nhds
    have hlo := ge_of_tendsto hlim_w (hk_bounds.mono fun _ hk ↦ hk.1)
    have hhi := le_of_tendsto hlim_w (hk_bounds.mono fun _ hk ↦ hk.2)
    rw [show h⁻¹ * (w (t + h) - w t) + κ_last = h⁻¹ * ((w (t + h) - w t) + κ_last * h) by
      field_simp [hh0.ne']]
    exact ⟨mul_nonneg (inv_nonneg.mpr hh0.le) hlo,
      (mul_le_mul_of_nonneg_left hhi (inv_nonneg.mpr hh0.le)).trans_eq (by ring)⟩
  have hlim_lhs :
      Tendsto (fun h : ℝ ↦ h⁻¹ * (w (t + h) - w t) + κ_last) (𝓝[>] 0) (𝓝 (vt + κ_last)) := by
    simpa only [smul_eq_mul] using (hdw.tendsto_slope_zero_right).add tendsto_const_nhds
  have hlim_rhs : Tendsto (fun h : ℝ ↦
      (2 * κ_last / δ) * (h⁻¹ * ((∫ s in a..(t + h), P s) - ∫ s in a..t, P s))) (𝓝[>] 0) (𝓝 0) := by
    simpa only [smul_eq_mul, mul_zero] using
      (hdP0.tendsto_slope_zero_right).const_mul (2 * κ_last / δ)
  linarith [ge_of_tendsto hlim_lhs (hbound_h.mono fun _ hh ↦ hh.1),
    le_of_tendsto_of_tendsto hlim_lhs hlim_rhs (hbound_h.mono fun _ hh ↦ hh.2)]

private noncomputable def regLevantField (m : ℕ) (hm : 1 ≤ m) (κ : Fin m → ℝ)
    (yHat : ℝ → ℝ) (ε : ℝ) (t : ℝ) (z : Fin m → ℝ) (i : Fin m) : ℝ :=
  let e₁ := z ⟨0, hm⟩ - yHat t
  if h : i.val + 1 < m then
    -κ i * regSignedRpow (((m - (i.val + 1) : ℕ) : ℝ) / (m : ℝ)) ε e₁ + z ⟨i.val + 1, h⟩
  else -κ i * satSgn ε e₁

private lemma regLevantField_caratheodory_and_growth {m : ℕ} (hm : 1 ≤ m)
    {a b My : ℝ} {κ : Fin m → ℝ} {yHat : ℝ → ℝ}
    (hab : a < b) (hyHat_meas : Measurable yHat) (hMy : 0 ≤ My)
    (hyHat_bdd : ∀ t ∈ Icc a b, |yHat t| ≤ My) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    (∃ K_j : ℝ, IsCaratheodoryLipschitzOn (regLevantField m hm κ yHat ε) a b (fun _ ↦ K_j)) ∧
    ∀ t ∈ Icc a b, ∀ z : Fin m → ℝ,
      ‖regLevantField m hm κ yHat ε t z‖ ≤
        ((∑ l : Fin m, |κ l|) + 1) * ‖z‖ + ((∑ l : Fin m, |κ l|) * (My + 1) + 1) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  let Lj : Fin m → ℝ := fun i ↦
    if i.val + 1 < m then
      ε ^ ((((m - (i.val + 1) : ℕ) : ℝ) / (m : ℝ)) - 1)
    else ε⁻¹
  have hLj_nn : ∀ i : Fin m, 0 ≤ Lj i := fun i ↦ by
    dsimp only [Lj]
    by_cases h : i.val + 1 < m <;> [rw [ite_eq_left h]; rw [ite_eq_right h]] <;> positivity
  obtain ⟨K_j, hKj_def⟩ : ∃ x : ℝ, x = 1 + ∑ i : Fin m, |κ i| * Lj i := ⟨_, rfl⟩
  have hKj_nn : 0 ≤ K_j := by
    rw [hKj_def]
    exact add_nonneg zero_le_one (Finset.sum_nonneg fun i _ ↦ mul_nonneg (abs_nonneg _) (hLj_nn i))
  obtain ⟨A_g, hAg_def⟩ : ∃ x : ℝ, x = (∑ l : Fin m, |κ l|) + 1 := ⟨_, rfl⟩
  obtain ⟨B_g, hBg_def⟩ : ∃ x : ℝ, x = (∑ l : Fin m, |κ l|) * (My + 1) + 1 := ⟨_, rfl⟩
  have hAg_nn : 0 ≤ A_g := by
    rw [hAg_def]; exact add_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) zero_le_one
  have hBg_nn : 0 ≤ B_g := by
    rw [hBg_def]
    exact add_nonneg (mul_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (by positivity))
      zero_le_one
  have hgrowth : ∀ t ∈ Icc a b, ∀ z : Fin m → ℝ,
      ‖regLevantField m hm κ yHat ε t z‖ ≤ A_g * ‖z‖ + B_g := fun t ht z ↦ by
    refine (pi_norm_le_iff_of_nonneg
      (add_nonneg (mul_nonneg hAg_nn (norm_nonneg z)) hBg_nn)).mpr fun i ↦ ?_
    rw [Real.norm_eq_abs]
    have hsum_i : |κ i| ≤ ∑ l : Fin m, |κ l| :=
      Finset.single_le_sum (fun l _ ↦ abs_nonneg (κ l)) (Finset.mem_univ i)
    have he1_le : |z ⟨0, hm⟩ - yHat t| ≤ ‖z‖ + My := by
      have htri := abs_add_le (z ⟨0, hm⟩) (-yHat t)
      rw [← sub_eq_add_neg, abs_neg] at htri
      have hz0 : |z ⟨0, hm⟩| ≤ ‖z‖ := Real.norm_eq_abs _ ▸ norm_le_pi_norm z ⟨0, hm⟩
      linarith [hyHat_bdd t ht]
    dsimp only [regLevantField]
    by_cases h : i.val + 1 < m
    · simp only [dite_eq_left h]
      set qi : ℝ := ((m - (i.val + 1) : ℕ) : ℝ) / (m : ℝ)
      have hqi_pos : 0 < qi := div_pos (Nat.cast_pos.mpr (by omega)) hm_pos
      have hqi_lt1 : qi < 1 := (div_lt_one hm_pos).mpr (Nat.cast_lt.mpr (by omega))
      have hreg_le : |regSignedRpow qi ε (z ⟨0, hm⟩ - yHat t)| ≤ ‖z‖ + My + 1 :=
        (abs_regSignedRpow_le_abs_add_one hqi_pos hqi_lt1 hε hε1 _).trans (by linarith)
      have htri := abs_add_le (-κ i * regSignedRpow qi ε (z ⟨0, hm⟩ - yHat t)) (z ⟨i.val + 1, h⟩)
      rw [abs_mul, abs_neg] at htri
      have hzsucc : |z ⟨i.val + 1, h⟩| ≤ ‖z‖ :=
        Real.norm_eq_abs _ ▸ norm_le_pi_norm z ⟨i.val + 1, h⟩
      have hk_prod : |κ i| * |regSignedRpow qi ε (z ⟨0, hm⟩ - yHat t)| ≤
          (∑ l : Fin m, |κ l|) * (‖z‖ + My + 1) :=
        mul_le_mul hsum_i hreg_le (abs_nonneg _) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
      rw [hAg_def, hBg_def]; linarith
    · simp only [dite_eq_right h, abs_mul, abs_neg]
      have hk_le : |κ i| * |satSgn ε (z ⟨0, hm⟩ - yHat t)| ≤ ∑ l : Fin m, |κ l| :=
        (mul_le_of_le_one_right (abs_nonneg _) (abs_satSgn_le_one ε _)).trans hsum_i
      have hsum_nn : 0 ≤ ∑ l : Fin m, |κ l| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      have hprod_ge : ∑ l : Fin m, |κ l| ≤ B_g := by
        have hp : ∑ l : Fin m, |κ l| ≤ (∑ l : Fin m, |κ l|) * (My + 1) :=
          le_mul_of_one_le_right hsum_nn (by linarith)
        rw [hBg_def]; linarith
      have hterm_nn : 0 ≤ A_g * ‖z‖ := mul_nonneg hAg_nn (norm_nonneg z)
      linarith
  refine ⟨⟨K_j, (isCaratheodoryLipschitzOn_iff _ _ _ _).mpr ⟨hab.le,
    integrableOn_const (hs := measure_Icc_lt_top.ne),
    Eventually.of_forall fun _ ↦ hKj_nn, ?_, ?_, ?_⟩⟩, ?_⟩
  · intro z
    refine aestronglyMeasurable_pi_fin fun i ↦ ?_
    dsimp only [regLevantField]
    by_cases h : i.val + 1 < m
    · simp only [dite_eq_left h]
      exact ((measurable_const.mul ((continuous_regSignedRpow _ hε).measurable.comp
        (measurable_const.sub hyHat_meas))).add measurable_const).aestronglyMeasurable
    · simp only [dite_eq_right h]
      exact (measurable_const.mul ((continuous_satSgn ε).measurable.comp
        (measurable_const.sub hyHat_meas))).aestronglyMeasurable
  · refine (integrableOn_const (C := B_g) (hs := measure_Icc_lt_top.ne)).mono' ?_ ?_
    · refine aestronglyMeasurable_pi_fin fun i ↦ ?_
      dsimp only [regLevantField]
      by_cases h : i.val + 1 < m
      · simp only [dite_eq_left h]
        exact ((measurable_const.mul ((continuous_regSignedRpow _ hε).measurable.comp
          (measurable_const.sub hyHat_meas))).add measurable_const).aestronglyMeasurable
      · simp only [dite_eq_right h]
        exact (measurable_const.mul ((continuous_satSgn ε).measurable.comp
          (measurable_const.sub hyHat_meas))).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      simpa only [norm_zero, mul_zero, zero_add] using hgrowth t ht 0
  · refine Eventually.of_forall fun t z₁ z₂ ↦ ?_
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg hKj_nn (norm_nonneg _))).mpr fun i ↦ ?_
    rw [Pi.sub_apply, Real.norm_eq_abs]
    have h0diff : |(z₁ ⟨0, hm⟩ - yHat t) - (z₂ ⟨0, hm⟩ - yHat t)| ≤ ‖z₁ - z₂‖ := by
      rw [sub_sub_sub_cancel_right]
      exact Real.norm_eq_abs _ ▸ norm_le_pi_norm (z₁ - z₂) ⟨0, hm⟩
    have hsum_i : |κ i| * Lj i ≤ ∑ l : Fin m, |κ l| * Lj l :=
      Finset.single_le_sum (fun l _ ↦ mul_nonneg (abs_nonneg _) (hLj_nn l)) (Finset.mem_univ i)
    dsimp only [regLevantField]
    by_cases h : i.val + 1 < m
    · simp only [dite_eq_left h]
      set qi : ℝ := ((m - (i.val + 1) : ℕ) : ℝ) / (m : ℝ)
      have hqi_pos : 0 < qi := div_pos (Nat.cast_pos.mpr (by omega)) hm_pos
      have hqi_lt1 : qi < 1 := (div_lt_one hm_pos).mpr (Nat.cast_lt.mpr (by omega))
      have hLji : Lj i = ε ^ (qi - 1) := by simp [Lj, h, qi]
      have hreg_lip := (abs_regSignedRpow_sub_le hqi_pos hqi_lt1 hε
        (z₁ ⟨0, hm⟩ - yHat t) (z₂ ⟨0, hm⟩ - yHat t)).trans
        (mul_le_mul_of_nonneg_left h0diff (by positivity))
      rw [← hLji] at hreg_lip
      have htri : |(-κ i * regSignedRpow qi ε (z₁ ⟨0, hm⟩ - yHat t) + z₁ ⟨i.val + 1, h⟩) -
          (-κ i * regSignedRpow qi ε (z₂ ⟨0, hm⟩ - yHat t) + z₂ ⟨i.val + 1, h⟩)| ≤
          |κ i| * |regSignedRpow qi ε (z₁ ⟨0, hm⟩ - yHat t) -
            regSignedRpow qi ε (z₂ ⟨0, hm⟩ - yHat t)| +
          |z₁ ⟨i.val + 1, h⟩ - z₂ ⟨i.val + 1, h⟩| := by
        have h1 := abs_add_le
          (-κ i * (regSignedRpow qi ε (z₁ ⟨0, hm⟩ - yHat t) -
            regSignedRpow qi ε (z₂ ⟨0, hm⟩ - yHat t)))
          (z₁ ⟨i.val + 1, h⟩ - z₂ ⟨i.val + 1, h⟩)
        rw [abs_mul, abs_neg] at h1
        exact (by ring_nf : _ = _).le.trans h1
      have hsucc : |z₁ ⟨i.val + 1, h⟩ - z₂ ⟨i.val + 1, h⟩| ≤ ‖z₁ - z₂‖ :=
        Real.norm_eq_abs _ ▸ norm_le_pi_norm (z₁ - z₂) ⟨i.val + 1, h⟩
      have hk_mul := mul_le_mul_of_nonneg_left hreg_lip (abs_nonneg (κ i))
      rw [← mul_assoc] at hk_mul
      have hKj_ge : |κ i| * Lj i + 1 ≤ K_j := by rw [hKj_def]; linarith
      nlinarith [norm_nonneg (z₁ - z₂)]
    · simp only [dite_eq_right h]
      have hLji : Lj i = ε⁻¹ := by simp [Lj, h]
      have hsat_lip := (abs_satSgn_sub_le hε (z₁ ⟨0, hm⟩ - yHat t) (z₂ ⟨0, hm⟩ - yHat t)).trans
        (mul_le_mul_of_nonneg_left h0diff (by positivity))
      rw [← hLji] at hsat_lip
      rw [show -κ i * satSgn ε (z₁ ⟨0, hm⟩ - yHat t) - -κ i * satSgn ε (z₂ ⟨0, hm⟩ - yHat t) =
        -κ i * (satSgn ε (z₁ ⟨0, hm⟩ - yHat t) - satSgn ε (z₂ ⟨0, hm⟩ - yHat t)) by ring,
        abs_mul, abs_neg]
      have hk_mul := mul_le_mul_of_nonneg_left hsat_lip (abs_nonneg (κ i))
      rw [← mul_assoc] at hk_mul
      have hKj_ge : |κ i| * Lj i ≤ K_j := by rw [hKj_def]; linarith
      nlinarith [norm_nonneg (z₁ - z₂)]
  · intro t ht z
    rw [← hAg_def, ← hBg_def]
    exact hgrowth t ht z

private lemma subcoord_integral_limit_of_unif {m : ℕ} (hm : 1 ≤ m)
    {a b R_z My : ℝ} {κ : Fin m → ℝ} {yHat : ℝ → ℝ}
    (hab : a < b) (hyHat_meas : Measurable yHat)
    (hyHat_bdd : ∀ t ∈ Icc a b, |yHat t| ≤ My)
    {zSeq : ℕ → ℝ → Fin m → ℝ} {φ : ℕ → ℕ} {zLim : ℝ → Fin m → ℝ}
    (hφ : StrictMono φ)
    (hzSeq_norm : ∀ j, ∀ t ∈ Icc a b, ‖zSeq j t‖ ≤ R_z)
    (hzLim_cont : ContinuousOn zLim (Icc a b))
    (hunif : TendstoUniformlyOn (fun k ↦ zSeq (φ k)) zLim atTop (Icc a b))
    (hzSeq_int : ∀ j : ℕ, IntervalIntegrable
      (fun s ↦ regLevantField m hm κ yHat (((j : ℝ) + 1)⁻¹) s (zSeq j s)) volume a b)
    (hzSeq_rep : ∀ j, ∀ t ∈ Icc a b,
      zSeq j t = zSeq j a +
        ∫ s in a..t, regLevantField m hm κ yHat (((j : ℝ) + 1)⁻¹) s (zSeq j s))
    {i : Fin m} (hi : i.val + 1 < m) :
    let qi : ℝ := ((m - (i.val + 1) : ℕ) : ℝ) / (m : ℝ)
    let fLim : ℝ → ℝ := fun s ↦ -κ i * signedRpow qi (zLim s ⟨0, hm⟩ - yHat s) +
      zLim s ⟨i.val + 1, hi⟩
    IntervalIntegrable fLim volume a b ∧
      ∀ t ∈ Icc a b, zLim t i = zLim a i + ∫ s in a..t, fLim s := by
  intro qi fLim
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hqi_pos : 0 < qi := div_pos (Nat.cast_pos.mpr (by omega)) hm_pos
  have hzLim_norm : ∀ t ∈ Icc a b, ‖zLim t‖ ≤ R_z := fun t ht ↦
    le_of_tendsto (hunif.tendsto_at ht).norm (Eventually.of_forall fun k ↦ hzSeq_norm (φ k) t ht)
  have hfLim_int : IntervalIntegrable fLim volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab.le]
    have h0_aesm : AEStronglyMeasurable (fun s ↦ zLim s ⟨0, hm⟩) (volume.restrict (Icc a b)) :=
      ((continuous_apply (⟨0, hm⟩ : Fin m)).comp_continuousOn hzLim_cont).aestronglyMeasurable
        measurableSet_Icc
    have h1_aesm :
        AEStronglyMeasurable (fun s ↦ zLim s ⟨i.val + 1, hi⟩) (volume.restrict (Icc a b)) :=
      ((continuous_apply (⟨i.val + 1, hi⟩ : Fin m)).comp_continuousOn
        hzLim_cont).aestronglyMeasurable measurableSet_Icc
    have hf_aesm : AEStronglyMeasurable fLim (volume.restrict (Icc a b)) :=
      (((continuous_signedRpow hqi_pos).comp_aestronglyMeasurable
        (h0_aesm.sub hyHat_meas.aestronglyMeasurable)).const_mul (-κ i)).add h1_aesm
    refine (integrableOn_const
      (C := |κ i| * (R_z + My) ^ qi + R_z) (hs := measure_Icc_lt_top.ne)).mono' hf_aesm ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    rw [Real.norm_eq_abs]
    dsimp only [fLim]
    have htri :=
      abs_add_le (-κ i * signedRpow qi (zLim s ⟨0, hm⟩ - yHat s)) (zLim s ⟨i.val + 1, hi⟩)
    rw [abs_mul, abs_neg, abs_signedRpow hqi_pos] at htri
    have harg : |zLim s ⟨0, hm⟩ - yHat s| ≤ R_z + My := by
      have h1 := abs_add_le (zLim s ⟨0, hm⟩) (-yHat s)
      rw [← sub_eq_add_neg, abs_neg] at h1
      have hz0 : |zLim s ⟨0, hm⟩| ≤ R_z :=
        (Real.norm_eq_abs _ ▸ norm_le_pi_norm (zLim s) ⟨0, hm⟩).trans (hzLim_norm s hs)
      linarith [hyHat_bdd s hs]
    have hpow := Real.rpow_le_rpow (abs_nonneg _) harg hqi_pos.le
    have hsucc : |zLim s ⟨i.val + 1, hi⟩| ≤ R_z :=
      (Real.norm_eq_abs _ ▸ norm_le_pi_norm (zLim s) ⟨i.val + 1, hi⟩).trans (hzLim_norm s hs)
    exact htri.trans (add_le_add (mul_le_mul_of_nonneg_left hpow (abs_nonneg _)) hsucc)
  have hfSeq_unif : TendstoUniformlyOn
      (fun k s ↦ regLevantField m hm κ yHat (((φ k : ℝ) + 1)⁻¹) s (zSeq (φ k) s) i)
      fLim atTop (Icc a b) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    let K_arg : Set ℝ := Icc (-(R_z + My)) (R_z + My)
    obtain ⟨δ_sr, hδ_sr_pos, hδ_sr⟩ := Metric.uniformContinuousOn_iff.mp
      (isCompact_Icc.uniformContinuousOn_of_continuous (continuous_signedRpow hqi_pos).continuousOn)
      (ε / (3 * (|κ i| + 1))) (by positivity)
    have hpow_zero : Tendsto (fun k : ℕ ↦ 2 * (((φ k : ℝ) + 1)⁻¹) ^ qi) atTop (𝓝 0) := by
      have harg_top : Tendsto (fun k : ℕ ↦ (φ k : ℝ) + 1) atTop atTop :=
        (tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop).atTop_add tendsto_const_nhds
      have h1 : Tendsto (fun k : ℕ ↦ 2 * ((φ k : ℝ) + 1) ^ (-qi)) atTop (𝓝 (2 * 0)) :=
        ((tendsto_rpow_neg_atTop hqi_pos).comp harg_top).const_mul 2
      rw [mul_zero] at h1
      exact h1.congr fun k ↦ by
        rw [← Real.rpow_neg_one ((φ k : ℝ) + 1),
          ← Real.rpow_mul (by positivity : 0 ≤ (φ k : ℝ) + 1), neg_one_mul]
    have hev1 := (Metric.tendsto_nhds.mp hpow_zero) (ε / (3 * (|κ i| + 1))) (by positivity)
    have hev2 := Metric.tendstoUniformlyOn_iff.mp hunif (min δ_sr (ε / 3))
      (lt_min hδ_sr_pos (by positivity))
    filter_upwards [hev1, hev2] with k hk_pow hk_z s hs
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hk_pow
    have hzk_dist : ‖zSeq (φ k) s - zLim s‖ < min δ_sr (ε / 3) := by
      simpa only [dist_eq_norm, norm_sub_rev] using hk_z s hs
    have hd0 : |zSeq (φ k) s ⟨0, hm⟩ - zLim s ⟨0, hm⟩| < δ_sr :=
      (Real.norm_eq_abs _ ▸ norm_le_pi_norm (zSeq (φ k) s - zLim s) ⟨0, hm⟩).trans_lt
        (hzk_dist.trans_le (min_le_left _ _))
    have hd1 : |zSeq (φ k) s ⟨i.val + 1, hi⟩ - zLim s ⟨i.val + 1, hi⟩| < ε / 3 :=
      (Real.norm_eq_abs _ ▸ norm_le_pi_norm (zSeq (φ k) s - zLim s) ⟨i.val + 1, hi⟩).trans_lt
        (hzk_dist.trans_le (min_le_right _ _))
    have hmem_k : zSeq (φ k) s ⟨0, hm⟩ - yHat s ∈ K_arg := by
      refine abs_le.mp ?_
      have h1 := abs_add_le (zSeq (φ k) s ⟨0, hm⟩) (-yHat s)
      rw [← sub_eq_add_neg, abs_neg] at h1
      have hz0 : |zSeq (φ k) s ⟨0, hm⟩| ≤ R_z :=
        (Real.norm_eq_abs _ ▸ norm_le_pi_norm (zSeq (φ k) s) ⟨0, hm⟩).trans
          (hzSeq_norm (φ k) s hs)
      linarith [hyHat_bdd s hs]
    have hmem_lim : zLim s ⟨0, hm⟩ - yHat s ∈ K_arg := by
      refine abs_le.mp ?_
      have h1 := abs_add_le (zLim s ⟨0, hm⟩) (-yHat s)
      rw [← sub_eq_add_neg, abs_neg] at h1
      have hz0 : |zLim s ⟨0, hm⟩| ≤ R_z :=
        (Real.norm_eq_abs _ ▸ norm_le_pi_norm (zLim s) ⟨0, hm⟩).trans (hzLim_norm s hs)
      linarith [hyHat_bdd s hs]
    have hsr_diff : |signedRpow qi (zSeq (φ k) s ⟨0, hm⟩ - yHat s) -
        signedRpow qi (zLim s ⟨0, hm⟩ - yHat s)| < ε / (3 * (|κ i| + 1)) := by
      have hd := hδ_sr _ hmem_k _ hmem_lim
        (by rw [Real.dist_eq, sub_sub_sub_cancel_right]; exact hd0)
      rwa [Real.dist_eq] at hd
    have hreg_diff := abs_regSignedRpow_sub_signedRpow_le hqi_pos
      (inv_pos.mpr (by positivity : (0 : ℝ) < (φ k : ℝ) + 1))
      (zSeq (φ k) s ⟨0, hm⟩ - yHat s)
    rw [Real.dist_eq]
    dsimp only [regLevantField, fLim]
    simp only [dite_eq_left hi]
    have hdecomp : (-κ i * signedRpow qi (zLim s ⟨0, hm⟩ - yHat s) + zLim s ⟨i.val + 1, hi⟩) -
        (-κ i * regSignedRpow qi (((φ k : ℝ) + 1)⁻¹) (zSeq (φ k) s ⟨0, hm⟩ - yHat s) +
          zSeq (φ k) s ⟨i.val + 1, hi⟩) =
        κ i * (regSignedRpow qi (((φ k : ℝ) + 1)⁻¹) (zSeq (φ k) s ⟨0, hm⟩ - yHat s) -
          signedRpow qi (zSeq (φ k) s ⟨0, hm⟩ - yHat s)) +
        κ i * (signedRpow qi (zSeq (φ k) s ⟨0, hm⟩ - yHat s) -
          signedRpow qi (zLim s ⟨0, hm⟩ - yHat s)) +
        (zLim s ⟨i.val + 1, hi⟩ - zSeq (φ k) s ⟨i.val + 1, hi⟩) := by ring
    rw [hdecomp]
    have hpos_k1 : 0 < |κ i| + 1 := by positivity
    have ht1 : |κ i * (regSignedRpow qi (((φ k : ℝ) + 1)⁻¹) (zSeq (φ k) s ⟨0, hm⟩ - yHat s) -
        signedRpow qi (zSeq (φ k) s ⟨0, hm⟩ - yHat s))| ≤ ε / 3 := by
      rw [abs_mul]
      calc |κ i| * |regSignedRpow qi (((φ k : ℝ) + 1)⁻¹) (zSeq (φ k) s ⟨0, hm⟩ - yHat s) -
              signedRpow qi (zSeq (φ k) s ⟨0, hm⟩ - yHat s)|
          ≤ (|κ i| + 1) * (ε / (3 * (|κ i| + 1))) :=
            mul_le_mul (by linarith) (hreg_diff.trans hk_pow.le) (abs_nonneg _) hpos_k1.le
        _ = ε / 3 := by field_simp [hpos_k1.ne']
    have ht2 : |κ i * (signedRpow qi (zSeq (φ k) s ⟨0, hm⟩ - yHat s) -
        signedRpow qi (zLim s ⟨0, hm⟩ - yHat s))| ≤ ε / 3 := by
      rw [abs_mul]
      calc |κ i| * |signedRpow qi (zSeq (φ k) s ⟨0, hm⟩ - yHat s) -
              signedRpow qi (zLim s ⟨0, hm⟩ - yHat s)|
          ≤ (|κ i| + 1) * (ε / (3 * (|κ i| + 1))) :=
            mul_le_mul (by linarith) hsr_diff.le (abs_nonneg _) hpos_k1.le
        _ = ε / 3 := by field_simp [hpos_k1.ne']
    have ht3 : |zLim s ⟨i.val + 1, hi⟩ - zSeq (φ k) s ⟨i.val + 1, hi⟩| < ε / 3 := by
      rwa [abs_sub_comm]
    calc |κ i * (regSignedRpow qi (((φ k : ℝ) + 1)⁻¹) (zSeq (φ k) s ⟨0, hm⟩ - yHat s) -
            signedRpow qi (zSeq (φ k) s ⟨0, hm⟩ - yHat s)) +
          κ i * (signedRpow qi (zSeq (φ k) s ⟨0, hm⟩ - yHat s) -
            signedRpow qi (zLim s ⟨0, hm⟩ - yHat s)) +
          (zLim s ⟨i.val + 1, hi⟩ - zSeq (φ k) s ⟨i.val + 1, hi⟩)|
        ≤ |κ i * (regSignedRpow qi (((φ k : ℝ) + 1)⁻¹) (zSeq (φ k) s ⟨0, hm⟩ - yHat s) -
            signedRpow qi (zSeq (φ k) s ⟨0, hm⟩ - yHat s)) +
            κ i * (signedRpow qi (zSeq (φ k) s ⟨0, hm⟩ - yHat s) -
              signedRpow qi (zLim s ⟨0, hm⟩ - yHat s))| +
            |zLim s ⟨i.val + 1, hi⟩ - zSeq (φ k) s ⟨i.val + 1, hi⟩| := abs_add_le _ _
      _ ≤ |κ i * (regSignedRpow qi (((φ k : ℝ) + 1)⁻¹) (zSeq (φ k) s ⟨0, hm⟩ - yHat s) -
            signedRpow qi (zSeq (φ k) s ⟨0, hm⟩ - yHat s))| +
            |κ i * (signedRpow qi (zSeq (φ k) s ⟨0, hm⟩ - yHat s) -
              signedRpow qi (zLim s ⟨0, hm⟩ - yHat s))| +
            |zLim s ⟨i.val + 1, hi⟩ - zSeq (φ k) s ⟨i.val + 1, hi⟩| :=
          add_le_add (abs_add_le _ _) le_rfl
      _ < ε / 3 + ε / 3 + ε / 3 := add_lt_add_of_le_of_lt (add_le_add ht1 ht2) ht3
      _ = ε := by ring
  refine ⟨hfLim_int, fun t ht ↦ ?_⟩
  have hsub : uIcc a t ⊆ uIcc a b := by
    rw [uIcc_of_le ht.1, uIcc_of_le hab.le]; exact Icc_subset_Icc_right ht.2
  have hint_lim : Tendsto
      (fun k ↦ ∫ s in a..t, regLevantField m hm κ yHat (((φ k : ℝ) + 1)⁻¹) s (zSeq (φ k) s) i)
      atTop (𝓝 (∫ s in a..t, fLim s)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hlen : 0 < b - a + 1 := by linarith
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hfSeq_unif (ε / (b - a + 1)) (by positivity)]
      with k hk
    have hfk_i : IntervalIntegrable
        (fun s ↦ regLevantField m hm κ yHat (((φ k : ℝ) + 1)⁻¹) s (zSeq (φ k) s) i)
        volume a t :=
      intervalIntegrable_proj ht.1 ((hzSeq_int (φ k)).mono_set hsub) i
    rw [Real.dist_eq, ← intervalIntegral.integral_sub hfk_i (hfLim_int.mono_set hsub)]
    have hpt : ∀ s ∈ uIoc a t,
        ‖regLevantField m hm κ yHat (((φ k : ℝ) + 1)⁻¹) s (zSeq (φ k) s) i - fLim s‖ ≤
          ε / (b - a + 1) :=
      fun s hs ↦ by
        have hs_ab : s ∈ Icc a b := uIcc_of_le hab.le ▸ hsub (uIoc_subset_uIcc hs)
        have hd := hk s hs_ab
        rw [Real.dist_eq, abs_sub_comm] at hd
        rw [Real.norm_eq_abs]; exact hd.le
    have hint := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht.1)] at hint
    calc |∫ x in a..t,
            (regLevantField m hm κ yHat (((φ k : ℝ) + 1)⁻¹) x (zSeq (φ k) x) i - fLim x)|
        ≤ (ε / (b - a + 1)) * (t - a) := hint
      _ < (ε / (b - a + 1)) * (b - a + 1) :=
          mul_lt_mul_of_pos_left (by linarith [ht.2]) (by positivity)
      _ = ε := by field_simp [hlen.ne']
  have hrep_k : ∀ k : ℕ, zSeq (φ k) t i = zSeq (φ k) a i +
      ∫ s in a..t, regLevantField m hm κ yHat (((φ k : ℝ) + 1)⁻¹) s (zSeq (φ k) s) i :=
    fun k ↦ by
      have hr := congrFun (hzSeq_rep (φ k) t ht) i
      rwa [Pi.add_apply, intervalIntegral_proj ((hzSeq_int (φ k)).mono_set hsub) i] at hr
  have hlhs : Tendsto (fun k ↦ zSeq (φ k) t i) atTop (𝓝 (zLim t i)) :=
    ((continuous_apply i).continuousAt.tendsto).comp (hunif.tendsto_at ht)
  have hrhs : Tendsto (fun k ↦ zSeq (φ k) a i +
      ∫ s in a..t, regLevantField m hm κ yHat (((φ k : ℝ) + 1)⁻¹) s (zSeq (φ k) s) i)
      atTop (𝓝 (zLim a i + ∫ s in a..t, fLim s)) :=
    (((continuous_apply i).continuousAt.tendsto).comp
      (hunif.tendsto_at (left_mem_Icc.mpr hab.le))).add hint_lim
  exact tendsto_nhds_unique hlhs (hrhs.congr fun k ↦ (hrep_k k).symm)

/-- **Finite-Horizon Levant Sliding-Mode Filippov Existence Theorem on `[a, b]`**:
for every order `1 ≤ m`, nonnegative sliding-mode gains `0 ≤ κ i`, compact interval `a ≤ b`,
measurable bounded input `|yHat t| ≤ M` on `[a, b]`, and initial state `za : Fin m → ℝ`, there
exists a Filippov solution `z` on `[a, b]` of `PaperLib.ODE.levantDifferentiatorField m κ yHat`
with `z a = za`. -/
theorem exists_levantDifferentiatorSolOn {m : ℕ} (hm : 1 ≤ m) {a b M : ℝ}
    {κ : Fin m → ℝ} {yHat : ℝ → ℝ} (hκ : ∀ i : Fin m, 0 ≤ κ i) (hab : a ≤ b)
    (hyHat_meas : Measurable yHat) (hyHat_bdd : ∀ t ∈ Icc a b, |yHat t| ≤ M)
    (za : Fin m → ℝ) :
    ∃ z : ℝ → Fin m → ℝ, z a = za ∧
      IsNonautDiffInclusionSolOn (levantDifferentiatorField m κ yHat) a b z := by
  classical
  rcases hab.eq_or_lt with rfl | hab_lt
  · refine ⟨fun _ ↦ za, rfl, isNonautDiffInclusionSolOn_iff.mpr
      ⟨fun _ ↦ 0, intervalIntegrable_const, fun t _ ↦ by simp, ?_⟩⟩
    exact (ae_restrict_iff' measurableSet_Icc).mpr <|
      (show ∀ᵐ t : ℝ, t ≠ a by simp [ae_iff, measure_singleton]).mono
        fun t ht hmem ↦ absurd (le_antisymm hmem.2 hmem.1) ht
  have hM : 0 ≤ M := (abs_nonneg (yHat a)).trans (hyHat_bdd a (left_mem_Icc.mpr hab))
  have hcg := fun j : ℕ ↦
    regLevantField_caratheodory_and_growth (κ := κ) hm hab_lt hyHat_meas hM hyHat_bdd
      (ε := ((j : ℝ) + 1)⁻¹) (inv_pos.mpr (by positivity))
      (inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) j]))
  let hf_car : ∀ j : ℕ,
      IsCaratheodoryLipschitzOn (regLevantField m hm κ yHat (((j : ℝ) + 1)⁻¹)) a b
        (fun _ ↦ (hcg j).1.choose) := fun j ↦ (hcg j).1.choose_spec
  let zSeq : ℕ → ℝ → Fin m → ℝ := fun j ↦ (hf_car j).forwardSol za
  have hz_init : ∀ j, zSeq j a = za := fun j ↦ (hf_car j).forwardSol_initial za
  have hz_cont : ∀ j, ContinuousOn (zSeq j) (Icc a b) := fun j ↦
    (hf_car j).continuousOn_forwardSol za
  have hf_int : ∀ j : ℕ, IntervalIntegrable
      (fun s ↦ regLevantField m hm κ yHat (((j : ℝ) + 1)⁻¹) s (zSeq j s)) volume a b :=
    fun j ↦ (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
      ((hf_car j).integrableOn_comp (hz_cont j))
  have hz_rep : ∀ j, ∀ t ∈ Icc a b,
      zSeq j t = zSeq j a +
        ∫ s in a..t, regLevantField m hm κ yHat (((j : ℝ) + 1)⁻¹) s (zSeq j s) :=
    fun j t ht ↦ by rw [hz_init j]; exact (hf_car j).forwardSol_eq_add_intervalIntegral za t ht
  obtain ⟨A_g, hAg_def⟩ : ∃ x : ℝ, x = (∑ l : Fin m, |κ l|) + 1 := ⟨_, rfl⟩
  obtain ⟨B_g, hBg_def⟩ : ∃ x : ℝ, x = (∑ l : Fin m, |κ l|) * (M + 1) + 1 := ⟨_, rfl⟩
  have hAg_nn : 0 ≤ A_g := by
    rw [hAg_def]; exact add_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) zero_le_one
  have hBg_nn : 0 ≤ B_g := by
    rw [hBg_def]
    exact add_nonneg (mul_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (by positivity))
      zero_le_one
  obtain ⟨R_z, hRz_def⟩ :
      ∃ x : ℝ, x = (‖za‖ + B_g * (b - a)) * Real.exp (A_g * (b - a)) := ⟨_, rfl⟩
  have hRz_nn : 0 ≤ R_z := by
    rw [hRz_def]
    exact mul_nonneg (add_nonneg (norm_nonneg za) (mul_nonneg hBg_nn (sub_pos.mpr hab_lt).le))
      (Real.exp_nonneg _)
  have hzSeq_norm : ∀ j, ∀ t ∈ Icc a b, ‖zSeq j t‖ ≤ R_z := fun j t ht ↦ by
    have hgron := le_mul_exp_integral_of_le_add_integral_mul_l1
      (u := fun s ↦ ‖zSeq j s‖) (k := fun _ ↦ A_g) (a := a) (b := b)
      (C := ‖za‖ + B_g * (b - a))
      (hz_cont j).norm (integrableOn_const (hs := measure_Icc_lt_top.ne))
      (Eventually.of_forall fun _ ↦ hAg_nn)
      (fun r hr ↦ by
        have hsub : uIcc a r ⊆ uIcc a b := by
          rw [uIcc_of_le hr.1, uIcc_of_le hab]; exact Icc_subset_Icc_right hr.2
        have hrep_r := hz_rep j r hr
        rw [hz_init j] at hrep_r
        have hn1 : ‖zSeq j r‖ ≤ ‖za‖ +
            ∫ s in a..r, ‖regLevantField m hm κ yHat (((j : ℝ) + 1)⁻¹) s (zSeq j s)‖ := by
          rw [hrep_r]
          exact (norm_add_le _ _).trans
            (add_le_add le_rfl (intervalIntegral.norm_integral_le_integral_norm hr.1))
        have hn2 : (∫ s in a..r,
              ‖regLevantField m hm κ yHat (((j : ℝ) + 1)⁻¹) s (zSeq j s)‖) ≤
            (∫ s in a..r, A_g * ‖zSeq j s‖) + B_g * (b - a) := by
          have hi_lhs : IntervalIntegrable
              (fun s ↦ ‖regLevantField m hm κ yHat (((j : ℝ) + 1)⁻¹) s (zSeq j s)‖)
              volume a r :=
            ((hf_int j).mono_set hsub).norm
          have hi_rhs : IntervalIntegrable (fun s ↦ A_g * ‖zSeq j s‖ + B_g) volume a r :=
            (((hz_cont j).norm.const_mul A_g).mono
              (Icc_subset_Icc_right hr.2)).intervalIntegrable_of_Icc hr.1
              |>.add intervalIntegrable_const
          have hmono := intervalIntegral.integral_mono_on hr.1 hi_lhs hi_rhs fun s hs ↦ by
            have hs_ab : s ∈ Icc a b := ⟨hs.1, hs.2.trans hr.2⟩
            simpa only [← hAg_def, ← hBg_def] using (hcg j).2 s hs_ab (zSeq j s)
          rw [intervalIntegral.integral_add
            ((((hz_cont j).norm.const_mul A_g).mono
              (Icc_subset_Icc_right hr.2)).intervalIntegrable_of_Icc hr.1)
            intervalIntegrable_const,
            intervalIntegral.integral_const, smul_eq_mul] at hmono
          have hlen_le : (r - a) * B_g ≤ B_g * (b - a) := by
            rw [mul_comm]
            exact mul_le_mul_of_nonneg_left (by linarith [hr.2]) hBg_nn
          linarith
        linarith) t ht
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm (t - a) A_g] at hgron
    have hexp_le : Real.exp (A_g * (t - a)) ≤ Real.exp (A_g * (b - a)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [ht.2]) hAg_nn)
    rw [hRz_def]
    exact hgron.trans (mul_le_mul_of_nonneg_left hexp_le
      (add_nonneg (norm_nonneg za) (mul_nonneg hBg_nn (sub_pos.mpr hab_lt).le)))
  obtain ⟨M_lip, hMlip_def⟩ : ∃ x : ℝ, x = A_g * R_z + B_g := ⟨_, rfl⟩
  have hMlip_nn : 0 ≤ M_lip := by rw [hMlip_def]; positivity
  have hzSeq_lip : ∀ j, LipschitzOnWith M_lip.toNNReal (zSeq j) (Icc a b) := fun j ↦
    IsAbsolutelyContinuousOn.lipschitzOnWith_of_ae_norm_le (hf_int j) (hz_rep j)
      ((ae_restrict_mem measurableSet_Icc).mono fun s hs ↦ by
        rw [Real.coe_toNNReal M_lip hMlip_nn, hMlip_def]
        have hg := (hcg j).2 s hs (zSeq j s)
        rw [← hAg_def, ← hBg_def] at hg
        exact hg.trans (add_le_add (mul_le_mul_of_nonneg_left (hzSeq_norm j s hs) hAg_nn) le_rfl))
  have hmem_ball : ∀ j, ∀ t ∈ Icc a b, zSeq j t ∈ closedBall (0 : Fin m → ℝ) R_z :=
    fun j t ht ↦ mem_closedBall_zero_iff.mpr (hzSeq_norm j t ht)
  obtain ⟨φ, zLim, hφ, _, hzLim_lip, hunif⟩ :=
    exists_subseq_tendstoUniformlyOn_Icc (isCompact_closedBall (0 : Fin m → ℝ) R_z)
      hmem_ball hzSeq_lip
  have hzLim_a : zLim a = za := tendsto_nhds_unique (hunif.tendsto_at (left_mem_Icc.mpr hab))
    (by simpa only [hz_init] using tendsto_const_nhds)
  let i_last : Fin m := ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩
  have hlast_lip_seq : ∀ j, LipschitzOnWith (κ i_last).toNNReal (fun t ↦ zSeq j t i_last)
      (Icc a b) := fun j ↦ by
    have hfi : IntervalIntegrable
        (fun s ↦ regLevantField m hm κ yHat (((j : ℝ) + 1)⁻¹) s (zSeq j s) i_last) volume a b :=
      intervalIntegrable_proj hab (hf_int j) i_last
    have hrepi : ∀ t ∈ Icc a b, zSeq j t i_last = zSeq j a i_last +
        ∫ s in a..t, regLevantField m hm κ yHat (((j : ℝ) + 1)⁻¹) s (zSeq j s) i_last :=
      fun t ht ↦ by
        have hsub : uIcc a t ⊆ uIcc a b := by
          rw [uIcc_of_le ht.1, uIcc_of_le hab]; exact Icc_subset_Icc_right ht.2
        have hr := congrFun (hz_rep j t ht) i_last
        rwa [Pi.add_apply, intervalIntegral_proj ((hf_int j).mono_set hsub) i_last] at hr
    refine IsAbsolutelyContinuousOn.lipschitzOnWith_of_ae_norm_le hfi hrepi
      (Eventually.of_forall fun s ↦ ?_)
    rw [Real.norm_eq_abs, Real.coe_toNNReal _ (hκ i_last)]
    dsimp only [regLevantField, i_last]
    simp only [Nat.sub_add_cancel hm, lt_self_iff_false, dite_false, abs_mul, abs_neg,
      abs_of_nonneg (hκ _)]
    exact mul_le_of_le_one_right (hκ _) (abs_satSgn_le_one _ _)
  have hlast_lip : LipschitzOnWith (κ i_last).toNNReal (fun t ↦ zLim t i_last) (Icc a b) :=
    lipschitzOnWith_iff_dist_le_mul.mpr fun s hs t ht ↦
      le_of_tendsto
        ((((continuous_apply i_last).continuousAt.tendsto.comp (hunif.tendsto_at hs)).dist
          ((continuous_apply i_last).continuousAt.tendsto.comp (hunif.tendsto_at ht))))
        (Eventually.of_forall fun k ↦
          (lipschitzOnWith_iff_dist_le_mul.mp (hlast_lip_seq (φ k))) s hs t ht)
  obtain ⟨v_last, hv_last_int, hrep_last, hae_vlast⟩ :=
    lipschitzOnWith_isAbsolutelyContinuousOn hab hlast_lip
  let v : ℝ → Fin m → ℝ := fun s i ↦
    if h : i.val + 1 < m then
      -κ i * signedRpow (((m - (i.val + 1) : ℕ) : ℝ) / (m : ℝ)) (zLim s ⟨0, hm⟩ - yHat s) +
        zLim s ⟨i.val + 1, h⟩
    else v_last s
  have hv_int_coord : ∀ i : Fin m, IntervalIntegrable (fun s ↦ v s i) volume a b := fun i ↦ by
    by_cases h : i.val + 1 < m
    · simp only [v, dite_eq_left h]
      exact (subcoord_integral_limit_of_unif hm hab_lt hyHat_meas hyHat_bdd hφ
        hzSeq_norm hzLim_lip.continuousOn hunif hf_int hz_rep h).1
    · simp only [v, dite_eq_right h]; exact hv_last_int
  have hv_int : IntervalIntegrable v volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr <|
      integrableOn_pi_fin fun i ↦
        (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp (hv_int_coord i)
  have hzLim_rep : ∀ t ∈ Icc a b, zLim t = zLim a + ∫ s in a..t, v s := fun t ht ↦ by
    ext i
    have hsub : uIcc a t ⊆ uIcc a b := by
      rw [uIcc_of_le ht.1, uIcc_of_le hab]; exact Icc_subset_Icc_right ht.2
    rw [Pi.add_apply, intervalIntegral_proj (hv_int.mono_set hsub) i]
    by_cases h : i.val + 1 < m
    · simp only [v, dite_eq_left h]
      exact (subcoord_integral_limit_of_unif hm hab_lt hyHat_meas hyHat_bdd hφ
        hzSeq_norm hzLim_lip.continuousOn hunif hf_int hz_rep h).2 t ht
    · simp only [v, dite_eq_right h]
      have hi_eq : i = i_last := Fin.ext (by dsimp only [i_last]; have := i.isLt; omega)
      rw [hi_eq]; exact hrep_last t ht
  have hpart_int : ∀ (g : ℝ → ℝ), Measurable g → (∀ t ∈ Icc a b, |g t| ≤ M) →
      ∀ q : ℚ, IntervalIntegrable (fun s ↦ max 0 (g s - (q : ℝ))) volume a b :=
    fun g hg_m hg_b q ↦ (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr <|
      (integrableOn_const (C := M + |(q : ℝ)|) (hs := measure_Icc_lt_top.ne)).mono'
        (measurable_const.max (hg_m.sub measurable_const)).aestronglyMeasurable
        ((ae_restrict_mem measurableSet_Icc).mono fun s hs ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left 0 _)]
          have htri := abs_add_le (g s) (-(q : ℝ))
          rw [← sub_eq_add_neg, abs_neg] at htri
          exact max_le (by positivity) ((le_abs_self _).trans
            (htri.trans (add_le_add (hg_b s hs) le_rfl))))
  have hae_pos : ∀ᵐ t ∂(volume.restrict (Icc a b)), ∀ q : ℚ,
      HasDerivAt (fun r ↦ ∫ s in a..r, max 0 (yHat s - (q : ℝ))) (max 0 (yHat t - (q : ℝ))) t := by
    rw [ae_all_iff]; intro q; rw [ae_restrict_iff' measurableSet_Icc]
    exact ((hpart_int yHat hyHat_meas hyHat_bdd q).ae_hasDerivAt_integral).mono
      fun t ht htmem ↦ ht (uIcc_of_le hab ▸ htmem) a left_mem_uIcc
  have hae_neg : ∀ᵐ t ∂(volume.restrict (Icc a b)), ∀ q : ℚ,
      HasDerivAt (fun r ↦ ∫ s in a..r, max 0 (-yHat s - (q : ℝ)))
        (max 0 (-yHat t - (q : ℝ))) t := by
    rw [ae_all_iff]; intro q; rw [ae_restrict_iff' measurableSet_Icc]
    exact ((hpart_int (fun s ↦ -yHat s) hyHat_meas.neg
      (fun s hs ↦ by simpa only [abs_neg] using hyHat_bdd s hs) q).ae_hasDerivAt_integral).mono
      fun t ht htmem ↦ ht (uIcc_of_le hab ▸ htmem) a left_mem_uIcc
  have hunif_u0 :
      TendstoUniformlyOn (fun k s ↦ zSeq (φ k) s ⟨0, hm⟩) (fun s ↦ zLim s ⟨0, hm⟩)
        atTop (Icc a b) :=
    Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦
      (Metric.tendstoUniformlyOn_iff.mp hunif ε hε).mono fun k hk s hs ↦ by
        rw [Real.dist_eq]
        exact (Real.norm_eq_abs _ ▸ norm_le_pi_norm (zLim s - zSeq (φ k) s) ⟨0, hm⟩).trans_lt
          (by simpa only [dist_eq_norm] using hk s hs)
  have hunif_w :
      TendstoUniformlyOn (fun k s ↦ zSeq (φ k) s i_last) (fun s ↦ zLim s i_last)
        atTop (Icc a b) :=
    Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦
      (Metric.tendstoUniformlyOn_iff.mp hunif ε hε).mono fun k hk s hs ↦ by
        rw [Real.dist_eq]
        exact (Real.norm_eq_abs _ ▸ norm_le_pi_norm (zLim s - zSeq (φ k) s) i_last).trans_lt
          (by simpa only [dist_eq_norm] using hk s hs)
  have hf_last_int : ∀ k, IntervalIntegrable
      (fun s ↦ -κ i_last * satSgn (((φ k : ℝ) + 1)⁻¹) (zSeq (φ k) s ⟨0, hm⟩ - yHat s))
      volume a b := fun k ↦ by
    have hfi : IntervalIntegrable
        (fun s ↦ regLevantField m hm κ yHat (((φ k : ℝ) + 1)⁻¹) s (zSeq (φ k) s) i_last)
        volume a b :=
      intervalIntegrable_proj hab (hf_int (φ k)) i_last
    simpa only [regLevantField, i_last, Nat.sub_add_cancel hm, lt_self_iff_false, dite_false]
      using hfi
  have hwSeq_diff : ∀ k t₁ t₂, t₁ ∈ Icc a b → t₂ ∈ Icc a b → t₁ ≤ t₂ →
      zSeq (φ k) t₂ i_last - zSeq (φ k) t₁ i_last =
        ∫ s in t₁..t₂, (-κ i_last * satSgn (((φ k : ℝ) + 1)⁻¹) (zSeq (φ k) s ⟨0, hm⟩ - yHat s)) :=
    fun k t₁ t₂ ht₁ ht₂ hle ↦ by
      have hs1 : uIcc a t₁ ⊆ uIcc a b := by
        rw [uIcc_of_le ht₁.1, uIcc_of_le hab]; exact Icc_subset_Icc_right ht₁.2
      have hs2 : uIcc t₁ t₂ ⊆ uIcc a b := by
        rw [uIcc_of_le hle, uIcc_of_le hab]; exact Icc_subset_Icc ht₁.1 ht₂.2
      have hsub_full : uIcc a t₂ ⊆ uIcc a b := by
        rw [uIcc_of_le ht₂.1, uIcc_of_le hab]; exact Icc_subset_Icc_right ht₂.2
      have hr2 := congrFun (hz_rep (φ k) t₂ ht₂) i_last
      have hr1 := congrFun (hz_rep (φ k) t₁ ht₁) i_last
      rw [Pi.add_apply, intervalIntegral_proj ((hf_int (φ k)).mono_set hsub_full) i_last] at hr2
      rw [Pi.add_apply, intervalIntegral_proj ((hf_int (φ k)).mono_set hs1) i_last] at hr1
      simp only [regLevantField, i_last, Nat.sub_add_cancel hm, lt_self_iff_false,
        dite_false] at hr1 hr2 ⊢
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        ((hf_last_int k).mono_set hs1) ((hf_last_int k).mono_set hs2)
      dsimp only [i_last] at hadj
      linarith
  refine ⟨zLim, hzLim_a, isNonautDiffInclusionSolOn_iff.mpr ⟨v, hv_int, hzLim_rep, ?_⟩⟩
  filter_upwards [hae_vlast, hae_pos, hae_neg, ae_restrict_mem measurableSet_Icc,
    ae_ne_point b a b] with t ⟨hd_w, hv_norm⟩ hd_pos hd_neg htmem htb
  rw [Real.norm_eq_abs, Real.coe_toNNReal _ (hκ i_last)] at hv_norm
  rw [mem_levantDifferentiatorField_iff]
  intro i
  have h0eq : (⟨0, i.pos⟩ : Fin m) = ⟨0, hm⟩ := rfl
  dsimp only
  rw [h0eq]
  by_cases h : i.val + 1 < m
  · simp only [dite_eq_left h, v]
  · simp only [dite_eq_right h, v]
    have hi_eq : i = i_last := Fin.ext (by dsimp only [i_last]; have := i.isLt; omega)
    rw [hi_eq]
    have hu0_cont : ContinuousOn (fun s ↦ zLim s ⟨0, hm⟩) (Icc a b) :=
      (continuous_apply (⟨0, hm⟩ : Fin m)).comp_continuousOn hzLim_lip.continuousOn
    rcases (hκ i_last).eq_or_lt with hκ0 | hκ_pos
    · rw [← hκ0] at hv_norm ⊢
      exact ⟨scalarSgn (zLim t ⟨0, hm⟩ - yHat t), scalarSgn_mem_setValuedSgn _,
        by rw [abs_nonpos_iff.mp hv_norm]; ring⟩
    · rcases lt_trichotomy (zLim t ⟨0, hm⟩ - yHat t) 0 with hlt | heq | hgt
      · have hunif_u0_neg :
            TendstoUniformlyOn (fun k s ↦ -zSeq (φ k) s ⟨0, hm⟩) (fun s ↦ -zLim s ⟨0, hm⟩)
              atTop (Icc a b) :=
          Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦
            (Metric.tendstoUniformlyOn_iff.mp hunif_u0 ε hε).mono fun k hk s hs ↦ by
              simpa only [dist_neg_neg] using hk s hs
        have hunif_w_neg :
            TendstoUniformlyOn (fun k s ↦ -zSeq (φ k) s i_last) (fun s ↦ -zLim s i_last)
              atTop (Icc a b) :=
          Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦
            (Metric.tendstoUniformlyOn_iff.mp hunif_w ε hε).mono fun k hk s hs ↦ by
              simpa only [dist_neg_neg] using hk s hs
        have hf_neg_eq : ∀ k s,
            -κ i_last * satSgn (((φ k : ℝ) + 1)⁻¹) (-zSeq (φ k) s ⟨0, hm⟩ - -yHat s) =
              -(-κ i_last * satSgn (((φ k : ℝ) + 1)⁻¹) (zSeq (φ k) s ⟨0, hm⟩ - yHat s)) :=
          fun k s ↦ by
            rw [show -zSeq (φ k) s ⟨0, hm⟩ - -yHat s = -(zSeq (φ k) s ⟨0, hm⟩ - yHat s) by ring,
              satSgn_neg]; ring
        have hf_neg_int : ∀ k, IntervalIntegrable
            (fun s ↦ -κ i_last * satSgn (((φ k : ℝ) + 1)⁻¹) (-zSeq (φ k) s ⟨0, hm⟩ - -yHat s))
            volume a b :=
          fun k ↦ ((hf_last_int k).neg).congr_ae <| (ae_restrict_iff' measurableSet_uIoc).mpr <|
            Eventually.of_forall fun s _ ↦ (hf_neg_eq k s).symm
        have hneg_vt := slope_eq_neg_kappa_sensor_of_gt hκ_pos hφ hunif_u0_neg hunif_w_neg
          hu0_cont.neg hf_neg_int (fun k t₁ t₂ ht₁ ht₂ hle ↦ by
            simp_rw [hf_neg_eq, intervalIntegral.integral_neg]
            linarith [hwSeq_diff k t₁ t₂ ht₁ ht₂ hle])
          (hpart_int (fun s ↦ -yHat s) hyHat_meas.neg
            (fun s hs ↦ by simpa only [abs_neg] using hyHat_bdd s hs))
          htmem (htmem.2.lt_of_ne htb) hd_w.neg hd_neg (by linarith)
        exact ⟨-1, by rw [setValuedSgn_of_neg hlt]; rfl, by linarith⟩
      · refine ⟨-v_last t / κ i_last, ?_, by field_simp [hκ_pos.ne']⟩
        rw [heq, mem_setValuedSgn_iff, abs_zero, zero_mul, abs_div, abs_neg,
          abs_of_pos hκ_pos, div_le_one hκ_pos]
        exact ⟨hv_norm, rfl⟩
      · have hvt := slope_eq_neg_kappa_sensor_of_gt hκ_pos hφ hunif_u0 hunif_w hu0_cont
          hf_last_int hwSeq_diff (hpart_int yHat hyHat_meas hyHat_bdd)
          htmem (htmem.2.lt_of_ne htb) hd_w hd_pos (sub_pos.mp hgt)
        exact ⟨1, by rw [setValuedSgn_of_pos hgt]; rfl, by linarith⟩

/-- **Global Levant Sliding-Mode Filippov Existence Theorem on `[t₀, ∞)`**:
for every differentiation order `1 ≤ m`, initial time `t₀ : ℝ`, nonnegative sliding-mode gains
`0 ≤ κ i`, measurable input `yHat` bounded on every `[t₀, T]`, and initial state `zt₀ : Fin m → ℝ`,
there exists a global forward Filippov solution `z` on `[t₀, ∞)` of
`PaperLib.ODE.levantDifferentiatorField m κ yHat` with `z t₀ = zt₀`. -/
theorem exists_levantDifferentiatorSolFrom {m : ℕ} (hm : 1 ≤ m) (t₀ : ℝ) {κ : Fin m → ℝ}
    {yHat : ℝ → ℝ} (hκ : ∀ i : Fin m, 0 ≤ κ i) (hyHat_meas : Measurable yHat)
    (hyHat_bdd : ∀ T : ℝ, ∃ M : ℝ, ∀ t ∈ Icc t₀ T, |yHat t| ≤ M) (zt₀ : Fin m → ℝ) :
    ∃ z : ℝ → Fin m → ℝ, z t₀ = zt₀ ∧
      IsNonautDiffInclusionSolFrom (levantDifferentiatorField m κ yHat) t₀ z := by
  classical
  let F := levantDifferentiatorField m κ yHat
  have hex_unit : ∀ (N : ℕ) (w₀ : Fin m → ℝ), ∃ σ : ℝ → Fin m → ℝ,
      σ (t₀ + N) = w₀ ∧ IsNonautDiffInclusionSolOn F (t₀ + N) (t₀ + (N + 1 : ℕ)) σ :=
    fun N w₀ ↦ by
      obtain ⟨M, hM⟩ := hyHat_bdd (t₀ + (N + 1 : ℕ))
      exact exists_levantDifferentiatorSolOn hm hκ (by push_cast; linarith) hyHat_meas
        (fun t ht ↦ hM t ⟨by linarith [ht.1, Nat.cast_nonneg (α := ℝ) N], ht.2⟩) w₀
  let step : ℕ → ((Fin m → ℝ) × (ℝ → Fin m → ℝ)) :=
    Nat.rec (zt₀, (hex_unit 0 zt₀).choose) fun N p ↦
      let wNext := p.2 (t₀ + (N + 1 : ℕ)); (wNext, (hex_unit (N + 1) wNext).choose)
  let σ (N : ℕ) : ℝ → Fin m → ℝ := (step N).2
  have hσ_sol (N : ℕ) : IsNonautDiffInclusionSolOn F (t₀ + N) (t₀ + (N + 1 : ℕ)) (σ N) := by
    cases N with
    | zero => exact (hex_unit 0 zt₀).choose_spec.2
    | succ N => exact (hex_unit (N + 1) _).choose_spec.2
  have hσ_init : σ 0 t₀ = zt₀ := by
    change (hex_unit 0 zt₀).choose t₀ = zt₀
    simpa only [Nat.cast_zero, add_zero] using (hex_unit 0 zt₀).choose_spec.1
  have hσ_match (N : ℕ) : σ (N + 1) (t₀ + (N + 1 : ℕ)) = σ N (t₀ + (N + 1 : ℕ)) :=
    (hex_unit (N + 1) ((step N).2 (t₀ + (N + 1 : ℕ)))).choose_spec.1
  let z : ℝ → Fin m → ℝ := fun t ↦ if t ≤ t₀ then zt₀ else σ ⌊t - t₀⌋₊ t
  have hz_t₀ : z t₀ = zt₀ := ite_eq_left le_rfl
  have hz_nat (N : ℕ) : z (t₀ + (N + 1 : ℕ)) = σ (N + 1) (t₀ + (N + 1 : ℕ)) := by
    dsimp only [z]; rw [ite_eq_right (not_le_of_gt (by push_cast; linarith)),
      add_sub_cancel_left, Nat.floor_natCast]
  have hz_cell (N : ℕ) {t : ℝ} (ht : t ∈ Icc (t₀ + N) (t₀ + (N + 1 : ℕ))) : z t = σ N t := by
    rcases eq_or_lt_of_le ht.1 with rfl | hlt1
    · cases N with | zero => simp [z, hσ_init] | succ N => exact hz_nat N
    · have hgt : t₀ < t := lt_of_le_of_lt (by linarith [Nat.cast_nonneg (α := ℝ) N]) hlt1
      rcases eq_or_lt_of_le ht.2 with rfl | hlt2
      · rw [hz_nat N, hσ_match N]
      · have hfl : ⌊t - t₀⌋₊ = N := (Nat.floor_eq_iff (sub_nonneg.mpr hgt.le)).mpr
          ⟨by linarith, by push_cast at hlt2; linarith⟩
        dsimp only [z]; rw [ite_eq_right (not_le_of_gt hgt), hfl]
  have hz_N : ∀ N : ℕ, 0 < N → IsNonautDiffInclusionSolOn F t₀ (t₀ + N) z := fun N hN ↦ by
    induction N with
    | zero => exact absurd hN (lt_irrefl 0)
    | succ N ih => cases N with
      | zero =>
        obtain ⟨v, hv, hrep, hae⟩ := isNonautDiffInclusionSolOn_iff.mp (hσ_sol 0)
        simp only [Nat.cast_zero, add_zero] at hv hrep hae ⊢
        refine isNonautDiffInclusionSolOn_iff.mpr ⟨v, hv, fun t ht ↦ ?_,
          (hae.and (ae_restrict_mem measurableSet_Icc)).mono fun t ⟨_, h2⟩ ↦
            by rwa [hz_cell 0 (by simpa using h2)]⟩
        rw [hz_cell 0 (by simpa using ht), hz_t₀, ← hσ_init]; exact hrep t ht
      | succ N =>
        obtain ⟨v, hv, hrep, hae⟩ := isNonautDiffInclusionSolOn_iff.mp (hσ_sol (N + 1))
        have hnext : IsNonautDiffInclusionSolOn F (t₀ + (N + 1 : ℕ)) (t₀ + (N + 2 : ℕ)) z :=
          isNonautDiffInclusionSolOn_iff.mpr ⟨v, hv, fun t ht ↦ by
            rw [hz_cell (N + 1) ht,
              hz_cell (N + 1) (left_mem_Icc.mpr (by push_cast; linarith))]; exact hrep t ht,
            (hae.and (ae_restrict_mem measurableSet_Icc)).mono fun t ⟨_, h2⟩ ↦
              by rwa [hz_cell (N + 1) h2]⟩
        simpa only [ite_self] using (ih (Nat.succ_pos N)).concat
          (by linarith [Nat.cast_nonneg (α := ℝ) N]) (by push_cast; linarith) hnext rfl
  have hsol_all : ∀ T > t₀, IsNonautDiffInclusionSolOn F t₀ T z := fun T hT ↦ by
    obtain ⟨N, hN⟩ := exists_nat_gt (T - t₀)
    exact (hz_N N (Nat.pos_of_ne_zero fun h0 ↦ by subst h0; simp at hN; linarith)).mono
      le_rfl hT.le (by linarith)
  refine ⟨z, hz_t₀, isNonautDiffInclusionSolFrom_iff.mpr ⟨fun t ht ↦ ?_, hsol_all⟩⟩
  exact ((hsol_all (t + 1) (by linarith [mem_Ici.mp ht])).isAbsolutelyContinuousOn.continuousOn
    (by linarith [mem_Ici.mp ht]) t ⟨ht, by linarith⟩).mono_of_mem_nhdsWithin
    (mem_nhdsWithin.mpr ⟨Iio (t + 1), isOpen_Iio, by change t < t + 1; linarith,
      fun s ⟨hs1, hs2⟩ ↦ ⟨hs2, hs1.le⟩⟩)

/-- For `t > Tu`, `ODE.uniformDifferentiatorField` coincides identically with
`PaperLib.ODE.levantDifferentiatorField`. -/
theorem uniformDifferentiatorField_eq_levantDifferentiatorField_of_gt {m : ℕ} {Tu α : ℝ}
    {κ k : Fin m → ℝ} {yHat : ℝ → ℝ} {t : ℝ} (ht : Tu < t) (z : Fin m → ℝ) :
    uniformDifferentiatorField m Tu α κ k yHat t z =
      levantDifferentiatorField m κ yHat t z := by
  ext v
  rw [mem_uniformDifferentiatorField_iff, mem_levantDifferentiatorField_iff]
  have hθ : differentiatorSwitch Tu t = 1 := differentiatorSwitch_of_gt ht
  refine forall_congr' fun i ↦ ?_
  dsimp only
  rw [hθ]
  by_cases h : i.val + 1 < m
  · simp only [dite_eq_left h]
    rw [mul_one, sub_self, mul_zero, zero_mul, sub_zero]
  · simp only [dite_eq_right h]
    refine exists_congr fun s ↦ and_congr_right fun _ ↦ ?_
    rw [mul_one, sub_self, mul_zero, zero_mul, sub_zero]

/-- Any Filippov solution of `PaperLib.ODE.levantDifferentiatorField` on `[a, b]` with `Tu ≤ a`
is also a Filippov solution of `ODE.uniformDifferentiatorField` on `[a, b]`. -/
theorem isNonautDiffInclusionSolOn_uniformDifferentiatorField_of_levant {m : ℕ}
    {Tu α a b : ℝ} {κ k : Fin m → ℝ} {yHat : ℝ → ℝ} {z : ℝ → Fin m → ℝ} (hTua : Tu ≤ a)
    (hz : IsNonautDiffInclusionSolOn (levantDifferentiatorField m κ yHat) a b z) :
    IsNonautDiffInclusionSolOn (uniformDifferentiatorField m Tu α κ k yHat) a b z := by
  obtain ⟨v, hv_int, hrep, hae⟩ := isNonautDiffInclusionSolOn_iff.mp hz
  refine isNonautDiffInclusionSolOn_iff.mpr ⟨v, hv_int, hrep, ?_⟩
  filter_upwards [hae, ae_restrict_mem measurableSet_Icc, ae_ne_point a a b] with t hvt ht hta
  rwa [uniformDifferentiatorField_eq_levantDifferentiatorField_of_gt
    (hTua.trans_lt (ht.1.lt_of_ne' hta))]

/-- Any global forward Filippov solution of `PaperLib.ODE.levantDifferentiatorField` from `Tu`
is also a global forward Filippov solution of `ODE.uniformDifferentiatorField` from `Tu`. -/
theorem isNonautDiffInclusionSolFrom_uniformDifferentiatorField_of_levant {m : ℕ} (Tu α : ℝ)
    {κ : Fin m → ℝ} (k : Fin m → ℝ) {yHat : ℝ → ℝ} {z : ℝ → Fin m → ℝ}
    (hz : IsNonautDiffInclusionSolFrom (levantDifferentiatorField m κ yHat) Tu z) :
    IsNonautDiffInclusionSolFrom (uniformDifferentiatorField m Tu α κ k yHat) Tu z :=
  isNonautDiffInclusionSolFrom_iff.mpr
    ⟨hz.1, fun T hT ↦ isNonautDiffInclusionSolOn_uniformDifferentiatorField_of_levant le_rfl
      (hz.2 T hT)⟩

/-- Non-vacuous instantiation of `PaperLib.ODE.exists_levantDifferentiatorSolFrom` at order `2`,
unit gains, non-constant bounded input `satSgn 1`, and nonzero initial state. -/
example :
    ∃ z : ℝ → Fin 2 → ℝ, z 0 = (fun _ ↦ 1) ∧
      IsNonautDiffInclusionSolFrom (levantDifferentiatorField 2 (fun _ ↦ 1) (satSgn 1)) 0 z :=
  exists_levantDifferentiatorSolFrom (by decide) 0 (fun _ ↦ zero_le_one)
    (continuous_satSgn 1).measurable (fun _ ↦ ⟨1, fun t _ ↦ abs_satSgn_le_one 1 t⟩) (fun _ ↦ 1)

end LevantExistence

end PaperLib.ODE
