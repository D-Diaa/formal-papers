/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Viscosity.SupConvolution

import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# The Crandall–Ishii Lemma for Quadratic Coupling

The Crandall–Ishii theorem on sums of second-order semijets for the canonical quadratic doubling
coupling $\frac{1}{2\varepsilon}\|x - y\|^2$ on finite-dimensional real inner product spaces.

The proof combines:
1. A quartic-linear normalization making $(x_0, y_0)$ a strict maximizer with zero first-order
   coupling while shifting closed semijets by the exact gradient
   $p_0 = \varepsilon^{-1}(x_0 - y_0)$.
2. An elementary sum-of-squares coupling identity yielding a fixed-parameter
   ($\alpha = \varepsilon / 3$) sup- and inf-convolution approximation whose coupled objective
   $\Phi$ has a global strict maximum at $(x_0, y_0)$ and is $(9 / \varepsilon)$-semiconvex on
   $E \oplus_2 E$.
3. Jensen's measure-theoretic lemma intersected with the full-measure product of Alexandrov
   second-order differentiability sets, followed by the magic semijet transfer of sup- and
   inf-convolutions and operator-norm compactness in $\mathcal{L}(E)$.

## Main declarations

* `TauCeti.PDE.crandall_ishii_quadratic`: the Crandall–Ishii lemma on closed balls inside an open
  set $\Omega \subseteq E$, producing symmetric operators $X, Y \in \mathcal{L}(E)$ with
  $(\varepsilon^{-1}(x_0 - y_0), X) \in \overline{J}^{2,+}_\Omega u(x_0)$,
  $(\varepsilon^{-1}(x_0 - y_0), Y) \in \overline{J}^{2,-}_\Omega v(y_0)$, and the two-sided
  quadratic form estimate
  $-\frac{3}{\varepsilon}(\|v\|^2 + \|w\|^2) \le \langle X v, v\rangle - \langle Y w, w\rangle
  \le \frac{3}{\varepsilon}\|v - w\|^2$.
* `TauCeti.PDE.crandall_ishii_quadratic_of_isLocalMaxOn`: the equivalent formulation assuming
  `IsLocalMaxOn` on $\Omega \times \Omega$.
* `TauCeti.PDE.crandall_ishii_loewner` and `TauCeti.PDE.crandall_ishii_loewner_of_isLocalMaxOn`:
  the Loewner-order corollary $\langle X v, v\rangle \le \langle Y v, v\rangle$ for all $v \in E$.
* `TauCeti.PDE.crandall_ishii_quadratic_opNorm`: explicit operator-norm bounds
  $\|X\| \le 3 / \varepsilon$ and $\|Y\| \le 3 / \varepsilon$ alongside the Loewner comparison and
  closed-semijet membership.
* `TauCeti.PDE.witness_crandall_ishii_real`: non-vacuity witness on $\mathbb{R}$.
-/

public section

noncomputable section

open Asymptotics Filter InnerProductSpace MeasureTheory MeasureTheory.Measure Metric Set Topology
open scoped Gradient

namespace TauCeti.PDE

/-! ### Section 1: Elementary Inner-Product Algebra and Operator Norm Bound -/

section AlgebraHelpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Operator norm bound for symmetric operators from their quadratic form via polarization. -/
private lemma opNorm_le_of_isSymmetric_abs_inner_le {T : E →L[ℝ] E} (hT : T.IsSymmetric)
    {M : ℝ} (hM : 0 ≤ M) (hquad : ∀ v : E, |⟪T v, v⟫_ℝ| ≤ M * ‖v‖ ^ 2) :
    ‖T‖ ≤ M := by
  have hbilin : ∀ u v : E, |⟪T u, v⟫_ℝ| ≤ (M / 2) * (‖u‖ ^ 2 + ‖v‖ ^ 2) := fun u v ↦ by
    have hpol : 4 * ⟪T u, v⟫_ℝ = ⟪T (u + v), u + v⟫_ℝ - ⟪T (u - v), u - v⟫_ℝ := by
      have hsym : ⟪T v, u⟫_ℝ = ⟪T u, v⟫_ℝ := (hT v u).trans (real_inner_comm (T u) v)
      simp only [map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left,
        inner_sub_right, hsym]
      ring
    have hpar : ‖u + v‖ ^ 2 + ‖u - v‖ ^ 2 = 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
      rw [norm_add_sq_real, norm_sub_sq_real]; ring
    have h1 : 4 * |⟪T u, v⟫_ℝ| ≤ |⟪T (u + v), u + v⟫_ℝ| + |⟪T (u - v), u - v⟫_ℝ| := by
      have h4 : |4 * ⟪T u, v⟫_ℝ| = 4 * |⟪T u, v⟫_ℝ| := by
        rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
      rw [← h4, hpol]
      exact abs_sub _ _
    have h2 : |⟪T (u + v), u + v⟫_ℝ| + |⟪T (u - v), u - v⟫_ℝ| ≤
        2 * M * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
      have hsum : |⟪T (u + v), u + v⟫_ℝ| + |⟪T (u - v), u - v⟫_ℝ| ≤
          M * (‖u + v‖ ^ 2 + ‖u - v‖ ^ 2) := by linarith [hquad (u + v), hquad (u - v)]
      rw [hpar] at hsum
      linarith
    linarith
  refine ContinuousLinearMap.opNorm_le_bound T hM fun u ↦ ?_
  by_cases hTu : T u = 0
  · rw [hTu, norm_zero]; exact mul_nonneg hM (norm_nonneg u)
  · by_cases hu : u = 0
    · simp [hu]
    · have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
      have hTu_pos : 0 < ‖T u‖ := norm_pos_iff.mpr hTu
      set v : E := (‖u‖ / ‖T u‖) • T u
      have hv_norm : ‖v‖ = ‖u‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hu_pos hTu_pos),
          div_mul_cancel₀ _ hTu_pos.ne']
      have huv : ⟪T u, v⟫_ℝ = ‖u‖ * ‖T u‖ := by
        rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
        field_simp [hTu_pos.ne']
      have hle := hbilin u v
      rw [huv, hv_norm, abs_of_pos (mul_pos hu_pos hTu_pos)] at hle
      exact le_of_mul_le_mul_left (by linarith : ‖u‖ * ‖T u‖ ≤ ‖u‖ * (M * ‖u‖)) hu_pos

/-- Core sum-of-squares coupling identity for the fixed-parameter ($\alpha = \varepsilon / 3$)
sup- and inf-convolution proof of Crandall–Ishii. -/
private lemma sum_of_squares_coupling_identity (a b c : E) :
    3 * ‖a + b + c‖ ^ 2 + 3 * ‖a‖ ^ 2 + 3 * ‖b‖ ^ 2 - ‖c‖ ^ 2 =
      2 * ‖c + (3 / 2 : ℝ) • (a + b)‖ ^ 2 + (3 / 2 : ℝ) * ‖a - b‖ ^ 2 := by
  have h1 : ‖a + b + c‖ ^ 2 =
      ‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2 + 2 * ⟪a, b⟫_ℝ + 2 * ⟪a, c⟫_ℝ + 2 * ⟪b, c⟫_ℝ := by
    rw [norm_add_sq_real, norm_add_sq_real, inner_add_left]; ring
  have h2 : ‖c + (3 / 2 : ℝ) • (a + b)‖ ^ 2 =
      ‖c‖ ^ 2 + 3 * ⟪a, c⟫_ℝ + 3 * ⟪b, c⟫_ℝ +
        (9 / 4 : ℝ) * (‖a‖ ^ 2 + 2 * ⟪a, b⟫_ℝ + ‖b‖ ^ 2) := by
    rw [norm_add_sq_real, real_inner_smul_right, inner_add_right, real_inner_comm c a,
      real_inner_comm c b, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2), mul_pow, norm_add_sq_real]
    ring
  have h3 : ‖a - b‖ ^ 2 = ‖a‖ ^ 2 - 2 * ⟪a, b⟫_ℝ + ‖b‖ ^ 2 := norm_sub_sq_real a b
  rw [h1, h2, h3]; ring

/-- Quadratic coupling expansion around `(x₀, y₀)`. -/
private lemma norm_sq_shift_identity (x y x₀ y₀ : E) :
    ‖x - y‖ ^ 2 - ‖x₀ - y₀‖ ^ 2 - 2 * ⟪x₀ - y₀, (x - x₀) - (y - y₀)⟫_ℝ =
      ‖(x - x₀) - (y - y₀)‖ ^ 2 := by
  have hsplit : x - y = (x₀ - y₀) + ((x - x₀) - (y - y₀)) := by abel
  rw [hsplit, norm_add_sq_real]; ring

/-- Convexity of the shifted quadratic coupling term on `WithLp 2 (E × E)`. -/
private lemma convexOn_coupling_quadratic {ε : ℝ} (hε : 0 < ε) (x₀ y₀ : E) :
    ConvexOn ℝ univ (fun z : WithLp 2 (E × E) ↦
      (3 / ε) * (‖(WithLp.ofLp z).1‖ ^ 2 + ‖(WithLp.ofLp z).2‖ ^ 2) -
        (3 / (2 * ε)) * ‖((WithLp.ofLp z).1 - x₀) - ((WithLp.ofLp z).2 - y₀)‖ ^ 2) := by
  set d : E := x₀ - y₀
  have hident : ∀ z : WithLp 2 (E × E),
      (3 / ε) * (‖(WithLp.ofLp z).1‖ ^ 2 + ‖(WithLp.ofLp z).2‖ ^ 2) -
          (3 / (2 * ε)) * ‖((WithLp.ofLp z).1 - x₀) - ((WithLp.ofLp z).2 - y₀)‖ ^ 2 =
        (3 / (2 * ε)) * ‖(WithLp.ofLp z).1 + (WithLp.ofLp z).2‖ ^ 2 +
          (3 / ε) * ⟪(WithLp.ofLp z).1 - (WithLp.ofLp z).2, d⟫_ℝ -
          (3 / (2 * ε)) * ‖d‖ ^ 2 := fun z ↦ by
    set x := (WithLp.ofLp z).1
    set y := (WithLp.ofLp z).2
    have hdiff : (x - x₀) - (y - y₀) = (x - y) - d := by simp only [d]; abel
    have hpar : 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 - ‖x - y‖ ^ 2 = ‖x + y‖ ^ 2 := by
      rw [norm_add_sq_real, norm_sub_sq_real]; ring
    rw [hdiff, norm_sub_sq_real]
    have hscale : (3 / ε) * (‖x‖ ^ 2 + ‖y‖ ^ 2) - (3 / (2 * ε)) * ‖x - y‖ ^ 2 =
        (3 / (2 * ε)) * ‖x + y‖ ^ 2 := by
      rw [← hpar]; field_simp [hε.ne']
    have hlin : (3 / (2 * ε)) * (2 * ⟪x - y, d⟫_ℝ) = (3 / ε) * ⟪x - y, d⟫_ℝ := by
      field_simp [hε.ne']
    linarith
  refine ⟨convex_univ, fun z₁ _ z₂ _ a b ha hb hab ↦ ?_⟩
  simp only [hident, smul_eq_mul]
  set u₁ : E := (WithLp.ofLp z₁).1 + (WithLp.ofLp z₁).2
  set u₂ : E := (WithLp.ofLp z₂).1 + (WithLp.ofLp z₂).2
  have hsum_eq : (WithLp.ofLp (a • z₁ + b • z₂)).1 + (WithLp.ofLp (a • z₁ + b • z₂)).2 =
      a • u₁ + b • u₂ := by
    simp only [u₁, u₂, WithLp.ofLp_add, WithLp.ofLp_smul, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, smul_add]
    abel
  have hsub_eq : (WithLp.ofLp (a • z₁ + b • z₂)).1 - (WithLp.ofLp (a • z₁ + b • z₂)).2 =
      a • ((WithLp.ofLp z₁).1 - (WithLp.ofLp z₁).2) +
        b • ((WithLp.ofLp z₂).1 - (WithLp.ofLp z₂).2) := by
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, smul_sub]
    abel
  have hnorm_conv : ‖a • u₁ + b • u₂‖ ^ 2 ≤ a * ‖u₁‖ ^ 2 + b * ‖u₂‖ ^ 2 := by
    have h1 : ‖a • u₁ + b • u₂‖ ≤ a * ‖u₁‖ + b * ‖u₂‖ := by
      calc ‖a • u₁ + b • u₂‖ ≤ ‖a • u₁‖ + ‖b • u₂‖ := norm_add_le _ _
        _ = a * ‖u₁‖ + b * ‖u₂‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
              abs_of_nonneg ha, abs_of_nonneg hb]
    have h2 : (a * ‖u₁‖ + b * ‖u₂‖) ^ 2 ≤ a * ‖u₁‖ ^ 2 + b * ‖u₂‖ ^ 2 := by
      have ha2 : a = a * (a + b) := by rw [hab, mul_one]
      have hb2 : b = b * (a + b) := by rw [hab, mul_one]
      have hdiff : a * ‖u₁‖ ^ 2 + b * ‖u₂‖ ^ 2 - (a * ‖u₁‖ + b * ‖u₂‖) ^ 2 =
          a * b * (‖u₁‖ - ‖u₂‖) ^ 2 := by nlinarith
      nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (‖u₁‖ - ‖u₂‖))]
    nlinarith [norm_nonneg (a • u₁ + b • u₂)]
  rw [hsum_eq, hsub_eq, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  have hconst : (3 / (2 * ε)) * ‖d‖ ^ 2 =
      a * ((3 / (2 * ε)) * ‖d‖ ^ 2) + b * ((3 / (2 * ε)) * ‖d‖ ^ 2) := by
    rw [← add_mul, hab, one_mul]
  have hquad_le : (3 / (2 * ε)) * ‖a • u₁ + b • u₂‖ ^ 2 ≤
      (3 / (2 * ε)) * (a * ‖u₁‖ ^ 2 + b * ‖u₂‖ ^ 2) :=
    mul_le_mul_of_nonneg_left hnorm_conv (by positivity)
  linarith

/-- Explicit displacement bound `‖x' - x₀‖ ≤ 4 * ‖x - x₀‖` for an attaining point `x'` of the
fixed-parameter ($\alpha = \varepsilon / 3$) sup-convolution of a normalized function. -/
private lemma norm_sub_le_four_mul_of_eq_supConvOn {K : Set E} {f : E → ℝ} {ε M : ℝ}
    (hε : 0 < ε) {x₀ x x' : E} (hx₀ : x₀ ∈ K) (hx' : x' ∈ K)
    (hM : ∀ z ∈ K, f z ≤ M) (hf₀ : f x₀ = 0)
    (hf_le : ∀ z ∈ K, f z ≤ ‖z - x₀‖ ^ 2 / (2 * ε))
    (heq : supConvOn K f (ε / 3) x = f x' - ‖x - x'‖ ^ 2 / (2 * (ε / 3))) :
    ‖x' - x₀‖ ≤ 4 * ‖x - x₀‖ := by
  have hα : 0 < ε / 3 := by positivity
  have h2α : ∀ t : ℝ, t / (2 * (ε / 3)) = (3 / (2 * ε)) * t := fun t ↦ by field_simp [hε.ne']
  have hlow : -(3 / (2 * ε)) * ‖x - x₀‖ ^ 2 ≤ supConvOn K f (ε / 3) x := by
    have h := sub_sq_le_supConvOn hα hM (x := x) hx₀
    rw [hf₀, zero_sub, h2α] at h
    linarith
  have htri_sq : ‖x' - x₀‖ ^ 2 ≤ 2 * ‖x - x'‖ ^ 2 + 2 * ‖x - x₀‖ ^ 2 := by
    have hsplit : x' - x₀ = (x' - x) + (x - x₀) := by abel
    have hpar : ‖(x' - x) + (x - x₀)‖ ^ 2 + ‖(x' - x) - (x - x₀)‖ ^ 2 =
        2 * ‖x' - x‖ ^ 2 + 2 * ‖x - x₀‖ ^ 2 := by
      rw [norm_add_sq_real (x' - x) (x - x₀), norm_sub_sq_real (x' - x) (x - x₀)]; ring
    rw [hsplit, norm_sub_rev x x']
    linarith [sq_nonneg ‖(x' - x) - (x - x₀)‖]
  have hup : supConvOn K f (ε / 3) x ≤ (2 * ‖x - x₀‖ ^ 2 - ‖x - x'‖ ^ 2) / (2 * ε) := by
    rw [heq, h2α]
    have h1 := hf_le x' hx'
    have h2 : ‖x' - x₀‖ ^ 2 / (2 * ε) ≤ (2 * ‖x - x'‖ ^ 2 + 2 * ‖x - x₀‖ ^ 2) / (2 * ε) :=
      div_le_div_of_nonneg_right htri_sq (by positivity)
    linarith [show (2 * ‖x - x'‖ ^ 2 + 2 * ‖x - x₀‖ ^ 2) / (2 * ε) -
        (3 / (2 * ε)) * ‖x - x'‖ ^ 2 = (2 * ‖x - x₀‖ ^ 2 - ‖x - x'‖ ^ 2) / (2 * ε) by ring]
  have hsq : ‖x - x'‖ ^ 2 ≤ 5 * ‖x - x₀‖ ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left (hlow.trans hup) (show (0 : ℝ) ≤ 2 * ε by positivity)
    have hl : 2 * ε * (-(3 / (2 * ε)) * ‖x - x₀‖ ^ 2) = -3 * ‖x - x₀‖ ^ 2 := by
      field_simp [hε.ne']
    have hr' : 2 * ε * ((2 * ‖x - x₀‖ ^ 2 - ‖x - x'‖ ^ 2) / (2 * ε)) =
        2 * ‖x - x₀‖ ^ 2 - ‖x - x'‖ ^ 2 := by
      field_simp [hε.ne']
    linarith
  have hxx' : ‖x - x'‖ ≤ 3 * ‖x - x₀‖ := by
    nlinarith [norm_nonneg (x - x'), norm_nonneg (x - x₀)]
  have htri : ‖x' - x₀‖ ≤ ‖x - x'‖ + ‖x - x₀‖ := by
    rw [norm_sub_rev x x']
    simpa [sub_add_sub_cancel] using norm_add_le (x' - x) (x - x₀)
  linarith

end AlgebraHelpers

/-! ### Section 2: Quartic-Linear Normalization Shift on Closed Semijets -/

section QuarticShift

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Exact Taylor expansion of $z \mapsto \|z - x_0\|^4$ around any point $x \in E$. -/
private lemma norm_pow_four_taylor (a h : E) :
    ‖a + h‖ ^ 4 =
      ‖a‖ ^ 4 + ⟪(4 * ‖a‖ ^ 2) • a, h⟫_ℝ +
        (1 / 2 : ℝ) * ⟪((4 * ‖a‖ ^ 2) • ContinuousLinearMap.id ℝ E +
          (8 : ℝ) • symmRankOne a) h, h⟫_ℝ +
        4 * ⟪a, h⟫_ℝ * ‖h‖ ^ 2 + ‖h‖ ^ 4 := by
  have hsq : ‖a + h‖ ^ 2 = ‖a‖ ^ 2 + 2 * ⟪a, h⟫_ℝ + ‖h‖ ^ 2 := norm_add_sq_real a h
  have hpow : ‖a + h‖ ^ 4 = (‖a + h‖ ^ 2) ^ 2 := by ring
  have hlin : ⟪(4 * ‖a‖ ^ 2) • a, h⟫_ℝ = 4 * ‖a‖ ^ 2 * ⟪a, h⟫_ℝ := real_inner_smul_left _ _ _
  have hquad : ⟪((4 * ‖a‖ ^ 2) • ContinuousLinearMap.id ℝ E +
      (8 : ℝ) • symmRankOne a) h, h⟫_ℝ =
      4 * ‖a‖ ^ 2 * ‖h‖ ^ 2 + 8 * ⟪a, h⟫_ℝ ^ 2 := by
    simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      ContinuousLinearMap.id_apply, inner_add_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, inner_symmRankOne_self]
  rw [hpow, hsq, hlin, hquad]; ring

/-- Adding `c + ⟪p₀, z - x₀⟫ + ‖z - x₀‖ ^ 4` shifts `upperSemijet` at any point `x` by the exact
first and second derivatives of the quartic-linear function. -/
private lemma mem_upperSemijet_of_sub_linear_quartic {Ω : Set E} {u : E → ℝ} {x₀ x p₀ q : E}
    {c : ℝ} {X : E →L[ℝ] E}
    (hjet : (q, X) ∈ upperSemijet Ω (fun z ↦ u z - c - ⟪p₀, z - x₀⟫_ℝ - ‖z - x₀‖ ^ 4) x) :
    (q + p₀ + (4 * ‖x - x₀‖ ^ 2) • (x - x₀),
      X + (4 * ‖x - x₀‖ ^ 2) • ContinuousLinearMap.id ℝ E +
        (8 : ℝ) • symmRankOne (x - x₀)) ∈ upperSemijet Ω u x := by
  rw [mem_upperSemijet_iff] at hjet ⊢
  rcases hjet with ⟨hx, hXsymm, hbound⟩
  set a : E := x - x₀
  set A : E →L[ℝ] E := (4 * ‖a‖ ^ 2) • ContinuousLinearMap.id ℝ E + (8 : ℝ) • symmRankOne a
  have hAsymm : A.IsSymmetric := fun v w ↦ by
    simp only [A, ContinuousLinearMap.coe_coe, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply,
      Pi.smul_apply, ContinuousLinearMap.id_apply, inner_add_left, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, symmRankOne_apply]
    rw [real_inner_comm v a]; ring
  have hXAsymm : (X + (4 * ‖a‖ ^ 2) • ContinuousLinearMap.id ℝ E +
      (8 : ℝ) • symmRankOne a).IsSymmetric := by
    rw [add_assoc]
    simpa [A, ContinuousLinearMap.toLinearMap_add] using hXsymm.add hAsymm
  refine ⟨hx, hXAsymm, fun η hη ↦ ?_⟩
  set δ : ℝ := min 1 (η / (2 * (4 * ‖a‖ + 1)))
  have hδ : 0 < δ := lt_min one_pos (by positivity)
  have hsmall : ∀ᶠ y in 𝓝[Ω] x, ‖y - x‖ < δ := by
    have hball : ball x δ ∈ 𝓝[Ω] x := nhdsWithin_le_nhds (ball_mem_nhds x hδ)
    exact Filter.mem_of_superset hball fun y hy ↦ by simpa [mem_ball, dist_eq_norm] using hy
  filter_upwards [hbound (η / 2) (half_pos hη), hsmall] with y hy hyn
  set h : E := y - x
  have hsplit : y - x₀ = a + h := by simp only [a, h]; abel
  have htay := norm_pow_four_taylor a h
  rw [← hsplit] at htay
  have hlin_p : ⟪p₀, y - x₀⟫_ℝ - ⟪p₀, x - x₀⟫_ℝ = ⟪p₀, h⟫_ℝ := by
    rw [← inner_sub_right]; congr 1; simp only [h]; abel
  have hrem : 4 * ⟪a, h⟫_ℝ * ‖h‖ ^ 2 + ‖h‖ ^ 4 ≤ (η / 2) * ‖h‖ ^ 2 := by
    have h1 : 4 * ⟪a, h⟫_ℝ ≤ 4 * ‖a‖ * ‖h‖ := by linarith [real_inner_le_norm a h]
    have hhn1 : ‖h‖ ≤ 1 := hyn.le.trans (min_le_left _ _)
    have hhn2 : ‖h‖ ≤ η / (2 * (4 * ‖a‖ + 1)) := hyn.le.trans (min_le_right _ _)
    have h2 : 4 * ‖a‖ * ‖h‖ + ‖h‖ ^ 2 ≤ (4 * ‖a‖ + 1) * ‖h‖ := by nlinarith [norm_nonneg h]
    have h3 : (4 * ‖a‖ + 1) * ‖h‖ ≤ η / 2 := by
      have hpos : (0 : ℝ) < 4 * ‖a‖ + 1 := by positivity
      calc (4 * ‖a‖ + 1) * ‖h‖
          ≤ (4 * ‖a‖ + 1) * (η / (2 * (4 * ‖a‖ + 1))) :=
            mul_le_mul_of_nonneg_left hhn2 hpos.le
        _ = η / 2 := by field_simp [hpos.ne']
    have h4 : (4 * ⟪a, h⟫_ℝ + ‖h‖ ^ 2) * ‖h‖ ^ 2 ≤ (η / 2) * ‖h‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg ‖h‖)
    linarith [show (4 * ⟪a, h⟫_ℝ + ‖h‖ ^ 2) * ‖h‖ ^ 2 = 4 * ⟪a, h⟫_ℝ * ‖h‖ ^ 2 + ‖h‖ ^ 4 by ring]
  have hinner_add : ⟪q + p₀ + (4 * ‖a‖ ^ 2) • a, h⟫_ℝ =
      ⟪q, h⟫_ℝ + ⟪p₀, h⟫_ℝ + ⟪(4 * ‖a‖ ^ 2) • a, h⟫_ℝ := by
    rw [inner_add_left, inner_add_left]
  have hop_add : ⟪(X + (4 * ‖a‖ ^ 2) • ContinuousLinearMap.id ℝ E +
      (8 : ℝ) • symmRankOne a) h, h⟫_ℝ = ⟪X h, h⟫_ℝ + ⟪A h, h⟫_ℝ := by
    rw [add_assoc]
    simp only [A, FunLike.coe_add, Pi.add_apply, inner_add_left]
  dsimp only [a, h] at hy htay hlin_p hrem hinner_add hop_add ⊢
  linarith

/-- Passing to the closure: subtracting `u x₀ + ⟪p₀, z - x₀⟫ + ‖z - x₀‖ ^ 4` shifts
`closedUpperSemijet` at `x₀` by `-p₀` with zero Hessian shift. -/
private lemma mem_closedUpperSemijet_of_sub_linear_quartic {Ω : Set E} {u : E → ℝ} {x₀ p₀ q : E}
    {X : E →L[ℝ] E}
    (hjet : (q, X) ∈ closedUpperSemijet Ω
      (fun z ↦ u z - u x₀ - ⟪p₀, z - x₀⟫_ℝ - ‖z - x₀‖ ^ 4) x₀) :
    (p₀ + q, X) ∈ closedUpperSemijet Ω u x₀ := by
  rw [mem_closedUpperSemijet_iff] at hjet ⊢
  rcases hjet with ⟨hx₀, hXsymm, xs, ps, Xs, hmem, hxs, huTs, hps, hXs⟩
  set g : E → ℝ := fun z ↦ u x₀ + ⟪p₀, z - x₀⟫_ℝ + ‖z - x₀‖ ^ 4
  have hg_cont : Continuous g := by
    have hsub : Continuous (fun z : E ↦ z - x₀) := continuous_id.sub continuous_const
    exact (continuous_const.add ((innerSL ℝ p₀).continuous.comp hsub)).add (hsub.norm.pow 4)
  have hgs : Tendsto (fun k ↦ g (xs k)) atTop (𝓝 (u x₀)) := by
    have hgx₀ : g x₀ = u x₀ := by simp [g]
    exact (hgx₀ ▸ hg_cont.tendsto x₀).comp hxs
  have hus : Tendsto (fun k ↦ u (xs k)) atTop (𝓝 (u x₀)) := by
    have hadd := huTs.add hgs
    have heq : (fun k ↦ (u (xs k) - u x₀ - ⟪p₀, xs k - x₀⟫_ℝ - ‖xs k - x₀‖ ^ 4) + g (xs k)) =
        fun k ↦ u (xs k) := funext fun k ↦ by simp only [g]; ring
    rw [heq] at hadd
    simpa using hadd
  have hdiff0 : Tendsto (fun k ↦ xs k - x₀) atTop (𝓝 (0 : E)) := by
    simpa using hxs.sub (tendsto_const_nhds (x := x₀))
  have hnorm2 : Tendsto (fun k ↦ 4 * ‖xs k - x₀‖ ^ 2) atTop (𝓝 (0 : ℝ)) := by
    simpa using (tendsto_const_nhds (x := (4 : ℝ))).mul ((hdiff0.norm).pow 2)
  have hps' : Tendsto (fun k ↦ ps k + p₀ + (4 * ‖xs k - x₀‖ ^ 2) • (xs k - x₀)) atTop
      (𝓝 (p₀ + q)) := by
    have h := (hps.add (tendsto_const_nhds (x := p₀))).add (hnorm2.smul hdiff0)
    simpa [add_comm] using h
  have hXs' : Tendsto (fun k ↦ Xs k + (4 * ‖xs k - x₀‖ ^ 2) • ContinuousLinearMap.id ℝ E +
      (8 : ℝ) • symmRankOne (xs k - x₀)) atTop (𝓝 X) := by
    have hrank : Tendsto (fun k ↦ (8 : ℝ) • symmRankOne (xs k - x₀)) atTop (𝓝 0) := by
      have h := (continuous_symmRankOne.tendsto (0 : E)).comp hdiff0
      simpa using (tendsto_const_nhds (x := (8 : ℝ))).smul h
    have h := (hXs.add (hnorm2.smul (tendsto_const_nhds (x := ContinuousLinearMap.id ℝ E)))).add
      hrank
    simpa using h
  refine ⟨hx₀, hXsymm, xs,
    fun k ↦ ps k + p₀ + (4 * ‖xs k - x₀‖ ^ 2) • (xs k - x₀),
    fun k ↦ Xs k + (4 * ‖xs k - x₀‖ ^ 2) • ContinuousLinearMap.id ℝ E +
      (8 : ℝ) • symmRankOne (xs k - x₀),
    fun k ↦ mem_upperSemijet_of_sub_linear_quartic (hmem k), hxs, hus, hps', hXs'⟩

/-- Exact dual shift for `closedLowerSemijet` under subtracting
`v y₀ + ⟪p₀, z - y₀⟫ - ‖z - y₀‖ ^ 4`. -/
private lemma mem_closedLowerSemijet_of_sub_linear_add_quartic {Ω : Set E} {v : E → ℝ} {y₀ p₀ q : E}
    {Y : E →L[ℝ] E}
    (hjet : (q, Y) ∈ closedLowerSemijet Ω
      (fun z ↦ v z - v y₀ - ⟪p₀, z - y₀⟫_ℝ + ‖z - y₀‖ ^ 4) y₀) :
    (p₀ + q, Y) ∈ closedLowerSemijet Ω v y₀ := by
  rw [mem_closedLowerSemijet_iff_neg_mem_closedUpperSemijet] at hjet ⊢
  have hfun : -(fun z ↦ v z - v y₀ - ⟪p₀, z - y₀⟫_ℝ + ‖z - y₀‖ ^ 4) =
      fun z ↦ (-v) z - (-v) y₀ - ⟪-p₀, z - y₀⟫_ℝ - ‖z - y₀‖ ^ 4 := by
    ext z; simp only [Pi.neg_apply, inner_neg_left]; ring
  rw [hfun] at hjet
  have hres := mem_closedUpperSemijet_of_sub_linear_quartic hjet
  rwa [show -p₀ + -q = -(p₀ + q) by abel] at hres

end QuarticShift

/-! ### Section 3: Alexandrov Expansion and Coupled First- and Second-Order Conditions -/

section AlexandrovCoupling

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Translating an Alexandrov second-order expansion of $w(z) = f(z) + \frac{C}{2}\|z\|^2$ at `x`
into a second-order expansion, symmetric Hessian $X = A - C\,\mathrm{id}_E \ge -C\,\mathrm{id}_E$,
and upper-semijet membership for `f` on any open set `U ∋ x`. -/
private lemma upperSemijet_of_alexandrov [CompleteSpace E] {f : E → ℝ} {C : ℝ} {U : Set E}
    (hU : IsOpen U) {x : E} (hx : x ∈ U) {A : E →L[ℝ] E} (hApos : A.IsPositive)
    (hlittleO : (fun y ↦ (f y + (C / 2) * ‖y‖ ^ 2) - (f x + (C / 2) * ‖x‖ ^ 2) -
        ⟪∇ (fun z ↦ f z + (C / 2) * ‖z‖ ^ 2) x, y - x⟫_ℝ - ⟪A (y - x), y - x⟫_ℝ / 2)
      =o[𝓝 x] (fun y ↦ ‖y - x‖ ^ 2)) :
    let ξ : E := ∇ (fun z ↦ f z + (C / 2) * ‖z‖ ^ 2) x - C • x
    let X : E →L[ℝ] E := A - C • ContinuousLinearMap.id ℝ E
    X.IsSymmetric ∧
      (∀ v : E, -C * ‖v‖ ^ 2 ≤ ⟪X v, v⟫_ℝ) ∧
      ((fun y ↦ f y - f x - ⟪ξ, y - x⟫_ℝ - (1 / 2 : ℝ) * ⟪X (y - x), y - x⟫_ℝ)
        =o[𝓝 x] (fun y ↦ ‖y - x‖ ^ 2)) ∧
      (ξ, X) ∈ upperSemijet U f x := by
  set w : E → ℝ := fun z ↦ f z + (C / 2) * ‖z‖ ^ 2
  set ξ : E := ∇ w x - C • x
  set X : E →L[ℝ] E := A - C • ContinuousLinearMap.id ℝ E
  have hXsymm : X.IsSymmetric := by
    have hCid : (C • ContinuousLinearMap.id ℝ E).IsSymmetric := fun v₁ v₂ ↦ by
      simp only [ContinuousLinearMap.coe_coe, FunLike.coe_smul, Pi.smul_apply,
        ContinuousLinearMap.id_apply, real_inner_smul_left, real_inner_smul_right]
    simpa [X, ContinuousLinearMap.toLinearMap_sub] using hApos.isSymmetric.sub hCid
  have hXlow : ∀ v : E, -C * ‖v‖ ^ 2 ≤ ⟪X v, v⟫_ℝ := fun v ↦ by
    have hXeval : ⟪X v, v⟫_ℝ = ⟪A v, v⟫_ℝ - C * ‖v‖ ^ 2 := by
      rw [show X v = A v - C • v by simp [X], inner_sub_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq]
    linarith [hApos.inner_nonneg_left v]
  have hrem_eq : ∀ y : E,
      f y - f x - ⟪ξ, y - x⟫_ℝ - (1 / 2 : ℝ) * ⟪X (y - x), y - x⟫_ℝ =
        (f y + (C / 2) * ‖y‖ ^ 2) - (f x + (C / 2) * ‖x‖ ^ 2) -
          ⟪∇ w x, y - x⟫_ℝ - ⟪A (y - x), y - x⟫_ℝ / 2 := fun y ↦ by
    have hnorm : (C / 2) * ‖y‖ ^ 2 - (C / 2) * ‖x‖ ^ 2 =
        C * ⟪x, y - x⟫_ℝ + (C / 2) * ‖y - x‖ ^ 2 := by
      have hsq : ‖y‖ ^ 2 = ‖x‖ ^ 2 + 2 * ⟪x, y - x⟫_ℝ + ‖y - x‖ ^ 2 := by
        conv_lhs => rw [show y = x + (y - x) by abel]
        rw [norm_add_sq_real]
      rw [hsq]; ring
    have hXeval : ⟪X (y - x), y - x⟫_ℝ = ⟪A (y - x), y - x⟫_ℝ - C * ‖y - x‖ ^ 2 := by
      rw [show X (y - x) = A (y - x) - C • (y - x) by simp [X], inner_sub_left,
        real_inner_smul_left, real_inner_self_eq_norm_sq]
    have hξeval : ⟪ξ, y - x⟫_ℝ = ⟪∇ w x, y - x⟫_ℝ - C * ⟪x, y - x⟫_ℝ := by
      rw [show ξ = ∇ w x - C • x from rfl, inner_sub_left, real_inner_smul_left]
    rw [hXeval, hξeval]
    linarith
  have hf_o : (fun y ↦ f y - f x - ⟪ξ, y - x⟫_ℝ - (1 / 2 : ℝ) * ⟪X (y - x), y - x⟫_ℝ)
      =o[𝓝 x] (fun y ↦ ‖y - x‖ ^ 2) := by
    convert hlittleO using 1
    exact funext hrem_eq
  have hjet : (ξ, X) ∈ upperSemijet U f x := by
    rw [mem_upperSemijet_iff]
    refine ⟨hx, hXsymm, fun η hη ↦ ?_⟩
    rw [hU.nhdsWithin_eq hx]
    filter_upwards [hf_o.bound hη] with y hy
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖y - x‖)] at hy
    linarith [(abs_le.mp hy).2]
  exact ⟨hXsymm, hXlow, hf_o, hjet⟩

private lemma tendsto_ray_nhdsGT_ci (x v : E) :
    Tendsto (fun t : ℝ ↦ x + t • v) (𝓝[>] 0) (𝓝 x) := by
  have hcont : Continuous (fun t : ℝ ↦ x + t • v) := by fun_prop
  simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds

/-- First-order and second-order optimality conditions at a perturbed interior maximizer
$z_1 = (x_1, y_1) \in B(z_0, r_1)$ of $\Phi(x, y) + \langle p, x\rangle + \langle q, y\rangle$
where $u_\alpha$ and $v_\alpha$ admit second-order Taylor expansions at $x_1$ and $y_1$. -/
private lemma first_and_second_order_of_perturbed_max {uα vα : E → ℝ} {ε r₁ : ℝ} (hε : 0 < ε)
    {x₀ y₀ x₁ y₁ p q ξ η : E} {X Y : E →L[ℝ] E}
    (hz₁ : WithLp.toLp 2 (x₁, y₁) ∈ ball (WithLp.toLp 2 (x₀, y₀)) r₁)
    (hmax : ∀ z ∈ closedBall (WithLp.toLp 2 (x₀, y₀)) r₁,
      uα (WithLp.ofLp z).1 - vα (WithLp.ofLp z).2 -
          (3 / (2 * ε)) * ‖((WithLp.ofLp z).1 - x₀) - ((WithLp.ofLp z).2 - y₀)‖ ^ 2 +
          ⟪p, (WithLp.ofLp z).1⟫_ℝ + ⟪q, (WithLp.ofLp z).2⟫_ℝ ≤
        uα x₁ - vα y₁ - (3 / (2 * ε)) * ‖(x₁ - x₀) - (y₁ - y₀)‖ ^ 2 +
          ⟪p, x₁⟫_ℝ + ⟪q, y₁⟫_ℝ)
    (hu_o : (fun x ↦ uα x - uα x₁ - ⟪ξ, x - x₁⟫_ℝ - (1 / 2 : ℝ) * ⟪X (x - x₁), x - x₁⟫_ℝ)
      =o[𝓝 x₁] (fun x ↦ ‖x - x₁‖ ^ 2))
    (hv_o : (fun y ↦ -(vα y - vα y₁ - ⟪η, y - y₁⟫_ℝ - (1 / 2 : ℝ) * ⟪Y (y - y₁), y - y₁⟫_ℝ))
      =o[𝓝 y₁] (fun y ↦ ‖y - y₁‖ ^ 2)) :
    ξ = (3 / ε) • ((x₁ - x₀) - (y₁ - y₀)) - p ∧
      η = (3 / ε) • ((x₁ - x₀) - (y₁ - y₀)) + q ∧
      ∀ v w : E, ⟪X v, v⟫_ℝ - ⟪Y w, w⟫_ℝ ≤ (3 / ε) * ‖v - w‖ ^ 2 := by
  set d : E := (x₁ - x₀) - (y₁ - y₀)
  set z₁ : WithLp 2 (E × E) := WithLp.toLp 2 (x₁, y₁)
  have hray_ineq : ∀ (v w : E) {ρ : ℝ}, 0 < ρ → ∀ᶠ t in 𝓝[>] (0 : ℝ),
      t * (⟪ξ - (3 / ε) • d + p, v⟫_ℝ + ⟪-η + (3 / ε) • d + q, w⟫_ℝ) +
        (t ^ 2 / 2) * (⟪X v, v⟫_ℝ - ⟪Y w, w⟫_ℝ - (3 / ε) * ‖v - w‖ ^ 2 -
          2 * ρ * (‖v‖ ^ 2 + ‖w‖ ^ 2)) ≤ 0 := fun v w {ρ} hρ ↦ by
    have hray_z : Tendsto (fun t : ℝ ↦ z₁ + t • WithLp.toLp 2 (v, w)) (𝓝[>] 0) (𝓝 z₁) :=
      tendsto_ray_nhdsGT_ci z₁ (WithLp.toLp 2 (v, w))
    have hray_x : Tendsto (fun t : ℝ ↦ x₁ + t • v) (𝓝[>] 0) (𝓝 x₁) :=
      tendsto_ray_nhdsGT_ci x₁ v
    have hray_y : Tendsto (fun t : ℝ ↦ y₁ + t • w) (𝓝[>] 0) (𝓝 y₁) :=
      tendsto_ray_nhdsGT_ci y₁ w
    filter_upwards [self_mem_nhdsWithin, hray_z.eventually (isOpen_ball.mem_nhds hz₁),
      hray_x.eventually (hu_o.bound hρ), hray_y.eventually (hv_o.bound hρ)] with t ht hzb hxu hyv
    have ht0 : 0 < t := ht
    have hm := hmax (z₁ + t • WithLp.toLp 2 (v, w)) (ball_subset_closedBall hzb)
    have hfst : (WithLp.ofLp (z₁ + t • WithLp.toLp 2 (v, w))).1 = x₁ + t • v := rfl
    have hsnd : (WithLp.ofLp (z₁ + t • WithLp.toLp 2 (v, w))).2 = y₁ + t • w := rfl
    rw [hfst, hsnd] at hm
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖x₁ + t • v - x₁‖)] at hxu
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖y₁ + t • w - y₁‖)] at hyv
    have hxu_lb := (abs_le.mp hxu).1
    have hyv_lb := (abs_le.mp hyv).1
    simp only [add_sub_cancel_left, map_smul, real_inner_smul_left, real_inner_smul_right,
      norm_smul, Real.norm_eq_abs, abs_of_pos ht0, mul_pow] at hxu_lb hyv_lb
    have hcouple : ((x₁ + t • v) - x₀) - ((y₁ + t • w) - y₀) = d + t • (v - w) := by
      simp only [d, smul_sub]; abel
    have hcouple_sq : ‖d + t • (v - w)‖ ^ 2 - ‖d‖ ^ 2 =
        2 * t * ⟪d, v - w⟫_ℝ + t ^ 2 * ‖v - w‖ ^ 2 := by
      rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, abs_of_pos ht0,
        mul_pow]
      ring
    have hcouple_term : (3 / (2 * ε)) * (‖d + t • (v - w)‖ ^ 2 - ‖d‖ ^ 2) =
        t * ((3 / ε) * ⟪d, v⟫_ℝ - (3 / ε) * ⟪d, w⟫_ℝ) +
          (t ^ 2 / 2) * ((3 / ε) * ‖v - w‖ ^ 2) := by
      rw [hcouple_sq, inner_sub_right]
      field_simp [hε.ne']
    rw [hcouple] at hm
    have hp_diff : ⟪p, x₁ + t • v⟫_ℝ - ⟪p, x₁⟫_ℝ = t * ⟪p, v⟫_ℝ := by
      rw [inner_add_right, real_inner_smul_right]; ring
    have hq_diff : ⟪q, y₁ + t • w⟫_ℝ - ⟪q, y₁⟫_ℝ = t * ⟪q, w⟫_ℝ := by
      rw [inner_add_right, real_inner_smul_right]; ring
    have hlin_v : ⟪ξ - (3 / ε) • d + p, v⟫_ℝ = ⟪ξ, v⟫_ℝ - (3 / ε) * ⟪d, v⟫_ℝ + ⟪p, v⟫_ℝ := by
      rw [inner_add_left, inner_sub_left, real_inner_smul_left]
    have hlin_w : ⟪-η + (3 / ε) • d + q, w⟫_ℝ = -⟪η, w⟫_ℝ + (3 / ε) * ⟪d, w⟫_ℝ + ⟪q, w⟫_ℝ := by
      rw [inner_add_left, inner_add_left, inner_neg_left, real_inner_smul_left]
    rw [hlin_v, hlin_w]
    linarith
  have hξ_eq : ξ = (3 / ε) • d - p := by
    have hle0 : ∀ v : E, ⟪ξ - (3 / ε) • d + p, v⟫_ℝ ≤ 0 := fun v ↦ by
      set c : ℝ := (1 / 2 : ℝ) * (⟪X v, v⟫_ℝ - (3 / ε) * ‖v‖ ^ 2 - 2 * ‖v‖ ^ 2)
      have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), ⟪ξ - (3 / ε) • d + p, v⟫_ℝ + t * c ≤ 0 := by
        filter_upwards [self_mem_nhdsWithin, hray_ineq v 0 one_pos] with t ht htv
        have ht0 : 0 < t := ht
        simp only [inner_zero_right, add_zero, map_zero, sub_zero, norm_zero, ne_eq,
          OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at htv
        exact nonpos_of_mul_nonpos_right (by simp only [c]; linarith) ht0
      have hcont : Continuous (fun t : ℝ ↦ ⟪ξ - (3 / ε) • d + p, v⟫_ℝ + t * c) := by fun_prop
      have hlim : Tendsto (fun t : ℝ ↦ ⟪ξ - (3 / ε) • d + p, v⟫_ℝ + t * c) (𝓝[>] 0)
          (𝓝 ⟪ξ - (3 / ε) • d + p, v⟫_ℝ) := by
        simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
      exact le_of_tendsto hlim hev
    have hzero : ξ - (3 / ε) • d + p = 0 := by
      have h1 := hle0 (ξ - (3 / ε) • d + p)
      rw [real_inner_self_eq_norm_sq] at h1
      exact norm_eq_zero.mp (by nlinarith [norm_nonneg (ξ - (3 / ε) • d + p)])
    calc ξ = (ξ - (3 / ε) • d + p) + ((3 / ε) • d - p) := by abel
      _ = (3 / ε) • d - p := by rw [hzero, zero_add]
  have hη_eq : η = (3 / ε) • d + q := by
    have hle0 : ∀ w : E, ⟪-η + (3 / ε) • d + q, w⟫_ℝ ≤ 0 := fun w ↦ by
      set c : ℝ := (1 / 2 : ℝ) * (-⟪Y w, w⟫_ℝ - (3 / ε) * ‖w‖ ^ 2 - 2 * ‖w‖ ^ 2)
      have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), ⟪-η + (3 / ε) • d + q, w⟫_ℝ + t * c ≤ 0 := by
        filter_upwards [self_mem_nhdsWithin, hray_ineq 0 w one_pos] with t ht htw
        have ht0 : 0 < t := ht
        simp only [inner_zero_right, zero_add, map_zero, zero_sub, norm_neg, norm_zero, ne_eq,
          OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at htw
        exact nonpos_of_mul_nonpos_right (by simp only [c]; linarith) ht0
      have hcont : Continuous (fun t : ℝ ↦ ⟪-η + (3 / ε) • d + q, w⟫_ℝ + t * c) := by fun_prop
      have hlim : Tendsto (fun t : ℝ ↦ ⟪-η + (3 / ε) • d + q, w⟫_ℝ + t * c) (𝓝[>] 0)
          (𝓝 ⟪-η + (3 / ε) • d + q, w⟫_ℝ) := by
        simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
      exact le_of_tendsto hlim hev
    have hzero : -η + (3 / ε) • d + q = 0 := by
      have h1 := hle0 (-η + (3 / ε) • d + q)
      rw [real_inner_self_eq_norm_sq] at h1
      exact norm_eq_zero.mp (by nlinarith [norm_nonneg (-η + (3 / ε) • d + q)])
    calc η = -(-η + (3 / ε) • d + q) + ((3 / ε) • d + q) := by abel
      _ = (3 / ε) • d + q := by rw [hzero, neg_zero, zero_add]
  have hquad : ∀ v w : E, ⟪X v, v⟫_ℝ - ⟪Y w, w⟫_ℝ ≤ (3 / ε) * ‖v - w‖ ^ 2 := fun v w ↦ by
    have hfor_rho : ∀ ρ > 0,
        ⟪X v, v⟫_ℝ - ⟪Y w, w⟫_ℝ ≤ (3 / ε) * ‖v - w‖ ^ 2 + 2 * ρ * (‖v‖ ^ 2 + ‖w‖ ^ 2) := by
      intro ρ hρ
      have h1 : ξ - (3 / ε) • d + p = 0 := by rw [hξ_eq]; abel
      have h2 : -η + (3 / ε) • d + q = 0 := by rw [hη_eq]; abel
      have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ),
          ⟪X v, v⟫_ℝ - ⟪Y w, w⟫_ℝ - (3 / ε) * ‖v - w‖ ^ 2 - 2 * ρ * (‖v‖ ^ 2 + ‖w‖ ^ 2) ≤ 0 := by
        filter_upwards [self_mem_nhdsWithin, hray_ineq v w hρ] with t ht htw
        have ht0 : 0 < t := ht
        rw [h1, h2, inner_zero_left, inner_zero_left, add_zero, mul_zero, zero_add] at htw
        exact nonpos_of_mul_nonpos_right htw (by positivity : 0 < t ^ 2 / 2)
      obtain ⟨_, ht⟩ := hev.exists
      linarith
    by_contra hgt
    push Not at hgt
    by_cases hvw : ‖v‖ ^ 2 + ‖w‖ ^ 2 = 0
    · have hv0 : v = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg v, norm_nonneg w])
      have hw0 : w = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg v, norm_nonneg w])
      simp [hv0, hw0] at hgt
    · have hvw_pos : 0 < ‖v‖ ^ 2 + ‖w‖ ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hvw)
      set gap : ℝ := ⟪X v, v⟫_ℝ - ⟪Y w, w⟫_ℝ - (3 / ε) * ‖v - w‖ ^ 2
      have hgap : 0 < gap := sub_pos.mpr hgt
      set ρ : ℝ := gap / (4 * (‖v‖ ^ 2 + ‖w‖ ^ 2))
      have hcontra := hfor_rho ρ (div_pos hgap (by positivity))
      have hmul : 2 * ρ * (‖v‖ ^ 2 + ‖w‖ ^ 2) = gap / 2 := by
        simp only [ρ]; field_simp [hvw_pos.ne']; ring
      linarith
  exact ⟨hξ_eq, hη_eq, hquad⟩

end AlexandrovCoupling

/-! ### Section 4: Normalized Crandall–Ishii Engine -/

section NormalizedEngine

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Product-space nullity helper: if `Suᶜ` and `Svᶜ` are null for `volume` on `E`, then the
complement of `Su ×ˢ Sv` in `WithLp 2 (E × E)` is null for `volume`. -/
private lemma volume_compl_prod_withLp_eq_zero [MeasurableSpace E] [BorelSpace E]
    {Su Sv : Set E} (hSu : (volume : Measure E) Suᶜ = 0)
    (hSv : (volume : Measure E) Svᶜ = 0) :
    (volume : Measure (WithLp 2 (E × E)))
      ({z : WithLp 2 (E × E) | (WithLp.ofLp z).1 ∈ Su ∧ (WithLp.ofLp z).2 ∈ Sv})ᶜ = 0 := by
  set Au : Set E := toMeasurable (volume : Measure E) Suᶜ
  set Av : Set E := toMeasurable (volume : Measure E) Svᶜ
  have hAu_m : MeasurableSet Au := measurableSet_toMeasurable _ _
  have hAv_m : MeasurableSet Av := measurableSet_toMeasurable _ _
  have hAu0 : (volume : Measure E) Au = 0 := by rw [measure_toMeasurable, hSu]
  have hAv0 : (volume : Measure E) Av = 0 := by rw [measure_toMeasurable, hSv]
  set T : Set (E × E) := (Au ×ˢ (univ : Set E)) ∪ ((univ : Set E) ×ˢ Av)
  have hT_m : MeasurableSet T :=
    (hAu_m.prod MeasurableSet.univ).union (MeasurableSet.univ.prod hAv_m)
  have hT0 : (volume : Measure (E × E)) T = 0 := by
    refine le_antisymm ?_ bot_le
    calc (volume : Measure (E × E)) T
        ≤ (volume : Measure (E × E)) (Au ×ˢ univ) + (volume : Measure (E × E)) (univ ×ˢ Av) :=
          measure_union_le _ _
      _ = (volume : Measure E) Au * (volume : Measure E) univ +
            (volume : Measure E) univ * (volume : Measure E) Av := by
          rw [Measure.volume_eq_prod, Measure.prod_prod, Measure.prod_prod]
      _ = 0 := by rw [hAu0, hAv0, zero_mul, mul_zero, add_zero]
  have hsub : ({z : WithLp 2 (E × E) | (WithLp.ofLp z).1 ∈ Su ∧ (WithLp.ofLp z).2 ∈ Sv})ᶜ ⊆
      (@WithLp.ofLp 2 (E × E)) ⁻¹' T := fun z hz ↦ by
    simp only [mem_compl_iff, mem_ofPred_eq, not_and_or] at hz
    rcases hz with h1 | h2
    · exact Or.inl ⟨subset_toMeasurable _ _ h1, mem_univ _⟩
    · exact Or.inr ⟨mem_univ _, subset_toMeasurable _ _ h2⟩
  have hpre0 : (volume : Measure (WithLp 2 (E × E))) ((@WithLp.ofLp 2 (E × E)) ⁻¹' T) = 0 := by
    rw [(WithLp.volume_preserving_ofLp E E).measure_preimage hT_m.nullMeasurableSet, hT0]
  exact measure_mono_null hsub hpre0

/-- Strict global maximality of the fixed-parameter ($\alpha = \varepsilon / 3$) coupled objective
$\Phi(x, y) = u^\alpha(x) - v_\alpha(y) - \frac{3}{2\varepsilon}\|(x - x_0) - (y - y_0)\|^2$. -/
private lemma strict_global_max_coupled_supInfConv {uT vT : E → ℝ} {ε r : ℝ} (hε : 0 < ε)
    (hr : 0 < r) {x₀ y₀ : E} (huT : ContinuousOn uT (closedBall x₀ r))
    (hvT : ContinuousOn vT (closedBall y₀ r)) (huT₀ : uT x₀ = 0) (hvT₀ : vT y₀ = 0)
    (hM₁ : ∀ x ∈ closedBall x₀ r, uT x ≤ r ^ 2 / (2 * ε))
    (hM₂ : ∀ y ∈ closedBall y₀ r, -(r ^ 2 / (2 * ε)) ≤ vT y)
    (hmax : ∀ x ∈ closedBall x₀ r, ∀ y ∈ closedBall y₀ r,
      uT x - vT y ≤ ‖(x - x₀) - (y - y₀)‖ ^ 2 / (2 * ε) - ‖x - x₀‖ ^ 4 - ‖y - y₀‖ ^ 4) :
    ∀ z : WithLp 2 (E × E), z ≠ WithLp.toLp 2 (x₀, y₀) →
      (supConvOn (closedBall x₀ r) uT (ε / 3) (WithLp.ofLp z).1 -
          infConvOn (closedBall y₀ r) vT (ε / 3) (WithLp.ofLp z).2 -
          (3 / (2 * ε)) * ‖((WithLp.ofLp z).1 - x₀) - ((WithLp.ofLp z).2 - y₀)‖ ^ 2) <
        (supConvOn (closedBall x₀ r) uT (ε / 3) x₀ -
          infConvOn (closedBall y₀ r) vT (ε / 3) y₀ -
          (3 / (2 * ε)) * ‖(x₀ - x₀) - (y₀ - y₀)‖ ^ 2) := by
  set α : ℝ := ε / 3
  have hα : 0 < α := by positivity
  have h2α : ∀ t : ℝ, t / (2 * α) = (3 / (2 * ε)) * t := fun t ↦ by
    simp only [α]; field_simp [hε.ne']
  set z₀ : WithLp 2 (E × E) := WithLp.toLp 2 (x₀, y₀)
  set Φ : WithLp 2 (E × E) → ℝ := fun z ↦
    supConvOn (closedBall x₀ r) uT α (WithLp.ofLp z).1 -
      infConvOn (closedBall y₀ r) vT α (WithLp.ofLp z).2 -
      (3 / (2 * ε)) * ‖((WithLp.ofLp z).1 - x₀) - ((WithLp.ofLp z).2 - y₀)‖ ^ 2
  have hle : ∀ z : WithLp 2 (E × E), Φ z ≤ 0 ∧ (Φ z = 0 → z = z₀) := fun z ↦ by
    set x := (WithLp.ofLp z).1
    set y := (WithLp.ofLp z).2
    obtain ⟨x', hx', hux'⟩ := exists_mem_eq_supConvOn (isCompact_closedBall x₀ r)
      ⟨x₀, mem_closedBall_self hr.le⟩ huT α x
    obtain ⟨y', hy', hvy'⟩ := exists_mem_eq_infConvOn (isCompact_closedBall y₀ r)
      ⟨y₀, mem_closedBall_self hr.le⟩ hvT α y
    set a : E := x - x'
    set b : E := y' - y
    set c : E := (x' - x₀) - (y' - y₀)
    have habc : a + b + c = (x - x₀) - (y - y₀) := by simp only [a, b, c]; abel
    have hsos := sum_of_squares_coupling_identity a b c
    rw [habc, show ‖b‖ = ‖y - y'‖ from norm_sub_rev y' y] at hsos
    have hΦ_eq : Φ z = uT x' - vT y' - (3 / (2 * ε)) * ‖a‖ ^ 2 - (3 / (2 * ε)) * ‖y - y'‖ ^ 2 -
        (3 / (2 * ε)) * ‖(x - x₀) - (y - y₀)‖ ^ 2 := by
      simp only [Φ, hux', hvy', h2α, x, y, a]; ring
    have hbound_sos : Φ z ≤ -‖x' - x₀‖ ^ 4 - ‖y' - y₀‖ ^ 4 -
        (1 / (2 * ε)) * (2 * ‖c + (3 / 2 : ℝ) • (a + b)‖ ^ 2 + (3 / 2 : ℝ) * ‖a - b‖ ^ 2) := by
      have hm := hmax x' hx' y' hy'
      have hdiv : (1 / (2 * ε)) *
            (3 * ‖(x - x₀) - (y - y₀)‖ ^ 2 + 3 * ‖a‖ ^ 2 + 3 * ‖y - y'‖ ^ 2 - ‖c‖ ^ 2) =
          (3 / (2 * ε)) * ‖(x - x₀) - (y - y₀)‖ ^ 2 + (3 / (2 * ε)) * ‖a‖ ^ 2 +
            (3 / (2 * ε)) * ‖y - y'‖ ^ 2 - ‖c‖ ^ 2 / (2 * ε) := by ring
      rw [← hsos, hdiv]; linarith
    have ht1 : 0 ≤ ‖x' - x₀‖ ^ 4 := pow_nonneg (norm_nonneg _) 4
    have ht2 : 0 ≤ ‖y' - y₀‖ ^ 4 := pow_nonneg (norm_nonneg _) 4
    have ht34 : 0 ≤ (1 / (2 * ε)) *
        (2 * ‖c + (3 / 2 : ℝ) • (a + b)‖ ^ 2 + (3 / 2 : ℝ) * ‖a - b‖ ^ 2) := by positivity
    refine ⟨by linarith, fun heq0 ↦ ?_⟩
    have hx'eq : x' = x₀ :=
      sub_eq_zero.mp (norm_eq_zero.mp (eq_zero_of_pow_eq_zero (by linarith : ‖x' - x₀‖ ^ 4 = 0)))
    have hy'eq : y' = y₀ :=
      sub_eq_zero.mp (norm_eq_zero.mp (eq_zero_of_pow_eq_zero (by linarith : ‖y' - y₀‖ ^ 4 = 0)))
    have hc0 : c = 0 := by simp [c, hx'eq, hy'eq]
    have hsum_nonpos : (1 / (2 * ε)) *
        (2 * ‖c + (3 / 2 : ℝ) • (a + b)‖ ^ 2 + (3 / 2 : ℝ) * ‖a - b‖ ^ 2) ≤ 0 := by linarith
    have hsum0 : 2 * ‖c + (3 / 2 : ℝ) • (a + b)‖ ^ 2 + (3 / 2 : ℝ) * ‖a - b‖ ^ 2 = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right hsum_nonpos (by positivity)) (by positivity)
    have hab_add : a + b = 0 := by
      rw [hc0, zero_add] at hsum0
      have hsq : ‖(3 / 2 : ℝ) • (a + b)‖ ^ 2 = 0 := by
        linarith [sq_nonneg ‖(3 / 2 : ℝ) • (a + b)‖, sq_nonneg ‖a - b‖]
      exact (smul_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))).resolve_left (by norm_num)
    have hab_sub : a - b = 0 := by
      have hsq : ‖a - b‖ ^ 2 = 0 := by
        linarith [sq_nonneg ‖c + (3 / 2 : ℝ) • (a + b)‖, sq_nonneg ‖a - b‖]
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    have ha0 : a = 0 := by
      have h2a : (2 : ℝ) • a = 0 := by
        rw [two_smul, show a + a = (a + b) + (a - b) by abel, hab_add, hab_sub, add_zero]
      exact (smul_eq_zero.mp h2a).resolve_left two_ne_zero
    have hb0 : b = 0 := by
      rw [show b = (a + b) - a by abel, hab_add, ha0, sub_zero]
    have hxeq : x = x₀ := by rw [← hx'eq]; exact sub_eq_zero.mp ha0
    have hyeq : y = y₀ := by rw [← hy'eq]; exact (sub_eq_zero.mp hb0).symm
    exact WithLp.ofLp_injective 2 (Prod.ext hxeq hyeq)
  have hΦ_z₀ : Φ z₀ = 0 := by
    have hu0 : 0 ≤ supConvOn (closedBall x₀ r) uT α x₀ :=
      huT₀ ▸ le_supConvOn hα hM₁ (mem_closedBall_self hr.le)
    have hv0 : infConvOn (closedBall y₀ r) vT α y₀ ≤ 0 :=
      hvT₀ ▸ infConvOn_le hα hM₂ (mem_closedBall_self hr.le)
    have hge : 0 ≤ Φ z₀ := by
      simp only [Φ, z₀, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, mul_zero, sub_zero]
      linarith
    exact le_antisymm (hle z₀).1 hge
  intro z hne
  change Φ z < Φ z₀
  rw [hΦ_z₀]
  exact lt_of_le_of_ne (hle z).1 fun h0 ↦ hne ((hle z).2 h0)

/-- Single-scale approximation step in the normalized Crandall–Ishii lemma: for any `k : ℕ`,
produces semijet elements at points within `4 / (k + 1)` of `(x₀, y₀)` with uniformly bounded
operators `‖X‖, ‖Y‖ ≤ 3 / ε` satisfying the coupled quadratic inequality. -/
private lemma crandall_ishii_normalized_step [MeasurableSpace E] [BorelSpace E]
    {Ω : Set E} (hΩ : IsOpen Ω) {uT vT : E → ℝ} (huT : ContinuousOn uT Ω) (hvT : ContinuousOn vT Ω)
    {ε r : ℝ} (hε : 0 < ε) (hr : 0 < r) {x₀ y₀ : E}
    (hK₁ : closedBall x₀ r ⊆ Ω) (hK₂ : closedBall y₀ r ⊆ Ω)
    (huT₀ : uT x₀ = 0) (hvT₀ : vT y₀ = 0)
    (huT_le : ∀ x ∈ closedBall x₀ r, uT x ≤ ‖x - x₀‖ ^ 2 / (2 * ε))
    (hvT_ge : ∀ y ∈ closedBall y₀ r, -(‖y - y₀‖ ^ 2 / (2 * ε)) ≤ vT y)
    (hM₁ : ∀ x ∈ closedBall x₀ r, uT x ≤ r ^ 2 / (2 * ε))
    (hM₂ : ∀ y ∈ closedBall y₀ r, -(r ^ 2 / (2 * ε)) ≤ vT y)
    (hmax : ∀ x ∈ closedBall x₀ r, ∀ y ∈ closedBall y₀ r,
      uT x - vT y ≤ ‖(x - x₀) - (y - y₀)‖ ^ 2 / (2 * ε) - ‖x - x₀‖ ^ 4 - ‖y - y₀‖ ^ 4)
    (k : ℕ) :
    ∃ (x' y' ξ η : E) (X Y : E →L[ℝ] E),
      ‖x' - x₀‖ ≤ 4 / ((k : ℝ) + 1) ∧
      ‖y' - y₀‖ ≤ 4 / ((k : ℝ) + 1) ∧
      ‖ξ‖ ≤ (6 / ε + 1) / ((k : ℝ) + 1) ∧
      ‖η‖ ≤ (6 / ε + 1) / ((k : ℝ) + 1) ∧
      (ξ, X) ∈ upperSemijet Ω uT x' ∧
      (η, Y) ∈ lowerSemijet Ω vT y' ∧
      ‖X‖ ≤ 3 / ε ∧ ‖Y‖ ≤ 3 / ε ∧
      ∀ v w : E, -(3 / ε) * (‖v‖ ^ 2 + ‖w‖ ^ 2) ≤ ⟪X v, v⟫_ℝ - ⟪Y w, w⟫_ℝ ∧
        ⟪X v, v⟫_ℝ - ⟪Y w, w⟫_ℝ ≤ (3 / ε) * ‖v - w‖ ^ 2 := by
  set α : ℝ := ε / 3
  have hα : 0 < α := by positivity
  have h2α : ∀ t : ℝ, t / (2 * α) = (3 / (2 * ε)) * t := fun t ↦ by
    simp only [α]; field_simp [hε.ne']
  set K₁ : Set E := closedBall x₀ r
  set K₂ : Set E := closedBall y₀ r
  set uα : E → ℝ := supConvOn K₁ uT α
  set vα : E → ℝ := infConvOn K₂ vT α
  set z₀ : WithLp 2 (E × E) := WithLp.toLp 2 (x₀, y₀)
  set Φ : WithLp 2 (E × E) → ℝ := fun z ↦
    uα (WithLp.ofLp z).1 - vα (WithLp.ofLp z).2 -
      (3 / (2 * ε)) * ‖((WithLp.ofLp z).1 - x₀) - ((WithLp.ofLp z).2 - y₀)‖ ^ 2
  have hΦ_strict : ∀ z : WithLp 2 (E × E), z ≠ z₀ → Φ z < Φ z₀ :=
    strict_global_max_coupled_supInfConv hε hr (huT.mono hK₁) (hvT.mono hK₂) huT₀ hvT₀ hM₁ hM₂ hmax
  have hconv_u : ConvexOn ℝ univ (fun x ↦ uα x + ((3 / ε) / 2) * ‖x‖ ^ 2) := by
    convert convexOn_supConvOn_add_sq ⟨x₀, mem_closedBall_self hr.le⟩ hα hM₁ using 1
    ext x; rw [h2α]; ring
  have hconv_v : ConvexOn ℝ univ (fun y ↦ (-vα y) + ((3 / ε) / 2) * ‖y‖ ^ 2) := by
    convert (concaveOn_infConvOn_sub_sq ⟨y₀, mem_closedBall_self hr.le⟩ hα hM₂).neg using 1
    ext y; simp only [Pi.neg_apply]; rw [h2α]; ring
  have hconv_Φ : ConvexOn ℝ univ (fun z : WithLp 2 (E × E) ↦ Φ z + ((9 / ε) / 2) * ‖z‖ ^ 2) := by
    have h1 : ConvexOn ℝ univ (fun z : WithLp 2 (E × E) ↦
        uα (WithLp.ofLp z).1 + ((3 / ε) / 2) * ‖(WithLp.ofLp z).1‖ ^ 2) :=
      ⟨convex_univ, fun _ _ _ _ _ _ ha hb hab ↦ hconv_u.2 (mem_univ _) (mem_univ _) ha hb hab⟩
    have h2 : ConvexOn ℝ univ (fun z : WithLp 2 (E × E) ↦
        (-vα (WithLp.ofLp z).2) + ((3 / ε) / 2) * ‖(WithLp.ofLp z).2‖ ^ 2) :=
      ⟨convex_univ, fun _ _ _ _ _ _ ha hb hab ↦ hconv_v.2 (mem_univ _) (mem_univ _) ha hb hab⟩
    convert (h1.add h2).add (convexOn_coupling_quadratic hε x₀ y₀) using 1
    ext z
    have hzn : ‖z‖ ^ 2 = ‖(WithLp.ofLp z).1‖ ^ 2 + ‖(WithLp.ofLp z).2‖ ^ 2 :=
      WithLp.prod_norm_sq_eq_of_L2 z
    dsimp only [Pi.add_apply, Φ]
    rw [hzn]; ring
  set wu : E → ℝ := fun x ↦ uα x + ((3 / ε) / 2) * ‖x‖ ^ 2
  set wv : E → ℝ := fun y ↦ (-vα y) + ((3 / ε) / 2) * ‖y‖ ^ 2
  set Su : Set E := {x | DifferentiableAt ℝ wu x ∧ ∃! A : E →L[ℝ] E, A.IsPositive ∧
    (fun y ↦ wu y - wu x - ⟪∇ wu x, y - x⟫_ℝ - ⟪A (y - x), y - x⟫_ℝ / 2)
      =o[𝓝 x] (fun y ↦ ‖y - x‖ ^ 2)}
  set Sv : Set E := {y | DifferentiableAt ℝ wv y ∧ ∃! B : E →L[ℝ] E, B.IsPositive ∧
    (fun z ↦ wv z - wv y - ⟪∇ wv y, z - y⟫_ℝ - ⟪B (z - y), z - y⟫_ℝ / 2)
      =o[𝓝 y] (fun z ↦ ‖z - y‖ ^ 2)}
  have hS_null : (volume : Measure (WithLp 2 (E × E)))
      ({z | (WithLp.ofLp z).1 ∈ Su ∧ (WithLp.ofLp z).2 ∈ Sv})ᶜ = 0 :=
    volume_compl_prod_withLp_eq_zero
      (ae_iff.mp <| by
        filter_upwards [hconv_u.ae_existsUnique_isPositive_isLittleO (μ := volume)] with x hx
        exact hx (mem_univ x))
      (ae_iff.mp <| by
        filter_upwards [hconv_v.ae_existsUnique_isPositive_isLittleO (μ := volume)] with y hy
        exact hy (mem_univ y))
  set rk : ℝ := min (r / 4) (1 / ((k : ℝ) + 1))
  set δk : ℝ := 1 / ((k : ℝ) + 1)
  have hpos := jensen_lemma_inter_measure_pos (μ := volume) (C := 9 / ε) (by positivity)
    hconv_Φ (lt_min (by positivity) (by positivity) : 0 < rk) (by positivity : 0 < δk)
    (fun z _ hne ↦ hΦ_strict z hne) hS_null
  obtain ⟨zk, ⟨hzk_pm, hxk_Su, hyk_Sv⟩⟩ := nonempty_of_measure_ne_zero hpos.ne'
  rw [mem_perturbedMaximizers_iff] at hzk_pm
  rcases hzk_pm with ⟨hzk_ball, wk, hwk_ball, hzk_max⟩
  set xk : E := (WithLp.ofLp zk).1
  set yk : E := (WithLp.ofLp zk).2
  set pk : E := (WithLp.ofLp wk).1
  set qk : E := (WithLp.ofLp wk).2
  have hcoord_le : ∀ z : WithLp 2 (E × E), ‖(WithLp.ofLp z).1‖ ≤ ‖z‖ ∧ ‖(WithLp.ofLp z).2‖ ≤ ‖z‖ :=
    fun z ↦ by
      have hsq : ‖z‖ ^ 2 = ‖(WithLp.ofLp z).1‖ ^ 2 + ‖(WithLp.ofLp z).2‖ ^ 2 :=
        WithLp.prod_norm_sq_eq_of_L2 z
      exact ⟨by nlinarith [norm_nonneg (WithLp.ofLp z).1, norm_nonneg z,
          sq_nonneg ‖(WithLp.ofLp z).2‖],
        by nlinarith [norm_nonneg (WithLp.ofLp z).2, norm_nonneg z,
          sq_nonneg ‖(WithLp.ofLp z).1‖]⟩
  have hzk_norm : ‖zk - z₀‖ < rk := by
    have h := hzk_ball
    rwa [mem_ball, dist_eq_norm] at h
  have hxk_dist : ‖xk - x₀‖ < rk := (hcoord_le (zk - z₀)).1.trans_lt hzk_norm
  have hyk_dist : ‖yk - y₀‖ < rk := (hcoord_le (zk - z₀)).2.trans_lt hzk_norm
  have hwk_norm : ‖wk‖ ≤ δk := by simpa [mem_closedBall, dist_zero_right] using hwk_ball
  have hpk_norm : ‖pk‖ ≤ δk := (hcoord_le wk).1.trans hwk_norm
  have hqk_norm : ‖qk‖ ≤ δk := (hcoord_le wk).2.trans hwk_norm
  have hxk_ball : xk ∈ ball x₀ r := by
    rw [mem_ball, dist_eq_norm]
    exact hxk_dist.trans_le ((min_le_left _ _).trans (by linarith))
  have hyk_ball : yk ∈ ball y₀ r := by
    rw [mem_ball, dist_eq_norm]
    exact hyk_dist.trans_le ((min_le_left _ _).trans (by linarith))
  obtain ⟨-, A, ⟨hApos, hAo⟩, -⟩ := hxk_Su
  obtain ⟨-, B, ⟨hBpos, hBo⟩, -⟩ := hyk_Sv
  obtain ⟨hXsymm, hXlow, hu_o, hjet_uα⟩ :=
    upperSemijet_of_alexandrov (f := uα) (C := 3 / ε) isOpen_ball hxk_ball hApos hAo
  obtain ⟨hYneg_symm, hYneg_low, hvneg_o, hjet_vα_neg⟩ :=
    upperSemijet_of_alexandrov (f := -vα) (C := 3 / ε) isOpen_ball hyk_ball hBpos hBo
  set ξk : E := ∇ wu xk - (3 / ε) • xk
  set Xk : E →L[ℝ] E := A - (3 / ε) • ContinuousLinearMap.id ℝ E
  set ηk : E := -(∇ wv yk - (3 / ε) • yk)
  set Yk : E →L[ℝ] E := -(B - (3 / ε) • ContinuousLinearMap.id ℝ E)
  have hYsymm : Yk.IsSymmetric := fun v w ↦ by
    have h := hYneg_symm v w
    simp only [Yk, ContinuousLinearMap.coe_coe, _root_.neg_apply, inner_neg_left,
      inner_neg_right] at h ⊢
    exact congrArg Neg.neg h
  have hYhigh : ∀ w : E, ⟪Yk w, w⟫_ℝ ≤ (3 / ε) * ‖w‖ ^ 2 := fun w ↦ by
    have h := hYneg_low w
    simp only [Yk, _root_.neg_apply, inner_neg_left]
    linarith
  have hjet_vα : (ηk, Yk) ∈ lowerSemijet (ball y₀ r) vα yk := by
    rw [mem_lowerSemijet_iff_neg_mem_upperSemijet]
    simpa [ηk, Yk] using hjet_vα_neg
  have hv_o : (fun y ↦ -(vα y - vα yk - ⟪ηk, y - yk⟫_ℝ -
      (1 / 2 : ℝ) * ⟪Yk (y - yk), y - yk⟫_ℝ)) =o[𝓝 yk] (fun y ↦ ‖y - yk‖ ^ 2) := by
    convert hvneg_o using 1
    ext y
    have hwv_eq : (fun z ↦ (-vα) z + 3 / ε / 2 * ‖z‖ ^ 2) = wv := rfl
    rw [hwv_eq]
    simp only [Pi.neg_apply, ηk, Yk, inner_neg_left, _root_.neg_apply]
    ring
  have hzk_max' : ∀ z ∈ closedBall (WithLp.toLp 2 (x₀, y₀)) rk,
      uα (WithLp.ofLp z).1 - vα (WithLp.ofLp z).2 -
          (3 / (2 * ε)) * ‖((WithLp.ofLp z).1 - x₀) - ((WithLp.ofLp z).2 - y₀)‖ ^ 2 +
          ⟪pk, (WithLp.ofLp z).1⟫_ℝ + ⟪qk, (WithLp.ofLp z).2⟫_ℝ ≤
        uα xk - vα yk - (3 / (2 * ε)) * ‖(xk - x₀) - (yk - y₀)‖ ^ 2 +
          ⟪pk, xk⟫_ℝ + ⟪qk, yk⟫_ℝ := fun z hz ↦ by
    have h := hzk_max z hz
    simp only [Φ, WithLp.prod_inner_apply] at h
    linarith
  have hzk_in : WithLp.toLp 2 (xk, yk) ∈ ball (WithLp.toLp 2 (x₀, y₀)) rk := hzk_ball
  obtain ⟨hξ_eq, hη_eq, hquad_up⟩ :=
    first_and_second_order_of_perturbed_max hε hzk_in hzk_max' hu_o hv_o
  have hd_norm : ‖(xk - x₀) - (yk - y₀)‖ ≤ 2 / ((k : ℝ) + 1) := by
    have h1 : ‖xk - x₀‖ ≤ 1 / ((k : ℝ) + 1) := hxk_dist.le.trans (min_le_right _ _)
    have h2 : ‖yk - y₀‖ ≤ 1 / ((k : ℝ) + 1) := hyk_dist.le.trans (min_le_right _ _)
    have h2k : 1 / ((k : ℝ) + 1) + 1 / ((k : ℝ) + 1) = 2 / ((k : ℝ) + 1) := by ring
    linarith [norm_sub_le (xk - x₀) (yk - y₀)]
  have hξ_norm : ‖ξk‖ ≤ (6 / ε + 1) / ((k : ℝ) + 1) := by
    rw [hξ_eq]
    calc ‖(3 / ε) • ((xk - x₀) - (yk - y₀)) - pk‖
        ≤ (3 / ε) * ‖(xk - x₀) - (yk - y₀)‖ + ‖pk‖ := by
          simpa [norm_smul, Real.norm_eq_abs, abs_of_pos hε] using
            norm_sub_le ((3 / ε) • ((xk - x₀) - (yk - y₀))) pk
      _ ≤ (3 / ε) * (2 / ((k : ℝ) + 1)) + 1 / ((k : ℝ) + 1) :=
          add_le_add (mul_le_mul_of_nonneg_left hd_norm (by positivity)) hpk_norm
      _ = (6 / ε + 1) / ((k : ℝ) + 1) := by ring
  have hη_norm : ‖ηk‖ ≤ (6 / ε + 1) / ((k : ℝ) + 1) := by
    rw [hη_eq]
    calc ‖(3 / ε) • ((xk - x₀) - (yk - y₀)) + qk‖
        ≤ (3 / ε) * ‖(xk - x₀) - (yk - y₀)‖ + ‖qk‖ := by
          simpa [norm_smul, Real.norm_eq_abs, abs_of_pos hε] using
            norm_add_le ((3 / ε) • ((xk - x₀) - (yk - y₀))) qk
      _ ≤ (3 / ε) * (2 / ((k : ℝ) + 1)) + 1 / ((k : ℝ) + 1) :=
          add_le_add (mul_le_mul_of_nonneg_left hd_norm (by positivity)) hqk_norm
      _ = (6 / ε + 1) / ((k : ℝ) + 1) := by ring
  have hX_opNorm : ‖Xk‖ ≤ 3 / ε :=
    opNorm_le_of_isSymmetric_abs_inner_le hXsymm (by positivity) fun v ↦
      abs_le.mpr ⟨by linarith [hXlow v], by simpa using hquad_up v 0⟩
  have hY_opNorm : ‖Yk‖ ≤ 3 / ε :=
    opNorm_le_of_isSymmetric_abs_inner_le hYsymm (by positivity) fun w ↦
      abs_le.mpr ⟨by have h := hquad_up 0 w; simp at h; linarith, hYhigh w⟩
  obtain ⟨x'k, hx'k_K₁, hux'k⟩ := exists_mem_eq_supConvOn (isCompact_closedBall x₀ r)
    ⟨x₀, mem_closedBall_self hr.le⟩ (huT.mono hK₁) α xk
  obtain ⟨y'k, hy'k_K₂, hvy'k⟩ := exists_mem_eq_infConvOn (isCompact_closedBall y₀ r)
    ⟨y₀, mem_closedBall_self hr.le⟩ (hvT.mono hK₂) α yk
  have hx'k_disp : ‖x'k - x₀‖ ≤ 4 * ‖xk - x₀‖ :=
    norm_sub_le_four_mul_of_eq_supConvOn hε (mem_closedBall_self hr.le) hx'k_K₁ hM₁ huT₀ huT_le
      hux'k
  have hy'k_disp : ‖y'k - y₀‖ ≤ 4 * ‖yk - y₀‖ := by
    refine norm_sub_le_four_mul_of_eq_supConvOn (f := -vT) (M := r ^ 2 / (2 * ε)) hε
      (mem_closedBall_self hr.le) hy'k_K₂
      (fun y hy ↦ by simp only [Pi.neg_apply]; linarith [hM₂ y hy]) (by simp [hvT₀])
      (fun y hy ↦ by simp only [Pi.neg_apply]; linarith [hvT_ge y hy]) ?_
    rw [infConvOn_def] at hvy'k
    simp only [Pi.neg_apply]
    linarith
  have hx'k_ball : x'k ∈ ball x₀ r := by
    rw [mem_ball, dist_eq_norm]
    linarith [hxk_dist.trans_le (min_le_left _ _)]
  have hy'k_ball : y'k ∈ ball y₀ r := by
    rw [mem_ball, dist_eq_norm]
    linarith [hyk_dist.trans_le (min_le_left _ _)]
  have hjet_uT_ball := (mem_upperSemijet_of_supConvOn isOpen_ball ball_subset_closedBall hα hM₁
    hx'k_ball hux'k hjet_uα).2.1
  have hjet_vT_ball := (mem_lowerSemijet_of_infConvOn isOpen_ball ball_subset_closedBall hα hM₂
    hy'k_ball hvy'k hjet_vα).2.1
  have hjet_uT : (ξk, Xk) ∈ upperSemijet Ω uT x'k := by
    rw [mem_upperSemijet_iff] at hjet_uT_ball ⊢
    have hx'Ω : x'k ∈ Ω := hK₁ (ball_subset_closedBall hx'k_ball)
    refine ⟨hx'Ω, hjet_uT_ball.2.1, fun ρ hρ ↦ ?_⟩
    have h := hjet_uT_ball.2.2 ρ hρ
    rwa [isOpen_ball.nhdsWithin_eq hx'k_ball, ← hΩ.nhdsWithin_eq hx'Ω] at h
  have hjet_vT : (ηk, Yk) ∈ lowerSemijet Ω vT y'k := by
    rw [mem_lowerSemijet_iff] at hjet_vT_ball ⊢
    have hy'Ω : y'k ∈ Ω := hK₂ (ball_subset_closedBall hy'k_ball)
    refine ⟨hy'Ω, hjet_vT_ball.2.1, fun ρ hρ ↦ ?_⟩
    have h := hjet_vT_ball.2.2 ρ hρ
    rwa [isOpen_ball.nhdsWithin_eq hy'k_ball, ← hΩ.nhdsWithin_eq hy'Ω] at h
  have h4k : 4 * (1 / ((k : ℝ) + 1)) = 4 / ((k : ℝ) + 1) := by ring
  exact ⟨x'k, y'k, ξk, ηk, Xk, Yk,
    by linarith [hxk_dist.le.trans (min_le_right _ _)],
    by linarith [hyk_dist.le.trans (min_le_right _ _)],
    hξ_norm, hη_norm, hjet_uT, hjet_vT, hX_opNorm, hY_opNorm,
    fun v w ↦ ⟨by linarith [hXlow v, hYhigh w], hquad_up v w⟩⟩

/-- Normalized Crandall–Ishii lemma with zero linear coupling and strict quartic penalization. -/
private lemma crandall_ishii_normalized {Ω : Set E} (hΩ : IsOpen Ω)
    {uT vT : E → ℝ} (huT : ContinuousOn uT Ω) (hvT : ContinuousOn vT Ω)
    {ε r : ℝ} (hε : 0 < ε) (hr : 0 < r) {x₀ y₀ : E}
    (hK₁ : closedBall x₀ r ⊆ Ω) (hK₂ : closedBall y₀ r ⊆ Ω)
    (huT₀ : uT x₀ = 0) (hvT₀ : vT y₀ = 0)
    (hmax : ∀ x ∈ closedBall x₀ r, ∀ y ∈ closedBall y₀ r,
      uT x - vT y ≤ ‖(x - x₀) - (y - y₀)‖ ^ 2 / (2 * ε) - ‖x - x₀‖ ^ 4 - ‖y - y₀‖ ^ 4) :
    ∃ X Y : E →L[ℝ] E,
      (0, X) ∈ closedUpperSemijet Ω uT x₀ ∧
      (0, Y) ∈ closedLowerSemijet Ω vT y₀ ∧
      ∀ v w : E, -(3 / ε) * (‖v‖ ^ 2 + ‖w‖ ^ 2) ≤ ⟪X v, v⟫_ℝ - ⟪Y w, w⟫_ℝ ∧
        ⟪X v, v⟫_ℝ - ⟪Y w, w⟫_ℝ ≤ (3 / ε) * ‖v - w‖ ^ 2 := by
  let : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  have hx₀K₁ : x₀ ∈ closedBall x₀ r := mem_closedBall_self hr.le
  have hy₀K₂ : y₀ ∈ closedBall y₀ r := mem_closedBall_self hr.le
  have huT_le : ∀ x ∈ closedBall x₀ r, uT x ≤ ‖x - x₀‖ ^ 2 / (2 * ε) := fun x hx ↦ by
    have h := hmax x hx y₀ hy₀K₂
    simp only [hvT₀, sub_zero, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow] at h
    linarith [pow_nonneg (norm_nonneg (x - x₀)) 4]
  have hvT_ge : ∀ y ∈ closedBall y₀ r, -(‖y - y₀‖ ^ 2 / (2 * ε)) ≤ vT y := fun y hy ↦ by
    have h := hmax x₀ hx₀K₁ y hy
    simp only [huT₀, zero_sub, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, norm_neg] at h
    linarith [pow_nonneg (norm_nonneg (y - y₀)) 4]
  have hM₁ : ∀ x ∈ closedBall x₀ r, uT x ≤ r ^ 2 / (2 * ε) := fun x hx ↦ by
    have hxn : ‖x - x₀‖ ≤ r := by simpa [mem_closedBall, dist_eq_norm] using hx
    exact (huT_le x hx).trans (div_le_div_of_nonneg_right (by nlinarith [norm_nonneg (x - x₀)])
      (by positivity))
  have hM₂ : ∀ y ∈ closedBall y₀ r, -(r ^ 2 / (2 * ε)) ≤ vT y := fun y hy ↦ by
    have hyn : ‖y - y₀‖ ≤ r := by simpa [mem_closedBall, dist_eq_norm] using hy
    have hdiv : ‖y - y₀‖ ^ 2 / (2 * ε) ≤ r ^ 2 / (2 * ε) :=
      div_le_div_of_nonneg_right (by nlinarith [norm_nonneg (y - y₀)]) (by positivity)
    linarith [hvT_ge y hy]
  choose xs ys ξs ηs Xs Ys hxs_b hys_b hξs_b hηs_b hjet_u hjet_v hXs_b hYs_b hquad_s using
    crandall_ishii_normalized_step hΩ huT hvT hε hr hK₁ hK₂ huT₀ hvT₀ huT_le hvT_ge hM₁ hM₂ hmax
  have hcomp : IsCompact (closedBall (0 : E →L[ℝ] E) (3 / ε) ×ˢ
      closedBall (0 : E →L[ℝ] E) (3 / ε)) :=
    (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hmem_cb : ∀ k, (Xs k, Ys k) ∈ closedBall (0 : E →L[ℝ] E) (3 / ε) ×ˢ
      closedBall (0 : E →L[ℝ] E) (3 / ε) := fun k ↦
    ⟨by simpa [mem_closedBall, dist_zero_right] using hXs_b k,
     by simpa [mem_closedBall, dist_zero_right] using hYs_b k⟩
  obtain ⟨⟨X, Y⟩, -, φ, hφ_mono, hφ_lim⟩ := hcomp.tendsto_subseq hmem_cb
  have hX_lim : Tendsto (fun j ↦ Xs (φ j)) atTop (𝓝 X) := (continuous_fst.tendsto _).comp hφ_lim
  have hY_lim : Tendsto (fun j ↦ Ys (φ j)) atTop (𝓝 Y) := (continuous_snd.tendsto _).comp hφ_lim
  have hinv_lim : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hxs_lim : Tendsto xs atTop (𝓝 x₀) :=
    tendsto_sub_nhds_zero_iff.mp
      (squeeze_zero_norm hxs_b (by simpa [div_eq_mul_inv] using hinv_lim.const_mul 4))
  have hys_lim : Tendsto ys atTop (𝓝 y₀) :=
    tendsto_sub_nhds_zero_iff.mp
      (squeeze_zero_norm hys_b (by simpa [div_eq_mul_inv] using hinv_lim.const_mul 4))
  have hξs_lim : Tendsto ξs atTop (𝓝 0) :=
    squeeze_zero_norm hξs_b (by simpa [div_eq_mul_inv] using hinv_lim.const_mul (6 / ε + 1))
  have hηs_lim : Tendsto ηs atTop (𝓝 0) :=
    squeeze_zero_norm hηs_b (by simpa [div_eq_mul_inv] using hinv_lim.const_mul (6 / ε + 1))
  have hxsφ : Tendsto (fun j ↦ xs (φ j)) atTop (𝓝 x₀) := hxs_lim.comp hφ_mono.tendsto_atTop
  have hysφ : Tendsto (fun j ↦ ys (φ j)) atTop (𝓝 y₀) := hys_lim.comp hφ_mono.tendsto_atTop
  have hx₀Ω : x₀ ∈ Ω := hK₁ hx₀K₁
  have hy₀Ω : y₀ ∈ Ω := hK₂ hy₀K₂
  have huT_lim : Tendsto (fun j ↦ uT (xs (φ j))) atTop (𝓝 (uT x₀)) :=
    (huT.continuousAt (hΩ.mem_nhds hx₀Ω)).tendsto.comp hxsφ
  have hvT_lim : Tendsto (fun j ↦ vT (ys (φ j))) atTop (𝓝 (vT y₀)) :=
    (hvT.continuousAt (hΩ.mem_nhds hy₀Ω)).tendsto.comp hysφ
  have hXsymm : X.IsSymmetric :=
    isSymmetric_of_tendsto (fun j ↦ (mem_upperSemijet_iff.mp (hjet_u (φ j))).2.1) hX_lim
  have hYsymm : Y.IsSymmetric :=
    isSymmetric_of_tendsto (fun j ↦ (mem_lowerSemijet_iff.mp (hjet_v (φ j))).2.1) hY_lim
  refine ⟨X, Y, ?_, ?_, fun v w ↦ ?_⟩
  · rw [mem_closedUpperSemijet_iff]
    exact ⟨hx₀Ω, hXsymm, fun j ↦ xs (φ j), fun j ↦ ξs (φ j), fun j ↦ Xs (φ j),
      fun j ↦ hjet_u (φ j), hxsφ, huT_lim, hξs_lim.comp hφ_mono.tendsto_atTop, hX_lim⟩
  · rw [mem_closedLowerSemijet_iff]
    exact ⟨hy₀Ω, hYsymm, fun j ↦ ys (φ j), fun j ↦ ηs (φ j), fun j ↦ Ys (φ j),
      fun j ↦ hjet_v (φ j), hysφ, hvT_lim, hηs_lim.comp hφ_mono.tendsto_atTop, hY_lim⟩
  · have hlim_quad : Tendsto (fun j ↦ ⟪Xs (φ j) v, v⟫_ℝ - ⟪Ys (φ j) w, w⟫_ℝ) atTop
        (𝓝 (⟪X v, v⟫_ℝ - ⟪Y w, w⟫_ℝ)) :=
      ((((ContinuousLinearMap.apply ℝ E v).continuous.tendsto X).comp hX_lim).inner
        tendsto_const_nhds).sub
        ((((ContinuousLinearMap.apply ℝ E w).continuous.tendsto Y).comp hY_lim).inner
          tendsto_const_nhds)
    exact ⟨ge_of_tendsto hlim_quad (.of_forall fun j ↦ (hquad_s (φ j) v w).1),
      le_of_tendsto hlim_quad (.of_forall fun j ↦ (hquad_s (φ j) v w).2)⟩

end NormalizedEngine

/-! ### Section 5: The Crandall–Ishii Lemma and Loewner Corollaries -/

section CrandallIshii

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The Crandall–Ishii Lemma (quadratic coupling)**: let `E` be a finite-dimensional real inner
product space, `Ω ⊆ E` open, `u, v : E → ℝ` continuous on `Ω`, `ε > 0`, and `r > 0` with
$\overline{B}(x_0, r) \subseteq \Omega$ and $\overline{B}(y_0, r) \subseteq \Omega$. If $(x_0, y_0)$
maximizes $(x, y) \mapsto u(x) - v(y) - \frac{1}{2\varepsilon}\|x - y\|^2$ on
$\overline{B}(x_0, r) \times \overline{B}(y_0, r)$, then setting $p = \varepsilon^{-1}(x_0 - y_0)$,
there exist symmetric operators $X, Y \in \mathcal{L}(E)$ such that:
1. $(p, X) \in \overline{J}^{2,+}_\Omega u(x_0)$,
2. $(p, Y) \in \overline{J}^{2,-}_\Omega v(y_0)$, and
3. $-\frac{3}{\varepsilon}(\|v\|^2 + \|w\|^2) \le \langle X v, v\rangle - \langle Y w, w\rangle
   \le \frac{3}{\varepsilon}\|v - w\|^2$ for all $v, w \in E$. -/
theorem crandall_ishii_quadratic {Ω : Set E} (hΩ : IsOpen Ω)
    {u v : E → ℝ} (hu : ContinuousOn u Ω) (hv : ContinuousOn v Ω)
    {ε r : ℝ} (hε : 0 < ε) (hr : 0 < r) {x₀ y₀ : E}
    (hK₁ : closedBall x₀ r ⊆ Ω) (hK₂ : closedBall y₀ r ⊆ Ω)
    (hmax : ∀ x ∈ closedBall x₀ r, ∀ y ∈ closedBall y₀ r,
      u x - v y - ‖x - y‖ ^ 2 / (2 * ε) ≤ u x₀ - v y₀ - ‖x₀ - y₀‖ ^ 2 / (2 * ε)) :
    ∃ X Y : E →L[ℝ] E,
      ((1 / ε) • (x₀ - y₀), X) ∈ closedUpperSemijet Ω u x₀ ∧
      ((1 / ε) • (x₀ - y₀), Y) ∈ closedLowerSemijet Ω v y₀ ∧
      ∀ v w : E, -(3 / ε) * (‖v‖ ^ 2 + ‖w‖ ^ 2) ≤ ⟪X v, v⟫_ℝ - ⟪Y w, w⟫_ℝ ∧
        ⟪X v, v⟫_ℝ - ⟪Y w, w⟫_ℝ ≤ (3 / ε) * ‖v - w‖ ^ 2 := by
  set p₀ : E := (1 / ε) • (x₀ - y₀)
  set uT : E → ℝ := fun x ↦ u x - u x₀ - ⟪p₀, x - x₀⟫_ℝ - ‖x - x₀‖ ^ 4
  set vT : E → ℝ := fun y ↦ v y - v y₀ - ⟪p₀, y - y₀⟫_ℝ + ‖y - y₀‖ ^ 4
  have huT_cont : ContinuousOn uT Ω := by
    have hsub : Continuous (fun x : E ↦ x - x₀) := continuous_id.sub continuous_const
    exact ((hu.sub continuousOn_const).sub
      ((innerSL ℝ p₀).continuous.comp hsub).continuousOn).sub (hsub.norm.pow 4).continuousOn
  have hvT_cont : ContinuousOn vT Ω := by
    have hsub : Continuous (fun y : E ↦ y - y₀) := continuous_id.sub continuous_const
    exact ((hv.sub continuousOn_const).sub
      ((innerSL ℝ p₀).continuous.comp hsub).continuousOn).add (hsub.norm.pow 4).continuousOn
  have huT₀ : uT x₀ = 0 := by simp [uT]
  have hvT₀ : vT y₀ = 0 := by simp [vT]
  have hmax_norm : ∀ x ∈ closedBall x₀ r, ∀ y ∈ closedBall y₀ r,
      uT x - vT y ≤ ‖(x - x₀) - (y - y₀)‖ ^ 2 / (2 * ε) - ‖x - x₀‖ ^ 4 - ‖y - y₀‖ ^ 4 := by
    intro x hx y hy
    have hm := hmax x hx y hy
    have hid := norm_sq_shift_identity x y x₀ y₀
    have hdiv : ‖x - y‖ ^ 2 / (2 * ε) - ‖x₀ - y₀‖ ^ 2 / (2 * ε) =
        ⟪p₀, x - x₀⟫_ℝ - ⟪p₀, y - y₀⟫_ℝ + ‖(x - x₀) - (y - y₀)‖ ^ 2 / (2 * ε) := by
      have hp : ⟪p₀, x - x₀⟫_ℝ - ⟪p₀, y - y₀⟫_ℝ =
          (2 * ⟪x₀ - y₀, (x - x₀) - (y - y₀)⟫_ℝ) / (2 * ε) := by
        rw [← inner_sub_right, show p₀ = (1 / ε) • (x₀ - y₀) from rfl, real_inner_smul_left]
        field_simp [hε.ne']
      rw [hp, ← sub_div, ← add_div]
      congr 1
      linarith
    simp only [uT, vT]
    linarith
  obtain ⟨X, Y, hX, hY, hquad⟩ :=
    crandall_ishii_normalized hΩ huT_cont hvT_cont hε hr hK₁ hK₂ huT₀ hvT₀ hmax_norm
  refine ⟨X, Y, ?_, ?_, hquad⟩
  · simpa [p₀] using mem_closedUpperSemijet_of_sub_linear_quartic hX
  · simpa [p₀] using mem_closedLowerSemijet_of_sub_linear_add_quartic hY

/-- **The Crandall–Ishii Lemma (`IsLocalMaxOn` formulation)**: equivalent version of
`crandall_ishii_quadratic` assuming that $(x_0, y_0) \in \Omega \times \Omega$ is a local maximizer
of $(x, y) \mapsto u(x) - v(y) - \frac{1}{2\varepsilon}\|x - y\|^2$ on $\Omega \times \Omega$. -/
theorem crandall_ishii_quadratic_of_isLocalMaxOn {Ω : Set E} (hΩ : IsOpen Ω)
    {u v : E → ℝ} (hu : ContinuousOn u Ω) (hv : ContinuousOn v Ω)
    {ε : ℝ} (hε : 0 < ε) {x₀ y₀ : E} (hx₀ : x₀ ∈ Ω) (hy₀ : y₀ ∈ Ω)
    (hloc : IsLocalMaxOn (fun z : E × E ↦ u z.1 - v z.2 - ‖z.1 - z.2‖ ^ 2 / (2 * ε))
      (Ω ×ˢ Ω) (x₀, y₀)) :
    ∃ X Y : E →L[ℝ] E,
      ((1 / ε) • (x₀ - y₀), X) ∈ closedUpperSemijet Ω u x₀ ∧
      ((1 / ε) • (x₀ - y₀), Y) ∈ closedLowerSemijet Ω v y₀ ∧
      ∀ v w : E, -(3 / ε) * (‖v‖ ^ 2 + ‖w‖ ^ 2) ≤ ⟪X v, v⟫_ℝ - ⟪Y w, w⟫_ℝ ∧
        ⟪X v, v⟫_ℝ - ⟪Y w, w⟫_ℝ ≤ (3 / ε) * ‖v - w‖ ^ 2 := by
  have hmem : (x₀, y₀) ∈ Ω ×ˢ Ω := ⟨hx₀, hy₀⟩
  have hloc_nhds : ∀ᶠ z in 𝓝 (x₀, y₀),
      u z.1 - v z.2 - ‖z.1 - z.2‖ ^ 2 / (2 * ε) ≤
        u x₀ - v y₀ - ‖x₀ - y₀‖ ^ 2 / (2 * ε) := by
    rw [← (hΩ.prod hΩ).nhdsWithin_eq hmem]
    exact hloc
  have hopen_nhds : ∀ᶠ z in 𝓝 (x₀, y₀), z ∈ Ω ×ˢ Ω := (hΩ.prod hΩ).mem_nhds hmem
  obtain ⟨R, hR, hball⟩ := Metric.eventually_nhds_iff.mp (hopen_nhds.and hloc_nhds)
  have hr : 0 < R / 2 := half_pos hR
  have hK₁ : closedBall x₀ (R / 2) ⊆ Ω := fun x hx ↦
    (hball (show dist (x, y₀) (x₀, y₀) < R by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
      exact (mem_closedBall.mp hx).trans_lt (half_lt_self hR))).1.1
  have hK₂ : closedBall y₀ (R / 2) ⊆ Ω := fun y hy ↦
    (hball (show dist (x₀, y) (x₀, y₀) < R by
      rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
      exact (mem_closedBall.mp hy).trans_lt (half_lt_self hR))).1.2
  refine crandall_ishii_quadratic hΩ hu hv hε hr hK₁ hK₂ fun x hx y hy ↦ ?_
  exact (hball (show dist (x, y) (x₀, y₀) < R by
    rw [Prod.dist_eq]
    exact max_lt ((mem_closedBall.mp hx).trans_lt (half_lt_self hR))
      ((mem_closedBall.mp hy).trans_lt (half_lt_self hR)))).2

/-- **Loewner-order corollary of the Crandall–Ishii lemma**: under the hypotheses of
`crandall_ishii_quadratic`, there exist symmetric $X, Y \in \mathcal{L}(E)$ with
$(\varepsilon^{-1}(x_0 - y_0), X) \in \overline{J}^{2,+}_\Omega u(x_0)$,
$(\varepsilon^{-1}(x_0 - y_0), Y) \in \overline{J}^{2,-}_\Omega v(y_0)$, and $X \le Y$ in the
Loewner order ($\langle X v, v\rangle \le \langle Y v, v\rangle$ for all $v \in E$). -/
theorem crandall_ishii_loewner {Ω : Set E} (hΩ : IsOpen Ω)
    {u v : E → ℝ} (hu : ContinuousOn u Ω) (hv : ContinuousOn v Ω)
    {ε r : ℝ} (hε : 0 < ε) (hr : 0 < r) {x₀ y₀ : E}
    (hK₁ : closedBall x₀ r ⊆ Ω) (hK₂ : closedBall y₀ r ⊆ Ω)
    (hmax : ∀ x ∈ closedBall x₀ r, ∀ y ∈ closedBall y₀ r,
      u x - v y - ‖x - y‖ ^ 2 / (2 * ε) ≤ u x₀ - v y₀ - ‖x₀ - y₀‖ ^ 2 / (2 * ε)) :
    ∃ X Y : E →L[ℝ] E,
      ((1 / ε) • (x₀ - y₀), X) ∈ closedUpperSemijet Ω u x₀ ∧
      ((1 / ε) • (x₀ - y₀), Y) ∈ closedLowerSemijet Ω v y₀ ∧
      ∀ v : E, ⟪X v, v⟫_ℝ ≤ ⟪Y v, v⟫_ℝ := by
  obtain ⟨X, Y, hX, hY, hquad⟩ := crandall_ishii_quadratic hΩ hu hv hε hr hK₁ hK₂ hmax
  refine ⟨X, Y, hX, hY, fun v ↦ ?_⟩
  have hv0 := (hquad v v).2
  simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    mul_zero] at hv0
  linarith

/-- **Loewner-order corollary (`IsLocalMaxOn` formulation)**: under the hypotheses of
`crandall_ishii_quadratic_of_isLocalMaxOn`, there exist symmetric $X, Y \in \mathcal{L}(E)$ with
$(\varepsilon^{-1}(x_0 - y_0), X) \in \overline{J}^{2,+}_\Omega u(x_0)$,
$(\varepsilon^{-1}(x_0 - y_0), Y) \in \overline{J}^{2,-}_\Omega v(y_0)$, and $X \le Y$ in the
Loewner order. -/
theorem crandall_ishii_loewner_of_isLocalMaxOn {Ω : Set E} (hΩ : IsOpen Ω)
    {u v : E → ℝ} (hu : ContinuousOn u Ω) (hv : ContinuousOn v Ω)
    {ε : ℝ} (hε : 0 < ε) {x₀ y₀ : E} (hx₀ : x₀ ∈ Ω) (hy₀ : y₀ ∈ Ω)
    (hloc : IsLocalMaxOn (fun z : E × E ↦ u z.1 - v z.2 - ‖z.1 - z.2‖ ^ 2 / (2 * ε))
      (Ω ×ˢ Ω) (x₀, y₀)) :
    ∃ X Y : E →L[ℝ] E,
      ((1 / ε) • (x₀ - y₀), X) ∈ closedUpperSemijet Ω u x₀ ∧
      ((1 / ε) • (x₀ - y₀), Y) ∈ closedLowerSemijet Ω v y₀ ∧
      ∀ v : E, ⟪X v, v⟫_ℝ ≤ ⟪Y v, v⟫_ℝ := by
  obtain ⟨X, Y, hX, hY, hquad⟩ := crandall_ishii_quadratic_of_isLocalMaxOn hΩ hu hv hε hx₀ hy₀ hloc
  refine ⟨X, Y, hX, hY, fun v ↦ ?_⟩
  have hv0 := (hquad v v).2
  simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    mul_zero] at hv0
  linarith

/-- **Operator-norm and Loewner corollary of the Crandall–Ishii lemma**: the operators $X, Y$
produced by `crandall_ishii_quadratic` satisfy both $X \le Y$ in Loewner order and the explicit
operator-norm bounds $\|X\| \le 3 / \varepsilon$ and $\|Y\| \le 3 / \varepsilon$. -/
theorem crandall_ishii_quadratic_opNorm {Ω : Set E} (hΩ : IsOpen Ω)
    {u v : E → ℝ} (hu : ContinuousOn u Ω) (hv : ContinuousOn v Ω)
    {ε r : ℝ} (hε : 0 < ε) (hr : 0 < r) {x₀ y₀ : E}
    (hK₁ : closedBall x₀ r ⊆ Ω) (hK₂ : closedBall y₀ r ⊆ Ω)
    (hmax : ∀ x ∈ closedBall x₀ r, ∀ y ∈ closedBall y₀ r,
      u x - v y - ‖x - y‖ ^ 2 / (2 * ε) ≤ u x₀ - v y₀ - ‖x₀ - y₀‖ ^ 2 / (2 * ε)) :
    ∃ X Y : E →L[ℝ] E,
      ((1 / ε) • (x₀ - y₀), X) ∈ closedUpperSemijet Ω u x₀ ∧
      ((1 / ε) • (x₀ - y₀), Y) ∈ closedLowerSemijet Ω v y₀ ∧
      (∀ v : E, ⟪X v, v⟫_ℝ ≤ ⟪Y v, v⟫_ℝ) ∧
      ‖X‖ ≤ 3 / ε ∧ ‖Y‖ ≤ 3 / ε := by
  obtain ⟨X, Y, hX, hY, hquad⟩ := crandall_ishii_quadratic hΩ hu hv hε hr hK₁ hK₂ hmax
  have hXsymm : X.IsSymmetric := (mem_closedUpperSemijet_iff.mp hX).2.1
  have hYsymm : Y.IsSymmetric := (mem_closedLowerSemijet_iff.mp hY).2.1
  refine ⟨X, Y, hX, hY, fun v ↦ ?_, ?_, ?_⟩
  · have hv0 := (hquad v v).2
    simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero] at hv0
    linarith
  · exact opNorm_le_of_isSymmetric_abs_inner_le hXsymm (by positivity) fun v ↦ by
      have h := hquad v 0
      simp only [map_zero, inner_zero_left, sub_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, add_zero] at h
      exact abs_le.mpr ⟨by linarith [h.1], h.2⟩
  · exact opNorm_le_of_isSymmetric_abs_inner_le hYsymm (by positivity) fun w ↦ by
      have h := hquad 0 w
      simp only [map_zero, inner_zero_left, zero_sub, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, zero_add, norm_neg] at h
      exact abs_le.mpr ⟨by linarith [h.2], by linarith [h.1]⟩

end CrandallIshii

/-! ### Section 6: Non-Vacuity Witness on `ℝ` -/

section Witnesses

/-- Non-vacuity witness for `crandall_ishii_quadratic` on `ℝ`: for $u(x) = -x^2$, $v(y) = y^2$,
$\Omega = \mathbb{R}$, $\varepsilon = 1$, and $(x_0, y_0) = (0, 0)$, all hypotheses of
`crandall_ishii_quadratic` hold and produce symmetric operators $X, Y \in \mathcal{L}(\mathbb{R})$
with $(0, X) \in \overline{J}^{2,+}_{\mathbb{R}} u(0)$,
$(0, Y) \in \overline{J}^{2,-}_{\mathbb{R}} v(0)$, and the two-sided quadratic bound
$-3(v^2 + w^2) \le \langle X v, v\rangle - \langle Y w, w\rangle \le 3(v - w)^2$. -/
theorem witness_crandall_ishii_real :
    ∃ X Y : ℝ →L[ℝ] ℝ,
      ((0 : ℝ), X) ∈ closedUpperSemijet (univ : Set ℝ) (fun x : ℝ ↦ -x ^ 2) 0 ∧
      ((0 : ℝ), Y) ∈ closedLowerSemijet (univ : Set ℝ) (fun y : ℝ ↦ y ^ 2) 0 ∧
      ∀ v w : ℝ, -3 * (‖v‖ ^ 2 + ‖w‖ ^ 2) ≤ ⟪X v, v⟫_ℝ - ⟪Y w, w⟫_ℝ ∧
        ⟪X v, v⟫_ℝ - ⟪Y w, w⟫_ℝ ≤ 3 * ‖v - w‖ ^ 2 := by
  have h := crandall_ishii_quadratic (E := ℝ) isOpen_univ
    (u := fun x : ℝ ↦ -x ^ 2) (v := fun y : ℝ ↦ y ^ 2)
    (by fun_prop : Continuous fun x : ℝ ↦ -x ^ 2).continuousOn
    (by fun_prop : Continuous fun y : ℝ ↦ y ^ 2).continuousOn
    one_pos one_pos (subset_univ _) (subset_univ _) (x₀ := 0) (y₀ := 0)
    fun x _ y _ ↦ by
      simp only [sub_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        zero_div, neg_zero]
      have h1 : 0 ≤ x ^ 2 := sq_nonneg x
      have h2 : 0 ≤ y ^ 2 := sq_nonneg y
      have h3 : 0 ≤ ‖x - y‖ ^ 2 / (2 * (1 : ℝ)) := by positivity
      linarith
  simpa using h

end Witnesses

end TauCeti.PDE
