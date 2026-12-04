module

public import PaperLib.Algebra.Polynomial.ConstructiveApproximationCarleman.BernsteinOperator
public import Mathlib.Analysis.Complex.Exponential

import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Sqrt

/-!
# Sikkema's Bernstein Step-Moment Core: Fourth Moment, Hoeffding Tails, and Small Degrees

This module develops the algebraic and small-degree core of Sikkema's sharp first-modulus bound for
the Bernstein polynomial operator on $[0, 1]$ (`Polynomial.sikkemaConst`):

- **Modulus of continuity and Bernstein step-moment functional**: `Polynomial.modulusOnIcc`,
  `Polynomial.sikkemaConst`, `Polynomial.bernsteinStepSum`, reflection symmetry
  $S_n(1 - x) = S_n(x)$, and modulus-majorization $|B_n(f)(x) - f(x)| \le S_n(x)\,\omega(f, 1 /
  \sqrt{n})$.
- **Exact fourth central moment and Hoeffding tail majorant**: exact polynomial identity
  $\sum_{k=0}^n (n X - k)^4 b_{n, k}(X) = n X(1 - X)\bigl(3(n - 2)X(1 - X) + 1\bigr)$,
  variance-regime bound $S_n(x) \le \kappa_{\mathrm{Sik}}$ whenever $x(1 - x) \le 1 / 6$, and
  sub-Gaussian tail bound $\sum_{m \ge 2} T_{n, m}(x) \le 1 / 1000$.
- **De Casteljau certificates and exact degree-$6$ analysis**: division-free integer De Casteljau
  subdivision certificates proving $S_n(x) \le \kappa_{\mathrm{Sik}}$ on $[21 / 100, 1 / 2]$ for
  $1 \le n \le 35$ ($n \ne 6$), together with the exact piecewise-polynomial analysis of $S_6(x)$
  attaining $\kappa_{\mathrm{Sik}}$ at $x_0 = (5 - \sqrt{6}) / 6$.

## Main declarations

- `Polynomial.modulusOnIcc`, `Polynomial.modulusOnIcc_def`, `Polynomial.modulusOnIcc_nonneg`,
  `Polynomial.abs_sub_le_modulusOnIcc`, `Polynomial.modulusOnIcc_mono`: modulus of continuity on
  $[0, 1]$.
- `Polynomial.sikkemaConst`, `Polynomial.sikkemaConst_def`, `Polynomial.one_lt_sikkemaConst`,
  `Polynomial.sikkemaConst_lt_five_fourths`, `Polynomial.bernsteinStepSum`,
  `Polynomial.bernsteinStepSum_def`, `Polynomial.bernsteinStepSum_one_sub`: Sikkema's constant and
  the Bernstein step-moment functional.
- `Polynomial.bernsteinPolynomial_fourth_central_moment`,
  `Polynomial.bernsteinStepSum_le_one_add_sum_tail`,
  `Polynomial.bernsteinStepSum_le_sikkemaConst_of_mul_le_one_sixth`,
  `Polynomial.sum_Ico_two_bernsteinTailSum_le`: fourth central moment, layer-cake upper bound,
  variance-regime bound, and Hoeffding tail sum bound.
- `Polynomial.sikkema_poly_six_eval_extremizer`, `Polynomial.bernsteinStepSum_six_le_sikkemaConst`,
  `Polynomial.bernsteinStepSum_le_sikkemaConst_of_le_35`: exact degree-$6$ extremizer and universal
  bound for $1 \le n \le 35$ on $[21 / 100, 1 / 2]$.
-/

@[expose] public section

namespace Polynomial

open Finset Real

section Definitions

/-- Modulus of continuity $\omega(f, \delta) = \sup\{|f(u) - f(v)| : u, v \in [0, 1],
|u - v| \le \delta\}$ of $f : \mathbb{R} \to \mathbb{R}$ on $[0, 1]$ at scale $\delta \in
\mathbb{R}$. -/
noncomputable def modulusOnIcc (f : ℝ → ℝ) (δ : ℝ) : ℝ :=
  sSup {|f u - f v| | (u ∈ Set.Icc (0 : ℝ) 1) (v ∈ Set.Icc (0 : ℝ) 1) (_ : |u - v| ≤ δ)}

/-- Definitional unfolding of `Polynomial.modulusOnIcc`. -/
lemma modulusOnIcc_def (f : ℝ → ℝ) (δ : ℝ) :
    modulusOnIcc f δ =
      sSup {|f u - f v| | (u ∈ Set.Icc (0 : ℝ) 1) (v ∈ Set.Icc (0 : ℝ) 1) (_ : |u - v| ≤ δ)} :=
  rfl

/-- Sikkema's sharp constant $\kappa_{\mathrm{Sik}} = \frac{4306 + 837\sqrt{6}}{5832}$ for
first-modulus Bernstein polynomial approximation on $[0, 1]$. -/
noncomputable def sikkemaConst : ℝ :=
  (4306 + 837 * Real.sqrt 6) / 5832

/-- Definitional unfolding of `Polynomial.sikkemaConst`. -/
lemma sikkemaConst_def : sikkemaConst = (4306 + 837 * Real.sqrt 6) / 5832 := rfl

/-- The Bernstein step-moment functional
$S_n(x) = \sum_{k=0}^n \lceil \sqrt{n}\,|x - k / n| \rceil\,b_{n, k}(x)$. -/
noncomputable def bernsteinStepSum (n : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ range (n + 1),
    (⌈Real.sqrt n * |x - (k : ℝ) / n|⌉₊ : ℝ) * (bernsteinPolynomial ℝ n k).eval x

/-- Definitional unfolding of `Polynomial.bernsteinStepSum`. -/
lemma bernsteinStepSum_def (n : ℕ) (x : ℝ) :
    bernsteinStepSum n x =
      ∑ k ∈ range (n + 1),
        (⌈Real.sqrt n * |x - (k : ℝ) / n|⌉₊ : ℝ) * (bernsteinPolynomial ℝ n k).eval x :=
  rfl

/-- Numerical lower bound $\frac{6355}{5832} < \kappa_{\mathrm{Sik}}$, in particular
$1 < \kappa_{\mathrm{Sik}}$. -/
theorem rational_lt_sikkemaConst : (6355 / 5832 : ℝ) < sikkemaConst := by
  rw [sikkemaConst_def]
  have hsqrt : (2049 / 837 : ℝ) < Real.sqrt 6 := by
    have hpos : (0 : ℝ) ≤ 2049 / 837 := by norm_num
    rw [← Real.sqrt_sq hpos]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

/-- Strict lower bound $1 < \kappa_{\mathrm{Sik}}$. -/
theorem one_lt_sikkemaConst : 1 < sikkemaConst :=
  lt_trans (by norm_num) rational_lt_sikkemaConst

/-- Sikkema's constant is strictly smaller than Popoviciu's constant $\frac{5}{4}$ (indeed
$\kappa_{\mathrm{Sik}} < 1.09 < 1.25$). -/
theorem sikkemaConst_lt_five_fourths : sikkemaConst < 5 / 4 := by
  rw [sikkemaConst_def]
  have hsqrt : Real.sqrt 6 < 5 / 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5 / 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

private lemma modulusSet_nonempty (f : ℝ → ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    {|f u - f v| | (u ∈ Set.Icc (0 : ℝ) 1) (v ∈ Set.Icc (0 : ℝ) 1) (_ : |u - v| ≤ δ)}.Nonempty :=
  ⟨|f 0 - f 0|, 0, ⟨le_rfl, zero_le_one⟩, 0, ⟨le_rfl, zero_le_one⟩, by simpa using hδ, rfl⟩

private lemma modulusSet_bddAbove {f : ℝ → ℝ}
    (hbdd : BddAbove (Set.image (fun x ↦ |f x|) (Set.Icc 0 1))) (δ : ℝ) :
    BddAbove {|f u - f v| | (u ∈ Set.Icc (0 : ℝ) 1) (v ∈ Set.Icc (0 : ℝ) 1) (_ : |u - v| ≤ δ)} := by
  obtain ⟨M, hM⟩ := hbdd
  refine ⟨2 * M, ?_⟩
  rintro _ ⟨u, hu, v, hv, -, rfl⟩
  have huM : |f u| ≤ M := hM ⟨u, hu, rfl⟩
  have hvM : |f v| ≤ M := hM ⟨v, hv, rfl⟩
  linarith [abs_sub (f u) (f v)]

/-- For $\delta \ge 0$, `modulusOnIcc f δ ≥ 0`. -/
theorem modulusOnIcc_nonneg (f : ℝ → ℝ) {δ : ℝ} (hδ : 0 ≤ δ) : 0 ≤ modulusOnIcc f δ :=
  Real.sSup_nonneg' ⟨|f 0 - f 0|, ⟨0, ⟨le_rfl, zero_le_one⟩, 0, ⟨le_rfl, zero_le_one⟩,
    by simpa using hδ, rfl⟩, by simp⟩

/-- Pointwise modulus bound $|f(u) - f(v)| \le \omega(f, \delta)$ when $f$ is bounded on $[0, 1]$
and $|u - v| \le \delta$. -/
theorem abs_sub_le_modulusOnIcc {f : ℝ → ℝ}
    (hbdd : BddAbove (Set.image (fun x ↦ |f x|) (Set.Icc 0 1))) {δ u v : ℝ}
    (hu : u ∈ Set.Icc (0 : ℝ) 1) (hv : v ∈ Set.Icc (0 : ℝ) 1) (huv : |u - v| ≤ δ) :
    |f u - f v| ≤ modulusOnIcc f δ :=
  le_csSup (modulusSet_bddAbove hbdd δ) ⟨u, hu, v, hv, huv, rfl⟩

/-- Monotonicity of `modulusOnIcc f` in the scale parameter $\delta \ge 0$ for $f$ bounded on
$[0, 1]$. -/
theorem modulusOnIcc_mono {f : ℝ → ℝ}
    (hbdd : BddAbove (Set.image (fun x ↦ |f x|) (Set.Icc 0 1))) {δ₁ δ₂ : ℝ}
    (hδ₁ : 0 ≤ δ₁) (h12 : δ₁ ≤ δ₂) :
    modulusOnIcc f δ₁ ≤ modulusOnIcc f δ₂ :=
  csSup_le_csSup (modulusSet_bddAbove hbdd δ₂) (modulusSet_nonempty f hδ₁) <| by
    rintro _ ⟨u, hu, v, hv, huv, rfl⟩
    exact ⟨u, hu, v, hv, huv.trans h12, rfl⟩

/-- If $f$ is continuous on $[0, 1]$, then $|f|$ is bounded above on $[0, 1]$. -/
lemma bddAbove_abs_image_Icc_of_continuousOn {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 1)) :
    BddAbove (Set.image (fun x ↦ |f x|) (Set.Icc 0 1)) :=
  (isCompact_Icc.image_of_continuousOn (continuous_abs.comp_continuousOn hf)).bddAbove

/-- Subadditivity along equidistant subdivision: for any $f : \mathbb{R} \to \mathbb{R}$, $\delta >
0$, $\omega \in \mathbb{R}$ with $|f(u) - f(v)| \le \omega$ whenever $u, v \in [0, 1]$ satisfy
$|u - v| \le \delta$, we have $|f(u) - f(v)| \le \lceil |u - v| / \delta \rceil\,\omega$ for all
$u, v \in [0, 1]$. -/
theorem abs_sub_le_natCeil_div_mul {f : ℝ → ℝ} {δ ω : ℝ} (hδ : 0 < δ)
    (hmod : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ v ∈ Set.Icc (0 : ℝ) 1, |u - v| ≤ δ → |f u - f v| ≤ ω)
    {u v : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    |f u - f v| ≤ (⌈|u - v| / δ⌉₊ : ℝ) * ω := by
  set m : ℕ := ⌈|u - v| / δ⌉₊
  rcases eq_or_ne m 0 with hm0 | hm
  · have huv0 : |u - v| ≤ 0 := by
      have hle : |u - v| / δ ≤ 0 := Nat.ceil_eq_zero.mp hm0
      rwa [div_le_iff₀ hδ, zero_mul] at hle
    have heq : u = v := sub_eq_zero.mp (abs_nonpos_iff.mp huv0)
    subst heq
    simp [hm0]
  · have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
    have hle_m : |u - v| / δ ≤ m := Nat.le_ceil _
    let t : ℕ → ℝ := fun j ↦ u + ((j : ℝ) / m) * (v - u)
    have ht_mem : ∀ j ≤ m, t j ∈ Set.Icc (0 : ℝ) 1 := fun j hj ↦ by
      let α : ℝ := (j : ℝ) / m
      have hα0 : 0 ≤ α := div_nonneg (Nat.cast_nonneg j) hm_pos.le
      have hα1 : α ≤ 1 := (div_le_one hm_pos).mpr (by exact_mod_cast hj)
      have hconv : t j = (1 - α) * u + α * v := by dsimp [t, α]; ring
      rw [hconv]
      exact ⟨by nlinarith [hu.1, hv.1], by nlinarith [hu.2, hv.2]⟩
    have hstep : ∀ j, |t (j + 1) - t j| ≤ δ := fun j ↦ by
      have hdiff : t (j + 1) - t j = (v - u) / m := by
        dsimp [t]; push_cast; field_simp [hm_pos.ne']; ring
      rw [hdiff, abs_div, abs_of_pos hm_pos, abs_sub_comm, div_le_iff₀ hm_pos]
      rwa [div_le_iff₀ hδ, mul_comm] at hle_m
    have htel : ∑ j ∈ range m, (f (t (j + 1)) - f (t j)) = f v - f u := by
      rw [Finset.sum_range_sub (fun j ↦ f (t j)) m]
      have ht0 : t 0 = u := by simp [t]
      have htm : t m = v := by dsimp [t]; rw [div_self hm_pos.ne', one_mul, add_sub_cancel]
      rw [ht0, htm]
    rw [abs_sub_comm, ← htel]
    calc |∑ j ∈ range m, (f (t (j + 1)) - f (t j))|
        ≤ ∑ j ∈ range m, |f (t (j + 1)) - f (t j)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ range m, ω := Finset.sum_le_sum fun j hj ↦ by
          have hj' : j < m := Finset.mem_range.mp hj
          exact hmod (t (j + 1)) (ht_mem (j + 1) hj') (t j) (ht_mem j hj'.le) (hstep j)
      _ = (m : ℝ) * ω := by simp [Finset.sum_const, nsmul_eq_mul]

/-- Reflection symmetry $S_n(1 - x) = S_n(x)$ for $n \ne 0$ and all $x \in \mathbb{R}$. -/
theorem bernsteinStepSum_one_sub {n : ℕ} (hn : n ≠ 0) (x : ℝ) :
    bernsteinStepSum n (1 - x) = bernsteinStepSum n x := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  rw [bernsteinStepSum_def, bernsteinStepSum_def, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [Nat.add_sub_cancel_right]
  have hb : (bernsteinPolynomial ℝ n (n - k)).eval (1 - x) =
      (bernsteinPolynomial ℝ n k).eval x := by
    simpa [eval_comp] using (congrArg (eval x) (bernsteinPolynomial.flip' ℝ n k hkn)).symm
  have hd : |(1 - x) - ((n - k : ℕ) : ℝ) / n| = |x - (k : ℝ) / n| := by
    rw [Nat.cast_sub hkn]
    have h1 : (1 - x) - ((n : ℝ) - k) / n = -(x - (k : ℝ) / n) := by field_simp [hn_ne]; ring
    rw [h1, abs_neg]
  rw [hb, hd]

end Definitions

section LayerCakeAndFourthMoment

private lemma eval_bernsteinPolynomial_nonneg {n k : ℕ} {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ (bernsteinPolynomial ℝ n k).eval x :=
  bernstein_nonneg (n := n) (ν := k) (x := ⟨x, hx⟩)

private lemma sum_eval_bernsteinPolynomial_range (n : ℕ) (x : ℝ) :
    ∑ k ∈ range (n + 1), (bernsteinPolynomial ℝ n k).eval x = 1 := by
  rw [← eval_finsetSum, bernsteinPolynomial.sum, eval_one]

/-- Tail-probability functional $T_{n, m}(x) = \sum_{k : \sqrt{n}|x - k/n| > m} b_{n, k}(x)$. -/
noncomputable def bernsteinTailSum (n m : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ (range (n + 1)).filter (fun (k : ℕ) ↦ (m : ℝ) < Real.sqrt n * |x - (k : ℝ) / n|),
    (bernsteinPolynomial ℝ n k).eval x

/-- Definitional unfolding of `Polynomial.bernsteinTailSum`. -/
lemma bernsteinTailSum_def (n m : ℕ) (x : ℝ) :
    bernsteinTailSum n m x =
      ∑ k ∈ (range (n + 1)).filter (fun (k : ℕ) ↦ (m : ℝ) < Real.sqrt n * |x - (k : ℝ) / n|),
        (bernsteinPolynomial ℝ n k).eval x :=
  rfl

private lemma natCeil_le_one_add_card_filter {y : ℝ} {n : ℕ} (hy_le : y ≤ n) :
    (⌈y⌉₊ : ℝ) ≤ 1 + ∑ m ∈ Ico 1 n, if (m : ℝ) < y then (1 : ℝ) else 0 := by
  rcases le_or_gt y 0 with hy0 | hy_pos
  · rw [Nat.ceil_eq_zero.mpr hy0, Nat.cast_zero]
    have hsum : (0 : ℝ) ≤ ∑ m ∈ Ico 1 n, if (m : ℝ) < y then (1 : ℝ) else 0 :=
      Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num
    linarith
  · set c : ℕ := ⌈y⌉₊
    have hc_ge1 : 1 ≤ c := Nat.succ_le_of_lt (Nat.ceil_pos.mpr hy_pos)
    have hc_le_n : c ≤ n := Nat.ceil_le.mpr hy_le
    have hsub : Ico 1 c ⊆ Ico 1 n := Ico_subset_Ico_right hc_le_n
    have h1 : ∀ m ∈ Ico 1 c, (m : ℝ) < y := fun m hm ↦
      Nat.lt_ceil.mp (Finset.mem_Ico.mp hm).2
    have hlow : ((c - 1 : ℕ) : ℝ) ≤ ∑ m ∈ Ico 1 n, if (m : ℝ) < y then (1 : ℝ) else 0 := by
      calc ((c - 1 : ℕ) : ℝ)
          = ∑ m ∈ Ico 1 c, (1 : ℝ) := by simp
        _ = ∑ m ∈ Ico 1 c, if (m : ℝ) < y then (1 : ℝ) else 0 :=
            Finset.sum_congr rfl fun m hm ↦ by simp [h1 m hm]
        _ ≤ ∑ m ∈ Ico 1 n, if (m : ℝ) < y then (1 : ℝ) else 0 :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by split_ifs <;> norm_num
    rw [Nat.cast_sub hc_ge1, Nat.cast_one] at hlow
    linarith

/-- Layer-cake upper bound $S_n(x) \le 1 + \sum_{m=1}^{n-1} T_{n, m}(x)$ for $n \ge 1$ and
$x \in [0, 1]$. -/
theorem bernsteinStepSum_le_one_add_sum_tail {n : ℕ} (hn : 1 ≤ n) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    bernsteinStepSum n x ≤ 1 + ∑ m ∈ Ico 1 n, bernsteinTailSum n m x := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hle_n : ∀ k ∈ range (n + 1), Real.sqrt n * |x - (k : ℝ) / n| ≤ n := fun k hk ↦ by
    have hk_le : (k : ℝ) / n ≤ 1 :=
      (div_le_one hn_pos).mpr (by exact_mod_cast Nat.lt_succ_iff.mp (mem_range.mp hk))
    have hk_nn : 0 ≤ (k : ℝ) / n := div_nonneg (Nat.cast_nonneg k) hn_pos.le
    have habs : |x - (k : ℝ) / n| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith [hx.1, hx.2]
    have hsq_le : Real.sqrt n ≤ n := by
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      nlinarith [Real.sq_sqrt hn_pos.le, Real.sqrt_nonneg n]
    calc Real.sqrt n * |x - (k : ℝ) / n| ≤ Real.sqrt n * 1 :=
          mul_le_mul_of_nonneg_left habs (Real.sqrt_nonneg n)
      _ ≤ n := by linarith
  calc bernsteinStepSum n x
      ≤ ∑ k ∈ range (n + 1),
          (1 + ∑ m ∈ Ico 1 n,
            if (m : ℝ) < Real.sqrt n * |x - (k : ℝ) / n| then (1 : ℝ) else 0) *
            (bernsteinPolynomial ℝ n k).eval x := by
        rw [bernsteinStepSum_def]
        exact Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_right
          (natCeil_le_one_add_card_filter (hle_n k hk)) (eval_bernsteinPolynomial_nonneg hx)
    _ = 1 + ∑ m ∈ Ico 1 n, bernsteinTailSum n m x := by
        simp_rw [add_mul, Finset.sum_add_distrib, one_mul, sum_eval_bernsteinPolynomial_range,
          Finset.sum_mul]
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [bernsteinTailSum, Finset.sum_filter]
        exact Finset.sum_congr rfl fun k _ ↦ by
          by_cases h : (m : ℝ) < Real.sqrt n * |x - (k : ℝ) / n| <;> simp [h]

/-- Falling-factorial moment identity: for every $r, n \in \mathbb{N}$,
$\sum_{k=0}^n \binom{k}{r} b_{n, k}(X) = \binom{n}{r} X^r$ in $\mathbb{R}[X]$. -/
theorem sum_choose_mul_bernsteinPolynomial (n r : ℕ) :
    ∑ k ∈ range (n + 1), (k.choose r : ℝ[X]) * bernsteinPolynomial ℝ n k =
      (n.choose r : ℝ[X]) * X ^ r := by
  by_cases hrn : r ≤ n
  · symm
    calc (n.choose r : ℝ[X]) * X ^ r
        = (n.choose r : ℝ[X]) * X ^ r * (X + (1 - X)) ^ (n - r) := by
          rw [add_sub_cancel, one_pow, mul_one]
      _ = ∑ j ∈ range (n - r + 1),
            (n.choose r : ℝ[X]) * ((n - r).choose j : ℝ[X]) *
              X ^ (r + j) * (1 - X) ^ (n - r - j) := by
          rw [add_pow, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [pow_add]; ring
      _ = ∑ k ∈ Icc r n, (k.choose r : ℝ[X]) * bernsteinPolynomial ℝ n k := by
          refine Finset.sum_bij (fun j _ ↦ r + j)
            (fun j hj ↦ Finset.mem_Icc.mpr ⟨Nat.le_add_right _ _,
              by have := Finset.mem_range.mp hj; omega⟩)
            (fun j₁ _ j₂ _ h ↦ Nat.add_left_cancel h)
            (fun k hk ↦ ⟨k - r, Finset.mem_range.mpr
              (by have := Finset.mem_Icc.mp hk; omega),
              Nat.add_sub_of_le (Finset.mem_Icc.mp hk).1⟩) fun j hj ↦ ?_
          have hj_le : j ≤ n - r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          have hcomb : n.choose r * (n - r).choose j = (r + j).choose r * n.choose (r + j) := by
            rw [mul_comm ((r + j).choose r), Nat.choose_mul (Nat.le_add_right r j),
              Nat.add_sub_cancel_left]
          have hcast : (n.choose r : ℝ[X]) * ((n - r).choose j : ℝ[X]) =
              ((r + j).choose r : ℝ[X]) * (n.choose (r + j) : ℝ[X]) := by
            exact_mod_cast hcomb
          rw [bernsteinPolynomial, show n - (r + j) = n - r - j by omega, hcast]
          ring
      _ = ∑ k ∈ range (n + 1), (k.choose r : ℝ[X]) * bernsteinPolynomial ℝ n k := by
          refine Finset.sum_subset (fun k hk ↦ Finset.mem_range.mpr
            (Nat.lt_succ_of_le (Finset.mem_Icc.mp hk).2)) fun k hk hnot ↦ ?_
          have hlt : k < r := by
            simp only [Finset.mem_range, Finset.mem_Icc, not_and, not_le] at hk hnot; omega
          simp [Nat.choose_eq_zero_of_lt hlt]
  · have hgt : n < r := Nat.lt_of_not_ge hrn
    rw [Nat.choose_eq_zero_of_lt hgt, Nat.cast_zero, zero_mul]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hkr : k < r := lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) hgt
    simp [Nat.choose_eq_zero_of_lt hkr]

private lemma choose_four_cast (m : ℕ) :
    (24 : ℝ[X]) * (m.choose 4 : ℝ[X]) =
      (m : ℝ[X]) * ((m : ℝ[X]) - 1) * ((m : ℝ[X]) - 2) * ((m : ℝ[X]) - 3) := by
  have hdesc := Nat.descFactorial_eq_factorial_mul_choose m 4
  have hfac : Nat.factorial 4 = 24 := by decide
  rw [hfac] at hdesc
  have hcast : ((m.descFactorial 4 : ℕ) : ℝ[X]) = (24 : ℝ[X]) * (m.choose 4 : ℝ[X]) := by
    exact_mod_cast hdesc
  rw [← hcast]
  rcases m with _ | _ | _ | k
  · simp [Nat.descFactorial]
  · simp [Nat.descFactorial]
  · simp [Nat.descFactorial]
  · simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.add_sub_cancel]
    push_cast
    ring

private lemma choose_three_cast (m : ℕ) :
    (6 : ℝ[X]) * (m.choose 3 : ℝ[X]) = (m : ℝ[X]) * ((m : ℝ[X]) - 1) * ((m : ℝ[X]) - 2) := by
  have hdesc := Nat.descFactorial_eq_factorial_mul_choose m 3
  have hfac : Nat.factorial 3 = 6 := by decide
  rw [hfac] at hdesc
  have hcast : ((m.descFactorial 3 : ℕ) : ℝ[X]) = (6 : ℝ[X]) * (m.choose 3 : ℝ[X]) := by
    exact_mod_cast hdesc
  rw [← hcast]
  rcases m with _ | _ | k
  · simp [Nat.descFactorial]
  · simp [Nat.descFactorial]
  · simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.add_sub_cancel]
    push_cast
    ring

private lemma choose_two_cast (m : ℕ) :
    (2 : ℝ[X]) * (m.choose 2 : ℝ[X]) = (m : ℝ[X]) * ((m : ℝ[X]) - 1) := by
  have hdesc := Nat.descFactorial_eq_factorial_mul_choose m 2
  have hfac : Nat.factorial 2 = 2 := by decide
  rw [hfac] at hdesc
  have hcast : ((m.descFactorial 2 : ℕ) : ℝ[X]) = (2 : ℝ[X]) * (m.choose 2 : ℝ[X]) := by
    exact_mod_cast hdesc
  rw [← hcast]
  rcases m with _ | k
  · simp [Nat.descFactorial]
  · simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.add_sub_cancel]
    push_cast
    ring

/-- Exact fourth central moment identity for Bernstein basis polynomials:
$\sum_{k=0}^n (n X - k)^4 b_{n, k}(X) = 3 n^2 X^2 (1 - X)^2 + n X (1 - X) (1 - 6 X (1 - X))$. -/
theorem bernsteinPolynomial_fourth_central_moment (n : ℕ) :
    ∑ k ∈ range (n + 1), ((n : ℝ[X]) * X - (k : ℝ[X])) ^ 4 * bernsteinPolynomial ℝ n k =
      3 * (n : ℝ[X]) ^ 2 * X ^ 2 * (1 - X) ^ 2 +
        (n : ℝ[X]) * X * (1 - X) * (1 - 6 * X * (1 - X)) := by
  have hs0 := bernsteinPolynomial.sum ℝ n
  have hs1 := sum_choose_mul_bernsteinPolynomial n 1
  have hs2 := sum_choose_mul_bernsteinPolynomial n 2
  have hs3 := sum_choose_mul_bernsteinPolynomial n 3
  have hs4 := sum_choose_mul_bernsteinPolynomial n 4
  let c3 : ℝ[X] := 36 - 24 * (n : ℝ[X]) * X
  let c2 : ℝ[X] := 14 - 24 * (n : ℝ[X]) * X + 12 * (n : ℝ[X]) ^ 2 * X ^ 2
  let c1 : ℝ[X] := 1 - 4 * (n : ℝ[X]) * X + 6 * (n : ℝ[X]) ^ 2 * X ^ 2 -
    4 * (n : ℝ[X]) ^ 3 * X ^ 3
  let c0 : ℝ[X] := (n : ℝ[X]) ^ 4 * X ^ 4
  have hterm : ∀ k : ℕ, ((n : ℝ[X]) * X - (k : ℝ[X])) ^ 4 =
      24 * (k.choose 4 : ℝ[X]) + c3 * (k.choose 3 : ℝ[X]) + c2 * (k.choose 2 : ℝ[X]) +
        c1 * (k.choose 1 : ℝ[X]) + c0 := fun k ↦ by
    dsimp [c3, c2, c1, c0]
    have hc4 := choose_four_cast k
    have hc3 := choose_three_cast k
    have hc2 := choose_two_cast k
    have hc1 : (k.choose 1 : ℝ[X]) = (k : ℝ[X]) := by simp
    rw [hc1, show (36 - 24 * (n : ℝ[X]) * X) * (k.choose 3 : ℝ[X]) =
        (6 - 4 * (n : ℝ[X]) * X) * ((6 : ℝ[X]) * (k.choose 3 : ℝ[X])) by ring,
      show (14 - 24 * (n : ℝ[X]) * X + 12 * (n : ℝ[X]) ^ 2 * X ^ 2) * (k.choose 2 : ℝ[X]) =
        (7 - 12 * (n : ℝ[X]) * X + 6 * (n : ℝ[X]) ^ 2 * X ^ 2) *
          ((2 : ℝ[X]) * (k.choose 2 : ℝ[X])) by ring,
      hc4, hc3, hc2]
    ring
  simp_rw [hterm, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, hs4, hs3, hs2,
    hs1, hs0]
  dsimp [c3, c2, c1, c0]
  have hn4 := choose_four_cast n
  have hn3 := choose_three_cast n
  have hn2 := choose_two_cast n
  have hn1 : (n.choose 1 : ℝ[X]) = (n : ℝ[X]) := by simp
  rw [hn1]
  linear_combination (X ^ 4) * hn4 + ((6 - 4 * (n : ℝ[X]) * X) * X ^ 3) * hn3 +
    ((7 - 12 * (n : ℝ[X]) * X + 6 * (n : ℝ[X]) ^ 2 * X ^ 2) * X ^ 2) * hn2

/-- Evaluated normalized fourth central moment identity: for $n \ge 1$ and $x \in \mathbb{R}$,
$\sum_{k=0}^n (\sqrt{n}(x - k / n))^4 b_{n, k}(x) = 3 x^2(1 - x)^2 + \frac{x(1 - x)(1 - 6 x(1 -
x))}{n}$. -/
theorem sum_fourth_central_bernsteinPolynomial {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    ∑ k ∈ range (n + 1),
        (Real.sqrt n * (x - (k : ℝ) / n)) ^ 4 * (bernsteinPolynomial ℝ n k).eval x =
      3 * (x * (1 - x)) ^ 2 + x * (1 - x) * (1 - 6 * x * (1 - x)) / n := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have heval := congrArg (eval x) (bernsteinPolynomial_fourth_central_moment n)
  simp only [eval_finsetSum, eval_mul, eval_pow, eval_sub, eval_add, eval_natCast, eval_X,
    eval_one, eval_ofNat] at heval
  have hterm : ∀ k : ℕ, (Real.sqrt n * (x - (k : ℝ) / n)) ^ 4 =
      ((n : ℝ) * x - k) ^ 4 / (n : ℝ) ^ 2 := fun k ↦ by
    have hsq : (Real.sqrt n) ^ 4 = (n : ℝ) ^ 2 := by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt hn_pos.le]
    rw [mul_pow, hsq]
    field_simp [hn_pos.ne']
  simp_rw [hterm, div_mul_eq_mul_div, div_eq_mul_inv, ← Finset.sum_mul, heval]
  field_simp [hn_pos.ne']

/-- First tail bound via the fourth central moment: for $n \ge 1$ and $x \in [0, 1]$ with
$x(1 - x) \le 1 / 6$, $T_{n, 1}(x) \le \frac{1}{12}$. -/
theorem bernsteinTailSum_one_le_one_twelfth {n : ℕ} (hn : 1 ≤ n) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hprod : x * (1 - x) ≤ 1 / 6) :
    bernsteinTailSum n 1 x ≤ 1 / 12 := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set v : ℝ := x * (1 - x)
  have hv0 : 0 ≤ v := mul_nonneg hx.1 (sub_nonneg.mpr hx.2)
  have h16 : 0 ≤ 1 - 6 * v := by linarith
  let F1 := (range (n + 1)).filter (fun (k : ℕ) ↦ (1 : ℝ) < Real.sqrt n * |x - (k : ℝ) / n|)
  rw [bernsteinTailSum, Nat.cast_one]
  calc ∑ k ∈ F1, (bernsteinPolynomial ℝ n k).eval x
      ≤ ∑ k ∈ F1, (Real.sqrt n * (x - (k : ℝ) / n)) ^ 4 * (bernsteinPolynomial ℝ n k).eval x := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        have hgt : (1 : ℝ) < Real.sqrt n * |x - (k : ℝ) / n| := (Finset.mem_filter.mp hk).2
        have hp4 : (1 : ℝ) ≤ (Real.sqrt n * (x - (k : ℝ) / n)) ^ 4 := by
          have habs_eq : (Real.sqrt n * |x - (k : ℝ) / n|) ^ 4 =
              (Real.sqrt n * (x - (k : ℝ) / n)) ^ 4 := by
            rw [mul_pow, mul_pow, show (4 : ℕ) = 2 * 2 by rfl, pow_mul (|_|), sq_abs, ← pow_mul]
          rw [← habs_eq]
          exact one_le_pow₀ hgt.le
        simpa using mul_le_mul_of_nonneg_right hp4 (eval_bernsteinPolynomial_nonneg hx)
    _ ≤ ∑ k ∈ range (n + 1),
          (Real.sqrt n * (x - (k : ℝ) / n)) ^ 4 * (bernsteinPolynomial ℝ n k).eval x :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun k _ _ ↦
          mul_nonneg (by positivity) (eval_bernsteinPolynomial_nonneg hx)
    _ = 3 * v ^ 2 + v * (1 - 6 * v) / n := by
        rw [sum_fourth_central_bernsteinPolynomial hn x]; dsimp [v]; ring
    _ ≤ 3 * v ^ 2 + v * (1 - 6 * v) := by
        have hdiv : v * (1 - 6 * v) / n ≤ v * (1 - 6 * v) :=
          div_le_self (mul_nonneg hv0 h16) hn1
        linarith
    _ ≤ 1 / 12 := by nlinarith [sq_nonneg (v - 1 / 6)]

/-- Single-trial Hoeffding MGF lemma: for $x \in [0, 1]$ and $t \in \mathbb{R}$,
$(1 - x) e^{-t x} + x e^{t(1 - x)} \le e^{t^2 / 8}$. -/
theorem bernoulli_mgf_le_exp_sq_div_eight {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (t : ℝ) :
    (1 - x) * Real.exp (-t * x) + x * Real.exp (t * (1 - x)) ≤ Real.exp (t ^ 2 / 8) := by
  by_cases ht0 : t = 0
  · subst ht0; simp
  · have h1x : 0 ≤ 1 - x := sub_nonneg.mpr hx1
    let g : ℝ → ℝ := fun u ↦ (1 - x) + x * Real.exp u
    have hg_pos : ∀ u, 0 < g u := fun u ↦ by
      rcases hx0.eq_or_lt with rfl | hxp
      · simp [g]
      · exact add_pos_of_nonneg_of_pos h1x (mul_pos hxp (Real.exp_pos u))
    let φ : ℝ → ℝ := fun u ↦ Real.log (g u) - x * u - u ^ 2 / 8
    let φ' : ℝ → ℝ := fun u ↦ x * Real.exp u / g u - x - u / 4
    let φ'' : ℝ → ℝ := fun u ↦ (x * Real.exp u) * (1 - x) / (g u) ^ 2 - 1 / 4
    have hφ_deriv : ∀ u, HasDerivAt φ (φ' u) u := fun u ↦ by
      have hd_g : HasDerivAt g (x * Real.exp u) u :=
        ((hasDerivAt_exp u).const_mul x).const_add (1 - x)
      have hd_log : HasDerivAt (fun s ↦ Real.log (g s)) (x * Real.exp u / g u) u :=
        hd_g.log (hg_pos u).ne'
      have hd_lin : HasDerivAt (fun s ↦ x * s) x u := by
        simpa using (hasDerivAt_id u).const_mul x
      have hd_sq : HasDerivAt (fun s ↦ s ^ 2 / 8) (u / 4) u := by
        refine ((hasDerivAt_pow 2 u).div_const 8).congr_deriv ?_; ring
      exact (hd_log.sub hd_lin).sub hd_sq
    have hφ'_deriv : ∀ u, HasDerivAt φ' (φ'' u) u := fun u ↦ by
      have hd_num : HasDerivAt (fun s ↦ x * Real.exp s) (x * Real.exp u) u :=
        (hasDerivAt_exp u).const_mul x
      have hd_g : HasDerivAt g (x * Real.exp u) u := hd_num.const_add (1 - x)
      have hd_quot : HasDerivAt (fun s ↦ x * Real.exp s / g s)
          ((x * Real.exp u) * (1 - x) / (g u) ^ 2) u := by
        refine (hd_num.div hd_g (hg_pos u).ne').congr_deriv ?_
        dsimp [g]; ring
      have hd_lin : HasDerivAt (fun s ↦ s / 4) (1 / 4) u := by
        simpa using (hasDerivAt_id u).div_const 4
      exact (hd_quot.sub_const x).sub hd_lin
    have hφ''_np : ∀ u, φ'' u ≤ 0 := fun u ↦ by
      dsimp [φ'', g]
      have hgm : 4 * ((x * Real.exp u) * (1 - x)) ≤ ((1 - x) + x * Real.exp u) ^ 2 := by
        nlinarith [sq_nonneg ((1 - x) - x * Real.exp u)]
      have hdiv : (x * Real.exp u) * (1 - x) / ((1 - x) + x * Real.exp u) ^ 2 ≤ 1 / 4 := by
        rw [div_le_iff₀ (pow_pos (hg_pos u) 2)]; linarith
      linarith
    have hφ'_anti : Antitone φ' :=
      antitone_of_deriv_nonpos (fun u ↦ (hφ'_deriv u).differentiableAt)
        (fun u ↦ by rw [(hφ'_deriv u).deriv]; exact hφ''_np u)
    have hφ'0 : φ' 0 = 0 := by simp [φ', g]
    have hφ0 : φ 0 = 0 := by simp [φ, g]
    have hφt_np : φ t ≤ 0 := by
      rcases le_total 0 t with ht_nn | ht_np
      · have hanti : AntitoneOn φ (Set.Icc 0 t) :=
          antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 t)
            (fun u _ ↦ (hφ_deriv u).continuousAt.continuousWithinAt)
            (fun u _ ↦ (hφ_deriv u).hasDerivWithinAt)
            (fun u hu ↦ by
              rw [interior_Icc] at hu
              exact hφ'0 ▸ hφ'_anti hu.1.le)
        simpa [hφ0] using hanti ⟨le_rfl, ht_nn⟩ ⟨ht_nn, le_rfl⟩ ht_nn
      · have hmono : MonotoneOn φ (Set.Icc t 0) :=
          monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc t 0)
            (fun u _ ↦ (hφ_deriv u).continuousAt.continuousWithinAt)
            (fun u _ ↦ (hφ_deriv u).hasDerivWithinAt)
            (fun u hu ↦ by
              rw [interior_Icc] at hu
              exact hφ'0 ▸ hφ'_anti hu.2.le)
        simpa [hφ0] using hmono ⟨le_rfl, ht_np⟩ ⟨ht_np, le_rfl⟩ ht_np
    have hlog_le : Real.log (g t) - x * t ≤ t ^ 2 / 8 := by dsimp [φ] at hφt_np; linarith
    have hexp := Real.exp_le_exp.mpr hlog_le
    rw [Real.exp_sub, Real.exp_log (hg_pos t), div_eq_mul_inv, ← Real.exp_neg] at hexp
    have hlhs : g t * Real.exp (-(x * t)) =
        (1 - x) * Real.exp (-t * x) + x * Real.exp (t * (1 - x)) := by
      dsimp [g]
      rw [add_mul, mul_assoc, ← Real.exp_add]
      have h1 : -(x * t) = -t * x := by ring
      have h2 : t + -t * x = t * (1 - x) := by ring
      rw [h1, h2]
    rwa [hlhs] at hexp

/-- Binomial Hoeffding tail inequality directly for Bernstein weights: for $n \ge 1$, $x \in
[0, 1]$, and $m \in \mathbb{N}$, $T_{n, m}(x) \le 2 e^{-2 m^2}$. -/
theorem bernsteinTailSum_le_two_mul_exp {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (m : ℕ) :
    bernsteinTailSum n m x ≤ 2 * Real.exp (-2 * (m : ℝ) ^ 2) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hmgf : ∀ s : ℝ, ∑ k ∈ range (n + 1),
      Real.exp (s * ((k : ℝ) - n * x)) * (bernsteinPolynomial ℝ n k).eval x =
        ((1 - x) * Real.exp (-s * x) + x * Real.exp (s * (1 - x))) ^ n := fun s ↦ by
    have hpow := add_pow (x * Real.exp (s * (1 - x))) ((1 - x) * Real.exp (-s * x)) n
    rw [add_comm ((1 - x) * _) _]
    rw [hpow]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    simp only [bernsteinPolynomial, eval_mul, eval_natCast, eval_pow, eval_sub, eval_one, eval_X]
    rw [mul_pow, mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
    have hexp_eq : Real.exp (↑k * (s * (1 - x))) * Real.exp (↑(n - k) * (-s * x)) =
        Real.exp (s * ((k : ℝ) - n * x)) := by
      rw [← Real.exp_add, Nat.cast_sub hkn]; congr 1; ring
    calc Real.exp (s * ((k : ℝ) - n * x)) * ((n.choose k : ℝ) * x ^ k * (1 - x) ^ (n - k))
        = (n.choose k : ℝ) * x ^ k * (1 - x) ^ (n - k) *
            (Real.exp (↑k * (s * (1 - x))) * Real.exp (↑(n - k) * (-s * x))) := by
          rw [hexp_eq]; ring
      _ = x ^ k * Real.exp (↑k * (s * (1 - x))) *
            ((1 - x) ^ (n - k) * Real.exp (↑(n - k) * (-s * x))) * (n.choose k : ℝ) := by ring
  let s : ℝ := 4 * (m : ℝ) / Real.sqrt n
  have hone_side : ∀ sgn : ℝ, sgn ^ 2 = 1 →
      ∑ k ∈ (range (n + 1)).filter
          (fun (k : ℕ) ↦ (m : ℝ) < Real.sqrt n * (sgn * ((k : ℝ) / n - x))),
        (bernsteinPolynomial ℝ n k).eval x ≤ Real.exp (-2 * (m : ℝ) ^ 2) := fun sgn hsgn ↦ by
    let F := (range (n + 1)).filter
      (fun (k : ℕ) ↦ (m : ℝ) < Real.sqrt n * (sgn * ((k : ℝ) / n - x)))
    have h1 : ∀ k ∈ F,
        (bernsteinPolynomial ℝ n k).eval x ≤
          Real.exp (-4 * (m : ℝ) ^ 2) *
            (Real.exp ((sgn * s) * ((k : ℝ) - n * x)) *
              (bernsteinPolynomial ℝ n k).eval x) := fun k hk ↦ by
      have hgt : (m : ℝ) < Real.sqrt n * (sgn * ((k : ℝ) / n - x)) := (Finset.mem_filter.mp hk).2
      have hsub : (k : ℝ) - n * x = n * ((k : ℝ) / n - x) := by field_simp [hn_pos.ne']
      have harg : 4 * (m : ℝ) ^ 2 ≤ (sgn * s) * ((k : ℝ) - n * x) := by
        have hsn_eq : (n : ℝ) / Real.sqrt n = Real.sqrt n := by
          rw [div_eq_iff hsn_pos.ne', Real.mul_self_sqrt hn_pos.le]
        have halg : (sgn * s) * ((k : ℝ) - n * x) =
            4 * (m : ℝ) * (Real.sqrt n * (sgn * ((k : ℝ) / n - x))) := by
          dsimp [s]; rw [hsub]
          calc sgn * (4 * (m : ℝ) / Real.sqrt n) * ((n : ℝ) * ((k : ℝ) / n - x))
              = 4 * (m : ℝ) * (((n : ℝ) / Real.sqrt n) * (sgn * ((k : ℝ) / n - x))) := by ring
            _ = 4 * (m : ℝ) * (Real.sqrt n * (sgn * ((k : ℝ) / n - x))) := by rw [hsn_eq]
        rw [halg]
        nlinarith [Nat.cast_nonneg (α := ℝ) m]
      have hexp1 : 1 ≤ Real.exp (-4 * (m : ℝ) ^ 2 + (sgn * s) * ((k : ℝ) - n * x)) :=
        Real.one_le_exp (by linarith)
      rw [Real.exp_add] at hexp1
      simpa [mul_assoc] using mul_le_mul_of_nonneg_right hexp1 (eval_bernsteinPolynomial_nonneg hx)
    calc ∑ k ∈ F, (bernsteinPolynomial ℝ n k).eval x
        ≤ ∑ k ∈ F, Real.exp (-4 * (m : ℝ) ^ 2) *
            (Real.exp ((sgn * s) * ((k : ℝ) - n * x)) *
              (bernsteinPolynomial ℝ n k).eval x) := Finset.sum_le_sum h1
      _ = Real.exp (-4 * (m : ℝ) ^ 2) *
            ∑ k ∈ F, Real.exp ((sgn * s) * ((k : ℝ) - n * x)) *
              (bernsteinPolynomial ℝ n k).eval x := (Finset.mul_sum ..).symm
      _ ≤ Real.exp (-4 * (m : ℝ) ^ 2) *
            ∑ k ∈ range (n + 1),
              Real.exp ((sgn * s) * ((k : ℝ) - n * x)) *
                (bernsteinPolynomial ℝ n k).eval x :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun k _ _ ↦
              mul_nonneg (Real.exp_pos _).le (eval_bernsteinPolynomial_nonneg hx))
            (Real.exp_pos _).le
      _ = Real.exp (-4 * (m : ℝ) ^ 2) *
            ((1 - x) * Real.exp (-(sgn * s) * x) + x * Real.exp ((sgn * s) * (1 - x))) ^ n := by
          rw [hmgf]
      _ ≤ Real.exp (-4 * (m : ℝ) ^ 2) * (Real.exp ((sgn * s) ^ 2 / 8)) ^ n := by
          gcongr
          · exact add_nonneg (mul_nonneg (sub_nonneg.mpr hx.2) (Real.exp_pos _).le)
              (mul_nonneg hx.1 (Real.exp_pos _).le)
          · exact bernoulli_mgf_le_exp_sq_div_eight hx.1 hx.2 (sgn * s)
      _ = Real.exp (-2 * (m : ℝ) ^ 2) := by
          rw [← Real.exp_nat_mul, ← Real.exp_add]
          congr 1
          dsimp [s]
          rw [mul_pow, hsgn, one_mul, div_pow, Real.sq_sqrt hn_pos.le]
          field_simp [hn_pos.ne']
          ring
  let Fpos := (range (n + 1)).filter
    (fun (k : ℕ) ↦ (m : ℝ) < Real.sqrt n * (1 * ((k : ℝ) / n - x)))
  let Fneg := (range (n + 1)).filter
    (fun (k : ℕ) ↦ (m : ℝ) < Real.sqrt n * ((-1) * ((k : ℝ) / n - x)))
  have hsub : (range (n + 1)).filter (fun (k : ℕ) ↦ (m : ℝ) < Real.sqrt n * |x - (k : ℝ) / n|) ⊆
      Fpos ∪ Fneg := fun k hk ↦ by
    rcases Finset.mem_filter.mp hk with ⟨hkr, hgt⟩
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    rcases le_or_gt x ((k : ℝ) / n) with hle | hlt
    · left
      refine ⟨hkr, ?_⟩
      rwa [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle), ← one_mul ((k : ℝ) / n - x)] at hgt
    · right
      refine ⟨hkr, ?_⟩
      rwa [abs_of_pos (sub_pos.mpr hlt), show x - (k : ℝ) / n = (-1) * ((k : ℝ) / n - x) by ring]
        at hgt
  have hunion : ∑ k ∈ Fpos ∪ Fneg, (bernsteinPolynomial ℝ n k).eval x ≤
      (∑ k ∈ Fpos, (bernsteinPolynomial ℝ n k).eval x) +
        ∑ k ∈ Fneg, (bernsteinPolynomial ℝ n k).eval x := by
    rw [← Finset.sum_union_inter]
    have hinter : 0 ≤ ∑ k ∈ Fpos ∩ Fneg, (bernsteinPolynomial ℝ n k).eval x :=
      Finset.sum_nonneg fun _ _ ↦ eval_bernsteinPolynomial_nonneg hx
    linarith
  calc bernsteinTailSum n m x
      ≤ ∑ k ∈ Fpos ∪ Fneg, (bernsteinPolynomial ℝ n k).eval x :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ eval_bernsteinPolynomial_nonneg hx
    _ ≤ (∑ k ∈ Fpos, (bernsteinPolynomial ℝ n k).eval x) +
          ∑ k ∈ Fneg, (bernsteinPolynomial ℝ n k).eval x := hunion
    _ ≤ Real.exp (-2 * (m : ℝ) ^ 2) + Real.exp (-2 * (m : ℝ) ^ 2) :=
        add_le_add (hone_side 1 (by norm_num)) (hone_side (-1) (by norm_num))
    _ = 2 * Real.exp (-2 * (m : ℝ) ^ 2) := by ring

/-- Sum of higher Hoeffding tails: for $n \ge 1$ and $x \in [0, 1]$,
$\sum_{m=2}^{n-1} T_{n, m}(x) \le \frac{1}{1000}$. -/
theorem sum_Ico_two_bernsteinTailSum_le {n : ℕ} (hn : 1 ≤ n) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ∑ m ∈ Ico 2 n, bernsteinTailSum n m x ≤ 1 / 1000 := by
  have hexp8 : (2004 : ℝ) < Real.exp 8 := by
    have h2 : (2.718 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have hp : (2.718 : ℝ) ^ 8 < (Real.exp 1) ^ 8 :=
      pow_lt_pow_left₀ h2 (by norm_num) (by decide)
    rw [← Real.exp_nat_mul, Nat.cast_ofNat, mul_one] at hp
    linarith [show (2004 : ℝ) < (2.718 : ℝ) ^ 8 by norm_num]
  have hexp_inv : Real.exp (-8 : ℝ) < 1 / 2004 := by
    rw [Real.exp_neg]
    exact inv_lt_of_inv_lt₀ (by norm_num) (by simpa using hexp8)
  calc ∑ m ∈ Ico 2 n, bernsteinTailSum n m x
      ≤ ∑ m ∈ Ico 2 n, 2 * Real.exp (-2 * (m : ℝ) ^ 2) :=
        Finset.sum_le_sum fun m _ ↦ bernsteinTailSum_le_two_mul_exp hn hx m
    _ ≤ ∑ m ∈ Ico 2 n, 2 * Real.exp (-8 - 8 * ((m - 2 : ℕ) : ℝ)) := by
        refine Finset.sum_le_sum fun m hm ↦ ?_
        have hm2 : 2 ≤ m := (Finset.mem_Ico.mp hm).1
        rw [Nat.cast_sub hm2, Nat.cast_ofNat]
        gcongr
        nlinarith [show (2 : ℝ) ≤ m by exact_mod_cast hm2]
    _ = 2 * Real.exp (-8 : ℝ) * ∑ j ∈ range (n - 2), (Real.exp (-8 : ℝ)) ^ j := by
        rw [← Finset.mul_sum]
        have hbij : ∑ m ∈ Ico 2 n, Real.exp (-8 - 8 * ((m - 2 : ℕ) : ℝ)) =
            ∑ j ∈ range (n - 2), Real.exp (-8 : ℝ) * (Real.exp (-8 : ℝ)) ^ j := by
          refine Finset.sum_bij (fun m _ ↦ m - 2)
            (fun m hm ↦ Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hm; omega))
            (fun m₁ hm₁ m₂ hm₂ h ↦ by
              have := Finset.mem_Ico.mp hm₁; have := Finset.mem_Ico.mp hm₂; omega)
            (fun j hj ↦ ⟨j + 2, Finset.mem_Ico.mpr ⟨by omega,
              by have := Finset.mem_range.mp hj; omega⟩, by omega⟩) fun m hm ↦ ?_
          rw [← Real.exp_nat_mul, ← Real.exp_add]
          congr 1; ring
        rw [hbij, ← Finset.mul_sum, mul_assoc]
    _ ≤ 2 * Real.exp (-8 : ℝ) / (1 - Real.exp (-8 : ℝ)) := by
        have hr0 : 0 ≤ Real.exp (-8 : ℝ) := (Real.exp_pos _).le
        have hr1 : Real.exp (-8 : ℝ) < 1 := lt_trans hexp_inv (by norm_num)
        have hgeom : ∑ j ∈ range (n - 2), (Real.exp (-8 : ℝ)) ^ j ≤
            1 / (1 - Real.exp (-8 : ℝ)) := by
          have h1 : 0 < 1 - Real.exp (-8 : ℝ) := sub_pos.mpr hr1
          have hmul := geom_sum_mul_neg (Real.exp (-8 : ℝ)) (n - 2)
          rw [le_div_iff₀ h1, hmul]
          linarith [pow_nonneg hr0 (n - 2)]
        calc 2 * Real.exp (-8 : ℝ) * ∑ j ∈ range (n - 2), (Real.exp (-8 : ℝ)) ^ j
            ≤ 2 * Real.exp (-8 : ℝ) * (1 / (1 - Real.exp (-8 : ℝ))) :=
              mul_le_mul_of_nonneg_left hgeom (by positivity)
          _ = 2 * Real.exp (-8 : ℝ) / (1 - Real.exp (-8 : ℝ)) := by ring
    _ ≤ 1 / 1000 := by
        have hden : 2003 / 2004 ≤ 1 - Real.exp (-8 : ℝ) := by linarith
        rw [div_le_iff₀ (by linarith)]
        linarith

/-- Outer-interval bound: for every $n \ge 1$ and $x \in [0, 1]$ with $x(1 - x) \le 1 / 6$
(covering $[0, (3 - \sqrt{3}) / 6]$ and $[(3 + \sqrt{3}) / 6, 1]$, in particular $[0, 21 / 100]$),
we have $S_n(x) \le \kappa_{\mathrm{Sik}}$. -/
theorem bernsteinStepSum_le_sikkemaConst_of_mul_le_one_sixth {n : ℕ} (hn : 1 ≤ n) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hprod : x * (1 - x) ≤ 1 / 6) :
    bernsteinStepSum n x ≤ sikkemaConst := by
  have hlay := bernsteinStepSum_le_one_add_sum_tail hn hx
  have hsplit : ∑ m ∈ Ico 1 n, bernsteinTailSum n m x ≤
      bernsteinTailSum n 1 x + ∑ m ∈ Ico 2 n, bernsteinTailSum n m x := by
    rcases lt_or_ge n 2 with hn1 | hn2
    · have hn_eq : n = 1 := by omega
      subst hn_eq
      simp only [Ico_self, sum_empty]
      have hnn : 0 ≤ bernsteinTailSum 1 1 x :=
        Finset.sum_nonneg fun _ _ ↦ eval_bernsteinPolynomial_nonneg hx
      simpa using hnn
    · rw [← Finset.sum_Ico_consecutive _ (by omega : 1 ≤ 2) hn2, Nat.Ico_succ_singleton,
        Finset.sum_singleton]
  have ht1 := bernsteinTailSum_one_le_one_twelfth hn hx hprod
  have ht2 := sum_Ico_two_bernsteinTailSum_le hn hx
  have hrat := rational_lt_sikkemaConst
  linarith

end LayerCakeAndFourthMoment

section SmallDegreesAndCertificates

private def natAbsDist (x y : ℕ) : ℕ :=
  if x ≤ y then y - x else x - y

private lemma natAbsDist_cast (x y : ℕ) : ((natAbsDist x y : ℕ) : ℝ) = |(x : ℝ) - (y : ℝ)| := by
  dsimp [natAbsDist]
  split_ifs with h
  · have hle : (x : ℝ) ≤ y := by exact_mod_cast h
    rw [Nat.cast_sub h, abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
  · have hle_nat : y ≤ x := Nat.le_of_not_ge h
    have hlt : (y : ℝ) < x := by exact_mod_cast Nat.lt_of_not_ge h
    rw [Nat.cast_sub hle_nat, abs_of_pos (sub_pos.mpr hlt)]

private def ceilSqrtMulDiv (n a b : ℕ) : ℕ :=
  let q := (n * a * a + b * b - 1) / (b * b)
  let r := Nat.sqrt q
  if n * a * a ≤ r * r * (b * b) then r else r + 1

private lemma sq_le_ceilSqrtMulDiv {n a b : ℕ} (hb : 0 < b) :
    n * a * a ≤ (ceilSqrtMulDiv n a b) ^ 2 * (b * b) := by
  dsimp [ceilSqrtMulDiv]
  set bb := b * b
  have hbb : 0 < bb := mul_pos hb hb
  set m := n * a * a
  set q := (m + bb - 1) / bb
  set r := Nat.sqrt q
  split_ifs with h
  · simpa [sq] using h
  · have hq_gt : m ≤ (q + 1) * bb := by
      have hmod := Nat.div_add_mod (m + bb - 1) bb
      have hlt := Nat.mod_lt (m + bb - 1) hbb
      have hmul : bb * q + (m + bb - 1) % bb = m + bb - 1 := hmod
      have h2 : m ≤ bb * q + bb := by omega
      have h3 : bb * q + bb = (q + 1) * bb := by ring
      rwa [h3] at h2
    have hr_gt : q + 1 ≤ (r + 1) * (r + 1) := Nat.succ_le_of_lt (Nat.lt_succ_sqrt q)
    have hle : (q + 1) * bb ≤ (r + 1) * (r + 1) * bb := Nat.mul_le_mul_right bb hr_gt
    rw [sq]
    exact hq_gt.trans hle

private lemma natCeil_sqrt_mul_abs_le_ceilSqrtMulDiv {n D L H k : ℕ} (hD : 0 < D) (hn : 0 < n)
    {x : ℝ} (hxL : (L : ℝ) / D ≤ x) (hxH : x ≤ (H : ℝ) / D) :
    ⌈Real.sqrt n * |x - (k : ℝ) / n|⌉₊ ≤
      ceilSqrtMulDiv n (max (natAbsDist (L * n) (k * D)) (natAbsDist (H * n) (k * D))) (D * n) := by
  set a := max (natAbsDist (L * n) (k * D)) (natAbsDist (H * n) (k * D))
  set b := D * n
  set m := ceilSqrtMulDiv n a b
  have hb : 0 < b := mul_pos hD hn
  have hD_pos : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  refine Nat.ceil_le.mpr ?_
  have hdist_L : |(L : ℝ) / D - (k : ℝ) / n| ≤ (a : ℝ) / b := by
    have hd : ((natAbsDist (L * n) (k * D) : ℕ) : ℝ) = |(L : ℝ) * n - (k : ℝ) * D| := by
      simpa [Nat.cast_mul] using natAbsDist_cast (L * n) (k * D)
    have hle : (natAbsDist (L * n) (k * D) : ℝ) ≤ a := by exact_mod_cast le_max_left _ _
    have h1 : |(L : ℝ) / D - (k : ℝ) / n| = |(L : ℝ) * n - (k : ℝ) * D| / b := by
      dsimp [b]; rw [Nat.cast_mul]
      have hsub : (L : ℝ) / D - (k : ℝ) / n = ((L : ℝ) * n - (k : ℝ) * D) / ((D : ℝ) * n) := by
        field_simp [hD_pos.ne', hn_pos.ne']
      rw [hsub, abs_div, abs_of_pos (mul_pos hD_pos hn_pos)]
    rw [h1, ← hd]
    exact div_le_div_of_nonneg_right hle hb_pos.le
  have hdist_H : |(H : ℝ) / D - (k : ℝ) / n| ≤ (a : ℝ) / b := by
    have hd : ((natAbsDist (H * n) (k * D) : ℕ) : ℝ) = |(H : ℝ) * n - (k : ℝ) * D| := by
      simpa [Nat.cast_mul] using natAbsDist_cast (H * n) (k * D)
    have hle : (natAbsDist (H * n) (k * D) : ℝ) ≤ a := by exact_mod_cast le_max_right _ _
    have h1 : |(H : ℝ) / D - (k : ℝ) / n| = |(H : ℝ) * n - (k : ℝ) * D| / b := by
      dsimp [b]; rw [Nat.cast_mul]
      have hsub : (H : ℝ) / D - (k : ℝ) / n = ((H : ℝ) * n - (k : ℝ) * D) / ((D : ℝ) * n) := by
        field_simp [hD_pos.ne', hn_pos.ne']
      rw [hsub, abs_div, abs_of_pos (mul_pos hD_pos hn_pos)]
    rw [h1, ← hd]
    exact div_le_div_of_nonneg_right hle hb_pos.le
  have habs : |x - (k : ℝ) / n| ≤ (a : ℝ) / b := by
    rw [abs_le] at hdist_L hdist_H ⊢
    constructor <;> linarith
  have hsq_nat : n * a * a ≤ m ^ 2 * (b * b) := sq_le_ceilSqrtMulDiv hb
  have hsq_real : (n : ℝ) * ((a : ℝ) / b) ^ 2 ≤ (m : ℝ) ^ 2 := by
    rw [div_pow, mul_div_assoc', div_le_iff₀ (pow_pos hb_pos 2)]
    have hcast : (n : ℝ) * (a : ℝ) * a ≤ (m : ℝ) ^ 2 * ((b : ℝ) * b) := by
      exact_mod_cast hsq_nat
    linarith [show (n : ℝ) * (a : ℝ) ^ 2 = (n : ℝ) * a * a by ring,
      show (m : ℝ) ^ 2 * (b : ℝ) ^ 2 = (m : ℝ) ^ 2 * (b * b) by ring]
  have hprod_le : Real.sqrt n * ((a : ℝ) / b) ≤ m := by
    have hlhs_sq : (Real.sqrt n * ((a : ℝ) / b)) ^ 2 ≤ (m : ℝ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hn_pos.le]
      exact hsq_real
    exact le_of_sq_le_sq hlhs_sq (Nat.cast_nonneg m)
  exact (mul_le_mul_of_nonneg_left habs (Real.sqrt_nonneg n)).trans hprod_le

private def dcStep (A B : ℕ) : List ℕ → List ℕ
  | c₀ :: c₁ :: rest => (A * c₀ + B * c₁) :: dcStep A B (c₁ :: rest)
  | _ => []

@[simp]
private lemma length_dcStep (A B : ℕ) : ∀ cs : List ℕ, (dcStep A B cs).length = cs.length - 1
  | [] => rfl
  | [_] => rfl
  | _ :: c₁ :: rest => by simp [dcStep, length_dcStep A B (c₁ :: rest)]

private lemma getD_dcStep (A B : ℕ) : ∀ (cs : List ℕ) (i : ℕ), i + 1 < cs.length →
    (dcStep A B cs).getD i 0 = A * cs.getD i 0 + B * cs.getD (i + 1) 0
  | [], _, h => by simp at h
  | [_], _, h => by simp at h
  | c₀ :: c₁ :: rest, 0, _ => by simp [dcStep]
  | c₀ :: c₁ :: rest, i + 1, h => by
      simp only [List.length_cons] at h
      have hi : i + 1 < (c₁ :: rest).length := by simp; omega
      simpa [dcStep] using getD_dcStep A B (c₁ :: rest) i hi

/-- Closed-form binomial expansion of the `r`-th iterate of `dcStep A B`. -/
private lemma getD_iterate_dcStep (A B : ℕ) :
    ∀ (r : ℕ) (cs : List ℕ) (i : ℕ), r + i < cs.length →
      ((dcStep A B)^[r] cs).getD i 0 =
        ∑ j ∈ range (r + 1), r.choose j * A ^ (r - j) * B ^ j * cs.getD (i + j) 0
  | 0, cs, i, _ => by simp
  | r + 1, cs, i, hlen => by
      rw [Function.iterate_succ_apply,
        getD_iterate_dcStep A B r (dcStep A B cs) i (by rw [length_dcStep]; omega)]
      have hterm : ∀ j ∈ range (r + 1),
          r.choose j * A ^ (r - j) * B ^ j * (dcStep A B cs).getD (i + j) 0 =
            r.choose j * A ^ (r + 1 - j) * B ^ j * cs.getD (i + j) 0 +
              r.choose j * A ^ (r - j) * B ^ (j + 1) * cs.getD (i + (j + 1)) 0 := fun j hj ↦ by
        have hj_le : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [getD_dcStep A B cs (i + j) (by omega), Nat.succ_sub hj_le, pow_succ, pow_succ,
          add_assoc]
        ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
      rw [Finset.sum_range_succ' (fun j ↦
          (r + 1).choose j * A ^ (r + 1 - j) * B ^ j * cs.getD (i + j) 0),
        Finset.sum_range_succ (fun j ↦
          (r + 1).choose (j + 1) * A ^ (r + 1 - (j + 1)) * B ^ (j + 1) *
            cs.getD (i + (j + 1)) 0),
        Finset.sum_range_succ' (fun j ↦
          r.choose j * A ^ (r + 1 - j) * B ^ j * cs.getD (i + j) 0),
        Finset.sum_range_succ (fun j ↦
          r.choose j * A ^ (r - j) * B ^ (j + 1) * cs.getD (i + (j + 1)) 0)]
      simp only [Nat.choose_zero_right, Nat.sub_zero, one_mul, pow_zero, mul_one, add_zero,
        Nat.choose_self, Nat.sub_self, Nat.succ_sub_succ_eq_sub]
      have hmid : ∑ k ∈ range r,
          r.choose (k + 1) * A ^ (r - k) * B ^ (k + 1) * cs.getD (i + (k + 1)) 0 +
          ∑ k ∈ range r,
            r.choose k * A ^ (r - k) * B ^ (k + 1) * cs.getD (i + (k + 1)) 0 =
          ∑ k ∈ range r,
            (r + 1).choose (k + 1) * A ^ (r - k) * B ^ (k + 1) * cs.getD (i + (k + 1)) 0 := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Nat.choose_succ_succ r k]
        ring
      omega

private def dcLeftAux (D W : ℕ) : ℕ → List ℕ → List ℕ
  | 0, cs => [cs.getD 0 0]
  | m + 1, cs => (cs.getD 0 0 * D ^ (m + 1)) :: dcLeftAux D W m (dcStep (D - W) W cs)

@[simp]
private lemma length_dcLeftAux (D W : ℕ) : ∀ (m : ℕ) (cs : List ℕ),
    (dcLeftAux D W m cs).length = m + 1
  | 0, _ => rfl
  | m + 1, _ => by simp [dcLeftAux, length_dcLeftAux D W m]

private lemma getD_dcLeftAux (D W : ℕ) : ∀ (m : ℕ) (cs : List ℕ) (r : ℕ), r ≤ m →
    (dcLeftAux D W m cs).getD r 0 =
      ((dcStep (D - W) W)^[r] cs).getD 0 0 * D ^ (m - r)
  | 0, cs, 0, _ => by simp [dcLeftAux]
  | 0, _, _ + 1, h => by omega
  | m + 1, cs, 0, _ => by simp [dcLeftAux]
  | m + 1, cs, r + 1, h => by
      simp only [dcLeftAux, List.getD_cons_succ, Nat.succ_sub_succ_eq_sub,
        Function.iterate_succ_apply]
      exact getD_dcLeftAux D W m (dcStep (D - W) W cs) r (by omega)

private lemma sum_dcLeftAux_bernstein {D W n : ℕ} (hWD : W ≤ D) {cs : List ℕ}
    (hlen : cs.length = n + 1) (t : ℝ) :
    ∑ r ∈ range (n + 1),
        ((dcLeftAux D W n cs).getD r 0 : ℝ) * (bernsteinPolynomial ℝ n r).eval t =
      ∑ j ∈ range (n + 1),
        (cs.getD j 0 : ℝ) * (n.choose j : ℝ) * ((W : ℝ) * t) ^ j *
          ((D : ℝ) - (W : ℝ) * t) ^ (n - j) := by
  have hsub_cast : ((D - W : ℕ) : ℝ) = (D : ℝ) - W := Nat.cast_sub hWD
  have hexpand : ∀ r ∈ range (n + 1),
      ((dcLeftAux D W n cs).getD r 0 : ℝ) * (bernsteinPolynomial ℝ n r).eval t =
        ∑ j ∈ range (r + 1),
          (cs.getD j 0 : ℝ) * (n.choose j : ℝ) * ((n - j).choose (r - j) : ℝ) *
            ((W : ℝ) * t) ^ j * (((D : ℝ) - W) * t) ^ (r - j) *
            ((D : ℝ) * (1 - t)) ^ (n - r) := fun r hr ↦ by
    have hrn : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    rw [getD_dcLeftAux D W n cs r hrn, getD_iterate_dcStep (D - W) W r cs 0 (by omega)]
    simp only [zero_add, bernsteinPolynomial, eval_mul, eval_natCast, eval_pow, eval_sub, eval_one,
      eval_X, Nat.cast_mul, Nat.cast_sum, Nat.cast_pow, hsub_cast]
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjr : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hcomb : n.choose r * r.choose j = n.choose j * (n - j).choose (r - j) :=
      Nat.choose_mul (n := n) (k := r) (s := j) hjr
    have hcast : (n.choose r : ℝ) * (r.choose j : ℝ) =
        (n.choose j : ℝ) * ((n - j).choose (r - j) : ℝ) := by exact_mod_cast hcomb
    have htr : t ^ r = t ^ j * t ^ (r - j) := by rw [← pow_add, Nat.add_sub_of_le hjr]
    rw [htr, mul_pow, mul_pow, mul_pow]
    calc (r.choose j : ℝ) * ((D : ℝ) - W) ^ (r - j) * (W : ℝ) ^ j * (cs.getD j 0 : ℝ) *
          (D : ℝ) ^ (n - r) * ((n.choose r : ℝ) * (t ^ j * t ^ (r - j)) * (1 - t) ^ (n - r))
        = ((n.choose r : ℝ) * (r.choose j : ℝ)) * ((cs.getD j 0 : ℝ) *
            ((W : ℝ) ^ j * t ^ j) * (((D : ℝ) - W) ^ (r - j) * t ^ (r - j)) *
            ((D : ℝ) ^ (n - r) * (1 - t) ^ (n - r))) := by ring
      _ = (cs.getD j 0 : ℝ) * (n.choose j : ℝ) * ((n - j).choose (r - j) : ℝ) *
            ((W : ℝ) ^ j * t ^ j) * (((D : ℝ) - W) ^ (r - j) * t ^ (r - j)) *
            ((D : ℝ) ^ (n - r) * (1 - t) ^ (n - r)) := by rw [hcast]; ring
  rw [Finset.sum_congr rfl hexpand]
  trans ∑ r ∈ range (n + 1), ∑ j ∈ range (n + 1),
      if j ≤ r then (cs.getD j 0 : ℝ) * (n.choose j : ℝ) * ((n - j).choose (r - j) : ℝ) *
        ((W : ℝ) * t) ^ j * (((D : ℝ) - W) * t) ^ (r - j) * ((D : ℝ) * (1 - t)) ^ (n - r)
      else 0
  · refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hrn : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    rw [← Finset.sum_filter]; congr 1; ext j
    simp only [Finset.mem_range, Finset.mem_filter]; omega
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [← Finset.sum_filter]
    have hfilt : (range (n + 1)).filter (fun r ↦ j ≤ r) = Icc j n := by
      ext r; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]; omega
    rw [hfilt]
    have hbinom : (((D : ℝ) - W) * t + (D : ℝ) * (1 - t)) ^ (n - j) =
        ∑ k ∈ range (n - j + 1),
          (((D : ℝ) - W) * t) ^ k * ((D : ℝ) * (1 - t)) ^ (n - j - k) *
            ((n - j).choose k : ℝ) := add_pow _ _ _
    rw [show ((D : ℝ) - W) * t + (D : ℝ) * (1 - t) = (D : ℝ) - (W : ℝ) * t by ring] at hbinom
    rw [hbinom, Finset.mul_sum]
    refine Finset.sum_bij (fun r _ ↦ r - j)
      (fun r hr ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hr; omega))
      (fun r₁ hr₁ r₂ hr₂ h ↦ by
        have := Finset.mem_Icc.mp hr₁; have := Finset.mem_Icc.mp hr₂; omega)
      (fun k hk ↦ ⟨j + k, Finset.mem_Icc.mpr ⟨Nat.le_add_right _ _,
        by have := Finset.mem_range.mp hk; omega⟩, Nat.add_sub_cancel_left j k⟩) fun r hr ↦ ?_
    have hjr : j ≤ r := (Finset.mem_Icc.mp hr).1
    rw [show n - j - (r - j) = n - r by omega]; ring

private def dcBoxCoeffs (n D L H : ℕ) (cs : List ℕ) : List ℕ :=
  let rightRev := dcLeftAux D (D - L) n cs.reverse
  dcLeftAux (D - L) (H - L) n rightRev.reverse

private lemma getD_eq_getElem_of_lt {cs : List ℕ} {i : ℕ} (hi : i < cs.length) :
    cs.getD i 0 = cs[i] := by
  induction cs generalizing i with
  | nil => simp at hi
  | cons _ _ ih => cases i with | zero => rfl | succ _ => exact ih (by simpa using hi)

private lemma getD_reverse_eq {cs : List ℕ} {m k : ℕ} (hlen : cs.length = m + 1) (hk : k ≤ m) :
    cs.reverse.getD k 0 = cs.getD (m - k) 0 := by
  have hk_lt : k < cs.reverse.length := by rw [List.length_reverse, hlen]; omega
  have hmk_lt : m - k < cs.length := by rw [hlen]; omega
  rw [getD_eq_getElem_of_lt hk_lt, getD_eq_getElem_of_lt hmk_lt, List.getElem_reverse]
  congr 1; omega

private lemma sum_dcBoxCoeffs_bernstein {n D L H : ℕ} (hLH : L ≤ H) (hHD : H < D) {cs : List ℕ}
    (hlen : cs.length = n + 1) {x : ℝ} (hxL : (L : ℝ) / D ≤ x) (hxH : x ≤ (H : ℝ) / D) :
    ∃ ζ ∈ Set.Icc (0 : ℝ) 1,
      ((D : ℝ) * ((D - L : ℕ) : ℝ)) ^ n *
        ∑ k ∈ range (n + 1), (cs.getD k 0 : ℝ) * (bernsteinPolynomial ℝ n k).eval x =
      ∑ r ∈ range (n + 1),
        ((dcBoxCoeffs n D L H cs).getD r 0 : ℝ) * (bernsteinPolynomial ℝ n r).eval ζ := by
  have hD_pos : (0 : ℝ) < D := Nat.cast_pos.mpr (by omega)
  have hDL_pos : (0 : ℝ) < (D - L : ℕ) := Nat.cast_pos.mpr (by omega)
  have hWL_le : H - L ≤ D - L := by omega
  have hDL_le : D - L ≤ D := Nat.sub_le D L
  have hζ_ex : ∃ ζ ∈ Set.Icc (0 : ℝ) 1, x = ((L : ℝ) + ((H - L : ℕ) : ℝ) * ζ) / D := by
    rcases eq_or_lt_of_le hLH with rfl | hlt
    · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [le_antisymm hxH hxL]⟩
    · have hW_pos : (0 : ℝ) < (H - L : ℕ) := Nat.cast_pos.mpr (by omega)
      refine ⟨(x * D - L) / ((H - L : ℕ) : ℝ), ⟨?_, ?_⟩, ?_⟩
      · exact div_nonneg (by rw [div_le_iff₀ hD_pos] at hxL; linarith) hW_pos.le
      · rw [div_le_one hW_pos, Nat.cast_sub hLH]; rw [le_div_iff₀ hD_pos] at hxH; linarith
      · rw [mul_div_cancel₀ _ hW_pos.ne', add_sub_cancel, mul_div_cancel_right₀ _ hD_pos.ne']
  obtain ⟨ζ, hζ_mem, hx_eq⟩ := hζ_ex
  refine ⟨ζ, hζ_mem, ?_⟩
  let rightRev := dcLeftAux D (D - L) n cs.reverse
  have hrr_len : rightRev.reverse.length = n + 1 := by simp [rightRev]
  have hrr_base_len : rightRev.length = n + 1 := by simp [rightRev]
  dsimp [dcBoxCoeffs]
  rw [sum_dcLeftAux_bernstein hWL_le hrr_len ζ]
  let t : ℝ := 1 - ((H - L : ℕ) : ℝ) * ζ / ((D - L : ℕ) : ℝ)
  have ht1 : ((D - L : ℕ) : ℝ) * t = ((D - L : ℕ) : ℝ) - ((H - L : ℕ) : ℝ) * ζ := by
    dsimp [t]; field_simp [hDL_pos.ne']
  have ht2 : ((D - L : ℕ) : ℝ) * (1 - t) = ((H - L : ℕ) : ℝ) * ζ := by
    dsimp [t]; field_simp [hDL_pos.ne']; ring
  have hstep2 : ∑ j ∈ range (n + 1),
      (rightRev.reverse.getD j 0 : ℝ) * (n.choose j : ℝ) * (((H - L : ℕ) : ℝ) * ζ) ^ j *
        (((D - L : ℕ) : ℝ) - ((H - L : ℕ) : ℝ) * ζ) ^ (n - j) =
      ((D - L : ℕ) : ℝ) ^ n * ∑ r ∈ range (n + 1),
        (rightRev.getD r 0 : ℝ) * (bernsteinPolynomial ℝ n r).eval t := by
    rw [Finset.mul_sum, ← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hrn : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have hrev_r : rightRev.reverse.getD (n - r) 0 = rightRev.getD r 0 := by
      simpa [Nat.sub_sub_self hrn] using getD_reverse_eq hrr_base_len (Nat.sub_le n r)
    rw [Nat.add_sub_cancel_right, hrev_r, Nat.choose_symm hrn, Nat.sub_sub_self hrn, ← ht1, ← ht2,
      mul_pow, mul_pow]
    simp only [bernsteinPolynomial, eval_mul, eval_natCast, eval_pow, eval_sub, eval_one, eval_X]
    have hpow : ((D - L : ℕ) : ℝ) ^ (n - r) * ((D - L : ℕ) : ℝ) ^ r = ((D - L : ℕ) : ℝ) ^ n := by
      rw [← pow_add, Nat.sub_add_cancel hrn]
    calc (rightRev.getD r 0 : ℝ) * (n.choose r : ℝ) *
          (((D - L : ℕ) : ℝ) ^ (n - r) * (1 - t) ^ (n - r)) *
          (((D - L : ℕ) : ℝ) ^ r * t ^ r)
        = (((D - L : ℕ) : ℝ) ^ (n - r) * ((D - L : ℕ) : ℝ) ^ r) *
            ((rightRev.getD r 0 : ℝ) * ((n.choose r : ℝ) * t ^ r * (1 - t) ^ (n - r))) := by ring
      _ = ((D - L : ℕ) : ℝ) ^ n *
            ((rightRev.getD r 0 : ℝ) * ((n.choose r : ℝ) * t ^ r * (1 - t) ^ (n - r))) := by
          rw [hpow]
  rw [hstep2]
  have hrev_len : cs.reverse.length = n + 1 := by simp [hlen]
  rw [show rightRev = dcLeftAux D (D - L) n cs.reverse from rfl,
    sum_dcLeftAux_bernstein hDL_le hrev_len t]
  have hDx : (D : ℝ) * x = (L : ℝ) + ((H - L : ℕ) : ℝ) * ζ := by
    rw [hx_eq, mul_div_cancel₀ _ hD_pos.ne']
  have hD1x : ((D - L : ℕ) : ℝ) * t = (D : ℝ) * (1 - x) := by
    rw [ht1, Nat.cast_sub (by omega : L ≤ D)]; linarith
  have hDx2 : (D : ℝ) - (D : ℝ) * (1 - x) = (D : ℝ) * x := by ring
  rw [hD1x, hDx2, mul_comm (D : ℝ) ((D - L : ℕ) : ℝ), mul_pow, mul_assoc]
  congr 1
  rw [Finset.mul_sum, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [Nat.add_sub_cancel_right, getD_reverse_eq hlen hkn]
  simp only [bernsteinPolynomial, eval_mul, eval_natCast, eval_pow, eval_sub, eval_one, eval_X,
    Nat.choose_symm hkn, Nat.sub_sub_self hkn, mul_pow]
  have hpow : (D : ℝ) ^ (n - k) * (D : ℝ) ^ k = (D : ℝ) ^ n := by
    rw [← pow_add, Nat.sub_add_cancel hkn]
  calc (D : ℝ) ^ n * ((cs.getD (n - k) 0 : ℝ) * ((n.choose k : ℝ) * x ^ (n - k) * (1 - x) ^ k))
      = ((D : ℝ) ^ (n - k) * (D : ℝ) ^ k) *
          ((cs.getD (n - k) 0 : ℝ) * ((n.choose k : ℝ) * x ^ (n - k) * (1 - x) ^ k)) := by
        rw [hpow]
    _ = (cs.getD (n - k) 0 : ℝ) * (n.choose k : ℝ) * ((D : ℝ) ^ k * (1 - x) ^ k) *
          ((D : ℝ) ^ (n - k) * x ^ (n - k)) := by ring

private def checkSikkemaBoxLeaf (n D L H : ℕ) : Bool :=
  let cs := (List.range (n + 1)).map fun k ↦
    ceilSqrtMulDiv n (max (natAbsDist (L * n) (k * D)) (natAbsDist (H * n) (k * D))) (D * n)
  let bnd := 6355 * (D * (D - L)) ^ n
  (dcBoxCoeffs n D L H cs).all fun c ↦ decide (5832 * c ≤ bnd)

private lemma bernsteinStepSum_le_of_checkSikkemaBoxLeaf {n D L H : ℕ} (hn : 0 < n)
    (hLH : L ≤ H) (hHD : H < D) (hleaf : checkSikkemaBoxLeaf n D L H = true)
    {x : ℝ} (hxL : (L : ℝ) / D ≤ x) (hxH : x ≤ (H : ℝ) / D) :
    bernsteinStepSum n x ≤ 6355 / 5832 := by
  have hD : 0 < D := by omega
  have hD_pos : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  have hDL_pos : (0 : ℝ) < (D - L : ℕ) := Nat.cast_pos.mpr (by omega)
  have hx0 : 0 ≤ x := le_trans (by positivity) hxL
  have hx1 : x ≤ 1 := hxH.trans ((div_le_one hD_pos).mpr (by exact_mod_cast hHD.le))
  let cs := (List.range (n + 1)).map fun k ↦
    ceilSqrtMulDiv n (max (natAbsDist (L * n) (k * D)) (natAbsDist (H * n) (k * D))) (D * n)
  have hcs_len : cs.length = n + 1 := by simp [cs]
  obtain ⟨ζ, hζ, hid⟩ := sum_dcBoxCoeffs_bernstein hLH hHD hcs_len hxL hxH
  simp only [checkSikkemaBoxLeaf, List.all_eq_true, decide_eq_true_eq] at hleaf
  have hdom_ζ : ∑ r ∈ range (n + 1),
      ((dcBoxCoeffs n D L H cs).getD r 0 : ℝ) * (bernsteinPolynomial ℝ n r).eval ζ ≤
      (6355 / 5832 : ℝ) * ((D : ℝ) * ((D - L : ℕ) : ℝ)) ^ n := by
    calc ∑ r ∈ range (n + 1),
          ((dcBoxCoeffs n D L H cs).getD r 0 : ℝ) * (bernsteinPolynomial ℝ n r).eval ζ
        ≤ ∑ r ∈ range (n + 1),
            ((6355 / 5832 : ℝ) * ((D : ℝ) * ((D - L : ℕ) : ℝ)) ^ n) *
              (bernsteinPolynomial ℝ n r).eval ζ := by
          refine Finset.sum_le_sum fun r hr ↦ mul_le_mul_of_nonneg_right ?_
            (eval_bernsteinPolynomial_nonneg hζ)
          have hr_lt : r < (dcBoxCoeffs n D L H cs).length := by
            simp only [dcBoxCoeffs, length_dcLeftAux]; exact Finset.mem_range.mp hr
          have hmem : (dcBoxCoeffs n D L H cs).getD r 0 ∈ dcBoxCoeffs n D L H cs := by
            rw [getD_eq_getElem_of_lt hr_lt]; exact List.getElem_mem hr_lt
          have hle_real : (5832 : ℝ) * ((dcBoxCoeffs n D L H cs).getD r 0 : ℝ) ≤
              6355 * ((D : ℝ) * ((D - L : ℕ) : ℝ)) ^ n := by exact_mod_cast hleaf _ hmem
          linarith
      _ = (6355 / 5832 : ℝ) * ((D : ℝ) * ((D - L : ℕ) : ℝ)) ^ n := by
          rw [← Finset.mul_sum, sum_eval_bernsteinPolynomial_range, mul_one]
  rw [← hid] at hdom_ζ
  have hpow_pos : 0 < ((D : ℝ) * ((D - L : ℕ) : ℝ)) ^ n := pow_pos (mul_pos hD_pos hDL_pos) n
  have hsum_cs : ∑ k ∈ range (n + 1), (cs.getD k 0 : ℝ) * (bernsteinPolynomial ℝ n k).eval x ≤
      6355 / 5832 := le_of_mul_le_mul_left (by linarith) hpow_pos
  refine le_trans ?_ hsum_cs
  rw [bernsteinStepSum_def]
  refine Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_right ?_
    (eval_bernsteinPolynomial_nonneg ⟨hx0, hx1⟩)
  have hk_lt : k < n + 1 := Finset.mem_range.mp hk
  have hget : cs.getD k 0 =
      ceilSqrtMulDiv n (max (natAbsDist (L * n) (k * D)) (natAbsDist (H * n) (k * D))) (D * n) := by
    rw [getD_eq_getElem_of_lt (by simpa [cs] using hk_lt)]; simp [cs]
  rw [hget]
  exact_mod_cast natCeil_sqrt_mul_abs_le_ceilSqrtMulDiv (k := k) hD hn hxL hxH

private def sikkemaSmallGrid : List ℕ :=
  [0, 1, 10, 4, 3, 3, 0, 2, 6, 11, 3, 5, 8, 7, 6, 4, 6, 8, 5, 7, 6, 6, 10, 7, 8, 7, 8, 7, 8, 10,
    8, 6, 8, 9, 10, 10]

private lemma checkAllSmallGrid :
    ∀ n ∈ List.range 36, n = 0 ∨ n = 6 ∨
      (0 < sikkemaSmallGrid.getD n 0 ∧
        ∀ j ∈ List.range (sikkemaSmallGrid.getD n 0),
          checkSikkemaBoxLeaf n (100 * sikkemaSmallGrid.getD n 0)
            (21 * sikkemaSmallGrid.getD n 0 + 29 * j)
            (21 * sikkemaSmallGrid.getD n 0 + 29 * (j + 1)) = true) := by
  decide +kernel

/-- For every $1 \le n \le 35$ with $n \ne 6$ and every $x \in [21 / 100, 1 / 2]$,
$S_n(x) \le \kappa_{\mathrm{Sik}}$. -/
theorem bernsteinStepSum_le_sikkemaConst_of_le_35_ne_six {n : ℕ} (hn1 : 1 ≤ n) (hn35 : n ≤ 35)
    (hne6 : n ≠ 6) {x : ℝ} (hxL : 21 / 100 ≤ x) (hxH : x ≤ 1 / 2) :
    bernsteinStepSum n x ≤ sikkemaConst := by
  rcases checkAllSmallGrid n (List.mem_range.mpr (by omega)) with rfl | rfl | ⟨hM_pos, hgrid⟩
  · omega
  · exact absurd rfl hne6
  · set M := sikkemaSmallGrid.getD n 0
    have hM_real : (0 : ℝ) < M := Nat.cast_pos.mpr hM_pos
    set u : ℝ := (x - 21 / 100) * (100 * M) / 29
    have hu0 : 0 ≤ u := by positivity
    have huM : u ≤ M := by
      dsimp [u]; rw [div_le_iff₀ (by norm_num)]; nlinarith
    let j : ℕ := min ⌊u⌋₊ (M - 1)
    have hj_lt : j < M := by omega
    have hcert := hgrid j (List.mem_range.mpr hj_lt)
    have hx_lo : ((21 * M + 29 * j : ℕ) : ℝ) / (100 * M : ℕ) ≤ x := by
      have hj_le_u : (j : ℝ) ≤ u := by
        dsimp [j]
        rcases le_total ⌊u⌋₊ (M - 1) with hle | hge
        · rw [min_eq_left hle]; exact Nat.floor_le hu0
        · rw [min_eq_right hge]
          exact (show ((M - 1 : ℕ) : ℝ) ≤ ⌊u⌋₊ by exact_mod_cast hge).trans (Nat.floor_le hu0)
      dsimp [u] at hj_le_u
      rw [le_div_iff₀ (by norm_num)] at hj_le_u
      push_cast; rw [div_le_iff₀ (by positivity)]; nlinarith
    have hx_hi : x ≤ ((21 * M + 29 * (j + 1) : ℕ) : ℝ) / (100 * M : ℕ) := by
      have hu_le_j1 : u ≤ (j : ℝ) + 1 := by
        dsimp [j]
        rcases lt_or_ge ⌊u⌋₊ (M - 1) with hlt | hge
        · rw [min_eq_left hlt.le]; exact (Nat.lt_floor_add_one u).le
        · rw [min_eq_right hge, Nat.cast_sub hM_pos, Nat.cast_one, sub_add_cancel]; exact huM
      dsimp [u] at hu_le_j1
      rw [div_le_iff₀ (by norm_num)] at hu_le_j1
      push_cast; rw [le_div_iff₀ (by positivity)]; nlinarith
    exact (bernsteinStepSum_le_of_checkSikkemaBoxLeaf (by omega) (by omega) (by omega) hcert
      hx_lo hx_hi).trans rational_lt_sikkemaConst.le

/-- Exact algebraic identity at Sikkema's extremal node $x_0 = \frac{5 - \sqrt{6}}{6}$:
$1 + (1 - x_0)^6 + 6 x_0^5 (1 - x_0) + x_0^6 = \kappa_{\mathrm{Sik}}$. -/
theorem sikkema_poly_six_eval_extremizer :
    let x₀ : ℝ := (5 - Real.sqrt 6) / 6
    1 + (1 - x₀) ^ 6 + 6 * x₀ ^ 5 * (1 - x₀) + x₀ ^ 6 = sikkemaConst := by
  intro x₀
  rw [sikkemaConst_def]
  set s : ℝ := Real.sqrt 6
  have hs : s ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  dsimp [x₀]
  linear_combination
    (-647 / 3888 + (265 / 2916) * s + (-41 / 1944) * s ^ 2 + (5 / 1944) * s ^ 3 +
      (-1 / 11664) * s ^ 4) * hs

private lemma sikkema_poly_six_monotoneOn :
    MonotoneOn (fun u : ℝ ↦ 1 + (1 - u) ^ 6 + 6 * u ^ 5 * (1 - u) + u ^ 6)
      (Set.Icc (408 / 1000) ((5 - Real.sqrt 6) / 6)) := by
  let gB : ℝ → ℝ := fun u ↦ 1 + (1 - u) ^ 6 + 6 * u ^ 5 * (1 - u) + u ^ 6
  let x₀ : ℝ := (5 - Real.sqrt 6) / 6
  have hs6_lt : Real.sqrt 6 < 245 / 100 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 245 / 100)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  refine monotoneOn_of_deriv_nonneg (convex_Icc (408 / 1000) x₀) (by fun_prop)
    (fun u _ ↦ (by fun_prop : DifferentiableAt ℝ gB u).differentiableWithinAt) fun u hu ↦ ?_
  rw [interior_Icc] at hu
  have hd : HasDerivAt gB (6 * (1 - u) * (5 * u ^ 4 - (1 - u) ^ 4)) u := by
    have hpoly2 : gB = fun s ↦ 2 - 6 * s + 15 * s ^ 2 - 20 * s ^ 3 + 15 * s ^ 4 - 4 * s ^ 6 := by
      ext s; dsimp [gB]; ring
    rw [hpoly2]
    refine ((((((hasDerivAt_const u (2 : ℝ)).sub
      ((hasDerivAt_id u).const_mul 6)).add
      ((hasDerivAt_pow 2 u).const_mul 15)).sub
      ((hasDerivAt_pow 3 u).const_mul 20)).add
      ((hasDerivAt_pow 4 u).const_mul 15)).sub
      ((hasDerivAt_pow 6 u).const_mul 4)).congr_deriv (by ring)
  rw [hd.deriv]
  have hs6_gt : (2 : ℝ) < Real.sqrt 6 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hu_lo : 408 / 1000 ≤ u := hu.1.le
  have hu_hi : u ≤ 1 / 2 := hu.2.le.trans (by dsimp [x₀]; linarith)
  have hp_lo : (408 / 1000 : ℝ) ^ 4 ≤ u ^ 4 := pow_le_pow_left₀ (by norm_num) hu_lo 4
  have hp_hi : (1 - u) ^ 4 ≤ (592 / 1000 : ℝ) ^ 4 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 4
  have hnum : (592 / 1000 : ℝ) ^ 4 < 5 * (408 / 1000 : ℝ) ^ 4 := by norm_num
  exact mul_nonneg (by linarith) (by linarith)

/-- Exact degree-$6$ bound: for all $x \in [21 / 100, 1 / 2]$, $S_6(x) \le \kappa_{\mathrm{Sik}}$.
-/
theorem bernsteinStepSum_six_le_sikkemaConst {x : ℝ} (hxL : 21 / 100 ≤ x) (hxH : x ≤ 1 / 2) :
    bernsteinStepSum 6 x ≤ sikkemaConst := by
  have hx0 : 0 ≤ x := by linarith
  have hx1 : x ≤ 1 := by linarith
  have hs6_sq : (Real.sqrt 6) ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hs6_pos : 0 < Real.sqrt 6 := Real.sqrt_pos.mpr (by norm_num)
  have hs6_gt : (2449 / 1000 : ℝ) < Real.sqrt 6 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2449 / 1000)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hs6_lt : Real.sqrt 6 < 245 / 100 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 245 / 100)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hb_eval : ∀ k : ℕ, (bernsteinPolynomial ℝ 6 k).eval x =
      (Nat.choose 6 k : ℝ) * x ^ k * (1 - x) ^ (6 - k) := fun k ↦ by simp [bernsteinPolynomial]
  have hc_real : ∀ (k m : ℕ), Real.sqrt 6 * |x - (k : ℝ) / (6 : ℕ)| ≤ (m : ℝ) →
      (⌈Real.sqrt 6 * |x - (k : ℝ) / (6 : ℕ)|⌉₊ : ℝ) ≤ (m : ℝ) := fun _ _ hm ↦ by
    exact_mod_cast Nat.ceil_le.mpr hm
  have hc_dist : ∀ (k m : ℕ) (d : ℝ), |x - (k : ℝ) / (6 : ℕ)| ≤ d →
      (245 / 100) * d ≤ (m : ℝ) →
      (⌈Real.sqrt 6 * |x - (k : ℝ) / (6 : ℕ)|⌉₊ : ℝ) ≤ (m : ℝ) := fun k m d hd hm ↦
    hc_real k m ((mul_le_mul hs6_lt.le hd (abs_nonneg _) (by positivity)).trans hm)
  have hc1 := hc_dist 1 1 (1 / 3) (by norm_num; rw [abs_le]; constructor <;> linarith) (by norm_num)
  have hc2 := hc_dist 2 1 (1 / 6) (by norm_num; rw [abs_le]; constructor <;> linarith) (by norm_num)
  have hc3 := hc_dist 3 1 (29 / 100)
    (by norm_num; rw [abs_le]; constructor <;> linarith) (by norm_num)
  have hc0_2 := hc_dist 0 2 (1 / 2)
    (by norm_num; rw [abs_of_nonneg hx0]; exact hxH) (by norm_num)
  have hc4_2 := hc_dist 4 2 (46 / 100)
    (by norm_num; rw [abs_le]; constructor <;> linarith) (by norm_num)
  have hc5_2 := hc_dist 5 2 (63 / 100)
    (by norm_num; rw [abs_le]; constructor <;> linarith) (by norm_num)
  have hc6_2 := hc_dist 6 2 (79 / 100)
    (by norm_num; rw [abs_le]; constructor <;> linarith) (by norm_num)
  have hexpand_step : ∀ (w : ℕ → ℝ),
      (∀ k ∈ range 7, (⌈Real.sqrt (6 : ℕ) * |x - (k : ℝ) / (6 : ℕ)|⌉₊ : ℝ) ≤ 1 + w k) →
      bernsteinStepSum 6 x ≤ 1 + ∑ k ∈ range 7, w k * (bernsteinPolynomial ℝ 6 k).eval x :=
    fun w hw ↦ by
      calc bernsteinStepSum 6 x
          ≤ ∑ k ∈ range 7, (1 + w k) * (bernsteinPolynomial ℝ 6 k).eval x := by
            rw [bernsteinStepSum_def]
            exact Finset.sum_le_sum fun k hk ↦
              mul_le_mul_of_nonneg_right (hw k hk) (eval_bernsteinPolynomial_nonneg ⟨hx0, hx1⟩)
        _ = 1 + ∑ k ∈ range 7, w k * (bernsteinPolynomial ℝ 6 k).eval x := by
            simp_rw [add_mul, Finset.sum_add_distrib, one_mul,
              sum_eval_bernsteinPolynomial_range 6 x]
  have hc_node_ge : ∀ (k : ℕ), x ≤ (k : ℝ) / (6 : ℕ) → ((k : ℝ) - Real.sqrt 6) / 6 ≤ x →
      (⌈Real.sqrt 6 * |x - (k : ℝ) / (6 : ℕ)|⌉₊ : ℝ) ≤ (1 : ℕ) := fun k hle hge ↦
    hc_real k 1 <| by
      rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub, Nat.cast_one]
      have hsub : (k : ℝ) / (6 : ℕ) - x ≤ Real.sqrt 6 / 6 := by push_cast; linarith
      calc Real.sqrt 6 * ((k : ℝ) / (6 : ℕ) - x) ≤ Real.sqrt 6 * (Real.sqrt 6 / 6) :=
            mul_le_mul_of_nonneg_left hsub hs6_pos.le
        _ = 1 := by linarith [hs6_sq]
  have hc0_of_le : x ≤ 1 / Real.sqrt 6 →
      (⌈Real.sqrt 6 * |x - ((0 : ℕ) : ℝ) / (6 : ℕ)|⌉₊ : ℝ) ≤ (1 : ℕ) := fun hx0_hi ↦
    hc_real 0 1 <| by
      rw [Nat.cast_zero, zero_div, sub_zero, abs_of_nonneg hx0, Nat.cast_one]
      exact (mul_le_mul_of_nonneg_left hx0_hi hs6_pos.le).trans_eq (mul_one_div_cancel hs6_pos.ne')
  have h1x_nn : 0 ≤ 1 - x := by linarith
  have h1x_le1 : 1 - x ≤ 1 := by linarith
  rcases lt_or_ge x ((4 - Real.sqrt 6) / 6) with hxA1 | hxA2BC
  · have hx26 : x ≤ 26 / 100 := by linarith
    have hc0_1 := hc0_of_le (hx26.trans (by rw [le_div_iff₀ hs6_pos]; linarith))
    let wA1 : ℕ → ℝ := fun k ↦ if 4 ≤ k then 1 else 0
    have hstep := hexpand_step wA1 fun k hk ↦ by
      rw [Nat.cast_ofNat]
      fin_cases hk <;> dsimp [wA1] <;> norm_num at hc0_1 hc1 hc2 hc3 hc4_2 hc5_2 hc6_2 ⊢ <;>
        linarith
    have hval : 1 + ∑ k ∈ range 7, wA1 k * (bernsteinPolynomial ℝ 6 k).eval x =
        1 + 15 * x ^ 4 * (1 - x) ^ 2 + 6 * x ^ 5 * (1 - x) + x ^ 6 := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, hb_eval, wA1]
      norm_num [Nat.choose]; ring
    rw [hval] at hstep
    have hp4 : x ^ 4 ≤ (26 / 100 : ℝ) ^ 4 := pow_le_pow_left₀ hx0 hx26 4
    have hp5 : x ^ 5 ≤ (26 / 100 : ℝ) ^ 5 := pow_le_pow_left₀ hx0 hx26 5
    have hp6 : x ^ 6 ≤ (26 / 100 : ℝ) ^ 6 := pow_le_pow_left₀ hx0 hx26 6
    have h1x2 : (1 - x) ^ 2 ≤ 1 := by simpa using pow_le_pow_left₀ h1x_nn h1x_le1 2
    have h1 : 15 * x ^ 4 * (1 - x) ^ 2 ≤ 15 * (26 / 100 : ℝ) ^ 4 * 1 :=
      mul_le_mul (by linarith) h1x2 (sq_nonneg _) (by positivity)
    have h2 : 6 * x ^ 5 * (1 - x) ≤ 6 * (26 / 100 : ℝ) ^ 5 * 1 :=
      mul_le_mul (by linarith) h1x_le1 h1x_nn (by positivity)
    have hnum : 1 + 15 * (26 / 100 : ℝ) ^ 4 * 1 + 6 * (26 / 100 : ℝ) ^ 5 * 1 +
        (26 / 100 : ℝ) ^ 6 < 6355 / 5832 := by norm_num
    exact hstep.trans ((by linarith : _ ≤ (6355 / 5832 : ℝ)).trans rational_lt_sikkemaConst.le)
  · have hc4_1 := hc_node_ge 4 (by norm_num; linarith) (by norm_num; exact hxA2BC)
    rcases le_or_gt x (1 / Real.sqrt 6) with hxA2 | hxBC
    · have hc0_1 := hc0_of_le hxA2
      have hx41 : x ≤ 41 / 100 := hxA2.trans (by rw [div_le_iff₀ hs6_pos]; linarith)
      let wA2 : ℕ → ℝ := fun k ↦ if 5 ≤ k then 1 else 0
      have hstep := hexpand_step wA2 fun k hk ↦ by
        rw [Nat.cast_ofNat]
        fin_cases hk <;> dsimp [wA2] <;> norm_num at hc0_1 hc1 hc2 hc3 hc4_1 hc5_2 hc6_2 ⊢ <;>
          linarith
      have hval : 1 + ∑ k ∈ range 7, wA2 k * (bernsteinPolynomial ℝ 6 k).eval x =
          1 + 6 * x ^ 5 * (1 - x) + x ^ 6 := by
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, hb_eval, wA2]
        norm_num [Nat.choose]; ring
      rw [hval] at hstep
      have hp5 : x ^ 5 ≤ (41 / 100 : ℝ) ^ 5 := pow_le_pow_left₀ hx0 hx41 5
      have hp6 : x ^ 6 ≤ (41 / 100 : ℝ) ^ 6 := pow_le_pow_left₀ hx0 hx41 6
      have h1 : 6 * x ^ 5 * (1 - x) ≤ 6 * (41 / 100 : ℝ) ^ 5 * 1 :=
        mul_le_mul (by linarith) h1x_le1 h1x_nn (by positivity)
      have hnum : 1 + 6 * (41 / 100 : ℝ) ^ 5 * 1 + (41 / 100 : ℝ) ^ 6 < 6355 / 5832 := by norm_num
      exact hstep.trans ((by linarith : _ ≤ (6355 / 5832 : ℝ)).trans rational_lt_sikkemaConst.le)
    · rcases le_or_gt x ((5 - Real.sqrt 6) / 6) with hxB | hxC
      · let wB : ℕ → ℝ := fun k ↦ if k = 0 ∨ 5 ≤ k then 1 else 0
        have hstep := hexpand_step wB fun k hk ↦ by
          rw [Nat.cast_ofNat]
          fin_cases hk <;> dsimp [wB] <;> norm_num at hc0_2 hc1 hc2 hc3 hc4_1 hc5_2 hc6_2 ⊢ <;>
            linarith
        have hval : 1 + ∑ k ∈ range 7, wB k * (bernsteinPolynomial ℝ 6 k).eval x =
            1 + (1 - x) ^ 6 + 6 * x ^ 5 * (1 - x) + x ^ 6 := by
          simp only [Finset.sum_range_succ, Finset.sum_range_zero, hb_eval, wB]
          norm_num [Nat.choose]; ring
        rw [hval] at hstep
        have hx408 : 408 / 1000 ≤ x :=
          (show (408 / 1000 : ℝ) < 1 / Real.sqrt 6 by rw [lt_div_iff₀ hs6_pos]; linarith).le.trans
            hxBC.le
        have hgB_le := sikkema_poly_six_monotoneOn ⟨hx408, hxB⟩ ⟨by linarith, le_rfl⟩ hxB
        exact hstep.trans (hgB_le.trans sikkema_poly_six_eval_extremizer.le)
      · have hc5_1 := hc_node_ge 5 (by norm_num; linarith) (by norm_num; exact hxC.le)
        let wC : ℕ → ℝ := fun k ↦ if k = 0 ∨ k = 6 then 1 else 0
        have hstep := hexpand_step wC fun k hk ↦ by
          rw [Nat.cast_ofNat]
          fin_cases hk <;> dsimp [wC] <;> norm_num at hc0_2 hc1 hc2 hc3 hc4_1 hc5_1 hc6_2 ⊢ <;>
            linarith
        have hval : 1 + ∑ k ∈ range 7, wC k * (bernsteinPolynomial ℝ 6 k).eval x =
            1 + (1 - x) ^ 6 + x ^ 6 := by
          simp only [Finset.sum_range_succ, Finset.sum_range_zero, hb_eval, wC]
          norm_num [Nat.choose]; ring
        rw [hval] at hstep
        have h1x_le : (1 - x) ^ 6 ≤ (3 / 5 : ℝ) ^ 6 :=
          pow_le_pow_left₀ h1x_nn (by linarith) 6
        have hx6_le : x ^ 6 ≤ (1 / 2 : ℝ) ^ 6 := pow_le_pow_left₀ hx0 hxH 6
        have hnum : 1 + (3 / 5 : ℝ) ^ 6 + (1 / 2 : ℝ) ^ 6 < 6355 / 5832 := by norm_num
        exact hstep.trans ((by linarith : _ ≤ (6355 / 5832 : ℝ)).trans rational_lt_sikkemaConst.le)

/-- For every $1 \le n \le 35$ and $x \in [21 / 100, 1 / 2]$, $S_n(x) \le \kappa_{\mathrm{Sik}}$.
-/
theorem bernsteinStepSum_le_sikkemaConst_of_le_35 {n : ℕ} (hn1 : 1 ≤ n) (hn35 : n ≤ 35)
    {x : ℝ} (hxL : 21 / 100 ≤ x) (hxH : x ≤ 1 / 2) :
    bernsteinStepSum n x ≤ sikkemaConst := by
  by_cases h6 : n = 6
  · subst h6; exact bernsteinStepSum_six_le_sikkemaConst hxL hxH
  · exact bernsteinStepSum_le_sikkemaConst_of_le_35_ne_six hn1 hn35 h6 hxL hxH

end SmallDegreesAndCertificates

end Polynomial
