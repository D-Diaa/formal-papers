module

public import Mathlib.Dynamics.FixedPoints.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Real

import Mathlib.Analysis.PSeries

/-!
# Matkowski–Rus Comparison Functions, Matkowski's Theorem, and Comparison Series

This module develops Matkowski–Rus comparison functions on $[0, \infty)$, canonical linear,
rational, and discontinuous piecewise linear comparison models, Matkowski $\varphi$-contractions
and Matkowski's fixed-point theorem on complete metric spaces, nonlinear non-Banach contraction
witnesses, and Berinde $(c)$-comparison functions together with the analytical properties of their
full and tail comparison series.

## Main declarations

- `IsComparisonFunction`, `ratComparison`, `piecewiseLinearComparison`: Matkowski–Rus comparison
  functions and canonical linear, rational, and piecewise linear models.
- `IsPhiContraction`, `IsPhiContraction.cauchySeq_iterate`,
  `IsPhiContraction.existsUnique_fixedPt`, `IsPhiContraction.fixedPoint`,
  `IsPhiContraction.tendsto_iterate`, `absDivMap`: Matkowski $\varphi$-contractions, Matkowski's
  fixed-point theorem, and the nonlinear non-Banach witness $x \mapsto |x| / (|x| + 1)$.
- `IsCComparisonFunction`, `summable_of_eventually_le_mul_add`, `comparisonSeriesFull`,
  `comparisonSeriesTail`, `IsCComparisonFunction.strictMonoOn_comparisonSeriesFull`,
  `IsCComparisonFunction.tendsto_comparisonSeriesFull_nhdsWithin_zero`: Berinde $(c)$-comparison
  functions, ratio-perturbation summability test, and comparison series properties.
-/

@[expose] public section

section ComparisonFunctions

open Set Filter

variable {φ : ℝ → ℝ}

/-- A real function $\varphi : \mathbb{R} \to \mathbb{R}$ is a *Matkowski–Rus comparison
function* if it maps $[0, \infty)$ into $[0, \infty)$, is nondecreasing on $[0, \infty)$, and
its iterates $\varphi^{[n]}(t)$ converge to $0$ as $n \to \infty$ for every $t > 0$. -/
def IsComparisonFunction (φ : ℝ → ℝ) : Prop :=
  MapsTo φ (Ici 0) (Ici 0) ∧ MonotoneOn φ (Ici 0) ∧
    ∀ t > 0, Tendsto (fun n ↦ (φ^[n]) t) atTop (nhds 0)

/-- Unfolding identity for `IsComparisonFunction φ`. -/
lemma isComparisonFunction_def (φ : ℝ → ℝ) :
    IsComparisonFunction φ = (MapsTo φ (Ici 0) (Ici 0) ∧ MonotoneOn φ (Ici 0) ∧
      ∀ t > 0, Tendsto (fun n ↦ (φ^[n]) t) atTop (nhds 0)) := rfl

/-- Unfolding characterization of `IsComparisonFunction φ`. -/
@[grind =]
lemma isComparisonFunction_iff : IsComparisonFunction φ ↔
    MapsTo φ (Ici 0) (Ici 0) ∧ MonotoneOn φ (Ici 0) ∧
      ∀ t > 0, Tendsto (fun n ↦ (φ^[n]) t) atTop (nhds 0) := Iff.rfl

/-- Every Matkowski–Rus comparison function maps $[0, \infty)$ into $[0, \infty)$. -/
lemma IsComparisonFunction.mapsTo (hφ : IsComparisonFunction φ) :
    MapsTo φ (Ici 0) (Ici 0) := hφ.1

/-- Every Matkowski–Rus comparison function is nondecreasing on $[0, \infty)$. -/
lemma IsComparisonFunction.monotoneOn (hφ : IsComparisonFunction φ) :
    MonotoneOn φ (Ici 0) := hφ.2.1

/-- Iterates of a Matkowski–Rus comparison function at any $t > 0$ converge to $0$. -/
lemma IsComparisonFunction.tendsto_iterate_of_pos (hφ : IsComparisonFunction φ) {t : ℝ}
    (ht : 0 < t) : Tendsto (fun n ↦ (φ^[n]) t) atTop (nhds 0) := hφ.2.2 t ht

private lemma monotoneOn_iterate_Ici_zero (hmaps : MapsTo φ (Ici 0) (Ici 0))
    (hmono : MonotoneOn φ (Ici 0)) (n : ℕ) : MonotoneOn (φ^[n]) (Ici 0) := by
  induction n with
  | zero => exact monotoneOn_id
  | succ k ih =>
    intro x hx y hy hxy
    simp only [Function.iterate_succ_apply']
    exact hmono (hmaps.iterate k hx) (hmaps.iterate k hy) (ih hx hy hxy)

private lemma eqOn_iterate_Ici_zero {φ₁ φ₂ : ℝ → ℝ} (hmaps : MapsTo φ₁ (Ici 0) (Ici 0))
    (heq : EqOn φ₁ φ₂ (Ici 0)) (n : ℕ) : EqOn (φ₁^[n]) (φ₂^[n]) (Ici 0) := by
  induction n with
  | zero => intro _ _; rfl
  | succ k ih =>
    intro x hx
    simp only [Function.iterate_succ_apply', ← ih hx]
    exact heq (hmaps.iterate k hx)

/-- Congruence of `IsComparisonFunction` under pointwise agreement on $[0, \infty)$. -/
theorem IsComparisonFunction.congr {φ₁ φ₂ : ℝ → ℝ} (hφ : IsComparisonFunction φ₁)
    (heq : EqOn φ₁ φ₂ (Ici 0)) : IsComparisonFunction φ₂ := by
  refine ⟨hφ.1.congr heq, hφ.2.1.congr heq, fun t ht ↦ ?_⟩
  have hiter : (fun n ↦ (φ₂^[n]) t) = fun n ↦ (φ₁^[n]) t :=
    funext fun n ↦ (eqOn_iterate_Ici_zero hφ.1 heq n (le_of_lt ht)).symm
  exact hiter ▸ hφ.2.2 t ht

/-- Two real functions agreeing on $[0, \infty)$ satisfy `IsComparisonFunction` simultaneously. -/
theorem isComparisonFunction_congr {φ₁ φ₂ : ℝ → ℝ} (heq : EqOn φ₁ φ₂ (Ici 0)) :
    IsComparisonFunction φ₁ ↔ IsComparisonFunction φ₂ :=
  ⟨fun h ↦ h.congr heq, fun h ↦ h.congr heq.symm⟩

/-- Every Matkowski–Rus comparison function is nonnegative on $[0, \infty)$. -/
lemma IsComparisonFunction.apply_nonneg (hφ : IsComparisonFunction φ) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ φ t := hφ.1 ht

/-- Every iterate of a Matkowski–Rus comparison function maps $[0, \infty)$ into $[0, \infty)$. -/
theorem IsComparisonFunction.mapsTo_iterate (hφ : IsComparisonFunction φ) (n : ℕ) :
    MapsTo (φ^[n]) (Ici 0) (Ici 0) := hφ.1.iterate n

/-- Every iterate of a Matkowski–Rus comparison function is nonnegative on $[0, \infty)$. -/
theorem IsComparisonFunction.iterate_nonneg (hφ : IsComparisonFunction φ) (n : ℕ) {t : ℝ}
    (ht : 0 ≤ t) : 0 ≤ (φ^[n]) t := (hφ.1.iterate n) ht

/-- Every iterate of a Matkowski–Rus comparison function is nondecreasing on $[0, \infty)$. -/
theorem IsComparisonFunction.monotoneOn_iterate (hφ : IsComparisonFunction φ) (n : ℕ) :
    MonotoneOn (φ^[n]) (Ici 0) := monotoneOn_iterate_Ici_zero hφ.1 hφ.2.1 n

/-- Every Matkowski–Rus comparison function vanishes at $0$. -/
theorem IsComparisonFunction.map_zero (hφ : IsComparisonFunction φ) : φ 0 = 0 := by
  have h0 : 0 ≤ φ 0 := hφ.apply_nonneg le_rfl
  have hle_one : ∀ k : ℕ, φ 0 ≤ (φ^[k + 1]) 1 := fun k ↦ by
    refine le_trans ?_ (hφ.monotoneOn_iterate (k + 1) (le_refl 0) zero_le_one zero_le_one)
    induction k with
    | zero => simp
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      exact le_trans (hφ.2.1 le_rfl h0 h0) (hφ.2.1 h0 (hφ.iterate_nonneg (m + 1) le_rfl) ih)
  exact le_antisymm (ge_of_tendsto ((tendsto_add_atTop_iff_nat 1).mpr (hφ.2.2 1 zero_lt_one))
    (Eventually.of_forall hle_one)) h0

/-- Every iterate of a Matkowski–Rus comparison function vanishes at $0$. -/
theorem IsComparisonFunction.iterate_zero (hφ : IsComparisonFunction φ) (n : ℕ) :
    (φ^[n]) 0 = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => simp [Function.iterate_succ_apply', ih, hφ.map_zero]

/-- Iterates of a Matkowski–Rus comparison function at any $t \ge 0$ converge to $0$. -/
lemma IsComparisonFunction.tendsto_iterate_of_nonneg (hφ : IsComparisonFunction φ) {t : ℝ}
    (ht : 0 ≤ t) : Tendsto (fun n ↦ (φ^[n]) t) atTop (nhds 0) :=
  ht.eq_or_lt.elim (fun h ↦ by simp [← h, hφ.iterate_zero]) (hφ.2.2 t)

/-- Characterization of Matkowski–Rus comparison functions with iterate convergence on all
$t \ge 0$. -/
theorem isComparisonFunction_iff_forall_nonneg : IsComparisonFunction φ ↔
    MapsTo φ (Ici 0) (Ici 0) ∧ MonotoneOn φ (Ici 0) ∧
      ∀ t ≥ 0, Tendsto (fun n ↦ (φ^[n]) t) atTop (nhds 0) :=
  ⟨fun hφ ↦ ⟨hφ.1, hφ.2.1, fun _ ht ↦ hφ.tendsto_iterate_of_nonneg ht⟩,
    fun ⟨hmaps, hmono, htend⟩ ↦ ⟨hmaps, hmono, fun t ht ↦ htend t (le_of_lt ht)⟩⟩

/-- Every Matkowski–Rus comparison function satisfies $\varphi(t) < t$ for all $t > 0$. -/
theorem IsComparisonFunction.apply_lt_self (hφ : IsComparisonFunction φ) {t : ℝ} (ht : 0 < t) :
    φ t < t := by
  by_contra hge
  have hle : t ≤ φ t := not_lt.mp hge
  have hiter : ∀ n : ℕ, t ≤ (φ^[n]) t := fun n ↦ by
    induction n with
    | zero => exact le_rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact le_trans hle (hφ.2.1 (le_of_lt ht) (hφ.iterate_nonneg k (le_of_lt ht)) ih)
  linarith [ge_of_tendsto (hφ.2.2 t ht) (Eventually.of_forall hiter)]

/-- Every Matkowski–Rus comparison function satisfies $\varphi(t) \le t$ for all $t \ge 0$. -/
theorem IsComparisonFunction.apply_le_self (hφ : IsComparisonFunction φ) {t : ℝ} (ht : 0 ≤ t) :
    φ t ≤ t :=
  ht.eq_or_lt.elim (fun h ↦ by simp [← h, hφ.map_zero]) (fun h ↦ (hφ.apply_lt_self h).le)

/-- Every iterate of a Matkowski–Rus comparison function satisfies $\varphi^{[n]}(t) \le t$ for all
$t \ge 0$ and $n \in \mathbb{N}$. -/
theorem IsComparisonFunction.iterate_le_self (hφ : IsComparisonFunction φ) (n : ℕ)
    {t : ℝ} (ht : 0 ≤ t) : (φ^[n]) t ≤ t := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact le_trans (hφ.apply_le_self (hφ.iterate_nonneg k ht)) ih

/-- Every Matkowski–Rus comparison function has right-hand limit $0$ at $0$ within $[0, \infty)$. -/
theorem IsComparisonFunction.tendsto_nhdsWithin_zero (hφ : IsComparisonFunction φ) :
    Tendsto φ (nhdsWithin 0 (Ici 0)) (nhds 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    continuousWithinAt_id.tendsto ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with t ht using hφ.apply_nonneg ht
  · filter_upwards [self_mem_nhdsWithin] with t ht using hφ.apply_le_self ht

/-- Every Matkowski–Rus comparison function has punctured right-hand limit
$\lim_{t \to 0^+} \varphi(t) = 0$. -/
theorem IsComparisonFunction.tendsto_nhdsWithin_Ioi_zero (hφ : IsComparisonFunction φ) :
    Tendsto φ (nhdsWithin 0 (Ioi 0)) (nhds 0) :=
  hφ.tendsto_nhdsWithin_zero.mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)

/-- The identity map on $\mathbb{R}$ is not a Matkowski–Rus comparison function. -/
theorem not_isComparisonFunction_id : ¬ IsComparisonFunction id := fun h ↦
  lt_irrefl (1 : ℝ) (h.apply_lt_self zero_lt_one)

/-- The constant map $t \mapsto 1$ on $\mathbb{R}$ is not a Matkowski–Rus comparison function. -/
theorem not_isComparisonFunction_const_one : ¬ IsComparisonFunction (fun _ ↦ (1 : ℝ)) := fun h ↦
  one_ne_zero h.map_zero

/-- Closed-form expression for the $n$-th iterate of the linear scaling map $s \mapsto c s$. -/
theorem const_mul_iterate (c : ℝ) (n : ℕ) (t : ℝ) : ((fun s ↦ c * s)^[n]) t = c ^ n * t := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    ring

/-- For every $c \in [0, 1)$, the linear map $t \mapsto c t$ is a Matkowski–Rus comparison
function. -/
theorem isComparisonFunction_const_mul {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) :
    IsComparisonFunction (fun t ↦ c * t) := by
  rw [isComparisonFunction_iff]
  refine ⟨fun t ht ↦ mul_nonneg hc0 ht, (monotone_id.const_mul hc0).monotoneOn (Ici 0),
    fun t _ ↦ ?_⟩
  simp only [const_mul_iterate]
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hc0 hc1).mul_const t

/-- The canonical rational nonlinear comparison function $\varphi_1(t) = t / (t + 1)$. -/
noncomputable def ratComparison (t : ℝ) : ℝ := t / (t + 1)

/-- Unfolding identity for `ratComparison`. -/
lemma ratComparison_def : ratComparison = fun t : ℝ ↦ t / (t + 1) := rfl

/-- Evaluation formula for `ratComparison t`. -/
@[simp, grind =]
lemma ratComparison_apply (t : ℝ) : ratComparison t = t / (t + 1) := rfl

/-- Closed-form expression for the $n$-th iterate of $\varphi_1(t) = t / (t + 1)$ on
$[0, \infty)$. -/
theorem ratComparison_iterate (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (ratComparison^[n]) t = t / ((n : ℝ) * t + 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, ratComparison_apply]
    have hden : (k : ℝ) * t + 1 ≠ 0 := by positivity
    field_simp
    push_cast
    ring

/-- The rational function $\varphi_1(t) = t / (t + 1)$ is a Matkowski–Rus comparison function. -/
theorem isComparisonFunction_ratComparison : IsComparisonFunction ratComparison := by
  refine ⟨fun t (ht : 0 ≤ t) ↦ by rw [mem_Ici, ratComparison_apply]; positivity, ?_, fun t ht ↦ ?_⟩
  · intro x (hx : 0 ≤ x) y (hy : 0 ≤ y) hxy
    rw [ratComparison_apply, ratComparison_apply, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  · have h_eq : (fun n : ℕ ↦ (ratComparison^[n]) t) = fun n : ℕ ↦ t / ((n : ℝ) * t + 1) :=
      funext fun n ↦ ratComparison_iterate n (le_of_lt ht)
    rw [h_eq]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      tendsto_one_div_atTop_nhds_zero_nat (Eventually.of_forall fun n ↦ by positivity) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    rw [div_le_div_iff₀ (by positivity) hn_pos]
    nlinarith

/-- Parametric piecewise linear comparison function $\varphi_{a,b}(t) = a t$ for $t \le 1$ and
$t - b$ for $t > 1$. -/
noncomputable def piecewiseLinearComparison (a b t : ℝ) : ℝ :=
  if t ≤ 1 then a * t else t - b

/-- Unfolding identity for `piecewiseLinearComparison a b`. -/
lemma piecewiseLinearComparison_def (a b : ℝ) :
    piecewiseLinearComparison a b = fun t ↦ if t ≤ 1 then a * t else t - b := rfl

/-- Evaluation formula for `piecewiseLinearComparison a b t`. -/
lemma piecewiseLinearComparison_apply (a b t : ℝ) :
    piecewiseLinearComparison a b t = if t ≤ 1 then a * t else t - b := rfl

/-- On $(-\infty, 1]$, `piecewiseLinearComparison a b` evaluates to $a t$. -/
@[simp, grind =]
lemma piecewiseLinearComparison_of_le_one {a b t : ℝ} (ht : t ≤ 1) :
    piecewiseLinearComparison a b t = a * t := by
  simp [piecewiseLinearComparison, ht]

/-- On $(1, \infty)$, `piecewiseLinearComparison a b` evaluates to $t - b$. -/
@[simp, grind =]
lemma piecewiseLinearComparison_of_gt_one {a b t : ℝ} (ht : 1 < t) :
    piecewiseLinearComparison a b t = t - b := by
  simp [piecewiseLinearComparison, not_le.mpr ht]

/-- For $a \ge 0$ and $a + b \le 1$, `piecewiseLinearComparison a b` maps $[0, \infty)$ into
$[0, \infty)$. -/
lemma mapsTo_piecewiseLinearComparison {a b : ℝ} (ha0 : 0 ≤ a) (hab : a + b ≤ 1) :
    MapsTo (piecewiseLinearComparison a b) (Ici 0) (Ici 0) := by
  intro t (ht : 0 ≤ t)
  by_cases h1 : t ≤ 1
  · rw [piecewiseLinearComparison_of_le_one h1]
    exact mul_nonneg ha0 ht
  · rw [mem_Ici, piecewiseLinearComparison_of_gt_one (not_le.mp h1)]
    linarith [not_le.mp h1]

/-- For $a \ge 0$ and $a + b \le 1$, `piecewiseLinearComparison a b` is monotone on $\mathbb{R}$. -/
lemma monotone_piecewiseLinearComparison {a b : ℝ} (ha0 : 0 ≤ a) (hab : a + b ≤ 1) :
    Monotone (piecewiseLinearComparison a b) := by
  intro x y hxy
  by_cases hx1 : x ≤ 1
  · rw [piecewiseLinearComparison_of_le_one hx1]
    by_cases hy1 : y ≤ 1
    · rw [piecewiseLinearComparison_of_le_one hy1]
      exact mul_le_mul_of_nonneg_left hxy ha0
    · rw [piecewiseLinearComparison_of_gt_one (not_le.mp hy1)]
      nlinarith [not_le.mp hy1]
  · have hxgt : 1 < x := not_le.mp hx1
    rw [piecewiseLinearComparison_of_gt_one hxgt,
      piecewiseLinearComparison_of_gt_one (lt_of_lt_of_le hxgt hxy)]
    linarith

/-- For $a \ge 0$ and $a + b \le 1$, `piecewiseLinearComparison a b` is monotone on $[0, \infty)$.
-/
lemma monotoneOn_piecewiseLinearComparison {a b : ℝ} (ha0 : 0 ≤ a) (hab : a + b ≤ 1) :
    MonotoneOn (piecewiseLinearComparison a b) (Ici 0) :=
  (monotone_piecewiseLinearComparison ha0 hab).monotoneOn (Ici 0)

/-- When $b > 0$, some iterate of `piecewiseLinearComparison a b` enters $(-\infty, 1]$. -/
lemma exists_iterate_piecewiseLinearComparison_le_one {a b : ℝ} (hb : 0 < b) (t : ℝ) :
    ∃ k₀ : ℕ, ((piecewiseLinearComparison a b)^[k₀]) t ≤ 1 := by
  obtain ⟨N, hN⟩ := exists_nat_gt (t / b)
  by_contra h_all
  push Not at h_all
  have hsub : ∀ k ≤ N, ((piecewiseLinearComparison a b)^[k]) t = t - (k : ℝ) * b := fun k hk ↦ by
    induction k with
    | zero => simp
    | succ m ih =>
      rw [Function.iterate_succ_apply', piecewiseLinearComparison_of_gt_one (h_all m),
        ih (Nat.le_of_succ_le hk)]
      push_cast
      ring
  linarith [hsub N le_rfl ▸ h_all N, (div_lt_iff₀ hb).mp hN]

/-- Once an iterate of `piecewiseLinearComparison a b` lies in $[0, 1]$, subsequent iterates decay
geometrically by factor $a$. -/
lemma iterate_piecewiseLinearComparison_add {a b t : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) {k₀ : ℕ}
    (ht0 : 0 ≤ ((piecewiseLinearComparison a b)^[k₀]) t)
    (ht1 : ((piecewiseLinearComparison a b)^[k₀]) t ≤ 1) (k : ℕ) :
    ((piecewiseLinearComparison a b)^[k₀ + k]) t =
      a ^ k * ((piecewiseLinearComparison a b)^[k₀]) t := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [← Nat.add_assoc, Function.iterate_succ_apply', ih]
    have hpow_le : a ^ m * ((piecewiseLinearComparison a b)^[k₀]) t ≤ 1 := by
      simpa using mul_le_mul (pow_le_one₀ ha0 (le_of_lt ha1)) ht1 ht0 zero_le_one
    rw [piecewiseLinearComparison_of_le_one hpow_le]
    ring

/-- For $0 \le a < 1$, $b > 0$, and $a + b \le 1$, $\varphi_{a,b}$ is a Matkowski–Rus comparison
function. -/
theorem isComparisonFunction_piecewiseLinearComparison {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1)
    (hb : 0 < b) (hab : a + b ≤ 1) : IsComparisonFunction (piecewiseLinearComparison a b) := by
  have hmaps := mapsTo_piecewiseLinearComparison ha0 hab
  refine ⟨hmaps, monotoneOn_piecewiseLinearComparison ha0 hab, fun t ht ↦ ?_⟩
  obtain ⟨k₀, hk₀⟩ := exists_iterate_piecewiseLinearComparison_le_one (a := a) hb t
  have hk₀_nn : 0 ≤ ((piecewiseLinearComparison a b)^[k₀]) t := (hmaps.iterate k₀) (le_of_lt ht)
  rw [← tendsto_add_atTop_iff_nat k₀]
  have h_eq : (fun k ↦ ((piecewiseLinearComparison a b)^[k + k₀]) t) =
      fun k ↦ a ^ k * ((piecewiseLinearComparison a b)^[k₀]) t :=
    funext fun k ↦ Nat.add_comm k k₀ ▸ iterate_piecewiseLinearComparison_add ha0 ha1 hk₀_nn hk₀ k
  rw [h_eq]
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one ha0 ha1).mul_const _

/-- The piecewise linear map $\varphi_{a,b}$ fails to be continuous at $1$ whenever $a + b \ne 1$.
-/
theorem not_continuousAt_piecewiseLinearComparison_one {a b : ℝ} (hne : a + b ≠ 1) :
    ¬ ContinuousAt (piecewiseLinearComparison a b) 1 := by
  intro hcont
  have hseq : Tendsto (fun n : ℕ ↦ (1 : ℝ) + 1 / ((n : ℝ) + 1)) atTop (nhds 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_one_div_add_atTop_nhds_zero_nat
  have hval : (fun n : ℕ ↦ piecewiseLinearComparison a b ((1 : ℝ) + 1 / ((n : ℝ) + 1))) =
      fun n : ℕ ↦ (1 - b) + 1 / ((n : ℝ) + 1) := funext fun n ↦ by
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    rw [piecewiseLinearComparison_of_gt_one (by linarith)]
    ring
  have ht1 : Tendsto (fun n : ℕ ↦ piecewiseLinearComparison a b ((1 : ℝ) + 1 / ((n : ℝ) + 1)))
      atTop (nhds a) := by
    have hc : Tendsto (fun n : ℕ ↦ piecewiseLinearComparison a b ((1 : ℝ) + 1 / ((n : ℝ) + 1)))
        atTop (nhds (piecewiseLinearComparison a b 1)) := hcont.tendsto.comp hseq
    rwa [piecewiseLinearComparison_of_le_one le_rfl, mul_one] at hc
  have ht2 : Tendsto (fun n : ℕ ↦ piecewiseLinearComparison a b ((1 : ℝ) + 1 / ((n : ℝ) + 1)))
      atTop (nhds (1 - b)) := by
    rw [hval]
    simpa using (tendsto_const_nhds (x := 1 - b)).add tendsto_one_div_add_atTop_nhds_zero_nat
  exact hne (by linarith [tendsto_nhds_unique ht1 ht2])

/-- When $a + b = 1$, the piecewise linear map $\varphi_{a,b}$ is continuous on $\mathbb{R}$. -/
theorem continuous_piecewiseLinearComparison_of_add_eq_one {a b : ℝ} (hab : a + b = 1) :
    Continuous (piecewiseLinearComparison a b) := by
  rw [piecewiseLinearComparison_def]
  refine Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const fun t ht ↦ ?_
  subst ht
  linarith

end ComparisonFunctions

section MatkowskiFixedPoint

open Set Filter Function

variable {X : Type*} {φ : ℝ → ℝ} {T : X → X}

/-- A self-mapping $T : X \to X$ on a pseudometric space is a *Matkowski $\varphi$-contraction*
if $\varphi$ is a Matkowski–Rus comparison function and $d(Tx, Ty) \le \varphi(d(x, y))$ for all
$x, y \in X$. -/
def IsPhiContraction [PseudoMetricSpace X] (φ : ℝ → ℝ) (T : X → X) : Prop :=
  IsComparisonFunction φ ∧ ∀ x y : X, dist (T x) (T y) ≤ φ (dist x y)

/-- Unfolding identity for `IsPhiContraction φ T`. -/
lemma isPhiContraction_def [PseudoMetricSpace X] (φ : ℝ → ℝ) (T : X → X) :
    IsPhiContraction φ T =
      (IsComparisonFunction φ ∧ ∀ x y : X, dist (T x) (T y) ≤ φ (dist x y)) := rfl

/-- Unfolding characterization of `IsPhiContraction φ T`. -/
@[grind =]
lemma isPhiContraction_iff [PseudoMetricSpace X] : IsPhiContraction φ T ↔
    IsComparisonFunction φ ∧ ∀ x y : X, dist (T x) (T y) ≤ φ (dist x y) := Iff.rfl

/-- The control function $\varphi$ of a Matkowski $\varphi$-contraction is a comparison function. -/
lemma IsPhiContraction.isComparisonFunction [PseudoMetricSpace X] (h : IsPhiContraction φ T) :
    IsComparisonFunction φ := h.1

/-- Distance contraction bound $d(Tx, Ty) \le \varphi(d(x, y))$ for a $\varphi$-contraction. -/
lemma IsPhiContraction.dist_le [PseudoMetricSpace X] (h : IsPhiContraction φ T) (x y : X) :
    dist (T x) (T y) ≤ φ (dist x y) := h.2 x y

/-- Every Matkowski $\varphi$-contraction is continuous (in fact $1$-Lipschitz). -/
lemma IsPhiContraction.continuous [PseudoMetricSpace X] (h : IsPhiContraction φ T) :
    Continuous T :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun x y ↦ by
    simpa using le_trans (h.2 x y) (h.1.apply_le_self dist_nonneg)).continuous

/-- Distances between iterates of any two points under a $\varphi$-contraction converge to $0$. -/
lemma IsPhiContraction.tendsto_dist_iterate [PseudoMetricSpace X] (h : IsPhiContraction φ T)
    (x y : X) : Tendsto (fun n ↦ dist (T^[n] x) (T^[n] y)) atTop (nhds 0) := by
  have hle : ∀ n, dist (T^[n] x) (T^[n] y) ≤ (φ^[n]) (dist x y) := fun n ↦ by
    induction n with
    | zero => simp
    | succ k ih =>
      simp only [Function.iterate_succ_apply']
      exact le_trans (h.2 _ _) (h.1.2.1 dist_nonneg (h.1.iterate_nonneg k dist_nonneg) ih)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (h.1.tendsto_iterate_of_nonneg dist_nonneg) (fun _ ↦ dist_nonneg) hle

/-- Every Picard orbit of a Matkowski $\varphi$-contraction on a pseudometric space is a Cauchy
sequence, without any continuity or summability assumption on $\varphi$. -/
theorem IsPhiContraction.cauchySeq_iterate [PseudoMetricSpace X] (h : IsPhiContraction φ T)
    (x₀ : X) : CauchySeq (fun n ↦ T^[n] x₀) := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  have hr : 0 < ε / 3 := by positivity
  have hδ : 0 < ε / 3 - φ (ε / 3) := sub_pos.mpr (h.1.apply_lt_self hr)
  have hstep : Tendsto (fun n ↦ dist (T^[n] x₀) (T (T^[n] x₀))) atTop (nhds 0) := by
    have heq : (fun n ↦ dist (T^[n] x₀) (T (T^[n] x₀))) =
        fun n ↦ dist (T^[n] x₀) (T^[n] (T x₀)) := funext fun n ↦ by
      rw [← Function.iterate_succ_apply' T n x₀, Function.iterate_succ_apply T n x₀]
    exact heq ▸ h.tendsto_dist_iterate x₀ (T x₀)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hstep (ε / 3 - φ (ε / 3)) hδ
  refine ⟨N, fun m hm n hn ↦ ?_⟩
  have hz : dist (T^[N] x₀) (T (T^[N] x₀)) ≤ ε / 3 - φ (ε / 3) :=
    le_of_lt (by simpa [Real.dist_eq, abs_of_nonneg dist_nonneg] using hN N le_rfl)
  have hball : MapsTo T (Metric.closedBall (T^[N] x₀) (ε / 3))
      (Metric.closedBall (T^[N] x₀) (ε / 3)) := fun w hw ↦ by
    rw [Metric.mem_closedBall, dist_comm] at hw ⊢
    calc dist (T^[N] x₀) (T w)
        ≤ dist (T^[N] x₀) (T (T^[N] x₀)) + dist (T (T^[N] x₀)) (T w) := dist_triangle _ _ _
      _ ≤ (ε / 3 - φ (ε / 3)) + φ (dist (T^[N] x₀) w) := add_le_add hz (h.2 _ _)
      _ ≤ (ε / 3 - φ (ε / 3)) + φ (ε / 3) :=
          add_le_add_right (h.1.2.1 dist_nonneg (le_of_lt hr) hw) _
      _ = ε / 3 := sub_add_cancel _ _
  have hmem : ∀ k ≥ N, dist (T^[k] x₀) (T^[N] x₀) ≤ ε / 3 := fun k hk ↦ by
    have hk_eq : T^[k] x₀ = T^[k - N] (T^[N] x₀) := by
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel hk]
    rw [← Metric.mem_closedBall, hk_eq]
    exact hball.iterate (k - N) (Metric.mem_closedBall_self (le_of_lt hr))
  calc dist (T^[m] x₀) (T^[n] x₀)
      ≤ dist (T^[m] x₀) (T^[N] x₀) + dist (T^[N] x₀) (T^[n] x₀) := dist_triangle _ _ _
    _ = dist (T^[m] x₀) (T^[N] x₀) + dist (T^[n] x₀) (T^[N] x₀) := by rw [dist_comm (T^[N] x₀)]
    _ ≤ ε / 3 + ε / 3 := add_le_add (hmem m hm) (hmem n hn)
    _ < ε := by linarith

/-- A Matkowski $\varphi$-contraction strictly decreases positive distances between distinct points.
-/
lemma IsPhiContraction.dist_lt_of_ne [MetricSpace X] (h : IsPhiContraction φ T) {x y : X}
    (hxy : x ≠ y) : dist (T x) (T y) < dist x y :=
  lt_of_le_of_lt (h.2 x y) (h.1.apply_lt_self (dist_pos.mpr hxy))

/-- **Matkowski's Fixed-Point Theorem**: every Matkowski $\varphi$-contraction $T : X \to X$ on a
nonempty complete metric space admits a unique fixed point $p \in X$, with no continuity or
summability assumption on $\varphi$. -/
theorem IsPhiContraction.existsUnique_fixedPt [MetricSpace X] [CompleteSpace X] [Nonempty X]
    (h : IsPhiContraction φ T) : ∃! p : X, IsFixedPt T p := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨p, hp⟩ := cauchySeq_tendsto_of_complete (h.cauchySeq_iterate x₀)
  have hfp : IsFixedPt T p := by
    have hc : Tendsto (fun n ↦ T (T^[n] x₀)) atTop (nhds (T p)) :=
      (h.continuous.tendsto p).comp hp
    have ht1 : Tendsto (fun n ↦ T^[n + 1] x₀) atTop (nhds (T p)) := by
      simpa only [Function.iterate_succ_apply'] using hc
    exact tendsto_nhds_unique ht1 ((tendsto_add_atTop_iff_nat 1).mpr hp)
  refine ⟨p, hfp, fun q hq ↦ ?_⟩
  by_contra hne
  have hlt := h.dist_lt_of_ne hne
  rw [hq.eq, hfp.eq] at hlt
  exact lt_irrefl _ hlt

/-- Distinguished fixed point of a Matkowski $\varphi$-contraction on a nonempty complete metric
space. -/
noncomputable def IsPhiContraction.fixedPoint [MetricSpace X] [CompleteSpace X] [Nonempty X]
    (h : IsPhiContraction φ T) : X := h.existsUnique_fixedPt.choose

/-- Unfolding identity for `IsPhiContraction.fixedPoint`. -/
lemma IsPhiContraction.fixedPoint_def [MetricSpace X] [CompleteSpace X] [Nonempty X]
    (h : IsPhiContraction φ T) : h.fixedPoint = h.existsUnique_fixedPt.choose := rfl

/-- `IsPhiContraction.fixedPoint` is fixed by $T$. -/
theorem IsPhiContraction.isFixedPt_fixedPoint [MetricSpace X] [CompleteSpace X] [Nonempty X]
    (h : IsPhiContraction φ T) : IsFixedPt T h.fixedPoint := h.existsUnique_fixedPt.choose_spec.1

/-- Uniqueness characterization of `IsPhiContraction.fixedPoint`. -/
theorem IsPhiContraction.eq_fixedPoint_of_isFixedPt [MetricSpace X] [CompleteSpace X] [Nonempty X]
    (h : IsPhiContraction φ T) {q : X} (hq : IsFixedPt T q) : q = h.fixedPoint :=
  h.existsUnique_fixedPt.choose_spec.2 q hq

/-- Every Picard orbit $n \mapsto T^{[n]}(x_0)$ of a Matkowski $\varphi$-contraction on a nonempty
complete metric space converges to `IsPhiContraction.fixedPoint`. -/
theorem IsPhiContraction.tendsto_iterate [MetricSpace X] [CompleteSpace X] [Nonempty X]
    (h : IsPhiContraction φ T) (x₀ : X) : Tendsto (fun n ↦ T^[n] x₀) atTop (nhds h.fixedPoint) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have heq : (fun n ↦ dist (T^[n] x₀) h.fixedPoint) =
      fun n ↦ dist (T^[n] x₀) (T^[n] h.fixedPoint) :=
    funext fun n ↦ by rw [h.isFixedPt_fixedPoint.iterate n]
  exact heq ▸ h.tendsto_dist_iterate x₀ h.fixedPoint

/-- Nonlinear self-map $T_1(x) = \lvert x \rvert / (\lvert x \rvert + 1)$ on $\mathbb{R}$ serving
as a canonical non-Banach Matkowski $\varphi$-contraction witness. -/
noncomputable def absDivMap (x : ℝ) : ℝ := |x| / (|x| + 1)

/-- Unfolding identity for `absDivMap`. -/
lemma absDivMap_def : absDivMap = fun x : ℝ ↦ |x| / (|x| + 1) := rfl

/-- Evaluation formula for `absDivMap x`. -/
@[simp, grind =]
lemma absDivMap_apply (x : ℝ) : absDivMap x = |x| / (|x| + 1) := rfl

/-- Rational distance contraction inequality for `absDivMap`:
$d(T_1(x), T_1(y)) \le d(x, y) / (d(x, y) + 1)$ for all $x, y \in \mathbb{R}$. -/
theorem dist_absDivMap_le (x y : ℝ) :
    dist (absDivMap x) (absDivMap y) ≤ dist x y / (dist x y + 1) := by
  have hdenx : 0 < |x| + 1 := by positivity
  have hdeny : 0 < |y| + 1 := by positivity
  have hdiff : dist (absDivMap x) (absDivMap y) =
      |(|x| - |y|)| / ((|x| + 1) * (|y| + 1)) := by
    rw [Real.dist_eq, absDivMap_apply, absDivMap_apply, div_sub_div _ _ hdenx.ne' hdeny.ne',
      abs_div, abs_of_pos (mul_pos hdenx hdeny)]
    congr 2
    ring
  rw [hdiff]
  have habs_le : |(|x| - |y|)| ≤ dist x y := Real.dist_eq x y ▸ abs_abs_sub_abs_le_abs_sub x y
  have hprod : |(|x| - |y|)| + 1 ≤ (|x| + 1) * (|y| + 1) := by
    have hsum : |(|x| - |y|)| ≤ |x| + |y| :=
      abs_le.mpr ⟨by linarith [abs_nonneg x, abs_nonneg y],
        by linarith [abs_nonneg x, abs_nonneg y]⟩
    nlinarith [abs_nonneg x, abs_nonneg y]
  exact le_trans (div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hprod)
    (isComparisonFunction_ratComparison.monotoneOn (abs_nonneg _) dist_nonneg habs_le)

/-- The nonlinear map $x \mapsto \lvert x \rvert / (\lvert x \rvert + 1)$ on $\mathbb{R}$ is a
Matkowski $\varphi$-contraction with comparison function $\varphi_1(t) = t / (t + 1)$. -/
theorem isPhiContraction_ratComparison_absDivMap : IsPhiContraction ratComparison absDivMap :=
  isPhiContraction_iff.mpr ⟨isComparisonFunction_ratComparison, dist_absDivMap_le⟩

/-- The nonlinear witness `absDivMap` is not a Banach linear contraction on $\mathbb{R}$ for any
constant $c < 1$. -/
theorem not_exists_lt_one_dist_absDivMap_le_mul :
    ¬ ∃ c < (1 : ℝ), ∀ x y : ℝ, dist (absDivMap x) (absDivMap y) ≤ c * dist x y := by
  rintro ⟨c, hc1, hle⟩
  have hc_ge : (1 / 2 : ℝ) ≤ c := by
    have h1 := hle 1 0
    norm_num [Real.dist_eq] at h1
    linarith
  have hc0 : 0 < c := by linarith
  have ht : 0 < (1 - c) / (2 * c) := by positivity
  have h2 := hle ((1 - c) / (2 * c)) 0
  simp only [absDivMap_apply, abs_of_pos ht, abs_zero, zero_div, Real.dist_eq, sub_zero] at h2
  rw [abs_of_pos (by positivity), div_le_iff₀ (by positivity)] at h2
  have hmul : c * ((1 - c) / (2 * c)) = (1 - c) / 2 := by field_simp
  nlinarith

/-- The identity map on $\mathbb{R}$ is not a Matkowski $\varphi$-contraction for any comparison
function $\varphi$. -/
theorem not_exists_isPhiContraction_id : ¬ ∃ φ, IsPhiContraction φ (id : ℝ → ℝ) :=
  fun ⟨_, h⟩ ↦ lt_irrefl _ (h.dist_lt_of_ne (zero_ne_one : (0 : ℝ) ≠ 1))

end MatkowskiFixedPoint

section BerindeCComparison

open Set Filter

variable {φ : ℝ → ℝ}

/-- A real function $\varphi : \mathbb{R} \to \mathbb{R}$ is a *Berinde $(c)$-comparison
function* if it maps $[0, \infty)$ into $[0, \infty)$, is nondecreasing on $[0, \infty)$, and
the iterate series $\sum_{k=0}^\infty \varphi^{[k]}(t)$ is summable for every $t \ge 0$. -/
def IsCComparisonFunction (φ : ℝ → ℝ) : Prop :=
  MapsTo φ (Ici 0) (Ici 0) ∧ MonotoneOn φ (Ici 0) ∧ ∀ t ≥ 0, Summable (fun k ↦ (φ^[k]) t)

/-- Unfolding identity for `IsCComparisonFunction φ`. -/
lemma isCComparisonFunction_def (φ : ℝ → ℝ) :
    IsCComparisonFunction φ = (MapsTo φ (Ici 0) (Ici 0) ∧ MonotoneOn φ (Ici 0) ∧
      ∀ t ≥ 0, Summable (fun k ↦ (φ^[k]) t)) := rfl

/-- Unfolding characterization of `IsCComparisonFunction φ`. -/
@[grind =]
lemma isCComparisonFunction_iff : IsCComparisonFunction φ ↔
    MapsTo φ (Ici 0) (Ici 0) ∧ MonotoneOn φ (Ici 0) ∧
      ∀ t ≥ 0, Summable (fun k ↦ (φ^[k]) t) := Iff.rfl

/-- Every Berinde $(c)$-comparison function maps $[0, \infty)$ into $[0, \infty)$. -/
lemma IsCComparisonFunction.mapsTo (hφ : IsCComparisonFunction φ) :
    MapsTo φ (Ici 0) (Ici 0) := hφ.1

/-- Every Berinde $(c)$-comparison function is nondecreasing on $[0, \infty)$. -/
lemma IsCComparisonFunction.monotoneOn (hφ : IsCComparisonFunction φ) :
    MonotoneOn φ (Ici 0) := hφ.2.1

/-- The iterate series $\sum_{k=0}^\infty \varphi^{[k]}(t)$ is summable for every $t \ge 0$. -/
lemma IsCComparisonFunction.summable_iterate (hφ : IsCComparisonFunction φ) {t : ℝ} (ht : 0 ≤ t) :
    Summable (fun k ↦ (φ^[k]) t) := hφ.2.2 t ht

/-- Every Berinde $(c)$-comparison function is a Matkowski–Rus comparison function. -/
theorem IsCComparisonFunction.isComparisonFunction (hφ : IsCComparisonFunction φ) :
    IsComparisonFunction φ :=
  ⟨hφ.1, hφ.2.1, fun _ ht ↦ (hφ.summable_iterate (le_of_lt ht)).tendsto_atTop_zero⟩

/-- Characterization of Berinde $(c)$-comparison functions via $\varphi(0) = 0$ and iterate
summability on $(0, \infty)$. -/
theorem isCComparisonFunction_iff_map_zero_pos : IsCComparisonFunction φ ↔
    MapsTo φ (Ici 0) (Ici 0) ∧ MonotoneOn φ (Ici 0) ∧ φ 0 = 0 ∧
      ∀ t > 0, Summable (fun k ↦ (φ^[k]) t) := by
  refine ⟨fun hφ ↦ ⟨hφ.1, hφ.2.1, hφ.isComparisonFunction.map_zero,
    fun _ ht ↦ hφ.summable_iterate (le_of_lt ht)⟩, fun ⟨hmaps, hmono, h0, hsum⟩ ↦
      ⟨hmaps, hmono, fun t ht ↦ ?_⟩⟩
  rcases eq_or_lt_of_le ht with rfl | hpos
  · have hzero : (fun k : ℕ ↦ (φ^[k]) 0) = fun _ ↦ 0 := funext fun k ↦ by
      induction k with
      | zero => rfl
      | succ m ih => simp [Function.iterate_succ_apply', ih, h0]
    exact hzero ▸ summable_zero
  · exact hsum t hpos

/-- Berinde's ratio-perturbation test: if a nonnegative sequence $(u_k)$ eventually satisfies
$u_{k+1} \le \delta u_k + v_k$ with $\delta < 1$ and $(v_k)$ nonnegative and summable, then
$(u_k)$ is summable. -/
theorem summable_of_eventually_le_mul_add {u v : ℕ → ℝ} (hu : ∀ k, 0 ≤ u k)
    (hv : ∀ k, 0 ≤ v k) (hsum_v : Summable v) {k₀ : ℕ} {δ : ℝ} (hδ1 : δ < 1)
    (hle : ∀ k ≥ k₀, u (k + 1) ≤ δ * u k + v k) : Summable u := by
  rw [← summable_nat_add_iff k₀]
  have h1δ : 0 < 1 - δ := sub_pos.mpr hδ1
  have hsum_vk : Summable (fun i ↦ v (i + k₀)) := (summable_nat_add_iff k₀).mpr hsum_v
  refine summable_of_sum_range_le (fun i ↦ hu (i + k₀))
    (c := (u k₀ + ∑' i, v (i + k₀)) / (1 - δ)) fun N ↦ ?_
  rw [le_div_iff₀ h1δ, mul_comm, Finset.mul_sum]
  have hstep : ∀ i ∈ Finset.range N,
      (1 - δ) * u (i + k₀) ≤ (u (i + k₀) - u (i + 1 + k₀)) + v (i + k₀) := fun i _ ↦ by
    have hi := hle (i + k₀) (Nat.le_add_left k₀ i)
    have heq : i + k₀ + 1 = i + 1 + k₀ := by omega
    rw [heq] at hi
    linarith
  calc ∑ i ∈ Finset.range N, (1 - δ) * u (i + k₀)
      ≤ ∑ i ∈ Finset.range N, ((u (i + k₀) - u (i + 1 + k₀)) + v (i + k₀)) :=
        Finset.sum_le_sum hstep
    _ = (u k₀ - u (N + k₀)) + ∑ i ∈ Finset.range N, v (i + k₀) := by
        rw [Finset.sum_add_distrib, Finset.sum_range_sub' (fun i ↦ u (i + k₀)) N, Nat.zero_add]
    _ ≤ u k₀ + ∑' i, v (i + k₀) :=
        add_le_add (sub_le_self _ (hu (N + k₀)))
          (hsum_vk.sum_le_tsum (Finset.range N) fun i _ ↦ hv (i + k₀))

/-- For $c \in [0, 1)$, the linear map $t \mapsto c t$ is a Berinde $(c)$-comparison function. -/
theorem isCComparisonFunction_const_mul {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) :
    IsCComparisonFunction (fun t ↦ c * t) := by
  rw [isCComparisonFunction_iff]
  refine ⟨fun t ht ↦ mul_nonneg hc0 ht, (monotone_id.const_mul hc0).monotoneOn (Ici 0),
    fun t _ ↦ ?_⟩
  simp only [const_mul_iterate]
  exact (summable_geometric_of_lt_one hc0 hc1).mul_right t

/-- For $0 \le a < 1$, $b > 0$, and $a + b \le 1$, the piecewise linear map $\varphi_{a,b}$ is a
Berinde $(c)$-comparison function. -/
theorem isCComparisonFunction_piecewiseLinearComparison {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1)
    (hb : 0 < b) (hab : a + b ≤ 1) : IsCComparisonFunction (piecewiseLinearComparison a b) := by
  have hmaps := mapsTo_piecewiseLinearComparison ha0 hab
  refine ⟨hmaps, monotoneOn_piecewiseLinearComparison ha0 hab, fun t ht ↦ ?_⟩
  obtain ⟨k₀, hk₀⟩ := exists_iterate_piecewiseLinearComparison_le_one (a := a) hb t
  have hk₀_nn : 0 ≤ ((piecewiseLinearComparison a b)^[k₀]) t := (hmaps.iterate k₀) ht
  refine summable_of_eventually_le_mul_add (k₀ := k₀)
    (fun k ↦ (hmaps.iterate k) ht) (fun _ ↦ le_rfl) summable_zero ha1 fun k hk ↦ ?_
  have hle1 : ((piecewiseLinearComparison a b)^[k]) t ≤ 1 := by
    have heq : k = k₀ + (k - k₀) := (Nat.add_sub_of_le hk).symm
    rw [heq, iterate_piecewiseLinearComparison_add ha0 ha1 hk₀_nn hk₀ (k - k₀)]
    simpa using mul_le_mul (pow_le_one₀ ha0 (le_of_lt ha1)) hk₀ hk₀_nn zero_le_one
  rw [Function.iterate_succ_apply', piecewiseLinearComparison_of_le_one hle1, add_zero]

/-- The sequence of iterates $\varphi_1^{[n]}(1) = 1 / (n + 1)$ of $\varphi_1(t) = t / (t + 1)$ is
not summable. -/
theorem not_summable_ratComparison_iterate_one :
    ¬ Summable (fun n : ℕ ↦ (ratComparison^[n]) 1) := by
  intro hsum
  have heq : (fun n : ℕ ↦ (ratComparison^[n]) 1) =
      (fun m : ℕ ↦ (m : ℝ)⁻¹) ∘ (fun n : ℕ ↦ n + 1) :=
    funext fun n ↦ by simp [ratComparison_iterate n zero_le_one, one_div]
  rw [heq] at hsum
  exact Real.not_summable_natCast_inv ((summable_nat_add_iff 1).mp hsum)

/-- The rational comparison function $\varphi_1(t) = t / (t + 1)$ is not a Berinde $(c)$-comparison
function. -/
theorem not_isCComparisonFunction_ratComparison : ¬ IsCComparisonFunction ratComparison := fun h ↦
  not_summable_ratComparison_iterate_one (h.summable_iterate zero_le_one)

/-- The identity map on $\mathbb{R}$ is not a Berinde $(c)$-comparison function. -/
theorem not_isCComparisonFunction_id : ¬ IsCComparisonFunction id := fun h ↦
  not_isComparisonFunction_id h.isComparisonFunction

/-- The full comparison series $S_\varphi(t) = \sum_{k=0}^\infty \varphi^{[k]}(t)$ associated with
$\varphi : \mathbb{R} \to \mathbb{R}$ (convergent for $t \ge 0$ when $\varphi$ is a Berinde
$(c)$-comparison function). -/
noncomputable def comparisonSeriesFull (φ : ℝ → ℝ) (t : ℝ) : ℝ := ∑' k : ℕ, (φ^[k]) t

/-- Unfolding identity for `comparisonSeriesFull φ`. -/
lemma comparisonSeriesFull_def (φ : ℝ → ℝ) :
    comparisonSeriesFull φ = fun t ↦ ∑' k : ℕ, (φ^[k]) t := rfl

/-- Evaluation formula for `comparisonSeriesFull φ t`. -/
lemma comparisonSeriesFull_apply (φ : ℝ → ℝ) (t : ℝ) :
    comparisonSeriesFull φ t = ∑' k : ℕ, (φ^[k]) t := rfl

/-- The tail comparison series $s_\varphi(t) = \sum_{k=0}^\infty \varphi^{[k+1]}(t)$ associated
with $\varphi : \mathbb{R} \to \mathbb{R}$ (convergent for $t \ge 0$ when $\varphi$ is a Berinde
$(c)$-comparison function). -/
noncomputable def comparisonSeriesTail (φ : ℝ → ℝ) (t : ℝ) : ℝ := ∑' k : ℕ, (φ^[k + 1]) t

/-- Unfolding identity for `comparisonSeriesTail φ`. -/
lemma comparisonSeriesTail_def (φ : ℝ → ℝ) :
    comparisonSeriesTail φ = fun t ↦ ∑' k : ℕ, (φ^[k + 1]) t := rfl

/-- Evaluation formula for `comparisonSeriesTail φ t`. -/
lemma comparisonSeriesTail_apply (φ : ℝ → ℝ) (t : ℝ) :
    comparisonSeriesTail φ t = ∑' k : ℕ, (φ^[k + 1]) t := rfl

/-- The shifted iterate series $\sum_{k=0}^\infty \varphi^{[k+1]}(t)$ is summable for $t \ge 0$. -/
lemma IsCComparisonFunction.summable_iterate_succ (hφ : IsCComparisonFunction φ) {t : ℝ}
    (ht : 0 ≤ t) : Summable (fun k ↦ (φ^[k + 1]) t) :=
  (summable_nat_add_iff 1).mpr (hφ.summable_iterate ht)

/-- Decomposition of the full comparison series: $S_\varphi(t) = t + s_\varphi(t)$ for $t \ge 0$.
-/
theorem IsCComparisonFunction.comparisonSeriesFull_eq_add_tail (hφ : IsCComparisonFunction φ)
    {t : ℝ} (ht : 0 ≤ t) : comparisonSeriesFull φ t = t + comparisonSeriesTail φ t :=
  (hφ.summable_iterate ht).tsum_eq_zero_add

/-- For a Berinde $(c)$-comparison function $\varphi$ and $t \ge 0$, the tail and full comparison
series satisfy $s_\varphi(t) = S_\varphi(\varphi(t))$. -/
theorem IsCComparisonFunction.comparisonSeriesTail_eq_full_apply (hφ : IsCComparisonFunction φ)
    {t : ℝ} (ht : 0 ≤ t) : comparisonSeriesTail φ t = comparisonSeriesFull φ (φ t) := by
  have hs₁ : HasSum (fun k ↦ (φ^[k + 1]) t) (comparisonSeriesTail φ t) :=
    (hφ.summable_iterate_succ ht).hasSum
  have hs₂ : HasSum (fun k ↦ (φ^[k]) (φ t)) (comparisonSeriesFull φ (φ t)) :=
    (hφ.summable_iterate (hφ.isComparisonFunction.apply_nonneg ht)).hasSum
  simp only [Function.iterate_succ_apply] at hs₁
  exact hs₁.unique hs₂

/-- The full comparison series $S_\varphi(t)$ is nonnegative for $t \ge 0$. -/
lemma IsCComparisonFunction.comparisonSeriesFull_nonneg (hφ : IsCComparisonFunction φ) {t : ℝ}
    (ht : 0 ≤ t) : 0 ≤ comparisonSeriesFull φ t :=
  tsum_nonneg fun k ↦ hφ.isComparisonFunction.iterate_nonneg k ht

/-- The tail comparison series $s_\varphi(t)$ is nonnegative for $t \ge 0$. -/
lemma IsCComparisonFunction.comparisonSeriesTail_nonneg (hφ : IsCComparisonFunction φ) {t : ℝ}
    (ht : 0 ≤ t) : 0 ≤ comparisonSeriesTail φ t :=
  tsum_nonneg fun k ↦ hφ.isComparisonFunction.iterate_nonneg (k + 1) ht

/-- The full comparison series vanishes at $0$: $S_\varphi(0) = 0$. -/
theorem IsCComparisonFunction.comparisonSeriesFull_zero (hφ : IsCComparisonFunction φ) :
    comparisonSeriesFull φ 0 = 0 := by
  simp [comparisonSeriesFull, hφ.isComparisonFunction.iterate_zero]

/-- The tail comparison series vanishes at $0$: $s_\varphi(0) = 0$. -/
theorem IsCComparisonFunction.comparisonSeriesTail_zero (hφ : IsCComparisonFunction φ) :
    comparisonSeriesTail φ 0 = 0 := by
  simp [comparisonSeriesTail, hφ.isComparisonFunction.iterate_zero]

/-- Monotonicity of the full comparison series $S_\varphi$ on $[0, \infty)$. -/
theorem IsCComparisonFunction.monotoneOn_comparisonSeriesFull (hφ : IsCComparisonFunction φ) :
    MonotoneOn (comparisonSeriesFull φ) (Ici 0) :=
  fun _ hx _ hy hxy ↦ (hφ.summable_iterate hx).tsum_le_tsum
    (fun k ↦ hφ.isComparisonFunction.monotoneOn_iterate k hx hy hxy) (hφ.summable_iterate hy)

/-- Monotonicity of the tail comparison series $s_\varphi$ on $[0, \infty)$. -/
theorem IsCComparisonFunction.monotoneOn_comparisonSeriesTail (hφ : IsCComparisonFunction φ) :
    MonotoneOn (comparisonSeriesTail φ) (Ici 0) :=
  fun _ hx _ hy hxy ↦ (hφ.summable_iterate_succ hx).tsum_le_tsum
    (fun k ↦ hφ.isComparisonFunction.monotoneOn_iterate (k + 1) hx hy hxy)
    (hφ.summable_iterate_succ hy)

/-- Strict monotonicity of the full comparison series $S_\varphi$ on $[0, \infty)$. -/
theorem IsCComparisonFunction.strictMonoOn_comparisonSeriesFull (hφ : IsCComparisonFunction φ) :
    StrictMonoOn (comparisonSeriesFull φ) (Ici 0) := by
  intro x hx y hy hxy
  rw [hφ.comparisonSeriesFull_eq_add_tail hx, hφ.comparisonSeriesFull_eq_add_tail hy]
  exact add_lt_add_of_lt_of_le hxy (hφ.monotoneOn_comparisonSeriesTail hx hy (le_of_lt hxy))

/-- Right-continuity of the tail comparison series $s_\varphi$ at $0$:
$\lim_{t \to 0^+} s_\varphi(t) = 0$. -/
theorem IsCComparisonFunction.tendsto_comparisonSeriesTail_nhdsWithin_zero
    (hφ : IsCComparisonFunction φ) :
    Tendsto (comparisonSeriesTail φ) (nhdsWithin 0 (Ici 0)) (nhds 0) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  have htail : Tendsto (fun N : ℕ ↦ ∑' k : ℕ, (φ^[k + N + 1]) 1) atTop (nhds 0) := by
    simpa only [Nat.add_assoc] using tendsto_sum_nat_add (fun k : ℕ ↦ (φ^[k + 1]) 1)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htail (ε / 2) (half_pos hε)
  have hN_lt : ∑' k : ℕ, (φ^[k + N + 1]) 1 < ε / 2 := by
    have h0 := hN N le_rfl
    have hnn : 0 ≤ ∑' k : ℕ, (φ^[k + N + 1]) 1 :=
      tsum_nonneg fun k ↦ hφ.isComparisonFunction.iterate_nonneg (k + N + 1) zero_le_one
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at h0
  refine ⟨min 1 (ε / (2 * ((N : ℝ) + 1))), by positivity, fun t ht hdist ↦ ?_⟩
  have ht0 : 0 ≤ t := ht
  have hdist' : t < min 1 (ε / (2 * ((N : ℝ) + 1))) := by
    simpa [Real.dist_eq, abs_of_nonneg ht0] using hdist
  have ht1 : t ≤ 1 := le_of_lt (lt_of_lt_of_le hdist' (min_le_left _ _))
  have ht_eps := lt_of_lt_of_le hdist' (min_le_right _ _)
  have hsplit : comparisonSeriesTail φ t =
      (∑ k ∈ Finset.range N, (φ^[k + 1]) t) + ∑' k : ℕ, (φ^[k + N + 1]) t := by
    simpa only [comparisonSeriesTail, Nat.add_assoc] using
      ((hφ.summable_iterate_succ ht0).sum_add_tsum_nat_add N).symm
  have hpref : ∑ k ∈ Finset.range N, (φ^[k + 1]) t < ε / 2 := by
    calc ∑ k ∈ Finset.range N, (φ^[k + 1]) t
        ≤ ∑ _k ∈ Finset.range N, t :=
          Finset.sum_le_sum fun k _ ↦ hφ.isComparisonFunction.iterate_le_self (k + 1) ht0
      _ = (N : ℝ) * t := by simp
      _ ≤ ((N : ℝ) + 1) * t := by nlinarith
      _ < ε / 2 := by
          have hpos : (0 : ℝ) < 2 * ((N : ℝ) + 1) := by positivity
          linarith [(lt_div_iff₀ hpos).mp ht_eps]
  have hs_t : Summable (fun k ↦ (φ^[k + N + 1]) t) := by
    simpa only [Nat.add_assoc] using (summable_nat_add_iff N).mpr (hφ.summable_iterate_succ ht0)
  have hs_1 : Summable (fun k ↦ (φ^[k + N + 1]) 1) := by
    simpa only [Nat.add_assoc] using
      (summable_nat_add_iff N).mpr (hφ.summable_iterate_succ zero_le_one)
  have hrem_le := hs_t.tsum_le_tsum
    (fun k ↦ hφ.isComparisonFunction.monotoneOn_iterate (k + N + 1) ht0 zero_le_one ht1) hs_1
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hφ.comparisonSeriesTail_nonneg ht0), hsplit]
  linarith

/-- Right-continuity of the full comparison series $S_\varphi$ at $0$:
$\lim_{t \to 0^+} S_\varphi(t) = 0$. -/
theorem IsCComparisonFunction.tendsto_comparisonSeriesFull_nhdsWithin_zero
    (hφ : IsCComparisonFunction φ) :
    Tendsto (comparisonSeriesFull φ) (nhdsWithin 0 (Ici 0)) (nhds 0) := by
  have heq : EqOn (fun t ↦ t + comparisonSeriesTail φ t) (comparisonSeriesFull φ) (Ici 0) :=
    fun t ht ↦ (hφ.comparisonSeriesFull_eq_add_tail ht).symm
  have htend : Tendsto (fun t ↦ t + comparisonSeriesTail φ t) (nhdsWithin 0 (Ici 0)) (nhds 0) := by
    simpa using continuousWithinAt_id.tendsto.add hφ.tendsto_comparisonSeriesTail_nhdsWithin_zero
  exact htend.congr' (eventuallyEq_nhdsWithin_iff.mpr (Eventually.of_forall heq))

end BerindeCComparison
