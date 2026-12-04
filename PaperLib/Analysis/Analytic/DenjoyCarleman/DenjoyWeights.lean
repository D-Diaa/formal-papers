/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Analytic.DenjoyCarleman.Weights

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Iterated Exponential/Logarithm Towers and Denjoy Weights

This module develops the iterated exponential and logarithm towers $E_k, L_k$, the continuous scale
of Denjoy weights $\mu_s$ ($s \ge 0$), exact two-sided tower bounds for $\eta_{a \mu_k}(m)$, the
sharp polynomial growth threshold $s \le 1$ for $\eta_{a \mu_s}(m)$, and the associated-function
growth properties $\omega_{M_s}(t) = o(t)$ and $\omega_{M_s}(2 t) = O(\omega_{M_s}(t))$ for $s > 0$.

## Main definitions

* **Exponential & logarithm towers**: `PaperLib.DenjoyCarleman.expTower`,
  `PaperLib.DenjoyCarleman.logTower`, `PaperLib.DenjoyCarleman.expTowerOne`.
* **Denjoy weights**: `PaperLib.DenjoyCarleman.denjoyWeight`.

## Main results

* **Exponential & logarithm towers**: `PaperLib.DenjoyCarleman.logTower_expTower`,
  `PaperLib.DenjoyCarleman.expTower_logTower`, `PaperLib.DenjoyCarleman.strictMono_expTower`,
  `PaperLib.DenjoyCarleman.hasDerivAt_logTower_mul_expTowerOne`.
* **Denjoy weights**: `PaperLib.DenjoyCarleman.denjoyWeight_zero`,
  `PaperLib.DenjoyCarleman.denjoyWeight_nat`,
  `PaperLib.DenjoyCarleman.isAdmissibleWeight_denjoyWeight`,
  `PaperLib.DenjoyCarleman.isQuasianalyticWeight_denjoyWeight`,
  `PaperLib.DenjoyCarleman.isAlmostIncreasingRoot_denjoyWeight`,
  `PaperLib.DenjoyCarleman.denjoyWeight_mono_left`.
* **Tower bounds & polynomial threshold**:
  `PaperLib.DenjoyCarleman.bangEta_denjoyWeight_nat_bounds`,
  `PaperLib.DenjoyCarleman.bangEta_denjoyWeight_zero_bounds`,
  `PaperLib.DenjoyCarleman.bangEta_denjoyWeight_one_bounds`,
  `PaperLib.DenjoyCarleman.bangEta_denjoyWeight_poly_bound_iff`.
* **Associated function growth**: `PaperLib.DenjoyCarleman.tendsto_denjoyWeight_div_atTop`,
  `PaperLib.DenjoyCarleman.tendsto_denjoyWeight_atTop`,
  `PaperLib.DenjoyCarleman.associatedFun_denjoyWeight_isLittleO_id`,
  `PaperLib.DenjoyCarleman.associatedFun_denjoyWeight_two_mul_isBigO`.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, Classics in
  Mathematics, Springer, 2003, doi:10.1007/978-3-642-61497-2.
* S. G. Krantz and H. R. Parks, *A Primer of Real Analytic Functions*, Birkhäuser, 2002,
  doi:10.1007/978-0-8176-8134-0.
* V. Thilliez, "On quasianalytic local rings", *Expositiones Mathematicae* 26 (2008), no. 1,
  1–23, doi:10.1016/j.exmath.2007.04.001.
* E. Bierstone and P. D. Milman, "Resolution of singularities in Denjoy–Carleman classes",
  *Selecta Mathematica* 10 (2004), 1–28, doi:10.1007/s00029-004-0327-0.
-/

public section

open Filter Finset Asymptotics

namespace PaperLib.DenjoyCarleman

/-! ### 1. Exponential and Logarithm Towers -/

/-- Iterated exponential tower: $E_0(x) = x$ and $E_{k+1}(x) = \exp(E_k(x))$. -/
@[expose] noncomputable def expTower : ℕ → ℝ → ℝ
  | 0, x => x
  | k + 1, x => Real.exp (expTower k x)

/-- Definitional unfolding of `expTower`. -/
lemma expTower_def (k : ℕ) (x : ℝ) :
    expTower k x = Nat.rec x (fun _ y ↦ Real.exp y) k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [expTower, ih]

@[simp, grind =]
lemma expTower_zero (x : ℝ) : expTower 0 x = x := rfl

@[simp, grind =]
lemma expTower_succ (k : ℕ) (x : ℝ) : expTower (k + 1) x = Real.exp (expTower k x) := rfl

/-- Iterated logarithm tower: $L_0(x) = x$ and $L_{k+1}(x) = \log(L_k(x))$. -/
@[expose] noncomputable def logTower : ℕ → ℝ → ℝ
  | 0, x => x
  | k + 1, x => Real.log (logTower k x)

/-- Definitional unfolding of `logTower`. -/
lemma logTower_def (k : ℕ) (x : ℝ) :
    logTower k x = Nat.rec x (fun _ y ↦ Real.log y) k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [logTower, ih]

@[simp, grind =]
lemma logTower_zero (x : ℝ) : logTower 0 x = x := rfl

@[simp, grind =]
lemma logTower_succ (k : ℕ) (x : ℝ) : logTower (k + 1) x = Real.log (logTower k x) := rfl

/-- The tower constant $e_k := E_k(1)$. -/
@[expose] noncomputable def expTowerOne (k : ℕ) : ℝ :=
  expTower k 1

/-- Definitional unfolding of `expTowerOne`. -/
lemma expTowerOne_def (k : ℕ) : expTowerOne k = expTower k 1 := rfl

@[simp, grind =]
lemma expTowerOne_zero : expTowerOne 0 = 1 := rfl

@[simp, grind =]
lemma expTowerOne_succ (k : ℕ) : expTowerOne (k + 1) = Real.exp (expTowerOne k) := rfl

lemma expTower_add (j k : ℕ) (x : ℝ) : expTower (j + k) x = expTower j (expTower k x) := by
  induction j with
  | zero => simp
  | succ j ih => simp [Nat.succ_add, expTower_succ, ih]

lemma expTower_succ_eq_comp (k : ℕ) (x : ℝ) : expTower (k + 1) x = expTower k (Real.exp x) := by
  rw [expTower_add k 1 x]; rfl

lemma logTower_add (j k : ℕ) (x : ℝ) : logTower (j + k) x = logTower j (logTower k x) := by
  induction j with
  | zero => simp
  | succ j ih => simp [Nat.succ_add, logTower_succ, ih]

/-- Left inverse identity $L_k(E_k(x)) = x$ for all $k \in \mathbb{N}$ and $x \in \mathbb{R}$. -/
@[simp, grind =]
theorem logTower_expTower (k : ℕ) (x : ℝ) : logTower k (expTower k x) = x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [logTower_succ, expTower_succ_eq_comp, ih, Real.log_exp]

lemma logTower_expTowerOne (k : ℕ) : logTower k (expTowerOne k) = 1 :=
  logTower_expTower k 1

lemma strictMono_expTower (k : ℕ) : StrictMono (expTower k) := by
  induction k with
  | zero => exact strictMono_id
  | succ k ih => exact Real.exp_strictMono.comp ih

lemma one_le_expTowerOne (k : ℕ) : 1 ≤ expTowerOne k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [expTowerOne_succ]
    linarith [Real.add_one_le_exp (expTowerOne k)]

lemma expTowerOne_pos (k : ℕ) : 0 < expTowerOne k :=
  lt_of_lt_of_le zero_lt_one (one_le_expTowerOne k)

lemma expTowerOne_mono : Monotone expTowerOne :=
  monotone_nat_of_le_succ fun k ↦ by
    rw [expTowerOne_succ]; linarith [Real.add_one_le_exp (expTowerOne k)]

lemma logTower_ge_of_expTower_le (k : ℕ) {x y : ℝ} (hxy : expTower k y ≤ x) :
    y ≤ logTower k x := by
  induction k generalizing x y with
  | zero => exact hxy
  | succ k ih =>
    rw [logTower_succ]
    rw [expTower_succ_eq_comp] at hxy
    have h1 := ih hxy
    have h2 : Real.log (Real.exp y) ≤ Real.log (logTower k x) :=
      Real.log_le_log (Real.exp_pos y) h1
    rwa [Real.log_exp] at h2

/-- Right inverse identity: $E_k(L_k(x)) = x$ whenever $E_k(y) \le x$ for some $y$. -/
theorem expTower_logTower (k : ℕ) {x y : ℝ} (hxy : expTower k y ≤ x) :
    expTower k (logTower k x) = x := by
  induction k generalizing x y with
  | zero => rfl
  | succ k ih =>
    rw [expTower_succ_eq_comp] at hxy
    have h1 : Real.exp y ≤ logTower k x := logTower_ge_of_expTower_le k hxy
    have hpos : 0 < logTower k x := lt_of_lt_of_le (Real.exp_pos y) h1
    rw [expTower_succ_eq_comp, logTower_succ, Real.exp_log hpos]
    exact ih hxy

/-- Monotonicity of $L_k$ on the valid domain $x \ge E_k(y)$ ($y \in \mathbb{R}$). -/
lemma logTower_le_logTower (k : ℕ) {x₁ x₂ y : ℝ} (hx₁ : expTower k y ≤ x₁) (hle : x₁ ≤ x₂) :
    logTower k x₁ ≤ logTower k x₂ := by
  induction k generalizing x₁ x₂ y with
  | zero => exact hle
  | succ k ih =>
    rw [expTower_succ_eq_comp] at hx₁
    have hpos : 0 < logTower k x₁ :=
      lt_of_lt_of_le (Real.exp_pos y) (logTower_ge_of_expTower_le k hx₁)
    rw [logTower_succ, logTower_succ]
    exact Real.log_le_log hpos (ih hx₁ hle)

/-- Strict monotonicity of $L_k$ on the valid domain $x_1 \ge E_k(y)$. -/
lemma logTower_lt_logTower (k : ℕ) {x₁ x₂ y : ℝ} (hx₁ : expTower k y ≤ x₁) (hlt : x₁ < x₂) :
    logTower k x₁ < logTower k x₂ := by
  induction k generalizing x₁ x₂ y with
  | zero => exact hlt
  | succ k ih =>
    rw [expTower_succ_eq_comp] at hx₁
    have hpos : 0 < logTower k x₁ :=
      lt_of_lt_of_le (Real.exp_pos y) (logTower_ge_of_expTower_le k hx₁)
    rw [logTower_succ, logTower_succ]
    exact Real.log_lt_log hpos (ih hx₁ hlt)

/-- Tower lower bound: for $r \le k$ and $t \ge 1$, $e_{k - r} \le L_r(e_k t)$, and in particular
$1 \le L_r(e_k t)$. -/
lemma expTowerOne_sub_le_logTower {k r : ℕ} (hrk : r ≤ k) {t : ℝ} (ht : 1 ≤ t) :
    expTowerOne (k - r) ≤ logTower r (expTowerOne k * t) := by
  have hk_eq : expTowerOne k = expTower r (expTowerOne (k - r)) := by
    rw [expTowerOne, expTowerOne, ← expTower_add, Nat.add_sub_of_le hrk]
  have hle : expTower r (expTowerOne (k - r)) ≤ expTowerOne k * t := by
    rw [← hk_eq]
    exact le_mul_of_one_le_right (expTowerOne_pos k).le ht
  exact logTower_ge_of_expTower_le r hle

lemma one_le_logTower_mul_expTowerOne {k r : ℕ} (hrk : r ≤ k) {t : ℝ} (ht : 1 ≤ t) :
    1 ≤ logTower r (expTowerOne k * t) :=
  le_trans (one_le_expTowerOne (k - r)) (expTowerOne_sub_le_logTower hrk ht)

lemma logTower_mul_expTowerOne_pos {k r : ℕ} (hrk : r ≤ k) {t : ℝ} (ht : 1 ≤ t) :
    0 < logTower r (expTowerOne k * t) :=
  lt_of_lt_of_le zero_lt_one (one_le_logTower_mul_expTowerOne hrk ht)

lemma logTower_succ_expTowerOne_eq_zero (k : ℕ) :
    logTower (k + 1) (expTowerOne k) = 0 := by
  rw [logTower_succ, logTower_expTowerOne, Real.log_one]

/-- Divergence of the iterated logarithm tower $L_k(t) \to +\infty$ as $t \to +\infty$. -/
lemma tendsto_logTower_atTop (k : ℕ) : Tendsto (logTower k) atTop atTop := by
  induction k with
  | zero => exact tendsto_id
  | succ k ih => exact Real.tendsto_log_atTop.comp ih

lemma tendsto_logTower_mul_atTop (k : ℕ) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun t : ℝ ↦ logTower k (c * t)) atTop atTop :=
  (tendsto_logTower_atTop k).comp (Tendsto.const_mul_atTop hc tendsto_id)

/-- Derivative formula for the iterated logarithm tower: for $t \ge 1$ and $k \in \mathbb{N}$,
$\frac{d}{dt} L_{k+1}(e_k t) = \bigl(t \prod_{r=1}^k L_r(e_k t)\bigr)^{-1}$. -/
theorem hasDerivAt_logTower_mul_expTowerOne (k : ℕ) {t : ℝ} (ht : 1 ≤ t) :
    HasDerivAt (fun x ↦ logTower (k + 1) (expTowerOne k * x))
      (1 / (t * ∏ r ∈ Finset.Icc 1 k, logTower r (expTowerOne k * t))) t := by
  have hgen : ∀ m : ℕ, m ≤ k →
      HasDerivAt (fun x ↦ logTower (m + 1) (expTowerOne k * x))
        (1 / (t * ∏ r ∈ Finset.Icc 1 m, logTower r (expTowerOne k * t))) t := by
    intro m hm
    induction m with
    | zero =>
      have hlin : HasDerivAt (fun x ↦ expTowerOne k * x) (expTowerOne k) t := by
        simpa using (hasDerivAt_id t).const_mul (expTowerOne k)
      have hlog := hlin.log (mul_ne_zero (expTowerOne_pos k).ne' (by linarith))
      have heq : expTowerOne k / (expTowerOne k * t) =
          1 / (t * ∏ r ∈ Finset.Icc 1 0, logTower r (expTowerOne k * t)) := by
        simp; field_simp [(expTowerOne_pos k).ne']
      simpa only [logTower_succ, logTower_zero, heq] using hlog
    | succ m ih =>
      have hprev := ih (Nat.le_of_succ_le hm)
      have hpos : 0 < logTower (m + 1) (expTowerOne k * t) :=
        logTower_mul_expTowerOne_pos hm ht
      have hlog := hprev.log hpos.ne'
      have hsub : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have heq : (1 / (t * ∏ r ∈ Finset.Icc 1 m, logTower r (expTowerOne k * t))) /
          logTower (m + 1) (expTowerOne k * t) =
          1 / (t * ∏ r ∈ Finset.Icc 1 (m + 1), logTower r (expTowerOne k * t)) := by
        rw [hsub, Finset.prod_insert (by simp)]; ring
      exact hlog.congr_deriv heq
  exact hgen k le_rfl

/-! ### 2. Denjoy Weights $\mu_s$ -/

/-- The Denjoy weight of order $s \ge 0$: setting $k = \lceil s \rceil_{\mathbb{N}}$ and
$\sigma = k - s \in [0, 1)$, $(\mu_0)_j = j$ for $k = 0$ and
$(\mu_s)_j = j \bigl(\prod_{r=1}^{k-1} L_r(e_k j)\bigr) (L_k(e_k j))^{1 - \sigma}$ for $k \ge 1$. -/
@[expose] noncomputable def denjoyWeight (s : ℝ) (j : ℕ) : ℝ :=
  let k := Nat.ceil s
  let σ := (k : ℝ) - s
  if k = 0 then (j : ℝ)
  else (j : ℝ) * (∏ r ∈ Finset.Ico 1 k, logTower r (expTowerOne k * j)) *
    (logTower k (expTowerOne k * j)) ^ (1 - σ)

/-- Definitional unfolding of `denjoyWeight`. -/
lemma denjoyWeight_def (s : ℝ) (j : ℕ) :
    denjoyWeight s j =
      if Nat.ceil s = 0 then (j : ℝ)
      else (j : ℝ) * (∏ r ∈ Finset.Ico 1 (Nat.ceil s),
        logTower r (expTowerOne (Nat.ceil s) * j)) *
        (logTower (Nat.ceil s) (expTowerOne (Nat.ceil s) * j)) ^ (1 - ((Nat.ceil s : ℝ) - s)) :=
  rfl

/-- At $s = 0$, the Denjoy weight reduces to the analytic weight $(\mu_0)_j = j$. -/
@[simp, grind =]
lemma denjoyWeight_zero (j : ℕ) : denjoyWeight 0 j = (j : ℝ) := by
  simp [denjoyWeight]

/-- At an integer order $s = k \in \mathbb{N}$,
$(\mu_k)_j = j \prod_{r=1}^k L_r(e_k j)$. -/
theorem denjoyWeight_nat (k j : ℕ) :
    denjoyWeight (k : ℝ) j = (j : ℝ) * ∏ r ∈ Finset.Icc 1 k, logTower r (expTowerOne k * j) := by
  cases k with
  | zero => simp [denjoyWeight]
  | succ k =>
    simp only [denjoyWeight, Nat.ceil_natCast, Nat.succ_ne_zero, ↓reduceIte, sub_self, sub_zero,
      Real.rpow_one]
    have hsub : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Ico 1 (k + 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hsub, Finset.prod_insert (by simp)]; ring

lemma denjoyWeight_one (j : ℕ) : denjoyWeight 1 j = (j : ℝ) * Real.log (Real.exp 1 * j) := by
  simpa [Finset.Icc_self, expTowerOne] using denjoyWeight_nat 1 j

private lemma logTower_mul_expTowerOne_mono {k r : ℕ} (hrk : r ≤ k) {t₁ t₂ : ℝ}
    (ht₁ : 1 ≤ t₁) (hle : t₁ ≤ t₂) :
    logTower r (expTowerOne k * t₁) ≤ logTower r (expTowerOne k * t₂) := by
  have hk_eq : expTowerOne k = expTower r (expTowerOne (k - r)) := by
    rw [expTowerOne, expTowerOne, ← expTower_add, Nat.add_sub_of_le hrk]
  have h1 : expTower r (expTowerOne (k - r)) ≤ expTowerOne k * t₁ := by
    rw [← hk_eq]; exact le_mul_of_one_le_right (expTowerOne_pos k).le ht₁
  exact logTower_le_logTower r h1 (mul_le_mul_of_nonneg_left hle (expTowerOne_pos k).le)

/-- For every $s \ge 0$, $j \mapsto (\mu_s)_j / j$ is nondecreasing on $j \ge 1$. -/
lemma denjoyWeight_div_mono {s : ℝ} (hs : 0 ≤ s) {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) :
    denjoyWeight s i / (i : ℝ) ≤ denjoyWeight s j / (j : ℝ) := by
  have hi0 : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr (by omega)
  have hj0 : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
  have hi1 : (1 : ℝ) ≤ (i : ℝ) := Nat.one_le_cast.mpr hi
  have hij' : (i : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hij
  simp only [denjoyWeight]
  set k := Nat.ceil s
  split_ifs with hk
  · rw [div_self hi0.ne', div_self hj0.ne']
  · have hexp_nonneg : 0 ≤ 1 - ((k : ℝ) - s) := by linarith [Nat.ceil_lt_add_one hs]
    have hsi : (i : ℝ) * (∏ r ∈ Finset.Ico 1 k, logTower r (expTowerOne k * i)) *
        (logTower k (expTowerOne k * i)) ^ (1 - ((k : ℝ) - s)) / (i : ℝ) =
        (∏ r ∈ Finset.Ico 1 k, logTower r (expTowerOne k * i)) *
          (logTower k (expTowerOne k * i)) ^ (1 - ((k : ℝ) - s)) := by field_simp [hi0.ne']
    have hsj : (j : ℝ) * (∏ r ∈ Finset.Ico 1 k, logTower r (expTowerOne k * j)) *
        (logTower k (expTowerOne k * j)) ^ (1 - ((k : ℝ) - s)) / (j : ℝ) =
        (∏ r ∈ Finset.Ico 1 k, logTower r (expTowerOne k * j)) *
          (logTower k (expTowerOne k * j)) ^ (1 - ((k : ℝ) - s)) := by field_simp [hj0.ne']
    rw [hsi, hsj]
    refine mul_le_mul ?_ ?_ (Real.rpow_nonneg (logTower_mul_expTowerOne_pos le_rfl hi1).le _) ?_
    · refine Finset.prod_le_prod₀
        (fun r hr ↦ (logTower_mul_expTowerOne_pos (Finset.mem_Ico.mp hr).2.le hi1).le)
        (fun r hr ↦ logTower_mul_expTowerOne_mono (Finset.mem_Ico.mp hr).2.le hi1 hij')
    · exact Real.rpow_le_rpow (logTower_mul_expTowerOne_pos le_rfl hi1).le
        (logTower_mul_expTowerOne_mono le_rfl hi1 hij') hexp_nonneg
    · exact Finset.prod_nonneg
        fun r hr ↦ (logTower_mul_expTowerOne_pos (Finset.mem_Ico.mp hr).2.le (hi1.trans hij')).le

/-- Every Denjoy weight $\mu_s$ ($s \ge 0$) is an admissible weight. -/
theorem isAdmissibleWeight_denjoyWeight {s : ℝ} (hs : 0 ≤ s) :
    IsAdmissibleWeight (denjoyWeight s) := by
  have hpos : ∀ j : ℕ, 1 ≤ j → 0 < denjoyWeight s j := by
    intro j hj
    have hj0 : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
    have hj1 : (1 : ℝ) ≤ (j : ℝ) := Nat.one_le_cast.mpr hj
    simp only [denjoyWeight]
    split_ifs
    · exact hj0
    · exact mul_pos (mul_pos hj0 (Finset.prod_pos fun r hr ↦
        logTower_mul_expTowerOne_pos (Finset.mem_Ico.mp hr).2.le hj1))
        (Real.rpow_pos_of_pos (logTower_mul_expTowerOne_pos le_rfl hj1) _)
  refine ⟨hpos, fun i j hi hij ↦ ?_⟩
  have hi0 : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr (by omega)
  have hj0 : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdiv := denjoyWeight_div_mono hs hi hij
  calc
    denjoyWeight s i = (denjoyWeight s i / (i : ℝ)) * (i : ℝ) := by field_simp [hi0.ne']
    _ ≤ (denjoyWeight s j / (j : ℝ)) * (j : ℝ) := mul_le_mul hdiv (Nat.cast_le.mpr hij) hi0.le
        (div_nonneg (hpos j (hi.trans hij)).le hj0.le)
    _ = denjoyWeight s j := by field_simp [hj0.ne']

/-- Every Denjoy weight $\mu_s$ ($s \ge 0$) has an increasing normalized root sequence ($H = 1$). -/
theorem isAlmostIncreasingRoot_denjoyWeight {s : ℝ} (hs : 0 ≤ s) :
    IsAlmostIncreasingRoot (denjoyWeight s) 1 :=
  isAlmostIncreasingRoot_one_of_monotone_div (isAdmissibleWeight_denjoyWeight hs)
    fun _ _ hi hij ↦ denjoyWeight_div_mono hs hi hij

private lemma denjoyWeight_le_ceil {s : ℝ} (hs : 0 ≤ s) {j : ℕ} (hj : 1 ≤ j) :
    denjoyWeight s j ≤ denjoyWeight (Nat.ceil s : ℝ) j := by
  have hj1 : (1 : ℝ) ≤ (j : ℝ) := Nat.one_le_cast.mpr hj
  generalize hceil : Nat.ceil s = k
  cases k with
  | zero =>
    have hs0 : s = 0 := le_antisymm (Nat.ceil_eq_zero.mp hceil) hs
    simp [hs0]
  | succ k =>
    rw [denjoyWeight_nat (k + 1) j, denjoyWeight]
    simp only [hceil, Nat.succ_ne_zero, ↓reduceIte]
    have hsub : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Ico 1 (k + 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hsub, Finset.prod_insert (by simp)]
    have hσ_nn : 0 ≤ ((k + 1 : ℕ) : ℝ) - s := sub_nonneg.mpr (hceil ▸ Nat.le_ceil s)
    have hL1 : 1 ≤ logTower (k + 1) (expTowerOne (k + 1) * j) :=
      one_le_logTower_mul_expTowerOne le_rfl hj1
    have hrpow : (logTower (k + 1) (expTowerOne (k + 1) * j)) ^ (1 - (((k + 1 : ℕ) : ℝ) - s)) ≤
        logTower (k + 1) (expTowerOne (k + 1) * j) := by
      conv_rhs => rw [← Real.rpow_one (logTower (k + 1) (expTowerOne (k + 1) * j))]
      exact Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
    have hprod_nn : 0 ≤ (j : ℝ) * ∏ r ∈ Finset.Ico 1 (k + 1),
        logTower r (expTowerOne (k + 1) * j) :=
      mul_nonneg (Nat.cast_nonneg j) (Finset.prod_nonneg fun r hr ↦
        (logTower_mul_expTowerOne_pos (Finset.mem_Ico.mp hr).2.le hj1).le)
    calc
      (j : ℝ) * (∏ r ∈ Finset.Ico 1 (k + 1), logTower r (expTowerOne (k + 1) * j)) *
          (logTower (k + 1) (expTowerOne (k + 1) * j)) ^ (1 - (((k + 1 : ℕ) : ℝ) - s))
          ≤ (j : ℝ) * (∏ r ∈ Finset.Ico 1 (k + 1), logTower r (expTowerOne (k + 1) * j)) *
            logTower (k + 1) (expTowerOne (k + 1) * j) :=
              mul_le_mul_of_nonneg_left hrpow hprod_nn
      _ = (j : ℝ) * (logTower (k + 1) (expTowerOne (k + 1) * j) *
            ∏ r ∈ Finset.Ico 1 (k + 1), logTower r (expTowerOne (k + 1) * j)) := by ring

private lemma prod_logTower_mono_order {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) {s : Finset ℕ}
    (hs : ∀ r ∈ s, r ≤ k₁) {j : ℕ} (hj : 1 ≤ j) :
    ∏ r ∈ s, logTower r (expTowerOne k₁ * j) ≤ ∏ r ∈ s, logTower r (expTowerOne k₂ * j) := by
  have hj1 : (1 : ℝ) ≤ (j : ℝ) := Nat.one_le_cast.mpr hj
  refine Finset.prod_le_prod₀ (fun r hr ↦ (logTower_mul_expTowerOne_pos (hs r hr) hj1).le)
    fun r hr ↦ ?_
  have hk_eq : expTowerOne k₁ = expTower r (expTowerOne (k₁ - r)) := by
    rw [expTowerOne, expTowerOne, ← expTower_add, Nat.add_sub_of_le (hs r hr)]
  have h1 : expTower r (expTowerOne (k₁ - r)) ≤ expTowerOne k₁ * j := by
    rw [← hk_eq]; exact le_mul_of_one_le_right (expTowerOne_pos k₁).le hj1
  exact logTower_le_logTower r h1
    (mul_le_mul_of_nonneg_right (expTowerOne_mono hk) (Nat.cast_nonneg j))

private lemma denjoyWeight_nat_mono {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) {j : ℕ} (hj : 1 ≤ j) :
    denjoyWeight (k₁ : ℝ) j ≤ denjoyWeight (k₂ : ℝ) j := by
  induction hk with
  | refl => exact le_rfl
  | @step m _ ih =>
    refine ih.trans ?_
    have hj1 : (1 : ℝ) ≤ (j : ℝ) := Nat.one_le_cast.mpr hj
    rw [denjoyWeight_nat m j, denjoyWeight_nat (m + 1) j]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg j)
    have hsub : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsub, Finset.prod_insert (by simp)]
    have hprod_le := prod_logTower_mono_order (s := Finset.Icc 1 m) (Nat.le_succ m)
      (fun r hr ↦ (Finset.mem_Icc.mp hr).2) hj
    have hprod_nn : 0 ≤ ∏ r ∈ Finset.Icc 1 m, logTower r (expTowerOne (m + 1) * j) :=
      Finset.prod_nonneg fun r hr ↦
        (logTower_mul_expTowerOne_pos (le_trans (Finset.mem_Icc.mp hr).2 (Nat.le_succ m)) hj1).le
    exact hprod_le.trans (le_mul_of_one_le_left hprod_nn
      (one_le_logTower_mul_expTowerOne le_rfl hj1))

private lemma denjoyWeight_nat_le_of_le {s : ℝ} (hs : 0 ≤ s) {k : ℕ}
    (hks : (k : ℝ) ≤ s) {j : ℕ} (hj : 1 ≤ j) :
    denjoyWeight (k : ℝ) j ≤ denjoyWeight s j := by
  have hj1 : (1 : ℝ) ≤ (j : ℝ) := Nat.one_le_cast.mpr hj
  generalize hceil : Nat.ceil s = m
  have hkm : k ≤ m := Nat.cast_le.mp (hks.trans (hceil ▸ Nat.le_ceil s))
  by_cases heq : k = m
  · have hsk : s = (k : ℝ) := le_antisymm (heq ▸ hceil ▸ Nat.le_ceil s) hks
    rw [hsk]
  · have hm_ne : m ≠ 0 := by omega
    refine (denjoyWeight_nat_mono (by omega : k ≤ m - 1) hj).trans ?_
    rw [denjoyWeight_nat (m - 1) j, denjoyWeight]
    simp only [hceil, hm_ne, ↓reduceIte]
    have hIcc : Finset.Icc 1 (m - 1) = Finset.Ico 1 m := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
    rw [hIcc]
    have hL_ge : 1 ≤ (logTower m (expTowerOne m * j)) ^ (1 - ((m : ℝ) - s)) :=
      Real.one_le_rpow (one_le_logTower_mul_expTowerOne le_rfl hj1)
        (by linarith [hceil ▸ Nat.ceil_lt_add_one hs])
    have hprod_le := prod_logTower_mono_order (s := Finset.Ico 1 m) (Nat.sub_le m 1)
      (fun r hr ↦ by have := (Finset.mem_Ico.mp hr).2; omega) hj
    have hprod_nn : 0 ≤ (j : ℝ) * ∏ r ∈ Finset.Ico 1 m, logTower r (expTowerOne m * j) :=
      mul_nonneg (Nat.cast_nonneg j) (Finset.prod_nonneg fun r hr ↦
        (logTower_mul_expTowerOne_pos (Finset.mem_Ico.mp hr).2.le hj1).le)
    exact (mul_le_mul_of_nonneg_left hprod_le (Nat.cast_nonneg j)).trans
      (le_mul_of_one_le_right hprod_nn hL_ge)

/-- Pointwise monotonicity of Denjoy weights in the order parameter $s$:
$0 \le s \le t \implies (\mu_s)_j \le (\mu_t)_j$ for all $j \ge 1$. -/
theorem denjoyWeight_mono_left {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) {j : ℕ} (hj : 1 ≤ j) :
    denjoyWeight s j ≤ denjoyWeight t j := by
  have ht : 0 ≤ t := hs.trans hst
  have hj1 : (1 : ℝ) ≤ (j : ℝ) := Nat.one_le_cast.mpr hj
  by_cases hceil : Nat.ceil s = Nat.ceil t
  · simp only [denjoyWeight, hceil]
    set k := Nat.ceil t
    split_ifs
    · exact le_rfl
    · refine mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le (one_le_logTower_mul_expTowerOne le_rfl hj1)
          (by linarith)) ?_
      exact mul_nonneg (Nat.cast_nonneg j) (Finset.prod_nonneg fun r hr ↦
        (logTower_mul_expTowerOne_pos (Finset.mem_Ico.mp hr).2.le hj1).le)
  · have hlt : Nat.ceil s < Nat.ceil t := lt_of_le_of_ne (Nat.ceil_mono hst) hceil
    have hks : (Nat.ceil s : ℝ) ≤ t := by
      have h1 : (Nat.ceil s : ℝ) ≤ ((Nat.ceil t - 1 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
      have h2 : ((Nat.ceil t - 1 : ℕ) : ℝ) + 1 = (Nat.ceil t : ℝ) := by
        rw [← Nat.cast_add_one, Nat.sub_add_cancel (by omega)]
      linarith [Nat.ceil_lt_add_one ht]
    exact (denjoyWeight_le_ceil hs hj).trans (denjoyWeight_nat_le_of_le ht hks hj)

/-! ### 3. Integral Comparison, Quasianalyticity, and Tower Bounds -/

private lemma antitone_deriv_logTower (k : ℕ) :
    AntitoneOn (fun t : ℝ ↦ 1 / (t * ∏ r ∈ Finset.Icc 1 k, logTower r (expTowerOne k * t)))
      (Set.Ici 1) := by
  intro t₁ ht₁ t₂ ht₂ hle
  have hpos1 : 0 < t₁ * ∏ r ∈ Finset.Icc 1 k, logTower r (expTowerOne k * t₁) :=
    mul_pos (by linarith [Set.mem_Ici.mp ht₁]) (Finset.prod_pos fun r hr ↦
      logTower_mul_expTowerOne_pos (Finset.mem_Icc.mp hr).2 ht₁)
  refine one_div_le_one_div_of_le hpos1 (mul_le_mul hle ?_
    (Finset.prod_nonneg fun r hr ↦ (logTower_mul_expTowerOne_pos (Finset.mem_Icc.mp hr).2 ht₁).le)
    (by linarith [Set.mem_Ici.mp ht₂]))
  exact Finset.prod_le_prod₀
    (fun r hr ↦ (logTower_mul_expTowerOne_pos (Finset.mem_Icc.mp hr).2 ht₁).le)
    (fun r hr ↦ logTower_mul_expTowerOne_mono (Finset.mem_Icc.mp hr).2 ht₁ hle)

private lemma concave_sum_bounds {g g' : ℝ → ℝ}
    (hderiv : ∀ t ≥ (1 : ℝ), HasDerivAt g (g' t) t)
    (hanti : AntitoneOn g' (Set.Ici 1)) (n : ℕ) (hn : 1 ≤ n) :
    g ((n + 1 : ℕ) : ℝ) - g 1 ≤ ∑ j ∈ Finset.Icc 1 n, g' (j : ℝ) ∧
      ∑ j ∈ Finset.Icc 1 n, g' (j : ℝ) ≤ g (n : ℝ) - g 1 + g' 1 := by
  have hmvt : ∀ a b : ℝ, 1 ≤ a → a < b →
      ∃ c ∈ Set.Ioo a b, g' c = (g b - g a) / (b - a) := by
    intro a b ha hab
    obtain ⟨c, hc, hmv⟩ := exists_deriv_eq_slope g hab
      (fun x hx ↦ (hderiv x (ha.trans hx.1)).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hderiv x (ha.trans hx.1.le)).differentiableAt.differentiableWithinAt)
    exact ⟨c, hc, by rwa [(hderiv c (ha.trans hc.1.le)).deriv] at hmv⟩
  have hstep_le : ∀ j : ℕ, 1 ≤ j → g ((j + 1 : ℕ) : ℝ) - g (j : ℝ) ≤ g' (j : ℝ) := by
    intro j hj
    have hj1 : (1 : ℝ) ≤ (j : ℝ) := Nat.one_le_cast.mpr hj
    obtain ⟨c, hc, hmv⟩ := hmvt (j : ℝ) ((j + 1 : ℕ) : ℝ) hj1 (by push_cast; linarith)
    rw [show ((j + 1 : ℕ) : ℝ) - (j : ℝ) = 1 by push_cast; ring, div_one] at hmv
    exact hmv ▸ hanti hj1 (hj1.trans hc.1.le) hc.1.le
  have hstep_ge : ∀ j : ℕ, 2 ≤ j → g' (j : ℝ) ≤ g (j : ℝ) - g ((j - 1 : ℕ) : ℝ) := by
    intro j hj
    have hj1 : (1 : ℝ) ≤ ((j - 1 : ℕ) : ℝ) := Nat.one_le_cast.mpr (by omega)
    have hlt : ((j - 1 : ℕ) : ℝ) < (j : ℝ) := Nat.cast_lt.mpr (by omega)
    obtain ⟨c, hc, hmv⟩ := hmvt ((j - 1 : ℕ) : ℝ) (j : ℝ) hj1 hlt
    have hsub : (j : ℝ) - ((j - 1 : ℕ) : ℝ) = 1 := by
      have hcast : ((j - 1 : ℕ) : ℝ) + 1 = (j : ℝ) := by exact_mod_cast (by omega : j - 1 + 1 = j)
      linarith
    rw [hsub, div_one] at hmv
    exact hmv ▸ hanti (hj1.trans hc.1.le) (hj1.trans hlt.le) hc.2.le
  induction n, hn using Nat.le_induction with
  | base =>
    simp only [Finset.Icc_self, Finset.sum_singleton, Nat.cast_one]
    exact ⟨by simpa using hstep_le 1 le_rfl, by linarith⟩
  | succ m hm ih =>
    have hsub : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsub, Finset.sum_insert (by simp)]
    have h1 := hstep_le (m + 1) (by omega)
    have h2 := hstep_ge (m + 1) (by omega)
    simp only [Nat.add_sub_cancel] at h2
    exact ⟨by linarith [ih.1], by linarith [ih.2]⟩

/-- Two-sided integral comparison for integer Denjoy weights:
$L_{k+1}(e_k(n+1)) \le \sum_{j=1}^n (\mu_k)_j^{-1} \le L_{k+1}(e_k n) + 1$ for all $n \ge 1$. -/
theorem sum_inv_denjoyWeight_nat_bounds (k : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    logTower (k + 1) (expTowerOne k * (n + 1 : ℝ)) ≤
        ∑ j ∈ Finset.Icc 1 n, (denjoyWeight (k : ℝ) j)⁻¹ ∧
      ∑ j ∈ Finset.Icc 1 n, (denjoyWeight (k : ℝ) j)⁻¹ ≤
        logTower (k + 1) (expTowerOne k * (n : ℝ)) + 1 := by
  let g : ℝ → ℝ := fun x ↦ logTower (k + 1) (expTowerOne k * x)
  let g' : ℝ → ℝ := fun t ↦ 1 / (t * ∏ r ∈ Finset.Icc 1 k, logTower r (expTowerOne k * t))
  have hb := concave_sum_bounds (g := g) (g' := g')
    (fun t ht ↦ hasDerivAt_logTower_mul_expTowerOne k ht) (antitone_deriv_logTower k) n hn
  have hsum_eq : ∑ j ∈ Finset.Icc 1 n, g' (j : ℝ) =
      ∑ j ∈ Finset.Icc 1 n, (denjoyWeight (k : ℝ) j)⁻¹ :=
    Finset.sum_congr rfl fun j _ ↦ by simp [g', denjoyWeight_nat, one_div]
  have hg1 : g 1 = 0 := by
    simp only [g, mul_one]; exact logTower_succ_expTowerOne_eq_zero k
  have hg'1 : g' 1 ≤ 1 := by
    simp only [g', one_mul, mul_one]
    have hprod_ge : 1 ≤ ∏ r ∈ Finset.Icc 1 k, logTower r (expTowerOne k) :=
      Finset.one_le_prod₀ fun r hr ↦ by
        simpa using one_le_logTower_mul_expTowerOne (Finset.mem_Icc.mp hr).2 le_rfl
    exact div_le_one_of_le₀ hprod_ge (by linarith)
  rw [hsum_eq, hg1, sub_zero] at hb
  exact ⟨by simpa [g] using hb.1, by linarith [hb.2]⟩

/-- Every Denjoy weight $\mu_s$ ($s \ge 0$) is quasianalytic. -/
theorem isQuasianalyticWeight_denjoyWeight {s : ℝ} (hs : 0 ≤ s) :
    IsQuasianalyticWeight (denjoyWeight s) := by
  have hadm := isAdmissibleWeight_denjoyWeight hs
  rw [isQuasianalyticWeight_iff_unbounded hadm]
  intro B
  set k := Nat.ceil s
  have htend : Tendsto (fun n : ℕ ↦ logTower (k + 1) (expTowerOne k * ((n + 1 : ℕ) : ℝ)))
      atTop atTop :=
    (tendsto_logTower_mul_atTop (k + 1) (expTowerOne_pos k)).comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  obtain ⟨N, hN⟩ := (htend.eventually_gt_atTop B).exists_forall_of_atTop
  set m := max N 1
  refine ⟨m, ?_⟩
  have hB : B < logTower (k + 1) (expTowerOne k * ((m : ℝ) + 1)) := by
    simpa [Nat.cast_add, Nat.cast_one] using hN m (le_max_left N 1)
  have hlow := (sum_inv_denjoyWeight_nat_bounds k (le_max_right N 1 : 1 ≤ m)).1
  have hcomp : ∑ j ∈ Finset.Icc 1 m, (denjoyWeight (k : ℝ) j)⁻¹ ≤
      ∑ j ∈ Finset.Icc 1 m, (denjoyWeight s j)⁻¹ :=
    Finset.sum_le_sum fun j hj ↦
      inv_anti₀ (hadm.pos (Finset.mem_Icc.mp hj).1)
        (denjoyWeight_le_ceil hs (Finset.mem_Icc.mp hj).1)
  linarith

private lemma sum_Icc_one_split (f : ℕ → ℝ) {m n : ℕ} (hmn : m ≤ n) :
    ∑ j ∈ Finset.Icc 1 n, f j =
      (∑ j ∈ Finset.Icc 1 m, f j) + ∑ j ∈ Finset.Icc (m + 1) n, f j := by
  rw [← Finset.sum_union]
  · congr 1; ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  · rw [Finset.disjoint_left]; intro x hx hy; simp only [Finset.mem_Icc] at hx hy; omega

/-- Two-sided tower bound for integer Denjoy weights: for all $k \in \mathbb{N}$, $m \ge 1$, and
$a > 0$, setting $f_k(a, m) = 2 a e + L_{k+1}(e_k(m + 1))$,
\[
  \frac{E_{k+1}(f_k(a, m) - 1)}{e_k} - 1
  \le \frac{1}{2} \eta_{a \mu_k}(m)
  \le \frac{E_{k+1}(f_k(a, m) + 1)}{e_k} - 1.
\] -/
theorem bangEta_denjoyWeight_nat_bounds (k : ℕ) {m : ℕ} (hm : 1 ≤ m) {a : ℝ} (ha : 0 < a) :
    expTower (k + 1) (2 * a * Real.exp 1 + logTower (k + 1) (expTowerOne k * (m + 1 : ℝ)) - 1) /
        expTowerOne k - 1 ≤
      ((bangEta (fun j ↦ a * denjoyWeight (k : ℝ) j) m : ℝ) / 2) ∧
    ((bangEta (fun j ↦ a * denjoyWeight (k : ℝ) j) m : ℝ) / 2) ≤
      expTower (k + 1) (2 * a * Real.exp 1 + logTower (k + 1) (expTowerOne k * (m + 1 : ℝ)) + 1) /
        expTowerOne k - 1 := by
  have hk_qa := isQuasianalyticWeight_denjoyWeight (Nat.cast_nonneg k)
  have h2a : 0 < 2 * a := by positivity
  have hba := isBangAdmissible_of_quasianalytic hk_qa (Real.exp_pos (m : ℝ)) h2a one_pos
  have heta_eq := bangEta_scale (denjoyWeight (k : ℝ)) ha (m : ℝ)
  set n := bangDegree (denjoyWeight (k : ℝ)) (Real.exp (m : ℝ)) (2 * a) 1 / 2
  have heven : bangEta (fun j ↦ a * denjoyWeight (k : ℝ) j) m = 2 * n := by
    rw [heta_eq]; exact bangDegree_even _ _ _ _
  have hhalf : ((bangEta (fun j ↦ a * denjoyWeight (k : ℝ) j) m : ℝ) / 2) = (n : ℝ) := by
    rw [heven, Nat.cast_mul, Nat.cast_ofNat]; ring
  rw [hhalf]
  have hchar := (bangDegree_eq_two_mul_iff hba n).mp (bangDegree_even _ _ _ _)
  rw [bangStartIndex_exp_one, Nat.ceil_natCast] at hchar
  obtain ⟨hmn, hsum_lt, hge_sum⟩ := hchar
  have hsplit_n := sum_Icc_one_split (fun j ↦ (denjoyWeight (k : ℝ) j)⁻¹) hmn
  have hsplit_n1 := sum_Icc_one_split (fun j ↦ (denjoyWeight (k : ℝ) j)⁻¹) (by omega : m ≤ n + 1)
  have hAm_bds := sum_inv_denjoyWeight_nat_bounds k hm
  have hAn_bds := sum_inv_denjoyWeight_nat_bounds k (le_trans hm hmn)
  have hAn1_bds := sum_inv_denjoyWeight_nat_bounds k (by omega : 1 ≤ n + 1)
  have hLm_le : logTower (k + 1) (expTowerOne k * (m : ℝ)) ≤
      logTower (k + 1) (expTowerOne k * (m + 1 : ℝ)) := by
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
    rw [logTower_succ, logTower_succ]
    exact Real.log_le_log (logTower_mul_expTowerOne_pos le_rfl hm1)
      (logTower_mul_expTowerOne_mono le_rfl hm1 (by linarith))
  have hL_n1_dom : expTower (k + 1) 0 ≤ expTowerOne k * ((n + 1 : ℕ) : ℝ) := by
    rw [expTower_succ_eq_comp, Real.exp_zero]
    exact le_mul_of_one_le_right (expTowerOne_pos k).le (by push_cast; linarith)
  have hEk_inv := expTower_logTower (k + 1) hL_n1_dom
  have hek_pos : 0 < expTowerOne k := expTowerOne_pos k
  constructor
  · have h1 : 2 * a * Real.exp 1 + logTower (k + 1) (expTowerOne k * (m + 1 : ℝ)) - 1 ≤
        logTower (k + 1) (expTowerOne k * ((n + 1 : ℕ) : ℝ)) := by
      linarith [hAm_bds.1, hge_sum, hsplit_n1, hAn1_bds.2]
    have h2 := (strictMono_expTower (k + 1)).monotone h1
    rw [hEk_inv] at h2
    have h3 : expTower (k + 1) (2 * a * Real.exp 1 +
        logTower (k + 1) (expTowerOne k * (m + 1 : ℝ)) - 1) / expTowerOne k ≤ (n : ℝ) + 1 := by
      rw [div_le_iff₀ hek_pos]; push_cast at h2; linarith
    linarith
  · have h1 : logTower (k + 1) (expTowerOne k * ((n + 1 : ℕ) : ℝ)) ≤
        2 * a * Real.exp 1 + logTower (k + 1) (expTowerOne k * (m + 1 : ℝ)) + 1 := by
      have hAn_low : logTower (k + 1) (expTowerOne k * ((n + 1 : ℕ) : ℝ)) ≤
          ∑ j ∈ Finset.Icc 1 n, (denjoyWeight (k : ℝ) j)⁻¹ := by push_cast; exact hAn_bds.1
      linarith [hAn_low, hsum_lt, hsplit_n, hAm_bds.2, hLm_le]
    have h2 := (strictMono_expTower (k + 1)).monotone h1
    rw [hEk_inv] at h2
    have h3 : (n : ℝ) + 1 ≤ expTower (k + 1) (2 * a * Real.exp 1 +
        logTower (k + 1) (expTowerOne k * (m + 1 : ℝ)) + 1) / expTowerOne k := by
      rw [le_div_iff₀ hek_pos]; push_cast at h2; linarith
    linarith

/-- Explicit bound for the analytic weight $s = 0$, valid for all $a > 0$ and $m \ge 1$:
$e^{2 a e - 1}(m + 1) - 1 \le \frac{1}{2} \eta_{a \mu_0}(m) \le e^{2 a e + 1}(m + 1) - 1$. -/
theorem bangEta_denjoyWeight_zero_bounds {m : ℕ} (hm : 1 ≤ m) {a : ℝ} (ha : 0 < a) :
    Real.exp (2 * a * Real.exp 1 - 1) * (m + 1 : ℝ) - 1 ≤
        ((bangEta (fun j ↦ a * denjoyWeight 0 j) m : ℝ) / 2) ∧
      ((bangEta (fun j ↦ a * denjoyWeight 0 j) m : ℝ) / 2) ≤
        Real.exp (2 * a * Real.exp 1 + 1) * (m + 1 : ℝ) - 1 := by
  have h := bangEta_denjoyWeight_nat_bounds 0 hm ha
  have hm1_pos : (0 : ℝ) < (m + 1 : ℝ) := by positivity
  have hrew : ∀ c : ℝ,
      expTower 1 (c + logTower 1 (expTowerOne 0 * (m + 1 : ℝ))) / expTowerOne 0 =
        Real.exp c * (m + 1 : ℝ) := fun c ↦ by
    simp only [expTower_succ, expTower_zero, logTower_succ, logTower_zero, expTowerOne_zero,
      one_mul, div_one, Real.exp_add, Real.exp_log hm1_pos]
  simp only [Nat.cast_zero] at h
  rw [show 2 * a * Real.exp 1 + logTower 1 (expTowerOne 0 * (m + 1 : ℝ)) - 1 =
      (2 * a * Real.exp 1 - 1) + logTower 1 (expTowerOne 0 * (m + 1 : ℝ)) by ring,
    show 2 * a * Real.exp 1 + logTower 1 (expTowerOne 0 * (m + 1 : ℝ)) + 1 =
      (2 * a * Real.exp 1 + 1) + logTower 1 (expTowerOne 0 * (m + 1 : ℝ)) by ring,
    hrew, hrew] at h
  exact h

/-- Explicit polynomial bound for the first Denjoy weight $s = 1$, valid for all $a > 0$ and
$m \ge 1$:
$e^{e^{2 a e - 1} - 1} (m + 1)^{e^{2 a e - 1}} - 1 \le \frac{1}{2} \eta_{a \mu_1}(m)
\le e^{e^{2 a e + 1} - 1} (m + 1)^{e^{2 a e + 1}} - 1$. -/
theorem bangEta_denjoyWeight_one_bounds {m : ℕ} (hm : 1 ≤ m) {a : ℝ} (ha : 0 < a) :
    Real.exp (Real.exp (2 * a * Real.exp 1 - 1) - 1) *
        (m + 1 : ℝ) ^ (Real.exp (2 * a * Real.exp 1 - 1)) - 1 ≤
        ((bangEta (fun j ↦ a * denjoyWeight 1 j) m : ℝ) / 2) ∧
      ((bangEta (fun j ↦ a * denjoyWeight 1 j) m : ℝ) / 2) ≤
        Real.exp (Real.exp (2 * a * Real.exp 1 + 1) - 1) *
          (m + 1 : ℝ) ^ (Real.exp (2 * a * Real.exp 1 + 1)) - 1 := by
  have h := bangEta_denjoyWeight_nat_bounds 1 hm ha
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
  have hm1_pos : (0 : ℝ) < (m + 1 : ℝ) := by linarith
  have hlog_pos : 0 < Real.log (Real.exp 1 * (m + 1 : ℝ)) := by
    rw [Real.log_mul (Real.exp_pos 1).ne' hm1_pos.ne', Real.log_exp]
    linarith [Real.log_pos (by linarith : (1 : ℝ) < (m : ℝ) + 1)]
  have hrew : ∀ c : ℝ,
      expTower 2 (c + logTower 2 (expTowerOne 1 * (m + 1 : ℝ))) / expTowerOne 1 =
        Real.exp (Real.exp c - 1) * (m + 1 : ℝ) ^ (Real.exp c) := fun c ↦ by
    simp only [expTower_succ, expTower_zero, logTower_succ, logTower_zero, expTowerOne_succ,
      expTowerOne_zero]
    rw [Real.exp_add, Real.exp_log hlog_pos,
      Real.log_mul (Real.exp_pos 1).ne' hm1_pos.ne', Real.log_exp, mul_add, mul_one,
      Real.exp_add, Real.rpow_def_of_pos hm1_pos, mul_comm (Real.log (m + 1 : ℝ)),
      Real.exp_sub, div_eq_mul_inv, div_eq_mul_inv]
    ring
  simp only [Nat.cast_one] at h
  rw [show 2 * a * Real.exp 1 + logTower 2 (expTowerOne 1 * (m + 1 : ℝ)) - 1 =
      (2 * a * Real.exp 1 - 1) + logTower 2 (expTowerOne 1 * (m + 1 : ℝ)) by ring,
    show 2 * a * Real.exp 1 + logTower 2 (expTowerOne 1 * (m + 1 : ℝ)) + 1 =
      (2 * a * Real.exp 1 + 1) + logTower 2 (expTowerOne 1 * (m + 1 : ℝ)) by ring,
    hrew, hrew] at h
  exact h

private lemma sum_inv_denjoyWeight_mid_bounds {s : ℝ} (hs1 : 1 < s) (hs2 : s < 2)
    {n : ℕ} (hn : 1 ≤ n) :
    (logTower 2 (expTowerOne 2 * (n + 1 : ℝ))) ^ (2 - s) - 1 ≤
        (2 - s) * ∑ j ∈ Finset.Icc 1 n, (denjoyWeight s j)⁻¹ ∧
      (2 - s) * ∑ j ∈ Finset.Icc 1 n, (denjoyWeight s j)⁻¹ ≤
        (logTower 2 (expTowerOne 2 * (n : ℝ))) ^ (2 - s) - 1 + (2 - s) / Real.exp 1 := by
  set σ := 2 - s
  have hσ0 : 0 < σ := by linarith
  have hceil : Nat.ceil s = 2 := by
    rw [Nat.ceil_eq_iff (by norm_num)]
    exact ⟨by norm_num; linarith, by norm_num; linarith⟩
  let g : ℝ → ℝ := fun t ↦ (logTower 2 (expTowerOne 2 * t)) ^ σ
  let g' : ℝ → ℝ := fun t ↦
    σ / (t * logTower 1 (expTowerOne 2 * t) * (logTower 2 (expTowerOne 2 * t)) ^ (1 - σ))
  have hderiv : ∀ t ≥ (1 : ℝ), HasDerivAt g (g' t) t := by
    intro t ht
    have hL2_pos := logTower_mul_expTowerOne_pos (k := 2) (r := 2) le_rfl ht
    have hL1_pos := logTower_mul_expTowerOne_pos (k := 2) (r := 1) (by omega) ht
    have hL1_d : HasDerivAt (fun x ↦ logTower 1 (expTowerOne 2 * x)) (1 / t) t := by
      have hlin : HasDerivAt (fun x ↦ expTowerOne 2 * x) (expTowerOne 2) t := by
        simpa using (hasDerivAt_id t).const_mul (expTowerOne 2)
      exact (hlin.log (mul_ne_zero (expTowerOne_pos 2).ne' (by linarith))).congr_deriv
        (by field_simp [(expTowerOne_pos 2).ne'])
    have hL2_d : HasDerivAt (fun x ↦ logTower 2 (expTowerOne 2 * x))
        (1 / (t * logTower 1 (expTowerOne 2 * t))) t :=
      (hL1_d.log hL1_pos.ne').congr_deriv (by ring)
    refine (hL2_d.rpow_const (p := σ) (Or.inl hL2_pos.ne')).congr_deriv ?_
    simp only [g']
    rw [show σ - 1 = -(1 - σ) by ring, Real.rpow_neg hL2_pos.le]
    ring
  have hanti : AntitoneOn g' (Set.Ici 1) := by
    intro t₁ ht₁ t₂ ht₂ hle
    have hpos1 : 0 < t₁ * logTower 1 (expTowerOne 2 * t₁) *
        (logTower 2 (expTowerOne 2 * t₁)) ^ (1 - σ) :=
      mul_pos (mul_pos (by linarith [Set.mem_Ici.mp ht₁])
        (logTower_mul_expTowerOne_pos (by omega) ht₁))
        (Real.rpow_pos_of_pos (logTower_mul_expTowerOne_pos le_rfl ht₁) _)
    refine div_le_div_of_nonneg_left hσ0.le hpos1 ?_
    refine mul_le_mul (mul_le_mul hle (logTower_mul_expTowerOne_mono (by omega) ht₁ hle)
        (logTower_mul_expTowerOne_pos (by omega) ht₁).le (by linarith [Set.mem_Ici.mp ht₂]))
      (Real.rpow_le_rpow (logTower_mul_expTowerOne_pos le_rfl ht₁).le
        (logTower_mul_expTowerOne_mono le_rfl ht₁ hle) (by linarith))
      (Real.rpow_nonneg (logTower_mul_expTowerOne_pos le_rfl ht₁).le _)
      (mul_nonneg (by linarith [Set.mem_Ici.mp ht₂])
        (logTower_mul_expTowerOne_pos (by omega) ht₂).le)
  have hb := concave_sum_bounds hderiv hanti n hn
  have hsum_eq : ∑ j ∈ Finset.Icc 1 n, g' (j : ℝ) =
      σ * ∑ j ∈ Finset.Icc 1 n, (denjoyWeight s j)⁻¹ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [g', denjoyWeight, hceil, OfNat.ofNat_ne_zero, ↓reduceIte, Nat.cast_ofNat]
    have hIco : Finset.Ico 1 2 = {1} := by decide
    rw [hIco, Finset.prod_singleton, div_eq_mul_inv]
  have hg1 : g 1 = 1 := by simp [g]
  have hg'1 : g' 1 = σ / Real.exp 1 := by
    simp only [g', one_mul, mul_one, logTower_expTowerOne, Real.one_rpow]
    have hL1 : logTower 1 (expTowerOne 2) = Real.exp 1 := by
      simp [expTowerOne, logTower, expTower, Real.log_exp]
    rw [hL1]
  rw [hsum_eq, hg1, hg'1] at hb
  exact ⟨by simpa [g] using hb.1, hb.2⟩

/-- Sharp polynomial growth threshold for Denjoy weights: for $s \ge 0$ and $a \ge 1$, the
function $m \mapsto \eta_{a \mu_s}(m)$ is bounded by a polynomial in $m$ on $m \ge 1$ if and
only if $s \le 1$. -/
theorem bangEta_denjoyWeight_poly_bound_iff {s a : ℝ} (hs : 0 ≤ s) (ha : 1 ≤ a) :
    (∃ (C : ℝ) (d : ℕ), ∀ m : ℕ, 1 ≤ m →
      (bangEta (fun j ↦ a * denjoyWeight s j) m : ℝ) ≤ C * (m : ℝ) ^ d) ↔ s ≤ 1 := by
  constructor
  · rintro ⟨C, d, hpoly⟩
    by_contra hs1
    push Not at hs1
    set s' := min s (3 / 2 : ℝ)
    have hs'1 : 1 < s' := lt_min hs1 (by norm_num)
    have hs'2 : s' < 2 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    have hs'0 : 0 ≤ s' := by linarith
    have hpoly' : ∀ m : ℕ, 1 ≤ m → (bangEta (denjoyWeight s') m : ℝ) ≤ C * (m : ℝ) ^ d := by
      intro m hm
      have h1 := bangEta_mono_weight (isQuasianalyticWeight_denjoyWeight hs'0)
        ((isQuasianalyticWeight_denjoyWeight hs).scale (by linarith)) (fun j hj ↦
          (denjoyWeight_mono_left hs'0 (min_le_left _ _) hj).trans
            (le_mul_of_one_le_left ((isAdmissibleWeight_denjoyWeight hs).nonneg hj) ha)) (m : ℝ)
      exact (Nat.cast_le.mpr h1).trans (hpoly m hm)
    set σ := 2 - s'
    have hσ0 : 0 < σ := by linarith
    let C' := max (|C| + 1) 1 * expTowerOne 2
    let N := d + 1
    have hC'_ge : 1 ≤ C' := by
      have h1 : (1 : ℝ) ≤ max (|C| + 1) 1 := le_max_right _ _
      nlinarith [one_le_expTowerOne 2]
    have hkey : ∀ m : ℕ, 1 ≤ m →
        (2 * Real.exp 1 - (Real.exp 1)⁻¹) * σ ≤
          (logTower 2 (C' * (expTowerOne 2 * (m + 1 : ℝ)) ^ N)) ^ σ -
            (logTower 2 (expTowerOne 2 * (m + 1 : ℝ))) ^ σ := by
      intro m hm
      have hba := isBangAdmissible_of_quasianalytic (isQuasianalyticWeight_denjoyWeight hs'0)
        (Real.exp_pos (m : ℝ)) two_pos one_pos
      set n := bangEta (denjoyWeight s') m / 2
      have heven : bangEta (denjoyWeight s') m = 2 * n := bangDegree_even _ _ _ _
      have hchar := (bangDegree_eq_two_mul_iff hba n).mp heven
      rw [bangStartIndex_exp_one, Nat.ceil_natCast] at hchar
      obtain ⟨hmn, _, hge_sum⟩ := hchar
      have hsplit_n1 := sum_Icc_one_split (fun j ↦ (denjoyWeight s' j)⁻¹) (by omega : m ≤ n + 1)
      have hAm := (sum_inv_denjoyWeight_mid_bounds hs'1 hs'2 hm).1
      have hAn1 := (sum_inv_denjoyWeight_mid_bounds hs'1 hs'2 (by omega : 1 ≤ n + 1)).2
      have hstep : (2 * Real.exp 1 - (Real.exp 1)⁻¹) * σ +
          (logTower 2 (expTowerOne 2 * (m + 1 : ℝ))) ^ σ ≤
          (logTower 2 (expTowerOne 2 * ((n + 1 : ℕ) : ℝ))) ^ σ := by
        have h1 : 2 * Real.exp 1 + ∑ j ∈ Finset.Icc 1 m, (denjoyWeight s' j)⁻¹ ≤
            ∑ j ∈ Finset.Icc 1 (n + 1), (denjoyWeight s' j)⁻¹ := by linarith
        have h2 := mul_le_mul_of_nonneg_left h1 hσ0.le
        rw [mul_add] at h2
        rw [div_eq_mul_inv] at hAn1
        linarith
      have hn_le : (n : ℝ) + 1 ≤ max (|C| + 1) 1 * (m + 1 : ℝ) ^ N := by
        have h2n : 2 * (n : ℝ) ≤ C * (m : ℝ) ^ d := by
          have : (bangEta (denjoyWeight s') m : ℝ) = 2 * (n : ℝ) := by exact_mod_cast heven
          linarith [hpoly' m hm]
        have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
        have hmd : (m : ℝ) ^ d ≤ (m + 1 : ℝ) ^ N :=
          (pow_le_pow_left₀ (by linarith) (by linarith) d).trans
            (pow_le_pow_right₀ (by linarith) (Nat.le_succ d))
        have h1_le : (1 : ℝ) ≤ (m + 1 : ℝ) ^ N := one_le_pow₀ (by linarith)
        have hn_le' : (n : ℝ) ≤ |C| * (m : ℝ) ^ d := by
          nlinarith [le_abs_self C, Nat.cast_nonneg (α := ℝ) n,
            pow_nonneg (by linarith : (0 : ℝ) ≤ (m : ℝ)) d]
        calc
          (n : ℝ) + 1 ≤ |C| * (m : ℝ) ^ d + 1 := by linarith
          _ ≤ (|C| + 1) * (m + 1 : ℝ) ^ N := by nlinarith [abs_nonneg C]
          _ ≤ max (|C| + 1) 1 * (m + 1 : ℝ) ^ N :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      have he2_le : expTowerOne 2 * ((n + 1 : ℕ) : ℝ) ≤
          C' * (expTowerOne 2 * (m + 1 : ℝ)) ^ N := by
        have hpow_ge : (m + 1 : ℝ) ^ N ≤ (expTowerOne 2 * (m + 1 : ℝ)) ^ N :=
          pow_le_pow_left₀ (by positivity)
            (le_mul_of_one_le_left (by positivity) (one_le_expTowerOne 2)) N
        push_cast
        calc
          expTowerOne 2 * ((n : ℝ) + 1)
              ≤ C' * (m + 1 : ℝ) ^ N := by
                have := mul_le_mul_of_nonneg_left hn_le (expTowerOne_pos 2).le
                simpa only [C', mul_assoc, mul_left_comm] using this
          _ ≤ C' * (expTowerOne 2 * (m + 1 : ℝ)) ^ N :=
                mul_le_mul_of_nonneg_left hpow_ge (by positivity)
      have hL2_le := logTower_le_logTower 2
        (le_mul_of_one_le_right (expTowerOne_pos 2).le (by push_cast; linarith) :
          expTower 2 1 ≤ expTowerOne 2 * ((n + 1 : ℕ) : ℝ)) he2_le
      have hrpow_le := Real.rpow_le_rpow
        (logTower_mul_expTowerOne_pos le_rfl (by push_cast; linarith)).le hL2_le hσ0.le
      linarith
    have hconst_pos : 0 < (2 * Real.exp 1 - (Real.exp 1)⁻¹) * σ := by
      have he1 : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have hinv : (Real.exp 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
      exact mul_pos (by linarith) hσ0
    let h := Real.log (N : ℝ) + 1
    have hh_pos : 0 < h := by linarith [Real.log_nonneg (Nat.one_le_cast.mpr (by omega : 1 ≤ N))]
    have htend_m1 : Tendsto (fun m : ℕ ↦ (m : ℝ) + 1) atTop atTop :=
      (tendsto_add_atTop_iff_nat 1).mpr tendsto_natCast_atTop_atTop |>.congr fun m ↦ by
        simp [Nat.cast_add]
    have htend_u : Tendsto (fun m : ℕ ↦ logTower 2 (expTowerOne 2 * (m + 1 : ℝ))) atTop atTop :=
      (tendsto_logTower_mul_atTop 2 (expTowerOne_pos 2)).comp htend_m1
    have htend_rpow : Tendsto (fun m : ℕ ↦
        (logTower 2 (expTowerOne 2 * (m + 1 : ℝ))) ^ (σ - 1)) atTop (nhds 0) :=
      ((tendsto_rpow_neg_atTop (by linarith : 0 < 1 - σ)).comp htend_u).congr fun m ↦ by
        simp only [Function.comp_apply]; rw [show -(1 - σ) = σ - 1 by ring]
    have hev1 : ∀ᶠ m : ℕ in atTop,
        σ * h * (logTower 2 (expTowerOne 2 * (m + 1 : ℝ))) ^ (σ - 1) <
          (2 * Real.exp 1 - (Real.exp 1)⁻¹) * σ := by
      have hlim : Tendsto (fun m : ℕ ↦
          σ * h * (logTower 2 (expTowerOne 2 * (m + 1 : ℝ))) ^ (σ - 1)) atTop (nhds 0) := by
        simpa only [mul_zero] using htend_rpow.const_mul (σ * h)
      exact hlim.eventually (gt_mem_nhds hconst_pos)
    have hev2 : ∀ᶠ m : ℕ in atTop,
        Real.log C' ≤ (N : ℝ) * Real.log (expTowerOne 2 * (m + 1 : ℝ)) :=
      (Tendsto.const_mul_atTop (by positivity)
        ((tendsto_logTower_mul_atTop 1 (expTowerOne_pos 2)).comp htend_m1)).eventually_ge_atTop _
    obtain ⟨m, hm1, h1, h2⟩ := ((eventually_ge_atTop 1).and (hev1.and hev2)).exists
    set z := expTowerOne 2 * (m + 1 : ℝ)
    have hz_ge : expTowerOne 2 ≤ z := le_mul_of_one_le_right (expTowerOne_pos 2).le (by linarith)
    have hz_pos : 0 < z := lt_of_lt_of_le (expTowerOne_pos 2) hz_ge
    have hlogz_pos : 0 < Real.log z := Real.log_pos (lt_of_lt_of_le (by
      have he1 : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have he2 : Real.exp 1 + 1 ≤ Real.exp (Real.exp 1) := Real.add_one_le_exp _
      simp only [expTowerOne, expTower]; linarith) hz_ge)
    have hu_pos : 0 < logTower 2 z := logTower_mul_expTowerOne_pos le_rfl (by linarith)
    have hL2_ub : logTower 2 (C' * z ^ N) ≤ logTower 2 z + h := by
      simp only [logTower_succ, logTower_zero]
      have harg_pos : 0 < Real.log (C' * z ^ N) := by
        rw [Real.log_mul (by linarith) (pow_pos hz_pos N).ne', Real.log_pow]
        nlinarith [Real.log_nonneg hC'_ge, (Nat.one_le_cast (α := ℝ)).mpr (by omega : 1 ≤ N)]
      have harg : Real.log (C' * z ^ N) ≤ 2 * (N : ℝ) * Real.log z := by
        rw [Real.log_mul (by linarith) (pow_pos hz_pos N).ne', Real.log_pow]; linarith
      calc
        Real.log (Real.log (C' * z ^ N))
            ≤ Real.log (2 * (N : ℝ) * Real.log z) := Real.log_le_log harg_pos harg
        _ = Real.log 2 + Real.log (N : ℝ) + Real.log (Real.log z) := by
              rw [Real.log_mul (by positivity) hlogz_pos.ne',
                Real.log_mul (by norm_num) (by positivity)]
        _ ≤ Real.log (Real.log z) + h := by
              have hlog2 : Real.log 2 ≤ 1 := by
                rw [← Real.log_exp 1]
                exact Real.log_le_log two_pos (by linarith [Real.add_one_le_exp (1 : ℝ)])
              simp only [h]; linarith
    have hdiff_le : (logTower 2 z + h) ^ σ - (logTower 2 z) ^ σ ≤
        σ * h * (logTower 2 z) ^ (σ - 1) := by
      set u := logTower 2 z
      obtain ⟨c, hc, hmv⟩ := exists_deriv_eq_slope (fun t : ℝ ↦ t ^ σ) (by linarith : u < u + h)
        (fun t ht ↦ (Real.continuousAt_rpow_const t σ
          (Or.inl (lt_of_lt_of_le hu_pos ht.1).ne')).continuousWithinAt)
        (fun t ht ↦ (Real.hasDerivAt_rpow_const
          (Or.inl (lt_of_lt_of_le hu_pos ht.1.le).ne')).differentiableAt.differentiableWithinAt)
      rw [(Real.hasDerivAt_rpow_const (Or.inl (lt_of_lt_of_le hu_pos hc.1.le).ne')).deriv,
        show u + h - u = h by ring] at hmv
      have hdiff_eq : (u + h) ^ σ - u ^ σ = σ * h * c ^ (σ - 1) := by
        have := (div_eq_iff hh_pos.ne').mp hmv.symm; linarith
      rw [hdiff_eq]
      have hcpow : c ^ (σ - 1) ≤ u ^ (σ - 1) := by
        rw [show σ - 1 = -(1 - σ) by ring, Real.rpow_neg (lt_of_lt_of_le hu_pos hc.1.le).le,
          Real.rpow_neg hu_pos.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos hu_pos _)
          (Real.rpow_le_rpow hu_pos.le hc.1.le (by linarith))
      exact mul_le_mul_of_nonneg_left hcpow (by positivity)
    have hpow_ub : (logTower 2 (C' * z ^ N)) ^ σ ≤ (logTower 2 z + h) ^ σ := by
      have hz1 : 1 ≤ z := le_trans (one_le_expTowerOne 2) hz_ge
      have hle : z ≤ C' * z ^ N := by
        calc z = 1 * z ^ 1 := by ring
          _ ≤ C' * z ^ N := mul_le_mul hC'_ge (pow_le_pow_right₀ hz1 (by omega))
              (by positivity) (by positivity)
      have hpos_L : 0 < logTower 2 (C' * z ^ N) := lt_of_lt_of_le zero_lt_one
        ((one_le_logTower_mul_expTowerOne le_rfl (by linarith)).trans
          (logTower_le_logTower 2 hz_ge hle))
      exact Real.rpow_le_rpow hpos_L.le hL2_ub hσ0.le
    linarith [hkey m hm1]
  · intro hs1
    let D : ℕ := Nat.ceil (Real.exp (2 * a * Real.exp 1 + 1))
    let C : ℝ := 2 * Real.exp (Real.exp (2 * a * Real.exp 1 + 1) - 1) * (2 : ℝ) ^ D
    refine ⟨C, D, fun m hm ↦ ?_⟩
    have ha0 : 0 < a := by linarith
    have hmono := bangEta_mono_weight
      ((isQuasianalyticWeight_denjoyWeight hs).scale ha0)
      ((isQuasianalyticWeight_denjoyWeight zero_le_one).scale ha0)
      (fun j hj ↦ mul_le_mul_of_nonneg_left (denjoyWeight_mono_left hs hs1 hj) ha0.le) (m : ℝ)
    have hbd1 := (bangEta_denjoyWeight_one_bounds hm ha0).2
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
    have hexp_le : (m + 1 : ℝ) ^ (Real.exp (2 * a * Real.exp 1 + 1)) ≤ (2 * (m : ℝ)) ^ D :=
      (Real.rpow_le_rpow_of_exponent_le (by linarith) (Nat.le_ceil _)).trans
        (by rw [Real.rpow_natCast]; exact pow_le_pow_left₀ (by linarith) (by linarith) D)
    have hE_pos := Real.exp_pos (Real.exp (2 * a * Real.exp 1 + 1) - 1)
    calc
      (bangEta (fun j ↦ a * denjoyWeight s j) m : ℝ)
          ≤ (bangEta (fun j ↦ a * denjoyWeight 1 j) m : ℝ) := Nat.cast_le.mpr hmono
      _ ≤ 2 * (Real.exp (Real.exp (2 * a * Real.exp 1 + 1) - 1) *
            (m + 1 : ℝ) ^ (Real.exp (2 * a * Real.exp 1 + 1)) - 1) := by linarith
      _ ≤ 2 * Real.exp (Real.exp (2 * a * Real.exp 1 + 1) - 1) * (2 * (m : ℝ)) ^ D := by nlinarith
      _ = C * (m : ℝ) ^ D := by simp only [C, mul_pow]; ring

/-! ### 4. Associated Function Growth for Denjoy Weights -/

/-- For every $s > 0$, $(\mu_s)_j / j \to +\infty$ as $j \to \infty$. -/
theorem tendsto_denjoyWeight_div_atTop {s : ℝ} (hs : 0 < s) :
    Tendsto (fun j : ℕ ↦ denjoyWeight s j / (j : ℝ)) atTop atTop := by
  generalize hceil : Nat.ceil s = k
  have hk_ne : k ≠ 0 := (hceil ▸ Nat.ceil_pos.mpr hs).ne'
  have hexp_pos : 0 < 1 - ((k : ℝ) - s) := by linarith [hceil ▸ Nat.ceil_lt_add_one hs.le]
  have htend_base : Tendsto (fun j : ℕ ↦
      (logTower k (expTowerOne k * (j : ℝ))) ^ (1 - ((k : ℝ) - s))) atTop atTop :=
    (tendsto_rpow_atTop hexp_pos).comp
      ((tendsto_logTower_mul_atTop k (expTowerOne_pos k)).comp tendsto_natCast_atTop_atTop)
  refine tendsto_atTop_mono' atTop ?_ htend_base
  filter_upwards [eventually_ge_atTop 1] with j hj
  have hj0 : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
  have hj1 : (1 : ℝ) ≤ (j : ℝ) := Nat.one_le_cast.mpr hj
  simp only [denjoyWeight, hceil, hk_ne, ↓reduceIte]
  rw [show (j : ℝ) * (∏ r ∈ Finset.Ico 1 k, logTower r (expTowerOne k * j)) *
      (logTower k (expTowerOne k * j)) ^ (1 - ((k : ℝ) - s)) / (j : ℝ) =
      (∏ r ∈ Finset.Ico 1 k, logTower r (expTowerOne k * j)) *
        (logTower k (expTowerOne k * j)) ^ (1 - ((k : ℝ) - s)) by field_simp [hj0.ne']]
  exact le_mul_of_one_le_left
    (Real.rpow_nonneg (logTower_mul_expTowerOne_pos le_rfl hj1).le _)
    (Finset.one_le_prod₀ fun r hr ↦
      one_le_logTower_mul_expTowerOne (Finset.mem_Ico.mp hr).2.le hj1)

/-- For every $s \ge 0$, $(\mu_s)_j \to +\infty$ as $j \to \infty$. -/
theorem tendsto_denjoyWeight_atTop {s : ℝ} (hs : 0 ≤ s) :
    Tendsto (denjoyWeight s) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 1] with j hj
  simpa [denjoyWeight_zero] using denjoyWeight_mono_left le_rfl hs hj

/-- For every $s > 0$, the associated function satisfies $\omega_{M_s}(t) = o(t)$ as
$t \to +\infty$. -/
theorem associatedFun_denjoyWeight_isLittleO_id {s : ℝ} (hs : 0 < s) :
    associatedFun (denjoyWeight s) =o[atTop] (id : ℝ → ℝ) :=
  associatedFun_isLittleO_id_of_tendsto_div (isAdmissibleWeight_denjoyWeight hs.le)
    (tendsto_denjoyWeight_div_atTop hs)

private lemma mul_denjoyWeight_le {s : ℝ} (hs : 0 ≤ s) {c j : ℕ} (hc : 1 ≤ c) (hj : 1 ≤ j) :
    (c : ℝ) * denjoyWeight s j ≤ denjoyWeight s (c * j) := by
  have hj0 : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcj0 : (0 : ℝ) < ((c * j : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos (by omega) (by omega))
  have hle : j ≤ c * j := Nat.le_mul_of_pos_left j (Nat.lt_of_lt_of_le Nat.zero_lt_one hc)
  have h1 := mul_le_mul_of_nonneg_right (denjoyWeight_div_mono hs hj hle) hcj0.le
  rw [div_mul_cancel₀ _ hcj0.ne', Nat.cast_mul] at h1
  have h2 : denjoyWeight s j / (j : ℝ) * ((c : ℝ) * (j : ℝ)) = (c : ℝ) * denjoyWeight s j := by
    field_simp [hj0.ne']
  linarith

private lemma weightSeq_denjoyWeight_four_block {s : ℝ} (hs : 0 ≤ s) (m : ℕ) {r : ℕ}
    (hr : r < 4) :
    (2 : ℝ) ^ (4 * m) * (weightSeq (denjoyWeight s) 1 m) ^ (4 - r) *
        (weightSeq (denjoyWeight s) 1 (m + 1)) ^ r ≤
      weightSeq (denjoyWeight s) 1 (4 * m + r) := by
  have hadm := isAdmissibleWeight_denjoyWeight hs
  have h4m : (2 : ℝ) ^ (4 * m) * (weightSeq (denjoyWeight s) 1 m) ^ 4 ≤
      weightSeq (denjoyWeight s) 1 (4 * m) := by
    induction m with
    | zero => simp
    | succ m ih =>
      have hstep : weightSeq (denjoyWeight s) 1 (4 * (m + 1)) =
          weightSeq (denjoyWeight s) 1 (4 * m) *
            (denjoyWeight s (4 * m + 1) * denjoyWeight s (4 * m + 2) *
              denjoyWeight s (4 * m + 3) * denjoyWeight s (4 * m + 4)) := by
        rw [show 4 * (m + 1) = 4 * m + 4 by omega]; simp only [weightSeq_succ]; ring
      have h1 : denjoyWeight s (m + 1) ≤ denjoyWeight s (4 * m + 1) :=
        hadm.mono (by omega) (by omega)
      have h2 : 2 * denjoyWeight s (m + 1) ≤ denjoyWeight s (4 * m + 2) := by
        have ha := mul_denjoyWeight_le hs (c := 2) (j := m + 1) (by omega) (by omega)
        norm_num at ha
        exact ha.trans (hadm.mono (i := 2 * (m + 1)) (j := 4 * m + 2) (by omega) (by omega))
      have h3 : 2 * denjoyWeight s (m + 1) ≤ denjoyWeight s (4 * m + 3) := by
        have ha := mul_denjoyWeight_le hs (c := 2) (j := m + 1) (by omega) (by omega)
        norm_num at ha
        exact ha.trans (hadm.mono (i := 2 * (m + 1)) (j := 4 * m + 3) (by omega) (by omega))
      have h4 : 4 * denjoyWeight s (m + 1) ≤ denjoyWeight s (4 * m + 4) := by
        have ha := mul_denjoyWeight_le hs (c := 4) (j := m + 1) (by omega) (by omega)
        rw [show 4 * (m + 1) = 4 * m + 4 by omega] at ha; norm_num at ha; exact ha
      have hμ_nn : 0 ≤ denjoyWeight s (m + 1) := hadm.nonneg (by omega)
      have hprod : 16 * (denjoyWeight s (m + 1)) ^ 4 ≤
          denjoyWeight s (4 * m + 1) * denjoyWeight s (4 * m + 2) *
            denjoyWeight s (4 * m + 3) * denjoyWeight s (4 * m + 4) := by
        have h12 : 2 * (denjoyWeight s (m + 1)) ^ 2 ≤
            denjoyWeight s (4 * m + 1) * denjoyWeight s (4 * m + 2) := by nlinarith
        have h34 : 8 * (denjoyWeight s (m + 1)) ^ 2 ≤
            denjoyWeight s (4 * m + 3) * denjoyWeight s (4 * m + 4) := by nlinarith
        nlinarith [sq_nonneg (denjoyWeight s (m + 1))]
      rw [hstep, weightSeq_succ, mul_pow, show 4 * (m + 1) = 4 * m + 4 by omega, pow_add]
      calc
        (2 : ℝ) ^ (4 * m) * 2 ^ 4 * ((weightSeq (denjoyWeight s) 1 m) ^ 4 *
            (denjoyWeight s (m + 1)) ^ 4)
            = ((2 : ℝ) ^ (4 * m) * (weightSeq (denjoyWeight s) 1 m) ^ 4) *
                (16 * (denjoyWeight s (m + 1)) ^ 4) := by ring
        _ ≤ weightSeq (denjoyWeight s) 1 (4 * m) *
              (denjoyWeight s (4 * m + 1) * denjoyWeight s (4 * m + 2) *
                denjoyWeight s (4 * m + 3) * denjoyWeight s (4 * m + 4)) :=
              mul_le_mul ih hprod (by positivity) (weightSeq_nonneg hadm zero_le_one _)
  have hrem : weightSeq (denjoyWeight s) 1 (4 * m) * (denjoyWeight s (m + 1)) ^ r ≤
      weightSeq (denjoyWeight s) 1 (4 * m + r) := by
    induction r with
    | zero => simp
    | succ r ihr =>
      rw [← add_assoc, weightSeq_succ, pow_succ]
      calc
        weightSeq (denjoyWeight s) 1 (4 * m) *
            ((denjoyWeight s (m + 1)) ^ r * denjoyWeight s (m + 1))
            = (weightSeq (denjoyWeight s) 1 (4 * m) * (denjoyWeight s (m + 1)) ^ r) *
                denjoyWeight s (m + 1) := by ring
        _ ≤ weightSeq (denjoyWeight s) 1 (4 * m + r) * denjoyWeight s (4 * m + r + 1) :=
              mul_le_mul (ihr (by omega)) (hadm.mono (by omega) (by omega))
                (hadm.nonneg (by omega)) (weightSeq_nonneg hadm zero_le_one _)
  have hrew : (2 : ℝ) ^ (4 * m) * (weightSeq (denjoyWeight s) 1 m) ^ (4 - r) *
      (weightSeq (denjoyWeight s) 1 (m + 1)) ^ r =
      ((2 : ℝ) ^ (4 * m) * (weightSeq (denjoyWeight s) 1 m) ^ 4) *
        (denjoyWeight s (m + 1)) ^ r := by
    rw [weightSeq_succ, mul_pow]
    have hpow : (weightSeq (denjoyWeight s) 1 m) ^ (4 - r) *
        (weightSeq (denjoyWeight s) 1 m) ^ r = (weightSeq (denjoyWeight s) 1 m) ^ 4 := by
      rw [← pow_add, Nat.sub_add_cancel (by omega)]
    calc
      (2 : ℝ) ^ (4 * m) * (weightSeq (denjoyWeight s) 1 m) ^ (4 - r) *
          ((weightSeq (denjoyWeight s) 1 m) ^ r * (denjoyWeight s (m + 1)) ^ r)
          = (2 : ℝ) ^ (4 * m) * ((weightSeq (denjoyWeight s) 1 m) ^ (4 - r) *
              (weightSeq (denjoyWeight s) 1 m) ^ r) * (denjoyWeight s (m + 1)) ^ r := by ring
      _ = ((2 : ℝ) ^ (4 * m) * (weightSeq (denjoyWeight s) 1 m) ^ 4) *
            (denjoyWeight s (m + 1)) ^ r := by rw [hpow]
  rw [hrew]
  exact (mul_le_mul_of_nonneg_right h4m (pow_nonneg (hadm.nonneg (by omega)) r)).trans hrem

/-- Doubling bound for the associated function of any Denjoy weight $\mu_s$ ($s \ge 0$):
$\omega_{M_s}(2 t) = O(\omega_{M_s}(t))$ as $t \to +\infty$. -/
theorem associatedFun_denjoyWeight_two_mul_isBigO {s : ℝ} (hs : 0 ≤ s) :
    (fun t : ℝ ↦ associatedFun (denjoyWeight s) (2 * t)) =O[atTop]
      associatedFun (denjoyWeight s) := by
  have hadm := isAdmissibleWeight_denjoyWeight hs
  have htend := tendsto_denjoyWeight_atTop hs
  have hpointwise : ∀ t : ℝ, 0 < t →
      associatedFun (denjoyWeight s) (2 * t) ≤
        4 * associatedFun (denjoyWeight s) t + Real.log 8 := by
    intro t ht
    refine csSup_le ⟨0, 0, by simp⟩ ?_
    rintro x ⟨k, rfl⟩
    set m := k / 4
    set r := k % 4
    have hkr : k = 4 * m + r := (Nat.div_add_mod k 4).symm
    have hr : r < 4 := Nat.mod_lt k (by decide)
    have hblock := weightSeq_denjoyWeight_four_block hs m hr
    have hMm := weightSeq_pos hadm one_pos m
    have hMm1 := weightSeq_pos hadm one_pos (m + 1)
    have hMk := weightSeq_pos hadm one_pos k
    have hkom : ∀ j : ℕ, t ^ j / weightSeq (denjoyWeight s) 1 j ≤
        Real.exp (associatedFun (denjoyWeight s) t) := fun j ↦ by
      have h1 := pow_div_exp_associatedFun_le hadm htend ht j
      rw [div_le_iff₀ (Real.exp_pos _)] at h1
      rw [div_le_iff₀ (weightSeq_pos hadm one_pos j)]; linarith
    have hratio : (2 * t) ^ k / weightSeq (denjoyWeight s) 1 k ≤
        8 * Real.exp (4 * associatedFun (denjoyWeight s) t) := by
      rw [hkr] at hMk ⊢
      have h1 := div_le_div_of_nonneg_left (a := (2 * t) ^ (4 * m + r))
        (by positivity) (by positivity) hblock
      have h2 : (2 * t) ^ (4 * m + r) / ((2 : ℝ) ^ (4 * m) *
          (weightSeq (denjoyWeight s) 1 m) ^ (4 - r) *
          (weightSeq (denjoyWeight s) 1 (m + 1)) ^ r) =
          (2 : ℝ) ^ r * (t ^ m / weightSeq (denjoyWeight s) 1 m) ^ (4 - r) *
            (t ^ (m + 1) / weightSeq (denjoyWeight s) 1 (m + 1)) ^ r := by
        have hpow_t : t ^ (4 * m + r) = (t ^ m) ^ (4 - r) * (t ^ (m + 1)) ^ r := by
          rw [← pow_mul, ← pow_mul, ← pow_add]; congr 1
          have : m * (4 - r) + (m + 1) * r = 4 * m + r := by zify [Nat.le_of_lt hr]; ring
          exact this.symm
        rw [mul_pow, pow_add (2 : ℝ), hpow_t, div_pow, div_pow]; field_simp
      have h2r : (2 : ℝ) ^ r ≤ 8 := by
        have : (2 : ℝ) ^ r ≤ (2 : ℝ) ^ (3 : ℕ) := pow_le_pow_right₀ (by norm_num) (by omega)
        norm_num at this; exact this
      have h3 : (2 : ℝ) ^ r * (t ^ m / weightSeq (denjoyWeight s) 1 m) ^ (4 - r) *
          (t ^ (m + 1) / weightSeq (denjoyWeight s) 1 (m + 1)) ^ r ≤
          8 * (Real.exp (associatedFun (denjoyWeight s) t)) ^ 4 := by
        have hcomb : (Real.exp (associatedFun (denjoyWeight s) t)) ^ (4 - r) *
            (Real.exp (associatedFun (denjoyWeight s) t)) ^ r =
            (Real.exp (associatedFun (denjoyWeight s) t)) ^ 4 := by
          rw [← pow_add, Nat.sub_add_cancel (by omega)]
        calc
          (2 : ℝ) ^ r * (t ^ m / weightSeq (denjoyWeight s) 1 m) ^ (4 - r) *
              (t ^ (m + 1) / weightSeq (denjoyWeight s) 1 (m + 1)) ^ r
              ≤ 8 * (Real.exp (associatedFun (denjoyWeight s) t)) ^ (4 - r) *
                (Real.exp (associatedFun (denjoyWeight s) t)) ^ r :=
                  mul_le_mul (mul_le_mul h2r (pow_le_pow_left₀ (by positivity) (hkom m) (4 - r))
                    (by positivity) (by positivity))
                    (pow_le_pow_left₀ (by positivity) (hkom (m + 1)) r)
                    (by positivity) (by positivity)
          _ = 8 * (Real.exp (associatedFun (denjoyWeight s) t)) ^ 4 := by rw [mul_assoc, hcomb]
      have h4 : (Real.exp (associatedFun (denjoyWeight s) t)) ^ 4 =
          Real.exp (4 * associatedFun (denjoyWeight s) t) := by
        rw [← Real.exp_nat_mul]; norm_num
      linarith [h1, h2, h3, h4]
    calc
      Real.log ((2 * t) ^ k / weightSeq (denjoyWeight s) 1 k)
          ≤ Real.log (8 * Real.exp (4 * associatedFun (denjoyWeight s) t)) :=
            Real.log_le_log (div_pos (pow_pos (by positivity) k) hMk) hratio
      _ = 4 * associatedFun (denjoyWeight s) t + Real.log 8 := by
            rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp, add_comm]
  have hev_ge : ∀ᶠ t : ℝ in atTop, Real.log 8 ≤ associatedFun (denjoyWeight s) t := by
    filter_upwards [(Asymptotics.isLittleO_iff.mp (log_isLittleO_associatedFun hadm htend)) one_pos,
      eventually_ge_atTop (8 : ℝ)] with t ht h8
    have ht0 : 0 < t := by linarith
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg (by linarith)),
      abs_of_nonneg (associatedFun_nonneg hadm htend ht0), one_mul] at ht
    exact (Real.log_le_log (by norm_num) h8).trans ht
  refine Asymptotics.IsBigO.of_bound 5 ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ), hev_ge] with t ht hω8
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (associatedFun_nonneg hadm htend (by positivity)),
    abs_of_nonneg (associatedFun_nonneg hadm htend ht)]
  linarith [hpointwise t ht]

end PaperLib.DenjoyCarleman
