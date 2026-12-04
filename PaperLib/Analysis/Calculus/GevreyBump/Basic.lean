/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# One-Dimensional Gevrey Classes, Exponential Bump Functions, and Telescoping Partitions of Unity

This module develops the one-dimensional Gevrey regularity class `IsGevreyClass`, proves that
Mathlib's smooth exponential transition `expNegInvGlue` belongs to Gevrey class $2$ via Cauchy's
integral estimate on complex circles, and constructs compactly supported Gevrey-$2$ bump
functions, smooth step functions, and telescoping integer-shift partitions of unity.

## Main declarations

- `IsGevreyClass`, `isGevreyClass_def`, `isGevreyClass_iff`,
  `IsGevreyClass.exists_admissible_bound`: uniform one-dimensional Gevrey-$s$ regularity predicate
  and super-exponential Gevrey-$2$ admissibility bound $|f^{(n)}(x)| \le (C_0(n+2))^{C_0(n+2)}$.
- `IsGevreyClass.const`, `zero`, `neg`, `add`, `sub`, `smul`, `comp_sub`, `comp_sub_const`,
  `comp_add_const`, `comp_neg`, `comp_mul_const`, `mul`, `deriv`, `iteratedDeriv`, `mul_pow`,
  `integral_Iic`: closure properties of `IsGevreyClass`.
- `isGevreyClass_two_expNegInvGlue`: `expNegInvGlue` lies in Gevrey class $2$.
- `gevreyBump`, `isGevreyClass_two_gevreyBump`, `hasCompactSupport_gevreyBump`,
  `integral_gevreyBump_pos`: compactly supported Gevrey-$2$ bump on $[0, 1]$.
- `gevreyStep`, `isGevreyClass_two_gevreyStep`, `gevreyStep_eq_zero_of_nonpos`,
  `gevreyStep_eq_one_of_one_le`: quotient-free Gevrey-$2$ step function.
- `gevreyPartition`, `isGevreyClass_two_gevreyPartition`, `hasCompactSupport_gevreyPartition`,
  `contDiff_iteratedDeriv_gevreyPartition`, `tsum_gevreyPartition_int`,
  `tsum_iteratedDeriv_gevreyPartition_int`, `finset_sum_gevreyPartition_int`,
  `finset_sum_iteratedDeriv_gevreyPartition_int`:
  telescoping Gevrey-$2$ partition of unity on $[0, 2]$ with vanishing derivative sums.
- `exists_isGevreyClass_two_compactSupport`, `not_isGevreyClass_two_abs`: positive and negative
  non-vacuity witnesses for `IsGevreyClass 2`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ContDiff

/-! ### Auxiliary iterated-derivative helpers -/

private lemma le_rpow_self_of_one_le {x s : ℝ} (hx : 1 ≤ x) (hs : 1 ≤ s) : x ≤ x ^ s := by
  calc
    x = x ^ (1 : ℝ) := (Real.rpow_one x).symm
    _ ≤ x ^ s := Real.rpow_le_rpow_of_exponent_le hx hs

private lemma iteratedDeriv_eq_zero_of_notMem_tsupport {f : ℝ → ℝ} {x : ℝ}
    (hx : x ∉ tsupport f) (n : ℕ) : iteratedDeriv n f x = 0 := by
  have hzero : f =ᶠ[𝓝 x] (fun _ ↦ (0 : ℝ)) := by
    have hopen : IsOpen (tsupport f)ᶜ := (isClosed_tsupport f).isOpen_compl
    filter_upwards [hopen.mem_nhds hx] with y hy
    by_contra hne
    exact hy (subset_tsupport f hne)
  rw [hzero.iteratedDeriv_eq n, iteratedDeriv_const]
  split_ifs <;> rfl

private lemma nat_succ_le_two_pow_succ (n : ℕ) : (n + 1 : ℝ) ≤ (2 : ℝ) ^ (n + 1) := by
  have h : n + 1 ≤ 2 ^ (n + 1) := by
    induction n with
    | zero => norm_num
    | succ n ih =>
      have h1 : 1 ≤ 2 ^ (n + 1) := Nat.one_le_pow _ _ (by norm_num)
      calc
        n + 1 + 1 ≤ 2 ^ (n + 1) + 2 ^ (n + 1) := by omega
        _ = 2 ^ (n + 1 + 1) := by ring
  exact_mod_cast h

/-! ### Section 1: One-Dimensional Gevrey Class -/

/-- A function $f \colon \mathbb{R} \to \mathbb{R}$ belongs to the uniform Gevrey class of index
$s \in \mathbb{R}$ if $f \in C^\infty(\mathbb{R})$ and there exists $C > 0$ such that
$|f^{(n)}(x)| \le C^{n + 1} (n!)^s$ for all $n \in \mathbb{N}$ and $x \in \mathbb{R}$. -/
def IsGevreyClass (s : ℝ) (f : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ f ∧
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (x : ℝ), |iteratedDeriv n f x| ≤ C ^ (n + 1) * (n.factorial : ℝ) ^ s

theorem isGevreyClass_def (s : ℝ) (f : ℝ → ℝ) :
    IsGevreyClass s f =
      (ContDiff ℝ ∞ f ∧
        ∃ C : ℝ, 0 < C ∧
          ∀ (n : ℕ) (x : ℝ), |iteratedDeriv n f x| ≤ C ^ (n + 1) * (n.factorial : ℝ) ^ s) := rfl

@[simp, grind =]
theorem isGevreyClass_iff {s : ℝ} {f : ℝ → ℝ} :
    IsGevreyClass s f ↔
      ContDiff ℝ ∞ f ∧
        ∃ C : ℝ, 0 < C ∧
          ∀ (n : ℕ) (x : ℝ), |iteratedDeriv n f x| ≤ C ^ (n + 1) * (n.factorial : ℝ) ^ s :=
  Iff.rfl

namespace IsGevreyClass

/-- Every Gevrey function is smooth ($C^\infty$). -/
theorem contDiff {s : ℝ} {f : ℝ → ℝ} (hf : IsGevreyClass s f) : ContDiff ℝ ∞ f := hf.1

/-- Extract the uniform Gevrey derivative growth constant for `f`. -/
theorem exists_bound {s : ℝ} {f : ℝ → ℝ} (hf : IsGevreyClass s f) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (n : ℕ) (x : ℝ), |iteratedDeriv n f x| ≤ C ^ (n + 1) * (n.factorial : ℝ) ^ s := hf.2

/-- Monotonicity of Gevrey classes in the Gevrey index $s$. -/
theorem mono {s s' : ℝ} (hss' : s ≤ s') {f : ℝ → ℝ} (hf : IsGevreyClass s f) :
    IsGevreyClass s' f := by
  refine ⟨hf.1, ?_⟩
  obtain ⟨C, hC, hbound⟩ := hf.2
  refine ⟨C, hC, fun n x ↦ (hbound n x).trans ?_⟩
  have hfac : (1 : ℝ) ≤ (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hfac hss') (by positivity)

/-- Every constant function lies in every Gevrey class `IsGevreyClass s`. -/
theorem const (s c : ℝ) : IsGevreyClass s (fun _ ↦ c) := by
  refine ⟨contDiff_const, |c| + 1, by positivity, fun n _ ↦ ?_⟩
  cases n with
  | zero =>
    simp only [iteratedDeriv_zero, Nat.zero_add, pow_one, Nat.factorial_zero, Nat.cast_one,
      Real.one_rpow, mul_one]
    linarith [abs_nonneg c]
  | succ n =>
    rw [iteratedDeriv_const]; simp only [Nat.succ_ne_zero, ↓reduceIte, abs_zero]; positivity

/-- The zero function lies in every Gevrey class `IsGevreyClass s`. -/
theorem zero (s : ℝ) : IsGevreyClass s (fun _ ↦ (0 : ℝ)) := IsGevreyClass.const s 0

/-- Negation preserves `IsGevreyClass s`. -/
theorem neg {s : ℝ} {f : ℝ → ℝ} (hf : IsGevreyClass s f) : IsGevreyClass s (fun x ↦ -f x) := by
  refine ⟨hf.1.neg, ?_⟩
  obtain ⟨C, hC, hbound⟩ := hf.2
  exact ⟨C, hC, fun n x ↦ by
    change |iteratedDeriv n (-f) x| ≤ _
    rw [iteratedDeriv_neg, abs_neg]; exact hbound n x⟩

/-- Scalar multiplication preserves `IsGevreyClass s`. -/
theorem smul {s : ℝ} {f : ℝ → ℝ} (c : ℝ) (hf : IsGevreyClass s f) :
    IsGevreyClass s (fun x ↦ c * f x) := by
  refine ⟨contDiff_const.mul hf.1, ?_⟩
  obtain ⟨C, hC, hbound⟩ := hf.2
  refine ⟨(|c| + 1) * C, by positivity, fun n x ↦ ?_⟩
  rw [iteratedDeriv_const_mul_field, abs_mul]
  have hc1 : |c| ≤ (|c| + 1) ^ (n + 1) :=
    (le_add_of_nonneg_right zero_le_one).trans <|
      by simpa only [pow_one] using pow_le_pow_right₀ (by linarith [abs_nonneg c]) (Nat.succ_pos n)
  calc
    |c| * |iteratedDeriv n f x|
      ≤ (|c| + 1) ^ (n + 1) * (C ^ (n + 1) * (n.factorial : ℝ) ^ s) :=
        mul_le_mul hc1 (hbound n x) (abs_nonneg _) (by positivity)
    _ = ((|c| + 1) * C) ^ (n + 1) * (n.factorial : ℝ) ^ s := by rw [mul_pow, mul_assoc]

/-- Addition preserves `IsGevreyClass s`. -/
theorem add {s : ℝ} {f g : ℝ → ℝ} (hf : IsGevreyClass s f) (hg : IsGevreyClass s g) :
    IsGevreyClass s (fun x ↦ f x + g x) := by
  refine ⟨hf.1.add hg.1, ?_⟩
  obtain ⟨Cf, hCf, hbf⟩ := hf.2
  obtain ⟨Cg, hCg, hbg⟩ := hg.2
  let M : ℝ := max Cf Cg
  have hM : 0 < M := lt_of_lt_of_le hCf (le_max_left _ _)
  refine ⟨2 * M, by positivity, fun n x ↦ ?_⟩
  have hadd : iteratedDeriv n (fun x ↦ f x + g x) x =
      iteratedDeriv n f x + iteratedDeriv n g x :=
    iteratedDeriv_add (hf.1.contDiffAt.of_le (by simp)) (hg.1.contDiffAt.of_le (by simp))
  rw [hadd]
  have h2pow : (2 : ℝ) ≤ 2 ^ (n + 1) := by
    simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.succ_pos n)
  calc
    |iteratedDeriv n f x + iteratedDeriv n g x|
      ≤ Cf ^ (n + 1) * (n.factorial : ℝ) ^ s + Cg ^ (n + 1) * (n.factorial : ℝ) ^ s :=
        (abs_add_le _ _).trans (add_le_add (hbf n x) (hbg n x))
    _ ≤ M ^ (n + 1) * (n.factorial : ℝ) ^ s + M ^ (n + 1) * (n.factorial : ℝ) ^ s := by
        gcongr; exacts [le_max_left _ _, le_max_right _ _]
    _ = 2 * (M ^ (n + 1) * (n.factorial : ℝ) ^ s) := by ring
    _ ≤ 2 ^ (n + 1) * (M ^ (n + 1) * (n.factorial : ℝ) ^ s) :=
        mul_le_mul_of_nonneg_right h2pow (by positivity)
    _ = (2 * M) ^ (n + 1) * (n.factorial : ℝ) ^ s := by rw [mul_pow, mul_assoc]

/-- Subtraction preserves `IsGevreyClass s`. -/
theorem sub {s : ℝ} {f g : ℝ → ℝ} (hf : IsGevreyClass s f) (hg : IsGevreyClass s g) :
    IsGevreyClass s (fun x ↦ f x - g x) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

/-- Composition with translation $x \mapsto x + a$ preserves `IsGevreyClass s`. -/
theorem comp_add_const {s : ℝ} {f : ℝ → ℝ} (a : ℝ) (hf : IsGevreyClass s f) :
    IsGevreyClass s (fun x ↦ f (x + a)) := by
  refine ⟨hf.1.comp (contDiff_id.add contDiff_const), ?_⟩
  obtain ⟨C, hC, hbound⟩ := hf.2
  exact ⟨C, hC, fun n x ↦ by rw [iteratedDeriv_comp_add_const]; exact hbound n (x + a)⟩

/-- Composition with translation $x \mapsto x - a$ preserves `IsGevreyClass s`. -/
theorem comp_sub_const {s : ℝ} {f : ℝ → ℝ} (a : ℝ) (hf : IsGevreyClass s f) :
    IsGevreyClass s (fun x ↦ f (x - a)) := by
  simpa only [sub_eq_add_neg] using hf.comp_add_const (-a)

/-- Composition with reflection $x \mapsto -x$ preserves `IsGevreyClass s`. -/
theorem comp_neg {s : ℝ} {f : ℝ → ℝ} (hf : IsGevreyClass s f) :
    IsGevreyClass s (fun x ↦ f (-x)) := by
  refine ⟨hf.1.comp contDiff_neg, ?_⟩
  obtain ⟨C, hC, hbound⟩ := hf.2
  refine ⟨C, hC, fun n x ↦ ?_⟩
  rw [iteratedDeriv_comp_neg, smul_eq_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  exact hbound n (-x)

/-- Composition with reflection-translation $x \mapsto a - x$ preserves `IsGevreyClass s`. -/
theorem comp_sub {s : ℝ} {f : ℝ → ℝ} (a : ℝ) (hf : IsGevreyClass s f) :
    IsGevreyClass s (fun x ↦ f (a - x)) := by
  refine ⟨hf.1.comp (contDiff_const.sub contDiff_id), ?_⟩
  obtain ⟨C, hC, hbound⟩ := hf.2
  refine ⟨C, hC, fun n x ↦ ?_⟩
  rw [iteratedDeriv_comp_const_sub]; dsimp only
  rw [smul_eq_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  exact hbound n (a - x)

/-- Composition with linear scaling $x \mapsto a \cdot x$ preserves `IsGevreyClass s`. -/
theorem comp_mul_const {s : ℝ} {f : ℝ → ℝ} (a : ℝ) (hf : IsGevreyClass s f) :
    IsGevreyClass s (fun x ↦ f (a * x)) := by
  refine ⟨hf.1.comp (contDiff_const.mul contDiff_id), ?_⟩
  obtain ⟨C, hC, hbound⟩ := hf.2
  refine ⟨(|a| + 1) * C, by positivity, fun n x ↦ ?_⟩
  rw [iteratedDeriv_comp_const_mul (hf.1.of_le (by simp)) a, abs_mul, abs_pow]
  have ha : |a| ^ n ≤ (|a| + 1) ^ (n + 1) :=
    (pow_le_pow_left₀ (abs_nonneg a) (by linarith) n).trans
      (pow_le_pow_right₀ (by linarith [abs_nonneg a]) (Nat.le_succ n))
  calc
    |a| ^ n * |iteratedDeriv n f (a * x)|
      ≤ (|a| + 1) ^ (n + 1) * (C ^ (n + 1) * (n.factorial : ℝ) ^ s) :=
        mul_le_mul ha (hbound n (a * x)) (abs_nonneg _) (by positivity)
    _ = ((|a| + 1) * C) ^ (n + 1) * (n.factorial : ℝ) ^ s := by rw [mul_pow, mul_assoc]

/-- Pointwise multiplication preserves `IsGevreyClass s` whenever $1 \le s$, proved via the
Leibniz rule. -/
theorem mul {s : ℝ} (hs : 1 ≤ s) {f g : ℝ → ℝ} (hf : IsGevreyClass s f) (hg : IsGevreyClass s g) :
    IsGevreyClass s (fun x ↦ f x * g x) := by
  refine ⟨hf.1.mul hg.1, ?_⟩
  obtain ⟨Cf, hCf, hbf⟩ := hf.2
  obtain ⟨Cg, hCg, hbg⟩ := hg.2
  let M : ℝ := max (max Cf Cg) 1
  have hM1 : 1 ≤ M := le_max_right _ _
  have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one hM1
  have hCfM : Cf ≤ M := (le_max_left Cf Cg).trans (le_max_left _ 1)
  have hCgM : Cg ≤ M := (le_max_right Cf Cg).trans (le_max_left _ 1)
  refine ⟨2 * M ^ 2, by positivity, fun n x ↦ ?_⟩
  have hleib : iteratedDeriv n (fun x ↦ f x * g x) x =
      ∑ i ∈ Finset.range (n + 1),
        (n.choose i : ℝ) * iteratedDeriv i f x * iteratedDeriv (n - i) g x := by
    simpa [Pi.mul_def] using
      iteratedDeriv_mul (hf.1.contDiffAt.of_le (by simp)) (hg.1.contDiffAt.of_le (by simp))
  rw [hleib]
  have hterm : ∀ i ∈ Finset.range (n + 1),
      |(n.choose i : ℝ) * iteratedDeriv i f x * iteratedDeriv (n - i) g x| ≤
        M ^ (n + 2) * (n.factorial : ℝ) ^ s := by
    intro i hi
    have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hch_rpow : (n.choose i : ℝ) ≤ (n.choose i : ℝ) ^ s :=
      le_rpow_self_of_one_le (by exact_mod_cast Nat.choose_pos hin) hs
    have hfac_eq :
        (n.choose i : ℝ) * ((i.factorial : ℝ) * ((n - i).factorial : ℝ)) = (n.factorial : ℝ) := by
      rw [← mul_assoc]; exact_mod_cast Nat.choose_mul_factorial_mul_factorial hin
    have hpow_eq : M ^ (i + 1) * M ^ (n - i + 1) = M ^ (n + 2) := by
      rw [← pow_add]; congr 1; omega
    rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    calc
      (n.choose i : ℝ) * |iteratedDeriv i f x| * |iteratedDeriv (n - i) g x|
        ≤ (n.choose i : ℝ) * (M ^ (i + 1) * (i.factorial : ℝ) ^ s) *
            (M ^ (n - i + 1) * ((n - i).factorial : ℝ) ^ s) := by
          gcongr
          · exact (hbf i x).trans (by gcongr)
          · exact (hbg (n - i) x).trans (by gcongr)
      _ = M ^ (n + 2) *
            ((n.choose i : ℝ) * ((i.factorial : ℝ) * ((n - i).factorial : ℝ)) ^ s) := by
          rw [← hpow_eq, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]; ring
      _ ≤ M ^ (n + 2) *
            ((n.choose i : ℝ) ^ s * ((i.factorial : ℝ) * ((n - i).factorial : ℝ)) ^ s) := by gcongr
      _ = M ^ (n + 2) * (n.factorial : ℝ) ^ s := by
          rw [← Real.mul_rpow (Nat.cast_nonneg _) (by positivity), hfac_eq]
  have hMexp : M ^ (n + 2) ≤ (M ^ 2) ^ (n + 1) := by
    rw [← pow_mul]; exact pow_le_pow_right₀ hM1 (by omega)
  calc
    |∑ i ∈ Finset.range (n + 1),
        (n.choose i : ℝ) * iteratedDeriv i f x * iteratedDeriv (n - i) g x|
      ≤ ∑ _i ∈ Finset.range (n + 1), M ^ (n + 2) * (n.factorial : ℝ) ^ s :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm)
    _ = (n + 1 : ℝ) * (M ^ (n + 2) * (n.factorial : ℝ) ^ s) := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 : ℝ) ^ (n + 1) * ((M ^ 2) ^ (n + 1) * (n.factorial : ℝ) ^ s) := by
        gcongr; exact nat_succ_le_two_pow_succ n
    _ = (2 * M ^ 2) ^ (n + 1) * (n.factorial : ℝ) ^ s := by rw [mul_pow, mul_assoc]

/-- Differentiation preserves `IsGevreyClass s` whenever $0 \le s$. -/
theorem deriv {s : ℝ} (hs : 0 ≤ s) {f : ℝ → ℝ} (hf : IsGevreyClass s f) :
    IsGevreyClass s (_root_.deriv f) := by
  refine ⟨(contDiff_infty_iff_deriv.mp hf.1).2, ?_⟩
  obtain ⟨C, hC, hbound⟩ := hf.2
  let M : ℝ := max C 1
  have hM1 : 1 ≤ M := le_max_right C 1
  refine ⟨M ^ 2 * (2 : ℝ) ^ s, by positivity, fun n x ↦ ?_⟩
  rw [← iteratedDeriv_succ']
  have hfac : ((n + 1).factorial : ℝ) ^ s = (n + 1 : ℝ) ^ s * (n.factorial : ℝ) ^ s := by
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
      Real.mul_rpow (by positivity) (Nat.cast_nonneg _)]
  have hMexp : C ^ (n + 2) ≤ (M ^ 2) ^ (n + 1) :=
    (pow_le_pow_left₀ hC.le (le_max_left C 1) _).trans <|
      (pow_le_pow_right₀ hM1 (by omega : n + 2 ≤ 2 * (n + 1))).trans (pow_mul M 2 (n + 1)).le
  have hpow2 : (n + 1 : ℝ) ^ s ≤ ((2 : ℝ) ^ s) ^ (n + 1) :=
    (Real.rpow_le_rpow (by positivity) (nat_succ_le_two_pow_succ n) hs).trans <| by
      rw [← Real.rpow_natCast (2 : ℝ), ← Real.rpow_mul (by norm_num), mul_comm,
        Real.rpow_mul (by norm_num), Real.rpow_natCast]
  calc
    |iteratedDeriv (n + 1) f x|
      ≤ C ^ (n + 2) * (n + 1 : ℝ) ^ s * (n.factorial : ℝ) ^ s := by
        rw [mul_assoc, ← hfac]; exact hbound (n + 1) x
    _ ≤ (M ^ 2) ^ (n + 1) * ((2 : ℝ) ^ s) ^ (n + 1) * (n.factorial : ℝ) ^ s := by gcongr
    _ = (M ^ 2 * (2 : ℝ) ^ s) ^ (n + 1) * (n.factorial : ℝ) ^ s := by rw [mul_pow]

/-- Iterated differentiation preserves `IsGevreyClass s` whenever $0 \le s$. -/
theorem iteratedDeriv {s : ℝ} (hs : 0 ≤ s) (k : ℕ) {f : ℝ → ℝ} (hf : IsGevreyClass s f) :
    IsGevreyClass s (_root_.iteratedDeriv k f) := by
  induction k with
  | zero => simpa only [iteratedDeriv_zero] using hf
  | succ k ih => rw [iteratedDeriv_succ]; exact ih.deriv hs

private theorem mul_id_of_hasCompactSupport {s : ℝ} (hs : 1 ≤ s) {f : ℝ → ℝ}
    (hf : IsGevreyClass s f) (hsupp : HasCompactSupport f) :
    IsGevreyClass s (fun x ↦ x * f x) := by
  refine ⟨contDiff_id.mul hf.1, ?_⟩
  obtain ⟨C, hC, hbound⟩ := hf.2
  obtain ⟨R, hR⟩ := hsupp.isBounded.subset_closedBall (0 : ℝ)
  let R' : ℝ := max R 1
  let M : ℝ := max C 1
  have hM1 : 1 ≤ M := le_max_right C 1
  have hCM : C ≤ M := le_max_left C 1
  refine ⟨(R' + 1) * M, by positivity, fun n x ↦ ?_⟩
  by_cases hx : x ∈ tsupport f
  · have hxR : |x| ≤ R' := by
      have hx' : dist x 0 ≤ R := Metric.mem_closedBall.mp (hR hx)
      rw [Real.dist_eq, sub_zero] at hx'
      exact hx'.trans (le_max_left R 1)
    have hleib : _root_.iteratedDeriv n (fun t ↦ t * f t) x =
        ∑ i ∈ Finset.range (n + 1),
          (n.choose i : ℝ) * _root_.iteratedDeriv i id x * _root_.iteratedDeriv (n - i) f x := by
      simpa [Pi.mul_def] using iteratedDeriv_mul
        (contDiff_id.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))
        (hf.1.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))
    rw [hleib]
    cases n with
    | zero =>
      simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, Nat.choose_zero_right,
        Nat.cast_one, iteratedDeriv_zero, id_eq, one_mul, Nat.sub_zero, Nat.factorial_zero,
        Real.one_rpow, mul_one, pow_one, abs_mul]
      have h0 : |f x| ≤ C := by simpa using hbound 0 x
      exact (mul_le_mul hxR h0 (abs_nonneg _) (by positivity)).trans (by gcongr; linarith)
    | succ m =>
      have hsum :
          ∑ i ∈ Finset.range (m + 1 + 1),
            ((m + 1).choose i : ℝ) * _root_.iteratedDeriv i id x *
              _root_.iteratedDeriv (m + 1 - i) f x =
          x * _root_.iteratedDeriv (m + 1) f x + (m + 1 : ℝ) * _root_.iteratedDeriv m f x := by
        rw [Finset.sum_range_succ', Finset.sum_range_succ']
        have hrest :
            ∑ k ∈ Finset.range m,
              ((m + 1).choose (k + 1 + 1) : ℝ) * _root_.iteratedDeriv (k + 1 + 1) id x *
                _root_.iteratedDeriv (m + 1 - (k + 1 + 1)) f x = 0 :=
          Finset.sum_eq_zero fun k _ ↦ by simp [iteratedDeriv_id]
        rw [hrest, zero_add]
        simp [iteratedDeriv_id, Nat.choose_one_right, add_comm]
      rw [hsum]
      have hfac_step :
          (m + 1 : ℝ) * (m.factorial : ℝ) ^ s ≤ ((m + 1).factorial : ℝ) ^ s := by
        have hm1 : (1 : ℝ) ≤ (m + 1 : ℝ) := by exact_mod_cast Nat.succ_pos m
        calc
          (m + 1 : ℝ) * (m.factorial : ℝ) ^ s
            ≤ (m + 1 : ℝ) ^ s * (m.factorial : ℝ) ^ s :=
              mul_le_mul_of_nonneg_right (le_rpow_self_of_one_le hm1 hs) (by positivity)
          _ = ((m + 1).factorial : ℝ) ^ s := by
              rw [← Real.mul_rpow (by positivity) (Nat.cast_nonneg _), Nat.factorial_succ,
                Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      have hRpow : R' + 1 ≤ (R' + 1) ^ (m + 2) := by
        have hR1 : (1 : ℝ) ≤ R' + 1 := by linarith [le_max_right R 1]
        simpa only [pow_one] using pow_le_pow_right₀ hR1 (by omega : 1 ≤ m + 2)
      have habs :
          |x * _root_.iteratedDeriv (m + 1) f x + (m + 1 : ℝ) * _root_.iteratedDeriv m f x| ≤
            |x| * |_root_.iteratedDeriv (m + 1) f x| +
              (m + 1 : ℝ) * |_root_.iteratedDeriv m f x| := by
        calc
          _ ≤ |x * _root_.iteratedDeriv (m + 1) f x| +
                |(m + 1 : ℝ) * _root_.iteratedDeriv m f x| := abs_add_le _ _
          _ = _ := by rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ m + 1)]
      have h1 : C ^ (m + 2) ≤ M ^ (m + 2) := pow_le_pow_left₀ hC.le hCM _
      have h2 : C ^ (m + 1) ≤ M ^ (m + 2) :=
        (pow_le_pow_left₀ hC.le hCM _).trans (pow_le_pow_right₀ hM1 (Nat.le_succ _))
      have hb1 : |x| * |_root_.iteratedDeriv (m + 1) f x| ≤
          R' * (M ^ (m + 2) * ((m + 1).factorial : ℝ) ^ s) :=
        mul_le_mul hxR ((hbound (m + 1) x).trans (by gcongr)) (abs_nonneg _) (by positivity)
      have hb2 : (m + 1 : ℝ) * |_root_.iteratedDeriv m f x| ≤
          M ^ (m + 2) * ((m + 1).factorial : ℝ) ^ s := by
        calc
          (m + 1 : ℝ) * |_root_.iteratedDeriv m f x|
            ≤ C ^ (m + 1) * ((m + 1 : ℝ) * (m.factorial : ℝ) ^ s) := by
              have := mul_le_mul_of_nonneg_left (hbound m x) (by positivity : (0 : ℝ) ≤ m + 1)
              linarith
          _ ≤ M ^ (m + 2) * ((m + 1).factorial : ℝ) ^ s :=
              mul_le_mul h2 hfac_step (by positivity) (by positivity)
      calc
        |x * _root_.iteratedDeriv (m + 1) f x + (m + 1 : ℝ) * _root_.iteratedDeriv m f x|
          ≤ (R' + 1) * (M ^ (m + 2) * ((m + 1).factorial : ℝ) ^ s) := by linarith
        _ ≤ (R' + 1) ^ (m + 2) * (M ^ (m + 2) * ((m + 1).factorial : ℝ) ^ s) :=
            mul_le_mul_of_nonneg_right hRpow (by positivity)
        _ = ((R' + 1) * M) ^ (m + 2) * ((m + 1).factorial : ℝ) ^ s := by rw [mul_pow, mul_assoc]
  · rw [iteratedDeriv_eq_zero_of_notMem_tsupport (fun h ↦ hx (tsupport_mul_subset_right h)) n,
      abs_zero]
    positivity

/-- Multiplying a compactly supported Gevrey-$s$ function ($1 \le s$) by $x^k$ preserves
`IsGevreyClass s`. -/
theorem mul_pow {s : ℝ} (hs : 1 ≤ s) (k : ℕ) {f : ℝ → ℝ} (hf : IsGevreyClass s f)
    (hsupp : HasCompactSupport f) : IsGevreyClass s (fun x ↦ x ^ k * f x) := by
  induction k with
  | zero => simpa only [pow_zero, one_mul] using hf
  | succ k ih =>
    have hsupp_k : HasCompactSupport (fun x : ℝ ↦ x ^ k * f x) := hsupp.mul_left
    have hmul : IsGevreyClass s (fun x ↦ x * (x ^ k * f x)) :=
      ih.mul_id_of_hasCompactSupport hs hsupp_k
    have heq : (fun x : ℝ ↦ x ^ (k + 1) * f x) = (fun x : ℝ ↦ x * (x ^ k * f x)) := by
      funext x
      ring
    rwa [heq]

/-- The cumulative integral $x \mapsto \int_{-\infty}^x f(t)\,\mathrm{d}t$ of a compactly
supported Gevrey-$s$ function ($0 \le s$) belongs to `IsGevreyClass s`. -/
theorem integral_Iic {s : ℝ} (hs : 0 ≤ s) {f : ℝ → ℝ} (hf : IsGevreyClass s f)
    (hsupp : HasCompactSupport f) :
    IsGevreyClass s (fun x ↦ ∫ t in Set.Iic x, f t) := by
  have hcont : Continuous f := hf.1.continuous
  have hint : Integrable f := hcont.integrable_of_hasCompactSupport hsupp
  obtain ⟨R, hR⟩ := hsupp.isBounded.subset_closedBall (0 : ℝ)
  let a₀ : ℝ := -(max R 1) - 1
  have hzero_le' : ∀ t ≤ a₀, f t = 0 := fun t ht ↦ by_contra fun hne ↦ by
    have ht_mem : |t| ≤ R := by
      simpa [Real.dist_eq] using Metric.mem_closedBall.mp (hR (subset_tsupport f hne))
    linarith [neg_le_of_abs_le ht_mem, le_max_left R 1]
  have hF_eq : ∀ x : ℝ, (∫ t in Set.Iic x, f t) = ∫ t in a₀..x, f t := fun x ↦ by
    by_cases hax : a₀ ≤ x
    · rw [intervalIntegral.integral_of_le hax, ← Set.Iic_union_Ioc_eq_Iic hax,
        MeasureTheory.setIntegral_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
          hint.integrableOn hint.integrableOn,
        MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero (t := Set.Iic a₀)
          fun t ht ↦ hzero_le' t ht, zero_add]
    · push Not at hax
      rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le hax.le,
        MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero (t := Set.Iic x)
          fun t ht ↦ hzero_le' t (ht.trans hax.le),
        MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero (t := Set.Ioc x a₀)
          fun t ht ↦ hzero_le' t ht.2, neg_zero]
  have hhasDeriv : ∀ x : ℝ, HasDerivAt (fun y ↦ ∫ t in Set.Iic y, f t) (f x) x := fun x ↦ by
    rw [show (fun y ↦ ∫ t in Set.Iic y, f t) = (fun y ↦ ∫ t in a₀..y, f t) from funext hF_eq]
    exact intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable a₀ x)
      (hcont.stronglyMeasurableAtFilter volume (𝓝 x)) hcont.continuousAt
  have hderiv : _root_.deriv (fun y ↦ ∫ t in Set.Iic y, f t) = f :=
    funext fun x ↦ (hhasDeriv x).deriv
  have hsmooth : ContDiff ℝ ∞ (fun y ↦ ∫ t in Set.Iic y, f t) :=
    contDiff_infty_iff_deriv.mpr ⟨fun x ↦ (hhasDeriv x).differentiableAt, hderiv.symm ▸ hf.1⟩
  refine ⟨hsmooth, ?_⟩
  obtain ⟨C, hC, hbound⟩ := hf.2
  let M : ℝ := max (max C 1) ((∫ t, |f t|) + 1)
  have hM1 : 1 ≤ M := (le_max_right C 1).trans (le_max_left _ _)
  have hCM : C ≤ M := (le_max_left C 1).trans (le_max_left _ _)
  refine ⟨M, lt_of_lt_of_le zero_lt_one hM1, fun n x ↦ ?_⟩
  cases n with
  | zero =>
    simp only [iteratedDeriv_zero, Nat.zero_add, pow_one, Nat.factorial_zero, Nat.cast_one,
      Real.one_rpow, mul_one]
    have h1 : |∫ t in Set.Iic x, f t| ≤ ∫ t in Set.Iic x, |f t| := by
      simpa only [Real.norm_eq_abs] using
        MeasureTheory.norm_integral_le_integral_norm (μ := volume.restrict (Set.Iic x)) f
    have h2 : ∫ t in Set.Iic x, |f t| ≤ ∫ t, |f t| :=
      MeasureTheory.setIntegral_le_integral hint.abs
        (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
    linarith [le_max_right (max C 1) ((∫ t, |f t|) + 1)]
  | succ m =>
    rw [iteratedDeriv_succ', hderiv]
    have hfac : (m.factorial : ℝ) ^ s ≤ ((m + 1).factorial : ℝ) ^ s :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast Nat.factorial_le (Nat.le_succ m)) hs
    exact (hbound m x).trans <|
      (mul_le_mul (pow_le_pow_left₀ hC.le hCM _) hfac (by positivity) (by positivity)).trans <|
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hM1 (Nat.le_succ _)) (by positivity)

/-- Every Gevrey-$2$ function satisfies a uniform super-exponential admissibility estimate
$|f^{(n)}(x)| \le (C_0 (n + 2))^{C_0 (n + 2)}$. -/
theorem exists_admissible_bound {f : ℝ → ℝ} (hf : IsGevreyClass 2 f) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (n : ℕ) (x : ℝ),
      |_root_.iteratedDeriv n f x| ≤ (C₀ * (n + 2)) ^ (C₀ * (n + 2)) := by
  obtain ⟨C, hC, hbound⟩ := hf.2
  let C₀ : ℝ := max C 3
  have hC₀3 : 3 ≤ C₀ := le_max_right C 3
  have hCC₀ : C ≤ C₀ := le_max_left C 3
  refine ⟨C₀, by linarith, fun n x ↦ ?_⟩
  have hbase1 : (1 : ℝ) ≤ C₀ * (n + 2) := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hfac2 : ((n.factorial : ℝ) ^ (2 : ℝ)) ≤ (C₀ * (n + 2)) ^ (2 * n) := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    calc
      (n.factorial : ℝ) ^ 2 ≤ (((n : ℝ) + 2) ^ n) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _)
          (by exact_mod_cast (Nat.factorial_le_pow n).trans (Nat.pow_le_pow_left (by omega) n)) 2
      _ = ((n : ℝ) + 2) ^ (2 * n) := by rw [← pow_mul, mul_comm]
      _ ≤ (C₀ * (n + 2)) ^ (2 * n) :=
        pow_le_pow_left₀ (by positivity) (by nlinarith [Nat.cast_nonneg (α := ℝ) n]) _
  have hCpow : C ^ (n + 1) ≤ (C₀ * (n + 2)) ^ (n + 1) :=
    pow_le_pow_left₀ hC.le (by nlinarith [Nat.cast_nonneg (α := ℝ) n]) _
  calc
    |_root_.iteratedDeriv n f x|
      ≤ (C₀ * (n + 2)) ^ (n + 1) * (C₀ * (n + 2)) ^ (2 * n) :=
        (hbound n x).trans (by gcongr)
    _ = (C₀ * (n + 2)) ^ (((3 * n + 1 : ℕ) : ℝ)) := by
        rw [← pow_add, show n + 1 + 2 * n = 3 * n + 1 by omega, Real.rpow_natCast]
    _ ≤ (C₀ * (n + 2)) ^ (C₀ * (n + 2)) :=
        Real.rpow_le_rpow_of_exponent_le hbase1
          (by push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) n])

end IsGevreyClass

/-! ### Section 2: `expNegInvGlue` is Gevrey-$2$ via Cauchy's Integral Estimate -/

private lemma iteratedDeriv_expNegInvGlue_eq_zero_of_nonpos (n : ℕ) {x : ℝ} (hx : x ≤ 0) :
    iteratedDeriv n expNegInvGlue x = 0 := by
  have h0 : Set.EqOn expNegInvGlue (fun _ ↦ (0 : ℝ)) (Set.Iio 0) :=
    fun _ hy ↦ expNegInvGlue.zero_of_nonpos hy.le
  have hIio : Set.EqOn (iteratedDeriv n expNegInvGlue) (fun _ ↦ (0 : ℝ)) (Set.Iio 0) :=
    fun y hy ↦ by
      rw [h0.iteratedDeriv_of_isOpen isOpen_Iio n hy, iteratedDeriv_const]
      split_ifs <;> rfl
  have hcl := hIio.closure
    ((expNegInvGlue.contDiff (n := ⊤)).continuous_iteratedDeriv n (by simp)) continuous_const
  rw [closure_Iio] at hcl
  exact hcl hx

private lemma complex_expNegInv_differentiableAt {z : ℂ} (hz : z ≠ 0) :
    DifferentiableAt ℂ (fun w : ℂ ↦ Complex.exp (-1 / w)) z :=
  ((differentiableAt_const (-1 : ℂ)).div differentiableAt_id hz).cexp

private lemma complex_expNegInv_contDiffOn :
    ContDiffOn ℂ ∞ (fun w : ℂ ↦ Complex.exp (-1 / w)) {w : ℂ | w ≠ 0} := by
  have hdiff : DifferentiableOn ℂ (fun w : ℂ ↦ Complex.exp (-1 / w)) {w : ℂ | w ≠ 0} :=
    fun w hw ↦ (complex_expNegInv_differentiableAt hw).differentiableWithinAt
  exact (hdiff.contDiffOn isOpen_ne).of_le le_top

private lemma iteratedDeriv_expNegInvGlue_ofReal (n : ℕ) {x : ℝ} (hx : 0 < x) :
    ((iteratedDeriv n expNegInvGlue x : ℝ) : ℂ) =
      iteratedDeriv n (fun w : ℂ ↦ Complex.exp (-1 / w)) (x : ℂ) := by
  induction n generalizing x with
  | zero =>
    simp only [iteratedDeriv_zero]
    have hreal : expNegInvGlue x = Real.exp (-1 / x) := by
      simp [expNegInvGlue, not_le.mpr hx, neg_div]
    rw [hreal, Complex.ofReal_exp, Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_one]
  | succ n ih =>
    have hnlt : ((n : ℕ) : WithTop ℕ∞) < ∞ := WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top n)
    have hF_deriv :
        HasDerivAt (iteratedDeriv n (fun w : ℂ ↦ Complex.exp (-1 / w)))
          (iteratedDeriv (n + 1) (fun w : ℂ ↦ Complex.exp (-1 / w)) (x : ℂ)) (x : ℂ) := by
      let V : Set ℂ := {w : ℂ | w ≠ 0}
      have hxV : (x : ℂ) ∈ V := Complex.ofReal_ne_zero.mpr hx.ne'
      have hdiffAtW : DifferentiableAt ℂ
          (iteratedDerivWithin n (fun w : ℂ ↦ Complex.exp (-1 / w)) V) (x : ℂ) :=
        (complex_expNegInv_contDiffOn.differentiableOn_iteratedDerivWithin hnlt
          isOpen_ne.uniqueDiffOn).differentiableAt (isOpen_ne.mem_nhds hxV)
      have heqW : iteratedDerivWithin n (fun w : ℂ ↦ Complex.exp (-1 / w)) V =ᶠ[𝓝 (x : ℂ)]
          iteratedDeriv n (fun w : ℂ ↦ Complex.exp (-1 / w)) := by
        filter_upwards [isOpen_ne.mem_nhds hxV] with w hw
        exact iteratedDerivWithin_of_isOpen isOpen_ne hw
      rw [iteratedDeriv_succ]
      exact (hdiffAtW.congr_of_eventuallyEq heqW.symm).hasDerivAt
    have h1 :
        HasDerivAt (fun y : ℝ ↦ ((iteratedDeriv n expNegInvGlue y : ℝ) : ℂ))
          (iteratedDeriv (n + 1) (fun w : ℂ ↦ Complex.exp (-1 / w)) (x : ℂ)) x := by
      refine hF_deriv.comp_ofReal.congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
      exact ih hy
    have hreal_deriv :
        HasDerivAt (iteratedDeriv n expNegInvGlue)
          (iteratedDeriv (n + 1) expNegInvGlue x) x := by
      rw [iteratedDeriv_succ]
      exact ((expNegInvGlue.contDiff (n := ⊤)).differentiable_iteratedDeriv n hnlt x).hasDerivAt
    exact hreal_deriv.ofReal_comp.unique h1

/-- Mathlib's smooth exponential glue function `expNegInvGlue` belongs to Gevrey class $2$,
with uniform bound $|(\mathrm{expNegInvGlue})^{(n)}(x)| \le 9^{n + 1} (n!)^2$. -/
theorem isGevreyClass_two_expNegInvGlue : IsGevreyClass 2 expNegInvGlue := by
  refine ⟨expNegInvGlue.contDiff (n := ⊤), 9, by norm_num, fun n x ↦ ?_⟩
  by_cases hx : x ≤ 0
  · rw [iteratedDeriv_expNegInvGlue_eq_zero_of_nonpos n hx, abs_zero]; positivity
  · push Not at hx
    let F : ℂ → ℂ := fun w ↦ Complex.exp (-1 / w)
    have hR : 0 < x / 2 := half_pos hx
    have hclosed_ne : ∀ z ∈ Metric.closedBall (x : ℂ) (x / 2),
        x / 2 ≤ z.re ∧ ‖z‖ ≤ 3 * x / 2 ∧ z ≠ 0 := by
      intro z hz
      have hdist : ‖z - (x : ℂ)‖ ≤ x / 2 := by
        simpa [Metric.mem_closedBall, dist_eq_norm] using hz
      have hre_abs : |z.re - x| ≤ x / 2 := by
        simpa using (Complex.abs_re_le_norm (z - (x : ℂ))).trans hdist
      have hre_ge : x / 2 ≤ z.re := by linarith [(abs_le.mp hre_abs).1]
      have hnorm_le : ‖z‖ ≤ 3 * x / 2 := by
        have htri : ‖z‖ ≤ ‖(x : ℂ)‖ + ‖z - (x : ℂ)‖ := by
          simpa only [add_sub_cancel] using norm_add_le (x : ℂ) (z - (x : ℂ))
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx] at htri
        linarith
      exact ⟨hre_ge, hnorm_le, fun h0 ↦ by rw [h0, Complex.zero_re] at hre_ge; linarith⟩
    have hdiff_cl : DiffContOnCl ℂ F (Metric.ball (x : ℂ) (x / 2)) :=
      ⟨fun z hz ↦ (complex_expNegInv_differentiableAt
        (hclosed_ne z (Metric.ball_subset_closedBall hz)).2.2).differentiableWithinAt,
        fun z hz ↦ (complex_expNegInv_differentiableAt
          (hclosed_ne z (Metric.closure_ball_subset_closedBall hz)).2.2).continuousAt
            |>.continuousWithinAt⟩
    have hsphere : ∀ z ∈ Metric.sphere (x : ℂ) (x / 2), ‖F z‖ ≤ Real.exp (-2 / (9 * x)) := by
      intro z hz
      obtain ⟨hre_ge, hnorm_le, hne⟩ := hclosed_ne z (Metric.sphere_subset_closedBall hz)
      change ‖Complex.exp (-1 / z)‖ ≤ Real.exp (-2 / (9 * x))
      rw [Complex.norm_exp]
      refine Real.exp_le_exp.mpr ?_
      rw [neg_div, one_div, Complex.neg_re, Complex.inv_re, Complex.normSq_eq_norm_sq, neg_div]
      have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hne
      have hnorm_sq : ‖z‖ ^ 2 ≤ 9 * x ^ 2 / 4 := by
        have := pow_le_pow_left₀ hnorm_pos.le hnorm_le 2; linarith
      have hquot : 2 / (9 * x) ≤ z.re / ‖z‖ ^ 2 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
      linarith
    have hcauchy : ‖iteratedDeriv n F (x : ℂ)‖ ≤
        (n.factorial : ℝ) * Real.exp (-2 / (9 * x)) / (x / 2) ^ n :=
      Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hR hdiff_cl hsphere
    rw [show |iteratedDeriv n expNegInvGlue x| = ‖iteratedDeriv n F (x : ℂ)‖ by
      rw [← iteratedDeriv_expNegInvGlue_ofReal n hx, Complex.norm_real, Real.norm_eq_abs]]
    let u : ℝ := 2 / (9 * x)
    have hu_pos : 0 < u := by positivity
    have hu_bound : u ^ n * Real.exp (-u) ≤ (n.factorial : ℝ) := by
      have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
      have hmul : u ^ n ≤ (n.factorial : ℝ) * Real.exp u := by
        rw [mul_comm]
        exact (div_le_iff₀ hfac_pos).mp (Real.pow_div_factorial_le_exp u hu_pos.le n)
      rw [Real.exp_neg]
      calc
        u ^ n * (Real.exp u)⁻¹ ≤ (n.factorial : ℝ) * Real.exp u * (Real.exp u)⁻¹ :=
          mul_le_mul_of_nonneg_right hmul (inv_nonneg.mpr (Real.exp_pos u).le)
        _ = (n.factorial : ℝ) := by field_simp
    have hrewrite :
        (n.factorial : ℝ) * Real.exp (-2 / (9 * x)) / (x / 2) ^ n =
          9 ^ n * (n.factorial : ℝ) * (u ^ n * Real.exp (-u)) := by
      have h1 : (x / 2)⁻¹ = 9 * u := by dsimp only [u]; field_simp
      have h2 : -2 / (9 * x) = -u := by dsimp only [u]; ring
      rw [div_eq_mul_inv, ← inv_pow, h1, mul_pow, h2]; ring
    calc
      ‖iteratedDeriv n F (x : ℂ)‖
        ≤ 9 ^ n * (n.factorial : ℝ) * (u ^ n * Real.exp (-u)) := hrewrite ▸ hcauchy
      _ ≤ 9 ^ n * (n.factorial : ℝ) * (n.factorial : ℝ) :=
          mul_le_mul_of_nonneg_left hu_bound (by positivity)
      _ = 9 ^ n * (n.factorial : ℝ) ^ (2 : ℝ) := by
          rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq, mul_assoc]
      _ ≤ 9 ^ (n + 1) * (n.factorial : ℝ) ^ (2 : ℝ) :=
          mul_le_mul_of_nonneg_right
            (pow_le_pow_right₀ (by norm_num) (Nat.le_succ n)) (by positivity)

/-! ### Section 3: Compactly Supported Gevrey-$2$ Bump, Step Function, and Partition of Unity -/

/-- Canonical compactly supported Gevrey-$2$ bump function supported on $[0, 1]$, defined by
`expNegInvGlue x * expNegInvGlue (1 - x)`. -/
noncomputable def gevreyBump (x : ℝ) : ℝ :=
  expNegInvGlue x * expNegInvGlue (1 - x)

theorem gevreyBump_def (x : ℝ) :
    gevreyBump x = expNegInvGlue x * expNegInvGlue (1 - x) := rfl

/-- `gevreyBump` belongs to Gevrey class $2$. -/
theorem isGevreyClass_two_gevreyBump : IsGevreyClass 2 gevreyBump :=
  isGevreyClass_two_expNegInvGlue.mul (by norm_num) (isGevreyClass_two_expNegInvGlue.comp_sub 1)

/-- `gevreyBump` is smooth ($C^\infty$). -/
theorem contDiff_gevreyBump : ContDiff ℝ ∞ gevreyBump :=
  isGevreyClass_two_gevreyBump.contDiff

/-- `gevreyBump` is everywhere nonnegative. -/
theorem gevreyBump_nonneg (x : ℝ) : 0 ≤ gevreyBump x :=
  mul_nonneg (expNegInvGlue.nonneg x) (expNegInvGlue.nonneg (1 - x))

/-- `gevreyBump` is symmetric about $1/2$: `gevreyBump (1 - x) = gevreyBump x`. -/
theorem gevreyBump_symm (x : ℝ) : gevreyBump (1 - x) = gevreyBump x := by
  rw [gevreyBump_def, gevreyBump_def, sub_sub_cancel, mul_comm]

/-- `gevreyBump` is strictly positive on $(0, 1)$. -/
theorem gevreyBump_pos {x : ℝ} (hx : x ∈ Set.Ioo 0 1) : 0 < gevreyBump x :=
  mul_pos (expNegInvGlue.pos_of_pos hx.1) (expNegInvGlue.pos_of_pos (sub_pos.mpr hx.2))

/-- `gevreyBump` vanishes for $x \le 0$. -/
theorem gevreyBump_eq_zero_of_nonpos {x : ℝ} (hx : x ≤ 0) : gevreyBump x = 0 := by
  rw [gevreyBump_def, expNegInvGlue.zero_of_nonpos hx, zero_mul]

/-- `gevreyBump` vanishes for $1 \le x$. -/
theorem gevreyBump_eq_zero_of_one_le {x : ℝ} (hx : 1 ≤ x) : gevreyBump x = 0 := by
  rw [gevreyBump_def, expNegInvGlue.zero_of_nonpos (x := 1 - x) (by linarith), mul_zero]

/-- `gevreyBump` vanishes outside $[0, 1]$. -/
theorem gevreyBump_eq_zero_of_notMem_Icc {x : ℝ} (hx : x ∉ Set.Icc 0 1) : gevreyBump x = 0 := by
  rcases not_and_or.mp hx with h | h
  · exact gevreyBump_eq_zero_of_nonpos (not_le.mp h).le
  · exact gevreyBump_eq_zero_of_one_le (not_le.mp h).le

/-- The topological support of `gevreyBump` is contained in $[0, 1]$. -/
theorem tsupport_gevreyBump_subset : tsupport gevreyBump ⊆ Set.Icc 0 1 :=
  closure_minimal
    (fun _ hx ↦ by_contra fun h ↦ hx (gevreyBump_eq_zero_of_notMem_Icc h)) isClosed_Icc

/-- `gevreyBump` has compact support. -/
theorem hasCompactSupport_gevreyBump : HasCompactSupport gevreyBump :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc fun _ hx ↦
    by_contra fun h ↦ hx (gevreyBump_eq_zero_of_notMem_Icc h)

/-- `gevreyBump` is Lebesgue integrable on $\mathbb{R}$. -/
theorem integrable_gevreyBump : Integrable gevreyBump :=
  contDiff_gevreyBump.continuous.integrable_of_hasCompactSupport hasCompactSupport_gevreyBump

/-- The total integral of `gevreyBump` over $\mathbb{R}$ is strictly positive. -/
theorem integral_gevreyBump_pos : 0 < ∫ t, gevreyBump t :=
  contDiff_gevreyBump.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero
    hasCompactSupport_gevreyBump gevreyBump_nonneg
    (gevreyBump_pos (by norm_num : (1 / 2 : ℝ) ∈ Set.Ioo 0 1)).ne'

/-- Normalized Gevrey-$2$ step function transitioning smoothly from $0$ on $(-\infty, 0]$ to $1$
on $[1, \infty)$, defined without quotients as
$(\int_{\mathbb{R}} \psi)^{-1} \int_{-\infty}^x \psi(t)\,\mathrm{d}t$. -/
noncomputable def gevreyStep (x : ℝ) : ℝ :=
  (∫ t, gevreyBump t)⁻¹ * ∫ t in Set.Iic x, gevreyBump t

theorem gevreyStep_def (x : ℝ) :
    gevreyStep x = (∫ t, gevreyBump t)⁻¹ * ∫ t in Set.Iic x, gevreyBump t := rfl

/-- `gevreyStep` belongs to Gevrey class $2$. -/
theorem isGevreyClass_two_gevreyStep : IsGevreyClass 2 gevreyStep :=
  (isGevreyClass_two_gevreyBump.integral_Iic (by norm_num) hasCompactSupport_gevreyBump).smul _

/-- `gevreyStep` is smooth ($C^\infty$). -/
theorem contDiff_gevreyStep : ContDiff ℝ ∞ gevreyStep :=
  isGevreyClass_two_gevreyStep.contDiff

/-- `gevreyStep` vanishes for $x \le 0$. -/
theorem gevreyStep_eq_zero_of_nonpos {x : ℝ} (hx : x ≤ 0) : gevreyStep x = 0 := by
  rw [gevreyStep_def]
  have hzero : ∫ t in Set.Iic x, gevreyBump t = 0 :=
    MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun _ ht ↦
      gevreyBump_eq_zero_of_nonpos (ht.trans hx)
  rw [hzero, mul_zero]

/-- `gevreyStep` equals $1$ for $1 \le x$. -/
theorem gevreyStep_eq_one_of_one_le {x : ℝ} (hx : 1 ≤ x) : gevreyStep x = 1 := by
  rw [gevreyStep_def]
  have hcompl : ∫ t in (Set.Iic x)ᶜ, gevreyBump t = 0 :=
    MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦
      gevreyBump_eq_zero_of_one_le (hx.trans (not_le.mp ht).le)
  have hadd := MeasureTheory.integral_add_compl (measurableSet_Iic (a := x)) integrable_gevreyBump
  rw [show ∫ t in Set.Iic x, gevreyBump t = ∫ t, gevreyBump t by linarith,
    inv_mul_cancel₀ integral_gevreyBump_pos.ne']

/-- `gevreyStep` is everywhere nonnegative. -/
theorem gevreyStep_nonneg (x : ℝ) : 0 ≤ gevreyStep x :=
  mul_nonneg (inv_nonneg.mpr integral_gevreyBump_pos.le)
    (MeasureTheory.setIntegral_nonneg measurableSet_Iic fun t _ ↦ gevreyBump_nonneg t)

/-- `gevreyStep` is bounded above by $1$. -/
theorem gevreyStep_le_one (x : ℝ) : gevreyStep x ≤ 1 := by
  rw [gevreyStep_def]
  have hle : ∫ t in Set.Iic x, gevreyBump t ≤ ∫ t, gevreyBump t :=
    MeasureTheory.setIntegral_le_integral integrable_gevreyBump
      (Filter.Eventually.of_forall gevreyBump_nonneg)
  calc
    (∫ t, gevreyBump t)⁻¹ * ∫ t in Set.Iic x, gevreyBump t
      ≤ (∫ t, gevreyBump t)⁻¹ * ∫ t, gevreyBump t :=
        mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr integral_gevreyBump_pos.le)
    _ = 1 := inv_mul_cancel₀ integral_gevreyBump_pos.ne'

/-- Compactly supported Gevrey-$2$ telescoping partition-of-unity generator on $[0, 2]$, defined
by `gevreyStep x - gevreyStep (x - 1)`. -/
noncomputable def gevreyPartition (x : ℝ) : ℝ :=
  gevreyStep x - gevreyStep (x - 1)

theorem gevreyPartition_def (x : ℝ) :
    gevreyPartition x = gevreyStep x - gevreyStep (x - 1) := rfl

/-- `gevreyPartition` belongs to Gevrey class $2$. -/
theorem isGevreyClass_two_gevreyPartition : IsGevreyClass 2 gevreyPartition :=
  isGevreyClass_two_gevreyStep.sub (isGevreyClass_two_gevreyStep.comp_sub_const 1)

/-- `gevreyPartition` is smooth ($C^\infty$). -/
theorem contDiff_gevreyPartition : ContDiff ℝ ∞ gevreyPartition :=
  isGevreyClass_two_gevreyPartition.contDiff

/-- Every iterated derivative of `gevreyPartition` is smooth ($C^\infty$). -/
theorem contDiff_iteratedDeriv_gevreyPartition (k : ℕ) :
    ContDiff ℝ ∞ (iteratedDeriv k gevreyPartition) :=
  (isGevreyClass_two_gevreyPartition.iteratedDeriv (by norm_num) k).contDiff

/-- `gevreyPartition` vanishes for $x \le 0$. -/
theorem gevreyPartition_eq_zero_of_nonpos {x : ℝ} (hx : x ≤ 0) : gevreyPartition x = 0 := by
  rw [gevreyPartition_def, gevreyStep_eq_zero_of_nonpos hx,
    gevreyStep_eq_zero_of_nonpos (by linarith), sub_zero]

/-- `gevreyPartition` vanishes for $2 \le x$. -/
theorem gevreyPartition_eq_zero_of_two_le {x : ℝ} (hx : 2 ≤ x) : gevreyPartition x = 0 := by
  rw [gevreyPartition_def, gevreyStep_eq_one_of_one_le (by linarith),
    gevreyStep_eq_one_of_one_le (by linarith), sub_self]

/-- `gevreyPartition` vanishes outside $[0, 2]$. -/
theorem gevreyPartition_eq_zero_of_notMem_Icc {x : ℝ} (hx : x ∉ Set.Icc 0 2) :
    gevreyPartition x = 0 := by
  rcases not_and_or.mp hx with h | h
  · exact gevreyPartition_eq_zero_of_nonpos (not_le.mp h).le
  · exact gevreyPartition_eq_zero_of_two_le (not_le.mp h).le

/-- The topological support of `gevreyPartition` is contained in $[0, 2]$. -/
theorem tsupport_gevreyPartition_subset : tsupport gevreyPartition ⊆ Set.Icc 0 2 :=
  closure_minimal
    (fun _ hx ↦ by_contra fun h ↦ hx (gevreyPartition_eq_zero_of_notMem_Icc h)) isClosed_Icc

/-- `gevreyPartition` has compact support. -/
theorem hasCompactSupport_gevreyPartition : HasCompactSupport gevreyPartition :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc fun _ hx ↦
    by_contra fun h ↦ hx (gevreyPartition_eq_zero_of_notMem_Icc h)

/-- Every iterated derivative of `gevreyPartition` vanishes outside $[0, 2]$. -/
theorem iteratedDeriv_gevreyPartition_eq_zero_of_notMem_Icc (k : ℕ) {x : ℝ}
    (hx : x ∉ Set.Icc 0 2) : iteratedDeriv k gevreyPartition x = 0 :=
  iteratedDeriv_eq_zero_of_notMem_tsupport (fun h ↦ hx (tsupport_gevreyPartition_subset h)) k

private lemma finset_Icc_telescope (g : ℤ → ℝ) (A B : ℤ) (hAB : A ≤ B) :
    ∑ m ∈ Finset.Icc A B, (g m - g (m + 1)) = g A - g (B + 1) := by
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hAB)
  have hB : B = A + (n : ℤ) := by omega
  subst hB; clear hAB hn
  induction n with
  | zero => simp
  | succ n ih =>
    have hsplit : Finset.Icc A (A + ((n + 1 : ℕ) : ℤ)) =
        insert (A + ((n + 1 : ℕ) : ℤ)) (Finset.Icc A (A + (n : ℤ))) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem : A + ((n + 1 : ℕ) : ℤ) ∉ Finset.Icc A (A + (n : ℤ)) := by
      simp only [Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert hnotmem, ih,
      show A + (n : ℤ) + 1 = A + ((n + 1 : ℕ) : ℤ) by omega]
    ring

/-- Finite-window telescoping identity for `gevreyPartition`: for any integers $A \le B$ with
$A \le x - 1$ and $x \le B + 1$, the sum $\sum_{m = A}^B \omega(x - m)$ equals $1$. -/
theorem finset_sum_gevreyPartition_int {x : ℝ} {A B : ℤ} (hAB : A ≤ B)
    (hA : (A : ℝ) ≤ x - 1) (hB : x ≤ (B : ℝ) + 1) :
    ∑ m ∈ Finset.Icc A B, gevreyPartition (x - m) = 1 := by
  have hterm : ∀ m : ℤ, gevreyPartition (x - m) =
      gevreyStep (x - m) - gevreyStep (x - ((m + 1 : ℤ) : ℝ)) := fun m ↦ by
    rw [gevreyPartition_def]; push_cast; ring_nf
  simp_rw [hterm]
  rw [finset_Icc_telescope (fun m ↦ gevreyStep (x - m)) A B hAB,
    gevreyStep_eq_one_of_one_le (by linarith),
    gevreyStep_eq_zero_of_nonpos (by push_cast; linarith), sub_zero]

/-- For every $k \in \mathbb{N}$ and $x \in \mathbb{R}$, the integer-shift family
$m \mapsto \omega^{(k)}(x - m)$ has finite support contained in `Finset.Icc (⌊x⌋ - 2) ⌈x⌉`. -/
theorem iteratedDeriv_gevreyPartition_int_eq_zero_of_notMem (k : ℕ) (x : ℝ) {m : ℤ}
    (hm : m ∉ Finset.Icc (⌊x⌋ - 2) ⌈x⌉) :
    iteratedDeriv k gevreyPartition (x - m) = 0 := by
  refine iteratedDeriv_gevreyPartition_eq_zero_of_notMem_Icc k ?_
  simp only [Finset.mem_Icc, not_and_or, not_le] at hm
  simp only [Set.mem_Icc, not_and_or, not_le]
  rcases hm with hlt | hgt
  · right
    have hm_le : (m : ℝ) ≤ (⌊x⌋ : ℝ) - 3 := by exact_mod_cast (show m ≤ ⌊x⌋ - 3 by omega)
    linarith [Int.floor_le x]
  · left
    have hm_ge : (⌈x⌉ : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast (show ⌈x⌉ + 1 ≤ m by omega)
    linarith [Int.le_ceil x]

/-- For every $k \in \mathbb{N}$ and $x \in \mathbb{R}$, the integer-shift series
$m \mapsto \omega^{(k)}(x - m)$ is summable. -/
theorem summable_iteratedDeriv_gevreyPartition_int (k : ℕ) (x : ℝ) :
    Summable (fun m : ℤ ↦ iteratedDeriv k gevreyPartition (x - m)) :=
  summable_of_ne_finset_zero (s := Finset.Icc (⌊x⌋ - 2) ⌈x⌉) fun _ hm ↦
    iteratedDeriv_gevreyPartition_int_eq_zero_of_notMem k x hm

/-- Exact partition of unity: $\sum_{m \in \mathbb{Z}} \omega(x - m) = 1$ for every
$x \in \mathbb{R}$. -/
theorem tsum_gevreyPartition_int (x : ℝ) :
    ∑' m : ℤ, gevreyPartition (x - m) = 1 := by
  rw [tsum_eq_sum (s := Finset.Icc (⌊x⌋ - 2) ⌈x⌉) fun m hm ↦ by
    simpa only [iteratedDeriv_zero] using
      iteratedDeriv_gevreyPartition_int_eq_zero_of_notMem 0 x hm]
  have hAB : ⌊x⌋ - 2 ≤ ⌈x⌉ := by
    have : ((⌊x⌋ - 2 : ℤ) : ℝ) ≤ (⌈x⌉ : ℝ) := by
      push_cast; linarith [Int.floor_le x, Int.le_ceil x]
    exact_mod_cast this
  exact finset_sum_gevreyPartition_int hAB
    (by push_cast; linarith [Int.floor_le x]) (by linarith [Int.le_ceil x])

/-- Finite-window vanishing derivative sum: for $k \ge 1$ and any integers $A \le B$ with
$A \le x - 2$ and $x \le B$, we have $\sum_{m = A}^B \omega^{(k)}(x - m) = 0$. -/
theorem finset_sum_iteratedDeriv_gevreyPartition_int {k : ℕ} (hk : 1 ≤ k) {x : ℝ} {A B : ℤ}
    (hA : (A : ℝ) ≤ x - 2) (hB : x ≤ (B : ℝ)) :
    ∑ m ∈ Finset.Icc A B, iteratedDeriv k gevreyPartition (x - m) = 0 := by
  have hAB : A ≤ B := by exact_mod_cast (show (A : ℝ) ≤ (B : ℝ) by linarith)
  have hconst_nhds :
      (fun y : ℝ ↦ ∑ m ∈ Finset.Icc A B, gevreyPartition (y - m)) =ᶠ[𝓝 x]
        (fun _ : ℝ ↦ (1 : ℝ)) := by
    have hmem : Set.Ioo (x - 1 / 2) (x + 1 / 2) ∈ 𝓝 x :=
      isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩
    filter_upwards [hmem] with y hy
    exact finset_sum_gevreyPartition_int hAB (by linarith [hy.1]) (by linarith [hy.2])
  have hderiv_eq :
      iteratedDeriv k (fun y : ℝ ↦ ∑ m ∈ Finset.Icc A B, gevreyPartition (y - m)) x = 0 := by
    rw [hconst_nhds.iteratedDeriv_eq k, iteratedDeriv_const]
    have hk0 : k ≠ 0 := by omega
    simp [hk0]
  have hfn_eq : (fun y : ℝ ↦ ∑ m ∈ Finset.Icc A B, gevreyPartition (y - (m : ℝ))) =
      ∑ m ∈ Finset.Icc A B, (fun y : ℝ ↦ gevreyPartition (y - (m : ℝ))) := by
    funext y; simp only [Finset.sum_apply]
  have hsum_deriv :
      iteratedDeriv k (fun y : ℝ ↦ ∑ m ∈ Finset.Icc A B, gevreyPartition (y - m)) x =
        ∑ m ∈ Finset.Icc A B, iteratedDeriv k (fun y : ℝ ↦ gevreyPartition (y - m)) x := by
    rw [hfn_eq]
    refine iteratedDeriv_sum (I := Finset.Icc A B)
      (f := fun (m : ℤ) (y : ℝ) ↦ gevreyPartition (y - (m : ℝ))) fun _ _ ↦ ?_
    exact (contDiff_gevreyPartition.comp (contDiff_id.sub contDiff_const)).contDiffAt.of_le
      (WithTop.coe_le_coe.mpr le_top)
  rw [hsum_deriv] at hderiv_eq
  simpa only [iteratedDeriv_comp_sub_const] using hderiv_eq

/-- For every order $k \ge 1$ and every $x \in \mathbb{R}$, the integer-shift derivative sum
$\sum_{m \in \mathbb{Z}} \omega^{(k)}(x - m)$ vanishes identically. -/
theorem tsum_iteratedDeriv_gevreyPartition_int {k : ℕ} (hk : 1 ≤ k) (x : ℝ) :
    ∑' m : ℤ, iteratedDeriv k gevreyPartition (x - m) = 0 := by
  rw [tsum_eq_sum (s := Finset.Icc (⌊x⌋ - 2) ⌈x⌉) fun m hm ↦
    iteratedDeriv_gevreyPartition_int_eq_zero_of_notMem k x hm]
  exact finset_sum_iteratedDeriv_gevreyPartition_int hk
    (by push_cast; linarith [Int.floor_le x]) (Int.le_ceil x)

/-! ### Section 4: Positive and Negative Non-Vacuity Witnesses -/

/-- Positive non-vacuity witness: there exists a nonzero compactly supported function on
$\mathbb{R}$ belonging to Gevrey class $2$. -/
theorem exists_isGevreyClass_two_compactSupport :
    ∃ f : ℝ → ℝ, IsGevreyClass 2 f ∧ HasCompactSupport f ∧ ∃ x : ℝ, f x ≠ 0 :=
  ⟨gevreyBump, isGevreyClass_two_gevreyBump, hasCompactSupport_gevreyBump,
    1 / 2, (gevreyBump_pos (by norm_num : (1 / 2 : ℝ) ∈ Set.Ioo 0 1)).ne'⟩

/-- Negative non-tautology witness: the absolute value function $x \mapsto |x|$ on $\mathbb{R}$
does not belong to Gevrey class $2$ because it is not differentiable at $0$. -/
theorem not_isGevreyClass_two_abs : ¬ IsGevreyClass 2 (fun x : ℝ ↦ |x|) := by
  intro h
  have hdiff : DifferentiableAt ℝ (fun x : ℝ ↦ |x|) 0 := h.contDiff.differentiable (by simp) 0
  have hpos : HasDerivWithinAt (fun x : ℝ ↦ |x|) 1 (Set.Ioi 0) 0 :=
    (hasDerivAt_id (0 : ℝ)).hasDerivWithinAt.congr (fun _ hx ↦ abs_of_pos hx) (by simp)
  have hneg : HasDerivWithinAt (fun x : ℝ ↦ |x|) (-1) (Set.Iio 0) 0 :=
    (hasDerivAt_id (0 : ℝ)).neg.hasDerivWithinAt.congr (fun _ hx ↦ abs_of_neg hx) (by simp)
  have hd1 : deriv (fun x : ℝ ↦ |x|) 0 = 1 := by
    rw [← hdiff.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi 0),
      hpos.derivWithin (uniqueDiffWithinAt_Ioi 0)]
  have hd2 : deriv (fun x : ℝ ↦ |x|) 0 = -1 := by
    rw [← hdiff.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iio 0),
      hneg.derivWithin (uniqueDiffWithinAt_Iio 0)]
  linarith
