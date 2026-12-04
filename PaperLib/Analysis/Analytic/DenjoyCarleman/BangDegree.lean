/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Analytic.DenjoyCarleman.Weights
public import Mathlib.Topology.Instances.ENat

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Set.Card
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Multiplicity-Counted Zeros and Bang's Zero-Counting Theorem

This module develops the order of vanishing `PaperLib.DenjoyCarleman.zeroOrderWithin`, the total
number of zeros counted with multiplicity `PaperLib.DenjoyCarleman.zeroCountWithMult`, an iterated
Rolle's theorem with multiplicities
(`PaperLib.DenjoyCarleman.exists_antitone_iteratedDerivWithin_eq_zero`), and Bang's quantitative
zero-counting theorem for $(\mu^{|N}, M_0)$-smooth functions on compact real intervals.

## Main definitions

* **Order of vanishing**: `PaperLib.DenjoyCarleman.zeroOrderWithin`.
* **Zero count with multiplicity**: `PaperLib.DenjoyCarleman.zeroCountWithMult`.

## Main results

* **Order of vanishing**: `PaperLib.DenjoyCarleman.zeroOrderWithin_def`,
  `PaperLib.DenjoyCarleman.zeroOrderWithin_eq_zero_iff`,
  `PaperLib.DenjoyCarleman.one_le_zeroOrderWithin_iff`,
  `PaperLib.DenjoyCarleman.zero_lt_zeroOrderWithin_iff`,
  `PaperLib.DenjoyCarleman.natCast_le_zeroOrderWithin_iff`,
  `PaperLib.DenjoyCarleman.zeroOrderWithin_le_natCast_iff`,
  `PaperLib.DenjoyCarleman.zeroOrderWithin_eq_top_iff`,
  `PaperLib.DenjoyCarleman.zeroOrderWithin_neg`,
  `PaperLib.DenjoyCarleman.zeroOrderWithin_const_mul`,
  `PaperLib.DenjoyCarleman.zeroOrderWithin_reflect_Icc`,
  `PaperLib.DenjoyCarleman.zeroOrderWithin_derivWithin_add_one`.
* **Zero count with multiplicity**: `PaperLib.DenjoyCarleman.zeroCountWithMult_def`,
  `PaperLib.DenjoyCarleman.zeroCountWithMult_eq_zero_iff`,
  `PaperLib.DenjoyCarleman.le_zeroCountWithMult_of_finset`,
  `PaperLib.DenjoyCarleman.zeroCountWithMult_eq_sum_of_subset`,
  `PaperLib.DenjoyCarleman.zeroCountWithMult_neg`,
  `PaperLib.DenjoyCarleman.zeroCountWithMult_const_mul`,
  `PaperLib.DenjoyCarleman.zeroCountWithMult_reflect_Icc`,
  `PaperLib.DenjoyCarleman.finite_zero_set_of_zeroCountWithMult_lt_top`,
  `PaperLib.DenjoyCarleman.ncard_zero_set_le_toNat`,
  `PaperLib.DenjoyCarleman.zeroCountWithMult_Icc_split`.
* **Iterated Rolle's theorem**:
  `PaperLib.DenjoyCarleman.exists_antitone_iteratedDerivWithin_eq_zero`.
* **Bang's zero-counting theorem**:
  `PaperLib.DenjoyCarleman.zeroCountWithMult_lt_of_sum_inv_ge`,
  `PaperLib.DenjoyCarleman.zeroCountWithMult_le_bangDegree_of_deriv_le`,
  `PaperLib.DenjoyCarleman.zeroCountWithMult_le_bangDegree_of_pos`,
  `PaperLib.DenjoyCarleman.zeroCountWithMult_le_bangDegree`,
  `PaperLib.DenjoyCarleman.zeroCountWithMult_le_bangDegree_of_sSup`.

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

open Filter Finset Set MeasureTheory intervalIntegral
open scoped Pointwise Topology

namespace PaperLib.DenjoyCarleman

/-! ### 1. Order of Vanishing Within a Set -/

/-- The order of vanishing of $f : \mathbb{R} \to \mathbb{R}$ at $x$ within
$I \subseteq \mathbb{R}$, valued in $\mathbb{N}_\infty$: the least $n \in \mathbb{N}$ with
$f^{(n)}_I(x) \ne 0$, or $\infty$ if all iterated derivatives within $I$ vanish at $x$. -/
@[expose] noncomputable def zeroOrderWithin (f : ℝ → ℝ) (I : Set ℝ) (x : ℝ) : ℕ∞ :=
  ⨅ (n : ℕ) (_ : iteratedDerivWithin n f I x ≠ 0), (n : ℕ∞)

/-- Definitional unfolding of `zeroOrderWithin`. -/
lemma zeroOrderWithin_def (f : ℝ → ℝ) (I : Set ℝ) (x : ℝ) :
    zeroOrderWithin f I x = ⨅ (n : ℕ) (_ : iteratedDerivWithin n f I x ≠ 0), (n : ℕ∞) :=
  rfl

lemma zeroOrderWithin_le_of_ne_zero {f : ℝ → ℝ} {I : Set ℝ} {x : ℝ} {n : ℕ}
    (hn : iteratedDerivWithin n f I x ≠ 0) : zeroOrderWithin f I x ≤ n :=
  iInf₂_le n hn

/-- Characterization of `(m : ℕ∞) ≤ zeroOrderWithin f I x`: all iterated derivatives of order
strictly less than $m$ vanish at $x$. -/
@[grind =]
lemma natCast_le_zeroOrderWithin_iff (f : ℝ → ℝ) (I : Set ℝ) (x : ℝ) (m : ℕ) :
    (m : ℕ∞) ≤ zeroOrderWithin f I x ↔ ∀ k < m, iteratedDerivWithin k f I x = 0 := by
  rw [zeroOrderWithin, le_iInf₂_iff]
  refine ⟨fun h k hkm ↦ by_contra fun hk ↦ ?_, fun h k hk ↦ ?_⟩
  · have hle := Nat.cast_le.mp (h k hk); omega
  · rw [Nat.cast_le]; by_contra hlt; push Not at hlt; exact hk (h k hlt)

/-- Characterization of `zeroOrderWithin f I x ≤ m`: some iterated derivative of order $\le m$ is
nonzero at $x$. -/
@[grind =]
lemma zeroOrderWithin_le_natCast_iff (f : ℝ → ℝ) (I : Set ℝ) (x : ℝ) (m : ℕ) :
    zeroOrderWithin f I x ≤ (m : ℕ∞) ↔ ∃ k ≤ m, iteratedDerivWithin k f I x ≠ 0 := by
  refine ⟨fun h ↦ by_contra fun hall ↦ ?_, fun ⟨k, hkm, hk⟩ ↦
    le_trans (zeroOrderWithin_le_of_ne_zero hk) (Nat.cast_le.mpr hkm)⟩
  push Not at hall
  have hge : ((m + 1 : ℕ) : ℕ∞) ≤ zeroOrderWithin f I x :=
    (natCast_le_zeroOrderWithin_iff f I x (m + 1)).mpr fun k hk ↦ hall k (by omega)
  have hle := Nat.cast_le.mp (le_trans hge h); omega

@[simp, grind =]
lemma zeroOrderWithin_eq_zero_iff (f : ℝ → ℝ) (I : Set ℝ) (x : ℝ) :
    zeroOrderWithin f I x = 0 ↔ f x ≠ 0 := by
  rw [← nonpos_iff_eq_zero, ← Nat.cast_zero, zeroOrderWithin_le_natCast_iff]; simp

@[simp, grind =]
lemma one_le_zeroOrderWithin_iff (f : ℝ → ℝ) (I : Set ℝ) (x : ℝ) :
    (1 : ℕ∞) ≤ zeroOrderWithin f I x ↔ f x = 0 := by
  simpa using natCast_le_zeroOrderWithin_iff f I x 1

@[simp, grind =]
lemma zero_lt_zeroOrderWithin_iff (f : ℝ → ℝ) (I : Set ℝ) (x : ℝ) :
    0 < zeroOrderWithin f I x ↔ f x = 0 := by
  rw [pos_iff_ne_zero, ne_eq, zeroOrderWithin_eq_zero_iff, not_not]

@[grind =]
lemma zeroOrderWithin_eq_top_iff (f : ℝ → ℝ) (I : Set ℝ) (x : ℝ) :
    zeroOrderWithin f I x = ⊤ ↔ ∀ k : ℕ, iteratedDerivWithin k f I x = 0 := by
  rw [eq_top_iff]
  refine ⟨fun h k ↦ (natCast_le_zeroOrderWithin_iff f I x (k + 1)).mp
    (le_trans le_top h) k (Nat.lt_succ_self k),
    fun h ↦ le_iInf₂ fun k hk ↦ absurd (h k) hk⟩

lemma zeroOrderWithin_eq_of_iteratedDerivWithin_eq {f g : ℝ → ℝ} {I J : Set ℝ} {x y : ℝ}
    (h : ∀ k : ℕ, iteratedDerivWithin k f I x = 0 ↔ iteratedDerivWithin k g J y = 0) :
    zeroOrderWithin f I x = zeroOrderWithin g J y :=
  le_antisymm (le_iInf₂ fun n hn ↦ iInf₂_le n (mt (h n).mp hn))
    (le_iInf₂ fun n hn ↦ iInf₂_le n (mt (h n).mpr hn))

@[simp, grind =]
lemma zeroOrderWithin_neg (f : ℝ → ℝ) (I : Set ℝ) (x : ℝ) :
    zeroOrderWithin (-f) I x = zeroOrderWithin f I x :=
  zeroOrderWithin_eq_of_iteratedDerivWithin_eq fun _ ↦ by
    rw [iteratedDerivWithin_neg, neg_eq_zero]

lemma zeroOrderWithin_fun_neg (f : ℝ → ℝ) (I : Set ℝ) (x : ℝ) :
    zeroOrderWithin (fun t ↦ -f t) I x = zeroOrderWithin f I x :=
  zeroOrderWithin_neg f I x

lemma zeroOrderWithin_const_mul {c : ℝ} (hc : c ≠ 0) (f : ℝ → ℝ) (I : Set ℝ) (x : ℝ) :
    zeroOrderWithin (fun t ↦ c * f t) I x = zeroOrderWithin f I x :=
  zeroOrderWithin_eq_of_iteratedDerivWithin_eq fun _ ↦ by
    rw [iteratedDerivWithin_const_mul_field, mul_eq_zero, or_iff_right hc]

private lemma iteratedDerivWithin_reflect_Icc (f : ℝ → ℝ) (a b : ℝ) (k : ℕ) (x : ℝ) :
    iteratedDerivWithin k (fun t ↦ f (a + b - t)) (Set.Icc a b) x =
      (-1 : ℝ) ^ k * iteratedDerivWithin k f (Set.Icc a b) (a + b - x) := by
  have hset : (a + b) +ᵥ -(Set.Icc a b) = Set.Icc a b := by
    ext y
    simp only [Set.mem_vadd_set, Set.mem_neg, Set.mem_Icc, vadd_eq_add]
    exact ⟨fun ⟨_, ⟨h1, h2⟩, hy⟩ ↦ ⟨by linarith, by linarith⟩,
      fun ⟨h1, h2⟩ ↦ ⟨-(a + b - y), ⟨by linarith, by linarith⟩, by ring⟩⟩
  simpa only [hset, smul_eq_mul] using
    congrFun (iteratedDerivWithin_comp_const_sub (f := f) (n := k) (s := Set.Icc a b) (a + b)) x

/-- Reflection invariance of vanishing order on a closed interval `[a, b]`. -/
lemma zeroOrderWithin_reflect_Icc (f : ℝ → ℝ) (a b x : ℝ) :
    zeroOrderWithin (fun t ↦ f (a + b - t)) (Set.Icc a b) x =
      zeroOrderWithin f (Set.Icc a b) (a + b - x) :=
  zeroOrderWithin_eq_of_iteratedDerivWithin_eq fun k ↦ by
    rw [iteratedDerivWithin_reflect_Icc, mul_eq_zero,
      or_iff_right (pow_ne_zero k (by norm_num : (-1 : ℝ) ≠ 0))]

/-- Order shift under `derivWithin`: when $f(x) = 0$, the vanishing order of $f'_I$ at $x$ plus
$1$ equals the vanishing order of $f$ at $x$. -/
lemma zeroOrderWithin_derivWithin_add_one {f : ℝ → ℝ} {I : Set ℝ} {x : ℝ} (hx : f x = 0) :
    zeroOrderWithin (derivWithin f I) I x + 1 = zeroOrderWithin f I x := by
  have hiff : ∀ m : ℕ, (m : ℕ∞) ≤ zeroOrderWithin (derivWithin f I) I x + 1 ↔
      (m : ℕ∞) ≤ zeroOrderWithin f I x := by
    intro m; cases m with
    | zero => simp
    | succ m =>
      rw [Nat.cast_succ, ENat.add_le_add_iff_right (by simp),
        natCast_le_zeroOrderWithin_iff, ← Nat.cast_succ, natCast_le_zeroOrderWithin_iff]
      refine ⟨fun h k hk ↦ ?_,
        fun h k hk ↦ by rw [← iteratedDerivWithin_succ']; exact h _ (by omega)⟩
      cases k with
      | zero => simpa using hx
      | succ k => rw [iteratedDerivWithin_succ']; exact h k (by omega)
  refine le_antisymm ?_ ?_
  · cases h : zeroOrderWithin (derivWithin f I) I x with
    | top =>
      rw [top_add, top_le_iff, zeroOrderWithin_eq_top_iff]
      intro k; cases k with
      | zero => simpa using hx
      | succ k => rw [iteratedDerivWithin_succ']; exact (zeroOrderWithin_eq_top_iff _ _ _).mp h k
    | coe n =>
      simpa [Nat.cast_succ] using (hiff (n + 1)).mp (by rw [h, Nat.cast_succ])
  · cases h : zeroOrderWithin f I x with
    | top =>
      have htop : zeroOrderWithin (derivWithin f I) I x = ⊤ :=
        (zeroOrderWithin_eq_top_iff _ _ _).mpr fun k ↦ by
          rw [← iteratedDerivWithin_succ']
          exact (zeroOrderWithin_eq_top_iff f I x).mp h (k + 1)
      simp [htop]
    | coe n => exact (hiff n).mpr (by rw [h])

lemma natCast_le_zeroOrderWithin_derivWithin_iff {f : ℝ → ℝ} {I : Set ℝ} {x : ℝ} (hx : f x = 0)
    (m : ℕ) :
    (m : ℕ∞) ≤ zeroOrderWithin (derivWithin f I) I x ↔
      ((m + 1 : ℕ) : ℕ∞) ≤ zeroOrderWithin f I x := by
  rw [← zeroOrderWithin_derivWithin_add_one hx, Nat.cast_add, Nat.cast_one,
    ENat.add_le_add_iff_right (by simp)]

/-! ### 2. Total Number of Zeros Counted with Multiplicity -/

/-- The total number of zeros of $f : \mathbb{R} \to \mathbb{R}$ in $I \subseteq \mathbb{R}$,
counted with multiplicities (in $\mathbb{N}_\infty$). -/
@[expose] noncomputable def zeroCountWithMult (f : ℝ → ℝ) (I : Set ℝ) : ℕ∞ :=
  ∑' x : I, zeroOrderWithin f I x

/-- Definitional unfolding of `zeroCountWithMult`. -/
lemma zeroCountWithMult_def (f : ℝ → ℝ) (I : Set ℝ) :
    zeroCountWithMult f I = ∑' x : I, zeroOrderWithin f I x :=
  rfl

@[grind =]
lemma zeroCountWithMult_eq_zero_iff (f : ℝ → ℝ) (I : Set ℝ) :
    zeroCountWithMult f I = 0 ↔ ∀ x ∈ I, f x ≠ 0 := by
  rw [zeroCountWithMult, tsum_eq_zero_iff]
  simp only [Subtype.forall, zeroOrderWithin_eq_zero_iff]

lemma le_zeroCountWithMult_of_finset {f : ℝ → ℝ} {I : Set ℝ} (S : Finset ℝ)
    (hS : ∀ x ∈ S, x ∈ I) :
    ∑ x ∈ S, zeroOrderWithin f I x ≤ zeroCountWithMult f I := by
  classical
  let emb : {x // x ∈ S} ↪ I :=
    ⟨fun x ↦ ⟨x.1, hS x.1 x.2⟩, fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩
  calc ∑ x ∈ S, zeroOrderWithin f I x
      = ∑ y ∈ S.attach.map emb, zeroOrderWithin f I y.1 := by
          rw [Finset.sum_map]; exact (Finset.sum_attach S _).symm
    _ ≤ ∑' y : I, zeroOrderWithin f I y.1 := sum_le_tsum _

lemma zeroCountWithMult_eq_sum_of_subset {f : ℝ → ℝ} {I : Set ℝ} (S : Finset ℝ)
    (hSI : ∀ x ∈ S, x ∈ I) (hsub : ∀ x ∈ I, f x = 0 → x ∈ S) :
    zeroCountWithMult f I = ∑ x ∈ S, zeroOrderWithin f I x := by
  classical
  let emb : {x // x ∈ S} ↪ I :=
    ⟨fun x ↦ ⟨x.1, hSI x.1 x.2⟩, fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩
  rw [zeroCountWithMult, tsum_eq_sum (s := S.attach.map emb)]
  · rw [Finset.sum_map]; exact Finset.sum_attach S _
  · intro y hy
    rw [zeroOrderWithin_eq_zero_iff]
    exact fun hfy ↦ hy (Finset.mem_map.mpr ⟨⟨y.1, hsub y.1 y.2 hfy⟩, Finset.mem_attach S _, rfl⟩)

@[simp, grind =]
lemma zeroCountWithMult_neg (f : ℝ → ℝ) (I : Set ℝ) :
    zeroCountWithMult (-f) I = zeroCountWithMult f I := by
  simp only [zeroCountWithMult, zeroOrderWithin_neg]

lemma zeroCountWithMult_fun_neg (f : ℝ → ℝ) (I : Set ℝ) :
    zeroCountWithMult (fun t ↦ -f t) I = zeroCountWithMult f I :=
  zeroCountWithMult_neg f I

lemma zeroCountWithMult_const_mul {c : ℝ} (hc : c ≠ 0) (f : ℝ → ℝ) (I : Set ℝ) :
    zeroCountWithMult (fun t ↦ c * f t) I = zeroCountWithMult f I := by
  simp only [zeroCountWithMult, zeroOrderWithin_const_mul hc]

/-- Reflection invariance of multiplicity-counted zero count on `[a, b]`. -/
lemma zeroCountWithMult_reflect_Icc (f : ℝ → ℝ) (a b : ℝ) :
    zeroCountWithMult (fun t ↦ f (a + b - t)) (Set.Icc a b) =
      zeroCountWithMult f (Set.Icc a b) := by
  let e : Set.Icc a b ≃ Set.Icc a b :=
    { toFun := fun x ↦ ⟨a + b - x.1, ⟨by linarith [x.2.2], by linarith [x.2.1]⟩⟩
      invFun := fun x ↦ ⟨a + b - x.1, ⟨by linarith [x.2.2], by linarith [x.2.1]⟩⟩
      left_inv := fun _ ↦ Subtype.ext (by ring)
      right_inv := fun _ ↦ Subtype.ext (by ring) }
  rw [zeroCountWithMult, zeroCountWithMult,
    show (fun x : Set.Icc a b ↦ zeroOrderWithin (fun t ↦ f (a + b - t)) (Set.Icc a b) x.1) =
        fun x : Set.Icc a b ↦ zeroOrderWithin f (Set.Icc a b) (e x).1 from
      funext fun x ↦ zeroOrderWithin_reflect_Icc f a b x.1]
  exact tsum_comp_eq_tsum_of_equiv e (fun y : Set.Icc a b ↦ zeroOrderWithin f (Set.Icc a b) y.1)

/-- If `zeroCountWithMult f I < ⊤`, then every point of $I$ has finite vanishing order and the zero
set $\{x \in I : f(x) = 0\}$ is finite. -/
theorem finite_zero_set_of_zeroCountWithMult_lt_top {f : ℝ → ℝ} {I : Set ℝ}
    (h : zeroCountWithMult f I < ⊤) :
    {x ∈ I | f x = 0}.Finite ∧ ∀ x ∈ I, zeroOrderWithin f I x < ⊤ := by
  refine ⟨by_contra fun hinf ↦ ?_,
    fun x hx ↦ lt_top_iff_ne_top.mpr (ne_top_of_tsum_ne_top h.ne ⟨x, hx⟩)⟩
  rw [Set.not_finite] at hinf
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp h.ne
  obtain ⟨S, hSsub, hScard⟩ := hinf.exists_subset_card_eq (m + 1)
  have hle : ((m + 1 : ℕ) : ℕ∞) ≤ zeroCountWithMult f I :=
    calc ((m + 1 : ℕ) : ℕ∞) = ∑ _x ∈ S, (1 : ℕ∞) := by
            rw [Finset.sum_const, hScard, nsmul_eq_mul, mul_one]
      _ ≤ ∑ x ∈ S, zeroOrderWithin f I x :=
            Finset.sum_le_sum fun x hx ↦ (one_le_zeroOrderWithin_iff f I x).mpr (hSsub hx).2
      _ ≤ zeroCountWithMult f I := le_zeroCountWithMult_of_finset S fun x hx ↦ (hSsub hx).1
  rw [← hm, Nat.cast_le] at hle; omega

/-- The cardinality of the zero set is bounded by the multiplicity-counted zero count. -/
theorem ncard_zero_set_le_toNat {f : ℝ → ℝ} {I : Set ℝ} (h : zeroCountWithMult f I < ⊤) :
    ({x ∈ I | f x = 0}).ncard ≤ (zeroCountWithMult f I).toNat := by
  have hfin := (finite_zero_set_of_zeroCountWithMult_lt_top h).1
  have hle : (hfin.toFinset.card : ℕ∞) ≤ zeroCountWithMult f I :=
    calc (hfin.toFinset.card : ℕ∞) = ∑ _x ∈ hfin.toFinset, (1 : ℕ∞) := by simp
      _ ≤ ∑ x ∈ hfin.toFinset, zeroOrderWithin f I x :=
            Finset.sum_le_sum fun x hx ↦
              (one_le_zeroOrderWithin_iff f I x).mpr (hfin.mem_toFinset.mp hx).2
      _ ≤ zeroCountWithMult f I :=
            le_zeroCountWithMult_of_finset _ fun x hx ↦ (hfin.mem_toFinset.mp hx).1
  rw [Set.ncard_eq_toFinset_card _ hfin]
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp h.ne
  rw [← hm] at hle ⊢; simpa using hle

private lemma iteratedDerivWithin_Icc_eq_of_contDiffOn {a b c d : ℝ} (hcd : c < d)
    (hac : a ≤ c) (hdb : d ≤ b) {f : ℝ → ℝ} {n k : ℕ} (hkn : k ≤ n)
    (hf : ContDiffOn ℝ n f (Set.Icc a b)) {x : ℝ} (hx : x ∈ Set.Icc c d) :
    iteratedDerivWithin k f (Set.Icc c d) x = iteratedDerivWithin k f (Set.Icc a b) x := by
  rw [iteratedDerivWithin_eq_iteratedFDerivWithin, iteratedDerivWithin_eq_iteratedFDerivWithin,
    iteratedFDerivWithin_subset (Set.Icc_subset_Icc hac hdb) (uniqueDiffOn_Icc hcd)
      (uniqueDiffOn_Icc (by linarith)) (hf.of_le (mod_cast hkn)) hx]

private lemma Icc_eq_Ico_union_Icc {a b c : ℝ} (hac : a < c) (hcb : c < b) :
    Set.Icc a b = Set.Ico a c ∪ Set.Icc c b := by
  ext x; simp only [Set.mem_Icc, Set.mem_union, Set.mem_Ico]
  exact ⟨fun ⟨h1, h2⟩ ↦ if hxc : x < c then Or.inl ⟨h1, hxc⟩ else Or.inr ⟨le_of_not_gt hxc, h2⟩,
    by rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> constructor <;> linarith⟩

/-- Splitting the multiplicity-counted zero count of a $C^\infty$ function on `[a, b]` around an
interior point `c ∈ (a, b)` where `f c ≠ 0`. -/
lemma zeroCountWithMult_Icc_split {a b c : ℝ} (hac : a < c) (hcb : c < b)
    {f : ℝ → ℝ} (hf : ∀ n : ℕ, ContDiffOn ℝ n f (Set.Icc a b)) (hfc : f c ≠ 0) :
    zeroCountWithMult f (Set.Icc a b) =
      zeroCountWithMult f (Set.Icc a c) + zeroCountWithMult f (Set.Icc c b) := by
  have hunion := Icc_eq_Ico_union_Icc hac hcb
  have hdisj : Disjoint (Set.Ico a c) (Set.Icc c b) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ by linarith [h1.2, h2.1]
  have hIcc_ac : Set.Icc a c = insert c (Set.Ico a c) := by
    ext x; simp only [Set.mem_Icc, Set.mem_insert_iff, Set.mem_Ico]
    exact ⟨fun ⟨h1, h2⟩ ↦ (eq_or_lt_of_le h2).imp id fun h ↦ ⟨h1, h⟩,
      fun h ↦ h.elim (fun h ↦ h.symm ▸ ⟨hac.le, le_rfl⟩) fun ⟨h1, h2⟩ ↦ ⟨h1, h2.le⟩⟩
  have hleft_tsum : ∑' x : Set.Ico a c, zeroOrderWithin f (Set.Icc a c) x.1 =
      zeroCountWithMult f (Set.Icc a c) := by
    rw [zeroCountWithMult, hIcc_ac, tsum_insert (fun h : c ∈ Set.Ico a c ↦ lt_irrefl c h.2),
      (zeroOrderWithin_eq_zero_iff _ _ _).mpr hfc, zero_add]
  have hsplit : ∑' x : Set.Icc a b, zeroOrderWithin f (Set.Icc a b) x.1 =
      (∑' x : Set.Ico a c, zeroOrderWithin f (Set.Icc a b) x.1) +
        (∑' x : Set.Icc c b, zeroOrderWithin f (Set.Icc a b) x.1) := by
    have h := tsum_union_of_disjoint (f := zeroOrderWithin f (Set.Icc a b)) hdisj
    rw [← hunion] at h; exact h
  rw [zeroCountWithMult, hsplit, ← hleft_tsum, zeroCountWithMult]
  congr 1
  · exact tsum_congr fun x ↦ zeroOrderWithin_eq_of_iteratedDerivWithin_eq fun k ↦ by
      rw [iteratedDerivWithin_Icc_eq_of_contDiffOn hac le_rfl hcb.le le_rfl (hf k)
        ⟨x.2.1, x.2.2.le⟩]
  · exact tsum_congr fun x ↦ zeroOrderWithin_eq_of_iteratedDerivWithin_eq fun k ↦ by
      rw [iteratedDerivWithin_Icc_eq_of_contDiffOn hcb hac.le le_rfl le_rfl (hf k) x.2]

private lemma min_zeroOrderWithin_le_of_Icc_subset {a b c d : ℝ} (hcd : c < d)
    (hac : a ≤ c) (hdb : d ≤ b) {m : ℕ} {f : ℝ → ℝ} (hf : ContDiffOn ℝ m f (Set.Icc a b))
    {x : ℝ} (hx : x ∈ Set.Icc c d) :
    min (zeroOrderWithin f (Set.Icc a b) x) (m : ℕ∞) ≤ zeroOrderWithin f (Set.Icc c d) x := by
  by_cases hle : (m : ℕ∞) ≤ zeroOrderWithin f (Set.Icc a b) x
  · rw [min_eq_right hle, natCast_le_zeroOrderWithin_iff]
    intro k hkm
    rw [iteratedDerivWithin_Icc_eq_of_contDiffOn hcd hac hdb hkm.le hf hx]
    exact (natCast_le_zeroOrderWithin_iff _ _ _ _).mp hle k hkm
  · push Not at hle
    obtain ⟨r, hr⟩ := ENat.ne_top_iff_exists.mp (lt_trans hle (ENat.natCast_lt_top m)).ne
    have hrm : r < m := by rw [← hr, Nat.cast_lt] at hle; exact hle
    rw [min_eq_left hle.le, ← hr, natCast_le_zeroOrderWithin_iff]
    intro k hkr
    rw [iteratedDerivWithin_Icc_eq_of_contDiffOn hcd hac hdb (by omega : k ≤ m) hf hx]
    exact (natCast_le_zeroOrderWithin_iff _ _ _ _).mp (by rw [hr]) k hkr

private lemma exists_split_ge_of_contDiffOn {a b c : ℝ} (hac : a < c) (hcb : c < b)
    {m : ℕ} {f : ℝ → ℝ} (hf : ContDiffOn ℝ m f (Set.Icc a b))
    (hge : ((2 * m - 1 : ℕ) : ℕ∞) ≤ zeroCountWithMult f (Set.Icc a b)) :
    (m : ℕ∞) ≤ zeroCountWithMult f (Set.Icc a c) ∨
      (m : ℕ∞) ≤ zeroCountWithMult f (Set.Icc c b) := by
  by_contra hboth; push Not at hboth; rcases hboth with ⟨hL, hR⟩
  have hsmall : ∀ {c' d'} (hcd' : c' < d') (h1 : a ≤ c') (h2 : d' ≤ b),
      zeroCountWithMult f (Set.Icc c' d') < m →
      ∀ x ∈ Set.Icc c' d',
        zeroOrderWithin f (Set.Icc a b) x ≤ zeroOrderWithin f (Set.Icc c' d') x := by
    intro c' d' hcd' h1 h2 hlt x hx
    have hmin := min_zeroOrderWithin_le_of_Icc_subset hcd' h1 h2 hf hx
    have hlt_x : zeroOrderWithin f (Set.Icc a b) x < m := by
      by_contra hbig; push Not at hbig
      rw [min_eq_right hbig] at hmin
      exact not_lt.mpr
        (le_trans hmin (le_tsum_of_mem (f := zeroOrderWithin f (Set.Icc c' d')) hx)) hlt
    rwa [min_eq_left hlt_x.le] at hmin
  have hdisj : Disjoint (Set.Ico a c) (Set.Icc c b) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ by linarith [h1.2, h2.1]
  have hsplit : zeroCountWithMult f (Set.Icc a b) =
      (∑' x : Set.Ico a c, zeroOrderWithin f (Set.Icc a b) x.1) +
        (∑' x : Set.Icc c b, zeroOrderWithin f (Set.Icc a b) x.1) := by
    have h := tsum_union_of_disjoint (f := zeroOrderWithin f (Set.Icc a b)) hdisj
    rw [← Icc_eq_Ico_union_Icc hac hcb] at h; exact h
  have hsumL : ∑' x : Set.Ico a c, zeroOrderWithin f (Set.Icc a b) x.1 ≤
      zeroCountWithMult f (Set.Icc a c) :=
    le_trans (tsum_le_tsum fun x ↦ hsmall hac le_rfl hcb.le hL x.1 ⟨x.2.1, x.2.2.le⟩)
      (tsum_le_of_subset (f := zeroOrderWithin f (Set.Icc a c)) fun _ hx ↦ ⟨hx.1, hx.2.le⟩)
  have hsumR : ∑' x : Set.Icc c b, zeroOrderWithin f (Set.Icc a b) x.1 ≤
      zeroCountWithMult f (Set.Icc c b) :=
    tsum_le_tsum fun x ↦ hsmall hcb hac.le le_rfl hR x.1 x.2
  have hle_pred : ∀ {v : ℕ∞}, v < (m : ℕ∞) → v ≤ ((m - 1 : ℕ) : ℕ∞) := fun {v} hv ↦ by
    cases v with
    | top => exact absurd hv (not_lt_of_ge le_top)
    | coe n => rw [Nat.cast_lt] at hv; rw [Nat.cast_le]; omega
  have hcomb := le_trans hge (hsplit ▸ add_le_add (le_trans hsumL (hle_pred hL))
    (le_trans hsumR (hle_pred hR)))
  rw [← Nat.cast_add, Nat.cast_le] at hcomb
  cases m with
  | zero => rw [Nat.cast_zero] at hL; exact not_lt_zero hL
  | succ _ => omega

/-! ### 3. Iterated Rolle's Theorem with Multiplicities -/

private lemma exists_finset_mult_ge {a c : ℝ} {m : ℕ} {f : ℝ → ℝ}
    (hm : (m : ℕ∞) ≤ zeroCountWithMult f (Set.Icc a c)) (hfc : f c ≠ 0) :
    ∃ S : Finset ℝ, (∀ x ∈ S, x ∈ Set.Ico a c) ∧
      m ≤ ∑ x ∈ S, (min (zeroOrderWithin f (Set.Icc a c) x) (m : ℕ∞)).toNat := by
  classical
  cases m with
  | zero => exact ⟨∅, by simp, by simp⟩
  | succ m' =>
    by_cases hbig : ∃ x ∈ Set.Icc a c, ((m' + 1 : ℕ) : ℕ∞) ≤ zeroOrderWithin f (Set.Icc a c) x
    · obtain ⟨x, hx, hxm⟩ := hbig
      have hfx : f x = 0 := (one_le_zeroOrderWithin_iff _ _ _).mp
        (le_trans (by simp : (1 : ℕ∞) ≤ ((m' + 1 : ℕ) : ℕ∞)) hxm)
      have hxc : x < c := lt_of_le_of_ne hx.2 fun hEq ↦ hfc (hEq ▸ hfx)
      refine ⟨{x}, fun y hy ↦ by rw [Finset.mem_singleton] at hy; exact hy ▸ ⟨hx.1, hxc⟩, ?_⟩
      rw [Finset.sum_singleton, min_eq_right hxm, ENat.toNat_natCast]
    · push Not at hbig
      by_contra hno; push Not at hno
      have hle_iSup : zeroCountWithMult f (Set.Icc a c) ≤ (m' : ℕ∞) := by
        rw [zeroCountWithMult, tsum_eq_iSup_sum]
        refine iSup_le fun T ↦ ?_
        let S : Finset ℝ := (T.image Subtype.val).filter (fun x ↦ x < c)
        have hS_sub : ∀ x ∈ S, x ∈ Set.Ico a c := fun x hx ↦ by
          obtain ⟨⟨y, _, rfl⟩, hlt⟩ := by
            simpa only [S, Finset.mem_filter, Finset.mem_image] using hx
          exact ⟨y.2.1, hlt⟩
        have hS_lt := hno S hS_sub
        have hsum_eq : ∑ y ∈ T, zeroOrderWithin f (Set.Icc a c) y.1 =
            ∑ x ∈ S, zeroOrderWithin f (Set.Icc a c) x := by
          rw [← Finset.sum_image (f := zeroOrderWithin f (Set.Icc a c)) (g := Subtype.val)
            (fun _ _ _ _ h ↦ Subtype.ext h)]
          symm
          refine Finset.sum_subset (Finset.filter_subset _ _) fun x hx hxS ↦ ?_
          obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx
          have hyc : y.1 = c := le_antisymm y.2.2 (le_of_not_gt fun h ↦
            hxS (Finset.mem_filter.mpr ⟨hx, h⟩))
          rw [hyc, zeroOrderWithin_eq_zero_iff]; exact hfc
        rw [hsum_eq]
        have hterm : ∀ x ∈ S, zeroOrderWithin f (Set.Icc a c) x =
            ((min (zeroOrderWithin f (Set.Icc a c) x) ((m' + 1 : ℕ) : ℕ∞)).toNat : ℕ∞) := by
          intro x hx
          have hlt := hbig x ⟨(hS_sub x hx).1, (hS_sub x hx).2.le⟩
          rw [min_eq_left hlt.le, ENat.natCast_toNat (lt_trans hlt (ENat.natCast_lt_top _)).ne]
        calc ∑ x ∈ S, zeroOrderWithin f (Set.Icc a c) x
            = ((∑ x ∈ S, (min (zeroOrderWithin f (Set.Icc a c) x)
                ((m' + 1 : ℕ) : ℕ∞)).toNat : ℕ) : ℕ∞) := by
                rw [Nat.cast_sum]; exact Finset.sum_congr rfl hterm
          _ ≤ (m' : ℕ∞) := Nat.cast_le.mpr (by omega)
      have hcontra := Nat.cast_le.mp (le_trans hm hle_iSup); omega

private lemma exists_monotone_roots_of_le_zeroCountWithMult {a c : ℝ}
    {m : ℕ} {f : ℝ → ℝ} (hm : (m : ℕ∞) ≤ zeroCountWithMult f (Set.Icc a c)) (hfc : f c ≠ 0) :
    ∃ z : Fin m → ℝ, Monotone z ∧ (∀ i : Fin m, z i ∈ Set.Ico a c) ∧
      ∀ x : ℝ, ∀ k < Fintype.card {i : Fin m // z i = x},
        iteratedDerivWithin k f (Set.Icc a c) x = 0 := by
  classical
  obtain ⟨S, hSI, hSsum⟩ := exists_finset_mult_ge hm hfc
  let mult : ℝ → ℕ := fun x ↦ (min (zeroOrderWithin f (Set.Icc a c) x) (m : ℕ∞)).toNat
  let L : List ℝ := (S.sort (· ≤ ·)).flatMap fun x ↦ List.replicate (mult x) x
  have hL_len : m ≤ L.length := by
    have hlen : L.length = ∑ x ∈ S, mult x := by
      simp only [L, List.length_flatMap, List.length_replicate]
      have hperm := (Finset.sort_perm_toList S (· ≤ ·)).map mult
      rw [hperm.sum_eq]
      exact Finset.sum_map_toList S mult
    exact hlen ▸ hSsum
  have hL_sorted : L.Pairwise (· ≤ ·) :=
    List.pairwise_flatMap.mpr ⟨fun _ _ ↦ List.pairwise_replicate.mpr (Or.inr le_rfl),
      (Finset.pairwise_sort S (· ≤ ·)).imp fun hxy _ hu _ hv ↦ by
        rw [(List.mem_replicate.mp hu).2, (List.mem_replicate.mp hv).2]; exact hxy⟩
  have hL_mem : ∀ x ∈ L, x ∈ Set.Ico a c := fun x hx ↦ by
    obtain ⟨y, hy, hxy⟩ := List.mem_flatMap.mp hx
    rw [(List.mem_replicate.mp hxy).2]; exact hSI y ((Finset.mem_sort (· ≤ ·)).mp hy)
  have hL_count : ∀ x : ℝ, L.count x ≤ mult x := by
    intro x
    rw [List.count_flatMap]
    have hnodup : (S.sort (· ≤ ·)).Nodup := Finset.sort_nodup S (· ≤ ·)
    by_cases hxS : x ∈ S.sort (· ≤ ·)
    · have hperm := (List.perm_cons_erase hxS).map
        (List.count x ∘ fun y ↦ List.replicate (mult y) y)
      rw [hperm.sum_eq, List.map_cons, List.sum_cons]
      have hrest : (((S.sort (· ≤ ·)).erase x).map
          (List.count x ∘ fun y ↦ List.replicate (mult y) y)).sum = 0 := by
        rw [List.sum_eq_zero_iff]
        intro r hr; obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hr
        have hyne : y ≠ x := fun heq ↦ (List.Nodup.not_mem_erase hnodup) (heq ▸ hy)
        simp [List.count_replicate, hyne]
      rw [hrest, add_zero]; simp
    · have hzero : ((S.sort (· ≤ ·)).map
          (List.count x ∘ fun y ↦ List.replicate (mult y) y)).sum = 0 := by
        rw [List.sum_eq_zero_iff]
        intro r hr; obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hr
        simp [List.count_replicate, show y ≠ x from fun heq ↦ hxS (heq ▸ hy)]
      rw [hzero]; exact Nat.zero_le _
  let z : Fin m → ℝ := fun i ↦ L.get ⟨i.1, lt_of_lt_of_le i.2 hL_len⟩
  refine ⟨z, fun i j hij ↦ (eq_or_lt_of_le hij).elim (fun h ↦ h ▸ le_rfl) fun hlt ↦
      List.pairwise_iff_get.mp hL_sorted ⟨i.1, lt_of_lt_of_le i.2 hL_len⟩
        ⟨j.1, lt_of_lt_of_le j.2 hL_len⟩ hlt,
    fun i ↦ hL_mem (z i) (List.get_mem L _), fun x k hk ↦ ?_⟩
  have hcard_le : Fintype.card {i : Fin m // z i = x} ≤ L.count x := by
    have hsub_take : (L.take m).count x ≤ L.count x := (List.take_sublist m L).count_le x
    have htake_eq : L.take m = List.ofFn z :=
      List.ext_getElem (by simp [List.length_take_of_le hL_len]) fun i _ _ ↦ by simp [z]
    have hcount_ofFn : (List.ofFn z).count x = Fintype.card {i : Fin m // z i = x} := by
      have h1 : (List.ofFn z).count x = ((List.finRange m).filter (fun i ↦ z i == x)).length := by
        rw [List.ofFn_eq_map, List.count_eq_length_filter, List.filter_map, List.length_map]
        rfl
      have hnodup_fr : (List.finRange m).Nodup := List.nodup_finRange m
      rw [h1, Fintype.card_subtype, ← List.toFinset_card_of_nodup (hnodup_fr.filter _)]
      congr 1; ext i; simp
    rw [htake_eq, hcount_ofFn] at hsub_take
    exact hsub_take
  have hmult_le : (mult x : ℕ∞) ≤ zeroOrderWithin f (Set.Icc a c) x := by
    rw [ENat.natCast_toNat (lt_of_le_of_lt (min_le_right _ _) (ENat.natCast_lt_top m)).ne]
    exact min_le_left _ _
  exact (natCast_le_zeroOrderWithin_iff f (Set.Icc a c) x (mult x)).mp hmult_le k
    (lt_of_lt_of_le hk (le_trans hcard_le (hL_count x)))

private lemma exists_antitone_of_monotone_roots {a c : ℝ} (hac : a < c) :
    ∀ (m : ℕ) (f : ℝ → ℝ) (z : Fin m → ℝ),
      ContDiffOn ℝ m f (Set.Icc a c) → Monotone z → (∀ i : Fin m, z i ∈ Set.Ico a c) →
      (∀ x : ℝ, ∀ k < Fintype.card {i : Fin m // z i = x},
        iteratedDerivWithin k f (Set.Icc a c) x = 0) →
      ∃ y : Fin m → ℝ, (∀ k : Fin m, y k ∈ Set.Ico a c) ∧
        (∀ i j : Fin m, i ≤ j → y j ≤ y i) ∧
        (∀ hm : 0 < m, y ⟨0, hm⟩ = z ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩) ∧
        (∀ k : Fin m, iteratedDerivWithin k.1 f (Set.Icc a c) (y k) = 0) := by
  classical
  intro m; induction m with
  | zero =>
    intro _ _ _ _ _ _
    exact ⟨Fin.elim0, fun k ↦ k.elim0, fun i ↦ i.elim0, fun h ↦ absurd h (lt_irrefl 0),
      fun k ↦ k.elim0⟩
  | succ m ih =>
    intro f z hf hmono hz hmult
    cases m with
    | zero =>
      refine ⟨fun _ ↦ z 0, fun _ ↦ hz 0, fun _ _ _ ↦ le_rfl, fun _ ↦ rfl, fun k ↦ ?_⟩
      rw [Fin.eq_zero k]
      exact hmult (z 0) 0 (Fintype.card_pos_iff.mpr ⟨⟨0, rfl⟩⟩)
    | succ m =>
      have hpair : ∀ i : Fin (m + 1), ∃ w : ℝ,
          z i.castSucc ≤ w ∧ w ≤ z i.succ ∧
          (z i.castSucc = z i.succ → w = z i.castSucc) ∧
          (z i.castSucc < z i.succ → z i.castSucc < w ∧ w < z i.succ) ∧
          derivWithin f (Set.Icc a c) w = 0 := by
        intro i
        rcases eq_or_lt_of_le (hmono (Fin.castSucc_le_succ i)) with heq | hlt
        · refine ⟨z i.castSucc, le_rfl, heq.le, fun _ ↦ rfl, fun h ↦ absurd heq h.ne, ?_⟩
          have hcard : 2 ≤ Fintype.card {j : Fin (m + 2) // z j = z i.castSucc} :=
            Fintype.one_lt_card_iff.mpr ⟨⟨i.castSucc, rfl⟩, ⟨i.succ, heq.symm⟩, fun h ↦ by
              have hval := congrArg (fun p ↦ p.1.1) h; simp at hval⟩
          rw [← iteratedDerivWithin_one]; exact hmult (z i.castSucc) 1 (by linarith)
        · have hfz : ∀ j : Fin (m + 2), f (z j) = 0 := fun j ↦ by
            simpa using hmult (z j) 0 (Fintype.card_pos_iff.mpr ⟨⟨j, rfl⟩⟩)
          obtain ⟨w, hw, hdw⟩ := exists_deriv_eq_zero hlt
            (hf.continuousOn.mono (Set.Icc_subset_Icc (hz i.castSucc).1 (hz i.succ).2.le))
            (by rw [hfz i.castSucc, hfz i.succ])
          have hdw' : derivWithin f (Set.Icc a c) w = 0 := by
            rw [derivWithin_of_mem_nhds (Icc_mem_nhds (lt_of_le_of_lt (hz i.castSucc).1 hw.1)
              (lt_of_lt_of_le hw.2 (hz i.succ).2.le)), hdw]
          exact ⟨w, hw.1.le, hw.2.le, fun h ↦ absurd h hlt.ne, fun _ ↦ hw, hdw'⟩
      choose z' hz'_ge hz'_le hz'_eq hz'_lt hz'_deriv using hpair
      have hz'_mono : Monotone z' := fun i j hij ↦ (eq_or_lt_of_le hij).elim (fun h ↦ h ▸ le_rfl)
        fun hlt ↦ le_trans (hz'_le i) (le_trans (hmono (show i.succ ≤ j.castSucc by
          simp only [Fin.le_def, Fin.val_succ, Fin.val_castSucc]; omega)) (hz'_ge j))
      have hz'_mem : ∀ i : Fin (m + 1), z' i ∈ Set.Ico a c := fun i ↦
        ⟨le_trans (hz i.castSucc).1 (hz'_ge i), lt_of_le_of_lt (hz'_le i) (hz i.succ).2⟩
      have hf'_cd : ContDiffOn ℝ (m + 1 : ℕ) (derivWithin f (Set.Icc a c)) (Set.Icc a c) :=
        hf.derivWithin (uniqueDiffOn_Icc hac) (by norm_cast)
      have hz'_mult : ∀ x : ℝ, ∀ k < Fintype.card {i : Fin (m + 1) // z' i = x},
          iteratedDerivWithin k (derivWithin f (Set.Icc a c)) (Set.Icc a c) x = 0 := by
        intro x k hk
        cases k with
        | zero =>
          obtain ⟨⟨i, hi⟩⟩ := Fintype.card_pos_iff.mp (Nat.zero_lt_of_lt hk)
          simpa [← hi] using hz'_deriv i
        | succ k =>
          have hall_eq : ∀ i : Fin (m + 1), z' i = x → z i.castSucc = x ∧ z i.succ = x := by
            intro i hi; by_contra hne
            have hlt : z i.castSucc < z i.succ :=
              (eq_or_lt_of_le (hmono (Fin.castSucc_le_succ i))).elim
                (fun heq ↦ absurd ⟨(hi ▸ hz'_eq i heq).symm, heq ▸ (hi ▸ hz'_eq i heq).symm⟩ hne) id
            have hstrict := hi ▸ hz'_lt i hlt
            have huniq : ∀ j : Fin (m + 1), z' j = x → j = i := fun j hj ↦ by
              rcases lt_trichotomy j i with hji | rfl | hij
              · have := le_trans (hz'_le j) (hmono (show j.succ ≤ i.castSucc by
                  simp only [Fin.le_def, Fin.val_succ, Fin.val_castSucc]; omega)); linarith
              · rfl
              · have := le_trans (hmono (show i.succ ≤ j.castSucc by
                  simp only [Fin.le_def, Fin.val_succ, Fin.val_castSucc]; omega)) (hz'_ge j)
                linarith
            have hcard1 : Fintype.card {j : Fin (m + 1) // z' j = x} ≤ 1 :=
              Fintype.card_le_one_iff.mpr fun p q ↦
                Subtype.ext (by rw [huniq p.1 p.2, huniq q.1 q.2])
            omega
          let S' : Finset (Fin (m + 1)) := Finset.univ.filter fun i ↦ z' i = x
          have hS'_ne : S'.Nonempty := by
            obtain ⟨⟨i, hi⟩⟩ := Fintype.card_pos_iff.mp (Nat.zero_lt_of_lt hk)
            exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
          let r := S'.max' hS'_ne
          have hsub : insert r.succ (S'.image Fin.castSucc) ⊆
              Finset.univ.filter fun j : Fin (m + 2) ↦ z j = x := by
            intro j hj; rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
            rcases Finset.mem_insert.mp hj with rfl | hj'
            · exact (hall_eq r (Finset.mem_filter.mp (Finset.max'_mem S' hS'_ne)).2).2
            · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj'
              exact (hall_eq i (Finset.mem_filter.mp hi).2).1
          have hr_not : r.succ ∉ S'.image Fin.castSucc := fun h ↦ by
            obtain ⟨i, hi, heq⟩ := Finset.mem_image.mp h
            have hle_r : i.1 ≤ r.1 := Finset.le_max' S' i hi
            have hval := congrArg Fin.val heq
            simp only [Fin.val_castSucc, Fin.val_succ] at hval; omega
          have hcard_lt : Fintype.card {i : Fin (m + 1) // z' i = x} + 1 ≤
              Fintype.card {i : Fin (m + 2) // z i = x} := by
            rw [Fintype.card_subtype, Fintype.card_subtype]
            calc S'.card + 1
                = (insert r.succ (S'.image Fin.castSucc)).card := by
                    rw [Finset.card_insert_of_notMem hr_not,
                      Finset.card_image_of_injective _ (Fin.castSucc_injective _)]
              _ ≤ (Finset.univ.filter fun j : Fin (m + 2) ↦ z j = x).card :=
                    Finset.card_le_card hsub
          rw [← iteratedDerivWithin_succ']
          exact hmult x (k + 2) (lt_of_lt_of_le (Nat.add_lt_add_right hk 1) hcard_lt)
      obtain ⟨y', hy'_mem, hy'_anti, hy'_zero, hy'_deriv⟩ :=
        ih (derivWithin f (Set.Icc a c)) z' hf'_cd hz'_mono hz'_mem hz'_mult
      let y : Fin (m + 2) → ℝ := fun k ↦
        if hk : k.1 = 0 then z ⟨m + 1, Nat.lt_succ_self _⟩ else y' ⟨k.1 - 1, by omega⟩
      refine ⟨y, fun k ↦ ?_, ?_, fun _ ↦ by simp [y], fun k ↦ ?_⟩
      · by_cases hk : k.1 = 0
        · simp only [y, hk, ↓reduceDIte]; exact hz ⟨m + 1, Nat.lt_succ_self _⟩
        · simp only [y, hk, ↓reduceDIte]; exact hy'_mem ⟨k.1 - 1, by omega⟩
      · intro i j hij
        by_cases hi : i.1 = 0
        · by_cases hj : j.1 = 0
          · simp only [y, hi, hj, ↓reduceDIte, le_rfl]
          · simp only [y, hi, hj, ↓reduceDIte]
            exact le_trans (hy'_anti ⟨0, Nat.succ_pos m⟩ ⟨j.1 - 1, by omega⟩ (Nat.zero_le _))
              ((hy'_zero (Nat.succ_pos m)) ▸ hz'_le ⟨m, Nat.lt_succ_self m⟩)
        · have hj : j.1 ≠ 0 := by have : i.1 ≤ j.1 := hij; omega
          simp only [y, hi, hj, ↓reduceDIte]
          exact hy'_anti ⟨i.1 - 1, by omega⟩ ⟨j.1 - 1, by omega⟩
            (by simp only [Fin.le_def]; have : i.1 ≤ j.1 := hij; omega)
      · by_cases hk : k.1 = 0
        · simp only [y, hk, ↓reduceDIte, iteratedDerivWithin_zero]
          simpa using hmult (z ⟨m + 1, Nat.lt_succ_self _⟩) 0
            (Fintype.card_pos_iff.mpr ⟨⟨⟨m + 1, Nat.lt_succ_self _⟩, rfl⟩⟩)
        · simp only [y, hk, ↓reduceDIte]
          have hstep : iteratedDerivWithin (k.1 - 1 + 1) f (Set.Icc a c)
              (y' ⟨k.1 - 1, by omega⟩) = 0 := by
            rw [iteratedDerivWithin_succ']; exact hy'_deriv ⟨k.1 - 1, by omega⟩
          rwa [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hk)] at hstep

/-- **Iterated Rolle's Theorem with Multiplicities**: if $f \in C^m([a, c])$ ($a < c$) has at
least $m$ zeros in $[a, c]$ counted with multiplicity and $f(c) \ne 0$, then there exists an
antitone sequence $a \le y_{m-1} \le \dots \le y_1 \le y_0 < c$ such that
$f^{(k)}_{[a, c]}(y_k) = 0$ for every $0 \le k < m$. -/
theorem exists_antitone_iteratedDerivWithin_eq_zero {a c : ℝ} (hac : a < c) {m : ℕ}
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ m f (Set.Icc a c))
    (hm : (m : ℕ∞) ≤ zeroCountWithMult f (Set.Icc a c)) (hfc : f c ≠ 0) :
    ∃ y : Fin m → ℝ,
      (∀ k : Fin m, a ≤ y k ∧ y k < c) ∧
      (∀ i j : Fin m, i ≤ j → y j ≤ y i) ∧
      (∀ k : Fin m, iteratedDerivWithin k.1 f (Set.Icc a c) (y k) = 0) := by
  obtain ⟨z, hmono, hz, hmult⟩ := exists_monotone_roots_of_le_zeroCountWithMult hm hfc
  obtain ⟨y, hy_mem, hy_anti, _, hy_deriv⟩ :=
    exists_antitone_of_monotone_roots hac m f z hf hmono hz hmult
  exact ⟨y, hy_mem, hy_anti, hy_deriv⟩

/-! ### 4. Bang's Zero-Counting Theorem -/

private lemma integral_exp_linear_lt {lam r u v : ℝ} (hlam : 0 < lam) :
    ∫ s in u..v, Real.exp (lam * (s - r)) < Real.exp (lam * (v - r)) / lam := by
  have hderiv : ∀ s ∈ Set.uIcc u v,
      HasDerivAt (fun t ↦ Real.exp (lam * (t - r)) / lam) (Real.exp (lam * (s - r))) s := by
    intro s _
    have h1 : HasDerivAt (fun t ↦ lam * (t - r)) lam s := by
      simpa using ((hasDerivAt_id s).sub_const r).const_mul lam
    simpa [mul_div_cancel_right₀ _ hlam.ne'] using
      ((Real.hasDerivAt_exp (lam * (s - r))).comp s h1).div_const lam
  rw [integral_eq_sub_of_hasDerivAt hderiv (Continuous.intervalIntegrable (by fun_prop) u v)]
  linarith [div_pos (Real.exp_pos (lam * (u - r))) hlam]

private lemma abs_iteratedDerivWithin_le_integral_of_zero {a c y t : ℝ} (hac : a < c)
    {m k : ℕ} (hkm : k + 1 ≤ m) {f g : ℝ → ℝ} (hf : ContDiffOn ℝ m f (Set.Icc a c))
    (hay : a ≤ y) (hyt : y ≤ t) (htc : t ≤ c)
    (hy0 : iteratedDerivWithin k f (Set.Icc a c) y = 0)
    (hg_cont : ContinuousOn g (Set.Icc y t))
    (hbound : ∀ s ∈ Set.Icc y t, |iteratedDerivWithin (k + 1) f (Set.Icc a c) s| ≤ g s) :
    |iteratedDerivWithin k f (Set.Icc a c) t| ≤ ∫ s in y..t, g s := by
  have hsub : Set.Icc y t ⊆ Set.Icc a c := Set.Icc_subset_Icc hay htc
  have hud : UniqueDiffOn ℝ (Set.Icc a c) := uniqueDiffOn_Icc hac
  have hcont_k : ContinuousOn (iteratedDerivWithin k f (Set.Icc a c)) (Set.Icc y t) :=
    (hf.continuousOn_iteratedDerivWithin (mod_cast Nat.le_of_succ_le hkm) hud).mono hsub
  have hcont_k1 : ContinuousOn (iteratedDerivWithin (k + 1) f (Set.Icc a c)) (Set.Icc y t) :=
    (hf.continuousOn_iteratedDerivWithin (mod_cast hkm) hud).mono hsub
  have hderiv_Ioo : ∀ s ∈ Set.Ioo y t,
      HasDerivAt (iteratedDerivWithin k f (Set.Icc a c))
        (iteratedDerivWithin (k + 1) f (Set.Icc a c) s) s := fun s hs ↦ by
    have hs_Ioo : s ∈ Set.Ioo a c := ⟨lt_of_le_of_lt hay hs.1, lt_of_lt_of_le hs.2 htc⟩
    have hhdw : HasDerivWithinAt (iteratedDerivWithin k f (Set.Icc a c))
        (iteratedDerivWithin (k + 1) f (Set.Icc a c) s) (Set.Icc a c) s := by
      rw [iteratedDerivWithin_succ]
      exact (hf.differentiableOn_iteratedDerivWithin (by exact_mod_cast hkm) hud s
        ⟨hs_Ioo.1.le, hs_Ioo.2.le⟩).hasDerivWithinAt
    exact hhdw.hasDerivAt (Icc_mem_nhds hs_Ioo.1 hs_Ioo.2)
  have hint_k1 : IntervalIntegrable (iteratedDerivWithin (k + 1) f (Set.Icc a c)) volume y t :=
    hcont_k1.intervalIntegrable_of_Icc hyt
  have hftc := integral_eq_sub_of_hasDerivAt_of_le hyt hcont_k hderiv_Ioo hint_k1
  rw [hy0, sub_zero] at hftc; rw [← hftc]
  exact le_trans (abs_integral_le_integral_abs hyt)
    (integral_mono_on hyt hint_k1.abs (hg_cont.intervalIntegrable_of_Icc hyt) hbound)

private lemma integral_bangEnvelope_lt {μ : ℕ → ℝ} (hμ : IsAdmissibleWeight μ)
    {M₀ a : ℝ} (hM₀ : 0 < M₀) {m k : ℕ} (hkm : k < m)
    {t : ℝ} (hat : a ≤ t)
    (ht_le : t ≤ a + ∑ j ∈ Finset.Icc (k + 1) m, (Real.exp 1 * μ j)⁻¹) :
    ∫ s in a..t,
        weightSeq μ M₀ (k + 1) *
          Real.exp (Real.exp 1 * μ (k + 2) *
            min 0 (s - (a + ∑ j ∈ Finset.Icc (k + 2) m, (Real.exp 1 * μ j)⁻¹))) <
      weightSeq μ M₀ k *
        Real.exp (Real.exp 1 * μ (k + 1) *
          min 0 (t - (a + ∑ j ∈ Finset.Icc (k + 1) m, (Real.exp 1 * μ j)⁻¹))) := by
  let ak : ℝ := a + ∑ j ∈ Finset.Icc (k + 1) m, (Real.exp 1 * μ j)⁻¹
  let ak1 : ℝ := a + ∑ j ∈ Finset.Icc (k + 2) m, (Real.exp 1 * μ j)⁻¹
  have he := Real.exp_pos 1
  have hμ1 := hμ.pos (j := k + 1) (by omega)
  have hμ2 := hμ.pos (j := k + 2) (by omega)
  have hμ12 := hμ.mono (i := k + 1) (j := k + 2) (by omega) (by omega)
  have hMk := weightSeq_pos hμ hM₀ k
  have hMk1 := weightSeq_pos hμ hM₀ (k + 1)
  have hak_rel : ak = ak1 + (Real.exp 1 * μ (k + 1))⁻¹ := by
    have hsplit : Finset.Icc (k + 1) m = insert (k + 1) (Finset.Icc (k + 2) m) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    simp only [ak, ak1]; rw [hsplit, Finset.sum_insert (by simp)]; ring
  have ha_le_ak1 : a ≤ ak1 := by
    have hnn : 0 ≤ ∑ j ∈ Finset.Icc (k + 2) m, (Real.exp 1 * μ j)⁻¹ :=
      Finset.sum_nonneg fun j hj ↦ inv_nonneg.mpr (mul_nonneg he.le
        (hμ.nonneg (by have := (Finset.mem_Icc.mp hj).1; omega)))
    linarith
  change ∫ s in a..t, weightSeq μ M₀ (k + 1) *
      Real.exp (Real.exp 1 * μ (k + 2) * min 0 (s - ak1)) <
      weightSeq μ M₀ k * Real.exp (Real.exp 1 * μ (k + 1) * min 0 (t - ak))
  rw [min_eq_right (by linarith : t - ak ≤ 0)]
  have hInt_left : ∀ u : ℝ, a ≤ u → u ≤ ak1 →
      ∫ s in a..u, weightSeq μ M₀ (k + 1) *
          Real.exp (Real.exp 1 * μ (k + 2) * min 0 (s - ak1)) <
        weightSeq μ M₀ k / Real.exp 1 *
          Real.exp (Real.exp 1 * μ (k + 2) * (u - ak1)) := by
    intro u hau hu_le
    have hcongr : Set.EqOn
        (fun s ↦ weightSeq μ M₀ (k + 1) * Real.exp (Real.exp 1 * μ (k + 2) * min 0 (s - ak1)))
        (fun s ↦ weightSeq μ M₀ (k + 1) * Real.exp (Real.exp 1 * μ (k + 2) * (s - ak1)))
        (Set.uIcc a u) := fun s hs ↦ by
      rw [Set.uIcc_of_le hau] at hs; dsimp only; rw [min_eq_right (by linarith [hs.2])]
    rw [integral_congr hcongr, intervalIntegral.integral_const_mul]
    have h1 := mul_lt_mul_of_pos_left
      (integral_exp_linear_lt (lam := Real.exp 1 * μ (k + 2)) (r := ak1) (u := a) (v := u)
        (mul_pos he hμ2)) hMk1
    have hcoeff : weightSeq μ M₀ (k + 1) / (Real.exp 1 * μ (k + 2)) ≤
        weightSeq μ M₀ k / Real.exp 1 := by
      rw [weightSeq_succ, div_le_div_iff₀ (mul_pos he hμ2) he]
      have hpos_prod : 0 ≤ weightSeq μ M₀ k * Real.exp 1 := mul_nonneg hMk.le he.le
      nlinarith
    calc weightSeq μ M₀ (k + 1) * ∫ s in a..u, Real.exp (Real.exp 1 * μ (k + 2) * (s - ak1))
        < weightSeq μ M₀ (k + 1) *
            (Real.exp (Real.exp 1 * μ (k + 2) * (u - ak1)) / (Real.exp 1 * μ (k + 2))) := h1
      _ = (weightSeq μ M₀ (k + 1) / (Real.exp 1 * μ (k + 2))) *
            Real.exp (Real.exp 1 * μ (k + 2) * (u - ak1)) := by ring
      _ ≤ (weightSeq μ M₀ k / Real.exp 1) *
            Real.exp (Real.exp 1 * μ (k + 2) * (u - ak1)) :=
            mul_le_mul_of_nonneg_right hcoeff (Real.exp_pos _).le
  have hshift : Real.exp 1 * μ (k + 1) * (t - ak1) = Real.exp 1 * μ (k + 1) * (t - ak) + 1 := by
    rw [hak_rel]; have : Real.exp 1 * μ (k + 1) ≠ 0 := (mul_pos he hμ1).ne'; field_simp; ring
  by_cases hcase : t ≤ ak1
  · have hexp_le : Real.exp (Real.exp 1 * μ (k + 2) * (t - ak1)) ≤
        Real.exp (Real.exp 1 * μ (k + 1) * (t - ak) + 1) := by
      apply Real.exp_le_exp.mpr
      have hmul_le : Real.exp 1 * μ (k + 2) * (t - ak1) ≤ Real.exp 1 * μ (k + 1) * (t - ak1) :=
        mul_le_mul_of_nonpos_right (mul_le_mul_of_nonneg_left hμ12 he.le) (by linarith)
      linarith
    calc ∫ s in a..t, weightSeq μ M₀ (k + 1) *
            Real.exp (Real.exp 1 * μ (k + 2) * min 0 (s - ak1))
        < weightSeq μ M₀ k / Real.exp 1 * Real.exp (Real.exp 1 * μ (k + 2) * (t - ak1)) :=
            hInt_left t hat hcase
      _ ≤ weightSeq μ M₀ k / Real.exp 1 * Real.exp (Real.exp 1 * μ (k + 1) * (t - ak) + 1) :=
            mul_le_mul_of_nonneg_left hexp_le (div_nonneg hMk.le he.le)
      _ = weightSeq μ M₀ k * Real.exp (Real.exp 1 * μ (k + 1) * (t - ak)) := by
            rw [Real.exp_add]; field_simp
  · push Not at hcase
    rw [← integral_add_adjacent_intervals
      (Continuous.intervalIntegrable (by fun_prop) a ak1)
      (Continuous.intervalIntegrable (by fun_prop) ak1 t)]
    have hpart1 : ∫ s in a..ak1, weightSeq μ M₀ (k + 1) *
          Real.exp (Real.exp 1 * μ (k + 2) * min 0 (s - ak1)) <
        weightSeq μ M₀ k / Real.exp 1 := by simpa using hInt_left ak1 ha_le_ak1 le_rfl
    have hpart2 : ∫ s in ak1..t, weightSeq μ M₀ (k + 1) *
          Real.exp (Real.exp 1 * μ (k + 2) * min 0 (s - ak1)) =
        weightSeq μ M₀ (k + 1) * (t - ak1) := by
      have hcongr : Set.EqOn
          (fun s ↦ weightSeq μ M₀ (k + 1) * Real.exp (Real.exp 1 * μ (k + 2) * min 0 (s - ak1)))
          (fun _ ↦ weightSeq μ M₀ (k + 1)) (Set.uIcc ak1 t) := fun s hs ↦ by
        rw [Set.uIcc_of_le hcase.le] at hs; dsimp only
        rw [min_eq_left (by linarith [hs.1])]; simp
      rw [integral_congr hcongr, intervalIntegral.integral_const, smul_eq_mul, mul_comm]
    let u : ℝ := Real.exp 1 * μ (k + 1) * (t - ak1)
    have hterm2 : weightSeq μ M₀ (k + 1) * (t - ak1) = weightSeq μ M₀ k / Real.exp 1 * u := by
      rw [weightSeq_succ]; simp only [u]; field_simp
    calc (∫ s in a..ak1, weightSeq μ M₀ (k + 1) *
              Real.exp (Real.exp 1 * μ (k + 2) * min 0 (s - ak1))) +
            (∫ s in ak1..t, weightSeq μ M₀ (k + 1) *
              Real.exp (Real.exp 1 * μ (k + 2) * min 0 (s - ak1)))
        < weightSeq μ M₀ k / Real.exp 1 * (1 + u) := by rw [hpart2, hterm2]; linarith
      _ ≤ weightSeq μ M₀ k / Real.exp 1 * Real.exp u :=
            mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp u])
              (div_nonneg hMk.le he.le)
      _ = weightSeq μ M₀ k * Real.exp (Real.exp 1 * μ (k + 1) * (t - ak)) := by
            rw [show u = Real.exp 1 * μ (k + 1) * (t - ak) + 1 from hshift, Real.exp_add]
            field_simp

private lemma abs_lt_exp_neg_mul_of_tail_bound {μ : ℕ → ℝ} (hμ : IsAdmissibleWeight μ)
    {M₀ a c : ℝ} (hM₀ : 0 < M₀) (hac : a < c) {m j₀ : ℕ}
    (hj₀_pos : 1 ≤ j₀) (hj₀_lt : j₀ < m)
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ m f (Set.Icc a c))
    {y : Fin m → ℝ} (hy_mem : ∀ k : Fin m, a ≤ y k ∧ y k < c)
    (hy_anti : ∀ i j : Fin m, i ≤ j → y j ≤ y i)
    (hy_deriv : ∀ k : Fin m, iteratedDerivWithin k.1 f (Set.Icc a c) (y k) = 0)
    (hstart : ∀ t ∈ Set.Icc (y ⟨j₀, hj₀_lt⟩) c,
      |iteratedDerivWithin j₀ f (Set.Icc a c) t| ≤
        weightSeq μ M₀ j₀ * Real.exp (Real.exp 1 * μ (j₀ + 1) * (t - c))) :
    |f c| < Real.exp (-(j₀ : ℝ)) * M₀ := by
  let lam : ℝ := Real.exp 1 * μ (j₀ + 1)
  have hlam : 0 < lam := mul_pos (Real.exp_pos 1) (hμ.pos (by omega))
  let H : ℕ → ℝ → ℝ := fun k t ↦
    Real.exp (-((j₀ - k : ℕ) : ℝ)) * weightSeq μ M₀ k * Real.exp (lam * (t - c))
  have hStepB : ∀ d ≤ j₀, ∀ t ∈ Set.Icc (y ⟨j₀ - d, by omega⟩) c,
      (d = 0 → |iteratedDerivWithin (j₀ - d) f (Set.Icc a c) t| ≤ H (j₀ - d) t) ∧
      (1 ≤ d → |iteratedDerivWithin (j₀ - d) f (Set.Icc a c) t| < H (j₀ - d) t) := by
    intro d; induction d with
    | zero =>
      intro _ t ht; refine ⟨fun _ ↦ ?_, fun h ↦ by omega⟩
      simpa [H, lam] using hstart t ht
    | succ d ih =>
      intro hd t ht; refine ⟨fun h ↦ by omega, fun _ ↦ ?_⟩
      set k := j₀ - (d + 1)
      have hkm : k < m := lt_trans (by omega : k < j₀) hj₀_lt
      have hk1m : k + 1 < m := by omega
      have hIH : ∀ s ∈ Set.Icc (y ⟨k + 1, hk1m⟩) c,
          |iteratedDerivWithin (k + 1) f (Set.Icc a c) s| ≤ H (k + 1) s := fun s hs ↦ by
        have heq : j₀ - d = k + 1 := by omega
        have hrec := ih (by omega) s (by simpa [heq] using hs)
        rw [heq] at hrec
        by_cases hd0 : d = 0
        · exact hrec.1 hd0
        · exact (hrec.2 (by omega)).le
      have hftc := abs_iteratedDerivWithin_le_integral_of_zero hac (by omega : k + 1 ≤ m) hf
        (hy_mem ⟨k, hkm⟩).1 ht.1 ht.2 (hy_deriv ⟨k, hkm⟩) (by fun_prop)
        fun s hs ↦ hIH s ⟨le_trans (hy_anti ⟨k, hkm⟩ ⟨k + 1, hk1m⟩ (Nat.le_succ k)) hs.1,
          le_trans hs.2 ht.2⟩
      have hInt : ∫ s in y ⟨k, hkm⟩..t, H (k + 1) s < H k t := by
        simp only [H]; rw [intervalIntegral.integral_const_mul]
        have h1 := mul_lt_mul_of_pos_left
          (integral_exp_linear_lt (lam := lam) (r := c) (u := y ⟨k, hkm⟩) (v := t) hlam)
          (mul_pos (Real.exp_pos (-((j₀ - (k + 1) : ℕ) : ℝ))) (weightSeq_pos hμ hM₀ (k + 1)))
        have hcoeff : Real.exp (-((j₀ - (k + 1) : ℕ) : ℝ)) * weightSeq μ M₀ (k + 1) / lam ≤
            Real.exp (-((j₀ - k : ℕ) : ℝ)) * weightSeq μ M₀ k := by
          have hsub : -((j₀ - k : ℕ) : ℝ) = -((j₀ - (k + 1) : ℕ) : ℝ) - 1 := by
            rw [show j₀ - k = (j₀ - (k + 1)) + 1 by omega, Nat.cast_add, Nat.cast_one]; ring
          rw [hsub, Real.exp_sub, weightSeq_succ, div_le_iff₀ hlam]
          have hμ_le := hμ.mono (i := k + 1) (j := j₀ + 1) (by omega) (by omega)
          have hsimp : Real.exp (-((j₀ - (k + 1) : ℕ) : ℝ)) / Real.exp 1 * weightSeq μ M₀ k *
              (Real.exp 1 * μ (j₀ + 1)) =
              Real.exp (-((j₀ - (k + 1) : ℕ) : ℝ)) * weightSeq μ M₀ k * μ (j₀ + 1) := by
            field_simp
          rw [show lam = Real.exp 1 * μ (j₀ + 1) from rfl, hsimp]
          have hnn : 0 ≤ Real.exp (-((j₀ - (k + 1) : ℕ) : ℝ)) * weightSeq μ M₀ k :=
            mul_nonneg (Real.exp_pos _).le (weightSeq_pos hμ hM₀ k).le
          nlinarith
        calc Real.exp (-((j₀ - (k + 1) : ℕ) : ℝ)) * weightSeq μ M₀ (k + 1) *
                ∫ s in y ⟨k, hkm⟩..t, Real.exp (lam * (s - c))
            < Real.exp (-((j₀ - (k + 1) : ℕ) : ℝ)) * weightSeq μ M₀ (k + 1) *
                (Real.exp (lam * (t - c)) / lam) := h1
          _ = (Real.exp (-((j₀ - (k + 1) : ℕ) : ℝ)) * weightSeq μ M₀ (k + 1) / lam) *
                Real.exp (lam * (t - c)) := by ring
          _ ≤ Real.exp (-((j₀ - k : ℕ) : ℝ)) * weightSeq μ M₀ k *
                Real.exp (lam * (t - c)) :=
                mul_le_mul_of_nonneg_right hcoeff (Real.exp_pos _).le
      exact lt_of_le_of_lt hftc hInt
  have hfinal := (hStepB j₀ le_rfl c ⟨by simpa using (hy_mem ⟨0, lt_trans hj₀_pos hj₀_lt⟩).2.le,
    le_rfl⟩).2 hj₀_pos
  simpa [H] using hfinal

/-- **One-Sided Bang Zero-Counting Bound**: let $\mu$ be an admissible weight, $M_0, b_0 > 0$,
$a < c$, and $m \ge 1$. Suppose that
$\sum_{j = j_0 + 1}^m \mu_j^{-1} \ge e (c - a)$, with
$j_0 = \lceil \log(M_0 / b_0) \rceil_{\mathbb{N}}$.
If $f \in C^m([a, c])$ satisfies $|f^{(k)}_{[a, c]}(x)| \le M_k$ for all $1 \le k \le m$ and
$x \in [a, c]$, and $|f(c)| \ge b_0$, then the number of zeros of $f$ in $[a, c]$ (counted with
multiplicity) is strictly less than $m$. -/
theorem zeroCountWithMult_lt_of_sum_inv_ge {μ : ℕ → ℝ} (hμ : IsAdmissibleWeight μ)
    {M₀ b₀ a c : ℝ} (hM₀ : 0 < M₀) (hb₀ : 0 < b₀) (hac : a < c) {m : ℕ} (hm : 1 ≤ m)
    (hsum : Real.exp 1 * (c - a) ≤ ∑ j ∈ Finset.Icc (bangStartIndex M₀ b₀ + 1) m, (μ j)⁻¹)
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ m f (Set.Icc a c))
    (hderiv : ∀ k ∈ Finset.Icc 1 m, ∀ x ∈ Set.Icc a c,
      |iteratedDerivWithin k f (Set.Icc a c) x| ≤ weightSeq μ M₀ k)
    (hfc : b₀ ≤ |f c|) :
    zeroCountWithMult f (Set.Icc a c) < (m : ℕ∞) := by
  by_contra hge; push Not at hge
  have hfc_ne : f c ≠ 0 := fun h0 ↦ by rw [h0, abs_zero] at hfc; linarith
  obtain ⟨y, hy_mem, hy_anti, hy_deriv⟩ :=
    exists_antitone_iteratedDerivWithin_eq_zero hac hf hge hfc_ne
  let j₀ : ℕ := bangStartIndex M₀ b₀
  have he := Real.exp_pos 1
  have hj₀_lt : j₀ < m := by
    by_contra hnot; push Not at hnot
    have hempty : Finset.Icc (j₀ + 1) m = ∅ := by
      ext j; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
    rw [hempty, Finset.sum_empty] at hsum
    linarith [mul_pos he (sub_pos.mpr hac)]
  let pt : ℕ → ℝ := fun k ↦ a + ∑ j ∈ Finset.Icc (k + 1) m, (Real.exp 1 * μ j)⁻¹
  let G : ℕ → ℝ → ℝ := fun k t ↦
    weightSeq μ M₀ k * Real.exp (Real.exp 1 * μ (k + 1) * min 0 (t - pt k))
  have hc_le_pt : c ≤ pt j₀ := by
    have hrw : ∑ j ∈ Finset.Icc (j₀ + 1) m, (Real.exp 1 * μ j)⁻¹ =
        (Real.exp 1)⁻¹ * ∑ j ∈ Finset.Icc (j₀ + 1) m, (μ j)⁻¹ := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ mul_inv _ _
    simp only [pt, hrw]
    have hmul := mul_le_mul_of_nonneg_left hsum (inv_pos.mpr he).le
    have hcancel : (Real.exp 1)⁻¹ * (Real.exp 1 * (c - a)) = c - a := by field_simp
    linarith
  let yext : ℕ → ℝ := fun k ↦ if hk : k < m then y ⟨k, hk⟩ else a
  have hyext_mem : ∀ k ≤ m, a ≤ yext k ∧ yext k ≤ c := fun k _ ↦ by
    by_cases hk : k < m <;> simp only [yext, hk, ↓reduceDIte]
    · exact ⟨(hy_mem ⟨k, hk⟩).1, (hy_mem ⟨k, hk⟩).2.le⟩
    · exact ⟨le_rfl, hac.le⟩
  have hyext_anti : ∀ k < m, yext (k + 1) ≤ yext k := fun k hk ↦ by
    by_cases hk1 : k + 1 < m <;> simp only [yext, hk, hk1, ↓reduceDIte]
    · exact hy_anti ⟨k, hk⟩ ⟨k + 1, hk1⟩ (Nat.le_succ k)
    · exact (hy_mem ⟨k, hk⟩).1
  have hG_nn : ∀ k t, 0 ≤ G k t := fun k t ↦
    mul_nonneg (weightSeq_pos hμ hM₀ k).le (Real.exp_pos _).le
  have hStepA : ∀ d ≤ m, 1 ≤ m - d → ∀ t ∈ Set.Icc (yext (m - d)) c,
      |iteratedDerivWithin (m - d) f (Set.Icc a c) t| ≤ G (m - d) t := by
    intro d; induction d with
    | zero =>
      intro _ _ t ht; simp only [Nat.sub_zero]
      have hat : a ≤ t := le_trans (hyext_mem m le_rfl).1 ht.1
      have hpt_m : pt m = a := by simp [pt]
      have hGm : G m t = weightSeq μ M₀ m := by
        simp [G, hpt_m, min_eq_left (by linarith : 0 ≤ t - a)]
      rw [hGm]; exact hderiv m (Finset.mem_Icc.mpr ⟨hm, le_rfl⟩) t ⟨hat, ht.2⟩
    | succ d ih =>
      intro hd hpos t ht
      set k := m - (d + 1)
      have hkm : k < m := by omega
      have hIH := ih (by omega) (by omega)
      rw [show m - d = k + 1 by omega] at hIH
      have hat : a ≤ t := le_trans (hyext_mem k hkm.le).1 ht.1
      by_cases ht_ge : pt k ≤ t
      · rw [show G k t = weightSeq μ M₀ k by simp [G, min_eq_left (by linarith : 0 ≤ t - pt k)]]
        exact hderiv k (Finset.mem_Icc.mpr ⟨hpos, hkm.le⟩) t ⟨hat, ht.2⟩
      · push Not at ht_ge
        have hy0 : iteratedDerivWithin k f (Set.Icc a c) (yext k) = 0 := by
          simp only [yext, hkm, ↓reduceDIte]; exact hy_deriv ⟨k, hkm⟩
        have hftc := abs_iteratedDerivWithin_le_integral_of_zero hac (by omega : k + 1 ≤ m) hf
          (hyext_mem k hkm.le).1 ht.1 ht.2 hy0 (by fun_prop)
          fun s hs ↦ hIH s ⟨le_trans (hyext_anti k hkm) hs.1, le_trans hs.2 ht.2⟩
        have hint_mono : ∫ s in yext k..t, G (k + 1) s ≤ ∫ s in a..t, G (k + 1) s := by
          rw [← integral_add_adjacent_intervals
            (Continuous.intervalIntegrable (by fun_prop) a (yext k))
            (Continuous.intervalIntegrable (by fun_prop) (yext k) t)]
          linarith [intervalIntegral.integral_nonneg (μ := volume) (hyext_mem k hkm.le).1
            (fun s _ ↦ hG_nn (k + 1) s)]
        exact le_trans hftc (le_trans hint_mono
          (integral_bangEnvelope_lt hμ hM₀ hkm hat ht_ge.le).le)
  by_cases hj₀_zero : j₀ = 0
  · have hM₀_le : M₀ ≤ b₀ := (div_le_one hb₀).mp <| by
      rw [← Real.exp_log (div_pos hM₀ hb₀), Real.exp_le_one_iff]
      exact Nat.ceil_eq_zero.mp hj₀_zero
    have h1_bd : ∀ s ∈ Set.Icc (yext 1) c, |iteratedDerivWithin 1 f (Set.Icc a c) s| ≤ G 1 s := by
      have hA := hStepA (m - 1) (Nat.sub_le m 1) (by omega)
      rwa [show m - (m - 1) = 1 by omega] at hA
    have hy0 : iteratedDerivWithin 0 f (Set.Icc a c) (yext 0) = 0 := by
      simp only [yext, show 0 < m by omega, ↓reduceDIte]; exact hy_deriv ⟨0, by omega⟩
    have hftc := abs_iteratedDerivWithin_le_integral_of_zero hac hm hf
      (hyext_mem 0 (Nat.zero_le m)).1 (hyext_mem 0 (Nat.zero_le m)).2 le_rfl hy0 (by fun_prop)
      fun s hs ↦ h1_bd s ⟨le_trans (hyext_anti 0 hm) hs.1, hs.2⟩
    have hint_mono : ∫ s in yext 0..c, G 1 s ≤ ∫ s in a..c, G 1 s := by
      rw [← integral_add_adjacent_intervals
        (Continuous.intervalIntegrable (by fun_prop) a (yext 0))
        (Continuous.intervalIntegrable (by fun_prop) (yext 0) c)]
      linarith [intervalIntegral.integral_nonneg (μ := volume) (hyext_mem 0 (Nat.zero_le m)).1
        (fun s _ ↦ hG_nn 1 s)]
    have hstrict := integral_bangEnvelope_lt hμ hM₀ hm hac.le (hj₀_zero ▸ hc_le_pt)
    have hG0_le : G 0 c ≤ M₀ := by
      simp only [G, weightSeq_zero]
      have hexp1 : Real.exp (Real.exp 1 * μ 1 * min 0 (c - pt 0)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos
          (mul_nonneg he.le (hμ.nonneg le_rfl)) (min_le_left _ _))
      nlinarith
    simp only [iteratedDerivWithin_zero] at hftc; linarith
  · have hj₀_pos : 1 ≤ j₀ := Nat.one_le_iff_ne_zero.mpr hj₀_zero
    have hstart : ∀ t ∈ Set.Icc (y ⟨j₀, hj₀_lt⟩) c,
        |iteratedDerivWithin j₀ f (Set.Icc a c) t| ≤
          weightSeq μ M₀ j₀ * Real.exp (Real.exp 1 * μ (j₀ + 1) * (t - c)) := fun t ht ↦ by
      have hA := hStepA (m - j₀) (Nat.sub_le m j₀) (by omega)
      rw [show m - (m - j₀) = j₀ by omega] at hA
      have hle := hA t (by simpa [yext, hj₀_lt] using ht)
      exact le_trans hle (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (le_trans (min_le_right _ _) (by linarith))
          (mul_nonneg he.le (hμ.nonneg (by omega))))) (weightSeq_pos hμ hM₀ j₀).le)
    have hfinal := abs_lt_exp_neg_mul_of_tail_bound hμ hM₀ hac hj₀_pos hj₀_lt hf
      hy_mem hy_anti hy_deriv hstart
    have hH0_le : Real.exp (-(j₀ : ℝ)) * M₀ ≤ b₀ := by
      have hdiv : M₀ / b₀ ≤ Real.exp (j₀ : ℝ) := by
        rw [← Real.exp_log (div_pos hM₀ hb₀)]; exact Real.exp_le_exp.mpr (Nat.le_ceil _)
      rw [Real.exp_neg]
      have h2 := mul_le_mul_of_nonneg_left ((div_le_iff₀ hb₀).mp hdiv)
        (inv_pos.mpr (Real.exp_pos (j₀ : ℝ))).le
      have hcancel : (Real.exp (j₀ : ℝ))⁻¹ * (b₀ * Real.exp (j₀ : ℝ)) = b₀ := by field_simp
      linarith
    linarith

private lemma zeroCountWithMult_lt_of_reflect {μ : ℕ → ℝ} (hμ : IsAdmissibleWeight μ)
    {M₀ b₀ a c : ℝ} (hM₀ : 0 < M₀) (hb₀ : 0 < b₀) (hac : a < c) {m : ℕ} (hm : 1 ≤ m)
    (hsum : Real.exp 1 * (c - a) ≤ ∑ j ∈ Finset.Icc (bangStartIndex M₀ b₀ + 1) m, (μ j)⁻¹)
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ m f (Set.Icc a c))
    (hderiv : ∀ k ∈ Finset.Icc 1 m, ∀ x ∈ Set.Icc a c,
      |iteratedDerivWithin k f (Set.Icc a c) x| ≤ weightSeq μ M₀ k)
    (hfa : b₀ ≤ |f a|) :
    zeroCountWithMult f (Set.Icc a c) < (m : ℕ∞) := by
  let g : ℝ → ℝ := fun t ↦ f (a + c - t)
  have hg_cd : ContDiffOn ℝ m g (Set.Icc a c) :=
    hf.comp (by fun_prop) fun _ ht ↦ ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hg_deriv : ∀ k ∈ Finset.Icc 1 m, ∀ x ∈ Set.Icc a c,
      |iteratedDerivWithin k g (Set.Icc a c) x| ≤ weightSeq μ M₀ k := fun k hk x hx ↦ by
    rw [iteratedDerivWithin_reflect_Icc, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    exact hderiv k hk (a + c - x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hlt := zeroCountWithMult_lt_of_sum_inv_ge hμ hM₀ hb₀ hac hm hsum hg_cd hg_deriv
    (by simpa [g] using hfa)
  rwa [zeroCountWithMult_reflect_Icc] at hlt

/-- **Two-Sided Bang Zero-Counting Theorem** (derivative-bound form, requiring no $k = 0$ bound):
let $a < b$, let $(\mu, M_0, b - a, b_0)$ be Bang-admissible with Bang degree
$N = N(\mu, M_0, b - a, b_0)$, and suppose $f \in C^{\max(N, 1)}([a, b])$ satisfies
$|f^{(k)}_{[a, b]}(x)| \le M_k$ for all $1 \le k \le \max(N, 1)$ and $x \in [a, b]$, and
$|f(c)| \ge b_0$ at some $c \in [a, b]$. Then the total number of zeros of $f$ in $[a, b]$
counted with multiplicity is at most $N$. -/
theorem zeroCountWithMult_le_bangDegree_of_deriv_le {μ : ℕ → ℝ} {M₀ b₀ a b : ℝ}
    (hab : a < b) (h_adm : IsBangAdmissible μ M₀ (b - a) b₀)
    {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ (max (bangDegree μ M₀ (b - a) b₀) 1 : ℕ) f (Set.Icc a b))
    (hderiv : ∀ k ∈ Finset.Icc 1 (max (bangDegree μ M₀ (b - a) b₀) 1), ∀ x ∈ Set.Icc a b,
      |iteratedDerivWithin k f (Set.Icc a b) x| ≤ weightSeq μ M₀ k)
    (hmax : ∃ c ∈ Set.Icc a b, b₀ ≤ |f c|) :
    zeroCountWithMult f (Set.Icc a b) ≤ (bangDegree μ M₀ (b - a) b₀ : ℕ∞) := by
  set N := bangDegree μ M₀ (b - a) b₀
  set n := N / 2
  have hN_eq : N = 2 * n := bangDegree_even μ M₀ (b - a) b₀
  set m := n + 1
  have hm_pos : 1 ≤ m := by omega
  have hm_le : m ≤ max N 1 := by omega
  have hm_le' : (m : WithTop ℕ∞) ≤ ((max N 1 : ℕ) : WithTop ℕ∞) := by exact_mod_cast hm_le
  have hsum_full : Real.exp 1 * (b - a) ≤
      ∑ j ∈ Finset.Icc (bangStartIndex M₀ b₀ + 1) m, (μ j)⁻¹ := by
    linarith [le_sum_inv_succ_of_bangAdmissible h_adm]
  obtain ⟨c, hc, hfc⟩ := hmax
  have hle_of_lt : ∀ {v : ℕ∞}, v < (m : ℕ∞) → v ≤ (N : ℕ∞) := fun {v} hv ↦ by
    cases v with
    | top => exact absurd hv (not_lt_of_ge le_top)
    | coe r => rw [Nat.cast_lt] at hv; rw [Nat.cast_le]; omega
  by_cases hcb_eq : c = b
  · exact hle_of_lt (zeroCountWithMult_lt_of_sum_inv_ge h_adm.1 h_adm.2.1 h_adm.2.2.2.1 hab
      hm_pos hsum_full (hf.of_le hm_le')
      (fun k hk x hx ↦ hderiv k (Finset.Icc_subset_Icc_right hm_le hk) x hx) (hcb_eq ▸ hfc))
  by_cases hca_eq : c = a
  · exact hle_of_lt (zeroCountWithMult_lt_of_reflect h_adm.1 h_adm.2.1 h_adm.2.2.2.1 hab
      hm_pos hsum_full (hf.of_le hm_le')
      (fun k hk x hx ↦ hderiv k (Finset.Icc_subset_Icc_right hm_le hk) x hx) (hca_eq ▸ hfc))
  have hac : a < c := lt_of_le_of_ne hc.1 (Ne.symm hca_eq)
  have hcb : c < b := lt_of_le_of_ne hc.2 hcb_eq
  have hL_lt : zeroCountWithMult f (Set.Icc a c) < (m : ℕ∞) :=
    zeroCountWithMult_lt_of_sum_inv_ge h_adm.1 h_adm.2.1 h_adm.2.2.2.1 hac hm_pos
      (le_trans (mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos 1).le) hsum_full)
      ((hf.of_le hm_le').mono (Set.Icc_subset_Icc_right hcb.le))
      (fun k hk x hx ↦ by
        rw [iteratedDerivWithin_Icc_eq_of_contDiffOn hac le_rfl hcb.le
          (le_trans (Finset.mem_Icc.mp hk).2 hm_le) hf hx]
        exact hderiv k (Finset.Icc_subset_Icc_right hm_le hk) x ⟨hx.1, le_trans hx.2 hcb.le⟩) hfc
  have hR_lt : zeroCountWithMult f (Set.Icc c b) < (m : ℕ∞) :=
    zeroCountWithMult_lt_of_reflect h_adm.1 h_adm.2.1 h_adm.2.2.2.1 hcb hm_pos
      (le_trans (mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos 1).le) hsum_full)
      ((hf.of_le hm_le').mono (Set.Icc_subset_Icc_left hac.le))
      (fun k hk x hx ↦ by
        rw [iteratedDerivWithin_Icc_eq_of_contDiffOn hcb hac.le le_rfl
          (le_trans (Finset.mem_Icc.mp hk).2 hm_le) hf hx]
        exact hderiv k (Finset.Icc_subset_Icc_right hm_le hk) x ⟨le_trans hac.le hx.1, hx.2⟩) hfc
  by_contra hgt; push Not at hgt
  have hge_2m1 : ((2 * m - 1 : ℕ) : ℕ∞) ≤ zeroCountWithMult f (Set.Icc a b) := by
    rw [show 2 * m - 1 = N + 1 by omega]
    cases h : zeroCountWithMult f (Set.Icc a b) with
    | top => exact le_top
    | coe r => rw [h, Nat.cast_lt] at hgt; exact Nat.cast_le.mpr (by omega)
  rcases exists_split_ge_of_contDiffOn hac hcb (hf.of_le hm_le') hge_2m1 with hL | hR
  · exact not_lt.mpr hL hL_lt
  · exact not_lt.mpr hR hR_lt

/-- **Two-Sided Bang Zero-Counting Theorem** when the Bang degree $N \ge 1$, requiring no $k = 0$
bound on $f$. -/
theorem zeroCountWithMult_le_bangDegree_of_pos {μ : ℕ → ℝ} {M₀ b₀ a b : ℝ}
    (hab : a < b) (h_adm : IsBangAdmissible μ M₀ (b - a) b₀)
    (hN_pos : 1 ≤ bangDegree μ M₀ (b - a) b₀)
    {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ (bangDegree μ M₀ (b - a) b₀) f (Set.Icc a b))
    (hderiv : ∀ k ∈ Finset.Icc 1 (bangDegree μ M₀ (b - a) b₀), ∀ x ∈ Set.Icc a b,
      |iteratedDerivWithin k f (Set.Icc a b) x| ≤ weightSeq μ M₀ k)
    (hmax : ∃ c ∈ Set.Icc a b, b₀ ≤ |f c|) :
    zeroCountWithMult f (Set.Icc a b) ≤ (bangDegree μ M₀ (b - a) b₀ : ℕ∞) := by
  have hmax_eq : max (bangDegree μ M₀ (b - a) b₀) 1 = bangDegree μ M₀ (b - a) b₀ :=
    max_eq_left hN_pos
  exact zeroCountWithMult_le_bangDegree_of_deriv_le hab h_adm (hmax_eq.symm ▸ hf)
    (hmax_eq.symm ▸ hderiv) hmax

/-- **Bang's Zero-Counting Theorem** (Bang 1953 / Rainer 2022): let $a < b$, let $\mu$ be an
admissible weight with $0 < b_0 < M_0$, and assume $(\mu, M_0, b - a, b_0)$ is Bang-admissible
with $N = N(\mu, M_0, b - a, b_0)$. If $f$ is $(\mu^{|N}, M_0)$-smooth on $[a, b]$ and
$|f(c)| \ge b_0$ for some $c \in [a, b]$, then the total number of zeros of $f$ in $[a, b]$
(counted with multiplicity) is finite and at most $N$. -/
theorem zeroCountWithMult_le_bangDegree {μ : ℕ → ℝ} {M₀ b₀ a b : ℝ}
    (hab : a < b) (hbM : b₀ < M₀) (h_adm : IsBangAdmissible μ M₀ (b - a) b₀)
    {f : ℝ → ℝ}
    (hf : IsWeightSmoothOn μ M₀ (bangDegree μ M₀ (b - a) b₀) (Set.Icc a b) f)
    (hmax : ∃ c ∈ Set.Icc a b, b₀ ≤ |f c|) :
    zeroCountWithMult f (Set.Icc a b) ≤ (bangDegree μ M₀ (b - a) b₀ : ℕ∞) ∧
      {x ∈ Set.Icc a b | f x = 0}.Finite := by
  have hj₀_pos : 1 ≤ bangStartIndex M₀ b₀ := Nat.one_le_iff_ne_zero.mpr fun h0 ↦ by
    have hlog := Real.log_pos ((one_lt_div h_adm.2.2.2.1).mpr hbM)
    linarith [Nat.ceil_eq_zero.mp h0]
  have hN_pos : 1 ≤ bangDegree μ M₀ (b - a) b₀ := by
    have h1 := bangStartIndex_le_bangDegree_div_two h_adm
    have h2 := bangDegree_even μ M₀ (b - a) b₀
    omega
  have hle := zeroCountWithMult_le_bangDegree_of_pos hab h_adm hN_pos hf.contDiffOn
    (fun k hk x hx ↦ hf.abs_iteratedDerivWithin_le (Nat.cast_le.mpr (Finset.mem_Icc.mp hk).2) hx)
    hmax
  exact ⟨hle, (finite_zero_set_of_zeroCountWithMult_lt_top
    (lt_of_le_of_lt hle (ENat.natCast_lt_top _))).1⟩

/-- Supremum-norm formulation of **Bang's Zero-Counting Theorem**: replaces the point witness
`∃ c ∈ [a, b], b₀ ≤ |f c|` by `b₀ ≤ sSup ((fun x ↦ |f x|) '' Set.Icc a b)` using compactness of
`[a, b]`. -/
theorem zeroCountWithMult_le_bangDegree_of_sSup {μ : ℕ → ℝ} {M₀ b₀ a b : ℝ}
    (hab : a < b) (hbM : b₀ < M₀) (h_adm : IsBangAdmissible μ M₀ (b - a) b₀)
    {f : ℝ → ℝ}
    (hf : IsWeightSmoothOn μ M₀ (bangDegree μ M₀ (b - a) b₀) (Set.Icc a b) f)
    (hsup : b₀ ≤ sSup ((fun x ↦ |f x|) '' Set.Icc a b)) :
    zeroCountWithMult f (Set.Icc a b) ≤ (bangDegree μ M₀ (b - a) b₀ : ℕ∞) ∧
      {x ∈ Set.Icc a b | f x = 0}.Finite := by
  have hne : (Set.Icc a b).Nonempty := Set.nonempty_Icc.mpr hab.le
  obtain ⟨c, hc, hmax_c⟩ := isCompact_Icc.exists_isMaxOn hne
    (continuous_abs.comp_continuousOn hf.contDiffOn.continuousOn)
  exact zeroCountWithMult_le_bangDegree hab hbM h_adm hf
    ⟨c, hc, le_trans hsup (csSup_le (hne.image _) (by rintro _ ⟨x, hx, rfl⟩; exact hmax_c hx))⟩

/-! ### 5. Non-Vacuity Witnesses -/

/-- Non-vacuity witness (simple zero): $f(x) = x - 1/2$ has exactly $1$ zero (with multiplicity)
on $[0, 1]$. -/
private theorem zeroCountWithMult_linear_witness :
    zeroCountWithMult (fun x : ℝ ↦ x - 1 / 2) (Set.Icc 0 1) = 1 := by
  rw [zeroCountWithMult_eq_sum_of_subset {(1 / 2 : ℝ)}
    (fun x hx ↦ by rw [Finset.mem_singleton] at hx; subst hx; constructor <;> norm_num)
    (fun x _ hx ↦ Finset.mem_singleton.mpr (by linarith)), Finset.sum_singleton]
  have hderiv1 : iteratedDerivWithin 1 (fun x : ℝ ↦ x - 1 / 2) (Set.Icc 0 1) (1 / 2) = 1 := by
    rw [iteratedDerivWithin_one]
    exact (by simpa using (hasDerivAt_id (1 / 2 : ℝ)).sub_const (1 / 2 : ℝ) :
      HasDerivAt (fun x : ℝ ↦ x - 1 / 2) 1 (1 / 2)).hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc (by norm_num) (1 / 2) ⟨by norm_num, by norm_num⟩)
  exact le_antisymm (zeroOrderWithin_le_of_ne_zero (n := 1) (by rw [hderiv1]; norm_num))
    ((one_le_zeroOrderWithin_iff _ _ _).mpr (by norm_num))

/-- Non-vacuity witness (double zero): $f(x) = (x - 1/2)^2$ has multiplicity $2$ at $1/2$ and
total multiplicity-counted zero count $2$ on $[0, 1]$. -/
private theorem zeroCountWithMult_sq_witness :
    zeroCountWithMult (fun x : ℝ ↦ (x - 1 / 2) ^ 2) (Set.Icc 0 1) = 2 := by
  rw [zeroCountWithMult_eq_sum_of_subset {(1 / 2 : ℝ)}
    (fun x hx ↦ by rw [Finset.mem_singleton] at hx; subst hx; constructor <;> norm_num)
    (fun x _ hx ↦ Finset.mem_singleton.mpr (by linarith [sq_eq_zero_iff.mp hx])),
    Finset.sum_singleton]
  have hud : UniqueDiffOn ℝ (Set.Icc (0 : ℝ) 1) := uniqueDiffOn_Icc (by norm_num)
  have hmem : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hderiv1 : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      derivWithin (fun t : ℝ ↦ (t - 1 / 2) ^ 2) (Set.Icc 0 1) x = 2 * (x - 1 / 2) := fun x hx ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ t - 1 / 2) 1 x := by
      simpa using (hasDerivAt_id x).sub_const (1 / 2 : ℝ)
    have h2 : HasDerivAt (fun t : ℝ ↦ (t - 1 / 2) ^ 2) (2 * (x - 1 / 2)) x := by
      have hmul : HasDerivAt (fun t : ℝ ↦ (t - 1 / 2) * (t - 1 / 2))
          (1 * (x - 1 / 2) + (x - 1 / 2) * 1) x := h1.mul h1
      simpa [sq, two_mul, mul_one] using hmul
    exact h2.hasDerivWithinAt.derivWithin (hud x hx)
  have hderiv2 : iteratedDerivWithin 2 (fun t : ℝ ↦ (t - 1 / 2) ^ 2) (Set.Icc 0 1) (1 / 2) = 2 := by
    rw [iteratedDerivWithin_succ, iteratedDerivWithin_one,
      derivWithin_congr hderiv1 (hderiv1 (1 / 2) hmem)]
    have h1 : HasDerivAt (fun t : ℝ ↦ t - 1 / 2) 1 (1 / 2) := by
      simpa using (hasDerivAt_id (1 / 2 : ℝ)).sub_const (1 / 2 : ℝ)
    exact (by simpa using h1.const_mul 2 :
      HasDerivAt (fun t : ℝ ↦ 2 * (t - 1 / 2)) 2 (1 / 2)).hasDerivWithinAt.derivWithin
      (hud (1 / 2) hmem)
  refine le_antisymm (zeroOrderWithin_le_of_ne_zero (n := 2) (by rw [hderiv2]; norm_num)) ?_
  rw [show (2 : ℕ∞) = ((2 : ℕ) : ℕ∞) from rfl, natCast_le_zeroOrderWithin_iff]
  intro k hk; interval_cases k
  · norm_num
  · rw [iteratedDerivWithin_one, hderiv1 (1 / 2) hmem]; norm_num

/-- Non-vacuity witness for Bang's theorem: applying `zeroCountWithMult_le_bangDegree` to
$f(x) = x - 1/2$ on $[0, 1]$ with the analytic weight $\mu(j) = j$, $M_0 = 1$, $b_0 = 1/2$. -/
private theorem bangDegree_zeroCountWithMult_witness :
    IsBangAdmissible (fun j : ℕ ↦ (j : ℝ)) 1 (1 - 0) (1 / 2) ∧
      zeroCountWithMult (fun x : ℝ ↦ x - 1 / 2) (Set.Icc 0 1) ≤
        (bangDegree (fun j : ℕ ↦ (j : ℝ)) 1 (1 - 0) (1 / 2) : ℕ∞) := by
  have hadm := isBangAdmissible_of_quasianalytic isQuasianalyticWeight_id one_pos
    (by norm_num : (0 : ℝ) < 1 - 0) (by norm_num : (0 : ℝ) < 1 / 2)
  refine ⟨hadm, ?_⟩
  have hsmooth : IsWeightSmoothOn (fun j : ℕ ↦ (j : ℝ)) 1
      (bangDegree (fun j : ℕ ↦ (j : ℝ)) 1 (1 - 0) (1 / 2)) (Set.Icc 0 1)
      (fun x : ℝ ↦ x - 1 / 2) := by
    refine ⟨(contDiff_id.sub contDiff_const).contDiffOn, fun j _ x hx ↦ ?_⟩
    rw [weightSeq_id]
    cases j with
    | zero =>
      simp only [iteratedDerivWithin_zero, Nat.factorial_zero, Nat.cast_one]
      rw [abs_le]; constructor <;> linarith [hx.1, hx.2]
    | succ j =>
      have hderiv1 : Set.EqOn (derivWithin (fun t : ℝ ↦ t - 1 / 2) (Set.Icc 0 1)) (fun _ ↦ 1)
          (Set.Icc 0 1) := fun y hy ↦
        (by simpa using (hasDerivAt_id y).sub_const (1 / 2 : ℝ) :
          HasDerivAt (fun t : ℝ ↦ t - 1 / 2) 1 y).hasDerivWithinAt.derivWithin
          (uniqueDiffOn_Icc (by norm_num) y hy)
      rw [iteratedDerivWithin_succ', iteratedDerivWithin_congr hderiv1 hx,
        iteratedDerivWithin_const]
      split_ifs with hj
      · subst hj; norm_num
      · rw [abs_zero]; exact Nat.cast_nonneg _
  exact (zeroCountWithMult_le_bangDegree (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 / 2 : ℝ) < 1)
    hadm hsmooth ⟨1, ⟨by norm_num, le_rfl⟩, by norm_num⟩).1

end PaperLib.DenjoyCarleman

