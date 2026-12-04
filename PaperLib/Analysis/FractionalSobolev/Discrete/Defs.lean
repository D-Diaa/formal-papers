module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.InfiniteSum.Real

import PaperLib.Analysis.FractionalSobolev.DiscreteHolder
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.Analysis.MeanInequalities
import TauCeti.Analysis.SumIntegralComparisons

/-!
# Discrete Lebesgue and Fractional Sobolev Spaces on `hℤ`

This module defines discrete Lebesgue norms `ℓ^q_h` and discrete fractional Gagliardo--Sobolev
seminorms and norms `W^{θ,p}_h` on `ℤ → ℝ` parameterized by grid step `h : ℝ`.

## Main definitions

* `PaperLib.DiscreteSobolev.discreteLpSum`, `PaperLib.DiscreteSobolev.discreteLpNorm`,
  `PaperLib.DiscreteSobolev.MemDiscreteLp`: discrete `ℓ^q_h` sum, norm, and summability predicate.
* `PaperLib.DiscreteSobolev.discreteWspSeminorm`, `PaperLib.DiscreteSobolev.MemDiscreteWsp`,
  `PaperLib.DiscreteSobolev.discreteWspNorm`: discrete `W^{θ,p}_h` Gagliardo seminorm, membership,
  and full norm.

## Main results

* `PaperLib.DiscreteSobolev.discreteLpNorm_triangle`,
  `PaperLib.DiscreteSobolev.memDiscreteLp_and_norm_le_interp`,
  `PaperLib.DiscreteSobolev.discreteLpNorm_le_of_finite_support`: Minkowski triangle inequality,
  Hölder interpolation, and finite-support norm comparison in `ℓ^q_h`.
* `PaperLib.DiscreteSobolev.discreteWspSeminorm_triangle`,
  `PaperLib.DiscreteSobolev.memDiscreteWsp_of_finite_support`,
  `PaperLib.DiscreteSobolev.memDiscreteWsp_of_le`,
  `PaperLib.DiscreteSobolev.discreteWsp_embed_smaller_exponent`: Minkowski triangle inequality,
  finite-support membership, and uniform-in-`h` exponent monotonicity in `W^{θ,p}_h`.

## References

* E. Di Nezza, G. Palatucci, E. Valdinoci, *Hitchhiker's guide to the fractional Sobolev spaces*,
  Bull. Sci. Math. 136 (2012), 521–573, DOI `10.1016/j.bulsci.2011.12.004`.
* Ó. Ciaurri, L. Roncal, P. R. Stinga, J. L. Torrea, J. L. Varona, *Nonlocal discrete diffusion
  equations and the fractional discrete Laplacian, regularity and applications*, Adv. Math. 330
  (2018), 688–738, DOI `10.1016/j.aim.2018.03.023`.
-/

public section

noncomputable section

open Filter Finset MeasureTheory Set
open scoped Topology

namespace PaperLib.DiscreteSobolev

/-! ### Private Helpers -/

private lemma integral_Ioi_add_rpow_of_lt {a c : ℝ} (ha : a < -1) (hc : 0 < c) :
    ∫ x in Ioi (0 : ℝ), (x + c) ^ a = c ^ (a + 1) / (-(a + 1)) := by
  have ha1 : a + 1 < 0 := by linarith
  have hd : ∀ x ∈ Ici (0 : ℝ),
      HasDerivAt (fun t : ℝ ↦ (t + c) ^ (a + 1) / (a + 1)) ((x + c) ^ a) x := by
    intro x hx
    have hxpos : 0 < x + c := by linarith [mem_Ici.mp hx]
    have hpow : HasDerivAt (fun t : ℝ ↦ (t + c) ^ (a + 1))
        (1 * (a + 1) * (id x + c) ^ (a + 1 - 1)) x :=
      ((hasDerivAt_id x).add_const c).rpow_const (Or.inl hxpos.ne')
    convert hpow.div_const (a + 1) using 1
    simp [ha1.ne]
  have hint : IntegrableOn (fun x : ℝ ↦ (x + c) ^ a) (Ioi 0) :=
    integrableOn_add_rpow_Ioi_of_lt ha (by linarith)
  have ht : Tendsto (fun t : ℝ ↦ (t + c) ^ (a + 1) / (a + 1)) atTop (𝓝 (0 / (a + 1))) := by
    apply Tendsto.div_const
    rw [← neg_neg (a + 1)]
    exact (tendsto_rpow_neg_atTop (neg_pos.mpr ha1)).comp
      (tendsto_atTop_add_const_right _ c tendsto_id)
  have hres := integral_Ioi_of_hasDerivAt_of_tendsto' hd hint ht
  rw [hres, zero_div, zero_sub, zero_add]
  field_simp [ha1.ne]

private lemma summable_int_abs_rpow_neg {α : ℝ} (hα : 1 < α) :
    Summable fun k : ℤ ↦ |(k : ℝ)| ^ (-α) := by
  refine Summable.of_nat_of_neg ?_ ?_
  · have h : Summable fun n : ℕ ↦ ((n : ℝ) ^ (-α)) := Real.summable_nat_rpow.mpr (by linarith)
    refine h.congr fun n ↦ ?_
    have hnn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    simp [abs_of_nonneg hnn]
  · have h : Summable fun n : ℕ ↦ ((n : ℝ) ^ (-α)) := Real.summable_nat_rpow.mpr (by linarith)
    refine h.congr fun n ↦ ?_
    have hnn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    simp [abs_of_nonneg hnn]

theorem summable_int_kernel {h α : ℝ} (hh : 0 < h) (hα : 1 < α) :
    Summable fun k : ℤ ↦ if k = 0 then (0 : ℝ) else h / |h * (k : ℝ)| ^ α := by
  have hbase : Summable fun k : ℤ ↦ h ^ (1 - α) * |(k : ℝ)| ^ (-α) :=
    (summable_int_abs_rpow_neg hα).mul_left (h ^ (1 - α))
  refine hbase.congr fun k ↦ ?_
  by_cases hk : k = 0
  · subst hk
    have hα0 : (-α) ≠ 0 := by linarith
    simp [Real.zero_rpow hα0]
  · have hk' : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
    have hkpos : 0 < |(k : ℝ)| := abs_pos.mpr hk'
    simp only [hk, ↓reduceIte, abs_mul, abs_of_pos hh, Real.mul_rpow hh.le hkpos.le]
    rw [Real.rpow_sub hh, Real.rpow_one, Real.rpow_neg hkpos.le]
    field_simp [(Real.rpow_pos_of_pos hh α).ne', (Real.rpow_pos_of_pos hkpos α).ne']

theorem summable_of_finite_support_int {α : Type*} [AddCommMonoid α] [TopologicalSpace α]
    {g : ℤ → α} (M : ℕ) (hg : ∀ i : ℤ, (M : ℤ) < |i| → g i = 0) :
    Summable g := by
  refine summable_of_ne_finset_zero (s := Finset.Icc (-(M : ℤ)) M) fun i hi ↦ ?_
  apply hg
  simp only [Finset.mem_Icc, not_and, not_le] at hi
  by_cases hi0 : 0 ≤ i
  · rw [abs_of_nonneg hi0]
    exact hi (by omega)
  · rw [abs_of_neg (not_le.mp hi0)]
    omega

theorem tsum_eq_sum_Icc_of_finite_support {α : Type*} [AddCommMonoid α]
    [TopologicalSpace α] {g : ℤ → α} (M : ℕ) (hg : ∀ i : ℤ, (M : ℤ) < |i| → g i = 0) :
    ∑' i : ℤ, g i = ∑ i ∈ Finset.Icc (-(M : ℤ)) M, g i := by
  refine tsum_eq_sum fun i hi ↦ ?_
  apply hg
  simp only [Finset.mem_Icc, not_and, not_le] at hi
  by_cases hi0 : 0 ≤ i
  · rw [abs_of_nonneg hi0]
    exact hi (by omega)
  · rw [abs_of_neg (not_le.mp hi0)]
    omega

private lemma summable_prod_of_finite_first {g : ℤ × ℤ → ℝ} (M : ℕ)
    (hsupp : ∀ i j : ℤ, (M : ℤ) < |i| → g (i, j) = 0)
    (hrow : ∀ i : ℤ, Summable fun j : ℤ ↦ g (i, j)) :
    Summable g := by
  have hsingle : ∀ k : ℤ, Summable (fun p : ℤ × ℤ ↦ if p.1 = k then g (k, p.2) else 0) := by
    intro k
    have hinj : Function.Injective (Prod.mk k : ℤ → ℤ × ℤ) := fun _ _ h ↦ (Prod.mk.inj h).2
    rw [← hinj.summable_iff (f := fun p : ℤ × ℤ ↦ if p.1 = k then g (k, p.2) else 0) ?_]
    · exact (hrow k).congr fun j ↦ by simp
    · intro p hp
      simp only [Set.mem_range, not_exists] at hp
      have hne : p.1 ≠ k := fun hpk ↦ hp p.2 (Prod.ext hpk.symm rfl)
      simp [hne]
  have hsum : Summable (fun p : ℤ × ℤ ↦ ∑ k ∈ Finset.Icc (-(M : ℤ)) M,
      if p.1 = k then g (k, p.2) else 0) :=
    summable_sum fun k _ ↦ hsingle k
  refine hsum.congr fun p ↦ ?_
  by_cases hp : p.1 ∈ Finset.Icc (-(M : ℤ)) M
  · simp [hp]
  · have hgt : (M : ℤ) < |p.1| := by
      simp only [Finset.mem_Icc, not_and, not_le] at hp
      by_cases hp0 : 0 ≤ p.1
      · rw [abs_of_nonneg hp0]; exact hp (by omega)
      · rw [abs_of_neg (not_le.mp hp0)]; omega
    simp [hp, hsupp p.1 p.2 hgt]

/-! ### 1. Discrete Lebesgue Spaces `ℓ^q_h` -/

/-- The `q`-th power sum `h * ∑' i : ℤ, |f i| ^ q` of a sequence `f : ℤ → ℝ` at grid step `h`. -/
def discreteLpSum (h q : ℝ) (f : ℤ → ℝ) : ℝ :=
  h * ∑' i : ℤ, |f i| ^ q

/-- Unfolding lemma for `discreteLpSum`. -/
theorem discreteLpSum_def (h q : ℝ) (f : ℤ → ℝ) :
    discreteLpSum h q f = h * ∑' i : ℤ, |f i| ^ q := by
  rfl

/-- Discrete `ℓ^q_h` norm `(h * ∑' i : ℤ, |f i| ^ q) ^ (1 / q)` on `ℤ → ℝ`. -/
def discreteLpNorm (h q : ℝ) (f : ℤ → ℝ) : ℝ :=
  (h * ∑' i : ℤ, |f i| ^ q) ^ (1 / q)

/-- Unfolding lemma for `discreteLpNorm`. -/
theorem discreteLpNorm_def (h q : ℝ) (f : ℤ → ℝ) :
    discreteLpNorm h q f = (h * ∑' i : ℤ, |f i| ^ q) ^ (1 / q) := by
  rfl

/-- Membership predicate for `ℓ^q_h(ℤ)` requiring summability of `i ↦ h * |f i| ^ q`. -/
def MemDiscreteLp (h q : ℝ) (f : ℤ → ℝ) : Prop :=
  Summable fun i : ℤ ↦ h * |f i| ^ q

/-- Unfolding lemma for `MemDiscreteLp`. -/
theorem memDiscreteLp_def (h q : ℝ) (f : ℤ → ℝ) :
    MemDiscreteLp h q f ↔ Summable fun i : ℤ ↦ h * |f i| ^ q := by
  rfl

theorem memDiscreteLp_iff_summable {h : ℝ} (hh : h ≠ 0) (q : ℝ) (f : ℤ → ℝ) :
    MemDiscreteLp h q f ↔ Summable fun i : ℤ ↦ |f i| ^ q := by
  rw [memDiscreteLp_def, summable_mul_left_iff hh]

@[simp, grind =]
theorem discreteLpSum_zero_step (q : ℝ) (f : ℤ → ℝ) : discreteLpSum 0 q f = 0 := by
  rw [discreteLpSum_def, zero_mul]

@[simp, grind =]
theorem discreteLpNorm_zero_step {q : ℝ} (hq : q ≠ 0) (f : ℤ → ℝ) :
    discreteLpNorm 0 q f = 0 := by
  rw [discreteLpNorm_def, zero_mul, Real.zero_rpow (one_div_ne_zero hq)]

@[simp, grind =]
theorem discreteLpSum_zero_fun (h : ℝ) {q : ℝ} (hq : q ≠ 0) :
    discreteLpSum h q 0 = 0 := by
  simp [discreteLpSum_def, Real.zero_rpow hq]

@[simp, grind =]
theorem discreteLpNorm_zero_fun (h : ℝ) {q : ℝ} (hq : q ≠ 0) :
    discreteLpNorm h q 0 = 0 := by
  simp [discreteLpNorm_def, Real.zero_rpow hq, Real.zero_rpow (inv_ne_zero hq)]

@[simp]
theorem memDiscreteLp_zero (h : ℝ) {q : ℝ} (hq : q ≠ 0) :
    MemDiscreteLp h q 0 := by
  rw [memDiscreteLp_def]
  simp [Real.zero_rpow hq]

@[simp, grind =]
theorem discreteLpSum_neg (h q : ℝ) (f : ℤ → ℝ) :
    discreteLpSum h q (-f) = discreteLpSum h q f := by
  simp [discreteLpSum_def]

@[simp, grind =]
theorem discreteLpNorm_neg (h q : ℝ) (f : ℤ → ℝ) :
    discreteLpNorm h q (-f) = discreteLpNorm h q f := by
  simp [discreteLpNorm_def]

@[simp]
theorem memDiscreteLp_neg (h q : ℝ) (f : ℤ → ℝ) :
    MemDiscreteLp h q (-f) ↔ MemDiscreteLp h q f := by
  simp [memDiscreteLp_def]

theorem discreteLpSum_abs (h q : ℝ) (f : ℤ → ℝ) :
    discreteLpSum h q (fun i ↦ |f i|) = discreteLpSum h q f := by
  simp [discreteLpSum_def]

theorem discreteLpNorm_abs (h q : ℝ) (f : ℤ → ℝ) :
    discreteLpNorm h q (fun i ↦ |f i|) = discreteLpNorm h q f := by
  simp [discreteLpNorm_def]

theorem memDiscreteLp_abs (h q : ℝ) (f : ℤ → ℝ) :
    MemDiscreteLp h q (fun i ↦ |f i|) ↔ MemDiscreteLp h q f := by
  simp [memDiscreteLp_def]

theorem discreteLpNorm_eq_discreteLpSum_rpow (h q : ℝ) (f : ℤ → ℝ) :
    discreteLpNorm h q f = (discreteLpSum h q f) ^ (1 / q) := by
  rw [discreteLpNorm_def, discreteLpSum_def]

theorem discreteLpSum_nonneg {h : ℝ} (hh : 0 ≤ h) (q : ℝ) (f : ℤ → ℝ) :
    0 ≤ discreteLpSum h q f := by
  rw [discreteLpSum_def]
  exact mul_nonneg hh (tsum_nonneg fun i ↦ Real.rpow_nonneg (abs_nonneg (f i)) q)

theorem discreteLpNorm_nonneg {h : ℝ} (hh : 0 ≤ h) (q : ℝ) (f : ℤ → ℝ) :
    0 ≤ discreteLpNorm h q f := by
  rw [discreteLpNorm_eq_discreteLpSum_rpow]
  exact Real.rpow_nonneg (discreteLpSum_nonneg hh q f) (1 / q)

theorem discreteLpNorm_rpow_eq {h q : ℝ} (hh : 0 ≤ h) (hq : 0 < q) (f : ℤ → ℝ) :
    discreteLpNorm h q f ^ q = discreteLpSum h q f := by
  rw [discreteLpNorm_eq_discreteLpSum_rpow, ← Real.rpow_mul (discreteLpSum_nonneg hh q f),
    one_div_mul_cancel hq.ne', Real.rpow_one]

theorem memDiscreteLp_smul {h q : ℝ} (c : ℝ) {f : ℤ → ℝ}
    (hf : MemDiscreteLp h q f) :
    MemDiscreteLp h q (c • f) := by
  rw [memDiscreteLp_def] at hf ⊢
  have hfun : (fun i : ℤ ↦ h * |(c • f) i| ^ q) = fun i : ℤ ↦ |c| ^ q * (h * |f i| ^ q) := by
    ext i
    simp [Pi.smul_apply, smul_eq_mul, abs_mul, Real.mul_rpow (abs_nonneg c) (abs_nonneg (f i))]
    ring
  rw [hfun]
  exact hf.mul_left (|c| ^ q)

theorem discreteLpNorm_smul {h q : ℝ} (hh : 0 ≤ h) (hq : 0 < q) (c : ℝ) (f : ℤ → ℝ) :
    discreteLpNorm h q (c • f) = |c| * discreteLpNorm h q f := by
  rw [discreteLpNorm_def, discreteLpNorm_def]
  have hfun : (fun i : ℤ ↦ |(c • f) i| ^ q) = fun i : ℤ ↦ |c| ^ q * |f i| ^ q := by
    ext i
    simp [Pi.smul_apply, smul_eq_mul, abs_mul, Real.mul_rpow (abs_nonneg c) (abs_nonneg (f i))]
  rw [hfun, tsum_mul_left, mul_left_comm, ← discreteLpSum_def,
    Real.mul_rpow (Real.rpow_nonneg (abs_nonneg c) q) (discreteLpSum_nonneg hh q f),
    ← Real.rpow_mul (abs_nonneg c), mul_one_div_cancel hq.ne', Real.rpow_one, discreteLpSum_def]

theorem memDiscreteLp_of_finite_support (h : ℝ) {q : ℝ} (hq : q ≠ 0) {f : ℤ → ℝ}
    (M : ℕ) (hf : ∀ i : ℤ, (M : ℤ) < |i| → f i = 0) :
    MemDiscreteLp h q f := by
  rw [memDiscreteLp_def]
  refine summable_of_finite_support_int M fun i hi ↦ ?_
  simp [hf i hi, Real.zero_rpow hq]

private lemma abs_add_rpow_le {q : ℝ} (hq : 1 ≤ q) (a b : ℝ) :
    |a + b| ^ q ≤ (2 : ℝ) ^ (q - 1) * (|a| ^ q + |b| ^ q) := by
  have h0 : ∀ j ∈ ({0, 1} : Finset (Fin 2)), (0 : ℝ) ≤ 1 / 2 := fun _ _ ↦ by norm_num
  have h1 : ∑ j ∈ ({0, 1} : Finset (Fin 2)), (1 / 2 : ℝ) = 1 := by norm_num
  have h2 : ∀ j ∈ ({0, 1} : Finset (Fin 2)), ![|a|, |b|] j ∈ Set.Ici (0 : ℝ) := by
    intro j _; fin_cases j <;> simp [abs_nonneg]
  have hres := ConvexOn.map_sum_le (convexOn_rpow hq) h0 h1 h2
  simp only [Finset.sum_pair (by decide : (0 : Fin 2) ≠ 1), Matrix.cons_val_zero,
    Matrix.cons_val_one, smul_eq_mul, ← mul_add] at hres
  have hmul := mul_le_mul_of_nonneg_left hres (Real.rpow_nonneg zero_le_two q)
  rw [← Real.mul_rpow zero_le_two (by positivity)] at hmul
  have hpow : (|a| + |b|) ^ q ≤ (2 : ℝ) ^ (q - 1) * (|a| ^ q + |b| ^ q) := by
    calc (|a| + |b|) ^ q = (2 * (1 / 2 * (|a| + |b|))) ^ q := by ring_nf
      _ ≤ 2 ^ q * (1 / 2 * (|a| ^ q + |b| ^ q)) := hmul
      _ = 2 ^ (q - 1) * (|a| ^ q + |b| ^ q) := by
          rw [Real.rpow_sub two_pos, Real.rpow_one]; ring
  exact (Real.rpow_le_rpow (abs_nonneg _) (abs_add_le a b) (zero_le_one.trans hq)).trans hpow

theorem memDiscreteLp_add {h q : ℝ} (hq : 1 ≤ q) {f g : ℤ → ℝ}
    (hf : MemDiscreteLp h q f) (hg : MemDiscreteLp h q g) :
    MemDiscreteLp h q (f + g) := by
  rcases eq_or_ne h 0 with rfl | hhne
  · rw [memDiscreteLp_def]; simp
  rw [memDiscreteLp_iff_summable hhne] at hf hg ⊢
  exact Summable.of_nonneg_of_le (fun i ↦ Real.rpow_nonneg (abs_nonneg _) q)
    (fun i ↦ abs_add_rpow_le hq (f i) (g i)) ((hf.add hg).mul_left ((2 : ℝ) ^ (q - 1)))

theorem memDiscreteLp_sub {h q : ℝ} (hq : 1 ≤ q) {f g : ℤ → ℝ}
    (hf : MemDiscreteLp h q f) (hg : MemDiscreteLp h q g) :
    MemDiscreteLp h q (f - g) := by
  rw [sub_eq_add_neg]
  exact memDiscreteLp_add hq hf ((memDiscreteLp_neg h q g).mpr hg)

theorem discreteLpNorm_triangle {h q : ℝ} (hh : 0 ≤ h) (hq : 1 ≤ q) {f g : ℤ → ℝ}
    (hf : MemDiscreteLp h q f) (hg : MemDiscreteLp h q g) :
    discreteLpNorm h q (f + g) ≤ discreteLpNorm h q f + discreteLpNorm h q g := by
  have hqpos : 0 < q := zero_lt_one.trans_le hq
  have hfg : MemDiscreteLp h q (f + g) := memDiscreteLp_add hq hf hg
  have h_enn := ENNReal.Lp_add_le_tsum
    (fun i : ℤ ↦ ENNReal.ofReal (h ^ (1 / q) * |f i|))
    (fun i : ℤ ↦ ENNReal.ofReal (h ^ (1 / q) * |g i|)) hq
  have hnorm_ofReal : ∀ u : ℤ → ℝ, MemDiscreteLp h q u →
      (∑' i : ℤ, ENNReal.ofReal (h ^ (1 / q) * |u i|) ^ q) ^ (1 / q) =
        ENNReal.ofReal (discreteLpNorm h q u) := by
    intro u hu
    have hterm : ∀ i : ℤ,
        ENNReal.ofReal (h ^ (1 / q) * |u i|) ^ q = ENNReal.ofReal (h * |u i| ^ q) := fun i ↦ by
      rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (Real.rpow_nonneg hh _) (abs_nonneg _))
        hqpos.le, Real.mul_rpow (Real.rpow_nonneg hh _) (abs_nonneg _),
        ← Real.rpow_mul hh, one_div_mul_cancel hqpos.ne', Real.rpow_one]
    simp_rw [hterm]
    have hsum : Summable fun i : ℤ ↦ h * |u i| ^ q := (memDiscreteLp_def h q u).mp hu
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun i ↦ mul_nonneg hh (Real.rpow_nonneg (abs_nonneg _) q))
      hsum, tsum_mul_left, ← discreteLpSum_def,
      ENNReal.ofReal_rpow_of_nonneg (discreteLpSum_nonneg hh q u) (one_div_nonneg.mpr hqpos.le),
      ← discreteLpNorm_eq_discreteLpSum_rpow]
  have hle_lhs : (∑' i : ℤ, ENNReal.ofReal (h ^ (1 / q) * |(f + g) i|) ^ q) ^ (1 / q) ≤
      (∑' i : ℤ, (ENNReal.ofReal (h ^ (1 / q) * |f i|) +
        ENNReal.ofReal (h ^ (1 / q) * |g i|)) ^ q) ^ (1 / q) := by
    refine ENNReal.rpow_le_rpow (tsum_le_tsum fun i ↦ ?_) (one_div_nonneg.mpr hqpos.le)
    refine ENNReal.rpow_le_rpow ?_ hqpos.le
    rw [← ENNReal.ofReal_add (mul_nonneg (Real.rpow_nonneg hh _) (abs_nonneg _))
      (mul_nonneg (Real.rpow_nonneg hh _) (abs_nonneg _))]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (abs_add_le (f i) (g i)) (Real.rpow_nonneg hh _)
  have hcomb := (hle_lhs.trans h_enn).trans_eq (by
    rw [hnorm_ofReal f hf, hnorm_ofReal g hg,
      ← ENNReal.ofReal_add (discreteLpNorm_nonneg hh q f) (discreteLpNorm_nonneg hh q g)])
  rw [hnorm_ofReal (f + g) hfg] at hcomb
  exact (ENNReal.ofReal_le_ofReal_iff
    (add_nonneg (discreteLpNorm_nonneg hh q f) (discreteLpNorm_nonneg hh q g))).mp hcomb

theorem discreteLpNorm_eq_zero_iff {h q : ℝ} (hh : 0 < h) (hq : 0 < q) {f : ℤ → ℝ}
    (hf : MemDiscreteLp h q f) :
    discreteLpNorm h q f = 0 ↔ f = 0 := by
  constructor
  · intro hz
    have hsum0 : ∑' i : ℤ, |f i| ^ q = 0 := by
      have h0 : discreteLpSum h q f = 0 := by
        rw [← discreteLpNorm_rpow_eq hh.le hq f, hz, Real.zero_rpow hq.ne']
      rw [discreteLpSum_def] at h0
      exact (mul_eq_zero.mp h0).resolve_left hh.ne'
    have hsumm : Summable fun i : ℤ ↦ |f i| ^ q :=
      (memDiscreteLp_iff_summable hh.ne' q f).mp hf
    ext i
    have hi_le : |f i| ^ q ≤ 0 :=
      hsum0 ▸ hsumm.le_tsum i (fun j _ ↦ Real.rpow_nonneg (abs_nonneg _) q)
    have hi_eq : |f i| ^ q = 0 := le_antisymm hi_le (Real.rpow_nonneg (abs_nonneg _) q)
    exact abs_eq_zero.mp ((Real.rpow_eq_zero (abs_nonneg _) hq.ne').mp hi_eq)
  · rintro rfl
    exact discreteLpNorm_zero_fun h hq.ne'

theorem memDiscreteLp_of_le {h p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) {f : ℤ → ℝ}
    (hf : MemDiscreteLp h p f) :
    MemDiscreteLp h q f := by
  rcases eq_or_ne h 0 with rfl | hhne
  · rw [memDiscreteLp_def]; simp
  rw [memDiscreteLp_iff_summable hhne] at hf ⊢
  have hlim := hf.tendsto_cofinite_zero
  have hlt1 : ∀ᶠ i : ℤ in cofinite, |f i| ^ p < 1 := hlim (Iio_mem_nhds zero_lt_one)
  rw [Filter.eventually_cofinite] at hlt1
  set S : Finset ℤ := hlt1.toFinset
  set M : ℝ := 1 + ∑ i ∈ S, |f i| ^ p
  have hM1 : 1 ≤ M := le_add_of_nonneg_right
    (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg _) p)
  have hbound : ∀ i : ℤ, |f i| ^ q ≤ M ^ ((q - p) / p) * |f i| ^ p := by
    intro i
    have h1 : |f i| ^ p ≤ M := by
      by_cases hi : i ∈ S
      · have hle : |f i| ^ p ≤ ∑ j ∈ S, |f j| ^ p :=
          Finset.single_le_sum (fun j _ ↦ Real.rpow_nonneg (abs_nonneg _) p) hi
        linarith
      · have hnot : ¬ (¬ |f i| ^ p < 1) := fun hcontra ↦ hi (hlt1.mem_toFinset.mpr hcontra)
        push Not at hnot
        linarith
    have h2 : |f i| ≤ M ^ (1 / p) := by
      rw [← Real.rpow_le_rpow_iff (abs_nonneg _) (Real.rpow_nonneg (by positivity) _) hp,
        ← Real.rpow_mul (by positivity), one_div_mul_cancel hp.ne', Real.rpow_one]
      exact h1
    have h3 : |f i| ^ (q - p) ≤ M ^ ((q - p) / p) := by
      have hle := Real.rpow_le_rpow (abs_nonneg _) h2 (sub_nonneg.mpr hpq)
      rwa [← Real.rpow_mul (by positivity), one_div_mul_eq_div] at hle
    calc |f i| ^ q = |f i| ^ (q - p) * |f i| ^ p := by
          by_cases hfi : f i = 0
          · have hq0 : q ≠ 0 := (hp.trans_le hpq).ne'
            simp [hfi, Real.zero_rpow hq0, Real.zero_rpow hp.ne']
          · rw [← Real.rpow_add (abs_pos.mpr hfi), sub_add_cancel]
      _ ≤ M ^ ((q - p) / p) * |f i| ^ p :=
          mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg (abs_nonneg _) p)
  exact Summable.of_nonneg_of_le (fun i ↦ Real.rpow_nonneg (abs_nonneg _) q)
    hbound (hf.mul_left _)

theorem memDiscreteLp_and_norm_le_interp {h p q r : ℝ} (hh : 0 ≤ h) (hp : 0 < p) (hpq : p ≤ q)
    (hqr : q ≤ r) (hpr : p < r) {f : ℤ → ℝ}
    (hfp : MemDiscreteLp h p f) (hfr : MemDiscreteLp h r f) :
    MemDiscreteLp h q f ∧
      discreteLpNorm h q f ≤ max (discreteLpNorm h p f) (discreteLpNorm h r f) := by
  have hq : 0 < q := hp.trans_le hpq
  have hr : 0 < r := hq.trans_le hqr
  set α : ℝ := (1 / q - 1 / r) / (1 / p - 1 / r)
  have hden : 0 < 1 / p - 1 / r := sub_pos.mpr (one_div_lt_one_div_of_lt hp hpr)
  have hnum1 : 0 ≤ 1 / q - 1 / r := sub_nonneg.mpr (one_div_le_one_div_of_le hq hqr)
  have hnum2 : 0 ≤ 1 / p - 1 / q := sub_nonneg.mpr (one_div_le_one_div_of_le hp hpq)
  have hα0 : 0 ≤ α := div_nonneg hnum1 hden.le
  have h1α : 1 - α = (1 / p - 1 / q) / (1 / p - 1 / r) := by
    simp only [α]; field_simp [hden.ne']; ring
  have h1α0 : 0 ≤ 1 - α := by rw [h1α]; exact div_nonneg hnum2 hden.le
  have hcomb : α / p + (1 - α) / r = 1 / q := by
    simp only [α, h1α]; field_simp [hp.ne', hq.ne', hr.ne', hden.ne']; ring
  set t₁ : ℝ := q * α / p
  set t₂ : ℝ := q * (1 - α) / r
  have ht₁0 : 0 ≤ t₁ := div_nonneg (mul_nonneg hq.le hα0) hp.le
  have ht₂0 : 0 ≤ t₂ := div_nonneg (mul_nonneg hq.le h1α0) hr.le
  have ht_sum : t₁ + t₂ = 1 := by
    calc t₁ + t₂ = q * (α / p + (1 - α) / r) := by simp only [t₁, t₂]; ring
      _ = q * (1 / q) := by rw [hcomb]
      _ = 1 := mul_one_div_cancel hq.ne'
  have hp_r_sum : p * t₁ + r * t₂ = q := by
    have hα1 : α + (1 - α) = 1 := add_sub_cancel α 1
    calc p * t₁ + r * t₂ = q * α + q * (1 - α) := by
          simp only [t₁, t₂]
          rw [mul_div_cancel₀ _ hp.ne', mul_div_cancel₀ _ hr.ne']
      _ = q * (α + (1 - α)) := by ring
      _ = q := by rw [hα1, mul_one]
  have hx : ∀ i : ℤ, 0 ≤ h * |f i| ^ p := fun i ↦
    mul_nonneg hh (Real.rpow_nonneg (abs_nonneg _) p)
  have hy : ∀ i : ℤ, 0 ≤ h * |f i| ^ r := fun i ↦
    mul_nonneg hh (Real.rpow_nonneg (abs_nonneg _) r)
  have hxs : Summable fun i : ℤ ↦ h * |f i| ^ p := (memDiscreteLp_def h p f).mp hfp
  have hys : Summable fun i : ℤ ↦ h * |f i| ^ r := (memDiscreteLp_def h r f).mp hfr
  have hhold_sum := PaperLib.Real.summable_rpow_mul_rpow hx hy hxs hys ht₁0 ht₂0 ht_sum.ge
  have hhold := PaperLib.Real.tsum_rpow_mul_rpow_le hx hy hxs hys ht₁0 ht₂0 ht_sum.ge
  have hterm : ∀ i : ℤ, (h * |f i| ^ p) ^ t₁ * (h * |f i| ^ r) ^ t₂ = h * |f i| ^ q := fun i ↦ by
    rw [Real.mul_rpow hh (Real.rpow_nonneg (abs_nonneg _) p),
      Real.mul_rpow hh (Real.rpow_nonneg (abs_nonneg _) r),
      ← Real.rpow_mul (abs_nonneg _), ← Real.rpow_mul (abs_nonneg _)]
    have h1 : h ^ t₁ * |f i| ^ (p * t₁) * (h ^ t₂ * |f i| ^ (r * t₂)) =
        (h ^ t₁ * h ^ t₂) * (|f i| ^ (p * t₁) * |f i| ^ (r * t₂)) := by ring
    rw [h1]
    have hh_eq : h ^ t₁ * h ^ t₂ = h := by
      rcases hh.eq_or_lt with rfl | hhpos
      · have hpos_t : t₁ ≠ 0 ∨ t₂ ≠ 0 := by
          by_contra! hboth
          linarith [ht_sum, hboth.1, hboth.2]
        rcases hpos_t with ht1 | ht2
        · simp [Real.zero_rpow ht1]
        · simp [Real.zero_rpow ht2]
      · rw [← Real.rpow_add hhpos, ht_sum, Real.rpow_one]
    have hfi_eq : |f i| ^ (p * t₁) * |f i| ^ (r * t₂) = |f i| ^ q := by
      by_cases hfi : f i = 0
      · have hpos_t : p * t₁ ≠ 0 ∨ r * t₂ ≠ 0 := by
          by_contra! hboth
          linarith [hp_r_sum, hboth.1, hboth.2]
        rcases hpos_t with hpt | hrt
        · simp [hfi, Real.zero_rpow hpt, Real.zero_rpow hq.ne']
        · simp [hfi, Real.zero_rpow hrt, Real.zero_rpow hq.ne']
      · rw [← Real.rpow_add (abs_pos.mpr hfi), hp_r_sum]
    rw [hh_eq, hfi_eq]
  simp_rw [hterm] at hhold_sum hhold
  simp_rw [tsum_mul_left, ← discreteLpSum_def] at hhold
  refine ⟨memDiscreteLp_of_le hp hpq hfp, ?_⟩
  have hle_rpow := Real.rpow_le_rpow (discreteLpSum_nonneg hh q f) hhold
    (one_div_nonneg.mpr hq.le)
  rw [← discreteLpNorm_eq_discreteLpSum_rpow,
    Real.mul_rpow (Real.rpow_nonneg (discreteLpSum_nonneg hh p f) _)
      (Real.rpow_nonneg (discreteLpSum_nonneg hh r f) _),
    ← Real.rpow_mul (discreteLpSum_nonneg hh p f),
    ← Real.rpow_mul (discreteLpSum_nonneg hh r f)] at hle_rpow
  have hexp1 : t₁ * (1 / q) = (1 / p) * α := by simp only [t₁]; field_simp [hp.ne', hq.ne']
  have hexp2 : t₂ * (1 / q) = (1 / r) * (1 - α) := by simp only [t₂]; field_simp [hr.ne', hq.ne']
  rw [hexp1, hexp2, Real.rpow_mul (discreteLpSum_nonneg hh p f),
    Real.rpow_mul (discreteLpSum_nonneg hh r f),
    ← discreteLpNorm_eq_discreteLpSum_rpow, ← discreteLpNorm_eq_discreteLpSum_rpow] at hle_rpow
  set M := max (discreteLpNorm h p f) (discreteLpNorm h r f)
  have hM0 : 0 ≤ M := le_max_of_le_left (discreteLpNorm_nonneg hh p f)
  refine hle_rpow.trans ?_
  calc discreteLpNorm h p f ^ α * discreteLpNorm h r f ^ (1 - α)
      ≤ M ^ α * M ^ (1 - α) :=
        mul_le_mul
          (Real.rpow_le_rpow (discreteLpNorm_nonneg hh p f) (le_max_left _ _) hα0)
          (Real.rpow_le_rpow (discreteLpNorm_nonneg hh r f) (le_max_right _ _) h1α0)
          (Real.rpow_nonneg (discreteLpNorm_nonneg hh r f) _)
          (Real.rpow_nonneg hM0 _)
    _ = M := by
        rcases hM0.eq_or_lt with hMzero | hMpos
        · rw [← hMzero]
          have hpos_a : α ≠ 0 ∨ 1 - α ≠ 0 := by
            by_contra! hboth; linarith [hboth.1, hboth.2]
          rcases hpos_a with ha | h1a
          · simp [Real.zero_rpow ha]
          · simp [Real.zero_rpow h1a]
        · rw [← Real.rpow_add hMpos, add_sub_cancel, Real.rpow_one]

theorem discreteLpNorm_le_of_finite_support {h p q : ℝ} (hh : 0 ≤ h) (hp : 0 < p) (hpq : p ≤ q)
    {M : ℕ} {f : ℤ → ℝ} (hf : ∀ i : ℤ, (M : ℤ) < |i| → f i = 0) :
    discreteLpNorm h p f ≤
      (((2 * M + 1 : ℕ) : ℝ) * h) ^ (1 / p - 1 / q) * discreteLpNorm h q f := by
  have hq : 0 < q := hp.trans_le hpq
  rcases eq_or_lt_of_le hpq with rfl | hlt
  · simp
  set s : Finset ℤ := Finset.Icc (-(M : ℤ)) M
  have hcard : (s.card : ℝ) = (2 * M + 1 : ℕ) := by
    simp only [s, Int.card_Icc]; norm_cast; omega
  set t₁ : ℝ := p / q
  set t₂ : ℝ := 1 - p / q
  have ht₁0 : 0 ≤ t₁ := div_nonneg hp.le hq.le
  have ht₂0 : 0 ≤ t₂ := sub_nonneg.mpr (div_le_one_of_le₀ hpq hq.le)
  have ht_sum : t₁ + t₂ = 1 := add_sub_cancel _ _
  have hsum_f : ∑' i : ℤ, |f i| ^ p = ∑ i ∈ s, |f i| ^ p :=
    tsum_eq_sum_Icc_of_finite_support M fun i hi ↦ by simp [hf i hi, Real.zero_rpow hp.ne']
  have hsum_q : ∑' i : ℤ, |f i| ^ q = ∑ i ∈ s, |f i| ^ q :=
    tsum_eq_sum_Icc_of_finite_support M fun i hi ↦ by simp [hf i hi, Real.zero_rpow hq.ne']
  have hhold := PaperLib.Real.tsum_rpow_mul_rpow_le
    (x := fun i : s ↦ |f i| ^ q) (y := fun _ : s ↦ (1 : ℝ))
    (fun i ↦ Real.rpow_nonneg (abs_nonneg _) q) (fun _ ↦ zero_le_one)
    Summable.of_finite Summable.of_finite ht₁0 ht₂0 ht_sum.ge
  simp only [tsum_fintype, Real.one_rpow, mul_one, Finset.sum_const, Finset.card_univ,
    Fintype.card_coe, nsmul_eq_mul] at hhold
  have hleft_eq : (∑ i : s, (|f i| ^ q) ^ t₁) = ∑ i ∈ s, |f i| ^ p := by
    rw [← Finset.sum_coe_sort s]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Real.rpow_mul (abs_nonneg _), mul_div_cancel₀ _ hq.ne']
  have hright_eq : (∑ i : s, |f i| ^ q) = ∑ i ∈ s, |f i| ^ q := by rw [← Finset.sum_coe_sort s]
  rw [hleft_eq, hright_eq] at hhold
  have hmul := mul_le_mul_of_nonneg_left hhold hh
  rw [← hsum_f, ← discreteLpSum_def] at hmul
  have hpow := Real.rpow_le_rpow (discreteLpSum_nonneg hh p f) hmul (one_div_nonneg.mpr hp.le)
  rw [← discreteLpNorm_eq_discreteLpSum_rpow] at hpow
  refine hpow.trans_eq ?_
  have hfactor : h * ((∑ i ∈ s, |f i| ^ q) ^ t₁ * (s.card : ℝ) ^ t₂) =
      (((2 * M + 1 : ℕ) : ℝ) * h) ^ (1 - p / q) * (h * ∑ i ∈ s, |f i| ^ q) ^ (p / q) := by
    rw [← hcard, Real.mul_rpow (Nat.cast_nonneg _) hh,
      Real.mul_rpow hh (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg _) q)]
    have hsplit : h = h ^ (1 - p / q) * h ^ (p / q) := by
      rcases hh.eq_or_lt with rfl | hhpos
      · simp [Real.zero_rpow (sub_pos.mpr ((div_lt_one hq).mpr hlt)).ne']
      · rw [← Real.rpow_add hhpos, sub_add_cancel, Real.rpow_one]
    nth_rw 1 [hsplit]
    simp only [t₁, t₂]; ring
  have hsumq_nn : 0 ≤ h * ∑ i ∈ s, |f i| ^ q :=
    mul_nonneg hh (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) q)
  rw [hfactor, Real.mul_rpow (Real.rpow_nonneg (mul_nonneg (Nat.cast_nonneg _) hh) _)
    (Real.rpow_nonneg hsumq_nn _), ← Real.rpow_mul (mul_nonneg (Nat.cast_nonneg _) hh),
    ← Real.rpow_mul hsumq_nn, ← hsum_q, ← discreteLpSum_def]
  have h1 : (1 - p / q) * (1 / p) = 1 / p - 1 / q := by field_simp [hp.ne', hq.ne']
  have h2 : (p / q) * (1 / p) = 1 / q := by field_simp [hp.ne', hq.ne']
  rw [h1, h2, discreteLpNorm_eq_discreteLpSum_rpow]

/-! ### 2. Discrete Fractional Sobolev Spaces `W^{θ,p}_h` -/

private lemma abs_sub_rpow_le {q : ℝ} (hq : 1 ≤ q) (a b : ℝ) :
    |a - b| ^ q ≤ (2 : ℝ) ^ (q - 1) * (|a| ^ q + |b| ^ q) := by
  simpa [sub_eq_add_neg, abs_neg] using abs_add_rpow_le hq a (-b)

theorem summable_prod_mul_of_nonneg {a b : ℤ → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j) (hsa : Summable a) (hsb : Summable b) :
    Summable (fun p : ℤ × ℤ ↦ a p.1 * b p.2) ∧
      ∑' p : ℤ × ℤ, a p.1 * b p.2 ≤ (∑' i, a i) * (∑' j, b j) := by
  have hbound : ∀ s : Finset (ℤ × ℤ),
      ∑ p ∈ s, a p.1 * b p.2 ≤ (∑' i, a i) * (∑' j, b j) := by
    intro s
    have hsub : s ⊆ s.image Prod.fst ×ˢ s.image Prod.snd := fun p hp ↦
      Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hp, Finset.mem_image_of_mem _ hp⟩
    calc ∑ p ∈ s, a p.1 * b p.2
        ≤ ∑ p ∈ s.image Prod.fst ×ˢ s.image Prod.snd, a p.1 * b p.2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ ↦ mul_nonneg (ha p.1) (hb p.2)
      _ = (∑ i ∈ s.image Prod.fst, a i) * (∑ j ∈ s.image Prod.snd, b j) := by
          rw [Finset.sum_product, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
      _ ≤ (∑' i, a i) * (∑' j, b j) :=
          mul_le_mul (hsa.sum_le_tsum _ fun i _ ↦ ha i) (hsb.sum_le_tsum _ fun j _ ↦ hb j)
            (Finset.sum_nonneg fun j _ ↦ hb j) (tsum_nonneg ha)
  have hsum : Summable fun p : ℤ × ℤ ↦ a p.1 * b p.2 :=
    summable_of_sum_le (fun p ↦ mul_nonneg (ha p.1) (hb p.2)) hbound
  exact ⟨hsum, hsum.tsum_le_of_sum_le hbound⟩

/-- Discrete fractional Gagliardo--Sobolev seminorm `[f]_{W^{θ,p}_h}` on `ℤ → ℝ`. -/
def discreteWspSeminorm (θ h p : ℝ) (f : ℤ → ℝ) : ℝ :=
  (∑' i : ℤ, ∑' j : ℤ,
    if j = i then (0 : ℝ)
    else h ^ 2 * |f i - f j| ^ p / |h * ((i : ℝ) - j)| ^ (1 + p * θ)) ^ (1 / p)

/-- Unfolding lemma for `discreteWspSeminorm`. -/
theorem discreteWspSeminorm_def (θ h p : ℝ) (f : ℤ → ℝ) :
    discreteWspSeminorm θ h p f =
      (∑' i : ℤ, ∑' j : ℤ,
        if j = i then (0 : ℝ)
        else h ^ 2 * |f i - f j| ^ p / |h * ((i : ℝ) - j)| ^ (1 + p * θ)) ^ (1 / p) := by
  rfl

/-- Membership predicate for `W^{θ,p}_h(ℤ)`: `f ∈ ℓ^p_h` and the pair Gagliardo difference
quotient is summable over `ℤ × ℤ`. -/
def MemDiscreteWsp (θ h p : ℝ) (f : ℤ → ℝ) : Prop :=
  MemDiscreteLp h p f ∧
    Summable fun z : ℤ × ℤ ↦
      if z.2 = z.1 then (0 : ℝ)
      else h ^ 2 * |f z.1 - f z.2| ^ p / |h * ((z.1 : ℝ) - z.2)| ^ (1 + p * θ)

/-- Unfolding lemma for `MemDiscreteWsp`. -/
theorem memDiscreteWsp_def (θ h p : ℝ) (f : ℤ → ℝ) :
    MemDiscreteWsp θ h p f ↔
      MemDiscreteLp h p f ∧
        Summable fun z : ℤ × ℤ ↦
          if z.2 = z.1 then (0 : ℝ)
          else h ^ 2 * |f z.1 - f z.2| ^ p / |h * ((z.1 : ℝ) - z.2)| ^ (1 + p * θ) := by
  rfl

/-- Full discrete fractional Sobolev norm `‖f‖_{W^{θ,p}_h} = ‖f‖_{ℓ^p_h} + [f]_{W^{θ,p}_h}`. -/
def discreteWspNorm (θ h p : ℝ) (f : ℤ → ℝ) : ℝ :=
  discreteLpNorm h p f + discreteWspSeminorm θ h p f

/-- Unfolding lemma for `discreteWspNorm`. -/
theorem discreteWspNorm_def (θ h p : ℝ) (f : ℤ → ℝ) :
    discreteWspNorm θ h p f = discreteLpNorm h p f + discreteWspSeminorm θ h p f := by
  rfl

theorem wspTerm_nonneg (θ h p : ℝ) (f : ℤ → ℝ) (i j : ℤ) :
    0 ≤ if j = i then (0 : ℝ)
      else h ^ 2 * |f i - f j| ^ p / |h * ((i : ℝ) - j)| ^ (1 + p * θ) := by
  split_ifs
  · exact le_rfl
  · positivity

@[simp, grind =]
theorem discreteWspSeminorm_zero_step (θ : ℝ) {p : ℝ} (hp : p ≠ 0) (f : ℤ → ℝ) :
    discreteWspSeminorm θ 0 p f = 0 := by
  simp [discreteWspSeminorm_def, Real.zero_rpow (inv_ne_zero hp)]

@[simp, grind =]
theorem discreteWspNorm_zero_step (θ : ℝ) {p : ℝ} (hp : p ≠ 0) (f : ℤ → ℝ) :
    discreteWspNorm θ 0 p f = 0 := by
  simp [discreteWspNorm_def, discreteWspSeminorm_zero_step θ hp f, discreteLpNorm_zero_step hp f]

@[simp, grind =]
theorem discreteWspSeminorm_zero_fun (θ h : ℝ) {p : ℝ} (hp : p ≠ 0) :
    discreteWspSeminorm θ h p 0 = 0 := by
  simp [discreteWspSeminorm_def, Real.zero_rpow hp, Real.zero_rpow (inv_ne_zero hp)]

@[simp, grind =]
theorem discreteWspNorm_zero_fun (θ h : ℝ) {p : ℝ} (hp : p ≠ 0) :
    discreteWspNorm θ h p 0 = 0 := by
  simp [discreteWspNorm_def, discreteLpNorm_zero_fun h hp, discreteWspSeminorm_zero_fun θ h hp]

@[simp]
theorem memDiscreteWsp_zero (θ h : ℝ) {p : ℝ} (hp : p ≠ 0) :
    MemDiscreteWsp θ h p 0 := by
  refine ⟨memDiscreteLp_zero h hp, ?_⟩
  simp [Real.zero_rpow hp]

@[simp, grind =]
theorem discreteWspSeminorm_neg (θ h p : ℝ) (f : ℤ → ℝ) :
    discreteWspSeminorm θ h p (-f) = discreteWspSeminorm θ h p f := by
  simp only [discreteWspSeminorm_def, Pi.neg_apply, neg_sub_neg, abs_sub_comm]

@[simp, grind =]
theorem discreteWspNorm_neg (θ h p : ℝ) (f : ℤ → ℝ) :
    discreteWspNorm θ h p (-f) = discreteWspNorm θ h p f := by
  simp [discreteWspNorm_def]

@[simp]
theorem memDiscreteWsp_neg (θ h p : ℝ) (f : ℤ → ℝ) :
    MemDiscreteWsp θ h p (-f) ↔ MemDiscreteWsp θ h p f := by
  rw [memDiscreteWsp_def, memDiscreteWsp_def, memDiscreteLp_neg]
  have heq :
      (fun z : ℤ × ℤ ↦
        if z.2 = z.1 then (0 : ℝ)
        else h ^ 2 * |(-f) z.1 - (-f) z.2| ^ p / |h * ((z.1 : ℝ) - z.2)| ^ (1 + p * θ)) =
      fun z : ℤ × ℤ ↦
        if z.2 = z.1 then (0 : ℝ)
        else h ^ 2 * |f z.1 - f z.2| ^ p / |h * ((z.1 : ℝ) - z.2)| ^ (1 + p * θ) := by
    ext z
    by_cases hz : z.2 = z.1
    · simp [hz]
    · simp only [hz, ↓reduceIte, Pi.neg_apply]
      rw [show -f z.1 - -f z.2 = -(f z.1 - f z.2) by ring, abs_neg]
  rw [heq]

theorem discreteWspSeminorm_nonneg (θ h p : ℝ) (f : ℤ → ℝ) :
    0 ≤ discreteWspSeminorm θ h p f := by
  rw [discreteWspSeminorm_def]
  exact Real.rpow_nonneg
    (tsum_nonneg fun i ↦ tsum_nonneg fun j ↦ wspTerm_nonneg θ h p f i j) (1 / p)

theorem discreteWspNorm_nonneg (θ : ℝ) {h : ℝ} (p : ℝ) (hh : 0 ≤ h) (f : ℤ → ℝ) :
    0 ≤ discreteWspNorm θ h p f := by
  rw [discreteWspNorm_def]
  exact add_nonneg (discreteLpNorm_nonneg hh p f) (discreteWspSeminorm_nonneg θ h p f)

theorem discreteWspSeminorm_rpow_eq {θ h p : ℝ} (hp : 0 < p) (f : ℤ → ℝ) :
    discreteWspSeminorm θ h p f ^ p =
      ∑' i : ℤ, ∑' j : ℤ,
        if j = i then (0 : ℝ)
        else h ^ 2 * |f i - f j| ^ p / |h * ((i : ℝ) - j)| ^ (1 + p * θ) := by
  rw [discreteWspSeminorm_def, ← Real.rpow_mul (tsum_nonneg fun i ↦ tsum_nonneg fun j ↦
    wspTerm_nonneg θ h p f i j), one_div_mul_cancel hp.ne', Real.rpow_one]

theorem discreteWspSeminorm_rpow_eq_tsum_prod {θ h p : ℝ} (hp : 0 < p) {f : ℤ → ℝ}
    (hf : MemDiscreteWsp θ h p f) :
    discreteWspSeminorm θ h p f ^ p =
      ∑' z : ℤ × ℤ,
        if z.2 = z.1 then (0 : ℝ)
        else h ^ 2 * |f z.1 - f z.2| ^ p / |h * ((z.1 : ℝ) - z.2)| ^ (1 + p * θ) := by
  rw [discreteWspSeminorm_rpow_eq hp f, (memDiscreteWsp_def θ h p f).mp hf |>.2.tsum_prod]

theorem memDiscreteWsp_smul {θ h p : ℝ} (c : ℝ) {f : ℤ → ℝ} (hf : MemDiscreteWsp θ h p f) :
    MemDiscreteWsp θ h p (c • f) := by
  obtain ⟨hlp, hsum⟩ := (memDiscreteWsp_def θ h p f).mp hf
  refine ⟨memDiscreteLp_smul c hlp, ?_⟩
  have hfun :
      (fun z : ℤ × ℤ ↦
        if z.2 = z.1 then (0 : ℝ)
        else h ^ 2 * |(c • f) z.1 - (c • f) z.2| ^ p / |h * ((z.1 : ℝ) - z.2)| ^ (1 + p * θ)) =
      fun z : ℤ × ℤ ↦
        |c| ^ p *
          (if z.2 = z.1 then (0 : ℝ)
          else h ^ 2 * |f z.1 - f z.2| ^ p / |h * ((z.1 : ℝ) - z.2)| ^ (1 + p * θ)) := by
    ext z
    split_ifs with hz
    · simp
    · simp only [Pi.smul_apply, smul_eq_mul, ← mul_sub, abs_mul,
        Real.mul_rpow (abs_nonneg c) (abs_nonneg _)]
      ring
  rw [hfun]
  exact hsum.mul_left (|c| ^ p)

theorem discreteWspSeminorm_smul {θ h p : ℝ} (hp : 0 < p) (c : ℝ) (f : ℤ → ℝ) :
    discreteWspSeminorm θ h p (c • f) = |c| * discreteWspSeminorm θ h p f := by
  rw [discreteWspSeminorm_def, discreteWspSeminorm_def]
  have hfun : ∀ i j : ℤ,
      (if j = i then (0 : ℝ)
      else h ^ 2 * |(c • f) i - (c • f) j| ^ p / |h * ((i : ℝ) - j)| ^ (1 + p * θ)) =
      |c| ^ p *
        (if j = i then (0 : ℝ)
        else h ^ 2 * |f i - f j| ^ p / |h * ((i : ℝ) - j)| ^ (1 + p * θ)) := by
    intro i j
    split_ifs
    · simp
    · simp only [Pi.smul_apply, smul_eq_mul, ← mul_sub, abs_mul,
        Real.mul_rpow (abs_nonneg c) (abs_nonneg _)]
      ring
  simp_rw [hfun, tsum_mul_left]
  rw [Real.mul_rpow (Real.rpow_nonneg (abs_nonneg c) p)
      (tsum_nonneg fun i ↦ tsum_nonneg fun j ↦ wspTerm_nonneg θ h p f i j),
    ← Real.rpow_mul (abs_nonneg c), mul_one_div_cancel hp.ne', Real.rpow_one]

theorem memDiscreteWsp_add {θ h p : ℝ} (hp : 1 ≤ p) {f g : ℤ → ℝ}
    (hf : MemDiscreteWsp θ h p f) (hg : MemDiscreteWsp θ h p g) :
    MemDiscreteWsp θ h p (f + g) := by
  obtain ⟨hflp, hfs⟩ := (memDiscreteWsp_def θ h p f).mp hf
  obtain ⟨hglp, hgs⟩ := (memDiscreteWsp_def θ h p g).mp hg
  refine ⟨memDiscreteLp_add hp hflp hglp, ?_⟩
  have hbound : ∀ z : ℤ × ℤ,
      (if z.2 = z.1 then (0 : ℝ)
      else h ^ 2 * |(f + g) z.1 - (f + g) z.2| ^ p / |h * ((z.1 : ℝ) - z.2)| ^ (1 + p * θ)) ≤
      (2 : ℝ) ^ (p - 1) *
        ((if z.2 = z.1 then (0 : ℝ)
        else h ^ 2 * |f z.1 - f z.2| ^ p / |h * ((z.1 : ℝ) - z.2)| ^ (1 + p * θ)) +
        (if z.2 = z.1 then (0 : ℝ)
        else h ^ 2 * |g z.1 - g z.2| ^ p / |h * ((z.1 : ℝ) - z.2)| ^ (1 + p * θ))) := by
    intro z
    split_ifs with hz
    · simp
    · have hsub : (f + g) z.1 - (f + g) z.2 = (f z.1 - f z.2) + (g z.1 - g z.2) := by
        simp [Pi.add_apply]; ring
      rw [hsub]
      have hpow := abs_add_rpow_le hp (f z.1 - f z.2) (g z.1 - g z.2)
      calc h ^ 2 * |(f z.1 - f z.2) + (g z.1 - g z.2)| ^ p / |h * ((z.1 : ℝ) - z.2)| ^ (1 + p * θ)
          ≤ h ^ 2 * ((2 : ℝ) ^ (p - 1) * (|f z.1 - f z.2| ^ p + |g z.1 - g z.2| ^ p)) /
              |h * ((z.1 : ℝ) - z.2)| ^ (1 + p * θ) := by gcongr
        _ = (2 : ℝ) ^ (p - 1) *
              (h ^ 2 * |f z.1 - f z.2| ^ p / |h * ((z.1 : ℝ) - z.2)| ^ (1 + p * θ) +
              h ^ 2 * |g z.1 - g z.2| ^ p / |h * ((z.1 : ℝ) - z.2)| ^ (1 + p * θ)) := by ring
  exact Summable.of_nonneg_of_le (fun z ↦ wspTerm_nonneg θ h p (f + g) z.1 z.2) hbound
    ((hfs.add hgs).mul_left ((2 : ℝ) ^ (p - 1)))

theorem memDiscreteWsp_sub {θ h p : ℝ} (hp : 1 ≤ p) {f g : ℤ → ℝ}
    (hf : MemDiscreteWsp θ h p f) (hg : MemDiscreteWsp θ h p g) :
    MemDiscreteWsp θ h p (f - g) := by
  rw [sub_eq_add_neg]
  exact memDiscreteWsp_add hp hf ((memDiscreteWsp_neg θ h p g).mpr hg)

theorem discreteWspSeminorm_triangle {θ h p : ℝ} (hp : 1 ≤ p) {f g : ℤ → ℝ}
    (hf : MemDiscreteWsp θ h p f) (hg : MemDiscreteWsp θ h p g) :
    discreteWspSeminorm θ h p (f + g) ≤
      discreteWspSeminorm θ h p f + discreteWspSeminorm θ h p g := by
  have hppos : 0 < p := zero_lt_one.trans_le hp
  have hfg : MemDiscreteWsp θ h p (f + g) := memDiscreteWsp_add hp hf hg
  set K : ℤ × ℤ → ℝ := fun z ↦
    if z.2 = z.1 then 0 else (h ^ 2 / |h * ((z.1 : ℝ) - z.2)| ^ (1 + p * θ)) ^ (1 / p)
  have hK_nn : ∀ z, 0 ≤ K z := fun z ↦ by
    dsimp [K]
    split_ifs
    · exact le_rfl
    · positivity
  have hK_pow : ∀ u : ℤ → ℝ, ∀ z : ℤ × ℤ,
      ENNReal.ofReal (|u z.1 - u z.2| * K z) ^ p =
        ENNReal.ofReal (if z.2 = z.1 then 0
          else h ^ 2 * |u z.1 - u z.2| ^ p / |h * ((z.1 : ℝ) - z.2)| ^ (1 + p * θ)) := by
    intro u z
    rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (abs_nonneg _) (hK_nn z)) hppos.le]
    congr 1
    dsimp [K]
    split_ifs with hz
    · simp [Real.zero_rpow hppos.ne']
    · rw [Real.mul_rpow (abs_nonneg _) (Real.rpow_nonneg (by positivity) _),
        ← Real.rpow_mul (by positivity), one_div_mul_cancel hppos.ne', Real.rpow_one]
      ring
  have h_ofReal : ∀ u : ℤ → ℝ, MemDiscreteWsp θ h p u →
      (∑' z : ℤ × ℤ, ENNReal.ofReal (|u z.1 - u z.2| * K z) ^ p) ^ (1 / p) =
        ENNReal.ofReal (discreteWspSeminorm θ h p u) := by
    intro u hu
    simp_rw [hK_pow u]
    have hsum := ((memDiscreteWsp_def θ h p u).mp hu).2
    have htsum_eq :
        (∑' z : ℤ × ℤ, ENNReal.ofReal (if z.2 = z.1 then 0
          else h ^ 2 * |u z.1 - u z.2| ^ p / |h * ((z.1 : ℝ) - z.2)| ^ (1 + p * θ))) =
        ENNReal.ofReal (discreteWspSeminorm θ h p u ^ p) := by
      rw [discreteWspSeminorm_rpow_eq_tsum_prod hppos hu]
      exact (ENNReal.ofReal_tsum_of_nonneg
        (fun (z : ℤ × ℤ) ↦ wspTerm_nonneg θ h p u z.1 z.2) hsum).symm
    rw [htsum_eq, ENNReal.ofReal_rpow_of_nonneg
        (Real.rpow_nonneg (discreteWspSeminorm_nonneg θ h p u) _) (one_div_nonneg.mpr hppos.le),
      ← Real.rpow_mul (discreteWspSeminorm_nonneg θ h p u), mul_one_div_cancel hppos.ne',
      Real.rpow_one]
  have h_enn := ENNReal.Lp_add_le_tsum
    (fun z : ℤ × ℤ ↦ ENNReal.ofReal (|f z.1 - f z.2| * K z))
    (fun z : ℤ × ℤ ↦ ENNReal.ofReal (|g z.1 - g z.2| * K z)) hp
  have hle_lhs : (∑' z : ℤ × ℤ, ENNReal.ofReal (|(f + g) z.1 - (f + g) z.2| * K z) ^ p) ^
        (1 / p) ≤
      (∑' z : ℤ × ℤ, (ENNReal.ofReal (|f z.1 - f z.2| * K z) +
        ENNReal.ofReal (|g z.1 - g z.2| * K z)) ^ p) ^ (1 / p) := by
    refine ENNReal.rpow_le_rpow (tsum_le_tsum fun (z : ℤ × ℤ) ↦ ?_) (one_div_nonneg.mpr hppos.le)
    refine ENNReal.rpow_le_rpow ?_ hppos.le
    rw [← ENNReal.ofReal_add (mul_nonneg (abs_nonneg _) (hK_nn z))
      (mul_nonneg (abs_nonneg _) (hK_nn z))]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← add_mul]
    refine mul_le_mul_of_nonneg_right ?_ (hK_nn z)
    have hsub : (f + g) z.1 - (f + g) z.2 = (f z.1 - f z.2) + (g z.1 - g z.2) := by
      simp [Pi.add_apply]; ring
    rw [hsub]
    exact abs_add_le _ _
  have hcomb := (hle_lhs.trans h_enn).trans_eq (by
    rw [h_ofReal f hf, h_ofReal g hg, ← ENNReal.ofReal_add
      (discreteWspSeminorm_nonneg θ h p f) (discreteWspSeminorm_nonneg θ h p g)])
  rw [h_ofReal (f + g) hfg] at hcomb
  exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg (discreteWspSeminorm_nonneg θ h p f)
    (discreteWspSeminorm_nonneg θ h p g))).mp hcomb

theorem memDiscreteWsp_of_finite_support {θ h p : ℝ} (hθ : 0 < θ) (hh : 0 < h) (hp : 0 < p)
    {f : ℤ → ℝ} (M : ℕ) (hf : ∀ i : ℤ, (M : ℤ) < |i| → f i = 0) :
    MemDiscreteWsp θ h p f := by
  refine ⟨memDiscreteLp_of_finite_support h hp.ne' M hf, ?_⟩
  set K : ℝ := ∑ i ∈ Finset.Icc (-(M : ℤ)) M, |f i|
  have hK : ∀ i : ℤ, |f i| ≤ K := fun i ↦ by
    by_cases hi : i ∈ Finset.Icc (-(M : ℤ)) M
    · exact Finset.single_le_sum (fun j _ ↦ abs_nonneg (f j)) hi
    · have hgt : (M : ℤ) < |i| := by
        simp only [Finset.mem_Icc, not_and, not_le] at hi
        by_cases hi0 : 0 ≤ i
        · rw [abs_of_nonneg hi0]; exact hi (by omega)
        · rw [abs_of_neg (not_le.mp hi0)]; omega
      rw [hf i hgt, abs_zero]
      exact Finset.sum_nonneg fun j _ ↦ abs_nonneg (f j)
  have hα : 1 < 1 + p * θ := by linarith [mul_pos hp hθ]
  have hrow : ∀ i : ℤ, Summable fun j : ℤ ↦
      if j = i then (0 : ℝ)
      else h ^ 2 * |f i - f j| ^ p / |h * ((i : ℝ) - j)| ^ (1 + p * θ) := by
    intro i
    have hk : Summable fun j : ℤ ↦
        (h * (2 * K) ^ p) *
          (if i - j = 0 then (0 : ℝ) else h / |h * ((i - j : ℤ) : ℝ)| ^ (1 + p * θ)) := by
      have hinj : Function.Injective (fun j : ℤ ↦ i - j) := fun _ _ hab ↦ sub_right_inj.mp hab
      exact ((summable_int_kernel hh hα).comp_injective hinj).mul_left (h * (2 * K) ^ p)
    refine Summable.of_nonneg_of_le (fun j ↦ wspTerm_nonneg θ h p f i j) (fun j ↦ ?_) hk
    by_cases hji : j = i
    · subst hji; simp [sub_self]
    · have hsub0 : i - j ≠ 0 := sub_ne_zero.mpr (Ne.symm hji)
      simp only [hji, ↓reduceIte, hsub0, Int.cast_sub]
      have hdiff : |f i - f j| ≤ 2 * K := by
        calc |f i - f j| ≤ |f i| + |f j| := abs_sub (f i) (f j)
          _ ≤ K + K := add_le_add (hK i) (hK j)
          _ = 2 * K := by ring
      have hpow : |f i - f j| ^ p ≤ (2 * K) ^ p := Real.rpow_le_rpow (abs_nonneg _) hdiff hp.le
      calc h ^ 2 * |f i - f j| ^ p / |h * ((i : ℝ) - j)| ^ (1 + p * θ)
          ≤ h ^ 2 * (2 * K) ^ p / |h * ((i : ℝ) - j)| ^ (1 + p * θ) := by gcongr
        _ = h * (2 * K) ^ p * (h / |h * ((i : ℝ) - j)| ^ (1 + p * θ)) := by ring
  let g₁ : ℤ × ℤ → ℝ := fun z ↦
    if |z.1| ≤ (M : ℤ) then
      (if z.2 = z.1 then 0
      else h ^ 2 * |f z.1 - f z.2| ^ p / |h * ((z.1 : ℝ) - z.2)| ^ (1 + p * θ))
    else 0
  let g₂ : ℤ × ℤ → ℝ := fun z ↦
    if (M : ℤ) < |z.1| then
      (if z.2 = z.1 then 0
      else h ^ 2 * |f z.1 - f z.2| ^ p / |h * ((z.1 : ℝ) - z.2)| ^ (1 + p * θ))
    else 0
  have hg₁ : Summable g₁ := by
    refine summable_prod_of_finite_first M (fun i j hi ↦ by simp [g₁, not_le.mpr hi]) fun i ↦ ?_
    by_cases hi : |i| ≤ (M : ℤ)
    · simpa [g₁, hi] using hrow i
    · simp [g₁, hi]
  have hg₂ : Summable g₂ := by
    have heq : g₂ = (fun z : ℤ × ℤ ↦ g₂ (z.2, z.1)) ∘ Prod.swap := by ext z; simp
    rw [heq]
    refine (Equiv.prodComm ℤ ℤ).summable_iff.mpr ?_
    refine summable_prod_of_finite_first M ?_ ?_
    · intro j i hj
      simp only [g₂]
      split_ifs with hi hji
      · rfl
      · have hzero : f i = 0 ∧ f j = 0 := ⟨hf i hi, hf j hj⟩
        simp [hzero.1, hzero.2, Real.zero_rpow hp.ne']
      · rfl
    · intro j
      have hsub_row : Summable fun i : ℤ ↦
          if i = j then (0 : ℝ)
          else h ^ 2 * |f i - f j| ^ p / |h * ((i : ℝ) - j)| ^ (1 + p * θ) := by
        refine (hrow j).congr fun i ↦ ?_
        by_cases hij : i = j
        · subst hij; simp
        · simp [hij, abs_sub_comm (f i), abs_sub_comm (i : ℝ)]
      refine Summable.of_nonneg_of_le (fun i ↦ ?_) (fun i ↦ ?_) hsub_row
      · dsimp [g₂]; split_ifs <;> positivity
      · dsimp [g₂]
        by_cases hi : (M : ℤ) < |i|
        · by_cases hij : i = j
          · simp [hij]
          · simp [hi, hij, Ne.symm hij]
        · by_cases hij : i = j
          · simp [hij]
          · simp only [hi, hij, ↓reduceIte]
            positivity
  refine (hg₁.add hg₂).congr fun z ↦ ?_
  dsimp [g₁, g₂]
  by_cases hz : |z.1| ≤ (M : ℤ)
  · simp [hz, not_lt.mpr hz]
  · simp [hz, not_le.mp hz]

private lemma summable_tail_kernel_and_tsum_le {h p θ₀ : ℝ}
    (hh : 0 < h) (hp : 0 < p) (hθ₀ : 0 < θ₀) :
    Summable (fun k : ℤ ↦
        if 1 < |h * (k : ℝ)| then h / |h * (k : ℝ)| ^ (1 + p * θ₀) else 0) ∧
      (∑' k : ℤ, if 1 < |h * (k : ℝ)| then h / |h * (k : ℝ)| ^ (1 + p * θ₀) else 0) ≤
        2 * (1 + 1 / (p * θ₀)) := by
  let φ : ℤ → ℝ := fun k ↦
    if 1 < |h * (k : ℝ)| then h / |h * (k : ℝ)| ^ (1 + p * θ₀) else 0
  have hφ_nn : ∀ k : ℤ, 0 ≤ φ k := fun k ↦ by
    dsimp [φ]
    split_ifs
    · positivity
    · exact le_rfl
  have hφ_sym : ∀ k : ℤ, φ (-k) = φ k := fun k ↦ by
    dsimp [φ]; simp [abs_neg]
  have hφ0 : φ 0 = 0 := by dsimp [φ]; simp
  have hα : 1 < 1 + p * θ₀ := by linarith [mul_pos hp hθ₀]
  have hφ_sum : Summable φ := by
    refine Summable.of_nonneg_of_le hφ_nn (fun k ↦ ?_) (summable_int_kernel hh hα)
    dsimp [φ]
    split_ifs with h1 hk0
    · exfalso; subst hk0; simp at h1; linarith
    · exact le_rfl
    · exact le_rfl
    · positivity
  have hnat_sum : Summable fun n : ℕ ↦ φ (n : ℤ) :=
    hφ_sum.comp_injective Int.ofNat_injective
  have hneg_sum : HasSum (fun n : ℕ ↦ φ (-(n : ℤ))) (∑' n : ℕ, φ (n : ℤ)) := by
    simpa [hφ_sym] using hnat_sum.hasSum
  have hhas_int : HasSum φ (∑' n : ℕ, φ (n : ℤ) + ∑' n : ℕ, φ (n : ℤ) - φ 0) :=
    HasSum.of_nat_of_neg hnat_sum.hasSum hneg_sum
  have htsum_eq : ∑' k : ℤ, φ k = 2 * ∑' n : ℕ, φ (n : ℤ) := by
    rw [hhas_int.tsum_eq, hφ0, sub_zero, two_mul]
  set k₀ : ℕ := ⌊1 / h⌋₊
  have hk₀_le : h * (k₀ : ℝ) ≤ 1 := by
    have h1 : (k₀ : ℝ) ≤ 1 / h := Nat.floor_le (div_nonneg zero_le_one hh.le)
    rw [le_div_iff₀' hh] at h1
    exact h1
  have hk₀_lt : 1 < h * ((k₀ + 1 : ℕ) : ℝ) := by
    have h1 : 1 / h < (k₀ : ℝ) + 1 := Nat.lt_floor_add_one (1 / h)
    rw [div_lt_iff₀' hh] at h1
    exact_mod_cast h1
  have hsplit := hnat_sum.sum_add_tsum_nat_add (k₀ + 1)
  have hhead0 : ∑ n ∈ Finset.range (k₀ + 1), φ (n : ℤ) = 0 := by
    refine Finset.sum_eq_zero fun n hn ↦ ?_
    have hn_le : (n : ℝ) ≤ (k₀ : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
    have hle1 : |h * (n : ℝ)| ≤ 1 := by
      rw [abs_of_nonneg (mul_nonneg hh.le (Nat.cast_nonneg n))]
      exact (mul_le_mul_of_nonneg_left hn_le hh.le).trans hk₀_le
    dsimp [φ]
    split_ifs with hgt
    · exact absurd hgt (not_lt.mpr hle1)
    · rfl
  have hshift : Summable fun m : ℕ ↦ φ ((m + (k₀ + 1) : ℕ) : ℤ) :=
    (summable_nat_add_iff (k₀ + 1)).mpr hnat_sum
  have hsplit2 := hshift.tsum_eq_zero_add
  have hm0 : φ ((0 + (k₀ + 1) : ℕ) : ℤ) ≤ 1 := by
    dsimp [φ]
    split_ifs with hgt
    · set u : ℝ := h * ((k₀ + 1 : ℕ) : ℝ)
      have hpos : 0 < u := zero_lt_one.trans hk₀_lt
      have hu1 : 1 ≤ u := hk₀_lt.le
      have hk1 : (1 : ℝ) ≤ ((k₀ + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k₀
      have hle_u : h ≤ u := le_mul_of_one_le_right hh.le hk1
      have hden_pos : 0 < u ^ (1 + p * θ₀) := Real.rpow_pos_of_pos hpos _
      have hnum_le : h ≤ u ^ (1 + p * θ₀) := hle_u.trans (by
        calc u = u ^ (1 : ℝ) := (Real.rpow_one u).symm
          _ ≤ u ^ (1 + p * θ₀) := Real.rpow_le_rpow_of_exponent_le hu1
              (by linarith [mul_pos hp hθ₀]))
      have habs : |h * ((0 + (k₀ + 1) : ℕ) : ℝ)| = u := by
        dsimp [u]; push_cast; rw [zero_add]
        exact abs_of_pos (mul_pos hh (by positivity))
      push_cast at habs ⊢
      rw [habs]
      exact div_le_one_of_le₀ hnum_le hden_pos.le
    · exact zero_le_one
  let ψ : ℝ → ℝ := fun x ↦ (x + 1) ^ (-(1 + p * θ₀))
  have hψ_anti : AntitoneOn ψ (Set.Ici 0) := by
    intro x hx y _ hxy
    have hx1 : 0 < x + 1 := by linarith [Set.mem_Ici.mp hx]
    exact Real.rpow_le_rpow_of_nonpos hx1 (by linarith) (by linarith [mul_pos hp hθ₀])
  have hψ_nn : ∀ x ∈ Set.Ioi (0 : ℝ), 0 ≤ ψ x := fun x hx ↦
    Real.rpow_nonneg (by linarith [Set.mem_Ioi.mp hx]) _
  have hψ_int : IntegrableOn ψ (Set.Ioi 0) :=
    integrableOn_add_rpow_Ioi_of_lt (by linarith [mul_pos hp hθ₀]) (by norm_num : -(1 : ℝ) < 0)
  have hψ_darb := (hψ_anti.mul_tsum_le_integral_le_mul_tsum hψ_int hψ_nn hh).1
  have hψ_val : ∫ x in Set.Ioi (0 : ℝ), ψ x = 1 / (p * θ₀) := by
    simpa [ψ] using integral_Ioi_add_rpow_of_lt (a := -(1 + p * θ₀)) (c := 1)
      (by linarith [mul_pos hp hθ₀]) zero_lt_one
  have hψ_sum : Summable fun m : ℕ ↦ h * ψ (h * (m + 1 : ℝ)) :=
    ((hψ_anti.summable_mul_natCast hψ_int hψ_nn hh).comp_injective
      (fun _ _ hab ↦ Nat.succ.inj hab) |>.congr
      (fun m ↦ by simp [Nat.cast_add, Nat.cast_one])).mul_left h
  have htail_le : ∑' m : ℕ, φ ((m + 1 + (k₀ + 1) : ℕ) : ℤ) ≤ 1 / (p * θ₀) := by
    have hshift2 : Summable fun m : ℕ ↦ φ ((m + 1 + (k₀ + 1) : ℕ) : ℤ) :=
      (summable_nat_add_iff 1).mpr hshift |>.congr fun m ↦ by ring_nf
    have hpt : ∀ m : ℕ, φ ((m + 1 + (k₀ + 1) : ℕ) : ℤ) ≤ h * ψ (h * ((m : ℝ) + 1)) := by
      intro m
      have harg_gt : 1 + h * ((m : ℝ) + 1) < h * ((m + 1 + (k₀ + 1) : ℕ) : ℝ) := by
        push_cast at hk₀_lt ⊢
        nlinarith [hk₀_lt]
      have harg_pos : 0 < h * ((m + 1 + (k₀ + 1) : ℕ) : ℝ) := by positivity
      have habs : |h * (((m + 1 + (k₀ + 1) : ℕ) : ℤ) : ℝ)| =
          h * ((m + 1 + (k₀ + 1) : ℕ) : ℝ) := by
        push_cast
        exact abs_of_pos (by push_cast at harg_pos; exact harg_pos)
      dsimp [φ, ψ]
      split_ifs with hgt
      · push_cast at habs harg_gt harg_pos ⊢
        rw [habs, div_eq_mul_inv, ← Real.rpow_neg harg_pos.le]
        refine mul_le_mul_of_nonneg_left ?_ hh.le
        exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith)
          (by linarith [mul_pos hp hθ₀])
      · positivity
    calc ∑' m : ℕ, φ ((m + 1 + (k₀ + 1) : ℕ) : ℤ)
        ≤ ∑' m : ℕ, h * ψ (h * ((m : ℝ) + 1)) := hshift2.tsum_le_tsum hpt hψ_sum
      _ = h * ∑' m : ℕ, ψ (h * ((m : ℝ) + 1)) := tsum_mul_left
      _ ≤ ∫ x in Set.Ioi (0 : ℝ), ψ x := hψ_darb
      _ = 1 / (p * θ₀) := hψ_val
  refine ⟨hφ_sum, ?_⟩
  rw [htsum_eq, ← hsplit, hhead0, zero_add, hsplit2]
  linarith [add_le_add hm0 htail_le]

theorem memDiscreteWsp_of_le_and_seminorm_le {θ₀ θ h p : ℝ}
    (hθ₀ : 0 < θ₀) (hθ : θ₀ ≤ θ) (hh : 0 < h) (hp : 1 ≤ p) {f : ℤ → ℝ}
    (hf : MemDiscreteWsp θ h p f) :
    MemDiscreteWsp θ₀ h p f ∧
      discreteWspSeminorm θ₀ h p f ≤
        (1 + 2 ^ (p + 1) * (1 + 1 / (p * θ₀))) ^ (1 / p) * discreteWspNorm θ h p f := by
  have hppos : 0 < p := zero_lt_one.trans_le hp
  obtain ⟨hlp, hsum⟩ := (memDiscreteWsp_def θ h p f).mp hf
  obtain ⟨htail_sum, htail_le⟩ := summable_tail_kernel_and_tsum_le hh hppos hθ₀
  let tailK : ℤ → ℝ := fun k ↦
    if 1 < |h * (k : ℝ)| then h / |h * (k : ℝ)| ^ (1 + p * θ₀) else 0
  have htailK_nn : ∀ k, 0 ≤ tailK k := fun k ↦ by
    dsimp [tailK]
    split_ifs
    · positivity
    · exact le_rfl
  let prodA : ℤ × ℤ → ℝ := fun z ↦ (h * |f z.1| ^ p) * tailK (z.1 - z.2)
  let prodB : ℤ × ℤ → ℝ := fun z ↦ (h * |f z.2| ^ p) * tailK (z.1 - z.2)
  have hbase_nn : ∀ i : ℤ, 0 ≤ h * |f i| ^ p := fun i ↦
    mul_nonneg hh.le (Real.rpow_nonneg (abs_nonneg _) p)
  have hprod_mul := summable_prod_mul_of_nonneg hbase_nn htailK_nn
    ((memDiscreteLp_def h p f).mp hlp) htail_sum
  let eA : ℤ × ℤ ≃ ℤ × ℤ :=
    { toFun := fun z ↦ (z.1, z.1 - z.2)
      invFun := fun z ↦ (z.1, z.1 - z.2)
      left_inv := fun ⟨a, b⟩ ↦ Prod.ext rfl (by ring)
      right_inv := fun ⟨a, b⟩ ↦ Prod.ext rfl (by ring) }
  let eB : ℤ × ℤ ≃ ℤ × ℤ :=
    { toFun := fun z ↦ (z.2, z.1 - z.2)
      invFun := fun z ↦ (z.1 + z.2, z.1)
      left_inv := fun ⟨a, b⟩ ↦ Prod.ext (by ring) rfl
      right_inv := fun ⟨a, b⟩ ↦ Prod.ext rfl (by ring) }
  have hsumA : Summable prodA := by
    have heq : prodA = (fun w : ℤ × ℤ ↦ (h * |f w.1| ^ p) * tailK w.2) ∘ eA := rfl
    rw [heq]
    exact (eA.summable_iff).mpr hprod_mul.1
  have hsumB : Summable prodB := by
    have heq : prodB = (fun w : ℤ × ℤ ↦ (h * |f w.1| ^ p) * tailK w.2) ∘ eB := rfl
    rw [heq]
    exact (eB.summable_iff).mpr hprod_mul.1
  have htsumA : ∑' z : ℤ × ℤ, prodA z ≤ discreteLpSum h p f * (2 * (1 + 1 / (p * θ₀))) := by
    have heq : ∑' z : ℤ × ℤ, prodA z = ∑' w : ℤ × ℤ, (h * |f w.1| ^ p) * tailK w.2 :=
      eA.tsum_eq fun w ↦ (h * |f w.1| ^ p) * tailK w.2
    rw [heq]
    refine hprod_mul.2.trans ?_
    rw [tsum_mul_left, ← discreteLpSum_def]
    exact mul_le_mul_of_nonneg_left htail_le (discreteLpSum_nonneg hh.le p f)
  have htsumB : ∑' z : ℤ × ℤ, prodB z ≤ discreteLpSum h p f * (2 * (1 + 1 / (p * θ₀))) := by
    have heq : ∑' z : ℤ × ℤ, prodB z = ∑' w : ℤ × ℤ, (h * |f w.1| ^ p) * tailK w.2 :=
      eB.tsum_eq fun w ↦ (h * |f w.1| ^ p) * tailK w.2
    rw [heq]
    refine hprod_mul.2.trans ?_
    rw [tsum_mul_left, ← discreteLpSum_def]
    exact mul_le_mul_of_nonneg_left htail_le (discreteLpSum_nonneg hh.le p f)
  have hpt : ∀ z : ℤ × ℤ,
      (if z.2 = z.1 then (0 : ℝ)
      else h ^ 2 * |f z.1 - f z.2| ^ p / |h * ((z.1 : ℝ) - z.2)| ^ (1 + p * θ₀)) ≤
      (if z.2 = z.1 then (0 : ℝ)
      else h ^ 2 * |f z.1 - f z.2| ^ p / |h * ((z.1 : ℝ) - z.2)| ^ (1 + p * θ)) +
        (2 : ℝ) ^ (p - 1) * (prodA z + prodB z) := by
    intro z
    by_cases hz : z.2 = z.1
    · simp only [hz, ↓reduceIte, zero_add]
      exact mul_nonneg (Real.rpow_nonneg zero_le_two _)
        (add_nonneg (mul_nonneg (hbase_nn z.1) (htailK_nn _))
          (mul_nonneg (hbase_nn z.2) (htailK_nn _)))
    · simp only [hz, ↓reduceIte]
      set d : ℝ := |h * ((z.1 : ℝ) - z.2)|
      have hdpos : 0 < d := abs_pos.mpr (mul_ne_zero hh.ne' (sub_ne_zero.mpr (by
        exact_mod_cast Ne.symm hz)))
      by_cases hd1 : d ≤ 1
      · have hexp : 1 + p * θ₀ ≤ 1 + p * θ := by linarith [mul_le_mul_of_nonneg_left hθ hppos.le]
        have hden_le : d ^ (1 + p * θ) ≤ d ^ (1 + p * θ₀) :=
          Real.rpow_le_rpow_of_exponent_ge hdpos hd1 hexp
        have h1 : h ^ 2 * |f z.1 - f z.2| ^ p / d ^ (1 + p * θ₀) ≤
            h ^ 2 * |f z.1 - f z.2| ^ p / d ^ (1 + p * θ) :=
          div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hdpos _) hden_le
        have h2 : 0 ≤ (2 : ℝ) ^ (p - 1) * (prodA z + prodB z) :=
          mul_nonneg (Real.rpow_nonneg zero_le_two _)
            (add_nonneg (mul_nonneg (hbase_nn z.1) (htailK_nn _))
              (mul_nonneg (hbase_nn z.2) (htailK_nn _)))
        linarith
      · have hdgt : 1 < d := not_le.mp hd1
        have hdiff := abs_sub_rpow_le hp (f z.1) (f z.2)
        have htail_eq : tailK (z.1 - z.2) = h / d ^ (1 + p * θ₀) := by
          dsimp [tailK]
          split_ifs with h1
          · simp [d, Int.cast_sub]
          · exact absurd hdgt (by simpa [d, Int.cast_sub] using h1)
        have h1 : h ^ 2 * |f z.1 - f z.2| ^ p / d ^ (1 + p * θ₀) ≤
            (2 : ℝ) ^ (p - 1) * (prodA z + prodB z) := by
          dsimp [prodA, prodB]
          rw [htail_eq]
          calc h ^ 2 * |f z.1 - f z.2| ^ p / d ^ (1 + p * θ₀)
              ≤ h ^ 2 * ((2 : ℝ) ^ (p - 1) * (|f z.1| ^ p + |f z.2| ^ p)) /
                  d ^ (1 + p * θ₀) := by gcongr
            _ = (2 : ℝ) ^ (p - 1) *
                  (h * |f z.1| ^ p * (h / d ^ (1 + p * θ₀)) +
                   h * |f z.2| ^ p * (h / d ^ (1 + p * θ₀))) := by ring
        have h2 : 0 ≤ h ^ 2 * |f z.1 - f z.2| ^ p / d ^ (1 + p * θ) := by positivity
        linarith
  have hsum_maj : Summable fun z : ℤ × ℤ ↦
      (if z.2 = z.1 then (0 : ℝ)
      else h ^ 2 * |f z.1 - f z.2| ^ p / |h * ((z.1 : ℝ) - z.2)| ^ (1 + p * θ)) +
        (2 : ℝ) ^ (p - 1) * (prodA z + prodB z) :=
    hsum.add ((hsumA.add hsumB).mul_left _)
  have hsum0 : Summable fun z : ℤ × ℤ ↦
      if z.2 = z.1 then (0 : ℝ)
      else h ^ 2 * |f z.1 - f z.2| ^ p / |h * ((z.1 : ℝ) - z.2)| ^ (1 + p * θ₀) :=
    Summable.of_nonneg_of_le (fun z ↦ wspTerm_nonneg θ₀ h p f z.1 z.2) hpt hsum_maj
  have hmem0 : MemDiscreteWsp θ₀ h p f := ⟨hlp, hsum0⟩
  refine ⟨hmem0, ?_⟩
  have htsum_le := hsum0.tsum_le_tsum hpt hsum_maj
  rw [hsum.tsum_add ((hsumA.add hsumB).mul_left _), tsum_mul_left, hsumA.tsum_add hsumB,
    ← discreteWspSeminorm_rpow_eq_tsum_prod hppos hmem0,
    ← discreteWspSeminorm_rpow_eq_tsum_prod hppos hf] at htsum_le
  have h2p : (2 : ℝ) ^ (p - 1) * (2 * (2 * (1 + 1 / (p * θ₀)))) =
      2 ^ (p + 1) * (1 + 1 / (p * θ₀)) := by
    rw [Real.rpow_sub two_pos, Real.rpow_one, Real.rpow_add two_pos, Real.rpow_one]
    ring
  have hnorm_nn : 0 ≤ discreteWspNorm θ h p f := discreteWspNorm_nonneg θ p hh.le f
  have hsemi_le : discreteWspSeminorm θ h p f ≤ discreteWspNorm θ h p f := by
    rw [discreteWspNorm_def]
    exact le_add_of_nonneg_left (discreteLpNorm_nonneg hh.le p f)
  have hlp_le : discreteLpNorm h p f ≤ discreteWspNorm θ h p f := by
    rw [discreteWspNorm_def]
    exact le_add_of_nonneg_right (discreteWspSeminorm_nonneg θ h p f)
  have hcomb : discreteWspSeminorm θ₀ h p f ^ p ≤
      (1 + 2 ^ (p + 1) * (1 + 1 / (p * θ₀))) * discreteWspNorm θ h p f ^ p := by
    calc discreteWspSeminorm θ₀ h p f ^ p
        ≤ discreteWspSeminorm θ h p f ^ p +
            (2 : ℝ) ^ (p - 1) * (discreteLpSum h p f * (2 * (1 + 1 / (p * θ₀))) +
              discreteLpSum h p f * (2 * (1 + 1 / (p * θ₀)))) :=
          htsum_le.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
            (add_le_add htsumA htsumB) (Real.rpow_nonneg zero_le_two _)))
      _ = discreteWspSeminorm θ h p f ^ p +
            2 ^ (p + 1) * (1 + 1 / (p * θ₀)) * discreteLpNorm h p f ^ p := by
          rw [← discreteLpNorm_rpow_eq hh.le hppos f, ← h2p]
          ring
      _ ≤ discreteWspNorm θ h p f ^ p +
            2 ^ (p + 1) * (1 + 1 / (p * θ₀)) * discreteWspNorm θ h p f ^ p :=
          add_le_add
            (Real.rpow_le_rpow (discreteWspSeminorm_nonneg θ h p f) hsemi_le hppos.le)
            (mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (discreteLpNorm_nonneg hh.le p f) hlp_le hppos.le)
              (by positivity))
      _ = (1 + 2 ^ (p + 1) * (1 + 1 / (p * θ₀))) * discreteWspNorm θ h p f ^ p := by ring
  have hrpow := Real.rpow_le_rpow
    (Real.rpow_nonneg (discreteWspSeminorm_nonneg θ₀ h p f) p) hcomb (one_div_nonneg.mpr hppos.le)
  rw [← Real.rpow_mul (discreteWspSeminorm_nonneg θ₀ h p f), mul_one_div_cancel hppos.ne',
    Real.rpow_one, Real.mul_rpow (by positivity) (Real.rpow_nonneg hnorm_nn p),
    ← Real.rpow_mul hnorm_nn, mul_one_div_cancel hppos.ne', Real.rpow_one] at hrpow
  exact hrpow

theorem memDiscreteWsp_of_le {θ₀ θ h p : ℝ} (hθ₀ : 0 < θ₀) (hθ : θ₀ ≤ θ) (hh : 0 < h)
    (hp : 1 ≤ p) {f : ℤ → ℝ} (hf : MemDiscreteWsp θ h p f) :
    MemDiscreteWsp θ₀ h p f :=
  (memDiscreteWsp_of_le_and_seminorm_le hθ₀ hθ hh hp hf).1

theorem discreteWsp_embed_smaller_exponent {θ₀ θ p : ℝ}
    (hθ₀ : 0 < θ₀) (hθ : θ₀ ≤ θ) (hp : 1 ≤ p) :
    ∃ C > 0, ∀ {h : ℝ}, 0 < h → ∀ {f : ℤ → ℝ}, MemDiscreteWsp θ h p f →
      discreteWspSeminorm θ₀ h p f ≤ C * discreteWspNorm θ h p f := by
  refine ⟨(1 + 2 ^ (p + 1) * (1 + 1 / (p * θ₀))) ^ (1 / p), by positivity, ?_⟩
  intro h hh f hf
  exact (memDiscreteWsp_of_le_and_seminorm_le hθ₀ hθ hh hp hf).2

end PaperLib.DiscreteSobolev

