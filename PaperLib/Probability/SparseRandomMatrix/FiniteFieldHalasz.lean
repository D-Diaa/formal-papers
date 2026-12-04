/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.SparseRandomMatrix.LazyWalk
public import PaperLib.Probability.SparseRandomMatrix.RademacherSignedSum

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Combinatorics.Additive.CauchyDavenport
import Mathlib.Probability.Independence.Integration

/-!
# Finite-Field Torus Level Sets and Sparse Halász Inequalities

Quantitative torus level-set bounds and discrete Fourier anti-concentration inequalities over
prime fields `ZMod p` for sums of independent $\mu$-lazy discrete random variables, proved under
standard Lean axioms:

1. **Finite-field torus level sets (`torusLevelSet`)**: level sets of the squared torus energy
   $\sum_{j=1}^n \|r a_j / p\|_{\mathbb{T}}^2$ in `ZMod p`, strict sub-full cardinality bounds
   `card_torusLevelSet_lt_prime` and `card_torusLevelSet_two_mul_lt_prime` for odd primes
   `p ≠ 2`, Cauchy–Davenport contraction `card_torusLevelSet_le_of_lt_prime` and
   `card_torusLevelSet_le_of_le_two_mul`, and discrete Fourier bounds
   `card_torusLevelSet_le_fourier`, `card_torusLevelSet_two_mul_le`, and
   `card_torusLevelSet_le`.
2. **Finite-field $\mu$-lazy Halász inequalities (`maxAtomProbZMod_lazyRV_le`)**: quantitative
   point-mass bounds for linear combinations $\sum_{j=1}^n \mathrm{round}(\xi_j) a_j = q$ in
   `ZMod p` of mutually independent $\mu$-lazy random variables ($\mu \in (0, 1/2]$) in terms of
   the raw Rademacher signed zero-sum count `rademacherSignedSumCount`
   (`maxAtomProbZMod_lazyRV_le_of_lt_prime`, `maxAtomProbZMod_lazyRV_le`), together with the
   parameterized $\beta$-spread corollary `maxAtomProbZMod_lazyRV_le_spread`.

## Main definitions

* `PaperLib.ProbabilityTheory.torusLevelSet`: finite-field torus level set in `ZMod p`.

## Main results

* `PaperLib.ProbabilityTheory.torusLevelSet_def`,
  `PaperLib.ProbabilityTheory.mem_torusLevelSet_iff`,
  `PaperLib.ProbabilityTheory.zero_mem_torusLevelSet`,
  `PaperLib.ProbabilityTheory.torusLevelSet_mono`.
* `PaperLib.ProbabilityTheory.card_torusLevelSet_lt_prime`,
  `PaperLib.ProbabilityTheory.card_torusLevelSet_two_mul_lt_prime`,
  `PaperLib.ProbabilityTheory.card_torusLevelSet_le_of_lt_prime`,
  `PaperLib.ProbabilityTheory.card_torusLevelSet_le_of_le_two_mul`,
  `PaperLib.ProbabilityTheory.card_torusLevelSet_le_fourier`,
  `PaperLib.ProbabilityTheory.card_torusLevelSet_two_mul_le`,
  `PaperLib.ProbabilityTheory.card_torusLevelSet_le`.
* `PaperLib.ProbabilityTheory.maxAtomProbZMod_lazyRV_le_of_lt_prime`,
  `PaperLib.ProbabilityTheory.maxAtomProbZMod_lazyRV_le`,
  `PaperLib.ProbabilityTheory.maxAtomProbZMod_lazyRV_le_spread`.

## References

* G. Halász, *Estimates for the concentration function of combinatorial number theory and
  probability*, Period. Math. Hungar. (1977).
* M. Rudelson and R. Vershynin, *The Littlewood–Offord problem and invertibility of random
  matrices*, Adv. Math. (2008).
-/

public section
noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Pointwise ProbabilityTheory Topology

namespace PaperLib.ProbabilityTheory

/-! ### 1. Finite-field torus level sets and Cauchy–Davenport / Fourier bounds -/

section TorusLevelSets

/-- The finite-field torus level set in `ZMod p` at threshold `t`: all `r : ZMod p` whose
squared torus energy `∑ j, torusDist (((r * a j).val : ℝ) / p) ^ 2` is at most `t`. -/
def torusLevelSet (p n : ℕ) [NeZero p] (a : Fin n → ZMod p) (t : ℝ) : Finset (ZMod p) :=
  Finset.univ.filter fun r : ZMod p ↦
    ∑ j : Fin n, torusDist (((r * a j).val : ℝ) / (p : ℝ)) ^ 2 ≤ t

/-- Definitional expansion of `PaperLib.ProbabilityTheory.torusLevelSet`. -/
theorem torusLevelSet_def (p n : ℕ) [NeZero p] (a : Fin n → ZMod p) (t : ℝ) :
    torusLevelSet p n a t =
      Finset.univ.filter fun r : ZMod p ↦
        ∑ j : Fin n, torusDist (((r * a j).val : ℝ) / (p : ℝ)) ^ 2 ≤ t := by rfl

/-- Membership characterization for `PaperLib.ProbabilityTheory.torusLevelSet`. -/
@[simp, grind =]
theorem mem_torusLevelSet_iff {p n : ℕ} [NeZero p] {a : Fin n → ZMod p} {t : ℝ} {r : ZMod p} :
    r ∈ torusLevelSet p n a t ↔
      ∑ j : Fin n, torusDist (((r * a j).val : ℝ) / (p : ℝ)) ^ 2 ≤ t := by
  simp [torusLevelSet]

/-- When `0 ≤ t`, `0` always belongs to `torusLevelSet p n a t`. -/
theorem zero_mem_torusLevelSet {p n : ℕ} [NeZero p] {a : Fin n → ZMod p} {t : ℝ} (ht : 0 ≤ t) :
    (0 : ZMod p) ∈ torusLevelSet p n a t := by
  simpa [mem_torusLevelSet_iff] using ht

/-- Monotonicity of `torusLevelSet` in the energy threshold `t`. -/
theorem torusLevelSet_mono {p n : ℕ} [NeZero p] (a : Fin n → ZMod p) {s t : ℝ} (hst : s ≤ t) :
    torusLevelSet p n a s ⊆ torusLevelSet p n a t := by
  intro r hr; rw [mem_torusLevelSet_iff] at hr ⊢; exact hr.trans hst

private lemma zmod_val_add_div_eq {p : ℕ} [NeZero p] (x y : ZMod p) :
    ((x + y).val : ℝ) / (p : ℝ) =
      ((x.val : ℝ) / (p : ℝ) + (y.val : ℝ) / (p : ℝ)) -
        (((x.val + y.val) / p : ℕ) : ℝ) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (NeZero.pos p)
  have hval : ((x + y).val : ℝ) + (p : ℝ) * (((x.val + y.val) / p : ℕ) : ℝ) =
      (x.val : ℝ) + (y.val : ℝ) := by
    rw [ZMod.val_add]; exact_mod_cast Nat.mod_add_div (x.val + y.val) p
  have hval' : ((x + y).val : ℝ) =
      (x.val : ℝ) + (y.val : ℝ) - (p : ℝ) * (((x.val + y.val) / p : ℕ) : ℝ) := by
    linarith
  rw [hval']; field_simp [hp_pos.ne']

private lemma torusDist_zmod_add_le {p : ℕ} [NeZero p] (x y : ZMod p) :
    torusDist (((x + y).val : ℝ) / (p : ℝ)) ≤
      torusDist ((x.val : ℝ) / (p : ℝ)) + torusDist ((y.val : ℝ) / (p : ℝ)) := by
  rw [zmod_val_add_div_eq, sub_eq_add_neg,
    ← Int.cast_natCast ((x.val + y.val) / p), ← Int.cast_neg, torusDist_add_int]
  exact torusDist_add_le _ _

private lemma cexp_zmod_add {p : ℕ} [NeZero p] (x y : ZMod p) :
    Complex.exp (2 * Real.pi * Complex.I * (((x + y).val : ℝ) / (p : ℝ))) =
      Complex.exp (2 * Real.pi * Complex.I * ((x.val : ℝ) / (p : ℝ))) *
        Complex.exp (2 * Real.pi * Complex.I * ((y.val : ℝ) / (p : ℝ))) := by
  have harg : (((x + y).val : ℝ) : ℂ) / ((p : ℝ) : ℂ) =
      (((x.val : ℝ) : ℂ) / ((p : ℝ) : ℂ)) + (((y.val : ℝ) : ℂ) / ((p : ℝ) : ℂ)) +
        (((-(((x.val + y.val) / p : ℕ) : ℤ) : ℝ) : ℂ)) := by
    rw [← Complex.ofReal_div, ← Complex.ofReal_div, ← Complex.ofReal_div,
      ← Complex.ofReal_add, ← Complex.ofReal_add]
    exact congrArg Complex.ofReal (by
      rw [zmod_val_add_div_eq, sub_eq_add_neg,
        ← Int.cast_natCast ((x.val + y.val) / p), ← Int.cast_neg])
  rw [harg, mul_add, mul_add, Complex.exp_add, Complex.exp_add]
  have hper : Complex.exp (2 * Real.pi * Complex.I *
      (((-(((x.val + y.val) / p : ℕ) : ℤ)) : ℝ) : ℂ)) = 1 := by
    simpa [mul_comm] using
      Complex.exp_int_mul_two_pi_mul_I (-(((x.val + y.val) / p : ℕ) : ℤ))
  rw [hper, mul_one]

private lemma cexp_zmod_intCast_mul {p : ℕ} [NeZero p] (k : ℤ) (x : ZMod p) :
    Complex.exp (2 * Real.pi * Complex.I * ((((k : ZMod p) * x).val : ℝ) / (p : ℝ))) =
      Complex.exp (2 * Real.pi * Complex.I * ((k : ℝ) * ((x.val : ℝ) / (p : ℝ)))) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (NeZero.pos p)
  have hmod : (((((k : ZMod p) * x).val : ℤ) - k * (x.val : ℤ) : ℤ) : ZMod p) = 0 := by
    push_cast; simp
  obtain ⟨q, hq⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hmod
  have hq_real : ((((k : ZMod p) * x).val : ℝ) / (p : ℝ)) =
      (k : ℝ) * ((x.val : ℝ) / (p : ℝ)) + (q : ℝ) := by
    have hq' : (((k : ZMod p) * x).val : ℝ) - (k : ℝ) * (x.val : ℝ) = (p : ℝ) * (q : ℝ) := by
      exact_mod_cast hq
    have hq'' : (((k : ZMod p) * x).val : ℝ) = (k : ℝ) * (x.val : ℝ) + (p : ℝ) * (q : ℝ) := by
      linarith
    rw [hq'']; field_simp [hp_pos.ne']
  have harg : (((((k : ZMod p) * x).val : ℝ) : ℂ) / ((p : ℝ) : ℂ)) =
      ((k : ℝ) : ℂ) * (((x.val : ℝ) : ℂ) / ((p : ℝ) : ℂ)) + ((q : ℝ) : ℂ) := by
    rw [← Complex.ofReal_div, ← Complex.ofReal_div, ← Complex.ofReal_mul, ← Complex.ofReal_add]
    exact congrArg Complex.ofReal hq_real
  rw [harg, mul_add, Complex.exp_add]
  simpa [mul_comm] using Complex.exp_int_mul_two_pi_mul_I q

private lemma six_mul_sum_Icc_sq (m : ℕ) :
    6 * ∑ u ∈ Finset.Icc 1 m, (u : ℝ) ^ 2 = (m : ℝ) * ((m : ℝ) + 1) * (2 * (m : ℝ) + 1) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_Icc_succ_top (Nat.succ_pos m), mul_add, ih]; push_cast; ring

private lemma sum_torusDist_zmod_sq_ge {p : ℕ} [Fact (Nat.Prime p)] (hp2 : p ≠ 2) :
    2 * ((p : ℝ) / 27) ≤ ∑ x : ZMod p, torusDist ((x.val : ℝ) / (p : ℝ)) ^ 2 := by
  have hp : p.Prime := Fact.out
  have hp_rpos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hp_odd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
  let m : ℕ := (p - 1) / 2
  have hp_eq : p = 2 * m + 1 := by omega
  have hm1 : 1 ≤ m := by omega
  have hbij : ∑ x : ZMod p, torusDist ((x.val : ℝ) / (p : ℝ)) ^ 2 =
      ∑ u ∈ Finset.range p, torusDist ((u : ℝ) / (p : ℝ)) ^ 2 :=
    Finset.sum_bij (fun (x : ZMod p) _ ↦ x.val) (fun x _ ↦ Finset.mem_range.mpr (ZMod.val_lt x))
      (fun _ _ _ _ h ↦ ZMod.val_injective p h)
      (fun u hu ↦
        ⟨(u : ZMod p), Finset.mem_univ _, ZMod.val_natCast_of_lt (Finset.mem_range.mp hu)⟩)
      (fun _ _ ↦ rfl)
  have hval_u {u : ℕ} (hu : u ≤ m) : torusDist ((u : ℝ) / (p : ℝ)) = (u : ℝ) / (p : ℝ) := by
    have habs : |(u : ℝ) / (p : ℝ)| ≤ 1 / 2 := by
      rw [abs_of_nonneg (by positivity), div_le_iff₀ hp_rpos]
      have h2u' : (2 : ℝ) * (u : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 2 * u ≤ p by omega)
      linarith
    rw [torusDist_eq_abs_of_abs_le_half habs, abs_of_nonneg (by positivity)]
  have hval_symm {u : ℕ} (hu1 : 1 ≤ u) (hum : u ≤ m) :
      torusDist (((p - u : ℕ) : ℝ) / (p : ℝ)) = (u : ℝ) / (p : ℝ) := by
    have hdiv : (((p - u : ℕ) : ℝ) / (p : ℝ)) = -((u : ℝ) / (p : ℝ)) + ((1 : ℤ) : ℝ) := by
      rw [Nat.cast_sub (by omega)]; push_cast; field_simp [hp_rpos.ne']; ring
    rw [hdiv, torusDist_add_int, torusDist_neg, hval_u hum]
  have hdisj : Disjoint (Finset.Icc 1 m) ((Finset.Icc 1 m).image fun u ↦ p - u) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    simp only [Finset.mem_Icc, Finset.mem_image] at hx1 hx2
    rcases hx2 with ⟨u, ⟨_, hum⟩, rfl⟩; omega
  have hsub : Finset.Icc 1 m ∪ ((Finset.Icc 1 m).image fun u ↦ p - u) ⊆ Finset.range p := by
    intro x hx
    simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_image, Finset.mem_range] at hx ⊢
    rcases hx with ⟨_, hxm⟩ | ⟨u, ⟨hu1, _⟩, rfl⟩ <;> omega
  have hsum_ge : 2 * ∑ u ∈ Finset.Icc 1 m, ((u : ℝ) / (p : ℝ)) ^ 2 ≤
      ∑ u ∈ Finset.range p, torusDist ((u : ℝ) / (p : ℝ)) ^ 2 := by
    have hpart1 : ∑ u ∈ Finset.Icc 1 m, torusDist ((u : ℝ) / (p : ℝ)) ^ 2 =
        ∑ u ∈ Finset.Icc 1 m, ((u : ℝ) / (p : ℝ)) ^ 2 :=
      Finset.sum_congr rfl fun u hu ↦ by rw [hval_u (Finset.mem_Icc.mp hu).2]
    have hpart2 :
        ∑ v ∈ (Finset.Icc 1 m).image (fun u ↦ p - u), torusDist ((v : ℝ) / (p : ℝ)) ^ 2 =
          ∑ u ∈ Finset.Icc 1 m, ((u : ℝ) / (p : ℝ)) ^ 2 := by
      rw [Finset.sum_image]
      · refine Finset.sum_congr rfl fun u hu ↦ ?_
        obtain ⟨hu1, hum⟩ := Finset.mem_Icc.mp hu; rw [hval_symm hu1 hum]
      · intro u₁ hu₁ u₂ hu₂ h
        have h1 := (Finset.mem_Icc.mp hu₁).2; have h2 := (Finset.mem_Icc.mp hu₂).2
        change p - u₁ = p - u₂ at h; omega
    calc 2 * ∑ u ∈ Finset.Icc 1 m, ((u : ℝ) / (p : ℝ)) ^ 2
        = (∑ u ∈ Finset.Icc 1 m, torusDist ((u : ℝ) / (p : ℝ)) ^ 2) +
            ∑ v ∈ (Finset.Icc 1 m).image (fun u ↦ p - u),
              torusDist ((v : ℝ) / (p : ℝ)) ^ 2 := by rw [hpart1, hpart2]; ring
      _ = ∑ u ∈ Finset.Icc 1 m ∪ ((Finset.Icc 1 m).image fun u ↦ p - u),
            torusDist ((u : ℝ) / (p : ℝ)) ^ 2 := (Finset.sum_union hdisj).symm
      _ ≤ ∑ u ∈ Finset.range p, torusDist ((u : ℝ) / (p : ℝ)) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ sq_nonneg _
  have hclosed : 2 * ∑ u ∈ Finset.Icc 1 m, ((u : ℝ) / (p : ℝ)) ^ 2 =
      ((p : ℝ) ^ 2 - 1) / (12 * (p : ℝ)) := by
    have hpull : ∑ u ∈ Finset.Icc 1 m, ((u : ℝ) / (p : ℝ)) ^ 2 =
        (∑ u ∈ Finset.Icc 1 m, (u : ℝ) ^ 2) / (p : ℝ) ^ 2 := by simp_rw [div_pow, ← Finset.sum_div]
    have hp_cast : (p : ℝ) = 2 * (m : ℝ) + 1 := by exact_mod_cast hp_eq
    have hsum_eq : ∑ u ∈ Finset.Icc 1 m, (u : ℝ) ^ 2 =
        (m : ℝ) * ((m : ℝ) + 1) * (2 * (m : ℝ) + 1) / 6 := by linarith [six_mul_sum_Icc_sq m]
    rw [hpull, hsum_eq, hp_cast]; field_simp [hp_rpos.ne']; ring
  have hp3_real : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
  have hfrac : 2 * ((p : ℝ) / 27) ≤ ((p : ℝ) ^ 2 - 1) / (12 * (p : ℝ)) := by
    rw [show 2 * ((p : ℝ) / 27) = (2 * (p : ℝ)) / 27 by ring,
      div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith
  rw [hbij]; linarith

private lemma sum_torusEnergy_zmod_ge {p n : ℕ} [Fact (Nat.Prime p)] (hp2 : p ≠ 2)
    (a : Fin n → ZMod p) :
    ((Finset.univ.filter fun j ↦ a j ≠ 0).card : ℝ) * (2 * ((p : ℝ) / 27)) ≤
      ∑ r : ZMod p, ∑ j : Fin n, torusDist (((r * a j).val : ℝ) / (p : ℝ)) ^ 2 := by
  let supp := Finset.univ.filter fun j : Fin n ↦ a j ≠ 0
  rw [Finset.sum_comm]
  have hcoord (j : Fin n) (hj : j ∈ supp) :
      2 * ((p : ℝ) / 27) ≤ ∑ r : ZMod p, torusDist (((r * a j).val : ℝ) / (p : ℝ)) ^ 2 := by
    have haj : a j ≠ 0 := (Finset.mem_filter.mp hj).2
    have hbij : ∑ r : ZMod p, torusDist (((r * a j).val : ℝ) / (p : ℝ)) ^ 2 =
        ∑ x : ZMod p, torusDist ((x.val : ℝ) / (p : ℝ)) ^ 2 :=
      Finset.sum_bij (fun r _ ↦ r * a j) (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ mul_right_cancel₀ haj h)
        (fun x _ ↦ ⟨x * (a j)⁻¹, Finset.mem_univ _, inv_mul_cancel_right₀ haj x⟩)
        (fun _ _ ↦ rfl)
    rw [hbij]; exact sum_torusDist_zmod_sq_ge hp2
  calc (supp.card : ℝ) * (2 * ((p : ℝ) / 27))
      = ∑ _j ∈ supp, 2 * ((p : ℝ) / 27) := by simp
    _ ≤ ∑ j ∈ supp, ∑ r : ZMod p, torusDist (((r * a j).val : ℝ) / (p : ℝ)) ^ 2 :=
        Finset.sum_le_sum hcoord
    _ ≤ ∑ j : Fin n, ∑ r : ZMod p, torusDist (((r * a j).val : ℝ) / (p : ℝ)) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦
          Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

private def iterSumFinset {p : ℕ} : ℕ → Finset (ZMod p) → Finset (ZMod p)
  | 0, _ => {0}
  | s + 1, A => iterSumFinset s A + A

private lemma iterSumFinset_nonempty {p : ℕ} {A : Finset (ZMod p)} (hA : A.Nonempty) :
    ∀ s : ℕ, (iterSumFinset s A).Nonempty
  | 0 => Finset.singleton_nonempty 0
  | s + 1 => (iterSumFinset_nonempty hA s).add hA

private lemma min_le_card_iterSumFinset {p : ℕ} (hp : p.Prime) {A : Finset (ZMod p)}
    (hA : A.Nonempty) :
    ∀ s : ℕ, 1 ≤ s → min p (s * A.card - (s - 1)) ≤ (iterSumFinset s A).card
  | 0, hs => by omega
  | 1, _ => by
      have h1 : iterSumFinset 1 A = A := by ext x; simp [iterSumFinset, Finset.mem_add]
      rw [h1]; simp
  | s + 2, _ => by
    have ih := min_le_card_iterSumFinset hp hA (s + 1) (by omega)
    have hcd := ZMod.cauchy_davenport hp (iterSumFinset_nonempty hA (s + 1)) hA
    have hstep : iterSumFinset (s + 2) A = iterSumFinset (s + 1) A + A := rfl
    rw [hstep]
    have hA1 : 1 ≤ A.card := Finset.Nonempty.card_pos hA
    have h1_le : 1 ≤ (iterSumFinset (s + 1) A).card :=
      Finset.Nonempty.card_pos (iterSumFinset_nonempty hA (s + 1))
    rcases le_or_gt p (iterSumFinset (s + 1) A).card with hp_le | hp_lt
    · exact (min_le_left _ _).trans ((le_min le_rfl (by omega)).trans hcd)
    · have hih_le : (s + 1) * A.card - s ≤ (iterSumFinset (s + 1) A).card := by
        have hsub1 : s + 1 - 1 = s := Nat.add_sub_cancel s 1
        rw [hsub1] at ih
        rcases lt_or_ge ((s + 1) * A.card - s) p with hlt | hge
        · rw [min_eq_right hlt.le] at ih; exact ih
        · rw [min_eq_left hge] at ih; omega
      have hcomb : (s + 2) * A.card - (s + 1) ≤ (iterSumFinset (s + 1) A).card + A.card - 1 := by
        have hmul : (s + 2) * A.card = (s + 1) * A.card + A.card := by ring
        have hge : s ≤ (s + 1) * A.card := by nlinarith
        rw [hmul]
        set M_s := (s + 1) * A.card
        set C_s := (iterSumFinset (s + 1) A).card
        omega
      exact (min_le_min_left p hcomb).trans hcd

private lemma sq_sum_range_le_mul_sum_sq (f : ℕ → ℝ) :
    ∀ s : ℕ, (∑ i ∈ Finset.range s, f i) ^ 2 ≤ (s : ℝ) * ∑ i ∈ Finset.range s, f i ^ 2
  | 0 => by simp
  | s + 1 => by
    rcases eq_or_ne s 0 with rfl | hs0
    · simp
    · have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
      have ih := sq_sum_range_le_mul_sum_sq f s
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      have hsq : 0 ≤ ((∑ i ∈ Finset.range s, f i) - (s : ℝ) * f s) ^ 2 := sq_nonneg _
      push_cast; nlinarith

private lemma iterSumFinset_subset_torusLevelSet {p n : ℕ} [NeZero p] {a : Fin n → ZMod p}
    {t u : ℝ} (s : ℕ) (hsu : (s : ℝ) ^ 2 * t ≤ u) :
    iterSumFinset s (torusLevelSet p n a t) ⊆ torusLevelSet p n a u := by
  have hex : ∀ m : ℕ, ∀ r ∈ iterSumFinset m (torusLevelSet p n a t),
      ∃ f : ℕ → ZMod p, (∀ i ∈ Finset.range m, f i ∈ torusLevelSet p n a t) ∧
        r = ∑ i ∈ Finset.range m, f i := by
    intro m
    induction m with
    | zero => intro r hr; simp only [iterSumFinset, Finset.mem_singleton] at hr
              exact ⟨fun _ ↦ 0, by simp, by simp [hr]⟩
    | succ m ih =>
      intro r hr; rw [iterSumFinset, Finset.mem_add] at hr
      rcases hr with ⟨r₁, hr₁, r₂, hr₂, rfl⟩
      obtain ⟨f, hf, rfl⟩ := ih r₁ hr₁
      refine ⟨fun i ↦ if i = m then r₂ else f i, fun i hi ↦ ?_, ?_⟩
      · dsimp only; simp only [Finset.mem_range] at hi; split_ifs with his
        · exact hr₂
        · exact hf i (Finset.mem_range.mpr (by omega))
      · rw [Finset.sum_range_succ]; simp only [↓reduceIte, add_left_inj]
        exact Finset.sum_congr rfl fun i hi ↦ by simp [(Finset.mem_range.mp hi).ne]
  intro r hr; obtain ⟨f, hf, rfl⟩ := hex s r hr; rw [mem_torusLevelSet_iff]
  have hcoord (m : ℕ) (j : Fin n) :
      torusDist ((((∑ i ∈ Finset.range m, f i) * a j).val : ℝ) / (p : ℝ)) ≤
        ∑ i ∈ Finset.range m, torusDist (((f i * a j).val : ℝ) / (p : ℝ)) := by
    induction m with
    | zero => simp
    | succ m ih_m =>
      rw [Finset.sum_range_succ, add_mul, Finset.sum_range_succ]
      exact (torusDist_zmod_add_le _ _).trans (add_le_add_left ih_m _)
  calc ∑ j : Fin n, torusDist ((((∑ i ∈ Finset.range s, f i) * a j).val : ℝ) / (p : ℝ)) ^ 2
      ≤ ∑ j : Fin n, (∑ i ∈ Finset.range s, torusDist (((f i * a j).val : ℝ) / (p : ℝ))) ^ 2 :=
        Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀ (torusDist_nonneg _) (hcoord s j) 2
    _ ≤ ∑ j : Fin n, (s : ℝ) *
          ∑ i ∈ Finset.range s, torusDist (((f i * a j).val : ℝ) / (p : ℝ)) ^ 2 :=
        Finset.sum_le_sum fun j _ ↦
          sq_sum_range_le_mul_sum_sq (fun i ↦ torusDist (((f i * a j).val : ℝ) / (p : ℝ))) s
    _ = (s : ℝ) * ∑ i ∈ Finset.range s,
          ∑ j : Fin n, torusDist (((f i * a j).val : ℝ) / (p : ℝ)) ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ (s : ℝ) * ∑ _i ∈ Finset.range s, t := by
        gcongr with i hi; exact mem_torusLevelSet_iff.mp (hf i hi)
    _ = (s : ℝ) ^ 2 * t := by simp [Finset.sum_const]; ring
    _ ≤ u := hsu

/-- For an odd prime `p ≠ 2`, if `u < (2 / 27 : ℝ) * |supp(a)|`, then `torusLevelSet p n a u`
has cardinality strictly less than `p`. -/
theorem card_torusLevelSet_lt_prime {p n : ℕ} [Fact (Nat.Prime p)] (hp2 : p ≠ 2)
    {a : Fin n → ZMod p} {u : ℝ}
    (hu : u < (2 / 27 : ℝ) * ((Finset.univ.filter fun j ↦ a j ≠ 0).card : ℝ)) :
    (torusLevelSet p n a u).card < p := by
  have hp : p.Prime := Fact.out
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  by_contra hnot; push Not at hnot
  have huniv : torusLevelSet p n a u = Finset.univ := by
    refine Finset.eq_univ_of_card _ ?_; rw [ZMod.card]
    exact le_antisymm ((Finset.card_le_univ _).trans_eq (ZMod.card p)) hnot
  have hsum_le : ∑ r : ZMod p, ∑ j : Fin n, torusDist (((r * a j).val : ℝ) / (p : ℝ)) ^ 2 ≤
      (p : ℝ) * u := by
    calc ∑ r : ZMod p, ∑ j : Fin n, torusDist (((r * a j).val : ℝ) / (p : ℝ)) ^ 2
        ≤ ∑ _r : ZMod p, u := Finset.sum_le_sum fun r _ ↦
          mem_torusLevelSet_iff.mp (by rw [huniv]; exact Finset.mem_univ r)
      _ = (p : ℝ) * u := by simp [ZMod.card]
  have hsum_ge := sum_torusEnergy_zmod_ge hp2 a
  have hcontra : ((Finset.univ.filter fun j ↦ a j ≠ 0).card : ℝ) * (2 * ((p : ℝ) / 27)) ≤
      (p : ℝ) * u := hsum_ge.trans hsum_le
  have hlt : (p : ℝ) * u <
      ((Finset.univ.filter fun j ↦ a j ≠ 0).card : ℝ) * (2 * ((p : ℝ) / 27)) := by
    calc (p : ℝ) * u
        < (p : ℝ) * ((2 / 27 : ℝ) * ((Finset.univ.filter fun j ↦ a j ≠ 0).card : ℝ)) :=
          mul_lt_mul_of_pos_left hu hp_pos
      _ = ((Finset.univ.filter fun j ↦ a j ≠ 0).card : ℝ) * (2 * ((p : ℝ) / 27)) := by ring
  exact absurd hcontra (not_le.mpr hlt)

/-- For an odd prime `p ≠ 2`, a nonzero vector `a : Fin n → ZMod p`, and `2 * M ≤ |supp(a)| / 15`,
the torus level set `torusLevelSet p n a (2 * M)` has cardinality strictly less than `p`. -/
theorem card_torusLevelSet_two_mul_lt_prime {p n : ℕ} [Fact (Nat.Prime p)] (hp2 : p ≠ 2)
    {a : Fin n → ZMod p} (ha : a ≠ 0) {M : ℝ}
    (hM_supp : 2 * M ≤ ((Finset.univ.filter fun j ↦ a j ≠ 0).card : ℝ) / 15) :
    (torusLevelSet p n a (2 * M)).card < p := by
  have hsupp_pos : (0 : ℝ) < ((Finset.univ.filter fun j ↦ a j ≠ 0).card : ℝ) := by
    obtain ⟨j, hj⟩ := Function.ne_iff.mp ha
    exact Nat.cast_pos.mpr
      (Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩)
  have hlt : ((Finset.univ.filter fun j ↦ a j ≠ 0).card : ℝ) / 15 <
      (2 / 27 : ℝ) * ((Finset.univ.filter fun j ↦ a j ≠ 0).card : ℝ) := by linarith
  exact card_torusLevelSet_lt_prime hp2 (hM_supp.trans_lt hlt)

/-- General Cauchy–Davenport contraction bound for torus level sets when
`(torusLevelSet p n a u).card < p`. -/
theorem card_torusLevelSet_le_of_lt_prime {p n : ℕ} [Fact (Nat.Prime p)]
    {a : Fin n → ZMod p} {t u : ℝ} (ht0 : 0 ≤ t) (htu : t ≤ u)
    (hB : (torusLevelSet p n a u).card < p) :
    ((torusLevelSet p n a t).card : ℝ) ≤
      2 * Real.sqrt (t / u) * ((torusLevelSet p n a u).card : ℝ) + 1 := by
  have hp : p.Prime := Fact.out
  let A := torusLevelSet p n a t
  let B := torusLevelSet p n a u
  have hA_ne : A.Nonempty := ⟨0, zero_mem_torusLevelSet ht0⟩
  have hA1 : 1 ≤ A.card := Finset.Nonempty.card_pos hA_ne
  have hstep_bound (s : ℕ) (hs1 : 1 ≤ s) (hsu : (s : ℝ) ^ 2 * t ≤ u) :
      s * A.card ≤ B.card + (s - 1) := by
    have hcd : min p (s * A.card - (s - 1)) ≤ B.card :=
      (min_le_card_iterSumFinset hp hA_ne s hs1).trans
        (Finset.card_le_card (iterSumFinset_subset_torusLevelSet s hsu))
    have hlt_p : s * A.card - (s - 1) < p := by
      rcases lt_or_ge (s * A.card - (s - 1)) p with hlt | hge
      · exact hlt
      · rw [min_eq_left hge] at hcd; dsimp only [B] at hcd; omega
    rw [min_eq_right hlt_p.le] at hcd
    have hsub_eq : s * A.card - (s - 1) + (s - 1) = s * A.card :=
      Nat.sub_add_cancel ((Nat.sub_le s 1).trans (Nat.le_mul_of_pos_right s hA1))
    linarith [hcd, hsub_eq]
  rcases eq_or_lt_of_le ht0 with rfl | ht_pos
  · simp only [zero_div, Real.sqrt_zero, mul_zero, zero_mul, zero_add]
    have h0 := hstep_bound (B.card + 1) (by omega) (by rw [mul_zero]; exact htu)
    rw [Nat.add_sub_cancel] at h0
    exact_mod_cast (show A.card ≤ 1 by nlinarith)
  · have hu_pos : 0 < u := ht_pos.trans_le htu
    let s : ℕ := ⌊Real.sqrt (u / t)⌋₊
    have hs1 : 1 ≤ s := Nat.le_floor <| by
      rw [Real.le_sqrt (by positivity) (by positivity), le_div_iff₀ ht_pos]; norm_num; exact htu
    have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs1
    have hs_le : (s : ℝ) ≤ Real.sqrt (u / t) := Nat.floor_le (Real.sqrt_nonneg _)
    have hs_lt : Real.sqrt (u / t) < (s : ℝ) + 1 := Nat.lt_floor_add_one _
    have hsu : (s : ℝ) ^ 2 * t ≤ u := by
      calc (s : ℝ) ^ 2 * t ≤ Real.sqrt (u / t) ^ 2 * t := by gcongr
        _ = u := by rw [Real.sq_sqrt (by positivity), div_mul_cancel₀ _ ht_pos.ne']
    have hreal : (s : ℝ) * (A.card : ℝ) ≤ (B.card : ℝ) + (s : ℝ) := by
      have h1 : ((s * A.card : ℕ) : ℝ) ≤ ((B.card + (s - 1) : ℕ) : ℝ) :=
        by exact_mod_cast hstep_bound s hs1 hsu
      rw [Nat.cast_mul, Nat.cast_add, Nat.cast_sub hs1] at h1; push_cast at h1; linarith
    have hdiv_s : (A.card : ℝ) ≤ (B.card : ℝ) / (s : ℝ) + 1 := by
      rw [div_add_one hs_pos.ne', le_div_iff₀ hs_pos]; linarith
    have h2s : Real.sqrt (u / t) ≤ 2 * (s : ℝ) := by
      have hs1' : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs1
      linarith
    have hinv_s : 1 / (s : ℝ) ≤ 2 * Real.sqrt (t / u) := by
      have hsqrt_pos : 0 < Real.sqrt (u / t) := by positivity
      have h1 : 1 / (s : ℝ) ≤ 2 / Real.sqrt (u / t) := by
        rw [div_le_div_iff₀ hs_pos hsqrt_pos]; linarith
      have h2 : 1 / Real.sqrt (u / t) = Real.sqrt (t / u) := by
        rw [div_eq_iff hsqrt_pos.ne', ← Real.sqrt_mul (by positivity)]
        have hmul : (t / u) * (u / t) = 1 := by field_simp [hu_pos.ne', ht_pos.ne']
        rw [hmul, Real.sqrt_one]
      calc 1 / (s : ℝ) ≤ 2 / Real.sqrt (u / t) := h1
        _ = 2 * (1 / Real.sqrt (u / t)) := by ring
        _ = 2 * Real.sqrt (t / u) := by rw [h2]
    have hdiv_s' : (A.card : ℝ) ≤ (B.card : ℝ) * (1 / (s : ℝ)) + 1 := by
      simpa [div_eq_mul_inv] using hdiv_s
    calc (A.card : ℝ) ≤ (B.card : ℝ) * (1 / (s : ℝ)) + 1 := hdiv_s'
      _ ≤ (B.card : ℝ) * (2 * Real.sqrt (t / u)) + 1 := by gcongr
      _ = 2 * Real.sqrt (t / u) * (B.card : ℝ) + 1 := by ring

/-- Cauchy–Davenport level-set contraction bound at threshold `2 * M` (part (i) of
`card_torusLevelSet_le`). -/
theorem card_torusLevelSet_le_of_le_two_mul {p n : ℕ} [Fact (Nat.Prime p)]
    {a : Fin n → ZMod p} {M t : ℝ} (hM : 0 < M) (ht0 : 0 ≤ t) (htM : t ≤ 2 * M)
    (hB : (torusLevelSet p n a (2 * M)).card < p) :
    ((torusLevelSet p n a t).card : ℝ) ≤
      Real.sqrt (2 * t / M) * ((torusLevelSet p n a (2 * M)).card : ℝ) + 1 := by
  have hle := card_torusLevelSet_le_of_lt_prime ht0 htM hB
  have hsqrt : 2 * Real.sqrt (t / (2 * M)) = Real.sqrt (2 * t / M) := by
    nth_rw 1 [← Real.sqrt_sq zero_le_two]
    rw [← Real.sqrt_mul (by positivity),
      show (2 : ℝ) ^ 2 * (t / (2 * M)) = 2 * t / M by field_simp [hM.ne']]
  rwa [hsqrt] at hle

private lemma sum_zmod_cexp_eq_ite {p : ℕ} [Fact (Nat.Prime p)] (x : ZMod p) :
    ∑ r : ZMod p, Complex.exp (2 * Real.pi * Complex.I * (((r * x).val : ℝ) / (p : ℝ))) =
      if x = 0 then (p : ℂ) else 0 := by
  have hp : p.Prime := Fact.out
  split_ifs with hx
  · simp [hx]
  · have hbij :
        ∑ r : ZMod p, Complex.exp (2 * Real.pi * Complex.I * (((r * x).val : ℝ) / (p : ℝ))) =
          ∑ u : ZMod p, Complex.exp (2 * Real.pi * Complex.I * ((u.val : ℝ) / (p : ℝ))) :=
      Finset.sum_bij (fun r _ ↦ r * x) (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ mul_right_cancel₀ hx h)
        (fun u _ ↦ ⟨u * x⁻¹, Finset.mem_univ _, inv_mul_cancel_right₀ hx u⟩)
        (fun _ _ ↦ rfl)
    let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (p : ℂ))
    have hrange : ∑ u : ZMod p, Complex.exp (2 * Real.pi * Complex.I * ((u.val : ℝ) / (p : ℝ))) =
        ∑ m ∈ Finset.range p, ζ ^ m :=
      Finset.sum_bij (fun (u : ZMod p) _ ↦ u.val)
        (fun u _ ↦ Finset.mem_range.mpr (ZMod.val_lt u))
        (fun _ _ _ _ h ↦ ZMod.val_injective p h)
        (fun m hm ↦
          ⟨(m : ZMod p), Finset.mem_univ _, ZMod.val_natCast_of_lt (Finset.mem_range.mp hm)⟩)
        (fun u _ ↦ by simp only [ζ, ← Complex.exp_nat_mul]; congr 1; push_cast; ring)
    have hζ_ne : ζ ≠ 1 := by
      intro h1; dsimp only [ζ] at h1; rw [Complex.exp_eq_one_iff] at h1; rcases h1 with ⟨m, hm⟩
      have hre := congrArg Complex.im hm
      have him : (2 * Real.pi * Complex.I / (p : ℂ)).im = 2 * Real.pi / (p : ℝ) := by
        have : (2 * Real.pi * Complex.I / (p : ℂ)) =
            ((2 * Real.pi / (p : ℝ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [this]; simp
      have hre' : 2 * Real.pi / (p : ℝ) = (m : ℝ) * (2 * Real.pi) := by
        simpa [him] using hre
      have hp2_ge : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
      have hdiv_lt : (2 * Real.pi) / (p : ℝ) < 2 * Real.pi :=
        div_lt_self (by positivity) (by linarith)
      have hdiv_pos : 0 < (2 * Real.pi) / (p : ℝ) := by positivity
      rcases le_or_gt m 0 with hm0 | hm1
      · have : (m : ℝ) ≤ 0 := Int.cast_nonpos.mpr hm0; nlinarith [Real.pi_pos]
      · have hm1' : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
        have hmul_ge : 1 * (2 * Real.pi) ≤ (m : ℝ) * (2 * Real.pi) :=
          mul_le_mul_of_nonneg_right hm1' (by positivity)
        linarith
    have hζ_pow : ζ ^ p = 1 := by
      simp only [ζ, ← Complex.exp_nat_mul]
      have harg : (p : ℂ) * (2 * Real.pi * Complex.I / (p : ℂ)) =
          ((1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        have hp_cne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
        field_simp [hp_cne]; ring
      rw [harg]; exact Complex.exp_int_mul_two_pi_mul_I 1
    rw [hbij, hrange, geom_sum_eq hζ_ne, hζ_pow, sub_self, zero_div]

private lemma prime_mul_rademacherSignedSumCount_eq {p n k : ℕ} [Fact (Nat.Prime p)]
    (a : Fin n → ZMod p) :
    (p : ℝ) * (rademacherSignedSumCount p n k a : ℝ) =
      ∑ r : ZMod p,
        (2 * ∑ j : Fin n, Real.cos (2 * Real.pi * (((r * a j).val : ℝ) / (p : ℝ)))) ^ (2 * k) := by
  let U := (Finset.univ : Finset ((Fin (2 * k) → Bool) × (Fin (2 * k) → Fin n)))
  let S (x : (Fin (2 * k) → Bool) × (Fin (2 * k) → Fin n)) : ZMod p :=
    ∑ i : Fin (2 * k), (if x.1 i then (1 : ZMod p) else -1) * a (x.2 i)
  have hcount : ((p : ℂ)) * (rademacherSignedSumCount p n k a : ℂ) =
      ∑ x ∈ U, ∑ r : ZMod p,
        Complex.exp (2 * Real.pi * Complex.I * (((r * S x).val : ℝ) / (p : ℝ))) := by
    simp_rw [sum_zmod_cexp_eq_ite]
    simp [rademacherSignedSumCount_def, S, U, Finset.sum_ite, mul_comm]
  have hprod (x : (Fin (2 * k) → Bool) × (Fin (2 * k) → Fin n)) (r : ZMod p) :
      Complex.exp (2 * Real.pi * Complex.I * (((r * S x).val : ℝ) / (p : ℝ))) =
        ∏ i : Fin (2 * k),
          Complex.exp (2 * Real.pi * Complex.I *
            ((if x.1 i then (1 : ℝ) else -1) * (((r * a (x.2 i)).val : ℝ) / (p : ℝ)))) := by
    have hsum : r * S x =
        ∑ i : Fin (2 * k), ((if x.1 i then (1 : ℤ) else -1 : ℤ) : ZMod p) * (r * a (x.2 i)) := by
      simp only [S, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by by_cases hb : x.1 i <;> simp [hb]
    have hexp_sum (s : Finset (Fin (2 * k))) :
        Complex.exp (2 * Real.pi * Complex.I *
            (((∑ i ∈ s, ((if x.1 i then (1 : ℤ) else -1 : ℤ) : ZMod p) *
              (r * a (x.2 i))).val : ℝ) / (p : ℝ))) =
          ∏ i ∈ s,
            Complex.exp (2 * Real.pi * Complex.I *
              ((if x.1 i then (1 : ℝ) else -1) * (((r * a (x.2 i)).val : ℝ) / (p : ℝ)))) := by
      classical
      induction s using Finset.induction with
      | empty => simp
      | @insert i s hi ih =>
        rw [Finset.sum_insert hi, Finset.prod_insert hi, cexp_zmod_add, ih]
        congr 1
        by_cases hb : x.1 i
        · simp [hb]
        · have hu := cexp_zmod_intCast_mul (-1) (r * a (x.2 i))
          simp only [hb, Bool.false_eq_true, ↓reduceIte]
          simpa using hu
    rw [hsum]; exact hexp_sum Finset.univ
  have hfactor (r : ZMod p) :
      (∑ x ∈ U, ∏ i : Fin (2 * k),
        Complex.exp (2 * Real.pi * Complex.I *
          ((if x.1 i then (1 : ℝ) else -1) * (((r * a (x.2 i)).val : ℝ) / (p : ℝ))))) =
        ((2 * ∑ j : Fin n, Real.cos (2 * Real.pi * (((r * a j).val : ℝ) / (p : ℝ))) : ℝ) : ℂ) ^
          (2 * k) := by
    let g (b : Bool) (j : Fin n) : ℂ :=
      Complex.exp (2 * Real.pi * Complex.I *
        ((if b then (1 : ℝ) else -1) * (((r * a j).val : ℝ) / (p : ℝ))))
    have hsum_prod :
        (∑ x ∈ U, ∏ i : Fin (2 * k), g (x.1 i) (x.2 i)) =
          ∏ _i : Fin (2 * k), ∑ p' : Bool × Fin n, g p'.1 p'.2 := by
      rw [Fintype.prod_sum]
      exact Finset.sum_bij (fun (x : (Fin (2 * k) → Bool) × (Fin (2 * k) → Fin n)) _ i ↦
        (x.1 i, x.2 i)) (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ Prod.ext (funext fun i ↦ congrArg Prod.fst (congrFun h i))
          (funext fun i ↦ congrArg Prod.snd (congrFun h i)))
        (fun f _ ↦ ⟨(fun i ↦ (f i).1, fun i ↦ (f i).2), Finset.mem_univ _, rfl⟩)
        (fun _ _ ↦ rfl)
    have hinner : (∑ p' : Bool × Fin n, g p'.1 p'.2) =
        ((2 * ∑ j : Fin n, Real.cos (2 * Real.pi * (((r * a j).val : ℝ) / (p : ℝ))) : ℝ) : ℂ) := by
      rw [Fintype.sum_prod_type]
      simp only [Fintype.sum_bool, g, ↓reduceIte, Bool.false_eq_true]
      rw [← Finset.sum_add_distrib]; push_cast; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      set θ : ℝ := 2 * Real.pi * (((r * a j).val : ℝ) / (p : ℝ))
      have hθ_c : (θ : ℂ) = 2 * Real.pi * (((r * a j).val : ℂ) / (p : ℂ)) := by
        simp only [θ]; push_cast; rfl
      have he1 : Complex.exp (2 * Real.pi * Complex.I * (1 * (((r * a j).val : ℂ) / (p : ℂ)))) =
          Complex.exp ((θ : ℂ) * Complex.I) := by
        rw [hθ_c]; congr 1; ring
      have he2 : Complex.exp (2 * Real.pi * Complex.I * (-1 * (((r * a j).val : ℂ) / (p : ℂ)))) =
          Complex.exp (-(θ : ℂ) * Complex.I) := by
        rw [hθ_c]; congr 1; ring
      rw [he1, he2, ← hθ_c, Complex.cos]; ring
    rw [hsum_prod, hinner, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hcomplex : ((p : ℂ)) * (rademacherSignedSumCount p n k a : ℂ) =
      ∑ r : ZMod p,
        ((2 * ∑ j : Fin n, Real.cos (2 * Real.pi * (((r * a j).val : ℝ) / (p : ℝ))) : ℝ) : ℂ) ^
          (2 * k) := by
    rw [hcount, Finset.sum_comm]
    exact Finset.sum_congr rfl fun r _ ↦ by simp_rw [hprod _ r]; exact hfactor r
  have hp_c : (p : ℂ) = ((p : ℝ) : ℂ) := by simp
  have hc_c : (rademacherSignedSumCount p n k a : ℂ) =
      ((rademacherSignedSumCount p n k a : ℝ) : ℂ) := by simp
  rw [hp_c, hc_c, ← Complex.ofReal_mul] at hcomplex
  simp only [← Complex.ofReal_pow, ← Complex.ofReal_sum] at hcomplex
  exact Complex.ofReal_injective hcomplex

private lemma one_sub_two_pi_sq_torusDist_sq_le_cos_two_pi (y : ℝ) :
    1 - 2 * Real.pi ^ 2 * torusDist y ^ 2 ≤ Real.cos (2 * Real.pi * y) := by
  let d : ℝ := y - round y
  have hd_eq : torusDist y ^ 2 = d ^ 2 := by rw [torusDist_def, sq_abs]
  have hper : Real.cos (2 * Real.pi * y) = Real.cos (2 * Real.pi * d) := by
    have hy : 2 * Real.pi * y = 2 * Real.pi * d + (round y : ℝ) * (2 * Real.pi) := by
      simp [d]; ring
    rw [hy, Real.cos_add_int_mul_two_pi]
  have hcos_id : Real.cos (2 * Real.pi * d) = 1 - 2 * Real.sin (Real.pi * d) ^ 2 := by
    rw [show 2 * Real.pi * d = 2 * (Real.pi * d) by ring, Real.cos_two_mul]
    linarith [Real.sin_sq_add_cos_sq (Real.pi * d)]
  have hsin_le : Real.sin (Real.pi * d) ^ 2 ≤ (Real.pi * d) ^ 2 := by
    calc Real.sin (Real.pi * d) ^ 2 = |Real.sin (Real.pi * d)| ^ 2 := (sq_abs _).symm
      _ ≤ |Real.pi * d| ^ 2 := pow_le_pow_left₀ (abs_nonneg _) Real.abs_sin_le_abs 2
      _ = (Real.pi * d) ^ 2 := sq_abs _
  rw [hper, hcos_id, hd_eq]; nlinarith

/-- General discrete Fourier upper bound on `torusLevelSet p n a u` for `0 < u` and
`4 * π ^ 2 * k * u ≤ n`. -/
theorem card_torusLevelSet_le_fourier {p n k : ℕ} [Fact (Nat.Prime p)]
    {a : Fin n → ZMod p} {u : ℝ} (hu : 0 < u)
    (hku : 4 * Real.pi ^ 2 * (k : ℝ) * u ≤ (n : ℝ)) :
    ((torusLevelSet p n a u).card : ℝ) ≤
      4 * (p : ℝ) * (rademacherSignedSumCount p n k a : ℝ) /
        ((2 : ℝ) ^ (2 * k) * (n : ℝ) ^ (2 * k)) := by
  rcases eq_or_ne k 0 with rfl | hk0
  · rw [rademacherSignedSumCount_zero_k]
    simp only [mul_zero, pow_zero, Nat.cast_one, mul_one, div_one]
    have hcard_real : ((torusLevelSet p n a u).card : ℝ) ≤ (p : ℝ) := by
      exact_mod_cast ((Finset.card_le_univ _).trans_eq (ZMod.card p))
    have hp_nn : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
    linarith
  · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by
      have hpos : 0 < 4 * Real.pi ^ 2 * (k : ℝ) * u := by positivity
      linarith
    let B := torusLevelSet p n a u
    have hterm_ge (r : ZMod p) (hr : r ∈ B) :
        (2 : ℝ) ^ (2 * k) * (n : ℝ) ^ (2 * k) / 4 ≤
          (2 * ∑ j : Fin n,
            Real.cos (2 * Real.pi * (((r * a j).val : ℝ) / (p : ℝ)))) ^ (2 * k) := by
      have hr_sum := mem_torusLevelSet_iff.mp hr
      have hpi2_nn : 0 ≤ 2 * Real.pi ^ 2 := by positivity
      have hcos_sum : (n : ℝ) - 2 * Real.pi ^ 2 * u ≤
          ∑ j : Fin n, Real.cos (2 * Real.pi * (((r * a j).val : ℝ) / (p : ℝ))) := by
        calc (n : ℝ) - 2 * Real.pi ^ 2 * u
            ≤ (n : ℝ) - 2 * Real.pi ^ 2 *
                ∑ j : Fin n, torusDist (((r * a j).val : ℝ) / (p : ℝ)) ^ 2 :=
              sub_le_sub_left (mul_le_mul_of_nonneg_left hr_sum hpi2_nn) (n : ℝ)
          _ = ∑ j : Fin n, (1 - 2 * Real.pi ^ 2 *
                torusDist (((r * a j).val : ℝ) / (p : ℝ)) ^ 2) := by
              simp [Finset.sum_sub_distrib, Finset.mul_sum]
          _ ≤ ∑ j : Fin n, Real.cos (2 * Real.pi * (((r * a j).val : ℝ) / (p : ℝ))) :=
              Finset.sum_le_sum fun j _ ↦ one_sub_two_pi_sq_torusDist_sq_le_cos_two_pi _
      have hk1' : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
      have hbase_ge : (n : ℝ) * (1 - 1 / (2 * (k : ℝ))) ≤
          ∑ j : Fin n, Real.cos (2 * Real.pi * (((r * a j).val : ℝ) / (p : ℝ))) := by
        have h1 : 2 * Real.pi ^ 2 * u ≤ (n : ℝ) / (2 * (k : ℝ)) := by
          rw [le_div_iff₀ (by positivity)]
          linarith [show 2 * Real.pi ^ 2 * u * (2 * (k : ℝ)) =
            4 * Real.pi ^ 2 * (k : ℝ) * u by ring]
        linarith
          [show (n : ℝ) * (1 - 1 / (2 * (k : ℝ))) = (n : ℝ) - (n : ℝ) / (2 * (k : ℝ)) by ring]
      have hbase_nonneg : 0 ≤ (n : ℝ) * (1 - 1 / (2 * (k : ℝ))) := by
        refine mul_nonneg hn_pos.le ?_
        rw [sub_nonneg, div_le_iff₀ (by positivity)]; linarith
      have hbern : (1 / 2 : ℝ) ≤ (1 - 1 / (2 * (k : ℝ))) ^ k := by
        have hsub_ge : -2 ≤ -(1 / (2 * (k : ℝ))) := by
          have : 1 / (2 * (k : ℝ)) ≤ 1 := by rw [div_le_iff₀ (by positivity)]; linarith
          linarith
        have hb := one_add_mul_le_pow hsub_ge k
        have heq1 : 1 + -(1 / (2 * (k : ℝ))) = 1 - 1 / (2 * (k : ℝ)) := by ring
        have heq2 : 1 + (k : ℝ) * -(1 / (2 * (k : ℝ))) = 1 / 2 := by
          field_simp [hk_pos.ne']; ring
        rw [heq1, heq2] at hb; exact hb
      have hbern_2k : (1 / 4 : ℝ) ≤ (1 - 1 / (2 * (k : ℝ))) ^ (2 * k) := by
        calc (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 := by norm_num
          _ ≤ ((1 - 1 / (2 * (k : ℝ))) ^ k) ^ 2 := pow_le_pow_left₀ (by norm_num) hbern 2
          _ = (1 - 1 / (2 * (k : ℝ))) ^ (2 * k) := by rw [← pow_mul, mul_comm k 2]
      calc (2 : ℝ) ^ (2 * k) * (n : ℝ) ^ (2 * k) / 4
          = (2 : ℝ) ^ (2 * k) * (n : ℝ) ^ (2 * k) * (1 / 4) := by ring
        _ ≤ (2 : ℝ) ^ (2 * k) * (n : ℝ) ^ (2 * k) * (1 - 1 / (2 * (k : ℝ))) ^ (2 * k) := by gcongr
        _ = (2 * ((n : ℝ) * (1 - 1 / (2 * (k : ℝ))))) ^ (2 * k) := by rw [mul_pow, mul_pow]; ring
        _ ≤ (2 * ∑ j : Fin n,
              Real.cos (2 * Real.pi * (((r * a j).val : ℝ) / (p : ℝ)))) ^ (2 * k) := by
            gcongr
    have hsum_B : (B.card : ℝ) * ((2 : ℝ) ^ (2 * k) * (n : ℝ) ^ (2 * k) / 4) ≤
        (p : ℝ) * (rademacherSignedSumCount p n k a : ℝ) := by
      calc (B.card : ℝ) * ((2 : ℝ) ^ (2 * k) * (n : ℝ) ^ (2 * k) / 4)
          = ∑ _r ∈ B, (2 : ℝ) ^ (2 * k) * (n : ℝ) ^ (2 * k) / 4 := by simp
        _ ≤ ∑ r ∈ B, (2 * ∑ j : Fin n,
              Real.cos (2 * Real.pi * (((r * a j).val : ℝ) / (p : ℝ)))) ^ (2 * k) :=
            Finset.sum_le_sum hterm_ge
        _ ≤ ∑ r : ZMod p, (2 * ∑ j : Fin n,
              Real.cos (2 * Real.pi * (((r * a j).val : ℝ) / (p : ℝ)))) ^ (2 * k) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ B) fun _ _ _ ↦
              Even.pow_nonneg ⟨k, by omega⟩ _
        _ = (p : ℝ) * (rademacherSignedSumCount p n k a : ℝ) :=
            (prime_mul_rademacherSignedSumCount_eq a).symm
    rw [le_div_iff₀ (by positivity)]
    calc (B.card : ℝ) * ((2 : ℝ) ^ (2 * k) * (n : ℝ) ^ (2 * k))
        = 4 * ((B.card : ℝ) * ((2 : ℝ) ^ (2 * k) * (n : ℝ) ^ (2 * k) / 4)) := by ring
      _ ≤ 4 * ((p : ℝ) * (rademacherSignedSumCount p n k a : ℝ)) := by gcongr
      _ = 4 * (p : ℝ) * (rademacherSignedSumCount p n k a : ℝ) := by ring

/-- Discrete Fourier upper bound on `torusLevelSet p n a (2 * M)` (part (ii) of
`card_torusLevelSet_le`). -/
theorem card_torusLevelSet_two_mul_le {p n k : ℕ} [Fact (Nat.Prime p)]
    {a : Fin n → ZMod p} {M : ℝ} (hM : 0 < M) (hkM : 80 * (k : ℝ) * M ≤ (n : ℝ)) :
    ((torusLevelSet p n a (2 * M)).card : ℝ) ≤
      4 * (p : ℝ) * (rademacherSignedSumCount p n k a : ℝ) /
        ((2 : ℝ) ^ (2 * k) * (n : ℝ) ^ (2 * k)) := by
  have hpi : 8 * Real.pi ^ 2 ≤ 80 := by
    have := Real.pi_lt_d2; have := Real.pi_nonneg; nlinarith
  have hkM' : 4 * Real.pi ^ 2 * (k : ℝ) * (2 * M) ≤ (n : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_right hpi (by positivity : 0 ≤ (k : ℝ) * M)
    linarith [show 4 * Real.pi ^ 2 * (k : ℝ) * (2 * M) = 8 * Real.pi ^ 2 * ((k : ℝ) * M) by ring,
      show 80 * ((k : ℝ) * M) = 80 * (k : ℝ) * M by ring]
  exact card_torusLevelSet_le_fourier (by positivity) hkM'

/-- Combined Cauchy–Davenport contraction and discrete Fourier bound for finite-field torus
level sets `torusLevelSet p n a`. -/
theorem card_torusLevelSet_le {p n k : ℕ} [Fact (Nat.Prime p)] (hp2 : p ≠ 2)
    {a : Fin n → ZMod p} (ha : a ≠ 0) {M t : ℝ} (hM : 0 < M) (ht0 : 0 ≤ t) (htM : t ≤ 2 * M)
    (hM_supp : 30 * M ≤ ((Finset.univ.filter fun j ↦ a j ≠ 0).card : ℝ))
    (hkM : 80 * (k : ℝ) * M ≤ (n : ℝ)) :
    ((torusLevelSet p n a t).card : ℝ) ≤
      Real.sqrt (2 * t / M) * ((torusLevelSet p n a (2 * M)).card : ℝ) + 1 ∧
    ((torusLevelSet p n a (2 * M)).card : ℝ) ≤
      4 * (p : ℝ) * (rademacherSignedSumCount p n k a : ℝ) /
        ((2 : ℝ) ^ (2 * k) * (n : ℝ) ^ (2 * k)) :=
  ⟨card_torusLevelSet_le_of_le_two_mul hM ht0 htM
      (card_torusLevelSet_two_mul_lt_prime hp2 ha (by linarith)),
    card_torusLevelSet_two_mul_le hM hkM⟩

end TorusLevelSets

/-! ### 2. Finite-field `μ`-lazy Halász inequality -/

section FiniteFieldHalasz

private lemma two_mul_torusDist_le_abs_sin_pi (y : ℝ) :
    2 * torusDist y ≤ |Real.sin (Real.pi * y)| := by
  let d : ℝ := y - round y
  have hd_abs : |d| = torusDist y := (torusDist_def y).symm
  have hd_le : |d| ≤ 1 / 2 := hd_abs.symm ▸ torusDist_le_half y
  have hjordan := Real.mul_le_sin (by positivity)
    (by nlinarith [Real.pi_pos] : Real.pi * |d| ≤ Real.pi / 2)
  have hper : |Real.sin (Real.pi * y)| = Real.sin (Real.pi * |d|) := by
    have hy : Real.pi * y = Real.pi * d + (round y : ℝ) * Real.pi := by simp [d]; ring
    rw [hy, Real.sin_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
    rcases le_total 0 d with hd0 | hd0
    · rw [abs_of_nonneg hd0]
      exact abs_of_nonneg ((by positivity : 0 ≤ 2 / Real.pi * (Real.pi * d)).trans
        (by simpa [abs_of_nonneg hd0] using hjordan))
    · rw [abs_of_nonpos hd0]
      have hmd : 0 ≤ -d := neg_nonneg.mpr hd0
      have hsin_nn : 0 ≤ Real.sin (Real.pi * -d) :=
        (by positivity : 0 ≤ 2 / Real.pi * (Real.pi * -d)).trans
          (by simpa [abs_of_nonpos hd0] using hjordan)
      rw [show Real.pi * d = -(Real.pi * -d) by ring, Real.sin_neg, abs_neg,
        abs_of_nonneg hsin_nn]
  have heq : 2 / Real.pi * (Real.pi * |d|) = 2 * torusDist y := by
    rw [← hd_abs]; field_simp [Real.pi_pos.ne']
  rw [hper, ← heq]; exact hjordan

private lemma lazy_cos_two_pi_bounds {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1 / 2) (y : ℝ) :
    0 ≤ 1 - μ + μ * Real.cos (2 * Real.pi * y) ∧
      1 - μ + μ * Real.cos (2 * Real.pi * y) ≤ Real.exp (-8 * μ * torusDist y ^ 2) := by
  have hcos_ge := Real.neg_one_le_cos (2 * Real.pi * y)
  have hsin_ge : 4 * torusDist y ^ 2 ≤ Real.sin (Real.pi * y) ^ 2 := by
    calc 4 * torusDist y ^ 2 = (2 * torusDist y) ^ 2 := by ring
      _ ≤ |Real.sin (Real.pi * y)| ^ 2 :=
          pow_le_pow_left₀ (mul_nonneg zero_le_two (torusDist_nonneg y))
            (two_mul_torusDist_le_abs_sin_pi y) 2
      _ = Real.sin (Real.pi * y) ^ 2 := sq_abs _
  have hcos_le : Real.cos (2 * Real.pi * y) ≤ 1 - 8 * torusDist y ^ 2 := by
    rw [show 2 * Real.pi * y = 2 * (Real.pi * y) by ring, Real.cos_two_mul]
    linarith [Real.sin_sq_add_cos_sq (Real.pi * y)]
  have h1 : 1 - μ + μ * Real.cos (2 * Real.pi * y) ≤ 1 - 8 * μ * torusDist y ^ 2 := by nlinarith
  exact ⟨by nlinarith, h1.trans (by linarith [Real.add_one_le_exp (-8 * μ * torusDist y ^ 2)])⟩

private lemma norm_integral_cexp_zmod_lazyRV_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p n : ℕ} [NeZero p] {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1 / 2)
    {ξ : Fin n → Ω → ℝ} (hindep : iIndepFun ξ P) (hξ : ∀ j, IsLazyRV (ξ j) P μ)
    (a : Fin n → ZMod p) (r : ZMod p) :
    ‖∫ ω, Complex.exp (2 * Real.pi * Complex.I *
        (((r * ∑ j : Fin n, (Int.cast (round (ξ j ω)) : ZMod p) * a j).val : ℝ) / (p : ℝ))) ∂P‖ ≤
      Real.exp (-8 * μ * ∑ j : Fin n, torusDist (((r * a j).val : ℝ) / (p : ℝ)) ^ 2) := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hae_eq :
      (fun ω ↦ Complex.exp (2 * Real.pi * Complex.I *
        (((r * ∑ j : Fin n, (Int.cast (round (ξ j ω)) : ZMod p) * a j).val : ℝ) / (p : ℝ)))) =ᵐ[P]
      (fun ω ↦ ∏ j : Fin n,
        Complex.exp (Complex.I * ((2 * Real.pi * (((r * a j).val : ℝ) / (p : ℝ)) : ℝ) : ℂ) *
          (ξ j ω : ℂ))) := by
    filter_upwards [ae_all_iff.mpr fun j ↦ (hξ j).ae_mem] with ω hω
    have hmul_sum : r * ∑ j : Fin n, (Int.cast (round (ξ j ω)) : ZMod p) * a j =
        ∑ j : Fin n, (Int.cast (round (ξ j ω)) : ZMod p) * (r * a j) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hind_s (s : Finset (Fin n)) :
        Complex.exp (2 * Real.pi * Complex.I *
            (((∑ j ∈ s, (Int.cast (round (ξ j ω)) : ZMod p) * (r * a j)).val : ℝ) / (p : ℝ))) =
          ∏ j ∈ s, Complex.exp (2 * Real.pi * Complex.I *
            ((((Int.cast (round (ξ j ω)) : ZMod p) * (r * a j)).val : ℝ) / (p : ℝ))) := by
      classical
      induction s using Finset.induction with
      | empty => simp
      | @insert j s hj ih => rw [Finset.sum_insert hj, Finset.prod_insert hj, cexp_zmod_add, ih]
    rw [hmul_sum, hind_s Finset.univ]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [cexp_zmod_intCast_mul (round (ξ j ω)) (r * a j)]
    have hround : (round (ξ j ω) : ℝ) = ξ j ω := by
      rcases hω j with h1 | h0 | h1
      · rw [h1, show (-1 : ℝ) = ((-1 : ℤ) : ℝ) by norm_num, round_intCast]
      · rw [h0, show (0 : ℝ) = ((0 : ℤ) : ℝ) by norm_num, round_intCast]
      · rw [h1, show (1 : ℝ) = ((1 : ℤ) : ℝ) by norm_num, round_intCast]
    rw [hround]; congr 1; push_cast; ring
  rw [integral_congr_ae hae_eq, hindep.integral_fun_prod_comp
    (fun j ↦ (hξ j).measurable.aemeasurable) fun j ↦ (by fun_prop : Continuous fun x : ℝ ↦
      Complex.exp (Complex.I * ((2 * Real.pi * (((r * a j).val : ℝ) / (p : ℝ)) : ℝ) : ℂ) *
        (x : ℂ))).aestronglyMeasurable, norm_prod]
  have hterm (j : Fin n) :
      ‖∫ ω, Complex.exp (Complex.I * ((2 * Real.pi * (((r * a j).val : ℝ) / (p : ℝ)) : ℝ) : ℂ) *
          (ξ j ω : ℂ)) ∂P‖ ≤
        Real.exp (-8 * μ * torusDist (((r * a j).val : ℝ) / (p : ℝ)) ^ 2) := by
    rw [(hξ j).charFun_eq (2 * Real.pi * (((r * a j).val : ℝ) / (p : ℝ))),
      Complex.norm_real, Real.norm_eq_abs]
    have hb := lazy_cos_two_pi_bounds hμ0 hμ1 (((r * a j).val : ℝ) / (p : ℝ))
    rw [abs_of_nonneg hb.1]; exact hb.2
  calc ∏ j : Fin n, ‖∫ ω, Complex.exp (Complex.I *
        ((2 * Real.pi * (((r * a j).val : ℝ) / (p : ℝ)) : ℝ) : ℂ) * (ξ j ω : ℂ)) ∂P‖
      ≤ ∏ j : Fin n, Real.exp (-8 * μ * torusDist (((r * a j).val : ℝ) / (p : ℝ)) ^ 2) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun j _ ↦ hterm j
    _ = Real.exp (-8 * μ * ∑ j : Fin n, torusDist (((r * a j).val : ℝ) / (p : ℝ)) ^ 2) := by
        rw [← Real.exp_sum, Finset.mul_sum]

private lemma geom_half_sum_le_two (m : ℕ) : ∑ i ∈ Finset.range m, (1 / 2 : ℝ) ^ i ≤ 2 := by
  rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
  have h_eq : ((1 / 2 : ℝ) ^ m - 1) / (1 / 2 - 1) = 2 - 2 * (1 / 2 : ℝ) ^ m := by ring
  have hnonneg : 0 ≤ (1 / 2 : ℝ) ^ m := by positivity
  linarith

private lemma sum_range_inv_sqrt_two_le :
    ∀ N : ℕ, ∑ j ∈ Finset.range N, (1 / Real.sqrt 2) ^ j ≤ 7 / 2
  | 0 => by simp; norm_num
  | 1 => by simp; norm_num
  | N + 2 => by
    have ih := sum_range_inv_sqrt_two_le N
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    have hsq : (1 / Real.sqrt 2) ^ 2 = (1 / 2 : ℝ) := by
      rw [one_div_pow, Real.sq_sqrt zero_le_two]
    have hpull : ∑ k ∈ Finset.range N, (1 / Real.sqrt 2) ^ (k + 1 + 1) =
        (1 / 2 : ℝ) * ∑ k ∈ Finset.range N, (1 / Real.sqrt 2) ^ k := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [show k + 1 + 1 = 2 + k by omega, pow_add, hsq]
    have hsqrt2 : (4 / 3 : ℝ) ≤ Real.sqrt 2 := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    have h1 : 1 / Real.sqrt 2 ≤ 3 / 4 := by
      rw [div_le_div_iff₀ (Real.sqrt_pos.mpr zero_lt_two) (by norm_num)]; linarith
    rw [hpull]; simp only [pow_zero]; linarith

private lemma sum_dyadic_rpow_exp_le {C : ℝ} (hC : 0 < C) (L : ℕ) :
    ∑ m ∈ Finset.range (L + 1), (2 : ℝ) ^ (-(m : ℝ) / 2) * Real.exp (-C / (2 : ℝ) ^ m) ≤
      (4 * Real.sqrt 2) / Real.sqrt C := by
  have hsqrtC : 0 < Real.sqrt C := Real.sqrt_pos.mpr hC
  let u (m : ℕ) : ℝ := Real.sqrt (C / (2 : ℝ) ^ m)
  have hu_pos (m : ℕ) : 0 < u m := Real.sqrt_pos.mpr (div_pos hC (pow_pos zero_lt_two m))
  have hu_sq (m : ℕ) : u m ^ 2 = C / (2 : ℝ) ^ m :=
    Real.sq_sqrt (div_nonneg hC.le (pow_nonneg zero_le_two m))
  have hrpow_eq (m : ℕ) : (2 : ℝ) ^ (-(m : ℝ) / 2) = u m / Real.sqrt C := by
    rw [eq_div_iff hsqrtC.ne']
    have h1 : (2 : ℝ) ^ (-(m : ℝ) / 2) = 1 / Real.sqrt ((2 : ℝ) ^ m) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (2 : ℝ) m, ← Real.rpow_mul zero_le_two,
        one_div, ← Real.rpow_neg zero_le_two]; congr 1; ring
    rw [h1, one_div_mul_eq_div]; exact (Real.sqrt_div hC.le _).symm
  have hu_succ (m : ℕ) : u (m + 1) = u m / Real.sqrt 2 := by
    rw [eq_div_iff (Real.sqrt_ne_zero'.mpr zero_lt_two), ← Real.sqrt_mul (by positivity)]
    congr 1; rw [pow_succ]; field_simp
  let k₀ : ℕ := Nat.clog 2 ⌈C⌉₊
  have hk₀_ge : C ≤ (2 : ℝ) ^ k₀ :=
    (Nat.le_ceil C).trans (by exact_mod_cast Nat.le_pow_clog (by norm_num) ⌈C⌉₊)
  have htail_sum : ∑ m ∈ Finset.Ico k₀ (L + 1), u m * Real.exp (-u m ^ 2) ≤ 7 / 2 := by
    by_cases hle : k₀ ≤ L + 1
    · have hu_k₀ : u k₀ ≤ 1 := by
        rw [Real.sqrt_le_one]; exact (div_le_one (pow_pos zero_lt_two k₀)).mpr hk₀_ge
      have hu_shift (j : ℕ) : u (k₀ + j) ≤ (1 / Real.sqrt 2) ^ j := by
        induction j with
        | zero => simpa using hu_k₀
        | succ j ih =>
          rw [← Nat.add_assoc, hu_succ, div_eq_mul_one_div, pow_succ]
          exact mul_le_mul_of_nonneg_right ih (by positivity)
      calc ∑ m ∈ Finset.Ico k₀ (L + 1), u m * Real.exp (-u m ^ 2)
          ≤ ∑ m ∈ Finset.Ico k₀ (L + 1), u m := Finset.sum_le_sum fun m _ ↦
            mul_le_of_le_one_right (hu_pos m).le
              (Real.exp_le_one_iff.mpr (by nlinarith [hu_pos m]))
        _ = ∑ j ∈ Finset.range (L + 1 - k₀), u (k₀ + j) :=
            Finset.sum_bij (fun m _ ↦ m - k₀)
              (fun m hm ↦ Finset.mem_range.mpr (by simp only [Finset.mem_Ico] at hm; omega))
              (fun m₁ hm₁ m₂ hm₂ h ↦ by simp only [Finset.mem_Ico] at hm₁ hm₂; omega)
              (fun j hj ↦ ⟨k₀ + j, Finset.mem_Ico.mpr
                ⟨by omega, by simp only [Finset.mem_range] at hj; omega⟩, by omega⟩)
              (fun m hm ↦ by simp only [Finset.mem_Ico] at hm; rw [Nat.add_sub_of_le hm.1])
        _ ≤ ∑ j ∈ Finset.range (L + 1 - k₀), (1 / Real.sqrt 2) ^ j :=
            Finset.sum_le_sum fun j _ ↦ hu_shift j
        _ ≤ 7 / 2 := sum_range_inv_sqrt_two_le _
    · rw [Finset.Ico_eq_empty_of_le (by omega), Finset.sum_empty]; norm_num
  have hhead_sum : ∑ m ∈ Finset.range k₀, u m * Real.exp (-u m ^ 2) ≤ 8 / 5 := by
    rcases eq_or_ne k₀ 0 with hk₀0 | hk₀_pos
    · simp [hk₀0]; norm_num
    · have hk₀1 : 1 ≤ k₀ := by omega
      have hceil_gt1 : 1 < ⌈C⌉₊ := by
        by_contra hle1; push Not at hle1
        have : k₀ = 0 := by simp [k₀, Nat.clog_of_right_le_one hle1]
        omega
      have hk₀_lt : (2 : ℝ) ^ (k₀ - 1) < C := by
        have hlt_ceil : 2 ^ (k₀ - 1) < ⌈C⌉₊ := Nat.pow_pred_clog_lt_self 2 hceil_gt1
        by_contra hgeC; push Not at hgeC
        have hceil_le : ⌈C⌉₊ ≤ 2 ^ (k₀ - 1) := Nat.ceil_le.mpr (by exact_mod_cast hgeC)
        omega
      have hu_back (j : ℕ) (hj : j ≤ k₀ - 1) : (Real.sqrt 2) ^ j ≤ u (k₀ - 1 - j) := by
        induction j with
        | zero =>
          simp only [pow_zero, Nat.sub_zero, u]
          rw [Real.one_le_sqrt, one_le_div (pow_pos zero_lt_two _)]; exact hk₀_lt.le
        | succ j ih =>
          have hsub_eq : k₀ - 1 - j = (k₀ - 1 - (j + 1)) + 1 := by omega
          have hstep : u (k₀ - 1 - j) * Real.sqrt 2 = u (k₀ - 1 - (j + 1)) := by
            have h := hu_succ (k₀ - 1 - (j + 1)); rw [← hsub_eq] at h
            exact ((div_eq_iff (Real.sqrt_ne_zero'.mpr zero_lt_two)).mp h.symm).symm
          rw [pow_succ, ← hstep]
          exact mul_le_mul_of_nonneg_right (ih (by omega)) (Real.sqrt_nonneg 2)
      have hterm_poly (x : ℝ) (hx : 0 < x) : x * Real.exp (-x ^ 2) ≤ (4 / 5 : ℝ) / x ^ 2 := by
        have htaylor : 1 + x ^ 2 + x ^ 4 / 2 ≤ Real.exp (x ^ 2) := by
          have hs := Real.sum_le_exp_of_nonneg (sq_nonneg x) 3
          simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
            Nat.cast_one, pow_zero, div_one, pow_one] at hs
          linarith
        have hpoly : (5 / 4 : ℝ) * x ^ 3 ≤ 1 + x ^ 2 + x ^ 4 / 2 := by
          nlinarith [sq_nonneg (x * (4 * x - 5))]
        rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) (pow_pos hx 2)]
        have hx3 : x * x ^ 2 = x ^ 3 := by ring
        nlinarith [hx3]
      calc ∑ m ∈ Finset.range k₀, u m * Real.exp (-u m ^ 2)
          = ∑ j ∈ Finset.range k₀, u (k₀ - 1 - j) * Real.exp (-u (k₀ - 1 - j) ^ 2) :=
            Finset.sum_bij (fun m _ ↦ k₀ - 1 - m)
              (fun m hm ↦ Finset.mem_range.mpr (by simp only [Finset.mem_range] at hm; omega))
              (fun m₁ hm₁ m₂ hm₂ h ↦ by simp only [Finset.mem_range] at hm₁ hm₂; omega)
              (fun j hj ↦ ⟨k₀ - 1 - j, Finset.mem_range.mpr
                (by simp only [Finset.mem_range] at hj; omega),
                by simp only [Finset.mem_range] at hj; omega⟩)
              (fun m hm ↦ by
                have hsub : k₀ - 1 - (k₀ - 1 - m) = m := by
                  simp only [Finset.mem_range] at hm; omega
                rw [hsub])
        _ ≤ ∑ j ∈ Finset.range k₀, (4 / 5 : ℝ) / u (k₀ - 1 - j) ^ 2 :=
            Finset.sum_le_sum fun j _ ↦ hterm_poly _ (hu_pos _)
        _ ≤ ∑ j ∈ Finset.range k₀, (4 / 5 : ℝ) * (1 / 2 : ℝ) ^ j := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            have hj_le : j ≤ k₀ - 1 := by simp only [Finset.mem_range] at hj; omega
            have hpow_ge : (2 : ℝ) ^ j ≤ u (k₀ - 1 - j) ^ 2 := by
              calc (2 : ℝ) ^ j = ((Real.sqrt 2) ^ j) ^ 2 := by
                    rw [← pow_mul, mul_comm j 2, pow_mul, Real.sq_sqrt zero_le_two]
                _ ≤ u (k₀ - 1 - j) ^ 2 := pow_le_pow_left₀ (by positivity) (hu_back j hj_le) 2
            rw [one_div_pow, ← div_eq_mul_one_div]
            exact div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 4 / 5)
              (pow_pos zero_lt_two j) hpow_ge
        _ = (4 / 5 : ℝ) * ∑ j ∈ Finset.range k₀, (1 / 2 : ℝ) ^ j := by rw [← Finset.mul_sum]
        _ ≤ 8 / 5 := by linarith [geom_half_sum_le_two k₀]
  have hsum_all : ∑ m ∈ Finset.range (L + 1), u m * Real.exp (-u m ^ 2) ≤ 4 * Real.sqrt 2 := by
    have hsplit : ∑ m ∈ Finset.range (L + 1), u m * Real.exp (-u m ^ 2) ≤
        (∑ m ∈ Finset.range k₀, u m * Real.exp (-u m ^ 2)) +
          ∑ m ∈ Finset.Ico k₀ (L + 1), u m * Real.exp (-u m ^ 2) := by
      by_cases hle : k₀ ≤ L + 1
      · rw [← Finset.sum_range_add_sum_Ico _ hle]
      · rw [Finset.Ico_eq_empty_of_le (by omega), Finset.sum_empty, add_zero]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun _ _ _ ↦
          by positivity
    have h51 : (51 / 10 : ℝ) ≤ 4 * Real.sqrt 2 := by
      have hsq : ((51 / 10 : ℝ)) ^ 2 ≤ (4 * Real.sqrt 2) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt zero_le_two]; norm_num
      nlinarith [Real.sqrt_nonneg 2]
    linarith
  calc ∑ m ∈ Finset.range (L + 1), (2 : ℝ) ^ (-(m : ℝ) / 2) * Real.exp (-C / (2 : ℝ) ^ m)
      = (1 / Real.sqrt C) * ∑ m ∈ Finset.range (L + 1), u m * Real.exp (-u m ^ 2) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_; rw [hrpow_eq, hu_sq]; ring_nf
    _ ≤ (4 * Real.sqrt 2) / Real.sqrt C := by
        rw [one_div_mul_eq_div]; exact div_le_div_of_nonneg_right hsum_all hsqrtC.le

private lemma sum_biUnion_le_of_nonneg {α β : Type*} [DecidableEq β]
    {s : Finset α} {t : α → Finset β} {f : β → ℝ} (hf : ∀ b, 0 ≤ f b) :
    ∑ b ∈ s.biUnion t, f b ≤ ∑ a ∈ s, ∑ b ∈ t a, f b := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hnn : 0 ≤ ∑ b ∈ t a ∩ s.biUnion t, f b := Finset.sum_nonneg fun b _ ↦ hf b
    linarith [Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)]

private lemma integrable_finset_sum_complex {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℂ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma integral_finset_sum_complex {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℂ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    ∫ ω, ∑ i ∈ s, f i ω ∂P = ∑ i ∈ s, ∫ ω, f i ω ∂P := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    rw [integral_add (hf i (Finset.mem_insert_self i s))
        (integrable_finset_sum_complex s fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)),
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

private lemma prob_zmod_sum_eq_fourier_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p n : ℕ} [Fact (Nat.Prime p)] {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1 / 2)
    {ξ : Fin n → Ω → ℝ} (hindep : iIndepFun ξ P) (hξ : ∀ j, IsLazyRV (ξ j) P μ)
    (a : Fin n → ZMod p) (q : ZMod p) :
    P.real {ω | ∑ j : Fin n, (Int.cast (round (ξ j ω)) : ZMod p) * a j = q} ≤
      1 / (p : ℝ) + (1 / (p : ℝ)) * ∑ r ∈ Finset.univ.erase 0,
        Real.exp (-8 * μ * ∑ j : Fin n, torusDist (((r * a j).val : ℝ) / (p : ℝ)) ^ 2) := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hp : p.Prime := Fact.out
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  let S (ω : Ω) : ZMod p := ∑ j : Fin n, (Int.cast (round (ξ j ω)) : ZMod p) * a j
  have hS_meas : Measurable S := Finset.measurable_sum Finset.univ fun j _ ↦ by
    have hround_meas : Measurable (fun ω ↦ round (ξ j ω)) := by
      have heq : (fun ω ↦ round (ξ j ω)) = (fun ω ↦ ⌊ξ j ω + 1 / 2⌋) := funext fun ω ↦ round_eq _
      rw [heq]
      exact (Monotone.measurable Int.floor_mono).comp
        ((measurable_id.add measurable_const).comp (hξ j).measurable)
    exact ((measurable_of_countable _).comp hround_meas).mul measurable_const
  have hind_id (ω : Ω) :
      ((({ω | S ω = q}.indicator (fun _ ↦ (1 : ℝ)) ω : ℝ)) : ℂ) =
        (1 / (p : ℂ)) * ∑ r : ZMod p,
          Complex.exp (-2 * Real.pi * Complex.I * (((r * q).val : ℝ) / (p : ℝ))) *
            Complex.exp (2 * Real.pi * Complex.I * (((r * S ω).val : ℝ) / (p : ℝ))) := by
    have hsum_r :
        (∑ r : ZMod p,
          Complex.exp (-2 * Real.pi * Complex.I * (((r * q).val : ℝ) / (p : ℝ))) *
            Complex.exp (2 * Real.pi * Complex.I * (((r * S ω).val : ℝ) / (p : ℝ)))) =
          ∑ r : ZMod p,
            Complex.exp (2 * Real.pi * Complex.I * (((r * (S ω - q)).val : ℝ) / (p : ℝ))) := by
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [show r * (S ω - q) = r * S ω + (-1 : ZMod p) * (r * q) by ring, cexp_zmod_add]
      have hneg := cexp_zmod_intCast_mul (-1) (r * q)
      simp only [Int.cast_neg, Int.cast_one] at hneg
      rw [hneg, mul_comm]; congr 1
      have harg : 2 * Real.pi * Complex.I * ((-1 : ℝ) * (((r * q).val : ℝ) / (p : ℝ))) =
          -2 * Real.pi * Complex.I * (((r * q).val : ℝ) / (p : ℝ)) := by push_cast; ring
      rw [harg]
    rw [hsum_r, sum_zmod_cexp_eq_ite]
    by_cases hSq : S ω = q
    · have hsub0 : S ω - q = 0 := sub_eq_zero.mpr hSq
      simp [hSq]
    · have hsub_ne : S ω - q ≠ 0 := sub_ne_zero.mpr hSq
      simp [hSq, hsub_ne]
  have hint_ind :
      ((P.real {ω | S ω = q} : ℝ) : ℂ) =
        ∫ ω, ((({ω | S ω = q}.indicator (fun _ ↦ (1 : ℝ)) ω : ℝ)) : ℂ) ∂P := by
    have hmeas_eq : MeasurableSet {ω | S ω = q} := measurableSet_eq_fun hS_meas measurable_const
    rw [integral_complex_ofReal, integral_indicator hmeas_eq,
      setIntegral_const, smul_eq_mul, mul_one, Measure.real]
  have hint_swap :
      (∫ ω, (1 / (p : ℂ)) * ∑ r : ZMod p,
        Complex.exp (-2 * Real.pi * Complex.I * (((r * q).val : ℝ) / (p : ℝ))) *
          Complex.exp (2 * Real.pi * Complex.I * (((r * S ω).val : ℝ) / (p : ℝ))) ∂P) =
        (1 / (p : ℂ)) * ∑ r : ZMod p,
          Complex.exp (-2 * Real.pi * Complex.I * (((r * q).val : ℝ) / (p : ℝ))) *
            ∫ ω, Complex.exp (2 * Real.pi * Complex.I * (((r * S ω).val : ℝ) / (p : ℝ))) ∂P := by
    rw [integral_const_mul, integral_finset_sum_complex]
    · congr 1; exact Finset.sum_congr rfl fun r _ ↦ integral_const_mul _ _
    · intro r _
      refine Integrable.of_bound ?_ 1 (ae_of_all _ fun ω ↦ ?_)
      · exact ((measurable_of_countable (fun s : ZMod p ↦
          Complex.exp (-2 * Real.pi * Complex.I * (((r * q).val : ℝ) / (p : ℝ))) *
            Complex.exp (2 * Real.pi * Complex.I * (((r * s).val : ℝ) / (p : ℝ))))).comp
          hS_meas).aestronglyMeasurable
      · rw [norm_mul]
        have h1 :
            ‖Complex.exp (-2 * Real.pi * Complex.I * (((r * q).val : ℝ) / (p : ℝ)))‖ = 1 := by
          rw [show -2 * Real.pi * Complex.I * (((r * q).val : ℝ) / (p : ℝ)) =
              ((-2 * Real.pi * (((r * q).val : ℝ) / (p : ℝ)) : ℝ) : ℂ) * Complex.I by
            push_cast; ring, Complex.norm_exp_ofReal_mul_I]
        have h2 :
            ‖Complex.exp (2 * Real.pi * Complex.I * (((r * S ω).val : ℝ) / (p : ℝ)))‖ = 1 := by
          rw [show 2 * Real.pi * Complex.I * (((r * S ω).val : ℝ) / (p : ℝ)) =
              ((2 * Real.pi * (((r * S ω).val : ℝ) / (p : ℝ)) : ℝ) : ℂ) * Complex.I by
            push_cast; ring, Complex.norm_exp_ofReal_mul_I]
        rw [h1, h2, one_mul]
  have hre := congrArg Complex.re
    (hint_ind.trans ((integral_congr_ae (ae_of_all _ hind_id)).trans hint_swap))
  simp only [Complex.ofReal_re] at hre
  have hsplit_zero :
      ((1 / (p : ℂ)) * ∑ r : ZMod p,
        Complex.exp (-2 * Real.pi * Complex.I * (((r * q).val : ℝ) / (p : ℝ))) *
          ∫ ω, Complex.exp
            (2 * Real.pi * Complex.I * (((r * S ω).val : ℝ) / (p : ℝ))) ∂P).re =
        1 / (p : ℝ) + (1 / (p : ℝ)) * ∑ r ∈ Finset.univ.erase 0,
          (Complex.exp (-2 * Real.pi * Complex.I * (((r * q).val : ℝ) / (p : ℝ))) *
            ∫ ω, Complex.exp
              (2 * Real.pi * Complex.I * (((r * S ω).val : ℝ) / (p : ℝ))) ∂P).re := by
    have hp_real : (1 / (p : ℂ)) = ((1 / (p : ℝ) : ℝ) : ℂ) := by push_cast; rfl
    rw [hp_real, Complex.re_ofReal_mul, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p)),
      Complex.add_re, Complex.re_sum, mul_add]
    congr 1; simp
  rw [hre, hsplit_zero]; gcongr with r _
  have hnorm1 : ‖Complex.exp (-2 * Real.pi * Complex.I * (((r * q).val : ℝ) / (p : ℝ)))‖ = 1 := by
    rw [show -2 * Real.pi * Complex.I * (((r * q).val : ℝ) / (p : ℝ)) =
      ((-2 * Real.pi * (((r * q).val : ℝ) / (p : ℝ)) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  calc (Complex.exp (-2 * Real.pi * Complex.I * (((r * q).val : ℝ) / (p : ℝ))) *
          ∫ ω, Complex.exp (2 * Real.pi * Complex.I * (((r * S ω).val : ℝ) / (p : ℝ))) ∂P).re
      ≤ ‖Complex.exp (-2 * Real.pi * Complex.I * (((r * q).val : ℝ) / (p : ℝ))) *
          ∫ ω, Complex.exp (2 * Real.pi * Complex.I * (((r * S ω).val : ℝ) / (p : ℝ))) ∂P‖ :=
        Complex.re_le_norm _
    _ = ‖∫ ω, Complex.exp (2 * Real.pi * Complex.I * (((r * S ω).val : ℝ) / (p : ℝ))) ∂P‖ := by
        rw [norm_mul, hnorm1, one_mul]
    _ ≤ Real.exp (-8 * μ * ∑ j : Fin n, torusDist (((r * a j).val : ℝ) / (p : ℝ)) ^ 2) :=
        norm_integral_cexp_zmod_lazyRV_le hμ0 hμ1 hindep hξ a r

private lemma sum_torusLevelSet_exp_le {p n k : ℕ} [Fact (Nat.Prime p)]
    {μ M : ℝ} (hμ0 : 0 < μ) (hM : 0 < M) {a : Fin n → ZMod p} (ha : a ≠ 0)
    (hB : (torusLevelSet p n a (2 * M)).card < p)
    (hkM : 8 * Real.pi ^ 2 * (k : ℝ) * M ≤ (n : ℝ)) :
    (1 / (p : ℝ)) * ∑ r ∈ (torusLevelSet p n a (2 * M)).erase 0,
        Real.exp (-8 * μ * ∑ j : Fin n, torusDist (((r * a j).val : ℝ) / (p : ℝ)) ^ 2) ≤
      16 * (rademacherSignedSumCount p n k a : ℝ) /
        ((2 : ℝ) ^ (2 * k) * (n : ℝ) ^ (2 * k) * Real.sqrt (μ * M)) := by
  have hp : p.Prime := Fact.out
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  let B := torusLevelSet p n a (2 * M)
  let E (r : ZMod p) : ℝ := ∑ j : Fin n, torusDist (((r * a j).val : ℝ) / (p : ℝ)) ^ 2
  have hE_lower (r : ZMod p) (hr0 : r ≠ 0) : 1 / (p : ℝ) ^ 2 ≤ E r := by
    obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp ha
    have hval_pos : 1 ≤ (r * a j₀).val :=
      Nat.pos_of_ne_zero fun h0 ↦ mul_ne_zero hr0 hj₀ ((ZMod.val_eq_zero _).mp h0)
    have hdist_ge : 1 / (p : ℝ) ≤ torusDist (((r * a j₀).val : ℝ) / (p : ℝ)) := by
      rw [torusDist_def]
      have h1 : (1 : ℝ) ≤ ((r * a j₀).val : ℝ) := by exact_mod_cast hval_pos
      have h2 : ((r * a j₀).val : ℝ) ≤ (p : ℝ) - 1 := by
        have : (((r * a j₀).val : ℝ) + 1) ≤ (p : ℝ) := by
          exact_mod_cast (show (r * a j₀).val + 1 ≤ p by have := ZMod.val_lt (r * a j₀); omega)
        linarith
      let q_int := round (((r * a j₀).val : ℝ) / (p : ℝ))
      rcases le_or_gt q_int 0 with hq0 | hq1
      · have hq0' : (q_int : ℝ) ≤ 0 := Int.cast_nonpos.mpr hq0
        have hpos_val : 1 / (p : ℝ) ≤ ((r * a j₀).val : ℝ) / (p : ℝ) :=
          div_le_div_of_nonneg_right h1 hp_pos.le
        change 1 / (p : ℝ) ≤ |((r * a j₀).val : ℝ) / (p : ℝ) - (q_int : ℝ)|
        rw [abs_of_nonneg (sub_nonneg.mpr (hq0'.trans (by positivity)))]; linarith
      · have hq1' : (1 : ℝ) ≤ (q_int : ℝ) := by exact_mod_cast hq1
        have hlt_one : ((r * a j₀).val : ℝ) / (p : ℝ) ≤ 1 - 1 / (p : ℝ) := by
          rw [le_sub_iff_add_le, ← add_div, div_le_one hp_pos]; linarith
        have hinv_nn : 0 ≤ 1 / (p : ℝ) := by positivity
        change 1 / (p : ℝ) ≤ |((r * a j₀).val : ℝ) / (p : ℝ) - (q_int : ℝ)|
        rw [abs_of_nonpos (sub_nonpos.mpr (hlt_one.trans (by linarith)))]; linarith
    dsimp only [E]
    calc 1 / (p : ℝ) ^ 2 = (1 / (p : ℝ)) ^ 2 := by ring
      _ ≤ torusDist (((r * a j₀).val : ℝ) / (p : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hdist_ge 2
      _ ≤ ∑ j : Fin n, torusDist (((r * a j).val : ℝ) / (p : ℝ)) ^ 2 :=
          Finset.single_le_sum (f := fun j ↦ torusDist (((r * a j).val : ℝ) / (p : ℝ)) ^ 2)
            (fun j _ ↦ sq_nonneg _) (Finset.mem_univ j₀)
  let L : ℕ := ⌈2 * M * (p : ℝ) ^ 2⌉₊ + 1
  let shell (m : ℕ) : Finset (ZMod p) :=
    (torusLevelSet p n a ((2 * M) / (2 : ℝ) ^ m)).erase 0 \
      torusLevelSet p n a ((2 * M) / (2 : ℝ) ^ (m + 1))
  have hB_nz_sub : B.erase 0 ⊆ (Finset.range (L + 1)).biUnion shell := by
    intro r hr; obtain ⟨hr0, hr_B⟩ := Finset.mem_erase.mp hr
    have hEr_le : E r ≤ 2 * M := mem_torusLevelSet_iff.mp hr_B
    have hEr_ge : 1 / (p : ℝ) ^ 2 ≤ E r := hE_lower r hr0
    let S_m := (Finset.range (L + 1)).filter fun m ↦ E r ≤ (2 * M) / (2 : ℝ) ^ m
    have hS_ne : S_m.Nonempty :=
      ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos L), by simpa using hEr_le⟩⟩
    let m := S_m.max' hS_ne
    have hm_mem : m ∈ S_m := Finset.max'_mem S_m hS_ne
    have hm_range : m ∈ Finset.range (L + 1) := (Finset.mem_filter.mp hm_mem).1
    have hm_le : E r ≤ (2 * M) / (2 : ℝ) ^ m := (Finset.mem_filter.mp hm_mem).2
    have hm_lt_L : m < L := by
      by_contra hge; push Not at hge
      have hm_eq : m = L := by have := Finset.mem_range.mp hm_range; omega
      have hpow_gt : 2 * M * (p : ℝ) ^ 2 < (2 : ℝ) ^ L := by
        have hceil := Nat.le_ceil (2 * M * (p : ℝ) ^ 2)
        have hpow_ge : (L : ℝ) ≤ (2 : ℝ) ^ L := by exact_mod_cast (Nat.lt_two_pow_self (n := L)).le
        have hL_cast : (L : ℝ) = (⌈2 * M * (p : ℝ) ^ 2⌉₊ : ℝ) + 1 := by simp [L]
        linarith
      have hcontra : (2 * M) / (2 : ℝ) ^ L < 1 / (p : ℝ) ^ 2 := by
        rw [div_lt_div_iff₀ (pow_pos zero_lt_two L) (sq_pos_of_pos hp_pos)]; linarith
      rw [hm_eq] at hm_le; linarith
    have hm1_not : ¬ E r ≤ (2 * M) / (2 : ℝ) ^ (m + 1) := fun hle1 ↦ by
      have := Finset.le_max' S_m (m + 1)
        (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hle1⟩)
      omega
    exact Finset.mem_biUnion.mpr ⟨m, hm_range, Finset.mem_sdiff.mpr
      ⟨Finset.mem_erase.mpr ⟨hr0, mem_torusLevelSet_iff.mpr hm_le⟩,
        by rw [mem_torusLevelSet_iff]; exact hm1_not⟩⟩
  have hshell_bound (m : ℕ) :
      ∑ r ∈ shell m, Real.exp (-8 * μ * E r) ≤
        2 * (2 : ℝ) ^ (-(m : ℝ) / 2) * (B.card : ℝ) * Real.exp (-(8 * μ * M) / (2 : ℝ) ^ m) := by
    have hshell_card : ((shell m).card : ℝ) ≤ 2 * (2 : ℝ) ^ (-(m : ℝ) / 2) * (B.card : ℝ) := by
      let T_m := torusLevelSet p n a ((2 * M) / (2 : ℝ) ^ m)
      have h0_mem : (0 : ZMod p) ∈ T_m := zero_mem_torusLevelSet (by positivity)
      have hcard_le1 : ((shell m).card : ℝ) ≤ (T_m.card : ℝ) - 1 := by
        have h1 : (shell m).card ≤ (T_m.erase 0).card := Finset.card_le_card Finset.sdiff_subset
        rw [Finset.card_erase_of_mem h0_mem] at h1
        have hT1 : 1 ≤ T_m.card := Finset.card_pos.mpr ⟨0, h0_mem⟩
        have h2 : ((shell m).card : ℝ) ≤ ((T_m.card - 1 : ℕ) : ℝ) := by exact_mod_cast h1
        rw [Nat.cast_sub hT1, Nat.cast_one] at h2; exact h2
      have hcd := card_torusLevelSet_le_of_le_two_mul hM (t := (2 * M) / (2 : ℝ) ^ m)
        (by positivity) (div_le_self (by positivity) (one_le_pow₀ one_le_two)) hB
      change (T_m.card : ℝ) ≤ Real.sqrt (2 * ((2 * M) / (2 : ℝ) ^ m) / M) * (B.card : ℝ) + 1 at hcd
      have hsqrt_eq :
          Real.sqrt (2 * ((2 * M) / (2 : ℝ) ^ m) / M) = 2 * (2 : ℝ) ^ (-(m : ℝ) / 2) := by
        have harg : 2 * ((2 * M) / (2 : ℝ) ^ m) / M = 4 * (2 : ℝ) ^ (-(m : ℝ)) := by
          rw [Real.rpow_neg zero_le_two, Real.rpow_natCast]; field_simp [hM.ne']; ring
        rw [harg, Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
          Real.sqrt_sq zero_le_two, Real.sqrt_eq_rpow, ← Real.rpow_mul zero_le_two,
          show -(m : ℝ) * (1 / 2) = -(m : ℝ) / 2 by ring]
      rw [hsqrt_eq] at hcd; linarith
    have hterm_shell (r : ZMod p) (hr : r ∈ shell m) :
        Real.exp (-8 * μ * E r) ≤ Real.exp (-(8 * μ * M) / (2 : ℝ) ^ m) := by
      have hnot := (Finset.mem_sdiff.mp hr).2; rw [mem_torusLevelSet_iff] at hnot; push Not at hnot
      change (2 * M) / (2 : ℝ) ^ (m + 1) < E r at hnot
      refine Real.exp_le_exp.mpr ?_
      have hmul : 2 * M < E r * (2 : ℝ) ^ (m + 1) :=
        (div_lt_iff₀ (pow_pos zero_lt_two (m + 1))).mp hnot
      rw [pow_succ' 2 m] at hmul
      have h1 : (8 * μ * M) / (2 : ℝ) ^ m ≤ 8 * μ * E r := by
        rw [div_le_iff₀ (pow_pos zero_lt_two m)]; nlinarith
      rw [neg_div]; linarith
    calc ∑ r ∈ shell m, Real.exp (-8 * μ * E r)
        ≤ ∑ _r ∈ shell m, Real.exp (-(8 * μ * M) / (2 : ℝ) ^ m) := Finset.sum_le_sum hterm_shell
      _ = ((shell m).card : ℝ) * Real.exp (-(8 * μ * M) / (2 : ℝ) ^ m) := by simp
      _ ≤ 2 * (2 : ℝ) ^ (-(m : ℝ) / 2) * (B.card : ℝ) *
            Real.exp (-(8 * μ * M) / (2 : ℝ) ^ m) := by gcongr
  have hsum_shells : ∑ r ∈ B.erase 0, Real.exp (-8 * μ * E r) ≤
      ∑ m ∈ Finset.range (L + 1), ∑ r ∈ shell m, Real.exp (-8 * μ * E r) :=
    (Finset.sum_le_sum_of_subset_of_nonneg hB_nz_sub fun _ _ _ ↦ Real.exp_nonneg _).trans
      (sum_biUnion_le_of_nonneg fun _ ↦ Real.exp_nonneg _)
  have hdyad := sum_dyadic_rpow_exp_le (C := 8 * μ * M) (by positivity) L
  have hkM' : 4 * Real.pi ^ 2 * (k : ℝ) * (2 * M) ≤ (n : ℝ) :=
    (show 4 * Real.pi ^ 2 * (k : ℝ) * (2 * M) = 8 * Real.pi ^ 2 * (k : ℝ) * M by ring).symm ▸ hkM
  have hB_fourier := card_torusLevelSet_le_fourier (p := p) (n := n) (k := k) (a := a)
    (u := 2 * M) (by positivity) hkM'
  have hsqrt8 : Real.sqrt (8 * μ * M) = 2 * Real.sqrt 2 * Real.sqrt (μ * M) := by
    rw [show 8 * μ * M = 2 ^ 2 * 2 * (μ * M) by ring, Real.sqrt_mul (by positivity),
      Real.sqrt_mul (by positivity), Real.sqrt_sq zero_le_two]
  have hdyad_simp : (4 * Real.sqrt 2) / Real.sqrt (8 * μ * M) = 2 / Real.sqrt (μ * M) := by
    rw [hsqrt8]
    have h2ne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr zero_lt_two
    have hμMne : Real.sqrt (μ * M) ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
    field_simp [h2ne, hμMne]; ring
  have hstep1 :
      ∑ r ∈ B.erase 0, Real.exp (-8 * μ * E r) ≤ 4 * (B.card : ℝ) / Real.sqrt (μ * M) := by
    calc ∑ r ∈ B.erase 0, Real.exp (-8 * μ * E r)
        ≤ ∑ m ∈ Finset.range (L + 1), ∑ r ∈ shell m, Real.exp (-8 * μ * E r) := hsum_shells
      _ ≤ ∑ m ∈ Finset.range (L + 1), 2 * (2 : ℝ) ^ (-(m : ℝ) / 2) * (B.card : ℝ) *
            Real.exp (-(8 * μ * M) / (2 : ℝ) ^ m) := Finset.sum_le_sum fun m _ ↦ hshell_bound m
      _ = 2 * (B.card : ℝ) * ∑ m ∈ Finset.range (L + 1),
            (2 : ℝ) ^ (-(m : ℝ) / 2) * Real.exp (-(8 * μ * M) / (2 : ℝ) ^ m) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ ↦ by ring
      _ ≤ 2 * (B.card : ℝ) * ((4 * Real.sqrt 2) / Real.sqrt (8 * μ * M)) := by gcongr
      _ = 4 * (B.card : ℝ) / Real.sqrt (μ * M) := by rw [hdyad_simp]; ring
  have hdenom_pos : 0 < (2 : ℝ) ^ (2 * k) * (n : ℝ) ^ (2 * k) := by
    rcases eq_or_ne k 0 with rfl | hk0
    · simp
    · have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk0)
      have hn_pos : (0 : ℝ) < (n : ℝ) :=
        by linarith [show 0 < 8 * Real.pi ^ 2 * (k : ℝ) * M by positivity]
      positivity
  have hBp : (B.card : ℝ) / (p : ℝ) ≤ 4 * (rademacherSignedSumCount p n k a : ℝ) /
      ((2 : ℝ) ^ (2 * k) * (n : ℝ) ^ (2 * k)) := by
    rw [div_le_div_iff₀ hp_pos hdenom_pos]
    have hmul := (le_div_iff₀ hdenom_pos).mp hB_fourier
    calc (B.card : ℝ) * ((2 : ℝ) ^ (2 * k) * (n : ℝ) ^ (2 * k))
        ≤ 4 * (p : ℝ) * (rademacherSignedSumCount p n k a : ℝ) := hmul
      _ = 4 * (rademacherSignedSumCount p n k a : ℝ) * (p : ℝ) := by ring
  calc (1 / (p : ℝ)) * ∑ r ∈ B.erase 0, Real.exp (-8 * μ * E r)
      ≤ (1 / (p : ℝ)) * (4 * (B.card : ℝ) / Real.sqrt (μ * M)) := by gcongr
    _ = ((B.card : ℝ) / (p : ℝ)) * (4 / Real.sqrt (μ * M)) := by ring
    _ ≤ (4 * (rademacherSignedSumCount p n k a : ℝ) /
          ((2 : ℝ) ^ (2 * k) * (n : ℝ) ^ (2 * k))) * (4 / Real.sqrt (μ * M)) := by gcongr
    _ = 16 * (rademacherSignedSumCount p n k a : ℝ) /
          ((2 : ℝ) ^ (2 * k) * (n : ℝ) ^ (2 * k) * Real.sqrt (μ * M)) := by ring

/-- **Finite-field $\mu$-lazy Halász inequality under a non-full torus level set**: for any
prime `p`, mutually independent $\mu$-lazy random variables (`μ ∈ (0, 1/2]`), and a nonzero
coefficient vector `a : Fin n → ZMod p` satisfying `(torusLevelSet p n a (2 * M)).card < p` and
`8 * π ^ 2 * k * M ≤ n`, the point-mass probability of `∑ j, round(ξ j) * a j = q` in `ZMod p`
is bounded in terms of `1 / p`, the raw Rademacher signed zero-sum count `rademacherSignedSumCount`,
and `exp(-16 * μ * M)`. -/
theorem maxAtomProbZMod_lazyRV_le_of_lt_prime {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p n k : ℕ} [Fact (Nat.Prime p)] {μ M : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1 / 2)
    (hM : 0 < M) {a : Fin n → ZMod p} (ha : a ≠ 0)
    (hB : (torusLevelSet p n a (2 * M)).card < p)
    (hkM : 8 * Real.pi ^ 2 * (k : ℝ) * M ≤ (n : ℝ))
    {ξ : Fin n → Ω → ℝ} (hindep : iIndepFun ξ P) (hξ : ∀ j, IsLazyRV (ξ j) P μ)
    (q : ZMod p) :
    P.real {ω | ∑ j : Fin n, (Int.cast (round (ξ j ω)) : ZMod p) * a j = q} ≤
      1 / (p : ℝ) +
        16 * (rademacherSignedSumCount p n k a : ℝ) /
          ((2 : ℝ) ^ (2 * k) * (n : ℝ) ^ (2 * k) * Real.sqrt (μ * M)) +
        Real.exp (-16 * μ * M) := by
  have hp : p.Prime := Fact.out
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  let B := torusLevelSet p n a (2 * M)
  let U_nz := (Finset.univ : Finset (ZMod p)).erase 0
  let B_nz := U_nz.filter fun r ↦ r ∈ B
  let Far := U_nz.filter fun r ↦ r ∉ B
  have hB_nz_eq : B_nz = B.erase 0 := by
    ext r; simp only [B_nz, U_nz, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
  have hpart_nz :
      ∑ r ∈ U_nz,
          Real.exp (-8 * μ * ∑ j : Fin n, torusDist (((r * a j).val : ℝ) / (p : ℝ)) ^ 2) =
        (∑ r ∈ B.erase 0,
          Real.exp (-8 * μ * ∑ j : Fin n, torusDist (((r * a j).val : ℝ) / (p : ℝ)) ^ 2)) +
        ∑ r ∈ Far,
          Real.exp (-8 * μ * ∑ j : Fin n, torusDist (((r * a j).val : ℝ) / (p : ℝ)) ^ 2) := by
    rw [← hB_nz_eq]; exact (Finset.sum_filter_add_sum_filter_not U_nz (fun r ↦ r ∈ B) _).symm
  have hFar_bound :
      (1 / (p : ℝ)) * ∑ r ∈ Far,
          Real.exp (-8 * μ * ∑ j : Fin n, torusDist (((r * a j).val : ℝ) / (p : ℝ)) ^ 2) ≤
        Real.exp (-16 * μ * M) := by
    have hterm_far (r : ZMod p) (hr : r ∈ Far) :
        Real.exp (-8 * μ * ∑ j : Fin n, torusDist (((r * a j).val : ℝ) / (p : ℝ)) ^ 2) ≤
          Real.exp (-16 * μ * M) := by
      have hnotB : r ∉ B := (Finset.mem_filter.mp hr).2; rw [mem_torusLevelSet_iff] at hnotB
      exact Real.exp_le_exp.mpr (by nlinarith)
    have hFar_card : (Far.card : ℝ) ≤ (p : ℝ) := by
      exact_mod_cast ((Finset.card_le_univ _).trans_eq (ZMod.card p) : Far.card ≤ p)
    calc (1 / (p : ℝ)) * ∑ r ∈ Far,
            Real.exp (-8 * μ * ∑ j : Fin n, torusDist (((r * a j).val : ℝ) / (p : ℝ)) ^ 2)
        ≤ (1 / (p : ℝ)) * ∑ _r ∈ Far, Real.exp (-16 * μ * M) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm_far) (by positivity)
      _ = ((Far.card : ℝ) / (p : ℝ)) * Real.exp (-16 * μ * M) := by
          simp only [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ 1 * Real.exp (-16 * μ * M) :=
          mul_le_mul_of_nonneg_right ((div_le_one hp_pos).mpr hFar_card) (Real.exp_nonneg _)
      _ = Real.exp (-16 * μ * M) := one_mul _
  have hfour := prob_zmod_sum_eq_fourier_le hμ0.le hμ1 hindep hξ a q
  have hnear := sum_torusLevelSet_exp_le hμ0 hM ha hB hkM
  rw [hpart_nz, mul_add] at hfour; linarith

/-- **Finite-field $\mu$-lazy Halász inequality**: for mutually independent $\mu$-lazy random
variables (`μ ∈ (0, 1/2]`) and any coefficient vector `a : Fin n → ZMod p` (`p ≠ 2`) satisfying
`27 * M < |supp(a)|` and `8 * π ^ 2 * k * M ≤ n`, the point-mass probability of
`∑ j, round(ξ j) * a j = q` in `ZMod p` is controlled by `1 / p`, the raw Rademacher signed
zero-sum count `rademacherSignedSumCount`, and `exp(-16 * μ * M)`. -/
theorem maxAtomProbZMod_lazyRV_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p n k : ℕ} [Fact (Nat.Prime p)] (hp2 : p ≠ 2) {μ M : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1 / 2)
    (hM : 0 < M) {a : Fin n → ZMod p}
    (hM_supp : 27 * M < ((Finset.univ.filter fun j ↦ a j ≠ 0).card : ℝ))
    (hkM : 8 * Real.pi ^ 2 * (k : ℝ) * M ≤ (n : ℝ))
    {ξ : Fin n → Ω → ℝ} (hindep : iIndepFun ξ P) (hξ : ∀ j, IsLazyRV (ξ j) P μ)
    (q : ZMod p) :
    P.real {ω | ∑ j : Fin n, (Int.cast (round (ξ j ω)) : ZMod p) * a j = q} ≤
      1 / (p : ℝ) +
        16 * (rademacherSignedSumCount p n k a : ℝ) /
          ((2 : ℝ) ^ (2 * k) * (n : ℝ) ^ (2 * k) * Real.sqrt (μ * M)) +
        Real.exp (-16 * μ * M) := by
  have ha : a ≠ 0 := by intro h0; subst h0; simp at hM_supp; linarith
  exact maxAtomProbZMod_lazyRV_le_of_lt_prime hμ0 hμ1 hM ha
    (card_torusLevelSet_lt_prime hp2 (by linarith)) hkM hindep hξ q

/-- **Spread-sum finite-field $\mu$-lazy Halász inequality**: parameterized corollary of
`maxAtomProbZMod_lazyRV_le` over arbitrary `β ∈ [0, 1]` when `k ≤ n / 2`, bounding the raw
signed zero-sum count by `rademacherSpreadSumCount` plus `(40 * k ^ (1 - β) * n ^ (1 + β)) ^ k`.
-/
theorem maxAtomProbZMod_lazyRV_le_spread {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p n k : ℕ} [Fact (Nat.Prime p)] (hp2 : p ≠ 2) {μ M β : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1 / 2)
    (hM : 0 < M) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hk : k ≤ n / 2) {a : Fin n → ZMod p}
    (hM_supp : 27 * M < ((Finset.univ.filter fun j ↦ a j ≠ 0).card : ℝ))
    (hkM : 8 * Real.pi ^ 2 * (k : ℝ) * M ≤ (n : ℝ))
    {ξ : Fin n → Ω → ℝ} (hindep : iIndepFun ξ P) (hξ : ∀ j, IsLazyRV (ξ j) P μ)
    (q : ZMod p) :
    P.real {ω | ∑ j : Fin n, (Int.cast (round (ξ j ω)) : ZMod p) * a j = q} ≤
      1 / (p : ℝ) +
        (16 * (rademacherSpreadSumCount p n k β a : ℝ) +
          16 * (40 * (k : ℝ) ^ (1 - β) * (n : ℝ) ^ (1 + β)) ^ k) /
          ((2 : ℝ) ^ (2 * k) * (n : ℝ) ^ (2 * k) * Real.sqrt (μ * M)) +
        Real.exp (-16 * μ * M) := by
  have hraw := maxAtomProbZMod_lazyRV_le hp2 hμ0 hμ1 hM hM_supp hkM hindep hξ q
  have hspread := rademacherSignedSumCount_le_spread hβ0 hβ1 hk a
  have hdiv :
      16 * (rademacherSignedSumCount p n k a : ℝ) /
          ((2 : ℝ) ^ (2 * k) * (n : ℝ) ^ (2 * k) * Real.sqrt (μ * M)) ≤
        (16 * (rademacherSpreadSumCount p n k β a : ℝ) +
            16 * (40 * (k : ℝ) ^ (1 - β) * (n : ℝ) ^ (1 + β)) ^ k) /
          ((2 : ℝ) ^ (2 * k) * (n : ℝ) ^ (2 * k) * Real.sqrt (μ * M)) :=
    div_le_div_of_nonneg_right (by linarith) (by positivity)
  linarith

end FiniteFieldHalasz

/-! ### 3. `[Nontrivial]` non-vacuity and sharpness checks on `ZMod 3` -/

section Witnesses

-- Joint non-vacuity witness on `Fin 2 → ZMod 3` for `maxAtomProbZMod_lazyRV_le` and
-- `maxAtomProbZMod_lazyRV_le_spread`.
example :
    ∃ (P : Measure (Fin 2 → ℝ)) (ξ : Fin 2 → (Fin 2 → ℝ) → ℝ) (a : Fin 2 → ZMod 3),
      Nontrivial (Fin 2 → ZMod 3) ∧ iIndepFun ξ P ∧ (∀ j, IsLazyRV (ξ j) P (1 / 2)) ∧ a ≠ 0 ∧
      P.real {ω | ∑ j : Fin 2, (Int.cast (round (ξ j ω)) : ZMod 3) * a j = 0} ≤
        1 / (3 : ℝ) + 16 * (rademacherSignedSumCount 3 2 1 a : ℝ) /
            ((2 : ℝ) ^ (2 * 1) * ((2 : ℕ) : ℝ) ^ (2 * 1) * Real.sqrt ((1 / 2 : ℝ) * (1 / 40))) +
          Real.exp (-16 * (1 / 2) * (1 / 40)) ∧
      P.real {ω | ∑ j : Fin 2, (Int.cast (round (ξ j ω)) : ZMod 3) * a j = 0} ≤
        1 / (3 : ℝ) +
          (16 * (rademacherSpreadSumCount 3 2 1 (1 / 100) a : ℝ) +
            16 * (40 * ((1 : ℕ) : ℝ) ^ (1 - (1 / 100 : ℝ)) *
              ((2 : ℕ) : ℝ) ^ (1 + (1 / 100 : ℝ))) ^ 1) /
            ((2 : ℝ) ^ (2 * 1) * ((2 : ℕ) : ℝ) ^ (2 * 1) * Real.sqrt ((1 / 2 : ℝ) * (1 / 40))) +
          Real.exp (-16 * (1 / 2) * (1 / 40)) := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  let P : Measure (Fin 2 → ℝ) := Measure.pi fun _ : Fin 2 ↦ lazyMeasure (1 / 2)
  let ξ : Fin 2 → (Fin 2 → ℝ) → ℝ := fun j ω ↦ ω j
  let a : Fin 2 → ZMod 3 := ![1, 1]
  have hindep : iIndepFun ξ P := iIndepFun_pi fun _ ↦ aemeasurable_id
  have hξ : ∀ j : Fin 2, IsLazyRV (ξ j) P (1 / 2) :=
    fun j ↦ isLazyRV_eval_pi 2 (by norm_num) (by norm_num) j
  have ha : a ≠ 0 := fun h ↦ by have := congrFun h 0; simp [a] at this
  have hsupp : 27 * (1 / 40 : ℝ) <
      ((Finset.univ.filter fun j : Fin 2 ↦ a j ≠ 0).card : ℝ) := by
    have hc : (Finset.univ.filter fun j : Fin 2 ↦ a j ≠ 0).card = 2 := by
      rw [Finset.card_eq_two]; exact ⟨0, 1, by decide, by ext j; fin_cases j <;> simp [a]⟩
    rw [hc]; norm_num
  have hkM : 8 * Real.pi ^ 2 * ((1 : ℕ) : ℝ) * (1 / 40 : ℝ) ≤ ((2 : ℕ) : ℝ) := by
    have := Real.pi_lt_d2; have := Real.pi_nonneg; nlinarith
  exact ⟨P, ξ, a, inferInstance, hindep, hξ, ha,
    maxAtomProbZMod_lazyRV_le (p := 3) (n := 2) (k := 1) (by decide) (by norm_num) (by norm_num)
      (by norm_num) hsupp hkM hindep hξ 0,
    maxAtomProbZMod_lazyRV_le_spread (p := 3) (n := 2) (k := 1) (by decide) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) hsupp hkM hindep hξ 0⟩

-- Sharpness check on `Fin 2 → ZMod 3`: for `a = 0`, `torusLevelSet` equals all of `ZMod 3`.
example : Nontrivial (Fin 2 → ZMod 3) ∧
    (torusLevelSet 3 2 (0 : Fin 2 → ZMod 3) (2 * (1 / 40 : ℝ))).card = 3 := by
  have huniv : torusLevelSet 3 2 (0 : Fin 2 → ZMod 3) (2 * (1 / 40 : ℝ)) = Finset.univ := by
    ext r; simp [mem_torusLevelSet_iff]
  refine ⟨inferInstance, ?_⟩
  rw [huniv, Finset.card_univ, ZMod.card]

end Witnesses

end PaperLib.ProbabilityTheory
