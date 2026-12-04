module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.ENNReal.Real
public import Mathlib.FieldTheory.Minpoly.Basic
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Mathlib.RingTheory.Algebraic.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.NumberTheory.Padics.HeightOneSpectrum
import PaperLib.NumberTheory.DiophantineApproximation.SubspaceConsequences.Ridout
import TauCeti.NumberTheory.Height.Rat
import TauCeti.NumberTheory.NumberField.Global.Places.Rat
import TauCeti.NumberTheory.Padics.PadicIntegers

/-!
# $p$-Adic Roth's Theorem, Quadratic Liouville Bounds, and Sharpness

This module develops classical rational approximation theory for $p$-adic numbers in $\mathbb{Q}_p$
under standard Lean axioms on top of the number-field simultaneous $S$-adic Roth--Ridout--LeVeque
theorem (`NumberField.finite_simultaneous_ridout`):

- **Rational approximation pairs and $p$-adic irrationality exponent**: defines
  `PaperLib.Padic.ratApproxPairs p ξ μ` as the set of reduced integer-natural pairs $(f, q) \in
  \mathbb{Z} \times \mathbb{N}$ with $q > 0$, $\gcd(|f|, q) = 1$, and $\|\xi - f / q\|_p \le
  \max(|f|, q)^{-\mu}$, together with its unfolding API (`PaperLib.Padic.ratApproxPairs_def`,
  `PaperLib.Padic.mem_ratApproxPairs`, `PaperLib.Padic.ratApproxPairs_anti`), the $p$-adic
  irrationality exponent `PaperLib.Padic.irrationalityExponent p ξ`
  (`PaperLib.Padic.irrationalityExponent_def`,
  `PaperLib.Padic.le_irrationalityExponent_of_infinite`,
  `PaperLib.Padic.irrationalityExponent_le_iff`, `PaperLib.Padic.one_le_irrationalityExponent`),
  and the exact rational value $\mu_p(q) = 1$ for $q \in \mathbb{Q}$
  (`PaperLib.Padic.finite_ratApproxPairs_ratCast`,
  `PaperLib.Padic.irrationalityExponent_ratCast`).
- **$p$-adic Roth's theorem**: for every prime $p$, every $\xi \in \mathbb{Q}_p$ that is
  algebraic over $\mathbb{Q}$ and irrational, and every $\varepsilon > 0$, only finitely many
  reduced pairs $(f, q) \in \mathbb{Z} \times \mathbb{N}$ with $q > 0$ and $\gcd(|f|, q) = 1$
  satisfy $\|\xi - f / q\|_p \le \max(|f|, q)^{-(2 + \varepsilon)}$
  (`PaperLib.IsAlgebraic.finite_ratApproxPairs`).
  Consequently, there exists $c > 0$ with $c \cdot \max(|f|, q)^{-2 - \varepsilon} \le
  \|\xi - f / q\|_p$ for all $f \in \mathbb{Z}$ and $q > 0$
  (`PaperLib.IsAlgebraic.exists_pos_mul_max_rpow_neg_le_norm_sub`), and the $p$-adic irrationality
  exponent satisfies $\mu_p(\xi) \le 2$ (`PaperLib.IsAlgebraic.padicIrrationalityExponent_le_two`).
- **Elementary quadratic base case**: without invoking Roth's theorem, every $\xi \in \mathbb{Q}_p$
  whose minimal polynomial over $\mathbb{Q}$ has degree $2$ satisfies an explicit
  $c / \max(|f|, q)^2$ lower bound
  (`PaperLib.IsAlgebraic.exists_pos_mul_max_sq_inv_le_norm_sub_of_natDegree_eq_two`) and hence
  finiteness of `PaperLib.Padic.ratApproxPairs p ξ (2 + ε)` for every $\varepsilon > 0$
  (`PaperLib.IsAlgebraic.finite_ratApproxPairs_of_natDegree_eq_two`).
- **Factorial Liouville sharpness counterexample**: the $p$-adic factorial Liouville series
  $\sum_{k=0}^{\infty} p^{k!} \in \mathbb{Z}_p$ (`PaperLib.PadicInt.liouvilleFactorial p`) belongs
  to `PaperLib.Padic.ratApproxPairs` for infinitely many pairs at every real exponent
  $\kappa \in \mathbb{R}$ (`PaperLib.Padic.infinite_ratApproxPairs_liouvilleFactorial`), has
  irrationality exponent $\infty$
  (`PaperLib.Padic.irrationalityExponent_liouvilleFactorial`), and is therefore transcendental
  over $\mathbb{Q}$ (`PaperLib.Padic.not_isAlgebraic_liouvilleFactorial`), demonstrating that
  algebraicity cannot be dropped.

## Main declarations

- `PaperLib.Padic.ratApproxPairs`, `PaperLib.Padic.ratApproxPairs_def`,
  `PaperLib.Padic.mem_ratApproxPairs`, `PaperLib.Padic.ratApproxPairs_anti`,
  `PaperLib.Padic.irrationalityExponent`, `PaperLib.Padic.irrationalityExponent_def`,
  `PaperLib.Padic.le_irrationalityExponent_of_infinite`,
  `PaperLib.Padic.irrationalityExponent_le_iff`, `PaperLib.Padic.one_le_irrationalityExponent`,
  `PaperLib.Padic.finite_ratApproxPairs_ratCast`, `PaperLib.Padic.irrationalityExponent_ratCast`:
  $p$-adic rational approximation sets and irrationality exponent.
- `PaperLib.IsAlgebraic.finite_ratApproxPairs`,
  `PaperLib.IsAlgebraic.exists_pos_mul_max_rpow_neg_le_norm_sub`,
  `PaperLib.IsAlgebraic.padicIrrationalityExponent_le_two`: $p$-adic Roth's theorem in
  pair-finiteness, height lower-bound, and irrationality-exponent forms.
- `PaperLib.IsAlgebraic.exists_pos_mul_max_sq_inv_le_norm_sub_of_natDegree_eq_two`,
  `PaperLib.IsAlgebraic.finite_ratApproxPairs_of_natDegree_eq_two`: elementary degree-$2$ Liouville
  base case.
- `PaperLib.PadicInt.liouvilleFactorial`, `PaperLib.PadicInt.liouvilleFactorial_def`,
  `PaperLib.Padic.infinite_ratApproxPairs_liouvilleFactorial`,
  `PaperLib.Padic.irrationalityExponent_liouvilleFactorial`,
  `PaperLib.Padic.not_isAlgebraic_liouvilleFactorial`,
  `PaperLib.Padic.exists_not_isAlgebraic_infinite_ratApproxPairs`:
  transcendental factorial Liouville sharpness witness.

## References

- Y. Bugeaud, *Approximation by Algebraic Numbers*, Cambridge Tracts in Mathematics 160 (2004),
  Chapter 9, Theorem 9.4.
- K. Mahler, *Lectures on Diophantine Approximations*, University of Notre Dame Press (1961).
- D. Ridout, *The $p$-adic generalization of the Thue--Siegel--Roth theorem*, Mathematika 5 (1958),
  40--48.
-/

public section

open Filter Height IsDedekindDomain NumberField Real
open scoped ENNReal NumberField

namespace PaperLib

namespace Padic

/-! ### Rational Approximation Pairs and $p$-Adic Irrationality Exponent -/

/-- The set of reduced integer-natural rational approximation pairs `(f, q) : ℤ × ℕ` with `0 < q`
and `Nat.Coprime f.natAbs q` satisfying `‖ξ - f / q‖ ≤ max(|f|, q) ^ (-μ)` in `ℚ_[p]`. -/
@[expose]
def ratApproxPairs (p : ℕ) [Fact p.Prime] (ξ : ℚ_[p]) (μ : ℝ) : Set (ℤ × ℕ) :=
  {r : ℤ × ℕ | 0 < r.2 ∧ Nat.Coprime r.1.natAbs r.2 ∧
    ‖ξ - (r.1 : ℚ_[p]) / (r.2 : ℚ_[p])‖ ≤ (max (|r.1| : ℝ) (r.2 : ℝ)) ^ (-μ)}

/-- Definitional unfolding of `PaperLib.Padic.ratApproxPairs`. -/
theorem ratApproxPairs_def (p : ℕ) [Fact p.Prime] (ξ : ℚ_[p]) (μ : ℝ) :
    ratApproxPairs p ξ μ = {r : ℤ × ℕ | 0 < r.2 ∧ Nat.Coprime r.1.natAbs r.2 ∧
      ‖ξ - (r.1 : ℚ_[p]) / (r.2 : ℚ_[p])‖ ≤ (max (|r.1| : ℝ) (r.2 : ℝ)) ^ (-μ)} :=
  rfl

/-- Membership characterization for `PaperLib.Padic.ratApproxPairs`. -/
@[simp, grind =]
theorem mem_ratApproxPairs {p : ℕ} [Fact p.Prime] {ξ : ℚ_[p]} {μ : ℝ} {r : ℤ × ℕ} :
    r ∈ ratApproxPairs p ξ μ ↔
      0 < r.2 ∧ Nat.Coprime r.1.natAbs r.2 ∧
        ‖ξ - (r.1 : ℚ_[p]) / (r.2 : ℚ_[p])‖ ≤ (max (|r.1| : ℝ) (r.2 : ℝ)) ^ (-μ) :=
  Iff.rfl

private lemma one_le_max_abs_natCast {f : ℤ} {q : ℕ} (hq : 0 < q) :
    (1 : ℝ) ≤ max (|f| : ℝ) (q : ℝ) :=
  le_trans (by exact_mod_cast hq) (le_max_right _ _)

/-- `PaperLib.Padic.ratApproxPairs p ξ` is antitone in the exponent `μ`. -/
theorem ratApproxPairs_anti {p : ℕ} [Fact p.Prime] (ξ : ℚ_[p]) {μ₁ μ₂ : ℝ} (hμ : μ₁ ≤ μ₂) :
    ratApproxPairs p ξ μ₂ ⊆ ratApproxPairs p ξ μ₁ := fun r hr ↦ by
  rw [mem_ratApproxPairs] at hr ⊢
  refine ⟨hr.1, hr.2.1, hr.2.2.trans ?_⟩
  exact rpow_le_rpow_of_exponent_le (one_le_max_abs_natCast hr.1) (neg_le_neg hμ)

/-- The $p$-adic irrationality exponent $\mu_p(\xi) \in [1, \infty]$ of $\xi \in \mathbb{Q}_p$,
defined as the supremum of real exponents $\mu$ for which `PaperLib.Padic.ratApproxPairs p ξ μ` is
infinite. -/
@[expose]
noncomputable def irrationalityExponent (p : ℕ) [Fact p.Prime] (ξ : ℚ_[p]) : ℝ≥0∞ :=
  ⨆ (μ : ℝ) (_ : (ratApproxPairs p ξ μ).Infinite), ENNReal.ofReal μ

/-- Definitional unfolding of `PaperLib.Padic.irrationalityExponent`. -/
theorem irrationalityExponent_def (p : ℕ) [Fact p.Prime] (ξ : ℚ_[p]) :
    irrationalityExponent p ξ =
      ⨆ (μ : ℝ) (_ : (ratApproxPairs p ξ μ).Infinite), ENNReal.ofReal μ :=
  rfl

/-- An exponent with infinitely many rational approximation pairs bounds
`PaperLib.Padic.irrationalityExponent` from below. -/
theorem le_irrationalityExponent_of_infinite {p : ℕ} [Fact p.Prime] {ξ : ℚ_[p]} {μ : ℝ}
    (h : (ratApproxPairs p ξ μ).Infinite) :
    ENNReal.ofReal μ ≤ irrationalityExponent p ξ :=
  le_iSup_of_le μ (le_iSup_of_le h le_rfl)

/-- Upper-bound characterization of `PaperLib.Padic.irrationalityExponent`. -/
theorem irrationalityExponent_le_iff {p : ℕ} [Fact p.Prime] {ξ : ℚ_[p]} {a : ℝ≥0∞} :
    irrationalityExponent p ξ ≤ a ↔
      ∀ μ : ℝ, (ratApproxPairs p ξ μ).Infinite → ENNReal.ofReal μ ≤ a := by
  simp [irrationalityExponent]

private lemma norm_le_zpow_neg_of_pow_dvd {p : ℕ} [Fact p.Prime] {z : ℤ_[p]} {n : ℕ}
    (hdvd : (p : ℤ_[p]) ^ n ∣ z) : ‖z‖ ≤ (p : ℝ) ^ (-(n : ℤ)) := by
  obtain ⟨w, rfl⟩ := hdvd
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  rw [norm_mul, norm_pow, PadicInt.norm_p, inv_pow, ← zpow_natCast, ← zpow_neg]
  calc (p : ℝ) ^ (-(n : ℤ)) * ‖w‖ ≤ (p : ℝ) ^ (-(n : ℤ)) * 1 :=
        mul_le_mul_of_nonneg_left (PadicInt.norm_le_one w) (zpow_nonneg hp_pos.le _)
    _ = (p : ℝ) ^ (-(n : ℤ)) := mul_one _

private lemma infinite_ratApproxPairs_of_lt_one {p : ℕ} [Fact p.Prime] (ξ : ℚ_[p])
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    (ratApproxPairs p ξ (1 - δ)).Infinite := by
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  rcases eq_or_ne ξ 0 with rfl | hξ0
  · let g0 : ℕ → ℤ × ℕ := fun k ↦ ((p : ℤ) ^ k, 1)
    have hg0_inj : Function.Injective g0 := fun k₁ k₂ h ↦ by
      have hf0 : (p : ℤ) ^ k₁ = (p : ℤ) ^ k₂ := congrArg Prod.fst h
      have hf : p ^ k₁ = p ^ k₂ := by exact_mod_cast hf0
      exact Nat.pow_right_injective (Fact.out : p.Prime).two_le hf
    refine (Set.infinite_range_of_injective hg0_inj).mono ?_
    rintro _ ⟨k, rfl⟩
    rw [mem_ratApproxPairs]
    refine ⟨one_pos, Nat.coprime_one_right _, ?_⟩
    dsimp [g0]
    have hp_pow_ge1 : (1 : ℝ) ≤ (p : ℝ) ^ k := one_le_pow₀ hp1.le
    have hnorm : ‖(0 : ℚ_[p]) - (((p : ℤ) ^ k : ℤ) : ℚ_[p]) / ((1 : ℕ) : ℚ_[p])‖ =
        (p : ℝ) ^ (-(k : ℤ)) := by
      rw [zero_sub, norm_neg, Nat.cast_one, div_one, Int.cast_pow, Int.cast_natCast,
        norm_pow, _root_.Padic.norm_p, inv_pow, ← zpow_natCast, ← zpow_neg]
    have hmax : max (|(((p : ℤ) ^ k : ℤ) : ℝ)|) ((1 : ℕ) : ℝ) = (p : ℝ) ^ k := by
      push_cast
      rw [abs_of_nonneg (pow_nonneg hp_pos.le k)]
      exact max_eq_left hp_pow_ge1
    rw [hnorm, hmax, ← rpow_natCast, ← rpow_mul hp_pos.le, ← rpow_intCast]
    refine rpow_le_rpow_of_exponent_le hp1.le ?_
    push_cast
    nlinarith [show (0 : ℝ) ≤ k from Nat.cast_nonneg k]
  obtain ⟨u, hξu⟩ := _root_.Padic.exists_eq_zpow_valuation_mul hξ0
  let u₀ : ℤ_[p] := ⟨(u : ℚ_[p]), by simp⟩
  set v : ℤ := ξ.valuation
  set a : ℕ := (-v).toNat
  set b : ℕ := v.toNat
  have hv_split : v = (b : ℤ) - (a : ℤ) := by dsimp [a, b]; omega
  obtain ⟨K₀, hK₀⟩ := exists_nat_gt ((a + 1 : ℝ) / δ + (a : ℝ))
  let g : ℕ → ℤ × ℕ := fun k ↦
    ((p : ℤ) ^ (b + k + K₀) + (p : ℤ) ^ b * (u₀.appr (k + K₀) : ℤ), p ^ a)
  have hginj : Function.Injective g := fun k₁ k₂ hab ↦ by
    have hf : (p : ℤ) ^ (b + k₁ + K₀) + (p : ℤ) ^ b * (u₀.appr (k₁ + K₀) : ℤ) =
        (p : ℤ) ^ (b + k₂ + K₀) + (p : ℤ) ^ b * (u₀.appr (k₂ + K₀) : ℤ) :=
      congrArg Prod.fst hab
    have hpb_pos : (0 : ℤ) < (p : ℤ) ^ b := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) b
    have h2p : (2 : ℤ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
    have hbound (m : ℕ) : (p : ℤ) ^ (b + m + K₀) ≤
        (p : ℤ) ^ (b + m + K₀) + (p : ℤ) ^ b * (u₀.appr (m + K₀) : ℤ) ∧
        (p : ℤ) ^ (b + m + K₀) + (p : ℤ) ^ b * (u₀.appr (m + K₀) : ℤ) <
        (p : ℤ) ^ (b + m + K₀ + 1) := by
      have hltm : (u₀.appr (m + K₀) : ℤ) < (p : ℤ) ^ (m + K₀) := by
        exact_mod_cast u₀.appr_lt (m + K₀)
      have hnonneg : (0 : ℤ) ≤ (p : ℤ) ^ b * (u₀.appr (m + K₀) : ℤ) :=
        mul_nonneg hpb_pos.le (Nat.cast_nonneg _)
      refine ⟨by linarith, ?_⟩
      have hpow_pos : (0 : ℤ) < (p : ℤ) ^ (b + m + K₀) :=
        pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) (b + m + K₀)
      calc _ < (p : ℤ) ^ (b + m + K₀) + (p : ℤ) ^ b * (p : ℤ) ^ (m + K₀) := by nlinarith
        _ = 2 * (p : ℤ) ^ (b + m + K₀) := by rw [← pow_add]; ring
        _ ≤ (p : ℤ) * (p : ℤ) ^ (b + m + K₀) := by nlinarith
        _ = (p : ℤ) ^ (b + m + K₀ + 1) := by rw [pow_succ']
    by_contra hne
    rcases lt_or_gt_of_ne hne with h12 | h21
    · have hp_le : (p : ℤ) ^ (b + k₁ + K₀ + 1) ≤ (p : ℤ) ^ (b + k₂ + K₀) :=
        pow_le_pow_right₀ (by exact_mod_cast (Fact.out : p.Prime).one_le) (by omega)
      linarith [(hbound k₁).2, (hbound k₂).1]
    · have hp_le : (p : ℤ) ^ (b + k₂ + K₀ + 1) ≤ (p : ℤ) ^ (b + k₁ + K₀) :=
        pow_le_pow_right₀ (by exact_mod_cast (Fact.out : p.Prime).one_le) (by omega)
      linarith [(hbound k₂).2, (hbound k₁).1]
  refine (Set.infinite_range_of_injective hginj).mono ?_
  rintro _ ⟨k, rfl⟩
  rw [mem_ratApproxPairs]
  have hcop : Nat.Coprime
      (((p : ℤ) ^ (b + k + K₀) + (p : ℤ) ^ b * (u₀.appr (k + K₀) : ℤ)).natAbs) (p ^ a) := by
    by_cases ha0 : a = 0
    · rw [ha0, pow_zero]
      exact Nat.coprime_one_right _
    · have hb0 : b = 0 := by dsimp [a, b] at ha0 ⊢; omega
      have hpos_a : 0 < a := Nat.pos_of_ne_zero ha0
      have ha_lt_n : a < k + K₀ := by
        have h1 : (a : ℝ) < (K₀ : ℝ) := by
          have hpos : 0 ≤ (a + 1 : ℝ) / δ := by positivity
          linarith
        have h2 : (K₀ : ℝ) ≤ ((k + K₀ : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left K₀ k
        exact_mod_cast h1.trans_le h2
      have hnot_dvd : ¬ p ∣ (p ^ (k + K₀) + u₀.appr (k + K₀)) := by
        intro hdvd
        have hp_dvd_pow : p ∣ p ^ (k + K₀) := dvd_pow_self p (by omega)
        have hp_dvd_appr : p ∣ u₀.appr (k + K₀) := (Nat.dvd_add_right hp_dvd_pow).mp hdvd
        have hp_dvd_appr_z : (p : ℤ_[p]) ∣ (u₀.appr (k + K₀) : ℤ_[p]) := by
          obtain ⟨t, ht⟩ := hp_dvd_appr
          exact ⟨(t : ℤ_[p]), by simp [ht]⟩
        have hp_dvd_sub : (p : ℤ_[p]) ∣ u₀ - (u₀.appr (k + K₀) : ℤ_[p]) := by
          have hmem := u₀.appr_spec (k + K₀)
          rw [Ideal.mem_span_singleton] at hmem
          exact dvd_trans (dvd_pow_self (p : ℤ_[p]) (by omega)) hmem
        have hp_dvd_u0 : (p : ℤ_[p]) ∣ u₀ := by
          simpa using dvd_add hp_dvd_sub hp_dvd_appr_z
        have hnorm_le := norm_le_zpow_neg_of_pow_dvd (pow_one (p : ℤ_[p]) ▸ hp_dvd_u0)
        have hnorm_u0 : ‖u₀‖ = 1 := by
          change ‖((u : ℤ_[p]) : ℚ_[p])‖ = 1
          rw [← _root_.PadicInt.norm_def, _root_.PadicInt.norm_units u]
        rw [hnorm_u0] at hnorm_le
        norm_num at hnorm_le
        exact absurd (inv_lt_one_of_one_lt₀ hp1) (not_lt_of_ge hnorm_le)
      have hcast_eq :
          (((p : ℤ) ^ (b + k + K₀) + (p : ℤ) ^ b * (u₀.appr (k + K₀) : ℤ)).natAbs) =
            p ^ (k + K₀) + u₀.appr (k + K₀) := by
        rw [hb0, zero_add, pow_zero, one_mul]
        exact_mod_cast Int.natAbs_natCast (p ^ (k + K₀) + u₀.appr (k + K₀))
      rw [hcast_eq]
      exact ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr hnot_dvd).symm.pow_right a
  refine ⟨pow_pos (Fact.out : p.Prime).pos a, hcop, ?_⟩
  dsimp [g]
  set n : ℕ := k + K₀
  have hp_ne : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hdiff : ξ - (((p : ℤ) ^ (b + n) + (p : ℤ) ^ b * (u₀.appr n : ℤ) : ℤ) : ℚ_[p]) /
      ((p ^ a : ℕ) : ℚ_[p]) =
      (p : ℚ_[p]) ^ ((b : ℤ) - (a : ℤ)) * ((u₀ : ℚ_[p]) - (u₀.appr n : ℚ_[p])) -
        (p : ℚ_[p]) ^ ((b : ℤ) - (a : ℤ) + (n : ℤ)) := by
    have hu_eq : (u₀ : ℚ_[p]) = (u : ℚ_[p]) := rfl
    rw [hu_eq, hξu, hv_split, zpow_sub₀ hp_ne, zpow_add₀ hp_ne, zpow_sub₀ hp_ne,
      zpow_natCast, zpow_natCast, zpow_natCast]
    push_cast
    rw [pow_add]
    field_simp [hp_ne, pow_ne_zero a hp_ne]
    ring
  have hu_sub : ‖(u₀ : ℚ_[p]) - (u₀.appr n : ℚ_[p])‖ ≤ (p : ℝ) ^ (-(n : ℤ)) := by
    have hcast : ((u₀.appr n : ℕ) : ℚ_[p]) = ((u₀.appr n : ℤ_[p]) : ℚ_[p]) := by simp
    rw [hcast, ← PadicInt.coe_sub, ← PadicInt.norm_def]
    exact ((u₀ - (u₀.appr n : ℤ_[p])).norm_le_pow_iff_mem_span_pow n).mpr (u₀.appr_spec n)
  have hnorm_lhs : ‖ξ - (((p : ℤ) ^ (b + n) + (p : ℤ) ^ b * (u₀.appr n : ℤ) : ℤ) : ℚ_[p]) /
      ((p ^ a : ℕ) : ℚ_[p])‖ ≤ (p : ℝ) ^ ((a : ℤ) - (b : ℤ) - (n : ℤ)) := by
    rw [hdiff]
    have h1 : ‖(p : ℚ_[p]) ^ ((b : ℤ) - (a : ℤ)) * ((u₀ : ℚ_[p]) - (u₀.appr n : ℚ_[p]))‖ ≤
        (p : ℝ) ^ ((a : ℤ) - (b : ℤ) - (n : ℤ)) := by
      rw [norm_mul, norm_zpow, _root_.Padic.norm_p, inv_zpow', neg_sub]
      calc (p : ℝ) ^ ((a : ℤ) - (b : ℤ)) * ‖(u₀ : ℚ_[p]) - (u₀.appr n : ℚ_[p])‖
          ≤ (p : ℝ) ^ ((a : ℤ) - (b : ℤ)) * (p : ℝ) ^ (-(n : ℤ)) :=
            mul_le_mul_of_nonneg_left hu_sub (zpow_nonneg hp_pos.le _)
        _ = (p : ℝ) ^ ((a : ℤ) - (b : ℤ) - (n : ℤ)) := by
            rw [← zpow_add₀ hp_pos.ne']
            rfl
    have h2 : ‖(p : ℚ_[p]) ^ ((b : ℤ) - (a : ℤ) + (n : ℤ))‖ =
        (p : ℝ) ^ ((a : ℤ) - (b : ℤ) - (n : ℤ)) := by
      rw [norm_zpow, _root_.Padic.norm_p, inv_zpow']; congr 1; ring
    rw [sub_eq_add_neg]
    calc _ ≤ max (‖(p : ℚ_[p]) ^ ((b : ℤ) - (a : ℤ)) *
              ((u₀ : ℚ_[p]) - (u₀.appr n : ℚ_[p]))‖)
            (‖-(p : ℚ_[p]) ^ ((b : ℤ) - (a : ℤ) + (n : ℤ))‖) :=
          IsUltrametricDist.norm_add_le_max _ _
      _ ≤ (p : ℝ) ^ ((a : ℤ) - (b : ℤ) - (n : ℤ)) := by
          rw [norm_neg, h2]; exact max_le h1 le_rfl
  have hf_nonneg : (0 : ℝ) ≤ ((p : ℤ) ^ (b + n) + (p : ℤ) ^ b * (u₀.appr n : ℤ) : ℤ) := by
    positivity
  have hf_le : (((p : ℤ) ^ (b + n) + (p : ℤ) ^ b * (u₀.appr n : ℤ) : ℤ) : ℝ) ≤
      (p : ℝ) ^ (b + n + 1) := by
    have hltm : (u₀.appr n : ℝ) < (p : ℝ) ^ n := by exact_mod_cast u₀.appr_lt n
    have h2p : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
    push_cast
    calc (p : ℝ) ^ (b + n) + (p : ℝ) ^ b * (u₀.appr n : ℝ)
        ≤ (p : ℝ) ^ (b + n) + (p : ℝ) ^ b * (p : ℝ) ^ n := by gcongr
      _ = 2 * (p : ℝ) ^ (b + n) := by rw [← pow_add]; ring
      _ ≤ (p : ℝ) * (p : ℝ) ^ (b + n) := by gcongr
      _ = (p : ℝ) ^ (b + n + 1) := by rw [pow_succ']
  have hq_le : ((p ^ a : ℕ) : ℝ) ≤ (p : ℝ) ^ (b + n + 1) := by
    push_cast
    refine pow_le_pow_right₀ hp1.le ?_
    have : (a : ℝ) < (n : ℝ) := by
      have : (a : ℝ) < (K₀ : ℝ) := by
        have hpos : 0 ≤ (a + 1 : ℝ) / δ := by positivity
        linarith
      have hKn : (K₀ : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.le_add_left K₀ k
      linarith
    have han : a ≤ n := by exact_mod_cast this.le
    omega
  have hmax_le : max (|(((p : ℤ) ^ (b + n) + (p : ℤ) ^ b * (u₀.appr n : ℤ) : ℤ) : ℝ)|)
      ((p ^ a : ℕ) : ℝ) ≤ (p : ℝ) ^ (b + n + 1) :=
    max_le (by rw [abs_of_nonneg hf_nonneg]; exact hf_le) hq_le
  have hexp_le : ((a : ℝ) - (b : ℝ) - (n : ℝ)) ≤ -(1 - δ) * ((b + n + 1 : ℕ) : ℝ) := by
    have hn_gt : (a + 1 : ℝ) / δ < (n : ℝ) := by
      have hKn : (K₀ : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.le_add_left K₀ k
      have ha_nn : (0 : ℝ) ≤ a := Nat.cast_nonneg a
      linarith
    have hmul : (a + 1 : ℝ) < (n : ℝ) * δ := (div_lt_iff₀ hδ0).mp hn_gt
    push_cast
    nlinarith [show (0 : ℝ) ≤ b from Nat.cast_nonneg b]
  rw [add_assoc b k K₀]
  refine (hnorm_lhs : ‖ξ - (((p : ℤ) ^ (b + (k + K₀)) +
      (p : ℤ) ^ b * (u₀.appr n : ℤ) : ℤ) : ℚ_[p]) / ((p ^ a : ℕ) : ℚ_[p])‖ ≤
    (p : ℝ) ^ ((a : ℤ) - (b : ℤ) - (n : ℤ))).trans ?_
  calc (p : ℝ) ^ ((a : ℤ) - (b : ℤ) - (n : ℤ))
      = (p : ℝ) ^ ((a : ℝ) - (b : ℝ) - (n : ℝ)) := by
          rw [← rpow_intCast]; congr 1; push_cast; ring
    _ ≤ (p : ℝ) ^ (-(1 - δ) * ((b + n + 1 : ℕ) : ℝ)) :=
          rpow_le_rpow_of_exponent_le hp1.le hexp_le
    _ = ((p : ℝ) ^ (b + n + 1)) ^ (-(1 - δ)) := by
          rw [mul_comm, rpow_mul hp_pos.le, rpow_natCast]
    _ ≤ (max (|(((p : ℤ) ^ (b + n) + (p : ℤ) ^ b * (u₀.appr n : ℤ) : ℤ) : ℝ)|)
          ((p ^ a : ℕ) : ℝ)) ^ (-(1 - δ)) :=
          rpow_le_rpow_of_nonpos
            (lt_of_lt_of_le zero_lt_one
              (one_le_max_abs_natCast (pow_pos (Fact.out : p.Prime).pos a)))
            hmax_le (by linarith)

/-- The $p$-adic irrationality exponent of every $\xi \in \mathbb{Q}_p$ is at least $1$. -/
theorem one_le_irrationalityExponent (p : ℕ) [Fact p.Prime] (ξ : ℚ_[p]) :
    1 ≤ irrationalityExponent p ξ := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  set δ : ℝ := min (1 / 2) ((ε : ℝ) / 2)
  have hε_pos : (0 : ℝ) < (ε : ℝ) := NNReal.coe_pos.mpr hε
  have hδ0 : 0 < δ := lt_min (by norm_num) (half_pos hε_pos)
  have hδ1 : δ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hle := le_irrationalityExponent_of_infinite (infinite_ratApproxPairs_of_lt_one ξ hδ0 hδ1)
  have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (1 - δ) + ε := by
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_add (by linarith) (NNReal.coe_nonneg ε)]
    have hle_real : (1 : ℝ) ≤ 1 - δ + (ε : ℝ) := by
      have : δ ≤ (ε : ℝ) / 2 := min_le_right _ _
      have : (0 : ℝ) ≤ (ε : ℝ) := NNReal.coe_nonneg ε
      linarith
    exact ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal hle_real
  exact h1.trans (add_le_add_left hle _)

/-- For every prime $p$, rational $q \in \mathbb{Q}$, and $\varepsilon > 0$, only finitely many
reduced pairs $(f, d) \in \mathbb{Z} \times \mathbb{N}$ satisfy
$\|q - f / d\|_p \le \max(|f|, d)^{-(1 + \varepsilon)}$. -/
theorem finite_ratApproxPairs_ratCast (p : ℕ) [Fact p.Prime] (q : ℚ) {ε : ℝ} (hε : 0 < ε) :
    (ratApproxPairs p (q : ℚ_[p]) (1 + ε)).Finite := by
  set C : ℝ := (|q.num| : ℝ) + (q.den : ℝ)
  have hC_pos : 0 < C := by
    have hden_pos : (0 : ℝ) < (q.den : ℝ) := by exact_mod_cast q.pos
    have hnum_nn : (0 : ℝ) ≤ (|q.num| : ℝ) := by positivity
    linarith
  set B : ℕ := ⌈C ^ ε⁻¹⌉₊
  refine (((Set.finite_Icc (-(B : ℤ)) B).prod (Set.finite_Icc (1 : ℕ) B)).insert
    (q.num, q.den)).subset ?_
  rintro ⟨f, d⟩ hr
  rw [mem_ratApproxPairs] at hr
  dsimp at hr
  rcases hr with ⟨hd_pos, hcop, hnorm⟩
  by_cases heq : (f : ℚ) / (d : ℚ) = q
  · left
    have hmul_q : (f : ℚ) * (q.den : ℚ) = (q.num : ℚ) * (d : ℚ) := by
      have hd_ne : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
      rw [div_eq_iff hd_ne] at heq
      have hq_eq : q * (q.den : ℚ) = (q.num : ℚ) := Rat.mul_den_eq_num q
      calc (f : ℚ) * (q.den : ℚ) = (q * (d : ℚ)) * (q.den : ℚ) := by rw [heq]
        _ = (q * (q.den : ℚ)) * (d : ℚ) := by ring
        _ = (q.num : ℚ) * (d : ℚ) := by rw [hq_eq]
    have hmul_z : f * (q.den : ℤ) = q.num * (d : ℤ) := by exact_mod_cast hmul_q
    have hmul_n : f.natAbs * q.den = q.num.natAbs * d := by
      have h1 : (f * (q.den : ℤ)).natAbs = (q.num * (d : ℤ)).natAbs := congrArg Int.natAbs hmul_z
      simpa [Int.natAbs_mul] using h1
    have hd_dvd : d ∣ q.den :=
      hcop.symm.dvd_of_dvd_mul_left ⟨q.num.natAbs, by rw [hmul_n, Nat.mul_comm]⟩
    have hqd_dvd : q.den ∣ d :=
      q.reduced.symm.dvd_of_dvd_mul_left ⟨f.natAbs, by rw [← hmul_n, Nat.mul_comm]⟩
    have hd_eq : d = q.den := Nat.dvd_antisymm hd_dvd hqd_dvd
    have hf_eq : f = q.num := by
      rw [hd_eq] at hmul_z
      exact Int.eq_of_mul_eq_mul_right (Int.natCast_ne_zero.mpr q.den_nz) hmul_z
    exact Prod.ext hf_eq hd_eq
  · right
    set N : ℤ := q.num * (d : ℤ) - f * (q.den : ℤ)
    have hN_ne : N ≠ 0 := by
      intro hN0
      apply heq
      have hd_ne : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
      have hqd_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
      have hcast : (N : ℚ) = 0 := by exact_mod_cast hN0
      dsimp [N] at hcast
      push_cast at hcast
      have hq_eq : (q.num : ℚ) = q * (q.den : ℚ) := (Rat.mul_den_eq_num q).symm
      rw [hq_eq] at hcast
      rw [div_eq_iff hd_ne]
      exact mul_right_cancel₀ hqd_ne (by linear_combination -hcast)
    have hdiff_eq : (q : ℚ_[p]) - (f : ℚ_[p]) / (d : ℚ_[p]) =
        (N : ℚ_[p]) / (((q.den : ℕ) : ℚ_[p]) * ((d : ℕ) : ℚ_[p])) := by
      have hd_ne : ((d : ℕ) : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
      have hqd_ne : ((q.den : ℕ) : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
      have hnum_qp : ((q.den : ℕ) : ℚ_[p]) * (q : ℚ_[p]) = (q.num : ℚ_[p]) := by
        exact_mod_cast congrArg (Rat.cast : ℚ → ℚ_[p])
          (show ((q.den : ℕ) : ℚ) * q = (q.num : ℚ) by rw [mul_comm]; exact Rat.mul_den_eq_num q)
      rw [eq_div_iff (mul_ne_zero hqd_ne hd_ne)]
      dsimp [N]
      push_cast
      linear_combination (d : ℚ_[p]) * hnum_qp -
        (q.den : ℚ_[p]) * div_mul_cancel₀ (f : ℚ_[p]) hd_ne
    have hN_norm : ((N.natAbs : ℝ))⁻¹ ≤ ‖(N : ℚ_[p])‖ := by
      have : NeZero N.natAbs := ⟨Int.natAbs_ne_zero.mpr hN_ne⟩
      have h := _root_.Padic.inv_natCast_le_norm_natCast (p := p) N.natAbs
      rcases Int.natAbs_eq N with hN | hN
      · conv_rhs => rw [hN, Int.cast_natCast]
        exact h
      · conv_rhs => rw [hN, Int.cast_neg, Int.cast_natCast, norm_neg]
        exact h
    have hden_le1 : ‖((q.den : ℕ) : ℚ_[p]) * ((d : ℕ) : ℚ_[p])‖ ≤ 1 := by
      have h1 : ‖((q.den : ℕ) : ℚ_[p])‖ ≤ 1 := by
        simpa [PadicInt.norm_def] using PadicInt.norm_le_one ((q.den : ℕ) : ℤ_[p])
      have h2 : ‖((d : ℕ) : ℚ_[p])‖ ≤ 1 := by
        simpa [PadicInt.norm_def] using PadicInt.norm_le_one ((d : ℕ) : ℤ_[p])
      rw [norm_mul]
      exact (mul_le_mul h1 h2 (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
    have hden_pos : 0 < ‖((q.den : ℕ) : ℚ_[p]) * ((d : ℕ) : ℚ_[p])‖ :=
      norm_pos_iff.mpr (mul_ne_zero (Nat.cast_ne_zero.mpr q.den_nz)
        (Nat.cast_ne_zero.mpr hd_pos.ne'))
    set M : ℝ := max (|f| : ℝ) (d : ℝ)
    have hM1 : (1 : ℝ) ≤ M := one_le_max_abs_natCast hd_pos
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM1
    have hN_abs_le : (N.natAbs : ℝ) ≤ C * M := by
      have hcast : (N.natAbs : ℝ) = |(N : ℝ)| := by simp [Nat.cast_natAbs, Int.cast_abs]
      rw [hcast]
      dsimp [N, C]
      push_cast
      have hfM : |(f : ℝ)| ≤ M := le_max_left _ _
      have hdM : (d : ℝ) ≤ M := le_max_right _ _
      have hqd_abs : |(q.den : ℝ)| = (q.den : ℝ) := abs_of_nonneg (Nat.cast_nonneg _)
      have hd_abs : |(d : ℝ)| = (d : ℝ) := abs_of_nonneg (Nat.cast_nonneg _)
      calc |(q.num : ℝ) * (d : ℝ) - (f : ℝ) * (q.den : ℝ)|
          ≤ |(q.num : ℝ) * (d : ℝ)| + |(f : ℝ) * (q.den : ℝ)| := abs_sub _ _
        _ = |(q.num : ℝ)| * (d : ℝ) + |(f : ℝ)| * (q.den : ℝ) := by
            rw [abs_mul, abs_mul, hqd_abs, hd_abs]
        _ ≤ |(q.num : ℝ)| * M + M * (q.den : ℝ) := by gcongr
        _ = (|(q.num : ℝ)| + (q.den : ℝ)) * M := by ring
    have hN_nat_pos : (0 : ℝ) < N.natAbs := Nat.cast_pos.mpr (Int.natAbs_pos.mpr hN_ne)
    have hlow : (C * M)⁻¹ ≤ M ^ (-(1 + ε)) := by
      calc (C * M)⁻¹ ≤ (N.natAbs : ℝ)⁻¹ := inv_anti₀ hN_nat_pos hN_abs_le
        _ ≤ ‖(N : ℚ_[p])‖ := hN_norm
        _ ≤ ‖(N : ℚ_[p])‖ / ‖((q.den : ℕ) : ℚ_[p]) * ((d : ℕ) : ℚ_[p])‖ :=
              le_div_self (norm_nonneg _) hden_pos hden_le1
        _ = ‖(q : ℚ_[p]) - (f : ℚ_[p]) / (d : ℚ_[p])‖ := by rw [hdiff_eq, norm_div]
        _ ≤ M ^ (-(1 + ε)) := hnorm
    have hM_rpow : M ^ ε ≤ C := by
      rw [rpow_neg hM_pos.le,
        inv_le_inv₀ (mul_pos hC_pos hM_pos) (rpow_pos_of_pos hM_pos (1 + ε)),
        rpow_add hM_pos, rpow_one, mul_comm M (M ^ ε)] at hlow
      exact le_of_mul_le_mul_right hlow hM_pos
    have hM_le_B : M ≤ B := by
      calc M = (M ^ ε) ^ ε⁻¹ := by
            rw [← rpow_mul hM_pos.le, mul_inv_cancel₀ hε.ne', rpow_one]
        _ ≤ C ^ ε⁻¹ := rpow_le_rpow (rpow_nonneg hM_pos.le ε) hM_rpow (inv_nonneg.mpr hε.le)
        _ ≤ B := Nat.le_ceil _
    refine ⟨⟨?_, ?_⟩, hd_pos, ?_⟩
    · have hf_le : |(f : ℝ)| ≤ (B : ℝ) := (le_max_left _ _).trans hM_le_B
      rw [abs_le] at hf_le
      exact by exact_mod_cast hf_le.1
    · have hf_le : |(f : ℝ)| ≤ (B : ℝ) := (le_max_left _ _).trans hM_le_B
      rw [abs_le] at hf_le
      exact by exact_mod_cast hf_le.2
    · exact by exact_mod_cast (le_max_right _ _).trans hM_le_B

/-- The $p$-adic irrationality exponent of every rational number $q \in \mathbb{Q}$ equals $1$. -/
theorem irrationalityExponent_ratCast (p : ℕ) [Fact p.Prime] (q : ℚ) :
    irrationalityExponent p (q : ℚ_[p]) = 1 := by
  refine le_antisymm ?_ (one_le_irrationalityExponent p (q : ℚ_[p]))
  rw [irrationalityExponent_le_iff]
  intro μ hμ
  by_cases hμ1 : μ ≤ 1
  · exact ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal hμ1
  push Not at hμ1
  have hfin := finite_ratApproxPairs_ratCast p q (sub_pos.mpr hμ1)
  rw [add_sub_cancel] at hfin
  exact absurd hfin hμ

/-! ### $p$-Adic Roth's Theorem -/

private noncomputable def padicAbsValue (p : ℕ) [Fact p.Prime]
    (F : IntermediateField ℚ ℚ_[p]) : AbsoluteValue F ℝ where
  toFun y := ‖(y : ℚ_[p])‖
  map_mul' _ _ := norm_mul _ _
  nonneg' _ := norm_nonneg _
  eq_zero' _ := ⟨fun h ↦ Subtype.ext (norm_eq_zero.mp h), fun h ↦ by simp [h]⟩
  add_le' _ _ := norm_add_le _ _

private lemma liesOver_padicAbsValue (p : ℕ) [Fact p.Prime] (F : IntermediateField ℚ ℚ_[p]) :
    let vp : Nat.Primes := ⟨p, Fact.out⟩
    (padicAbsValue p F).LiesOver
      (NumberField.FinitePlace.mk
        ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm vp)).1 := by
  intro vp
  refine ⟨AbsoluteValue.ext fun q ↦ ?_⟩
  change ‖((algebraMap ℚ F q : F) : ℚ_[p])‖ =
    NumberField.FinitePlace.mk ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm vp) q
  rw [Nat.Primes.finitePlace_mk_apply]
  exact _root_.Padic.eq_padicNorm q

end Padic

/-- **$p$-adic Roth's theorem (`[B2004, Thm. 9.4]`)**: for every prime $p$, every $\xi \in
\mathbb{Q}_p$ that is algebraic over $\mathbb{Q}$ and irrational, and every $\varepsilon > 0$,
only finitely many reduced integer-natural pairs $(f, q) \in \mathbb{Z} \times \mathbb{N}$ with
$q > 0$ and $\gcd(|f|, q) = 1$ satisfy $\|\xi - f / q\|_p \le \max(|f|, q)^{-(2 + \varepsilon)}$. -/
theorem IsAlgebraic.finite_ratApproxPairs {p : ℕ} [Fact p.Prime] {ξ : ℚ_[p]}
    (hξ : _root_.IsAlgebraic ℚ ξ) (hirr : ∀ q : ℚ, (q : ℚ_[p]) ≠ ξ) {ε : ℝ} (hε : 0 < ε) :
    (Padic.ratApproxPairs p ξ (2 + ε)).Finite := by
  classical
  let F : IntermediateField ℚ ℚ_[p] := IntermediateField.adjoin ℚ {ξ}
  have : Algebra.IsAlgebraic ℚ F :=
    IntermediateField.isAlgebraic_adjoin (by simpa using hξ.isIntegral)
  let vp : Nat.Primes := ⟨p, Fact.out⟩
  let v : FinitePlace ℚ :=
    NumberField.FinitePlace.mk ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm vp)
  let a : F := ⟨ξ, IntermediateField.mem_adjoin_simple_self ℚ ξ⟩
  have hridout := NumberField.finite_simultaneous_ridout (K := ℚ) (F := F) ∅ {v}
    (fun _ ↦ Padic.padicAbsValue p F)
    (fun _ h ↦ (Finset.notMem_empty _ h).elim)
    (fun u hu ↦ by
      rw [Finset.mem_singleton.mp hu]
      exact Padic.liesOver_padicAbsValue p F)
    (fun _ ↦ a) hε
  let R : Set ℚ := {β : ℚ | min 1 ‖(β : ℚ_[p]) - ξ‖ ≤ Height.mulHeight₁ β ^ (-(2 : ℝ) - ε)}
  have hR_fin : R.Finite := by
    refine hridout.subset fun β hβ ↦ ?_
    simpa [R, Padic.padicAbsValue, a, Finset.prod_empty, Finset.prod_singleton] using hβ
  let fiber : ℚ → Set (ℤ × ℕ) := fun β ↦
    {r : ℤ × ℕ | r ∈ Padic.ratApproxPairs p ξ (2 + ε) ∧ (r.1 : ℚ) / (r.2 : ℚ) = β}
  have hfiber_fin : ∀ β ∈ R, (fiber β).Finite := fun β _ ↦ by
    have hne : ξ - (β : ℚ_[p]) ≠ 0 := sub_ne_zero.mpr (hirr β).symm
    have hδ_pos : 0 < ‖ξ - (β : ℚ_[p])‖ := norm_pos_iff.mpr hne
    set B : ℕ := ⌈‖ξ - (β : ℚ_[p])‖ ^ (-(2 + ε)⁻¹)⌉₊
    refine ((Set.finite_Icc (-(B : ℤ)) B).prod (Set.finite_Icc (1 : ℕ) B)).subset ?_
    rintro ⟨f, q⟩ ⟨hr, hfq⟩
    rw [Padic.mem_ratApproxPairs] at hr
    have hcast : ((f : ℚ_[p]) / (q : ℚ_[p])) = (β : ℚ_[p]) := by
      have := congrArg (Rat.cast : ℚ → ℚ_[p]) hfq
      simpa using this
    rw [hcast] at hr
    have hM_pos : (0 : ℝ) < max (|f| : ℝ) (q : ℝ) :=
      lt_of_lt_of_le zero_lt_one (Padic.one_le_max_abs_natCast hr.1)
    have hM_rpow : max (|f| : ℝ) (q : ℝ) ≤ ‖ξ - (β : ℚ_[p])‖ ^ (-(2 + ε)⁻¹) := by
      have h1 := rpow_le_rpow hδ_pos.le hr.2.2 (by positivity : 0 ≤ (2 + ε)⁻¹)
      rw [← rpow_mul hM_pos.le, neg_mul, mul_inv_cancel₀ (by linarith), rpow_neg_one] at h1
      have h2 := inv_anti₀ (rpow_pos_of_pos hδ_pos _) h1
      rwa [inv_inv, ← rpow_neg hδ_pos.le] at h2
    have hM_le_B : max (|f| : ℝ) (q : ℝ) ≤ B := hM_rpow.trans (Nat.le_ceil _)
    refine ⟨⟨?_, ?_⟩, hr.1, ?_⟩
    · have hf_le : |(f : ℝ)| ≤ (B : ℝ) := (le_max_left _ _).trans hM_le_B
      rw [abs_le] at hf_le
      exact by exact_mod_cast hf_le.1
    · have hf_le : |(f : ℝ)| ≤ (B : ℝ) := (le_max_left _ _).trans hM_le_B
      rw [abs_le] at hf_le
      exact by exact_mod_cast hf_le.2
    · exact by exact_mod_cast (le_max_right _ _).trans hM_le_B
  have hcov : Padic.ratApproxPairs p ξ (2 + ε) ⊆ ⋃ β ∈ R, fiber β := by
    rintro ⟨f, q⟩ hr
    rw [Padic.mem_ratApproxPairs] at hr
    set β : ℚ := (f : ℚ) / (q : ℚ)
    refine Set.mem_biUnion (x := β) ?_ ⟨hr, rfl⟩
    change min 1 ‖(β : ℚ_[p]) - ξ‖ ≤ Height.mulHeight₁ β ^ (-(2 : ℝ) - ε)
    have hH_le : Height.mulHeight₁ β ≤ max (|f| : ℝ) (q : ℝ) := by
      simpa [β, Int.cast_abs, Nat.abs_cast] using
        Rat.mulHeight₁_intCast_div_le f (Int.natCast_ne_zero.mpr hr.1.ne')
    have hcast : ((f : ℚ_[p]) / (q : ℚ_[p])) = (β : ℚ_[p]) := by simp [β]
    rw [hcast, norm_sub_rev] at hr
    have hle : ‖(β : ℚ_[p]) - ξ‖ ≤ Height.mulHeight₁ β ^ (-(2 : ℝ) - ε) := by
      calc ‖(β : ℚ_[p]) - ξ‖ ≤ (max (|f| : ℝ) (q : ℝ)) ^ (-(2 + ε)) := hr.2.2
        _ ≤ Height.mulHeight₁ β ^ (-(2 : ℝ) - ε) := by
            rw [show -(2 + ε) = -(2 : ℝ) - ε by ring]
            exact rpow_le_rpow_of_nonpos (Height.mulHeight₁_pos β) hH_le (by linarith)
    exact (min_le_right _ _).trans hle
  exact (hR_fin.biUnion hfiber_fin).subset hcov

/-- **$p$-adic Roth's theorem in lower-bound form**: for every prime $p$, every $\xi \in
\mathbb{Q}_p$ that is algebraic over $\mathbb{Q}$ and irrational, and every $\varepsilon > 0$,
there exists $c > 0$ such that $c \cdot \max(|f|, q)^{-2 - \varepsilon} \le \|\xi - f / q\|_p$
for all $f \in \mathbb{Z}$ and $q \in \mathbb{N}$ with $q > 0$. -/
theorem IsAlgebraic.exists_pos_mul_max_rpow_neg_le_norm_sub {p : ℕ} [Fact p.Prime] {ξ : ℚ_[p]}
    (hξ : _root_.IsAlgebraic ℚ ξ) (hirr : ∀ q : ℚ, (q : ℚ_[p]) ≠ ξ) {ε : ℝ} (hε : 0 < ε) :
    ∃ c > (0 : ℝ), ∀ (f : ℤ) (q : ℕ), 0 < q →
      c * (max (|f| : ℝ) (q : ℝ)) ^ (-2 - ε) ≤ ‖ξ - (f : ℚ_[p]) / (q : ℚ_[p])‖ := by
  set S : Set (ℤ × ℕ) := Padic.ratApproxPairs p ξ (2 + ε)
  have hS : S.Finite := IsAlgebraic.finite_ratApproxPairs hξ hirr hε
  obtain ⟨c₀, hc₀, hmin⟩ :
      ∃ c₀ > (0 : ℝ), ∀ r ∈ S,
        c₀ ≤ ‖ξ - (r.1 : ℚ_[p]) / (r.2 : ℚ_[p])‖ * (max (|r.1| : ℝ) (r.2 : ℝ)) ^ (2 + ε) := by
    rcases S.eq_empty_or_nonempty with hS0 | hSne
    · exact ⟨1, one_pos, by simp [hS0]⟩
    obtain ⟨r₀, hr₀, hrmin⟩ := Set.exists_min_image S
      (fun r : ℤ × ℕ ↦
        ‖ξ - (r.1 : ℚ_[p]) / (r.2 : ℚ_[p])‖ * (max (|r.1| : ℝ) (r.2 : ℝ)) ^ (2 + ε)) hS hSne
    have hne : ξ - (r₀.1 : ℚ_[p]) / (r₀.2 : ℚ_[p]) ≠ 0 := by
      have hcast : ((r₀.1 : ℚ_[p]) / (r₀.2 : ℚ_[p])) = (((r₀.1 : ℚ) / (r₀.2 : ℚ) : ℚ) : ℚ_[p]) := by
        simp
      rw [hcast]
      exact sub_ne_zero.mpr (hirr _).symm
    have hM₀ : (0 : ℝ) < max (|r₀.1| : ℝ) (r₀.2 : ℝ) :=
      lt_of_lt_of_le zero_lt_one (Padic.one_le_max_abs_natCast hr₀.1)
    exact ⟨_, mul_pos (norm_pos_iff.mpr hne) (rpow_pos_of_pos hM₀ (2 + ε)), hrmin⟩
  refine ⟨min c₀ 1, lt_min hc₀ one_pos, fun f q hq ↦ ?_⟩
  set β : ℚ := (f : ℚ) / (q : ℚ)
  set f' : ℤ := β.num
  set q' : ℕ := β.den
  have hq'_pos : 0 < q' := β.pos
  have hcop' : Nat.Coprime f'.natAbs q' := β.reduced
  have hβ_cast : (f' : ℚ_[p]) / (q' : ℚ_[p]) = (f : ℚ_[p]) / (q : ℚ_[p]) := by
    have h1 : ((f' : ℚ_[p]) / (q' : ℚ_[p])) = (β : ℚ_[p]) := by
      have hq : ((f' : ℚ) / (q' : ℚ)) = β := by simp [f', q', Rat.num_div_den]
      exact_mod_cast congrArg (Rat.cast : ℚ → ℚ_[p]) hq
    have h2 : ((f : ℚ_[p]) / (q : ℚ_[p])) = (β : ℚ_[p]) := by simp [β]
    exact h1.trans h2.symm
  have hq'_le : q' ≤ q := by
    have hdiv : Rat.divInt f (q : ℤ) = (f : ℚ) / (q : ℚ) := by rw [Rat.divInt_eq_div]; simp
    have hdvd : q' ∣ q := by
      have h := Rat.den_dvd f (q : ℤ)
      rw [hdiv] at h
      exact Int.natCast_dvd_natCast.mp h
    exact Nat.le_of_dvd hq hdvd
  have hf'_le : f'.natAbs ≤ f.natAbs := by
    have hrat_eq : (f' : ℚ) / (q' : ℚ) = (f : ℚ) / (q : ℚ) := by simp [f', q', β, Rat.num_div_den]
    have hq_ne : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
    have hq'_ne : (q' : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq'_pos.ne'
    have hmul_q : (f' : ℚ) * (q : ℚ) = (f : ℚ) * (q' : ℚ) :=
      (div_eq_div_iff hq'_ne hq_ne).mp hrat_eq
    have hmul_z : f' * (q : ℤ) = f * (q' : ℤ) := by exact_mod_cast hmul_q
    have hmul_n : f'.natAbs * q = f.natAbs * q' := by
      have h1 : (f' * (q : ℤ)).natAbs = (f * (q' : ℤ)).natAbs := congrArg Int.natAbs hmul_z
      simpa [Int.natAbs_mul] using h1
    have hle : f'.natAbs * q ≤ f.natAbs * q := by
      calc f'.natAbs * q = f.natAbs * q' := hmul_n
        _ ≤ f.natAbs * q := Nat.mul_le_mul_left _ hq'_le
    exact Nat.le_of_mul_le_mul_right hle hq
  have hM'_le : max (|f'| : ℝ) (q' : ℝ) ≤ max (|f| : ℝ) (q : ℝ) := by
    refine max_le ?_ ((by exact_mod_cast hq'_le : (q' : ℝ) ≤ q).trans (le_max_right _ _))
    have hf'_real : (|f'| : ℝ) ≤ (|f| : ℝ) := by
      have : (f'.natAbs : ℝ) ≤ (f.natAbs : ℝ) := by exact_mod_cast hf'_le
      simpa [Int.cast_abs, Nat.cast_natAbs] using this
    exact hf'_real.trans (le_max_left _ _)
  have hM'_pos : (0 : ℝ) < max (|f'| : ℝ) (q' : ℝ) :=
    lt_of_lt_of_le zero_lt_one (Padic.one_le_max_abs_natCast hq'_pos)
  have hpow' : (0 : ℝ) < (max (|f'| : ℝ) (q' : ℝ)) ^ (2 + ε) := rpow_pos_of_pos hM'_pos (2 + ε)
  have hbound' : min c₀ 1 * (max (|f'| : ℝ) (q' : ℝ)) ^ (-2 - ε) ≤
      ‖ξ - (f' : ℚ_[p]) / (q' : ℚ_[p])‖ := by
    rw [show (-2 - ε : ℝ) = -(2 + ε) by ring, rpow_neg hM'_pos.le, ← div_eq_mul_inv,
      div_le_iff₀ hpow']
    by_cases hrS : (f', q') ∈ S
    · exact (min_le_left _ _).trans (hmin (f', q') hrS)
    · have hlt : (max (|f'| : ℝ) (q' : ℝ)) ^ (-(2 + ε)) < ‖ξ - (f' : ℚ_[p]) / (q' : ℚ_[p])‖ :=
        lt_of_not_ge fun hle ↦ hrS ⟨hq'_pos, hcop', hle⟩
      rw [rpow_neg hM'_pos.le, inv_lt_iff_one_lt_mul₀' hpow'] at hlt
      exact (min_le_right _ _).trans (by linarith)
  have hrpow_le : (max (|f| : ℝ) (q : ℝ)) ^ (-2 - ε) ≤ (max (|f'| : ℝ) (q' : ℝ)) ^ (-2 - ε) :=
    rpow_le_rpow_of_nonpos hM'_pos hM'_le (by linarith)
  have hmin_nn : (0 : ℝ) ≤ min c₀ 1 := le_min hc₀.le zero_le_one
  calc min c₀ 1 * (max (|f| : ℝ) (q : ℝ)) ^ (-2 - ε)
      ≤ min c₀ 1 * (max (|f'| : ℝ) (q' : ℝ)) ^ (-2 - ε) :=
        mul_le_mul_of_nonneg_left hrpow_le hmin_nn
    _ ≤ ‖ξ - (f' : ℚ_[p]) / (q' : ℚ_[p])‖ := hbound'
    _ = ‖ξ - (f : ℚ_[p]) / (q : ℚ_[p])‖ := by rw [hβ_cast]

/-- Every algebraic irrational $\xi \in \mathbb{Q}_p$ has $p$-adic irrationality exponent at
most $2$. -/
theorem IsAlgebraic.padicIrrationalityExponent_le_two {p : ℕ} [Fact p.Prime] {ξ : ℚ_[p]}
    (hξ : _root_.IsAlgebraic ℚ ξ) (hirr : ∀ q : ℚ, (q : ℚ_[p]) ≠ ξ) :
    Padic.irrationalityExponent p ξ ≤ 2 := by
  rw [Padic.irrationalityExponent_le_iff]
  intro μ hμ
  by_cases hμ2 : μ ≤ 2
  · exact (ENNReal.ofReal_le_ofReal hμ2).trans (by norm_num)
  push Not at hμ2
  have hfin := IsAlgebraic.finite_ratApproxPairs hξ hirr (sub_pos.mpr hμ2)
  rw [add_sub_cancel] at hfin
  exact absurd hfin hμ

/-! ### Elementary Degree-$2$ Liouville Base Case -/

/-- **Elementary quadratic $p$-adic Liouville bound**: if $\xi \in \mathbb{Q}_p$ is algebraic
over $\mathbb{Q}$ with minimal polynomial of degree $2$, then there exists $c > 0$ such that
$c / \max(|f|, q)^2 \le \|\xi - f / q\|_p$ for every $f \in \mathbb{Z}$ and $q \in \mathbb{N}$
with $q > 0$, proved elementarily without invoking Roth's theorem. -/
theorem IsAlgebraic.exists_pos_mul_max_sq_inv_le_norm_sub_of_natDegree_eq_two
    {p : ℕ} [Fact p.Prime] {ξ : ℚ_[p]}
    (hξ : _root_.IsAlgebraic ℚ ξ) (hdeg : (minpoly ℚ ξ).natDegree = 2) :
    ∃ c > (0 : ℝ), ∀ (f : ℤ) (q : ℕ), 0 < q →
      c / (max (|f| : ℝ) (q : ℝ)) ^ 2 ≤ ‖ξ - (f : ℚ_[p]) / (q : ℚ_[p])‖ := by
  set P : Polynomial ℚ := minpoly ℚ ξ
  have hP_irr : Irreducible P := minpoly.irreducible hξ.isIntegral
  have hP_monic : P.Monic := minpoly.monic hξ.isIntegral
  have hP_aeval : Polynomial.aeval ξ P = 0 := minpoly.aeval ℚ ξ
  set d₀ : ℕ := (P.coeff 0).den
  set d₁ : ℕ := (P.coeff 1).den
  set d₂ : ℕ := (P.coeff 2).den
  set A : ℤ := (d₀ : ℤ) * (d₁ : ℤ) * (P.coeff 2).num
  set B : ℤ := (d₀ : ℤ) * (d₂ : ℤ) * (P.coeff 1).num
  set C₀ : ℤ := (d₁ : ℤ) * (d₂ : ℤ) * (P.coeff 0).num
  set D : ℕ := d₀ * d₁ * d₂
  have hD_pos : 0 < D := Nat.mul_pos (Nat.mul_pos (Rat.den_pos _) (Rat.den_pos _)) (Rat.den_pos _)
  have hP_expand : P = Polynomial.C (P.coeff 0) + Polynomial.C (P.coeff 1) * Polynomial.X +
      Polynomial.C (P.coeff 2) * Polynomial.X ^ 2 := by
    rw [Polynomial.as_sum_range_C_mul_X_pow P, hdeg]
    simp [Finset.sum_range_succ, add_assoc]
  have hABC_rat (r : ℚ) :
      (A : ℚ) * r ^ 2 + (B : ℚ) * r + (C₀ : ℚ) = (D : ℚ) * P.eval r := by
    have h0 : (d₀ : ℚ) * P.coeff 0 = (P.coeff 0).num := by
      rw [mul_comm]; exact Rat.mul_den_eq_num _
    have h1 : (d₁ : ℚ) * P.coeff 1 = (P.coeff 1).num := by
      rw [mul_comm]; exact Rat.mul_den_eq_num _
    have h2 : (d₂ : ℚ) * P.coeff 2 = (P.coeff 2).num := by
      rw [mul_comm]; exact Rat.mul_den_eq_num _
    have heval : P.eval r = P.coeff 0 + P.coeff 1 * r + P.coeff 2 * r ^ 2 := by
      conv_lhs => rw [hP_expand]
      simp [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        Polynomial.eval_pow]
    simp only [A, B, C₀, D, Int.cast_mul, Int.cast_natCast, Nat.cast_mul]
    rw [heval]
    linear_combination -((d₀ : ℚ) * (d₁ : ℚ) * r ^ 2 * h2 +
      (d₀ : ℚ) * (d₂ : ℚ) * r * h1 + (d₁ : ℚ) * (d₂ : ℚ) * h0)
  have hABC_ξ : (A : ℚ_[p]) * ξ ^ 2 + (B : ℚ_[p]) * ξ + (C₀ : ℚ_[p]) = 0 := by
    have h0 : ((d₀ : ℚ_[p]) * (P.coeff 0 : ℚ_[p])) = ((P.coeff 0).num : ℚ_[p]) := by
      exact_mod_cast (show (d₀ : ℚ) * P.coeff 0 = (P.coeff 0).num by
        rw [mul_comm]; exact Rat.mul_den_eq_num _)
    have h1 : ((d₁ : ℚ_[p]) * (P.coeff 1 : ℚ_[p])) = ((P.coeff 1).num : ℚ_[p]) := by
      exact_mod_cast (show (d₁ : ℚ) * P.coeff 1 = (P.coeff 1).num by
        rw [mul_comm]; exact Rat.mul_den_eq_num _)
    have h2 : ((d₂ : ℚ_[p]) * (P.coeff 2 : ℚ_[p])) = ((P.coeff 2).num : ℚ_[p]) := by
      exact_mod_cast (show (d₂ : ℚ) * P.coeff 2 = (P.coeff 2).num by
        rw [mul_comm]; exact Rat.mul_den_eq_num _)
    have haev : Polynomial.aeval ξ P =
        (P.coeff 0 : ℚ_[p]) + (P.coeff 1 : ℚ_[p]) * ξ + (P.coeff 2 : ℚ_[p]) * ξ ^ 2 := by
      conv_lhs => rw [hP_expand]
      simp [map_add, map_mul, map_pow]
    rw [haev] at hP_aeval
    simp only [A, B, C₀, Int.cast_mul, Int.cast_natCast]
    linear_combination -((d₀ : ℚ_[p]) * (d₁ : ℚ_[p]) * ξ ^ 2 * h2 +
      (d₀ : ℚ_[p]) * (d₂ : ℚ_[p]) * ξ * h1 + (d₁ : ℚ_[p]) * (d₂ : ℚ_[p]) * h0) +
      (d₀ : ℚ_[p]) * (d₁ : ℚ_[p]) * (d₂ : ℚ_[p]) * hP_aeval
  have hP_no_root : ∀ r : ℚ, P.eval r ≠ 0 := fun r hr ↦ by
    obtain ⟨Q, hQ⟩ := Polynomial.dvd_iff_isRoot.mpr hr
    have hdeg1 : (Polynomial.X - Polynomial.C r).natDegree = 1 := Polynomial.natDegree_X_sub_C r
    rcases hP_irr.isUnit_or_isUnit hQ with hu | hu
    · exact Polynomial.not_isUnit_X_sub_C r hu
    · have hQ0 : Q ≠ 0 := fun h0' ↦ by
        simp only [h0', mul_zero] at hQ
        exact hP_irr.ne_zero hQ
      have hdegQ : Q.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu
      have h2 := congrArg Polynomial.natDegree hQ
      rw [Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero r) hQ0, hdeg1, hdegQ, hdeg] at h2
      omega
  set K : ℝ := (|A| + |B| + |C₀| : ℝ) * max ‖ξ‖ 1
  have hA_ne : A ≠ 0 := by
    have hc2 : P.coeff 2 = 1 := by
      conv_lhs => rw [← hdeg]
      exact hP_monic.leadingCoeff
    have hd0 : d₀ ≠ 0 := (Rat.den_pos _).ne'
    have hd1 : d₁ ≠ 0 := (Rat.den_pos _).ne'
    dsimp [A]
    rw [hc2]
    simp [hd0, hd1]
  have hK_pos : 0 < K := by
    have hsum : (0 : ℝ) < |A| + |B| + |C₀| := by
      have : (0 : ℝ) < (|A| : ℝ) := by exact_mod_cast abs_pos.mpr hA_ne
      positivity
    exact mul_pos hsum (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
  refine ⟨min 1 K⁻¹, lt_min one_pos (inv_pos.mpr hK_pos), fun f q hq ↦ ?_⟩
  set M : ℝ := max (|f| : ℝ) (q : ℝ)
  have hM1 : (1 : ℝ) ≤ M := Padic.one_le_max_abs_natCast hq
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM1
  by_cases hfar : 1 ≤ ‖ξ - (f : ℚ_[p]) / (q : ℚ_[p])‖
  · calc min 1 K⁻¹ / M ^ 2 ≤ 1 / 1 ^ 2 := by
          gcongr
          exact min_le_left _ _
      _ = 1 := by norm_num
      _ ≤ ‖ξ - (f : ℚ_[p]) / (q : ℚ_[p])‖ := hfar
  push Not at hfar
  set N : ℤ := A * f ^ 2 + B * f * (q : ℤ) + C₀ * (q : ℤ) ^ 2
  have hN_ne : N ≠ 0 := by
    intro hN0
    have hq_ne : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
    have hrat0 :
        (A : ℚ) * ((f : ℚ) / (q : ℚ)) ^ 2 + (B : ℚ) * ((f : ℚ) / (q : ℚ)) + (C₀ : ℚ) = 0 := by
      have hcast : (N : ℚ) = 0 := by exact_mod_cast hN0
      dsimp [N] at hcast
      push_cast at hcast
      field_simp [hq_ne]
      linarith
    rw [hABC_rat] at hrat0
    exact hP_no_root ((f : ℚ) / (q : ℚ))
      ((mul_eq_zero.mp hrat0).resolve_left (Nat.cast_ne_zero.mpr hD_pos.ne'))
  have hN_norm_ge : ((N.natAbs : ℝ))⁻¹ ≤ ‖(N : ℚ_[p])‖ := by
    have : NeZero N.natAbs := ⟨Int.natAbs_ne_zero.mpr hN_ne⟩
    have h := _root_.Padic.inv_natCast_le_norm_natCast (p := p) N.natAbs
    rcases Int.natAbs_eq N with hN | hN
    · conv_rhs => rw [hN, Int.cast_natCast]
      exact h
    · conv_rhs => rw [hN, Int.cast_neg, Int.cast_natCast, norm_neg]
      exact h
  have hN_abs_le : (N.natAbs : ℝ) ≤ (|A| + |B| + |C₀| : ℝ) * M ^ 2 := by
    have hcast : (N.natAbs : ℝ) = |(N : ℝ)| := by simp [Nat.cast_natAbs, Int.cast_abs]
    rw [hcast]
    dsimp [N]
    push_cast
    have hfM : |(f : ℝ)| ≤ M := le_max_left _ _
    have hqM : |(q : ℝ)| ≤ M := by rw [abs_of_nonneg (Nat.cast_nonneg q)]; exact le_max_right _ _
    calc |(A : ℝ) * (f : ℝ) ^ 2 + (B : ℝ) * (f : ℝ) * (q : ℝ) + (C₀ : ℝ) * (q : ℝ) ^ 2|
        ≤ |(A : ℝ) * (f : ℝ) ^ 2 + (B : ℝ) * (f : ℝ) * (q : ℝ)| + |(C₀ : ℝ) * (q : ℝ) ^ 2| :=
          abs_add_le _ _
      _ ≤ |(A : ℝ) * (f : ℝ) ^ 2| + |(B : ℝ) * (f : ℝ) * (q : ℝ)| + |(C₀ : ℝ) * (q : ℝ) ^ 2| := by
          gcongr; exact abs_add_le _ _
      _ = |(A : ℝ)| * |(f : ℝ)| ^ 2 + |(B : ℝ)| * |(f : ℝ)| * |(q : ℝ)| +
            |(C₀ : ℝ)| * |(q : ℝ)| ^ 2 := by
          simp [abs_mul]
      _ ≤ |(A : ℝ)| * M ^ 2 + |(B : ℝ)| * M * M + |(C₀ : ℝ)| * M ^ 2 := by gcongr
      _ = (|(A : ℝ)| + |(B : ℝ)| + |(C₀ : ℝ)|) * M ^ 2 := by ring
  have hN_fac : (N : ℚ_[p]) =
      (q : ℚ_[p]) ^ 2 * ((f : ℚ_[p]) / (q : ℚ_[p]) - ξ) *
        ((A : ℚ_[p]) * ((f : ℚ_[p]) / (q : ℚ_[p]) + ξ) + (B : ℚ_[p])) := by
    have hq_ne : (q : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
    dsimp [N]
    push_cast
    calc (A : ℚ_[p]) * (f : ℚ_[p]) ^ 2 + (B : ℚ_[p]) * (f : ℚ_[p]) * (q : ℚ_[p]) +
          (C₀ : ℚ_[p]) * (q : ℚ_[p]) ^ 2
        = ((A : ℚ_[p]) * (f : ℚ_[p]) ^ 2 + (B : ℚ_[p]) * (f : ℚ_[p]) * (q : ℚ_[p]) +
            (C₀ : ℚ_[p]) * (q : ℚ_[p]) ^ 2) -
            (q : ℚ_[p]) ^ 2 * ((A : ℚ_[p]) * ξ ^ 2 + (B : ℚ_[p]) * ξ + (C₀ : ℚ_[p])) := by
          rw [hABC_ξ, mul_zero, sub_zero]
      _ = (q : ℚ_[p]) ^ 2 * ((f : ℚ_[p]) / (q : ℚ_[p]) - ξ) *
            ((A : ℚ_[p]) * ((f : ℚ_[p]) / (q : ℚ_[p]) + ξ) + (B : ℚ_[p])) := by
          field_simp [hq_ne]
          ring
  have hlin_le : ‖(A : ℚ_[p]) * ((f : ℚ_[p]) / (q : ℚ_[p]) + ξ) + (B : ℚ_[p])‖ ≤ max ‖ξ‖ 1 := by
    have hfrac_le : ‖(f : ℚ_[p]) / (q : ℚ_[p])‖ ≤ max ‖ξ‖ 1 := by
      have heq : (f : ℚ_[p]) / (q : ℚ_[p]) = ξ + -(ξ - (f : ℚ_[p]) / (q : ℚ_[p])) := by ring
      rw [heq]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (le_max_left _ _) ?_)
      rw [norm_neg]
      exact hfar.le.trans (le_max_right _ _)
    have hsum_le : ‖(f : ℚ_[p]) / (q : ℚ_[p]) + ξ‖ ≤ max ‖ξ‖ 1 :=
      (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hfrac_le (le_max_left _ _))
    have hA_le1 : ‖(A : ℚ_[p])‖ ≤ 1 := by
      simpa [PadicInt.norm_def] using PadicInt.norm_le_one (A : ℤ_[p])
    have hB_le1 : ‖(B : ℚ_[p])‖ ≤ 1 := by
      simpa [PadicInt.norm_def] using PadicInt.norm_le_one (B : ℤ_[p])
    refine (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le ?_ (hB_le1.trans (le_max_right _ _)))
    rw [norm_mul]
    exact (mul_le_mul hA_le1 hsum_le (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hq_norm_le1 : ‖(q : ℚ_[p])‖ ≤ 1 := by
    simpa [PadicInt.norm_def] using PadicInt.norm_le_one (q : ℤ_[p])
  have hN_norm_le : ‖(N : ℚ_[p])‖ ≤ ‖ξ - (f : ℚ_[p]) / (q : ℚ_[p])‖ * max ‖ξ‖ 1 := by
    rw [hN_fac, norm_mul, norm_mul, norm_pow, norm_sub_rev]
    calc ‖(q : ℚ_[p])‖ ^ 2 * ‖ξ - (f : ℚ_[p]) / (q : ℚ_[p])‖ *
          ‖(A : ℚ_[p]) * ((f : ℚ_[p]) / (q : ℚ_[p]) + ξ) + (B : ℚ_[p])‖
        ≤ 1 ^ 2 * ‖ξ - (f : ℚ_[p]) / (q : ℚ_[p])‖ * max ‖ξ‖ 1 := by gcongr
      _ = ‖ξ - (f : ℚ_[p]) / (q : ℚ_[p])‖ * max ‖ξ‖ 1 := by ring
  have hN_nat_pos : (0 : ℝ) < N.natAbs := Nat.cast_pos.mpr (Int.natAbs_pos.mpr hN_ne)
  calc min 1 K⁻¹ / M ^ 2
      ≤ K⁻¹ / M ^ 2 := div_le_div_of_nonneg_right (min_le_right _ _) (sq_nonneg M)
    _ = ((|A| + |B| + |C₀| : ℝ) * M ^ 2)⁻¹ * (max ‖ξ‖ 1)⁻¹ := by
          dsimp [K]
          rw [mul_inv, div_eq_mul_inv, mul_inv]
          ring
    _ ≤ (N.natAbs : ℝ)⁻¹ * (max ‖ξ‖ 1)⁻¹ :=
          mul_le_mul_of_nonneg_right (inv_anti₀ hN_nat_pos hN_abs_le)
            (inv_nonneg.mpr (lt_of_lt_of_le zero_lt_one (le_max_right _ _)).le)
    _ ≤ ‖(N : ℚ_[p])‖ * (max ‖ξ‖ 1)⁻¹ :=
          mul_le_mul_of_nonneg_right hN_norm_ge
            (inv_nonneg.mpr (lt_of_lt_of_le zero_lt_one (le_max_right _ _)).le)
    _ ≤ (‖ξ - (f : ℚ_[p]) / (q : ℚ_[p])‖ * max ‖ξ‖ 1) * (max ‖ξ‖ 1)⁻¹ :=
          mul_le_mul_of_nonneg_right hN_norm_le
            (inv_nonneg.mpr (lt_of_lt_of_le zero_lt_one (le_max_right _ _)).le)
    _ = ‖ξ - (f : ℚ_[p]) / (q : ℚ_[p])‖ :=
          mul_inv_cancel_right₀ (lt_of_lt_of_le zero_lt_one (le_max_right _ _)).ne' _

/-- **Elementary degree-$2$ Roth finiteness**: if $\xi \in \mathbb{Q}_p$ is algebraic over
$\mathbb{Q}$ with minimal polynomial of degree $2$ and $\varepsilon > 0$, then
`PaperLib.Padic.ratApproxPairs p ξ (2 + ε)` is finite (proved elementarily without Roth's
theorem). -/
theorem IsAlgebraic.finite_ratApproxPairs_of_natDegree_eq_two
    {p : ℕ} [Fact p.Prime] {ξ : ℚ_[p]}
    (hξ : _root_.IsAlgebraic ℚ ξ) (hdeg : (minpoly ℚ ξ).natDegree = 2) {ε : ℝ} (hε : 0 < ε) :
    (Padic.ratApproxPairs p ξ (2 + ε)).Finite := by
  obtain ⟨c, hc, hbound⟩ :=
    IsAlgebraic.exists_pos_mul_max_sq_inv_le_norm_sub_of_natDegree_eq_two hξ hdeg
  set N : ℕ := ⌈c⁻¹ ^ ε⁻¹⌉₊
  refine ((Set.finite_Icc (-(N : ℤ)) N).prod (Set.finite_Icc (1 : ℕ) N)).subset ?_
  rintro ⟨f, q⟩ ⟨hq, -, hr⟩
  set M : ℝ := max (|f| : ℝ) (q : ℝ)
  have hM1 : (1 : ℝ) ≤ M := Padic.one_le_max_abs_natCast hq
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM1
  have hle : c / M ^ 2 ≤ M ^ (-(2 + ε)) := (hbound f q hq).trans hr
  have hmul : c ≤ M ^ (-ε) := by
    have h1 := (div_le_iff₀ (sq_pos_of_pos hM_pos)).mp hle
    calc c ≤ M ^ (-(2 + ε)) * M ^ 2 := h1
      _ = M ^ (-(2 + ε)) * M ^ (2 : ℝ) := by rw [rpow_two]
      _ = M ^ (-(2 + ε) + 2) := (rpow_add hM_pos _ _).symm
      _ = M ^ (-ε) := by ring_nf
  have hpow : M ^ ε ≤ c⁻¹ := by
    rw [rpow_neg hM_pos.le] at hmul
    exact (le_inv_comm₀ (rpow_pos_of_pos hM_pos ε) hc).mpr hmul
  have hM_le_N : M ≤ N := by
    calc M = (M ^ ε) ^ ε⁻¹ := by
          rw [← rpow_mul hM_pos.le, mul_inv_cancel₀ hε.ne', rpow_one]
      _ ≤ c⁻¹ ^ ε⁻¹ := rpow_le_rpow (rpow_nonneg hM_pos.le ε) hpow (inv_nonneg.mpr hε.le)
      _ ≤ N := Nat.le_ceil _
  refine ⟨⟨?_, ?_⟩, hq, ?_⟩
  · have hf_le : |(f : ℝ)| ≤ (N : ℝ) := (le_max_left _ _).trans hM_le_N
    rw [abs_le] at hf_le
    exact by exact_mod_cast hf_le.1
  · have hf_le : |(f : ℝ)| ≤ (N : ℝ) := (le_max_left _ _).trans hM_le_N
    rw [abs_le] at hf_le
    exact by exact_mod_cast hf_le.2
  · exact by exact_mod_cast (le_max_right _ _).trans hM_le_N

/-! ### Factorial Liouville Sharpness Counterexample -/

namespace PadicInt

variable (p : ℕ) [Fact p.Prime]

/-- The $p$-adic factorial Liouville series $\sum_{k=0}^{\infty} p^{k!} \in \mathbb{Z}_p$. -/
@[expose]
noncomputable def liouvilleFactorial : ℤ_[p] :=
  ∑' k : ℕ, (p : ℤ_[p]) ^ (Nat.factorial k)

/-- Definitional unfolding of `PaperLib.PadicInt.liouvilleFactorial`. -/
theorem liouvilleFactorial_def :
    liouvilleFactorial p = ∑' k : ℕ, (p : ℤ_[p]) ^ (Nat.factorial k) :=
  rfl

end PadicInt

namespace Padic

private lemma summable_pow_factorial (p : ℕ) [Fact p.Prime] :
    Summable fun k : ℕ ↦ (p : ℤ_[p]) ^ (Nat.factorial k) := by
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hgeom : Summable fun k : ℕ ↦ ((p : ℝ)⁻¹) ^ k :=
    summable_geometric_of_lt_one (inv_nonneg.mpr hp_pos.le) (inv_lt_one_of_one_lt₀ hp1)
  refine .of_norm_bounded hgeom fun k ↦ ?_
  rw [norm_pow, _root_.PadicInt.norm_p]
  exact pow_le_pow_of_le_one (inv_nonneg.mpr hp_pos.le)
    (inv_le_one_of_one_le₀ hp1.le) (Nat.self_le_factorial k)

/-- **Algebraicity sharpness (Liouville finiteness counterexample)**: for every prime $p$ and
every real exponent $\kappa \in \mathbb{R}$, the factorial Liouville series
$\sum_{k=0}^{\infty} p^{k!}$ admits infinitely many rational approximation pairs in
`PaperLib.Padic.ratApproxPairs`. -/
theorem infinite_ratApproxPairs_liouvilleFactorial (p : ℕ) [Fact p.Prime] (κ : ℝ) :
    (ratApproxPairs p (PadicInt.liouvilleFactorial p : ℚ_[p]) κ).Infinite := by
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (max 2 (2 * κ + 2))
  let s : ℕ → ℕ := fun n ↦ ∑ k ∈ Finset.range (n + 1), p ^ (Nat.factorial k)
  let g : ℕ → ℤ × ℕ := fun m ↦ ((s (m + N₀) : ℤ), 1)
  have hs_mono : StrictMono s := strictMono_nat_of_lt_succ fun n ↦ by
    dsimp [s]
    have hsucc : ∑ k ∈ Finset.range (n + 1 + 1), p ^ Nat.factorial k =
        (∑ k ∈ Finset.range (n + 1), p ^ Nat.factorial k) + p ^ Nat.factorial (n + 1) :=
      Finset.sum_range_succ _ (n + 1)
    rw [hsucc]
    have hpos : 0 < p ^ Nat.factorial (n + 1) := pow_pos (Fact.out : p.Prime).pos _
    omega
  have hginj : Function.Injective g := fun m₁ m₂ hab ↦ by
    have h1 : (s (m₁ + N₀) : ℤ) = (s (m₂ + N₀) : ℤ) := congrArg Prod.fst hab
    have h2 := hs_mono.injective (by exact_mod_cast h1)
    omega
  refine (Set.infinite_range_of_injective hginj).mono ?_
  rintro _ ⟨m, rfl⟩
  rw [mem_ratApproxPairs]
  refine ⟨one_pos, Nat.coprime_one_right _, ?_⟩
  dsimp [g]
  set n : ℕ := m + N₀
  have hsplit : PadicInt.liouvilleFactorial p - (s n : ℤ_[p]) =
      ∑' j : ℕ, (p : ℤ_[p]) ^ (Nat.factorial (j + (n + 1))) := by
    rw [PadicInt.liouvilleFactorial_def,
      ← (summable_pow_factorial p).sum_add_tsum_nat_add (n + 1)]
    dsimp [s]
    push_cast
    ring
  have hnorm_sub : ‖((PadicInt.liouvilleFactorial p : ℤ_[p]) : ℚ_[p]) -
      ((s n : ℤ) : ℚ_[p]) / ((1 : ℕ) : ℚ_[p])‖ ≤ (p : ℝ) ^ (-(Nat.factorial (n + 1) : ℤ)) := by
    have hcast : ((s n : ℤ) : ℚ_[p]) / ((1 : ℕ) : ℚ_[p]) = ((s n : ℤ_[p]) : ℚ_[p]) := by simp
    rw [hcast, ← _root_.PadicInt.coe_sub, ← _root_.PadicInt.norm_def, hsplit]
    refine norm_le_zpow_neg_of_pow_dvd
      ⟨∑' j : ℕ, (p : ℤ_[p]) ^ (Nat.factorial (j + (n + 1)) - Nat.factorial (n + 1)), ?_⟩
    have hsum_j : Summable fun j : ℕ ↦
        (p : ℤ_[p]) ^ (Nat.factorial (j + (n + 1)) - Nat.factorial (n + 1)) := by
      have hgeom : Summable fun j : ℕ ↦ ((p : ℝ)⁻¹) ^ j :=
        summable_geometric_of_lt_one (inv_nonneg.mpr hp_pos.le) (inv_lt_one_of_one_lt₀ hp1)
      refine .of_norm_bounded hgeom fun j ↦ ?_
      rw [norm_pow, _root_.PadicInt.norm_p]
      refine pow_le_pow_of_le_one (inv_nonneg.mpr hp_pos.le) (inv_le_one_of_one_le₀ hp1.le) ?_
      have hfac_j : Nat.factorial (n + 1) + j ≤ Nat.factorial (j + (n + 1)) := by
        rcases Nat.eq_zero_or_pos j with rfl | hjpos
        · simp
        · have h1 : 1 ≤ Nat.factorial (n + 1) := Nat.factorial_pos _
          have h2 : Nat.factorial (n + 1) ≤ Nat.factorial (j + n) :=
            Nat.factorial_le (by omega)
          have h3 : (j + (n + 1)) * Nat.factorial (j + n) = Nat.factorial (j + (n + 1)) := by
            rw [show j + (n + 1) = (j + n) + 1 by omega, Nat.factorial_succ]
          have hmul : (j + 1) * Nat.factorial (n + 1) ≤
              (j + (n + 1)) * Nat.factorial (j + n) :=
            Nat.mul_le_mul (by omega) h2
          nlinarith
      omega
    rw [← hsum_j.tsum_mul_left]
    congr 1
    ext j
    rw [← pow_add, Nat.add_sub_of_le (Nat.factorial_le (Nat.le_add_left (n + 1) j))]
  have hs_le : (s n : ℝ) ≤ (p : ℝ) ^ (Nat.factorial n + n + 1) := by
    have hs_nat : s n ≤ p ^ (Nat.factorial n + n + 1) := by
      dsimp [s]
      have hterm : ∑ k ∈ Finset.range (n + 1), p ^ Nat.factorial k ≤
          ∑ _ ∈ Finset.range (n + 1), p ^ Nat.factorial n :=
        Finset.sum_le_sum fun k hk ↦
          pow_le_pow_right₀ (Fact.out : p.Prime).one_le
            (Nat.factorial_le (Nat.le_of_lt_succ (Finset.mem_range.mp hk)))
      have hn1 : n + 1 ≤ p ^ (n + 1) :=
        Nat.lt_two_pow_self.le.trans (pow_le_pow_left' (Fact.out : p.Prime).two_le (n + 1))
      calc ∑ k ∈ Finset.range (n + 1), p ^ Nat.factorial k
          ≤ (n + 1) * p ^ Nat.factorial n := by simpa using hterm
        _ ≤ p ^ (n + 1) * p ^ Nat.factorial n := Nat.mul_le_mul_right _ hn1
        _ = p ^ (Nat.factorial n + n + 1) := by rw [← pow_add]; congr 1; ring
    exact_mod_cast hs_nat
  have hs_ge1 : (1 : ℝ) ≤ (s n : ℝ) := by
    have : 1 ≤ s n := by
      dsimp [s]
      rw [Finset.sum_range_succ']
      have hp_one : 1 ≤ p := (Fact.out : p.Prime).one_le
      simp only [Nat.factorial_zero, pow_one]
      omega
    exact_mod_cast this
  have hmax : max (|((s n : ℤ) : ℝ)|) ((1 : ℕ) : ℝ) = (s n : ℝ) := by
    push_cast
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    exact max_eq_left hs_ge1
  refine hnorm_sub.trans ?_
  rw [hmax]
  by_cases hκ : κ ≤ 0
  · calc (p : ℝ) ^ (-(Nat.factorial (n + 1) : ℤ)) ≤ 1 :=
          zpow_le_one_of_nonpos₀ hp1.le (by omega)
      _ ≤ (s n : ℝ) ^ (-κ) := one_le_rpow hs_ge1 (neg_nonneg.mpr hκ)
  push Not at hκ
  have hn_ge_N0 : (N₀ : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.le_add_left N₀ m
  have hn_gt2 : 2 < (n : ℝ) := (lt_of_le_of_lt (le_max_left _ _) hN₀).trans_le hn_ge_N0
  have hn_gt_k1 : 2 * κ + 2 < (n : ℝ) := (lt_of_le_of_lt (le_max_right _ _) hN₀).trans_le hn_ge_N0
  have hn1_le_fac : (n : ℝ) + 1 ≤ (Nat.factorial n : ℝ) := by
    have hn2 : 2 < n := by exact_mod_cast hn_gt2
    have hn3 : 3 ≤ n := by omega
    have hnat : ∀ k : ℕ, 3 ≤ k → k + 1 ≤ Nat.factorial k := fun k ↦ by
      induction k with
      | zero => omega
      | succ k ih =>
        intro hk
        have hk2 : 2 ≤ k := by omega
        rcases Nat.lt_or_ge k 3 with hk3 | hk3
        · interval_cases k; decide
        · have h1 := ih hk3
          have h2 : 1 ≤ Nat.factorial k := Nat.factorial_pos k
          rw [Nat.factorial_succ]
          nlinarith
    exact_mod_cast hnat n hn3
  have hexp : (-(Nat.factorial (n + 1) : ℤ) : ℝ) ≤ -κ * ((Nat.factorial n + n + 1 : ℕ) : ℝ) := by
    have hfac_succ : (Nat.factorial (n + 1) : ℝ) = ((n : ℝ) + 1) * (Nat.factorial n : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    push_cast
    rw [hfac_succ]
    have hfac_pos : (0 : ℝ) < Nat.factorial n := Nat.cast_pos.mpr (Nat.factorial_pos n)
    have h1 : κ * ((Nat.factorial n : ℝ) + (n : ℝ) + 1) ≤
        (κ + 1) * ((Nat.factorial n : ℝ) + (n : ℝ) + 1) := by nlinarith
    have h2 : (κ + 1) * ((Nat.factorial n : ℝ) + (n : ℝ) + 1) ≤
        (2 * κ + 2) * (Nat.factorial n : ℝ) := by nlinarith
    have h3 : (2 * κ + 2) * (Nat.factorial n : ℝ) ≤
        ((n : ℝ) + 1) * (Nat.factorial n : ℝ) := by nlinarith
    linarith
  calc (p : ℝ) ^ (-(Nat.factorial (n + 1) : ℤ))
      = (p : ℝ) ^ (-(Nat.factorial (n + 1) : ℤ) : ℝ) := by
          rw [← rpow_intCast]; push_cast; rfl
    _ ≤ (p : ℝ) ^ (-κ * ((Nat.factorial n + n + 1 : ℕ) : ℝ)) :=
          rpow_le_rpow_of_exponent_le hp1.le hexp
    _ = ((p : ℝ) ^ (Nat.factorial n + n + 1)) ^ (-κ) := by
          rw [mul_comm, rpow_mul hp_pos.le, rpow_natCast]
    _ ≤ (s n : ℝ) ^ (-κ) :=
          rpow_le_rpow_of_nonpos (by positivity) hs_le (by linarith)

/-- The $p$-adic irrationality exponent of the factorial Liouville series
$\sum_{k=0}^{\infty} p^{k!}$ equals $\infty$. -/
theorem irrationalityExponent_liouvilleFactorial (p : ℕ) [Fact p.Prime] :
    irrationalityExponent p (PadicInt.liouvilleFactorial p : ℚ_[p]) = ⊤ := by
  apply top_unique
  rw [← ENNReal.iSup_natCast]
  refine iSup_le fun n ↦ ?_
  simpa using le_irrationalityExponent_of_infinite
    (infinite_ratApproxPairs_liouvilleFactorial p n)

/-- **Transcendence of the $p$-adic factorial Liouville series**: for every prime $p$, the
series $\sum_{k=0}^{\infty} p^{k!} \in \mathbb{Z}_p$ is not algebraic over $\mathbb{Q}$. -/
theorem not_isAlgebraic_liouvilleFactorial (p : ℕ) [Fact p.Prime] :
    ¬ _root_.IsAlgebraic ℚ ((PadicInt.liouvilleFactorial p : ℤ_[p]) : ℚ_[p]) := by
  intro halg
  by_cases hirr : ∀ q : ℚ, (q : ℚ_[p]) ≠ ((PadicInt.liouvilleFactorial p : ℤ_[p]) : ℚ_[p])
  · exact (infinite_ratApproxPairs_liouvilleFactorial p (2 + 1))
      (IsAlgebraic.finite_ratApproxPairs halg hirr zero_lt_one)
  · push Not at hirr
    obtain ⟨q, hq⟩ := hirr
    have hp_pos : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
    let s : ℕ → ℕ := fun n ↦ ∑ k ∈ Finset.range (n + 1), p ^ (Nat.factorial k)
    have hsplit (n : ℕ) : PadicInt.liouvilleFactorial p - (s n : ℤ_[p]) =
        ∑' j : ℕ, (p : ℤ_[p]) ^ (Nat.factorial (j + (n + 1))) := by
      rw [PadicInt.liouvilleFactorial_def,
        ← (summable_pow_factorial p).sum_add_tsum_nat_add (n + 1)]
      dsimp [s]
      push_cast
      ring
    have hnorm_sub (n : ℕ) :
        ‖(q : ℚ_[p]) - (s n : ℚ_[p])‖ ≤ (p : ℝ) ^ (-(Nat.factorial (n + 1) : ℤ)) := by
      have hcast : ((s n : ℕ) : ℚ_[p]) = ((s n : ℤ_[p]) : ℚ_[p]) := by simp
      rw [hq, hcast, ← _root_.PadicInt.coe_sub, ← _root_.PadicInt.norm_def, hsplit n]
      refine norm_le_zpow_neg_of_pow_dvd
        ⟨∑' j : ℕ, (p : ℤ_[p]) ^ (Nat.factorial (j + (n + 1)) - Nat.factorial (n + 1)), ?_⟩
      have hsum_j : Summable fun j : ℕ ↦
          (p : ℤ_[p]) ^ (Nat.factorial (j + (n + 1)) - Nat.factorial (n + 1)) := by
        have hgeom : Summable fun j : ℕ ↦ ((p : ℝ)⁻¹) ^ j :=
          summable_geometric_of_lt_one (inv_nonneg.mpr hp_pos.le) (inv_lt_one_of_one_lt₀ hp1)
        refine .of_norm_bounded hgeom fun j ↦ ?_
        rw [norm_pow, _root_.PadicInt.norm_p]
        refine pow_le_pow_of_le_one (inv_nonneg.mpr hp_pos.le) (inv_le_one_of_one_le₀ hp1.le) ?_
        have hfac_j : Nat.factorial (n + 1) + j ≤ Nat.factorial (j + (n + 1)) := by
          rcases Nat.eq_zero_or_pos j with rfl | hjpos
          · simp
          · have h1 : 1 ≤ Nat.factorial (n + 1) := Nat.factorial_pos _
            have h2 : Nat.factorial (n + 1) ≤ Nat.factorial (j + n) :=
              Nat.factorial_le (by omega)
            have h3 : (j + (n + 1)) * Nat.factorial (j + n) = Nat.factorial (j + (n + 1)) := by
              rw [show j + (n + 1) = (j + n) + 1 by omega, Nat.factorial_succ]
            have hmul : (j + 1) * Nat.factorial (n + 1) ≤
                (j + (n + 1)) * Nat.factorial (j + n) :=
              Nat.mul_le_mul (by omega) h2
            nlinarith
        omega
      rw [← hsum_j.tsum_mul_left]
      congr 1
      ext j
      rw [← pow_add, Nat.add_sub_of_le (Nat.factorial_le (Nat.le_add_left (n + 1) j))]
    have hdiff_ne (n : ℕ) : (q - (s n : ℚ)) ≠ 0 := by
      intro h0
      have hnorm1 := hnorm_sub (n + 1)
      have hqsn : q = (s n : ℚ) := sub_eq_zero.mp h0
      have hsub : (s (n + 1) : ℚ) - (s n : ℚ) = ((p ^ Nat.factorial (n + 1) : ℕ) : ℚ) := by
        dsimp [s]; rw [Finset.sum_range_succ]; push_cast; ring
      have hsub_qp : ((s (n + 1) : ℚ) : ℚ_[p]) - ((s n : ℚ) : ℚ_[p]) =
          (p : ℚ_[p]) ^ Nat.factorial (n + 1) := by
        exact_mod_cast congrArg (Rat.cast : ℚ → ℚ_[p]) hsub
      have hqsn_qp : (q : ℚ_[p]) = ((s n : ℚ) : ℚ_[p]) := congrArg Rat.cast hqsn
      have hsn_qp : ((s n : ℚ) : ℚ_[p]) = (s n : ℚ_[p]) := by simp
      have hsn1_qp : ((s (n + 1) : ℚ) : ℚ_[p]) = (s (n + 1) : ℚ_[p]) := by simp
      have hdiff_qp : (q : ℚ_[p]) - (s (n + 1) : ℚ_[p]) =
          -((p : ℚ_[p]) ^ Nat.factorial (n + 1)) := by
        linear_combination hqsn_qp - hsub_qp + hsn1_qp
      rw [hdiff_qp, norm_neg, norm_pow, _root_.Padic.norm_p, inv_pow, ← zpow_natCast,
        ← zpow_neg] at hnorm1
      have hlt : (Nat.factorial (n + 1) : ℤ) < (Nat.factorial (n + 2) : ℤ) := by
        exact_mod_cast (Nat.factorial_lt (Nat.succ_pos n)).mpr (by omega)
      have hzpow := zpow_lt_zpow_right₀ hp1 (neg_lt_neg hlt)
      linarith
    obtain ⟨M, hM⟩ := exists_nat_gt (|((q.num : ℝ))| + (q.den : ℝ))
    let n := M + 3
    have hq_eq : (q : ℚ_[p]) - (s n : ℚ_[p]) =
        (((q.num - (q.den : ℤ) * (s n : ℤ)) : ℤ) : ℚ_[p]) / ((q.den : ℕ) : ℚ_[p]) := by
      have hqd : ((q.den : ℕ) : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
      have hnum : ((q.den : ℕ) : ℚ) * q = (q.num : ℚ) := by
        rw [mul_comm]; exact Rat.mul_den_eq_num q
      have hnum_qp : ((q.den : ℕ) : ℚ_[p]) * (q : ℚ_[p]) = (q.num : ℚ_[p]) := by
        exact_mod_cast congrArg (Rat.cast : ℚ → ℚ_[p]) hnum
      rw [eq_div_iff hqd]
      push_cast
      linear_combination hnum_qp
    set numZ : ℤ := q.num - (q.den : ℤ) * (s n : ℤ)
    have hnumZ_ne : numZ ≠ 0 := by
      intro h0
      apply hdiff_ne n
      have hq_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
      have hcast : (numZ : ℚ) = 0 := by exact_mod_cast h0
      dsimp [numZ] at hcast
      push_cast at hcast
      have hnum : (q.num : ℚ) = q * (q.den : ℚ) := (Rat.mul_den_eq_num q).symm
      rw [hnum] at hcast
      exact sub_eq_zero.mpr (mul_right_cancel₀ hq_ne (by linarith))
    have hnum_norm : ((numZ.natAbs : ℝ))⁻¹ ≤ ‖(numZ : ℚ_[p])‖ := by
      have : NeZero numZ.natAbs := ⟨Int.natAbs_ne_zero.mpr hnumZ_ne⟩
      have h := _root_.Padic.inv_natCast_le_norm_natCast (p := p) numZ.natAbs
      rcases Int.natAbs_eq numZ with hN | hN
      · conv_rhs => rw [hN, Int.cast_natCast]
        exact h
      · conv_rhs => rw [hN, Int.cast_neg, Int.cast_natCast, norm_neg]
        exact h
    have hqden_le1 : ‖((q.den : ℕ) : ℚ_[p])‖ ≤ 1 := by
      simpa [_root_.PadicInt.norm_def] using _root_.PadicInt.norm_le_one ((q.den : ℕ) : ℤ_[p])
    have hlow : ((numZ.natAbs : ℝ))⁻¹ ≤ (p : ℝ) ^ (-(Nat.factorial (n + 1) : ℤ)) := by
      calc ((numZ.natAbs : ℝ))⁻¹ ≤ ‖(numZ : ℚ_[p])‖ := hnum_norm
        _ ≤ ‖(numZ : ℚ_[p])‖ / ‖((q.den : ℕ) : ℚ_[p])‖ :=
              le_div_self (norm_nonneg _) (norm_pos_iff.mpr (Nat.cast_ne_zero.mpr q.den_nz))
                hqden_le1
        _ = ‖(q : ℚ_[p]) - (s n : ℚ_[p])‖ := by rw [hq_eq, norm_div]
        _ ≤ (p : ℝ) ^ (-(Nat.factorial (n + 1) : ℤ)) := hnorm_sub n
    have hnumZ_pos : (0 : ℝ) < numZ.natAbs := Nat.cast_pos.mpr (Int.natAbs_pos.mpr hnumZ_ne)
    have hbig : (p : ℝ) ^ (Nat.factorial (n + 1)) ≤ (numZ.natAbs : ℝ) := by
      rw [zpow_neg, zpow_natCast] at hlow
      exact (inv_le_inv₀ hnumZ_pos (pow_pos hp_pos _)).mp hlow
    have hs_le_n : (s n : ℝ) ≤ (p : ℝ) ^ (Nat.factorial n + n + 1) := by
      have hs_nat : s n ≤ p ^ (Nat.factorial n + n + 1) := by
        dsimp [s]
        have hterm : ∑ k ∈ Finset.range (n + 1), p ^ Nat.factorial k ≤
            ∑ _ ∈ Finset.range (n + 1), p ^ Nat.factorial n :=
          Finset.sum_le_sum fun k hk ↦
            pow_le_pow_right₀ (Fact.out : p.Prime).one_le
              (Nat.factorial_le (Nat.le_of_lt_succ (Finset.mem_range.mp hk)))
        have hn1 : n + 1 ≤ p ^ (n + 1) :=
          Nat.lt_two_pow_self.le.trans (pow_le_pow_left' (Fact.out : p.Prime).two_le (n + 1))
        calc ∑ k ∈ Finset.range (n + 1), p ^ Nat.factorial k
            ≤ (n + 1) * p ^ Nat.factorial n := by simpa using hterm
          _ ≤ p ^ (n + 1) * p ^ Nat.factorial n := Nat.mul_le_mul_right _ hn1
          _ = p ^ (Nat.factorial n + n + 1) := by rw [← pow_add]; congr 1; ring
      exact_mod_cast hs_nat
    have hnum_lt : (numZ.natAbs : ℝ) < (p : ℝ) ^ (Nat.factorial (n + 1)) := by
      have hcast : (numZ.natAbs : ℝ) = |(numZ : ℝ)| := by simp [Nat.cast_natAbs, Int.cast_abs]
      rw [hcast]
      dsimp [numZ]
      push_cast
      have hM_le_n : (M : ℝ) ≤ (n : ℝ) + 1 := by
        have : M ≤ n + 1 := by omega
        exact_mod_cast this
      have hq_lt_n1 : |(q.num : ℝ)| + (q.den : ℝ) < (n : ℝ) + 1 := hM.trans_le hM_le_n
      have hn1_le_p : (n : ℝ) + 1 ≤ (p : ℝ) ^ (n + 1) := by
        have : n + 1 ≤ p ^ (n + 1) :=
          Nat.lt_two_pow_self.le.trans (pow_le_pow_left' (Fact.out : p.Prime).two_le (n + 1))
        exact_mod_cast this
      have hqd_abs : |(q.den : ℝ)| = (q.den : ℝ) := abs_of_nonneg (Nat.cast_nonneg _)
      have hsn_abs : |(s n : ℝ)| = (s n : ℝ) := abs_of_nonneg (Nat.cast_nonneg _)
      have h1 : |(q.num : ℝ) - (q.den : ℝ) * (s n : ℝ)| ≤
          |(q.num : ℝ)| + (q.den : ℝ) * (s n : ℝ) := by
        calc |(q.num : ℝ) - (q.den : ℝ) * (s n : ℝ)|
            ≤ |(q.num : ℝ)| + |(q.den : ℝ) * (s n : ℝ)| := abs_sub _ _
          _ = |(q.num : ℝ)| + (q.den : ℝ) * (s n : ℝ) := by
              rw [abs_mul, hqd_abs, hsn_abs]
      have h2 : |(q.num : ℝ)| + (q.den : ℝ) * (s n : ℝ) ≤
          (|(q.num : ℝ)| + (q.den : ℝ)) * (p : ℝ) ^ (Nat.factorial n + n + 1) := by
        have hpow1 : (1 : ℝ) ≤ (p : ℝ) ^ (Nat.factorial n + n + 1) := one_le_pow₀ hp1.le
        have hqd_nn : (0 : ℝ) ≤ q.den := Nat.cast_nonneg _
        have hqnum_nn : (0 : ℝ) ≤ |(q.num : ℝ)| := abs_nonneg _
        nlinarith
      have h3 : (|(q.num : ℝ)| + (q.den : ℝ)) * (p : ℝ) ^ (Nat.factorial n + n + 1) <
          (p : ℝ) ^ (Nat.factorial n + 2 * n + 2) := by
        calc _ < ((n : ℝ) + 1) * (p : ℝ) ^ (Nat.factorial n + n + 1) :=
              mul_lt_mul_of_pos_right hq_lt_n1 (pow_pos hp_pos _)
          _ ≤ (p : ℝ) ^ (n + 1) * (p : ℝ) ^ (Nat.factorial n + n + 1) :=
              mul_le_mul_of_nonneg_right hn1_le_p (pow_nonneg hp_pos.le _)
          _ = (p : ℝ) ^ (Nat.factorial n + 2 * n + 2) := by
              rw [← pow_add]; congr 1; ring
      have h4 : (p : ℝ) ^ (Nat.factorial n + 2 * n + 2) ≤ (p : ℝ) ^ (Nat.factorial (n + 1)) := by
        refine pow_le_pow_right₀ hp1.le ?_
        have hfac : Nat.factorial (n + 1) = (n + 1) * Nat.factorial n := Nat.factorial_succ n
        have hn_fac : n ≤ Nat.factorial n := Nat.self_le_factorial n
        nlinarith [show 3 ≤ n by omega]
      linarith
    linarith

/-- Witness that algebraicity cannot be dropped from $p$-adic Roth's theorem: for every prime $p$,
there exists $\xi \in \mathbb{Q}_p$ (namely `PaperLib.PadicInt.liouvilleFactorial p`) that is not
algebraic over $\mathbb{Q}$ and admits infinitely many rational approximation pairs at every real
exponent $\kappa \in \mathbb{R}$. -/
theorem exists_not_isAlgebraic_infinite_ratApproxPairs (p : ℕ) [Fact p.Prime] :
    ∃ ξ : ℚ_[p], ¬ _root_.IsAlgebraic ℚ ξ ∧ ∀ κ : ℝ, (ratApproxPairs p ξ κ).Infinite :=
  ⟨(PadicInt.liouvilleFactorial p : ℚ_[p]),
    not_isAlgebraic_liouvilleFactorial p,
    infinite_ratApproxPairs_liouvilleFactorial p⟩

end Padic

end PaperLib

