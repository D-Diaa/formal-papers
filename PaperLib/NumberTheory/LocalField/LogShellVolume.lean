module

public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.Normed.Algebra.Logarithm
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.NumberTheory.LocalField.Basic
public import Mathlib.NumberTheory.Padics.LocalField
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import TauCeti.NumberTheory.LocalField.AbsoluteRamificationIndex
public import TauCeti.NumberTheory.LocalField.Different.Basic
public import TauCeti.NumberTheory.LocalField.Padic

import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.NumberTheory.LocalField.Different.Wild
import TauCeti.NumberTheory.LocalField.ExpLog
import TauCeti.NumberTheory.LocalField.Logarithm

/-!
# Local-Field Log-Shell Parameters, Holomorphic Hulls, and Normalized Log-Volume

This module develops quantitative local-field invariants and measure-theoretic log-volume
machinery in $p$-adic and Archimedean Arakelov geometry, proved under standard Lean axioms:

1. **Different index**: `LocalField.differentIndex p k = d(k / ℚ_[p]) / e(k / ℚ_[p])` for a
   finite compatible extension $k / \mathbb{Q}_p$, bounded below by $1 - 1/e$, equal to
   $1 - 1/e$ in the tamely ramified case, and vanishing in the unramified case.
2. **$p$-adic log-shell numerical parameters**: `LocalField.padicLogShellParamA`,
   `LocalField.padicLogShellParamB`, and `LocalField.padicDifferentBound`, with sharp formulas for
   $e \le p - 2$, exact evaluations for $p - 1 \le e \le p(p - 1)$, logarithmic upper bounds for
   $e \ge p - 1$, and compatibility with $v_p(2p)$.
3. **Power series, log-shells, holomorphic hulls, and normalized log-volume**:
   `LocalField.padicExpSeries`, `LocalField.padicLogOneAddSeries`,
   `LocalField.complexUnitBall`, `LocalField.complexLogShell`, `LocalField.padicLogShell`,
   `LocalField.padicHolomorphicHull`, `LocalField.complexHolomorphicHull`, and
   `LocalField.normalizedLogVolume` with monotonicity and real scaling laws.
4. **Concrete witnesses**: positive and negative numerical and membership witnesses.
-/

public section

open Filter MeasureTheory Set Topology ValuativeRel IsLocalRing IsNonarchimedeanLocalField
open scoped Pointwise

namespace LocalField

/-! ### 1. Different index of a finite extension `k / ℚ_[p]` -/

section DifferentIndex

/-- The different index of a finite compatible extension `k / ℚ_[p]`, defined as the ratio of
the different exponent `d(k / ℚ_[p])` to the ramification index `e(k / ℚ_[p])`. -/
@[expose]
noncomputable def differentIndex (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [ValuativeRel k]
    [TopologicalSpace k] [IsNonarchimedeanLocalField k] [Algebra ℚ_[p] k]
    [ValuativeExtension ℚ_[p] k] : ℚ :=
  (TauCeti.differentExponent ℚ_[p] k : ℚ) / (TauCeti.ramificationIndex ℚ_[p] k : ℚ)

/-- Unfolding lemma for `differentIndex`. -/
theorem differentIndex_def (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [ValuativeRel k]
    [TopologicalSpace k] [IsNonarchimedeanLocalField k] [Algebra ℚ_[p] k]
    [ValuativeExtension ℚ_[p] k] :
    differentIndex p k =
      (TauCeti.differentExponent ℚ_[p] k : ℚ) / (TauCeti.ramificationIndex ℚ_[p] k : ℚ) :=
  rfl

/-- The different index of a finite extension `k / ℚ_[p]` is nonnegative. -/
theorem differentIndex_nonneg (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [ValuativeRel k]
    [TopologicalSpace k] [IsNonarchimedeanLocalField k] [Algebra ℚ_[p] k]
    [ValuativeExtension ℚ_[p] k] :
    0 ≤ differentIndex p k := by
  rw [differentIndex_def]
  positivity

/-- Dedekind's different lower bound in normalized form: `1 - 1 / e ≤ differentIndex p k`. -/
theorem differentIndex_ge_one_sub_inv (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [ValuativeRel k]
    [TopologicalSpace k] [IsNonarchimedeanLocalField k] [Algebra ℚ_[p] k]
    [ValuativeExtension ℚ_[p] k] [FiniteDimensional ℚ_[p] k] :
    1 - 1 / (TauCeti.ramificationIndex ℚ_[p] k : ℚ) ≤ differentIndex p k := by
  have : Algebra.IsIntegral ℚ_[p] k := Algebra.IsIntegral.of_finite ℚ_[p] k
  have : Algebra.IsSeparable ℚ_[p] k := Algebra.IsSeparable.of_integral ℚ_[p] k
  have he : 0 < TauCeti.ramificationIndex ℚ_[p] k := TauCeti.ramificationIndex_pos
  have he_q : (0 : ℚ) < TauCeti.ramificationIndex ℚ_[p] k := Nat.cast_pos.mpr he
  have hdiff := TauCeti.ramificationIndex_sub_one_le_differentExponent ℚ_[p] k
  have hq : (TauCeti.ramificationIndex ℚ_[p] k : ℚ) - 1 ≤
      (TauCeti.differentExponent ℚ_[p] k : ℚ) := by
    have hcast := Nat.cast_le (α := ℚ).mpr hdiff
    push_cast [Nat.cast_sub he] at hcast
    exact hcast
  rw [differentIndex_def, one_sub_div he_q.ne']
  exact div_le_div_of_nonneg_right hq he_q.le

/-- In a tamely ramified extension `k / ℚ_[p]`, `differentIndex p k = 1 - 1 / e`. -/
theorem differentIndex_eq_one_sub_inv_of_isTamelyRamified (p : ℕ) [Fact p.Prime] (k : Type*)
    [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    [Algebra ℚ_[p] k] [ValuativeExtension ℚ_[p] k] [FiniteDimensional ℚ_[p] k]
    (ht : TauCeti.IsTamelyRamified ℚ_[p] k) :
    differentIndex p k = 1 - 1 / (TauCeti.ramificationIndex ℚ_[p] k : ℚ) := by
  have : Algebra.IsIntegral ℚ_[p] k := Algebra.IsIntegral.of_finite ℚ_[p] k
  have : Algebra.IsSeparable ℚ_[p] k := Algebra.IsSeparable.of_integral ℚ_[p] k
  have he : 0 < TauCeti.ramificationIndex ℚ_[p] k := TauCeti.ramificationIndex_pos
  have he_q : (0 : ℚ) < TauCeti.ramificationIndex ℚ_[p] k := Nat.cast_pos.mpr he
  have hdiff := (TauCeti.differentExponent_eq_ramificationIndex_sub_one_iff ℚ_[p] k).2 ht
  rw [differentIndex_def, hdiff, Nat.cast_sub he, Nat.cast_one, one_sub_div he_q.ne']

/-- In an unramified extension `k / ℚ_[p]`, the different index vanishes. -/
theorem differentIndex_eq_zero_of_isUnramified (p : ℕ) [Fact p.Prime] (k : Type*)
    [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    [Algebra ℚ_[p] k] [ValuativeExtension ℚ_[p] k] [FiniteDimensional ℚ_[p] k]
    [TauCeti.IsUnramified ℚ_[p] k] :
    differentIndex p k = 0 := by
  have : Algebra.IsIntegral ℚ_[p] k := Algebra.IsIntegral.of_finite ℚ_[p] k
  have : Algebra.IsSeparable ℚ_[p] k := Algebra.IsSeparable.of_integral ℚ_[p] k
  rw [differentIndex_def, (TauCeti.differentExponent_eq_zero_iff ℚ_[p] k).2 ‹_›,
    Nat.cast_zero, zero_div]

/-- The different index of `ℚ_[p]` over itself is zero. -/
@[simp]
theorem differentIndex_padic (p : ℕ) [Fact p.Prime] : differentIndex p ℚ_[p] = 0 := by
  have : TauCeti.IsUnramified ℚ_[p] ℚ_[p] := by
    rw [TauCeti.isUnramified_iff_normalizedValuation_algebraMap]
    intro x
    simp
  exact differentIndex_eq_zero_of_isUnramified p ℚ_[p]

end DifferentIndex

/-! ### 2. `p`-adic log-shell numerical parameters -/

section NumericalParameters

/-- Upper log-shell parameter `a_p(e) = ⌈(e + 1) / (p - 1)⌉ / e`. -/
@[expose]
def padicLogShellParamA (p e : ℕ) : ℚ :=
  (Nat.ceil ((e + 1 : ℚ) / (p - 1 : ℚ)) : ℚ) / (e : ℚ)

/-- Lower log-shell parameter `b_p(e) = sup_{n ≥ 0} (n - p^n / e)`. -/
@[expose]
noncomputable def padicLogShellParamB (p e : ℕ) : ℝ :=
  ⨆ n : ℕ, (n : ℝ) - ((p : ℝ) ^ n) / (e : ℝ)

/-- Ramification-based different upper bound `d_p(e)`: `1 + v_p(e)` when `p ∣ e`, and
`1 - 1 / e` otherwise. -/
@[expose]
def padicDifferentBound (p e : ℕ) : ℚ :=
  if p ∣ e then (1 + padicValNat p e : ℚ) else 1 - 1 / (e : ℚ)

/-- Unfolding lemma for `padicLogShellParamA`. -/
theorem padicLogShellParamA_def (p e : ℕ) :
    padicLogShellParamA p e = (Nat.ceil ((e + 1 : ℚ) / (p - 1 : ℚ)) : ℚ) / (e : ℚ) :=
  rfl

/-- Unfolding lemma for `padicLogShellParamB`. -/
theorem padicLogShellParamB_def (p e : ℕ) :
    padicLogShellParamB p e = ⨆ n : ℕ, (n : ℝ) - ((p : ℝ) ^ n) / (e : ℝ) :=
  rfl

/-- Unfolding lemma for `padicDifferentBound`. -/
theorem padicDifferentBound_def (p e : ℕ) :
    padicDifferentBound p e =
      if p ∣ e then (1 + padicValNat p e : ℚ) else 1 - 1 / (e : ℚ) :=
  rfl

private lemma paramB_succ_sub (p e m : ℕ) (he : (e : ℝ) ≠ 0) :
    ((m + 1 : ℕ) : ℝ) - (p : ℝ) ^ (m + 1) / e - ((m : ℝ) - (p : ℝ) ^ m / e) =
      ((e : ℝ) - ((p : ℝ) - 1) * (p : ℝ) ^ m) / e := by
  push_cast; field_simp; ring

private lemma paramB_antitone_from {p e m₀ : ℕ} (hp : 1 ≤ p) (he : 0 < e)
    (hm₀ : (e : ℝ) ≤ ((p : ℝ) - 1) * (p : ℝ) ^ m₀) (k : ℕ) :
    ((m₀ + k : ℕ) : ℝ) - (p : ℝ) ^ (m₀ + k) / e ≤ (m₀ : ℝ) - (p : ℝ) ^ m₀ / e := by
  have he_pos : (0 : ℝ) < e := Nat.cast_pos.mpr he
  have hp_one : (1 : ℝ) ≤ p := Nat.one_le_cast.mpr hp
  induction k with
  | zero => simp
  | succ k ih =>
      refine le_trans ?_ ih
      have hpow : (p : ℝ) ^ m₀ ≤ (p : ℝ) ^ (m₀ + k) :=
        pow_le_pow_right₀ hp_one (Nat.le_add_right m₀ k)
      have hstep : (e : ℝ) ≤ ((p : ℝ) - 1) * (p : ℝ) ^ (m₀ + k) :=
        hm₀.trans (mul_le_mul_of_nonneg_left hpow (sub_nonneg.mpr hp_one))
      have hdiff := paramB_succ_sub p e (m₀ + k) he_pos.ne'
      have hnonpos : ((e : ℝ) - ((p : ℝ) - 1) * (p : ℝ) ^ (m₀ + k)) / e ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hstep) he_pos.le
      rw [← add_assoc]; linarith

/-- For a prime `p` and `e > 0`, the sequence `n ↦ n - p ^ n / e` is bounded above. -/
theorem bddAbove_padicLogShellParamB_range {p e : ℕ} (hp : p.Prime) (he : 0 < e) :
    BddAbove (Set.range fun n : ℕ ↦ (n : ℝ) - ((p : ℝ) ^ n) / (e : ℝ)) := by
  refine ⟨(e : ℝ), ?_⟩
  rintro _ ⟨n, rfl⟩
  rcases le_or_gt n e with hle | hgt
  · have : (n : ℝ) ≤ e := Nat.cast_le.mpr hle
    have : 0 ≤ ((p : ℝ) ^ n) / (e : ℝ) := by positivity
    linarith
  · have hm₀ : (e : ℝ) ≤ ((p : ℝ) - 1) * (p : ℝ) ^ e := by
      have hp1 : (1 : ℝ) ≤ (p : ℝ) - 1 := by
        have : (2 : ℝ) ≤ p := Nat.cast_le.mpr hp.two_le; linarith
      have hle_pow : (e : ℝ) ≤ (p : ℝ) ^ e := by exact_mod_cast (Nat.lt_pow_self hp.one_lt).le
      nlinarith
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hgt.le
    have hant := paramB_antitone_from hp.pos he hm₀ k
    have : 0 ≤ ((p : ℝ) ^ e) / (e : ℝ) := by positivity
    linarith

/-- Lower bound `-(1 / e) ≤ padicLogShellParamB p e` obtained from `n = 0`. -/
theorem neg_inv_le_padicLogShellParamB {p e : ℕ} (hp : p.Prime) (he : 0 < e) :
    -(1 / (e : ℝ)) ≤ padicLogShellParamB p e := by
  have h0 : -(1 / (e : ℝ)) = ((0 : ℕ) : ℝ) - ((p : ℝ) ^ 0) / (e : ℝ) := by simp
  rw [padicLogShellParamB_def, h0]
  exact le_ciSup (bddAbove_padicLogShellParamB_range hp he) 0

/-- Lower bound `1 / e ≤ padicLogShellParamA p e` for `p.Prime` and `0 < e`. -/
theorem inv_le_padicLogShellParamA {p e : ℕ} (hp : p.Prime) (he : 0 < e) :
    1 / (e : ℚ) ≤ padicLogShellParamA p e := by
  have hp_sub : (0 : ℚ) < (p : ℚ) - 1 := sub_pos.mpr (Nat.one_lt_cast.mpr hp.one_lt)
  have he_q : (0 : ℚ) < e := Nat.cast_pos.mpr he
  have hceil : 1 ≤ Nat.ceil ((e + 1 : ℚ) / (p - 1 : ℚ)) := Nat.ceil_pos.mpr (by positivity)
  rw [padicLogShellParamA_def]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hceil) he_q.le

/-- Upper bound `padicLogShellParamA p e ≤ 1 / (p - 1) + 1 / e` for `p.Prime` and `0 < e`. -/
theorem padicLogShellParamA_le {p e : ℕ} (hp : p.Prime) (he : 0 < e) :
    padicLogShellParamA p e ≤ 1 / (p - 1 : ℚ) + 1 / (e : ℚ) := by
  have hp_sub : (0 : ℚ) < (p : ℚ) - 1 := sub_pos.mpr (Nat.one_lt_cast.mpr hp.one_lt)
  have he_q : (0 : ℚ) < e := Nat.cast_pos.mpr he
  set m := Nat.ceil ((e + 1 : ℚ) / (p - 1 : ℚ))
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ceil_pos.mpr (by positivity) : 0 < m).ne'
  have hm_eq : m = k + 1 := hk
  have hk_lt : (k : ℚ) < (e + 1 : ℚ) / (p - 1 : ℚ) :=
    Nat.lt_ceil.mp (hm_eq ▸ Nat.lt_succ_self k : k < m)
  have hk_mul : k * (p - 1) < e + 1 := by
    have h1 := (lt_div_iff₀ hp_sub).1 hk_lt
    have h2 : ((k * (p - 1) : ℕ) : ℚ) < ((e + 1 : ℕ) : ℚ) := by
      push_cast [Nat.cast_sub hp.pos]; exact h1
    exact Nat.cast_lt.mp h2
  have hm_mul : (m : ℚ) * ((p : ℚ) - 1) ≤ (e : ℚ) + ((p : ℚ) - 1) := by
    have hq : (((k + 1) * (p - 1) : ℕ) : ℚ) ≤ ((e + (p - 1) : ℕ) : ℚ) :=
      Nat.cast_le.mpr (by rw [Nat.add_one_mul]; omega)
    push_cast [Nat.cast_sub hp.pos] at hq
    simpa [hm_eq] using hq
  rw [padicLogShellParamA_def]
  have hdiv : (m : ℚ) / (e : ℚ) ≤ ((e : ℚ) + ((p : ℚ) - 1)) / ((e : ℚ) * ((p : ℚ) - 1)) := by
    rw [div_le_div_iff₀ he_q (mul_pos he_q hp_sub)]; nlinarith
  exact hdiv.trans_eq (by field_simp)

/-- In the small-ramification regime `e ≤ p - 2`, `padicLogShellParamA p e = 1 / e`. -/
theorem padicLogShellParamA_eq_inv_of_le {p e : ℕ} (hp : p.Prime) (he : 0 < e)
    (h : e ≤ p - 2) :
    padicLogShellParamA p e = 1 / (e : ℚ) := by
  have hp_sub : (0 : ℚ) < (p : ℚ) - 1 := sub_pos.mpr (Nat.one_lt_cast.mpr hp.one_lt)
  have hle_q : (e + 1 : ℚ) / ((p : ℚ) - 1) ≤ 1 := by
    rw [div_le_one hp_sub]
    have : ((e + 1 : ℕ) : ℚ) ≤ ((p - 1 : ℕ) : ℚ) := Nat.cast_le.mpr (by omega)
    push_cast [Nat.cast_sub hp.pos] at this
    exact this
  have hceil : Nat.ceil ((e + 1 : ℚ) / ((p : ℚ) - 1)) = 1 :=
    le_antisymm (Nat.ceil_le.mpr (by simpa using hle_q)) (Nat.ceil_pos.mpr (by positivity))
  rw [padicLogShellParamA_def, hceil, Nat.cast_one]

/-- In the small-ramification regime `e ≤ p - 2`, `padicLogShellParamB p e = -(1 / e)`. -/
theorem padicLogShellParamB_eq_neg_inv_of_le {p e : ℕ} (hp : p.Prime) (he : 0 < e)
    (h : e ≤ p - 2) :
    padicLogShellParamB p e = -(1 / (e : ℝ)) := by
  refine le_antisymm ?_ (neg_inv_le_padicLogShellParamB hp he)
  rw [padicLogShellParamB_def]
  refine ciSup_le fun n ↦ ?_
  have hm₀ : (e : ℝ) ≤ ((p : ℝ) - 1) * (p : ℝ) ^ 0 := by
    have hq : (e : ℝ) ≤ ((p - 1 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
    push_cast [Nat.cast_sub hp.pos] at hq
    simpa using hq
  simpa using paramB_antitone_from hp.pos he hm₀ n

/-- In the small-ramification regime `e ≤ p - 2`, `a_p(e) + b_p(e) = 0`. -/
theorem padicLogShellParamA_add_paramB_eq_zero_of_le {p e : ℕ} (hp : p.Prime) (he : 0 < e)
    (h : e ≤ p - 2) :
    (padicLogShellParamA p e : ℝ) + padicLogShellParamB p e = 0 := by
  rw [padicLogShellParamA_eq_inv_of_le hp he h, padicLogShellParamB_eq_neg_inv_of_le hp he h]
  push_cast; ring

/-- In the intermediate ramification regime `p - 1 ≤ e ≤ p * (p - 1)`,
`padicLogShellParamB p e = 1 - p / e`. -/
theorem padicLogShellParamB_eq_one_sub_of_le {p e : ℕ} (hp : p.Prime) (h1 : p - 1 ≤ e)
    (h2 : e ≤ p * (p - 1)) :
    padicLogShellParamB p e = 1 - (p : ℝ) / (e : ℝ) := by
  have he : 0 < e := lt_of_lt_of_le (Nat.sub_pos_of_lt hp.one_lt) h1
  have he_pos : (0 : ℝ) < e := Nat.cast_pos.mpr he
  refine le_antisymm ?_ ?_
  · rw [padicLogShellParamB_def]
    refine ciSup_le fun n ↦ ?_
    rcases n with _ | m
    · have h01 : ((0 : ℕ) : ℝ) - (p : ℝ) ^ 0 / e ≤ ((1 : ℕ) : ℝ) - (p : ℝ) ^ 1 / e := by
        have hdiff := paramB_succ_sub p e 0 he_pos.ne'
        have h1r : ((p - 1 : ℕ) : ℝ) ≤ e := Nat.cast_le.mpr h1
        push_cast [Nat.cast_sub hp.pos] at h1r
        have hnonneg : 0 ≤ ((e : ℝ) - ((p : ℝ) - 1) * (p : ℝ) ^ 0) / e :=
          div_nonneg (by simpa using sub_nonneg.mpr h1r) he_pos.le
        linarith
      simpa using h01
    · have hm₁ : (e : ℝ) ≤ ((p : ℝ) - 1) * (p : ℝ) ^ 1 := by
        have h2r : (e : ℝ) ≤ ((p * (p - 1) : ℕ) : ℝ) := Nat.cast_le.mpr h2
        push_cast [Nat.cast_sub hp.pos] at h2r; nlinarith
      have hant := paramB_antitone_from hp.pos he hm₁ m
      rw [add_comm 1 m] at hant; simpa using hant
  · have h1_eq : 1 - (p : ℝ) / (e : ℝ) = ((1 : ℕ) : ℝ) - ((p : ℝ) ^ 1) / (e : ℝ) := by simp
    rw [padicLogShellParamB_def, h1_eq]
    exact le_ciSup (bddAbove_padicLogShellParamB_range hp he) 1

/-- Logarithmic upper bound on `padicLogShellParamB p e` for `p - 1 ≤ e`:
`padicLogShellParamB p e ≤ Real.log (e / (p - 1)) / Real.log p + 1 - p / e`. -/
theorem padicLogShellParamB_le_log {p e : ℕ} (hp : p.Prime) (h1 : p - 1 ≤ e) :
    padicLogShellParamB p e ≤ Real.log ((e : ℝ) / ((p : ℝ) - 1)) / Real.log p + 1 -
      (p : ℝ) / (e : ℝ) := by
  have he : 0 < e := lt_of_lt_of_le (Nat.sub_pos_of_lt hp.one_lt) h1
  have hp_gt1 : (1 : ℝ) < p := Nat.one_lt_cast.mpr hp.one_lt
  have hp_sub_r : (0 : ℝ) < (p : ℝ) - 1 := sub_pos.mpr hp_gt1
  have hlogp_pos : 0 < Real.log p := Real.log_pos hp_gt1
  by_cases h2 : e ≤ p * (p - 1)
  · rw [padicLogShellParamB_eq_one_sub_of_le hp h1 h2]
    have h1r : (1 : ℝ) ≤ (e : ℝ) / ((p : ℝ) - 1) := by
      rw [le_div_iff₀ hp_sub_r, one_mul]
      have : ((p - 1 : ℕ) : ℝ) ≤ e := Nat.cast_le.mpr h1
      push_cast [Nat.cast_sub hp.pos] at this; exact this
    have : 0 ≤ Real.log ((e : ℝ) / ((p : ℝ) - 1)) / Real.log p :=
      div_nonneg (Real.log_nonneg h1r) hlogp_pos.le
    linarith
  · push Not at h2
    have he_pos : (0 : ℝ) < e := Nat.cast_pos.mpr he
    set x₀ : ℝ := Real.log ((e : ℝ) / ((p : ℝ) - 1)) / Real.log p
    have hx₀_gt1 : 1 < x₀ := by
      rw [lt_div_iff₀ hlogp_pos, one_mul]
      refine Real.log_lt_log (by positivity) ?_
      rw [lt_div_iff₀ hp_sub_r]
      have h2r : ((p * (p - 1) : ℕ) : ℝ) < e := Nat.cast_lt.mpr h2
      push_cast [Nat.cast_sub hp.pos] at h2r; exact h2r
    set n₀ : ℕ := Nat.ceil x₀
    have hn₀_pos : 1 ≤ n₀ := Nat.ceil_pos.mpr (zero_lt_one.trans hx₀_gt1)
    have hn₀_lt : (n₀ : ℝ) < x₀ + 1 := Nat.ceil_lt_add_one (zero_lt_one.trans hx₀_gt1).le
    have hpow_ge_p : (p : ℝ) ≤ (p : ℝ) ^ n₀ := by simpa using pow_le_pow_right₀ hp_gt1.le hn₀_pos
    have hf_n₀ : (n₀ : ℝ) - ((p : ℝ) ^ n₀) / (e : ℝ) ≤ x₀ + 1 - (p : ℝ) / (e : ℝ) := by
      have := div_le_div_of_nonneg_right hpow_ge_p he_pos.le; linarith
    rw [padicLogShellParamB_def]
    refine ciSup_le fun n ↦ le_trans ?_ hf_n₀
    rcases le_or_gt n n₀ with hle | hgt
    · have hstep_le : ∀ m < n₀,
          (m : ℝ) - ((p : ℝ) ^ m) / (e : ℝ) ≤
            ((m + 1 : ℕ) : ℝ) - ((p : ℝ) ^ (m + 1)) / (e : ℝ) := by
        intro m hm_lt
        have hm_log : (m : ℝ) * Real.log p < Real.log ((e : ℝ) / ((p : ℝ) - 1)) :=
          (lt_div_iff₀ hlogp_pos).1 (Nat.lt_ceil.mp hm_lt)
        have hm_pow : (p : ℝ) ^ m < (e : ℝ) / ((p : ℝ) - 1) := by
          conv_lhs => rw [← Real.exp_log (by positivity : (0 : ℝ) < p), ← Real.exp_nat_mul]
          exact (Real.exp_lt_exp.mpr hm_log).trans_eq (Real.exp_log (by positivity))
        have hm_mul : ((p : ℝ) - 1) * (p : ℝ) ^ m ≤ e :=
          (mul_comm ((p : ℝ) - 1) _).trans_le ((lt_div_iff₀ hp_sub_r).1 hm_pow).le
        have hdiff := paramB_succ_sub p e m he_pos.ne'
        have : 0 ≤ ((e : ℝ) - ((p : ℝ) - 1) * (p : ℝ) ^ m) / e :=
          div_nonneg (sub_nonneg.mpr hm_mul) he_pos.le
        linarith
      have hmono : ∀ d : ℕ, n + d ≤ n₀ → (n : ℝ) - ((p : ℝ) ^ n) / (e : ℝ) ≤
          ((n + d : ℕ) : ℝ) - ((p : ℝ) ^ (n + d)) / (e : ℝ) := by
        intro d hd
        induction d with
        | zero => simp
        | succ d ih =>
            refine (ih (by omega)).trans ?_; rw [← add_assoc]; exact hstep_le (n + d) (by omega)
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
      have hnd := hmono d (by omega); rwa [← hd] at hnd
    · have hn₀_log : Real.log ((e : ℝ) / ((p : ℝ) - 1)) ≤ (n₀ : ℝ) * Real.log p :=
        (div_le_iff₀ hlogp_pos).1 (Nat.le_ceil x₀)
      have hn₀_pow : (e : ℝ) / ((p : ℝ) - 1) ≤ (p : ℝ) ^ n₀ := by
        conv_rhs => rw [← Real.exp_log (by positivity : (0 : ℝ) < p), ← Real.exp_nat_mul]
        exact (Real.exp_log (by positivity)).symm.trans_le (Real.exp_le_exp.mpr hn₀_log)
      have hn₀_mul : (e : ℝ) ≤ ((p : ℝ) - 1) * (p : ℝ) ^ n₀ :=
        ((div_le_iff₀ hp_sub_r).1 hn₀_pow).trans_eq (mul_comm _ _)
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hgt.le
      exact paramB_antitone_from hp.pos he hn₀_mul k

/-- Logarithmic upper bound on `padicLogShellParamB p e` in the large-ramification regime
`p * (p - 1) < e`. -/
theorem padicLogShellParamB_le_log_of_lt {p e : ℕ} (hp : p.Prime) (h : p * (p - 1) < e) :
    padicLogShellParamB p e ≤ Real.log ((e : ℝ) / ((p : ℝ) - 1)) / Real.log p + 1 -
      (p : ℝ) / (e : ℝ) :=
  padicLogShellParamB_le_log hp ((Nat.le_mul_of_pos_left (p - 1) hp.pos).trans h.le)

/-- Lower bound `1 - 1 / e ≤ padicDifferentBound p e` for `p.Prime` and `0 < e`. -/
theorem padicDifferentBound_ge_one_sub_inv {p e : ℕ} (hp : p.Prime) (he : 0 < e) :
    1 - 1 / (e : ℚ) ≤ padicDifferentBound p e := by
  have _ := hp
  have he_q : (0 : ℚ) < e := Nat.cast_pos.mpr he
  rw [padicDifferentBound_def]
  split_ifs
  · have : (0 : ℚ) ≤ padicValNat p e := Nat.cast_nonneg _
    have : (0 : ℚ) ≤ 1 / (e : ℚ) := by positivity
    linarith
  · exact le_rfl

/-- Upper bound `differentIndex p k ≤ padicDifferentBound p e` for every finite compatible
extension `k / ℚ_[p]`. -/
theorem differentIndex_le_padicDifferentBound (p : ℕ) [Fact p.Prime] (k : Type*) [Field k]
    [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] [Algebra ℚ_[p] k]
    [ValuativeExtension ℚ_[p] k] [FiniteDimensional ℚ_[p] k] :
    differentIndex p k ≤ padicDifferentBound p (TauCeti.ramificationIndex ℚ_[p] k) := by
  let _ := TauCeti.FinitePadicExtension.ofInstances k p
  have := TauCeti.FinitePadicExtension.charZero k p
  have : Algebra.IsIntegral ℚ_[p] k := Algebra.IsIntegral.of_finite ℚ_[p] k
  have : Algebra.IsSeparable ℚ_[p] k := Algebra.IsSeparable.of_integral ℚ_[p] k
  have hp : p.Prime := Fact.out
  set e : ℕ := TauCeti.ramificationIndex ℚ_[p] k
  have he : 0 < e := TauCeti.ramificationIndex_pos
  have he_q : (0 : ℚ) < e := Nat.cast_pos.mpr he
  have he_ne : (e : k) ≠ 0 := Nat.cast_ne_zero.mpr he.ne'
  have hwild := TauCeti.differentExponent_le_ramificationIndex_sub_one_add_natCastValuation
    (K := ℚ_[p]) (L := k) he_ne
  have hnval : TauCeti.natCastValuation k e he_ne =
      TauCeti.absoluteRamificationIndex k p * padicValNat p e :=
    TauCeti.natCastValuation_eq_absoluteRamificationIndex_mul_padicValNat k p e he.ne'
  have habs : TauCeti.absoluteRamificationIndex k p = e := by
    have h1 := TauCeti.absoluteRamificationIndex_eq_natCastValuation k p
    have h2 := TauCeti.natCastValuation_eq_ramificationIndex_mul (K := ℚ_[p]) (L := k) p
      (Nat.cast_ne_zero.mpr hp.ne_zero)
    rw [Padic.natCastValuation_self p, mul_one] at h2
    exact h1.trans h2
  rw [hnval, habs] at hwild
  rw [differentIndex_def, padicDifferentBound_def]
  split_ifs with hpe
  · have hq : (TauCeti.differentExponent ℚ_[p] k : ℚ) ≤
        ((e : ℚ) - 1) + (e : ℚ) * (padicValNat p e : ℚ) := by
      have hnat : TauCeti.differentExponent ℚ_[p] k ≤ e - 1 + e * padicValNat p e := hwild
      have hcast := Nat.cast_le (α := ℚ).mpr hnat
      push_cast [Nat.cast_sub he] at hcast
      exact hcast
    have hdiv : (TauCeti.differentExponent ℚ_[p] k : ℚ) / (e : ℚ) ≤
        1 - 1 / (e : ℚ) + (padicValNat p e : ℚ) := by
      rw [div_le_iff₀ he_q]
      calc (TauCeti.differentExponent ℚ_[p] k : ℚ)
          ≤ ((e : ℚ) - 1) + (e : ℚ) * (padicValNat p e : ℚ) := hq
        _ = (1 - 1 / (e : ℚ) + (padicValNat p e : ℚ)) * (e : ℚ) := by
            field_simp [he_q.ne']
    have hinv : (0 : ℚ) ≤ 1 / (e : ℚ) := by positivity
    linarith
  · have hvp0 : padicValNat p e = 0 := by
      rw [Nat.padicValNat_def]
      exact multiplicity_eq_zero_of_not_dvd hpe
    rw [hvp0, mul_zero, add_zero] at hwild
    have hq : (TauCeti.differentExponent ℚ_[p] k : ℚ) ≤ (e : ℚ) - 1 := by
      have hnat : TauCeti.differentExponent ℚ_[p] k ≤ e - 1 := hwild
      have hcast := Nat.cast_le (α := ℚ).mpr hnat
      push_cast [Nat.cast_sub he] at hcast
      exact hcast
    rw [one_sub_div he_q.ne']
    exact div_le_div_of_nonneg_right hq he_q.le

/-- Compatibility bound `v_p(2p) ≤ d_p(e) + a_p(e)` for every prime `p` and `e > 0`. -/
theorem padicLogShellParamA_add_differentBound_ge {p e : ℕ} (hp : p.Prime) (he : 0 < e) :
    (padicValNat p (2 * p) : ℚ) ≤ padicDifferentBound p e + padicLogShellParamA p e := by
  have hd := padicDifferentBound_ge_one_sub_inv hp he
  by_cases hp2 : p = 2
  · subst hp2
    have hval : padicValNat 2 (2 * 2) = 2 := by
      have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      rw [Nat.padicValNat_def, show (2 * 2 : ℕ) = 2 ^ 2 from rfl, Nat.multiplicity_prime_pow 2]
    have ha : padicLogShellParamA 2 e = 1 + 1 / (e : ℚ) := by
      rw [padicLogShellParamA_def]
      have hceil : Nat.ceil ((e + 1 : ℚ) / ((2 : ℕ) - 1 : ℚ)) = e + 1 := by
        rw [show ((2 : ℕ) - 1 : ℚ) = 1 by norm_num, div_one]
        exact_mod_cast Nat.ceil_natCast (R := ℚ) (e + 1)
      rw [hceil]; push_cast
      have he_ne : (e : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr he.ne'
      field_simp
    rw [hval, ha]; push_cast; linarith
  · have hcop : Nat.Coprime p 2 := hp.coprime_iff_not_dvd.mpr fun h ↦
      hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
    have hval : padicValNat p (2 * p) = 1 := by
      have hfin : FiniteMultiplicity p (p * 2) :=
        Nat.finiteMultiplicity_iff.mpr ⟨hp.ne_one, mul_pos hp.pos two_pos⟩
      rw [Nat.padicValNat_def, mul_comm, multiplicity_mul hp.prime hfin,
        Nat.multiplicity_self hp.one_lt,
        multiplicity_eq_zero_of_not_dvd (Nat.Prime.coprime_iff_not_dvd hp |>.1 hcop), add_zero]
    have ha := inv_le_padicLogShellParamA hp he
    rw [hval]; push_cast; linarith

end NumericalParameters

/-! ### 3. `p`-adic power series, log-shells, holomorphic hulls, and normalized log-volume -/

section SeriesAndLogShells

/-- Formal/analytic `p`-adic exponential series `∑_{n ≥ 0} t^n / n!`. -/
@[expose]
noncomputable def padicExpSeries {k : Type*} [Field k] [TopologicalSpace k] (t : k) : k :=
  ∑' n : ℕ, t ^ n / (n.factorial : k)

/-- Formal/analytic `p`-adic logarithm series `∑_{n ≥ 1} (-1)^{n+1} t^n / n` for `log(1 + t)`. -/
@[expose]
noncomputable def padicLogOneAddSeries {k : Type*} [Field k] [TopologicalSpace k] (t : k) : k :=
  ∑' n : ℕ, if n = 0 then 0 else ((-1 : k) ^ (n + 1)) * t ^ n / (n : k)

/-- Unfolding lemma for `padicExpSeries`. -/
theorem padicExpSeries_def {k : Type*} [Field k] [TopologicalSpace k] (t : k) :
    padicExpSeries t = ∑' n : ℕ, t ^ n / (n.factorial : k) :=
  rfl

/-- Unfolding lemma for `padicLogOneAddSeries`. -/
theorem padicLogOneAddSeries_def {k : Type*} [Field k] [TopologicalSpace k] (t : k) :
    padicLogOneAddSeries t =
      ∑' n : ℕ, if n = 0 then 0 else ((-1 : k) ^ (n + 1)) * t ^ n / (n : k) :=
  rfl

/-- `padicExpSeries 0 = 1`. -/
@[simp]
theorem padicExpSeries_zero {k : Type*} [Field k] [TopologicalSpace k] :
    padicExpSeries (0 : k) = 1 := by
  rw [padicExpSeries_def, tsum_eq_single 0]
  · simp
  · intro n hn; simp [hn]

/-- `padicLogOneAddSeries 0 = 0`. -/
@[simp]
theorem padicLogOneAddSeries_zero {k : Type*} [Field k] [TopologicalSpace k] :
    padicLogOneAddSeries (0 : k) = 0 := by
  have hzero :
      ∀ n : ℕ, (if n = 0 then (0 : k) else ((-1 : k) ^ (n + 1)) * 0 ^ n / (n : k)) = 0 := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · simp [hn]
  simp [padicLogOneAddSeries_def, hzero]

/-- On `1 + 𝓂[k]` for a finite compatible extension `k / ℚ_[p]`, `padicLogOneAddSeries t` equals
`NormedSpace.log (1 + t)`. -/
theorem padicLogOneAddSeries_eq_log (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [ValuativeRel k]
    [TopologicalSpace k] [IsNonarchimedeanLocalField k] [Algebra ℚ_[p] k]
    [ValuativeExtension ℚ_[p] k] [FiniteDimensional ℚ_[p] k]
    {t : 𝒪[k]} (ht : t ∈ 𝓂[k]) :
    padicLogOneAddSeries (t : k) = NormedSpace.log (1 + (t : k)) := by
  let _ := TauCeti.FinitePadicExtension.ofInstances k p
  have ht_val : valuation k (t : k) < 1 := (valuation k).mem_maximalIdeal_iff.1 ht
  have hu_val : valuation k (1 + (t : k)) = 1 := (valuation k).map_one_add_of_lt ht_val
  have hu_ne : (1 + (t : k)) ≠ 0 := fun h0 ↦ by
    rw [h0, map_zero] at hu_val; exact zero_ne_one hu_val
  set u : kˣ := Units.mk0 (1 + (t : k)) hu_ne
  have hu_mem : u ∈ TauCeti.unitFiltration k 1 := by
    obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[k]
    rw [TauCeti.mem_unitFiltration_iff_valuation_le hπ]
    refine ⟨hu_val, ?_⟩
    rw [show ((u : k) - 1) = (t : k) by simp [u], pow_one]
    exact (Set.ext_iff.mp (hπ.maximalIdeal_eq_setOfPred_le_v_coe (valuation k)) t).mp ht
  have hsum := TauCeti.hasSum_log_of_mem_unitFiltration_one p hu_mem
  have hu_coe : (u : k) = 1 + (t : k) := rfl
  rw [hu_coe] at hsum
  rw [padicLogOneAddSeries_def, ← hsum.tsum_eq]
  congr 1; ext n
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · simp [hn, div_eq_mul_inv, mul_comm, mul_left_comm]

/-- On `𝓂[k] ^ i` with `e(k / ℚ_[p]) < (p - 1) * i`, `padicExpSeries t` equals
`NormedSpace.exp t`. -/
theorem padicExpSeries_eq_exp (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [ValuativeRel k]
    [TopologicalSpace k] [IsNonarchimedeanLocalField k] [Algebra ℚ_[p] k]
    [ValuativeExtension ℚ_[p] k] [FiniteDimensional ℚ_[p] k] {i : ℕ}
    (hi : TauCeti.absoluteRamificationIndex k p < (p - 1) * i)
    (t : (𝓂[k] ^ i : Ideal 𝒪[k])) :
    padicExpSeries (t : k) = NormedSpace.exp (t : k) := by
  let _ := TauCeti.FinitePadicExtension.ofInstances k p
  exact (TauCeti.hasSum_exp_of_mem_maximalIdeal_pow t hi).tsum_eq

/-- The Archimedean closed unit disc `{z : ℂ | ‖z‖ ≤ 1}`. -/
@[expose]
def complexUnitBall : Set ℂ :=
  {z : ℂ | ‖z‖ ≤ 1}

/-- The Archimedean log-shell `{z : ℂ | ‖z‖ ≤ π}`. -/
@[expose]
noncomputable def complexLogShell : Set ℂ :=
  {z : ℂ | ‖z‖ ≤ Real.pi}

/-- Unfolding lemma for `complexUnitBall`. -/
theorem complexUnitBall_def : complexUnitBall = {z : ℂ | ‖z‖ ≤ 1} :=
  rfl

/-- Unfolding lemma for `complexLogShell`. -/
theorem complexLogShell_def : complexLogShell = {z : ℂ | ‖z‖ ≤ Real.pi} :=
  rfl

/-- Membership characterization for `complexUnitBall`. -/
@[simp]
theorem mem_complexUnitBall_iff {z : ℂ} : z ∈ complexUnitBall ↔ ‖z‖ ≤ 1 :=
  Iff.rfl

/-- Membership characterization for `complexLogShell`. -/
@[simp]
theorem mem_complexLogShell_iff {z : ℂ} : z ∈ complexLogShell ↔ ‖z‖ ≤ Real.pi :=
  Iff.rfl

/-- The complex unit ball is contained in the complex log-shell since `1 ≤ π`. -/
theorem complexUnitBall_subset_complexLogShell : complexUnitBall ⊆ complexLogShell := fun _ hz ↦
  (mem_complexUnitBall_iff.1 hz).trans (by linarith [Real.two_le_pi])

/-- The `p`-adic log-shell `I_k = (2p)⁻¹ • log_p(1 + 𝓂[k])` in a finite extension `k / ℚ_[p]`. -/
@[expose]
noncomputable def padicLogShell (p : ℕ) (k : Type*) [Field k] [ValuativeRel k]
    [TopologicalSpace k] [IsNonarchimedeanLocalField k] : Set k :=
  ((2 * p : k)⁻¹) • (padicLogOneAddSeries '' (((↑) : 𝒪[k] → k) '' (𝓂[k] : Set 𝒪[k])))

/-- Unfolding lemma for `padicLogShell`. -/
theorem padicLogShell_def (p : ℕ) (k : Type*) [Field k] [ValuativeRel k]
    [TopologicalSpace k] [IsNonarchimedeanLocalField k] :
    padicLogShell p k =
      ((2 * p : k)⁻¹) • (padicLogOneAddSeries '' (((↑) : 𝒪[k] → k) '' (𝓂[k] : Set 𝒪[k]))) :=
  rfl

/-- Membership characterization for `padicLogShell`. -/
@[simp]
theorem mem_padicLogShell_iff (p : ℕ) (k : Type*) [Field k] [ValuativeRel k]
    [TopologicalSpace k] [IsNonarchimedeanLocalField k] {x : k} :
    x ∈ padicLogShell p k ↔
      ∃ t ∈ 𝓂[k], (2 * p : k)⁻¹ * padicLogOneAddSeries (t : k) = x := by
  rw [padicLogShell_def, Set.mem_smul_set]
  constructor
  · rintro ⟨y, ⟨s, ⟨t, ht, rfl⟩, rfl⟩, rfl⟩
    exact ⟨t, ht, rfl⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨padicLogOneAddSeries (t : k), ⟨(t : k), ⟨t, ht, rfl⟩, rfl⟩, rfl⟩

/-- `0` lies in `padicLogShell p k`. -/
theorem zero_mem_padicLogShell (p : ℕ) (k : Type*) [Field k] [ValuativeRel k]
    [TopologicalSpace k] [IsNonarchimedeanLocalField k] :
    (0 : k) ∈ padicLogShell p k :=
  (mem_padicLogShell_iff p k).2 ⟨0, Ideal.zero_mem _, by simp⟩

/-- Nonarchimedean holomorphic hull of `A ⊆ ∏ i, L i`, defined as the intersection of all
closed polydiscs `{y | ∀ i, y i ≤ᵥ x i}` (`x i ≠ 0`) containing `A`. -/
@[expose]
def padicHolomorphicHull {ι : Type*} {L : ι → Type*} [∀ i, Field (L i)]
    [∀ i, ValuativeRel (L i)] (A : Set (∀ i, L i)) : Set (∀ i, L i) :=
  ⋂ (x : ∀ i, L i) (_ : ∀ i, x i ≠ 0) (_ : A ⊆ {y | ∀ i, y i ≤ᵥ x i}),
    {y | ∀ i, y i ≤ᵥ x i}

/-- Archimedean holomorphic hull of `A ⊆ ι → ℂ`, defined as the intersection of all
closed polydiscs `{y | ∀ i, ‖y i‖ ≤ ‖x i‖}` (`x i ≠ 0`) containing `A`. -/
@[expose]
def complexHolomorphicHull {ι : Type*} (A : Set (ι → ℂ)) : Set (ι → ℂ) :=
  ⋂ (x : ι → ℂ) (_ : ∀ i, x i ≠ 0) (_ : A ⊆ {y | ∀ i, ‖y i‖ ≤ ‖x i‖}),
    {y | ∀ i, ‖y i‖ ≤ ‖x i‖}

/-- Unfolding lemma for `padicHolomorphicHull`. -/
theorem padicHolomorphicHull_def {ι : Type*} {L : ι → Type*} [∀ i, Field (L i)]
    [∀ i, ValuativeRel (L i)] (A : Set (∀ i, L i)) :
    padicHolomorphicHull A =
      ⋂ (x : ∀ i, L i) (_ : ∀ i, x i ≠ 0) (_ : A ⊆ {y | ∀ i, y i ≤ᵥ x i}),
        {y | ∀ i, y i ≤ᵥ x i} :=
  rfl

/-- Unfolding lemma for `complexHolomorphicHull`. -/
theorem complexHolomorphicHull_def {ι : Type*} (A : Set (ι → ℂ)) :
    complexHolomorphicHull A =
      ⋂ (x : ι → ℂ) (_ : ∀ i, x i ≠ 0) (_ : A ⊆ {y | ∀ i, ‖y i‖ ≤ ‖x i‖}),
        {y | ∀ i, ‖y i‖ ≤ ‖x i‖} :=
  rfl

/-- Membership characterization for `padicHolomorphicHull`. -/
@[simp]
theorem mem_padicHolomorphicHull_iff {ι : Type*} {L : ι → Type*}
    [∀ i, Field (L i)] [∀ i, ValuativeRel (L i)] {A : Set (∀ i, L i)} {y : ∀ i, L i} :
    y ∈ padicHolomorphicHull A ↔
      ∀ x : ∀ i, L i, (∀ i, x i ≠ 0) → (A ⊆ {z | ∀ i, z i ≤ᵥ x i}) → ∀ i, y i ≤ᵥ x i := by
  simp [padicHolomorphicHull_def]

/-- Membership characterization for `complexHolomorphicHull`. -/
@[simp]
theorem mem_complexHolomorphicHull_iff {ι : Type*} {A : Set (ι → ℂ)}
    {y : ι → ℂ} :
    y ∈ complexHolomorphicHull A ↔
      ∀ x : ι → ℂ, (∀ i, x i ≠ 0) → (A ⊆ {z | ∀ i, ‖z i‖ ≤ ‖x i‖}) → ∀ i, ‖y i‖ ≤ ‖x i‖ := by
  simp [complexHolomorphicHull_def]

/-- Every set is contained in its nonarchimedean holomorphic hull. -/
theorem subset_padicHolomorphicHull {ι : Type*} {L : ι → Type*}
    [∀ i, Field (L i)] [∀ i, ValuativeRel (L i)] (A : Set (∀ i, L i)) :
    A ⊆ padicHolomorphicHull A := by
  intro y hy; rw [mem_padicHolomorphicHull_iff]; exact fun _ _ hA ↦ hA hy

/-- If `A` lies in a nonarchimedean closed polydisc `{y | ∀ i, y i ≤ᵥ x i}` with `∀ i, x i ≠ 0`,
then so does `padicHolomorphicHull A`. -/
theorem padicHolomorphicHull_subset_of_polydisc {ι : Type*} {L : ι → Type*}
    [∀ i, Field (L i)] [∀ i, ValuativeRel (L i)] {A : Set (∀ i, L i)}
    {x : ∀ i, L i} (hx : ∀ i, x i ≠ 0) (hA : A ⊆ {y | ∀ i, y i ≤ᵥ x i}) :
    padicHolomorphicHull A ⊆ {y | ∀ i, y i ≤ᵥ x i} := fun _ hy ↦
  (mem_padicHolomorphicHull_iff.1 hy) x hx hA

/-- Monotonicity of `padicHolomorphicHull`. -/
theorem padicHolomorphicHull_mono {ι : Type*} {L : ι → Type*}
    [∀ i, Field (L i)] [∀ i, ValuativeRel (L i)] {A B : Set (∀ i, L i)} (hAB : A ⊆ B) :
    padicHolomorphicHull A ⊆ padicHolomorphicHull B := by
  intro y hy; rw [mem_padicHolomorphicHull_iff]
  exact fun x hx hB ↦ (mem_padicHolomorphicHull_iff.1 hy) x hx (hAB.trans hB)

/-- A nonarchimedean closed polydisc `{y | ∀ i, y i ≤ᵥ x i}` (`x i ≠ 0`) equals its own
holomorphic hull. -/
theorem padicHolomorphicHull_eq_of_polydisc {ι : Type*} {L : ι → Type*}
    [∀ i, Field (L i)] [∀ i, ValuativeRel (L i)] {x : ∀ i, L i} (hx : ∀ i, x i ≠ 0) :
    padicHolomorphicHull {y | ∀ i, y i ≤ᵥ x i} = {y | ∀ i, y i ≤ᵥ x i} :=
  le_antisymm (padicHolomorphicHull_subset_of_polydisc hx Subset.rfl)
    (subset_padicHolomorphicHull _)

/-- Every set is contained in its complex holomorphic hull. -/
theorem subset_complexHolomorphicHull {ι : Type*} (A : Set (ι → ℂ)) :
    A ⊆ complexHolomorphicHull A := by
  intro y hy; rw [mem_complexHolomorphicHull_iff]; exact fun _ _ hA ↦ hA hy

/-- If `A` lies in a complex closed polydisc `{y | ∀ i, ‖y i‖ ≤ ‖x i‖}` with `∀ i, x i ≠ 0`,
then so does `complexHolomorphicHull A`. -/
theorem complexHolomorphicHull_subset_of_polydisc {ι : Type*} {A : Set (ι → ℂ)}
    {x : ι → ℂ} (hx : ∀ i, x i ≠ 0) (hA : A ⊆ {y | ∀ i, ‖y i‖ ≤ ‖x i‖}) :
    complexHolomorphicHull A ⊆ {y | ∀ i, ‖y i‖ ≤ ‖x i‖} := fun _ hy ↦
  (mem_complexHolomorphicHull_iff.1 hy) x hx hA

/-- Monotonicity of `complexHolomorphicHull`. -/
theorem complexHolomorphicHull_mono {ι : Type*} {A B : Set (ι → ℂ)} (hAB : A ⊆ B) :
    complexHolomorphicHull A ⊆ complexHolomorphicHull B := by
  intro y hy; rw [mem_complexHolomorphicHull_iff]
  exact fun x hx hB ↦ (mem_complexHolomorphicHull_iff.1 hy) x hx (hAB.trans hB)

/-- A complex closed polydisc `{y | ∀ i, ‖y i‖ ≤ ‖x i‖}` (`x i ≠ 0`) equals its own
holomorphic hull. -/
theorem complexHolomorphicHull_eq_of_polydisc {ι : Type*} {x : ι → ℂ}
    (hx : ∀ i, x i ≠ 0) :
    complexHolomorphicHull {y | ∀ i, ‖y i‖ ≤ ‖x i‖} = {y | ∀ i, ‖y i‖ ≤ ‖x i‖} :=
  le_antisymm (complexHolomorphicHull_subset_of_polydisc hx Subset.rfl)
    (subset_complexHolomorphicHull _)

/-- Normalized log-volume of `U` relative to a reference lattice/domain `L₀` and dimension `d`
with respect to a measure `μ`: `log (μ.real U / μ.real L₀) / d`. -/
@[expose]
noncomputable def normalizedLogVolume {V : Type*} [MeasurableSpace V]
    (μ : MeasureTheory.Measure V) (d : ℝ) (L₀ U : Set V) : ℝ :=
  (Real.log (μ.real U / μ.real L₀)) / d

/-- Unfolding lemma for `normalizedLogVolume`. -/
theorem normalizedLogVolume_def {V : Type*} [MeasurableSpace V]
    (μ : MeasureTheory.Measure V) (d : ℝ) (L₀ U : Set V) :
    normalizedLogVolume μ d L₀ U = (Real.log (μ.real U / μ.real L₀)) / d :=
  rfl

/-- The normalized log-volume of a positive-finite-measure reference set `L₀` relative to itself
is zero. -/
@[simp]
theorem normalizedLogVolume_self {V : Type*} [MeasurableSpace V]
    (μ : MeasureTheory.Measure V) (d : ℝ) {L₀ : Set V} (hL₀ : μ.real L₀ ≠ 0) :
    normalizedLogVolume μ d L₀ L₀ = 0 := by
  rw [normalizedLogVolume_def, div_self hL₀, Real.log_one, zero_div]

/-- Monotonicity of normalized log-volume under set inclusion when `0 < d`. -/
theorem normalizedLogVolume_mono {V : Type*} [MeasurableSpace V]
    (μ : MeasureTheory.Measure V) {d : ℝ} (hd : 0 < d) {L₀ U W : Set V}
    (hL₀ : 0 < μ.real L₀) (hU : 0 < μ.real U) (hW : μ W ≠ ⊤) (hUW : U ⊆ W) :
    normalizedLogVolume μ d L₀ U ≤ normalizedLogVolume μ d L₀ W := by
  rw [normalizedLogVolume_def, normalizedLogVolume_def]
  refine div_le_div_of_nonneg_right (Real.log_le_log (by positivity) ?_) hd.le
  exact div_le_div_of_nonneg_right (ENNReal.toReal_mono hW (measure_mono hUW)) hL₀.le

/-- Real scalar scaling law for `normalizedLogVolume` with respect to an additive Haar measure on
a finite-dimensional real normed space `E`. -/
theorem normalizedLogVolume_smul_real {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : MeasureTheory.Measure E) [μ.IsAddHaarMeasure]
    (d : ℝ) {L₀ U : Set E} (hL₀ : 0 < μ.real L₀) (hU : 0 < μ.real U) (hU_top : μ U ≠ ⊤)
    {r : ℝ} (hr : 0 < r) :
    normalizedLogVolume μ d L₀ (r • U) =
      (Module.finrank ℝ E : ℝ) / d * Real.log r + normalizedLogVolume μ d L₀ U := by
  have _ := hU_top
  have hsmul : μ.real (r • U) = r ^ Module.finrank ℝ E * μ.real U := by
    rw [measureReal_def, Measure.addHaar_smul_of_nonneg μ hr.le U, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (pow_nonneg hr.le _)]
    rfl
  rw [normalizedLogVolume_def, normalizedLogVolume_def, hsmul, mul_div_assoc,
    Real.log_mul (pow_pos hr _).ne' (div_pos hU hL₀).ne', Real.log_pow, add_div]
  congr 1; ring

private lemma complexUnitPolydisc_pos_ne_top {ι : Type*} [Finite ι]
    [MeasurableSpace (ι → ℂ)]
    (μ : MeasureTheory.Measure (ι → ℂ)) [μ.IsAddHaarMeasure] :
    0 < μ.real {z : ι → ℂ | ∀ i, ‖z i‖ ≤ 1} ∧
      μ {z : ι → ℂ | ∀ i, ‖z i‖ ≤ 1} ≠ ⊤ := by
  let _ := Fintype.ofFinite ι
  have hEq : {z : ι → ℂ | ∀ i, ‖z i‖ ≤ 1} = Metric.closedBall (0 : ι → ℂ) 1 := by
    ext z; simp [dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
  rw [hEq]
  have hpos : 0 < μ (Metric.closedBall (0 : ι → ℂ) 1) :=
    (Metric.isOpen_ball.measure_pos μ (Metric.nonempty_ball.mpr zero_lt_one)).trans_le
      (measure_mono Metric.ball_subset_closedBall)
  have htop : μ (Metric.closedBall (0 : ι → ℂ) 1) < ⊤ :=
    (isCompact_closedBall (0 : ι → ℂ) 1).measure_lt_top
  exact ⟨ENNReal.toReal_pos hpos.ne' htop.ne, htop.ne⟩

/-- Complex polydisc scaling law: scaling a complex polydisc `{z : ι → ℂ | ∀ i, ‖z i‖ ≤ 1}` by
`r > 0` shifts the normalized log-volume in real dimension `2 * card ι` by `Real.log r`. -/
theorem normalizedLogVolume_complexPolydisc {ι : Type*} [Fintype ι] [Nonempty ι]
    [MeasurableSpace (ι → ℂ)] [BorelSpace (ι → ℂ)]
    (μ : MeasureTheory.Measure (ι → ℂ)) [μ.IsAddHaarMeasure]
    {L₀ : Set (ι → ℂ)} (hL₀ : 0 < μ.real L₀) {r : ℝ} (hr : 0 < r) :
    normalizedLogVolume μ (2 * (Fintype.card ι : ℝ)) L₀ {z : ι → ℂ | ∀ i, ‖z i‖ ≤ r} =
      Real.log r +
        normalizedLogVolume μ (2 * (Fintype.card ι : ℝ)) L₀ {z : ι → ℂ | ∀ i, ‖z i‖ ≤ 1} := by
  have hset : {z : ι → ℂ | ∀ i, ‖z i‖ ≤ r} = r • {z : ι → ℂ | ∀ i, ‖z i‖ ≤ 1} := by
    ext z; rw [Set.mem_smul_set]
    refine ⟨fun hz ↦ ⟨r⁻¹ • z, fun i ↦ ?_, smul_inv_smul₀ hr.ne' z⟩, ?_⟩
    · simp only [Pi.smul_apply, Complex.real_smul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
      exact (inv_mul_le_iff₀ hr).2 (by simpa using hz i)
    · rintro ⟨w, hw, rfl⟩ i
      simp only [Pi.smul_apply, Complex.real_smul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hr.le]
      simpa using mul_le_mul_of_nonneg_left (hw i) hr.le
  obtain ⟨hB₁_pos, hB₁_top⟩ := complexUnitPolydisc_pos_ne_top μ
  have hdim : (Module.finrank ℝ (ι → ℂ) : ℝ) = 2 * (Fintype.card ι : ℝ) := by
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      Complex.finrank_real_complex]
    push_cast; ring
  have hd_ne : (2 * (Fintype.card ι : ℝ)) ≠ 0 := by
    have : 0 < Fintype.card ι := Fintype.card_pos; positivity
  rw [hset, normalizedLogVolume_smul_real μ _ hL₀ hB₁_pos hB₁_top hr, hdim, div_self hd_ne, one_mul]

/-- The normalized log-volume of the complex log-shell polydisc
`{z : ι → ℂ | ∀ i, z i ∈ complexLogShell}` relative to `{z : ι → ℂ | ∀ i, z i ∈ complexUnitBall}`
equals `Real.log Real.pi`. -/
theorem normalizedLogVolume_complexLogShell {ι : Type*} [Fintype ι] [Nonempty ι]
    [MeasurableSpace (ι → ℂ)] [BorelSpace (ι → ℂ)]
    (μ : MeasureTheory.Measure (ι → ℂ)) [μ.IsAddHaarMeasure] :
    normalizedLogVolume μ (2 * (Fintype.card ι : ℝ))
        {z : ι → ℂ | ∀ i, z i ∈ complexUnitBall}
        {z : ι → ℂ | ∀ i, z i ∈ complexLogShell} =
      Real.log Real.pi := by
  obtain ⟨hB₁_pos, _⟩ := complexUnitPolydisc_pos_ne_top μ
  have h1 : {z : ι → ℂ | ∀ i, z i ∈ complexUnitBall} = {z : ι → ℂ | ∀ i, ‖z i‖ ≤ 1} := rfl
  have hpi : {z : ι → ℂ | ∀ i, z i ∈ complexLogShell} = {z : ι → ℂ | ∀ i, ‖z i‖ ≤ Real.pi} :=
    rfl
  rw [h1, hpi, normalizedLogVolume_complexPolydisc μ hB₁_pos Real.pi_pos,
    normalizedLogVolume_self μ _ hB₁_pos.ne', add_zero]

end SeriesAndLogShells

/-! ### 4. Concrete positive and negative witnesses -/

section Witnesses

/-- Positive numerical witness: `padicLogShellParamA 5 2 = 1 / 2`. -/
theorem padicLogShellParamA_five_two : padicLogShellParamA 5 2 = 1 / 2 :=
  padicLogShellParamA_eq_inv_of_le (by decide) (by decide) (by decide)

/-- Negative numerical witness: `padicLogShellParamB 5 2 = -(1 / 2)`. -/
theorem padicLogShellParamB_five_two : padicLogShellParamB 5 2 = -(1 / 2) := by
  rw [padicLogShellParamB_eq_neg_inv_of_le (by decide) (by decide) (by decide)]; norm_num

/-- Positive numerical witness for the divisible case of `padicDifferentBound`:
`padicDifferentBound 3 6 = 2`. -/
theorem padicDifferentBound_three_six : padicDifferentBound 3 6 = 2 := by
  have hdiv : 3 ∣ 6 := by decide
  have hval : padicValNat 3 6 = 1 := by
    have hp3 : Prime 3 := Nat.prime_three.prime
    have hfin : FiniteMultiplicity 3 (3 * 2) :=
      Nat.finiteMultiplicity_iff.mpr ⟨by decide, by decide⟩
    rw [Nat.padicValNat_def, show (6 : ℕ) = 3 * 2 from rfl, multiplicity_mul hp3 hfin,
      Nat.multiplicity_self (by decide), multiplicity_eq_zero_of_not_dvd (by decide), add_zero]
  rw [padicDifferentBound_def, ite_eq_left_iff.mpr fun h ↦ absurd hdiv h, hval]; norm_num

/-- Positive numerical witness for the coprime case of `padicDifferentBound`:
`padicDifferentBound 3 2 = 1 / 2`. -/
theorem padicDifferentBound_three_two : padicDifferentBound 3 2 = 1 / 2 := by
  have hndiv : ¬ (3 ∣ 2) := by decide
  rw [padicDifferentBound_def, ite_eq_right_iff.mpr fun h ↦ absurd h hndiv]; norm_num

/-- Positive membership witness: `1 ∈ complexUnitBall`. -/
theorem one_mem_complexUnitBall : (1 : ℂ) ∈ complexUnitBall := by simp

/-- Negative membership witness: `2 ∉ complexUnitBall`. -/
theorem two_notMem_complexUnitBall : (2 : ℂ) ∉ complexUnitBall := by simp

/-- Positive membership witness: `(Real.pi : ℂ) ∈ complexLogShell`. -/
theorem pi_mem_complexLogShell : (Real.pi : ℂ) ∈ complexLogShell := by
  simp [abs_of_pos Real.pi_pos]

/-- Negative membership witness: `4 ∉ complexLogShell`. -/
theorem four_notMem_complexLogShell : (4 : ℂ) ∉ complexLogShell := by
  simp only [mem_complexLogShell_iff, Complex.norm_ofNat, not_le]
  linarith [Real.pi_lt_four]

end Witnesses

end LocalField

end
