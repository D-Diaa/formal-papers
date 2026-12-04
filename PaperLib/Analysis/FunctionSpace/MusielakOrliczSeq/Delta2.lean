/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.FunctionSpace.MusielakOrliczSeq.Space

/-!
# Uniform Δ₂ Conditions and the Musielak–Orlicz `δ₂` Characterization

This module develops single-function and uniform `Δ₂` growth conditions at the origin and globally
for families of finite-valued Orlicz functions `Φ : ι → OrliczFun`, together with the sharp
Musielak–Orlicz `δ₂` condition (`Delta2SeqCondition`) characterizing equality of the small
modular space, the modular class, and the large modular space:
`smallModularSeqSubmodule Φ 𝕜 = largeModularSeqSubmodule Φ 𝕜 ↔ Delta2SeqCondition Φ`.

## Main definitions

* `PaperLib.MusielakOrliczSeq.OrliczFun.Delta2AtZero`,
  `PaperLib.MusielakOrliczSeq.OrliczFun.GlobalDelta2`: single-function `Δ₂` conditions at the
  origin and globally.
* `PaperLib.MusielakOrliczSeq.UniformDelta2AtZero`,
  `PaperLib.MusielakOrliczSeq.UniformGlobalDelta2`: cofinite-filter uniform `Δ₂` conditions for
  families `Φ : ι → OrliczFun`.
* `PaperLib.MusielakOrliczSeq.Delta2SeqCondition`: exact Musielak–Orlicz `δ₂` condition for
  modular sequence spaces.

## Main results

* `PaperLib.MusielakOrliczSeq.uniformDelta2AtZero_int_iff`,
  `PaperLib.MusielakOrliczSeq.uniformGlobalDelta2_int_iff`,
  `PaperLib.MusielakOrliczSeq.uniformDelta2AtZero_iff_forall_pos_mul`,
  `PaperLib.MusielakOrliczSeq.uniformGlobalDelta2_iff_forall_pos_mul`: `ℤ`-tail and
  arbitrary-multiplier characterizations of uniform `Δ₂` conditions.
* `PaperLib.MusielakOrliczSeq.OrliczFun.GlobalDelta2.uniformGlobalDelta2_smul`,
  `PaperLib.MusielakOrliczSeq.OrliczFun.globalDelta2_power`,
  `PaperLib.MusielakOrliczSeq.uniformGlobalDelta2_power_of_bdd`: closure under positive weights
  and Nakano variable-exponent power families with bounded exponents.
* `PaperLib.MusielakOrliczSeq.small_eq_large_iff_delta2SeqCondition`,
  `PaperLib.MusielakOrliczSeq.modularSeqClass_eq_large_iff_delta2SeqCondition`,
  `PaperLib.MusielakOrliczSeq.small_eq_modularSeqClass_iff_delta2SeqCondition`,
  `PaperLib.MusielakOrliczSeq.small_eq_modularClass_eq_large_iff_delta2SeqCondition`: exact
  biconditional characterization of `h_Φ = c_Φ = ℓ_Φ` over an arbitrary index type `ι` and
  `[RCLike 𝕜]`.
* `PaperLib.MusielakOrliczSeq.UniformGlobalDelta2.delta2SeqCondition`,
  `PaperLib.MusielakOrliczSeq.small_eq_large_of_uniformGlobalDelta2`,
  `PaperLib.MusielakOrliczSeq.UniformDelta2AtZero.delta2SeqCondition_of_eventually_lower_bound`,
  `PaperLib.MusielakOrliczSeq.small_eq_large_of_uniformDelta2AtZero_of_eventually_lower_bound`,
  `PaperLib.MusielakOrliczSeq.small_eq_large_const_iff_delta2AtZero`: sufficient criteria and
  the classical constant-family Orlicz sequence-space specialization.

## References

* [J. Musielak, *Orlicz Spaces and Modular Spaces*, Springer, 1983, doi:10.1007/bfb0072210]
* [J. Lindenstrauss and L. Tzafriri, *Classical Banach Spaces I*, Springer, 1977,
  doi:10.1007/978-3-642-66557-8]
* [J. Y. T. Woo, *On modular sequence spaces*, Studia Mathematica 48 (1973), no. 3, 271–289,
  doi:10.4064/sm-48-3-271-289]
* [A. Kamińska, *Uniform rotundity of Musielak-Orlicz sequence spaces*, Journal of Approximation
  Theory 47 (1986), no. 4, 302–322, doi:10.1016/0021-9045(86)90020-1]
* [M. Denker and H. Hudzik, *Uniformly non-l n (1) Musielak-Orlicz sequence spaces*, Proceedings
  Mathematical Sciences 101 (1991), no. 2, 71–86, doi:10.1007/bf02868018]
-/

public section

noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal

namespace PaperLib.MusielakOrliczSeq

/-! ### Single-Function and Uniform Δ₂ Conditions -/

section SingleDelta2

/-- An Orlicz function `Φ` satisfies the `Δ₂`-condition at the origin if there exist `η > 0` and
`t₀ > 0` such that `Φ (2 * t) ≤ η * Φ t` for all `t ∈ [0, t₀]`. -/
@[expose]
def OrliczFun.Delta2AtZero (Φ : OrliczFun) : Prop :=
  ∃ η > (0 : ℝ), ∃ t₀ > (0 : ℝ), ∀ t ∈ Icc (0 : ℝ) t₀, Φ (2 * t) ≤ η * Φ t

/-- Equivalence characterization of `OrliczFun.Delta2AtZero`. -/
@[grind =]
theorem OrliczFun.delta2AtZero_iff (Φ : OrliczFun) :
    Φ.Delta2AtZero ↔
      ∃ η > (0 : ℝ), ∃ t₀ > (0 : ℝ), ∀ t ∈ Icc (0 : ℝ) t₀, Φ (2 * t) ≤ η * Φ t :=
  Iff.rfl

/-- An Orlicz function `Φ` satisfies the global `Δ₂`-condition if there exists `η > 0` such that
`Φ (2 * t) ≤ η * Φ t` for all `t ≥ 0`. -/
@[expose]
def OrliczFun.GlobalDelta2 (Φ : OrliczFun) : Prop :=
  ∃ η > (0 : ℝ), ∀ t ≥ (0 : ℝ), Φ (2 * t) ≤ η * Φ t

/-- Equivalence characterization of `OrliczFun.GlobalDelta2`. -/
@[grind =]
theorem OrliczFun.globalDelta2_iff (Φ : OrliczFun) :
    Φ.GlobalDelta2 ↔ ∃ η > (0 : ℝ), ∀ t ≥ (0 : ℝ), Φ (2 * t) ≤ η * Φ t :=
  Iff.rfl

/-- Every global `Δ₂` Orlicz function satisfies the `Δ₂`-condition at the origin. -/
theorem OrliczFun.GlobalDelta2.delta2AtZero {Φ : OrliczFun} (h : Φ.GlobalDelta2) :
    Φ.Delta2AtZero := by
  obtain ⟨η, hη, hbound⟩ := h
  exact ⟨η, hη, 1, zero_lt_one, fun t ht ↦ hbound t ht.1⟩

/-- Every power Orlicz function `t ↦ t ^ α` (`1 ≤ α`) satisfies the global `Δ₂`-condition. -/
theorem OrliczFun.globalDelta2_power {α : ℝ} (hα : 1 ≤ α) :
    (OrliczFun.power α hα).GlobalDelta2 := by
  refine ⟨(2 : ℝ) ^ α, Real.rpow_pos_of_pos two_pos α, fun t ht ↦ ?_⟩
  simp only [OrliczFun.power_apply, Real.mul_rpow two_pos.le ht, le_rfl]

end SingleDelta2

section UniformDelta2

variable {ι : Type*}

/-- A family of Orlicz functions `Φ : ι → OrliczFun` satisfies the *uniform `Δ₂`-condition at the
origin* if there exist `η > 0` and `t₀ > 0` such that `Φ m (2 * t) ≤ η * Φ m t` holds for all
`t ∈ [0, t₀]` and cofinitely many `m : ι`. -/
@[expose]
def UniformDelta2AtZero (Φ : ι → OrliczFun) : Prop :=
  ∃ η > (0 : ℝ), ∃ t₀ > (0 : ℝ),
    ∀ᶠ m in Filter.cofinite, ∀ t ∈ Icc (0 : ℝ) t₀, Φ m (2 * t) ≤ η * Φ m t

/-- Equivalence characterization of `UniformDelta2AtZero`. -/
@[grind =]
theorem uniformDelta2AtZero_iff (Φ : ι → OrliczFun) :
    UniformDelta2AtZero Φ ↔
      ∃ η > (0 : ℝ), ∃ t₀ > (0 : ℝ),
        ∀ᶠ m in Filter.cofinite, ∀ t ∈ Icc (0 : ℝ) t₀, Φ m (2 * t) ≤ η * Φ m t :=
  Iff.rfl

/-- A family of Orlicz functions `Φ : ι → OrliczFun` satisfies the *uniform global
`Δ₂`-condition* if there exists `η > 0` such that `Φ m (2 * t) ≤ η * Φ m t` holds for all `t ≥ 0`
and cofinitely many `m : ι`. -/
@[expose]
def UniformGlobalDelta2 (Φ : ι → OrliczFun) : Prop :=
  ∃ η > (0 : ℝ), ∀ᶠ m in Filter.cofinite, ∀ t ≥ (0 : ℝ), Φ m (2 * t) ≤ η * Φ m t

/-- Equivalence characterization of `UniformGlobalDelta2`. -/
@[grind =]
theorem uniformGlobalDelta2_iff (Φ : ι → OrliczFun) :
    UniformGlobalDelta2 Φ ↔
      ∃ η > (0 : ℝ), ∀ᶠ m in Filter.cofinite, ∀ t ≥ (0 : ℝ), Φ m (2 * t) ≤ η * Φ m t :=
  Iff.rfl

/-- The exact Musielak–Orlicz `δ₂`-condition for a family `Φ : ι → OrliczFun`: there exist
`η > 0`, `δ > 0`, and a nonnegative summable sequence `a : ι → ℝ` such that
`Φ m (2 * t) ≤ η * Φ m t + a m` whenever `0 ≤ t` and `Φ m t ≤ δ`. -/
@[expose]
def Delta2SeqCondition (Φ : ι → OrliczFun) : Prop :=
  ∃ η > (0 : ℝ), ∃ δ > (0 : ℝ), ∃ a : ι → ℝ,
    (∀ m, 0 ≤ a m) ∧ Summable a ∧
      ∀ m, ∀ t ≥ (0 : ℝ), Φ m t ≤ δ → Φ m (2 * t) ≤ η * Φ m t + a m

/-- Equivalence characterization of `Delta2SeqCondition`. -/
@[grind =]
theorem delta2SeqCondition_iff (Φ : ι → OrliczFun) :
    Delta2SeqCondition Φ ↔
      ∃ η > (0 : ℝ), ∃ δ > (0 : ℝ), ∃ a : ι → ℝ,
        (∀ m, 0 ≤ a m) ∧ Summable a ∧
          ∀ m, ∀ t ≥ (0 : ℝ), Φ m t ≤ δ → Φ m (2 * t) ≤ η * Φ m t + a m :=
  Iff.rfl

/-- Every uniformly global `Δ₂` family satisfies the uniform `Δ₂`-condition at the origin. -/
theorem UniformGlobalDelta2.uniformDelta2AtZero {Φ : ι → OrliczFun}
    (h : UniformGlobalDelta2 Φ) : UniformDelta2AtZero Φ := by
  obtain ⟨η, hη, hev⟩ := h
  refine ⟨η, hη, 1, zero_lt_one, ?_⟩
  filter_upwards [hev] with m hm t ht
  exact hm t ht.1

/-- On `ℤ`, a predicate holds cofinitely iff it holds for all `m` with `|m| ≥ M` for some
`M : ℕ`. -/
private lemma eventually_cofinite_int_iff (P : ℤ → Prop) :
    (∀ᶠ m in Filter.cofinite, P m) ↔ ∃ M : ℕ, ∀ m : ℤ, (M : ℤ) ≤ |m| → P m := by
  constructor
  · intro h
    rw [Filter.eventually_cofinite] at h
    set S : Finset ℤ := h.toFinset
    refine ⟨(S.sup fun m ↦ m.natAbs) + 1, fun m hm ↦ ?_⟩
    by_contra hnot
    have hmS : m ∈ S := h.mem_toFinset.2 hnot
    have hle : m.natAbs ≤ S.sup fun k ↦ k.natAbs := Finset.le_sup (f := Int.natAbs) hmS
    have habs : |m| = (m.natAbs : ℤ) := Int.abs_eq_natAbs m
    omega
  · rintro ⟨M, hM⟩
    rw [Filter.eventually_cofinite]
    refine (Set.finite_Icc (-(M : ℤ)) (M : ℤ)).subset fun m hm ↦ ?_
    have hlt : |m| < (M : ℤ) := by
      by_contra hge
      push Not at hge
      exact hm (hM m hge)
    exact abs_le.1 hlt.le

/-- `ℤ`-tail characterization of `UniformDelta2AtZero`: `Φ m (2 * t) ≤ η * Φ m t` holds on
`[0, t₀]` for all `m : ℤ` with `|m| ≥ M`. -/
theorem uniformDelta2AtZero_int_iff (Φ : ℤ → OrliczFun) :
    UniformDelta2AtZero Φ ↔
      ∃ η > (0 : ℝ), ∃ t₀ > (0 : ℝ), ∃ M : ℕ,
        ∀ m : ℤ, (M : ℤ) ≤ |m| → ∀ t ∈ Icc (0 : ℝ) t₀, Φ m (2 * t) ≤ η * Φ m t := by
  simp only [uniformDelta2AtZero_iff, eventually_cofinite_int_iff]

/-- `ℤ`-tail characterization of `UniformGlobalDelta2`: `Φ m (2 * t) ≤ η * Φ m t` holds for all
`t ≥ 0` and all `m : ℤ` with `|m| ≥ M`. -/
theorem uniformGlobalDelta2_int_iff (Φ : ℤ → OrliczFun) :
    UniformGlobalDelta2 Φ ↔
      ∃ η > (0 : ℝ), ∃ M : ℕ,
        ∀ m : ℤ, (M : ℤ) ≤ |m| → ∀ t ≥ (0 : ℝ), Φ m (2 * t) ≤ η * Φ m t := by
  simp only [uniformGlobalDelta2_iff, eventually_cofinite_int_iff]

/-! ### Iteration and Arbitrary-Multiplier Characterizations -/

/-- Dyadic iteration of the `Δ₂`-bound at the origin: if `Φ (2 * t) ≤ η * Φ t` on `[0, t₀]`,
then `Φ (2 ^ n * t) ≤ η ^ n * Φ t` for all `n : ℕ` and `t ∈ [0, t₀ / 2 ^ n]`. -/
private lemma iter_two_pow_atZero {Φ : OrliczFun} {η t₀ : ℝ} (hη : 0 < η)
    (h : ∀ t ∈ Icc (0 : ℝ) t₀, Φ (2 * t) ≤ η * Φ t) :
    ∀ n : ℕ, ∀ t ∈ Icc (0 : ℝ) (t₀ / (2 : ℝ) ^ n),
      Φ ((2 : ℝ) ^ n * t) ≤ η ^ n * Φ t := by
  intro n
  induction n with
  | zero =>
    intro t _
    simp
  | succ n ih =>
    intro t ⟨ht0, htle⟩
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have ht_le_prev : t ≤ t₀ / (2 : ℝ) ^ n := by
      have h1 : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ (n + 1) := by
        rw [pow_succ]
        linarith
      exact htle.trans (div_le_div_of_nonneg_left (by
        by_contra ht0_neg
        push Not at ht0_neg
        have : t₀ / (2 : ℝ) ^ (n + 1) < 0 := div_neg_of_neg_of_pos ht0_neg (by positivity)
        linarith) hpow_pos h1)
    have h2n_le : (2 : ℝ) ^ n * t ≤ t₀ := by
      have := (le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ (n + 1))).1 htle
      rw [pow_succ] at this
      have ht_nonneg : 0 ≤ (2 : ℝ) ^ n * t := mul_nonneg hpow_pos.le ht0
      linarith
    have hstep := h ((2 : ℝ) ^ n * t) ⟨mul_nonneg hpow_pos.le ht0, h2n_le⟩
    have hprev := ih t ⟨ht0, ht_le_prev⟩
    calc Φ ((2 : ℝ) ^ (n + 1) * t)
        = Φ (2 * ((2 : ℝ) ^ n * t)) := by rw [pow_succ]; ring_nf
      _ ≤ η * Φ ((2 : ℝ) ^ n * t) := hstep
      _ ≤ η * (η ^ n * Φ t) := mul_le_mul_of_nonneg_left hprev hη.le
      _ = η ^ (n + 1) * Φ t := by rw [pow_succ]; ring

/-- Dyadic iteration of the global `Δ₂`-bound: if `Φ (2 * t) ≤ η * Φ t` for all `t ≥ 0`, then
`Φ (2 ^ n * t) ≤ η ^ n * Φ t` for all `n : ℕ` and `t ≥ 0`. -/
private lemma iter_two_pow_global {Φ : OrliczFun} {η : ℝ} (hη : 0 < η)
    (h : ∀ t ≥ (0 : ℝ), Φ (2 * t) ≤ η * Φ t) :
    ∀ n : ℕ, ∀ t ≥ (0 : ℝ), Φ ((2 : ℝ) ^ n * t) ≤ η ^ n * Φ t := by
  intro n
  induction n with
  | zero =>
    intro t _
    simp
  | succ n ih =>
    intro t ht
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    calc Φ ((2 : ℝ) ^ (n + 1) * t)
        = Φ (2 * ((2 : ℝ) ^ n * t)) := by rw [pow_succ]; ring_nf
      _ ≤ η * Φ ((2 : ℝ) ^ n * t) := h _ (mul_nonneg hpow_pos.le ht)
      _ ≤ η * (η ^ n * Φ t) := mul_le_mul_of_nonneg_left (ih t ht) hη.le
      _ = η ^ (n + 1) * Φ t := by rw [pow_succ]; ring

/-- Choose `n : ℕ` with `θ ≤ 2 ^ n`. -/
private lemma exists_le_two_pow (θ : ℝ) : ∃ n : ℕ, θ ≤ (2 : ℝ) ^ n := by
  obtain ⟨n, hn⟩ := exists_nat_gt θ
  refine ⟨n, hn.le.trans ?_⟩
  exact_mod_cast (Nat.lt_two_pow_self (n := n)).le

/-- Arbitrary-multiplier bound from `UniformDelta2AtZero`: for every `θ > 0`, there exist
`η_θ > 0` and `t_θ > 0` such that `Φ m (θ * t) ≤ η_θ * Φ m t` holds on `[0, t_θ]` cofinitely. -/
theorem UniformDelta2AtZero.exists_mul_bound {Φ : ι → OrliczFun}
    (h : UniformDelta2AtZero Φ) {θ : ℝ} (hθ : 0 < θ) :
    ∃ ηθ > (0 : ℝ), ∃ tθ > (0 : ℝ),
      ∀ᶠ m in Filter.cofinite, ∀ t ∈ Icc (0 : ℝ) tθ, Φ m (θ * t) ≤ ηθ * Φ m t := by
  obtain ⟨η, hη, t₀, ht₀, hev⟩ := h
  obtain ⟨n, hn⟩ := exists_le_two_pow θ
  refine ⟨η ^ n, pow_pos hη n, t₀ / (2 : ℝ) ^ n, div_pos ht₀ (by positivity), ?_⟩
  filter_upwards [hev] with m hm t ht
  have hmono : Φ m (θ * t) ≤ Φ m ((2 : ℝ) ^ n * t) :=
    (Φ m).monotoneOn (mul_nonneg hθ.le ht.1) (mul_nonneg (by positivity) ht.1)
      (mul_le_mul_of_nonneg_right hn ht.1)
  exact hmono.trans (iter_two_pow_atZero hη hm n t ht)

/-- Arbitrary-multiplier characterization of `UniformDelta2AtZero`: `Φ` satisfies
`UniformDelta2AtZero` iff there exists a single finite exception set `s ⊆ ι` outside which, for
every `θ > 0`, there exist `η_θ > 0` and `t_θ > 0` with `Φ m (θ * t) ≤ η_θ * Φ m t` on `[0, t_θ]`.
-/
theorem uniformDelta2AtZero_iff_forall_pos_mul (Φ : ι → OrliczFun) :
    UniformDelta2AtZero Φ ↔
      ∃ s : Set ι, s.Finite ∧ ∀ θ > (0 : ℝ), ∃ ηθ > (0 : ℝ), ∃ tθ > (0 : ℝ),
        ∀ m ∉ s, ∀ t ∈ Icc (0 : ℝ) tθ, Φ m (θ * t) ≤ ηθ * Φ m t := by
  constructor
  · rintro ⟨η, hη, t₀, ht₀, hev⟩
    rw [Filter.eventually_cofinite] at hev
    refine ⟨_, hev, fun θ hθ ↦ ?_⟩
    obtain ⟨n, hn⟩ := exists_le_two_pow θ
    refine ⟨η ^ n, pow_pos hη n, t₀ / (2 : ℝ) ^ n, div_pos ht₀ (by positivity), fun m hm t ht ↦ ?_⟩
    have hm' : ∀ u ∈ Icc (0 : ℝ) t₀, Φ m (2 * u) ≤ η * Φ m u := by
      simpa only [Set.mem_ofPred_eq, not_not] using hm
    have hmono : Φ m (θ * t) ≤ Φ m ((2 : ℝ) ^ n * t) :=
      (Φ m).monotoneOn (mul_nonneg hθ.le ht.1) (mul_nonneg (by positivity) ht.1)
        (mul_le_mul_of_nonneg_right hn ht.1)
    exact hmono.trans (iter_two_pow_atZero hη hm' n t ht)
  · rintro ⟨s, hs, hθ⟩
    obtain ⟨η, hη, t₀, ht₀, hm⟩ := hθ 2 two_pos
    refine ⟨η, hη, t₀, ht₀, ?_⟩
    rw [Filter.eventually_cofinite]
    exact hs.subset fun m hnot ↦ by_contra fun hms ↦ hnot (hm m hms)

/-- Arbitrary-multiplier bound from `UniformGlobalDelta2`: for every `θ > 0`, there exists
`η_θ > 0` such that `Φ m (θ * t) ≤ η_θ * Φ m t` holds for all `t ≥ 0` cofinitely. -/
theorem UniformGlobalDelta2.exists_mul_bound {Φ : ι → OrliczFun}
    (h : UniformGlobalDelta2 Φ) {θ : ℝ} (hθ : 0 < θ) :
    ∃ ηθ > (0 : ℝ), ∀ᶠ m in Filter.cofinite, ∀ t ≥ (0 : ℝ), Φ m (θ * t) ≤ ηθ * Φ m t := by
  obtain ⟨η, hη, hev⟩ := h
  obtain ⟨n, hn⟩ := exists_le_two_pow θ
  refine ⟨η ^ n, pow_pos hη n, ?_⟩
  filter_upwards [hev] with m hm t ht
  have hmono : Φ m (θ * t) ≤ Φ m ((2 : ℝ) ^ n * t) :=
    (Φ m).monotoneOn (mul_nonneg hθ.le ht) (mul_nonneg (by positivity) ht)
      (mul_le_mul_of_nonneg_right hn ht)
  exact hmono.trans (iter_two_pow_global hη hm n t ht)

/-- Arbitrary-multiplier characterization of `UniformGlobalDelta2`: `Φ` satisfies
`UniformGlobalDelta2` iff there exists a single finite exception set `s ⊆ ι` outside which, for
every `θ > 0`, there exists `η_θ > 0` with `Φ m (θ * t) ≤ η_θ * Φ m t` for all `t ≥ 0`. -/
theorem uniformGlobalDelta2_iff_forall_pos_mul (Φ : ι → OrliczFun) :
    UniformGlobalDelta2 Φ ↔
      ∃ s : Set ι, s.Finite ∧ ∀ θ > (0 : ℝ), ∃ ηθ > (0 : ℝ),
        ∀ m ∉ s, ∀ t ≥ (0 : ℝ), Φ m (θ * t) ≤ ηθ * Φ m t := by
  constructor
  · rintro ⟨η, hη, hev⟩
    rw [Filter.eventually_cofinite] at hev
    refine ⟨_, hev, fun θ hθ ↦ ?_⟩
    obtain ⟨n, hn⟩ := exists_le_two_pow θ
    refine ⟨η ^ n, pow_pos hη n, fun m hm t ht ↦ ?_⟩
    have hm' : ∀ u ≥ (0 : ℝ), Φ m (2 * u) ≤ η * Φ m u := by
      simpa only [Set.mem_ofPred_eq, not_not] using hm
    have hmono : Φ m (θ * t) ≤ Φ m ((2 : ℝ) ^ n * t) :=
      (Φ m).monotoneOn (mul_nonneg hθ.le ht) (mul_nonneg (by positivity) ht)
        (mul_le_mul_of_nonneg_right hn ht)
    exact hmono.trans (iter_two_pow_global hη hm' n t ht)
  · rintro ⟨s, hs, hθ⟩
    obtain ⟨η, hη, hm⟩ := hθ 2 two_pos
    refine ⟨η, hη, ?_⟩
    rw [Filter.eventually_cofinite]
    exact hs.subset fun m hnot ↦ by_contra fun hms ↦ hnot (hm m hms)

/-- Positive scalar weights preserve `GlobalDelta2` uniformly across the family. -/
theorem OrliczFun.GlobalDelta2.uniformGlobalDelta2_smul {Φ : OrliczFun}
    (hΦ : Φ.GlobalDelta2) {μ : ι → ℝ} (hμ : ∀ m, 0 < μ m) :
    UniformGlobalDelta2 fun m ↦ Φ.smul (μ m) (hμ m) := by
  obtain ⟨η, hη, hbound⟩ := hΦ
  refine ⟨η, hη, Eventually.of_forall fun m t ht ↦ ?_⟩
  simp only [OrliczFun.smul_apply]
  calc μ m * Φ (2 * t)
      ≤ μ m * (η * Φ t) := mul_le_mul_of_nonneg_left (hbound t ht) (hμ m).le
    _ = η * (μ m * Φ t) := by ring

/-- Variable-exponent power family (Nakano space): if `1 ≤ α m ≤ A` uniformly in `m`, then
`m ↦ OrliczFun.power (α m) (hα m)` satisfies `UniformGlobalDelta2`. -/
theorem uniformGlobalDelta2_power_of_bdd {α : ι → ℝ} (hα : ∀ m, 1 ≤ α m)
    (hbdd : ∃ A : ℝ, ∀ m, α m ≤ A) :
    UniformGlobalDelta2 fun m ↦ OrliczFun.power (α m) (hα m) := by
  obtain ⟨A, hA⟩ := hbdd
  refine ⟨(2 : ℝ) ^ A, Real.rpow_pos_of_pos two_pos A, Eventually.of_forall fun m t ht ↦ ?_⟩
  simp only [OrliczFun.power_apply, Real.mul_rpow two_pos.le ht]
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (hA m))
    (Real.rpow_nonneg ht (α m))

end UniformDelta2

/-! ### Exact Musielak–Orlicz `δ₂` Characterization of `s_Φ = c_Φ = ℓ_Φ` -/

section EqualityCharacterization

variable {ι 𝕜 : Type*} [RCLike 𝕜]

/-- Forward step of the `δ₂`-condition: if `Delta2SeqCondition Φ` holds and `p ∈ c_Φ`, then
`2 • p ∈ c_Φ`. -/
private lemma two_smul_mem_modularSeqClass_of_delta2SeqCondition {Φ : ι → OrliczFun}
    (hδ₂ : Delta2SeqCondition Φ) {p : ι → 𝕜} (hp : p ∈ modularSeqClass Φ 𝕜) :
    (2 : ℝ) • p ∈ modularSeqClass Φ 𝕜 := by
  obtain ⟨η, hη, δ, hδ, a, ha0, ha_sum, hbound⟩ := hδ₂
  have hsum_p : Summable fun m ↦ Φ m ‖p m‖ := (mem_modularSeqClass_iff_summable Φ p).1 hp
  rw [mem_modularSeqClass_iff_summable]
  have hev_small : ∀ᶠ m in Filter.cofinite, Φ m ‖p m‖ ≤ δ := by
    have htend : Tendsto (fun m ↦ Φ m ‖p m‖) Filter.cofinite (𝓝 0) :=
      hsum_p.tendsto_cofinite_zero
    filter_upwards [htend (Iio_mem_nhds hδ)] with m hm
    exact hm.le
  classical
  rw [Filter.eventually_cofinite] at hev_small
  let S : Finset ι := hev_small.toFinset
  let b : ι → ℝ := fun m ↦ if m ∈ S then Φ m (2 * ‖p m‖) else 0
  have hb_sum : Summable b := summable_of_ne_finset_zero (s := S) fun m hm ↦ ite_eq_right hm
  have hdom : Summable fun m ↦ b m + (η * Φ m ‖p m‖ + a m) :=
    hb_sum.add ((hsum_p.mul_left η).add ha_sum)
  refine Summable.of_nonneg_of_le (fun m ↦ (Φ m).nonneg (norm_nonneg _)) (fun m ↦ ?_) hdom
  have hnorm : ‖((2 : ℝ) • p) m‖ = 2 * ‖p m‖ := by
    rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  rw [hnorm]
  by_cases hmS : m ∈ S
  · have hrest : 0 ≤ η * Φ m ‖p m‖ + a m :=
      add_nonneg (mul_nonneg hη.le ((Φ m).nonneg (norm_nonneg _))) (ha0 m)
    simp only [b, ite_eq_left hmS]
    linarith
  · have hm : Φ m ‖p m‖ ≤ δ := by
      by_contra hnot
      exact hmS (hev_small.mem_toFinset.2 hnot)
    simp only [b, ite_eq_right hmS, zero_add]
    exact hbound m ‖p m‖ (norm_nonneg _) hm

/-- Under `Delta2SeqCondition Φ`, every element of `modularSeqClass Φ 𝕜` lies in
`smallModularSeqSubmodule Φ 𝕜`. -/
private lemma memSmallModularSeq_of_mem_modularSeqClass_of_delta2SeqCondition {Φ : ι → OrliczFun}
    (hδ₂ : Delta2SeqCondition Φ) {p : ι → 𝕜} (hp : p ∈ modularSeqClass Φ 𝕜) :
    MemSmallModularSeq Φ p := by
  have hpow : ∀ n : ℕ, ((2 : ℝ) ^ n) • p ∈ modularSeqClass Φ 𝕜 := by
    intro n
    induction n with
    | zero => simpa using hp
    | succ n ih =>
      have h2 := two_smul_mem_modularSeqClass_of_delta2SeqCondition hδ₂ ih
      have heq : (2 : ℝ) • ((2 : ℝ) ^ n • p) = ((2 : ℝ) ^ (n + 1)) • p := by
        ext m
        simp [smul_smul, pow_succ']
      rwa [heq] at h2
  intro ρ hρ
  obtain ⟨n, hn⟩ := exists_le_two_pow ρ⁻¹
  have hle : seqModular Φ (fun m ↦ (ρ⁻¹ : ℝ) • p m) ≤
      seqModular Φ (((2 : ℝ) ^ n) • p) := by
    refine seqModular_mono fun m ↦ ?_
    rw [Pi.smul_apply, norm_smul, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.2 hρ.le),
      Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ n)]
    exact mul_le_mul_of_nonneg_right hn (norm_nonneg _)
  exact hle.trans_lt (hpow n)

/-- Under `Delta2SeqCondition Φ`, `smallModularSeqSubmodule Φ 𝕜 = largeModularSeqSubmodule Φ 𝕜`. -/
private lemma small_eq_large_of_delta2SeqCondition {Φ : ι → OrliczFun}
    (hδ₂ : Delta2SeqCondition Φ) :
    smallModularSeqSubmodule Φ 𝕜 = largeModularSeqSubmodule Φ 𝕜 := by
  refine le_antisymm (fun p hp ↦ hp.memLargeModularSeq) fun p hp ↦ ?_
  obtain ⟨ρ, hρ, hmod⟩ := hp
  have hq : (fun m ↦ (ρ⁻¹ : ℝ) • p m) ∈ modularSeqClass Φ 𝕜 := hmod
  have hq_small : MemSmallModularSeq Φ (fun m ↦ (ρ⁻¹ : ℝ) • p m) :=
    memSmallModularSeq_of_mem_modularSeqClass_of_delta2SeqCondition hδ₂ hq
  have hp_eq : p = (RCLike.ofReal ρ : 𝕜) • (fun m ↦ (ρ⁻¹ : ℝ) • p m) := by
    ext m
    simp only [Pi.smul_apply, smul_eq_mul, ← RCLike.real_smul_eq_coe_mul, smul_smul,
      mul_inv_cancel₀ hρ.ne', one_smul]
  rw [hp_eq]
  exact hq_small.smul (RCLike.ofReal ρ)

/-- For a fixed coordinate `m`, multiplier `η > 0`, and threshold `δ > 0`, define the excess
supremum `sSup {Φ m (2 * t) | 0 ≤ t ∧ Φ m t ≤ δ ∧ η * Φ m t < Φ m (2 * t)}` (or `0` if empty). -/
private def badExcess (Φ : ι → OrliczFun) (η δ : ℝ) (m : ι) : ℝ :=
  sSup {r : ℝ | ∃ t ≥ (0 : ℝ), Φ m t ≤ δ ∧ η * Φ m t < Φ m (2 * t) ∧ r = Φ m (2 * t)}

private lemma badExcess_bddAbove (Φ : ι → OrliczFun) (η : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) (m : ι) :
    BddAbove {r : ℝ | ∃ t ≥ (0 : ℝ), Φ m t ≤ δ ∧ η * Φ m t < Φ m (2 * t) ∧ r = Φ m (2 * t)} := by
  refine ⟨Φ m (2 * (Φ m).inv δ), ?_⟩
  rintro r ⟨t, ht0, hΦt, _, rfl⟩
  have ht_le : t ≤ (Φ m).inv δ := ((Φ m).le_inv_iff hδ ht0).2 hΦt
  exact (Φ m).monotoneOn (mul_nonneg two_pos.le ht0)
    (mul_nonneg two_pos.le ((Φ m).inv_nonneg δ)) (by linarith)

private lemma badExcess_nonneg (Φ : ι → OrliczFun) (η δ : ℝ) (m : ι) :
    0 ≤ badExcess Φ η δ m :=
  Real.sSup_nonneg fun _ ⟨_, ht0, _, _, hr⟩ ↦ hr ▸ (Φ m).nonneg (mul_nonneg two_pos.le ht0)

private lemma apply_two_mul_le_add_badExcess (Φ : ι → OrliczFun) {η : ℝ} (hη : 0 ≤ η)
    {δ : ℝ} (hδ : 0 ≤ δ) (m : ι) {t : ℝ} (ht0 : 0 ≤ t) (hΦt : Φ m t ≤ δ) :
    Φ m (2 * t) ≤ η * Φ m t + badExcess Φ η δ m := by
  rcases le_or_gt (Φ m (2 * t)) (η * Φ m t) with hle | hgt
  · linarith [badExcess_nonneg Φ η δ m]
  · have hmem : Φ m (2 * t) ≤ badExcess Φ η δ m :=
      le_csSup (badExcess_bddAbove Φ η hδ m) ⟨t, ht0, hΦt, hgt, rfl⟩
    have hη_nonneg : 0 ≤ η * Φ m t := mul_nonneg hη ((Φ m).nonneg ht0)
    linarith

/-- Extraction step when `¬ Delta2SeqCondition Φ`: for every `n : ℕ` and every finite set of
already used coordinates `S : Finset ι`, there exist a finite set `B : Finset ι` disjoint from `S`
and nonnegative values `t : ι → ℝ` such that `∑ m ∈ B, Φ m (t m) ≤ 2 * (2 : ℝ)⁻¹ ^ n` and
`1 ≤ ∑ m ∈ B, Φ m (2 * t m)`. -/
private lemma exists_disjoint_block_of_not_delta2SeqCondition {Φ : ι → OrliczFun}
    (hnot : ¬ Delta2SeqCondition Φ) (n : ℕ) (S : Finset ι) :
    ∃ (B : Finset ι) (t : ι → ℝ), Disjoint B S ∧ (∀ m ∈ B, 0 ≤ t m) ∧
      ∑ m ∈ B, Φ m (t m) ≤ 2 * (2 : ℝ)⁻¹ ^ n ∧ 1 ≤ ∑ m ∈ B, Φ m (2 * t m) := by
  classical
  set η : ℝ := (2 : ℝ) ^ n
  set δ : ℝ := (2 : ℝ)⁻¹ ^ n
  have hη : 0 < η := by positivity
  have hδ : 0 < δ := by positivity
  set a : ι → ℝ := badExcess Φ η δ
  have ha0 : ∀ m, 0 ≤ a m := fun m ↦ badExcess_nonneg Φ η δ m
  have ha_not_sum : ¬ Summable a := fun hsum ↦
    hnot ⟨η, hη, δ, hδ, a, ha0, hsum, fun m t ht0 hΦt ↦
      apply_two_mul_le_add_badExcess Φ hη.le hδ.le m ht0 hΦt⟩
  -- Since `a ≥ 0` is not summable, its finite partial sums outside `S` are unbounded.
  have hex_finset : ∃ A : Finset ι, Disjoint A S ∧ (2 : ℝ) < ∑ m ∈ A, a m := by
    by_contra hbdd
    push Not at hbdd
    refine ha_not_sum (summable_of_sum_le ha0 (c := (∑ m ∈ S, a m) + 2) fun F ↦ ?_)
    have hdisj_is : Disjoint (F \ S) (F ∩ S) :=
      Finset.disjoint_left.2 fun _ hm1 hm2 ↦
        (Finset.mem_sdiff.1 hm1).2 (Finset.mem_inter.1 hm2).2
    have hsplit : ∑ m ∈ F, a m = (∑ m ∈ F \ S, a m) + ∑ m ∈ F ∩ S, a m := by
      rw [← Finset.sum_union hdisj_is, Finset.sdiff_union_inter]
    have h1 : ∑ m ∈ F ∩ S, a m ≤ ∑ m ∈ S, a m :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun m _ _ ↦ ha0 m
    have h2 : ∑ m ∈ F \ S, a m ≤ 2 := hbdd (F \ S) Finset.sdiff_disjoint
    linarith
  obtain ⟨A, hA_disj, hA_gt⟩ := hex_finset
  -- Restrict `A` to coordinates where `a m > 0`.
  set A' : Finset ι := A.filter fun m ↦ 0 < a m
  have hA'_disj : Disjoint A' S := hA_disj.mono_left (Finset.filter_subset _ A)
  have hA'_gt : (2 : ℝ) < ∑ m ∈ A', a m := by
    have heq : ∑ m ∈ A', a m = ∑ m ∈ A, a m := by
      refine Finset.sum_subset (Finset.filter_subset _ A) fun m _ hm ↦ ?_
      simp only [A', Finset.mem_filter, not_and, not_lt] at hm
      exact le_antisymm (hm ‹_›) (ha0 m)
    linarith
  have hA'_ne : A'.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    simp [hemp] at hA'_gt
    norm_num at hA'_gt
  -- For each `m ∈ A'`, pick `t_m ≥ 0` with `Φ m t_m ≤ δ`, `η * Φ m t_m < Φ m (2 * t_m)`, and
  -- `a m / 2 < Φ m (2 * t_m)`.
  have hpick : ∀ m ∈ A', ∃ t ≥ (0 : ℝ),
      Φ m t ≤ δ ∧ η * Φ m t < Φ m (2 * t) ∧ a m / 2 < Φ m (2 * t) := by
    intro m hm
    have ham : 0 < a m := (Finset.mem_filter.1 hm).2
    set E : Set ℝ :=
      {r : ℝ | ∃ t ≥ (0 : ℝ), Φ m t ≤ δ ∧ η * Φ m t < Φ m (2 * t) ∧ r = Φ m (2 * t)}
    have hEne : E.Nonempty := by
      by_contra hE
      rw [Set.not_nonempty_iff_eq_empty] at hE
      have : a m = 0 := by simp [a, badExcess, E, hE]
      linarith
    obtain ⟨r, ⟨t, ht0, hΦt, hgt, rfl⟩, hr_gt⟩ :=
      exists_lt_of_lt_csSup hEne (half_lt_self ham : a m / 2 < sSup E)
    exact ⟨t, ht0, hΦt, hgt, hr_gt⟩
  choose! t ht_spec using hpick
  have hsum_gt_one : (1 : ℝ) < ∑ m ∈ A', Φ m (2 * t m) := by
    have hsum_half : (∑ m ∈ A', a m) / 2 < ∑ m ∈ A', Φ m (2 * t m) := by
      rw [Finset.sum_div]
      exact Finset.sum_lt_sum_of_nonempty hA'_ne fun m hm ↦ (ht_spec m hm).2.2.2
    linarith
  -- Case 1: some single coordinate `m₀ ∈ A'` already has `1 ≤ Φ m₀ (2 * t m₀)`.
  by_cases hsingle : ∃ m₀ ∈ A', (1 : ℝ) ≤ Φ m₀ (2 * t m₀)
  · obtain ⟨m₀, hm₀, hge1⟩ := hsingle
    refine ⟨{m₀}, t, hA'_disj.mono_left (Finset.singleton_subset_iff.2 hm₀),
      fun m hm ↦ by rw [Finset.mem_singleton.1 hm]; exact (ht_spec m₀ hm₀).1, ?_, ?_⟩
    · rw [Finset.sum_singleton]
      have h1 := (ht_spec m₀ hm₀).2.1
      linarith
    · rw [Finset.sum_singleton]
      exact hge1
  · -- Case 2: every `m ∈ A'` has `Φ m (2 * t m) < 1`. Take an inclusion-minimal subset `B ⊆ A'`
    -- with `1 ≤ ∑ m ∈ B, Φ m (2 * t m)`.
    push Not at hsingle
    set P : Finset ι → Prop := fun B ↦ B ⊆ A' ∧ (1 : ℝ) ≤ ∑ m ∈ B, Φ m (2 * t m)
    have hcard_ex : ∃ k : ℕ, ∃ B : Finset ι, P B ∧ B.card = k :=
      ⟨A'.card, A', ⟨Subset.rfl, hsum_gt_one.le⟩, rfl⟩
    obtain ⟨B, ⟨hBA', hB_ge1⟩, hB_card⟩ := Nat.find_spec hcard_ex
    have hB_ne : B.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      simp [hemp] at hB_ge1
      norm_num at hB_ge1
    obtain ⟨m₀, hm₀B⟩ := hB_ne
    have hB_erase_lt : ∑ m ∈ B.erase m₀, Φ m (2 * t m) < 1 := by
      by_contra hge
      push Not at hge
      have hcard_lt : (B.erase m₀).card < Nat.find hcard_ex := by
        rw [← hB_card]
        exact Finset.card_erase_lt_of_mem hm₀B
      exact Nat.find_min hcard_ex hcard_lt
        ⟨B.erase m₀, ⟨(Finset.erase_subset m₀ B).trans hBA', hge⟩, rfl⟩
    have hB_lt_two : ∑ m ∈ B, Φ m (2 * t m) < 2 := by
      rw [← Finset.add_sum_erase _ _ hm₀B]
      linarith [hsingle m₀ (hBA' hm₀B)]
    have hB_sum_le : ∑ m ∈ B, Φ m (t m) ≤ 2 * δ := by
      have hη_mul : η * ∑ m ∈ B, Φ m (t m) ≤ ∑ m ∈ B, Φ m (2 * t m) := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun m hm ↦ (ht_spec m (hBA' hm)).2.2.1.le
      have hle2 : η * ∑ m ∈ B, Φ m (t m) ≤ 2 := hη_mul.trans hB_lt_two.le
      have hηδ : η⁻¹ = δ := by simp [η, δ, inv_pow]
      calc ∑ m ∈ B, Φ m (t m)
          = η⁻¹ * (η * ∑ m ∈ B, Φ m (t m)) := by rw [← mul_assoc, inv_mul_cancel₀ hη.ne', one_mul]
        _ ≤ η⁻¹ * 2 := mul_le_mul_of_nonneg_left hle2 (inv_nonneg.2 hη.le)
        _ = 2 * δ := by rw [hηδ, mul_comm]
    exact ⟨B, t, hA'_disj.mono_left hBA', fun m hm ↦ (ht_spec m (hBA' hm)).1, hB_sum_le, hB_ge1⟩

/-- Recursive construction of pairwise disjoint finite blocks witnessing `p ∈ c_Φ \ h_Φ` when
`¬ Delta2SeqCondition Φ`. -/
private lemma exists_disjoint_blocks_of_not_delta2SeqCondition {Φ : ι → OrliczFun}
    (hnot : ¬ Delta2SeqCondition Φ) :
    ∃ (B : ℕ → Finset ι) (t : ℕ → ι → ℝ),
      Pairwise (fun i j ↦ Disjoint (B i) (B j)) ∧
      (∀ n, ∀ m ∈ B n, 0 ≤ t n m) ∧
      (∀ n, ∑ m ∈ B n, Φ m (t n m) ≤ 2 * (2 : ℝ)⁻¹ ^ n) ∧
      (∀ n, 1 ≤ ∑ m ∈ B n, Φ m (2 * t n m)) := by
  classical
  -- Step function taking `(n, cumulative union S)` to `(B_n, t_n, S ∪ B_n)`.
  let chooseBlock (n : ℕ) (S : Finset ι) : Finset ι × (ι → ℝ) :=
    let h := exists_disjoint_block_of_not_delta2SeqCondition hnot n S
    (h.choose, h.choose_spec.choose)
  have hchoose (n : ℕ) (S : Finset ι) :
      Disjoint (chooseBlock n S).1 S ∧
      (∀ m ∈ (chooseBlock n S).1, 0 ≤ (chooseBlock n S).2 m) ∧
      ∑ m ∈ (chooseBlock n S).1, Φ m ((chooseBlock n S).2 m) ≤ 2 * (2 : ℝ)⁻¹ ^ n ∧
      1 ≤ ∑ m ∈ (chooseBlock n S).1, Φ m (2 * (chooseBlock n S).2 m) :=
    (exists_disjoint_block_of_not_delta2SeqCondition hnot n S).choose_spec.choose_spec
  let cum : ℕ → Finset ι :=
    Nat.rec ∅ fun n S ↦ S ∪ (chooseBlock n S).1
  let B : ℕ → Finset ι := fun n ↦ (chooseBlock n (cum n)).1
  let t : ℕ → ι → ℝ := fun n ↦ (chooseBlock n (cum n)).2
  have hcum_mono : Monotone cum :=
    monotone_nat_of_le_succ fun n ↦ Finset.subset_union_left
  have hB_sub : ∀ i j, i < j → B i ⊆ cum j := fun i j hij ↦
    Finset.subset_union_right.trans (hcum_mono (Nat.succ_le_of_lt hij))
  refine ⟨B, t, ?_, fun n ↦ (hchoose n (cum n)).2.1,
    fun n ↦ (hchoose n (cum n)).2.2.1, fun n ↦ (hchoose n (cum n)).2.2.2⟩
  intro i j hij
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact ((hchoose j (cum j)).1.mono_right (hB_sub i j hlt)).symm
  · exact (hchoose i (cum i)).1.mono_right (hB_sub j i hgt)

/-- Converse step: if `¬ Delta2SeqCondition Φ`, there exists `p ∈ modularSeqClass Φ 𝕜` with
`p ∉ smallModularSeqSubmodule Φ 𝕜` (specifically `2 • p ∉ modularSeqClass Φ 𝕜`). -/
private lemma exists_mem_modularSeqClass_not_memSmall_of_not_delta2SeqCondition
    {Φ : ι → OrliczFun} (hnot : ¬ Delta2SeqCondition Φ) :
    ∃ p : ι → 𝕜, p ∈ modularSeqClass Φ 𝕜 ∧ ¬ MemSmallModularSeq Φ p := by
  classical
  obtain ⟨B, t, hdisj, ht0, hsum_small, hsum_big⟩ :=
    exists_disjoint_blocks_of_not_delta2SeqCondition hnot
  let p : ι → 𝕜 := fun m ↦
    if h : ∃ n : ℕ, m ∈ B n then (RCLike.ofReal (t h.choose m) : 𝕜) else 0
  have hp_on : ∀ n, ∀ m ∈ B n, ‖p m‖ = t n m := by
    intro n m hm
    have hex : ∃ k : ℕ, m ∈ B k := ⟨n, hm⟩
    have hch : hex.choose = n := by
      by_contra hne
      exact Finset.disjoint_left.1 (hdisj hne) hex.choose_spec hm
    simp only [p, dite_eq_left hex, hch, RCLike.norm_ofReal, abs_of_nonneg (ht0 n m hm)]
  have hp_off : ∀ m, (∀ n, m ∉ B n) → p m = 0 := by
    intro m hm
    exact dite_eq_right fun ⟨n, hmn⟩ ↦ hm n hmn
  refine ⟨p, ?_, ?_⟩
  · -- Show `p ∈ modularSeqClass Φ 𝕜` via partial sum bound `≤ 4`.
    rw [mem_modularSeqClass_iff_summable]
    refine summable_of_sum_le (fun m ↦ (Φ m).nonneg (norm_nonneg _)) (c := 4) fun F ↦ ?_
    -- Find `N` large enough so every `m ∈ F` belonging to some `B n` has `n < N`.
    have hN_ex : ∃ N : ℕ, ∀ m ∈ F, ∀ n, m ∈ B n → n < N := by
      let idx : ι → ℕ := fun m ↦ if h : ∃ n, m ∈ B n then h.choose + 1 else 0
      refine ⟨F.sup idx, fun m hm n hmn ↦ ?_⟩
      have hex : ∃ k, m ∈ B k := ⟨n, hmn⟩
      have hch : hex.choose = n := by
        by_contra hne
        exact Finset.disjoint_left.1 (hdisj hne) hex.choose_spec hmn
      have hidx : idx m = n + 1 := by simp only [idx, dite_eq_left hex, hch]
      have hle : idx m ≤ F.sup idx := Finset.le_sup hm
      omega
    obtain ⟨N, hN⟩ := hN_ex
    set U : Finset ι := (Finset.range N).biUnion B
    have hsub : ∑ m ∈ F, Φ m ‖p m‖ ≤ ∑ m ∈ U, Φ m ‖p m‖ := by
      have heq1 : ∑ m ∈ F ∩ U, Φ m ‖p m‖ = ∑ m ∈ F, Φ m ‖p m‖ := by
        refine Finset.sum_subset Finset.inter_subset_left fun m hmF hnot_in ↦ ?_
        have hnotU : m ∉ U := fun hmU ↦ hnot_in (Finset.mem_inter.2 ⟨hmF, hmU⟩)
        have hall : ∀ n, m ∉ B n := fun n hmn ↦
          hnotU (Finset.mem_biUnion.2 ⟨n, Finset.mem_range.2 (hN m hmF n hmn), hmn⟩)
        simp [hp_off m hall]
      rw [← heq1]
      exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
        fun m _ _ ↦ (Φ m).nonneg (norm_nonneg _)
    have hU_eq : ∑ m ∈ U, Φ m ‖p m‖ = ∑ n ∈ Finset.range N, ∑ m ∈ B n, Φ m (t n m) := by
      rw [Finset.sum_biUnion (fun i _ j _ hij ↦ hdisj hij)]
      refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun m hm ↦ by
        rw [hp_on n m hm]
    have hgeom : ∑ n ∈ Finset.range N, (2 : ℝ) * (2 : ℝ)⁻¹ ^ n ≤ 4 := by
      rw [← Finset.mul_sum]
      have hle_two : ∑ n ∈ Finset.range N, (2 : ℝ)⁻¹ ^ n ≤ 2 := by
        rw [geom_sum_eq (by norm_num : (2 : ℝ)⁻¹ ≠ 1)]
        have hpow_nonneg : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ N := by positivity
        have hsimp : ((2 : ℝ)⁻¹ ^ N - 1) / ((2 : ℝ)⁻¹ - 1) = 2 * (1 - (2 : ℝ)⁻¹ ^ N) := by ring
        rw [hsimp]
        linarith
      linarith
    calc ∑ m ∈ F, Φ m ‖p m‖
        ≤ ∑ m ∈ U, Φ m ‖p m‖ := hsub
      _ = ∑ n ∈ Finset.range N, ∑ m ∈ B n, Φ m (t n m) := hU_eq
      _ ≤ ∑ n ∈ Finset.range N, 2 * (2 : ℝ)⁻¹ ^ n :=
        Finset.sum_le_sum fun n _ ↦ hsum_small n
      _ ≤ 4 := hgeom
  · -- Show `¬ MemSmallModularSeq Φ p` by testing `ρ = 1 / 2`.
    intro hsmall
    have hsum2 : Summable fun m ↦ Φ m (‖p m‖ / (1 / 2 : ℝ)) :=
      (memSmallModularSeq_iff_summable Φ p).1 hsmall (1 / 2) (by norm_num)
    obtain ⟨N, hN⟩ := exists_nat_gt (∑' m, Φ m (‖p m‖ / (1 / 2 : ℝ)))
    set U : Finset ι := (Finset.range N).biUnion B
    have hle_tsum : ∑ m ∈ U, Φ m (‖p m‖ / (1 / 2 : ℝ)) ≤ ∑' m, Φ m (‖p m‖ / (1 / 2 : ℝ)) :=
      hsum2.sum_le_tsum U fun m _ ↦ (Φ m).nonneg (div_nonneg (norm_nonneg _) (by norm_num))
    have hU_ge : (N : ℝ) ≤ ∑ m ∈ U, Φ m (‖p m‖ / (1 / 2 : ℝ)) := by
      rw [Finset.sum_biUnion (fun i _ j _ hij ↦ hdisj hij)]
      calc (N : ℝ)
          = ∑ _n ∈ Finset.range N, (1 : ℝ) := by simp
        _ ≤ ∑ n ∈ Finset.range N, ∑ m ∈ B n, Φ m (2 * t n m) :=
          Finset.sum_le_sum fun n _ ↦ hsum_big n
        _ = ∑ n ∈ Finset.range N, ∑ m ∈ B n, Φ m (‖p m‖ / (1 / 2 : ℝ)) := by
          refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun m hm ↦ ?_
          congr 1
          rw [hp_on n m hm]
          ring
    linarith

/-- **Musielak–Orlicz `δ₂` equality theorem**: over an arbitrary index type `ι` and scalar field
`𝕜` with `[RCLike 𝕜]`, the small and large Musielak–Orlicz sequence spaces coincide if and only
if `Φ` satisfies the Musielak–Orlicz `δ₂`-condition `Delta2SeqCondition Φ`. -/
theorem small_eq_large_iff_delta2SeqCondition (Φ : ι → OrliczFun) :
    smallModularSeqSubmodule Φ 𝕜 = largeModularSeqSubmodule Φ 𝕜 ↔ Delta2SeqCondition Φ := by
  refine ⟨fun heq ↦ ?_, small_eq_large_of_delta2SeqCondition⟩
  by_contra hnot
  obtain ⟨p, hp_class, hp_not_small⟩ :=
    exists_mem_modularSeqClass_not_memSmall_of_not_delta2SeqCondition (𝕜 := 𝕜) hnot
  have hp_large : p ∈ largeModularSeqSubmodule Φ 𝕜 := ⟨1, zero_lt_one, by simpa using hp_class⟩
  rw [← heq] at hp_large
  exact hp_not_small hp_large

/-- The modular sequence class `c_Φ` coincides with `ℓ_Φ` if and only if `Delta2SeqCondition Φ`
holds. -/
theorem modularSeqClass_eq_large_iff_delta2SeqCondition (Φ : ι → OrliczFun) :
    modularSeqClass Φ 𝕜 = (largeModularSeqSubmodule Φ 𝕜 : Set (ι → 𝕜)) ↔
      Delta2SeqCondition Φ := by
  constructor
  · intro heq
    rw [← small_eq_large_iff_delta2SeqCondition (𝕜 := 𝕜)]
    exact le_antisymm (fun _ hp ↦ hp.memLargeModularSeq)
      (le_smallModularSeqSubmodule_of_subset_modularSeqClass Φ _ heq.symm.subset)
  · intro hδ₂
    refine Set.Subset.antisymm (fun p hp ↦ ⟨1, zero_lt_one, by simpa using hp⟩) fun p hp ↦ ?_
    have hp_small : MemSmallModularSeq Φ p := by
      have heq := (small_eq_large_iff_delta2SeqCondition (𝕜 := 𝕜) Φ).2 hδ₂
      rwa [← mem_smallModularSeqSubmodule_iff, heq]
    exact hp_small.mem_modularSeqClass

/-- The small modular sequence space `h_Φ` coincides with the modular sequence class `c_Φ` if and
only if `Delta2SeqCondition Φ` holds. -/
theorem small_eq_modularSeqClass_iff_delta2SeqCondition (Φ : ι → OrliczFun) :
    (smallModularSeqSubmodule Φ 𝕜 : Set (ι → 𝕜)) = modularSeqClass Φ 𝕜 ↔
      Delta2SeqCondition Φ := by
  constructor
  · intro heq
    rw [← small_eq_large_iff_delta2SeqCondition (𝕜 := 𝕜)]
    refine le_antisymm (fun _ hp ↦ hp.memLargeModularSeq) ?_
    rw [← span_modularSeqClass_eq_largeModularSeqSubmodule Φ 𝕜]
    exact Submodule.span_le.2 heq.symm.subset
  · intro hδ₂
    refine Set.Subset.antisymm (fun _ hp ↦ hp.mem_modularSeqClass) fun p hp ↦ ?_
    exact memSmallModularSeq_of_mem_modularSeqClass_of_delta2SeqCondition hδ₂ hp

/-- Full three-way equality `h_Φ = c_Φ = ℓ_Φ` holds if and only if `Delta2SeqCondition Φ` holds. -/
theorem small_eq_modularClass_eq_large_iff_delta2SeqCondition (Φ : ι → OrliczFun) :
    ((smallModularSeqSubmodule Φ 𝕜 : Set (ι → 𝕜)) = modularSeqClass Φ 𝕜 ∧
      modularSeqClass Φ 𝕜 = (largeModularSeqSubmodule Φ 𝕜 : Set (ι → 𝕜))) ↔
      Delta2SeqCondition Φ := by
  rw [small_eq_modularSeqClass_iff_delta2SeqCondition,
    modularSeqClass_eq_large_iff_delta2SeqCondition, and_self]

/-! ### Sufficient Criteria and Constant-Family Specialization -/

/-- Every uniformly global `Δ₂` family satisfies `Delta2SeqCondition`. -/
theorem UniformGlobalDelta2.delta2SeqCondition {Φ : ι → OrliczFun}
    (h : UniformGlobalDelta2 Φ) : Delta2SeqCondition Φ := by
  classical
  obtain ⟨η, hη, hev⟩ := h
  rw [Filter.eventually_cofinite] at hev
  let S : Finset ι := hev.toFinset
  let a : ι → ℝ := fun m ↦ if m ∈ S then Φ m (2 * (Φ m).inv 1) else 0
  refine ⟨η, hη, 1, zero_lt_one, a, ?_, ?_, ?_⟩
  · intro m
    dsimp [a]
    split_ifs
    · exact (Φ m).nonneg (mul_nonneg two_pos.le ((Φ m).inv_nonneg 1))
    · exact le_rfl
  · exact summable_of_ne_finset_zero (s := S) fun m hm ↦ ite_eq_right hm
  · intro m t ht0 hΦt
    by_cases hmS : m ∈ S
    · have ht_le : t ≤ (Φ m).inv 1 := ((Φ m).le_inv_iff zero_le_one ht0).2 hΦt
      have h2t : Φ m (2 * t) ≤ Φ m (2 * (Φ m).inv 1) :=
        (Φ m).monotoneOn (mul_nonneg two_pos.le ht0)
          (mul_nonneg two_pos.le ((Φ m).inv_nonneg 1)) (by linarith)
      have hη_nonneg : 0 ≤ η * Φ m t := mul_nonneg hη.le ((Φ m).nonneg ht0)
      simp only [a, ite_eq_left hmS]
      linarith
    · have hm : ∀ s ≥ (0 : ℝ), Φ m (2 * s) ≤ η * Φ m s := by
        by_contra hnot
        exact hmS (hev.mem_toFinset.2 hnot)
      simp only [a, ite_eq_right hmS, add_zero]
      exact hm t ht0

/-- Under `UniformGlobalDelta2 Φ`, the small and large Musielak–Orlicz sequence spaces coincide. -/
theorem small_eq_large_of_uniformGlobalDelta2 {Φ : ι → OrliczFun}
    (h : UniformGlobalDelta2 Φ) :
    smallModularSeqSubmodule Φ 𝕜 = largeModularSeqSubmodule Φ 𝕜 :=
  (small_eq_large_iff_delta2SeqCondition (𝕜 := 𝕜) Φ).2 h.delta2SeqCondition

/-- If `Φ` satisfies `UniformDelta2AtZero` and has a cofinite positive lower bound at every
`t > 0`, then `Φ` satisfies `Delta2SeqCondition`. -/
theorem UniformDelta2AtZero.delta2SeqCondition_of_eventually_lower_bound {Φ : ι → OrliczFun}
    (h : UniformDelta2AtZero Φ)
    (hlb : ∀ t > (0 : ℝ), ∃ c > (0 : ℝ), ∀ᶠ m in Filter.cofinite, c ≤ Φ m t) :
    Delta2SeqCondition Φ := by
  classical
  obtain ⟨η, hη, t₀, ht₀, hev⟩ := h
  obtain ⟨c, hc, hev_lb⟩ := hlb t₀ ht₀
  have hboth : ∀ᶠ m in Filter.cofinite,
      (∀ t ∈ Icc (0 : ℝ) t₀, Φ m (2 * t) ≤ η * Φ m t) ∧ c ≤ Φ m t₀ :=
    hev.and hev_lb
  rw [Filter.eventually_cofinite] at hboth
  let S : Finset ι := hboth.toFinset
  let a : ι → ℝ := fun m ↦ if m ∈ S then Φ m (2 * (Φ m).inv c) else 0
  refine ⟨η, hη, c, hc, a, ?_, ?_, ?_⟩
  · intro m
    dsimp [a]
    split_ifs
    · exact (Φ m).nonneg (mul_nonneg two_pos.le ((Φ m).inv_nonneg c))
    · exact le_rfl
  · exact summable_of_ne_finset_zero (s := S) fun m hm ↦ ite_eq_right hm
  · intro m t ht0 hΦt
    by_cases hmS : m ∈ S
    · have ht_le : t ≤ (Φ m).inv c := ((Φ m).le_inv_iff hc.le ht0).2 hΦt
      have h2t : Φ m (2 * t) ≤ Φ m (2 * (Φ m).inv c) :=
        (Φ m).monotoneOn (mul_nonneg two_pos.le ht0)
          (mul_nonneg two_pos.le ((Φ m).inv_nonneg c)) (by linarith)
      have hη_nonneg : 0 ≤ η * Φ m t := mul_nonneg hη.le ((Φ m).nonneg ht0)
      simp only [a, ite_eq_left hmS]
      linarith
    · have hm : (∀ s ∈ Icc (0 : ℝ) t₀, Φ m (2 * s) ≤ η * Φ m s) ∧ c ≤ Φ m t₀ := by
        by_contra hnot
        exact hmS (hboth.mem_toFinset.2 hnot)
      have ht_le_t₀ : t ≤ t₀ := by
        by_contra hgt
        push Not at hgt
        have hstrict := (Φ m).strictMonoOn ht₀.le ht0 hgt
        linarith
      simp only [a, ite_eq_right hmS, add_zero]
      exact hm.1 t ⟨ht0, ht_le_t₀⟩

/-- Under `UniformDelta2AtZero Φ` together with a cofinite positive lower bound at every `t > 0`,
the small and large Musielak–Orlicz sequence spaces coincide. -/
theorem small_eq_large_of_uniformDelta2AtZero_of_eventually_lower_bound {Φ : ι → OrliczFun}
    (h : UniformDelta2AtZero Φ)
    (hlb : ∀ t > (0 : ℝ), ∃ c > (0 : ℝ), ∀ᶠ m in Filter.cofinite, c ≤ Φ m t) :
    smallModularSeqSubmodule Φ 𝕜 = largeModularSeqSubmodule Φ 𝕜 :=
  (small_eq_large_iff_delta2SeqCondition (𝕜 := 𝕜) Φ).2
    (h.delta2SeqCondition_of_eventually_lower_bound hlb)

/-- Classical Orlicz sequence-space specialization: for an infinite index type `ι` and a constant
Orlicz function `Φ`, `h_Φ = ℓ_Φ` holds if and only if `Φ` satisfies the `Δ₂`-condition at the
origin. -/
theorem small_eq_large_const_iff_delta2AtZero [Infinite ι] (Φ : OrliczFun) :
    smallModularSeqSubmodule (fun _ : ι ↦ Φ) 𝕜 = largeModularSeqSubmodule (fun _ : ι ↦ Φ) 𝕜 ↔
      Φ.Delta2AtZero := by
  rw [small_eq_large_iff_delta2SeqCondition]
  constructor
  · rintro ⟨η, hη, δ, hδ, a, _, ha_sum, hbound⟩
    -- Since `a` is summable on an infinite index set, `a m → 0` along `cofinite`.
    have hinf_small : ∀ ε > (0 : ℝ), ∃ m : ι, a m < ε := fun ε hε ↦ by
      have hev : ∀ᶠ m in Filter.cofinite, a m < ε :=
        ha_sum.tendsto_cofinite_zero (Iio_mem_nhds hε)
      exact hev.exists
    refine ⟨η + 1, by linarith, Φ.inv δ, Φ.inv_pos_of_pos hδ, fun t ⟨ht0, ht_le⟩ ↦ ?_⟩
    rcases eq_or_lt_of_le ht0 with rfl | htpos
    · simp
    · have hΦt_pos : 0 < Φ t := Φ.pos_of_pos htpos
      have hΦt_le : Φ t ≤ δ := (Φ.le_inv_iff hδ.le ht0).1 ht_le
      obtain ⟨m, hm⟩ := hinf_small (Φ t) hΦt_pos
      have hle := hbound m t ht0 hΦt_le
      linarith
  · intro hΦ
    have hunif : UniformDelta2AtZero fun _ : ι ↦ Φ := by
      obtain ⟨η, hη, t₀, ht₀, hbound⟩ := hΦ
      exact ⟨η, hη, t₀, ht₀, Eventually.of_forall fun _ ↦ hbound⟩
    exact hunif.delta2SeqCondition_of_eventually_lower_bound fun t ht ↦
      ⟨Φ t, Φ.pos_of_pos ht, Eventually.of_forall fun _ ↦ le_rfl⟩

end EqualityCharacterization

/-! ### Positive and Negative Witnesses -/

section Witnesses

/-- Elementary upper bound for `expSubOneSub`: on `[0, 1]`,
`exp (2 * t) - 2 * t - 1 ≤ (2 * (exp 1 - 1) ^ 2 + 2) * (exp t - t - 1)`. -/
private lemma expSubOneSub_two_mul_le_on_unit {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    OrliczFun.expSubOneSub (2 * t) ≤
      (2 * (Real.exp 1 - 1) ^ 2 + 2) * OrliczFun.expSubOneSub t := by
  simp only [OrliczFun.expSubOneSub_apply]
  have hlow : t ^ 2 / 2 ≤ Real.exp t - t - 1 := by
    have h := Real.sum_le_exp_of_nonneg ht0 3
    simp [Finset.sum_range_succ, Nat.factorial] at h
    linarith
  have hlin : Real.exp t - 1 ≤ t * (Real.exp 1 - 1) := by
    simpa [OrliczFun.expSubOne_apply] using OrliczFun.expSubOne.map_mul_le ht0 ht1 zero_le_one
  have hexp_nonneg : 0 ≤ Real.exp t - 1 := sub_nonneg.2 (Real.one_le_exp ht0)
  have hsq : (Real.exp t - 1) ^ 2 ≤ (t * (Real.exp 1 - 1)) ^ 2 :=
    pow_le_pow_left₀ hexp_nonneg hlin 2
  have h2t : Real.exp (2 * t) = Real.exp t * Real.exp t := by rw [two_mul, Real.exp_add]
  have hident : Real.exp (2 * t) - 2 * t - 1 =
      (Real.exp t - 1) ^ 2 + 2 * (Real.exp t - t - 1) := by
    rw [h2t]; ring
  rw [hident]
  have hsq2 : (t * (Real.exp 1 - 1)) ^ 2 ≤ 2 * (Real.exp 1 - 1) ^ 2 * (Real.exp t - t - 1) := by
    nlinarith [sq_nonneg (Real.exp 1 - 1)]
  linarith

/-- Positive witness: the weighted shifted-exponential family
`Φ m (t) = (exp t - t - 1) / (|m| + 1)` on `ℤ` satisfies `UniformDelta2AtZero`. -/
theorem uniformDelta2AtZero_expSubOneSub_div :
    UniformDelta2AtZero (fun m : ℤ ↦
      OrliczFun.expSubOneSub.smul ((|(m : ℝ)| + 1)⁻¹) (inv_pos.2 (by positivity))) := by
  refine ⟨2 * (Real.exp 1 - 1) ^ 2 + 2, by positivity, 1, zero_lt_one,
    Eventually.of_forall fun m t ⟨ht0, ht1⟩ ↦ ?_⟩
  simp only [OrliczFun.smul_apply]
  have hpos : (0 : ℝ) < (|(m : ℝ)| + 1)⁻¹ := inv_pos.2 (by positivity)
  calc (|(m : ℝ)| + 1)⁻¹ * OrliczFun.expSubOneSub (2 * t)
      ≤ (|(m : ℝ)| + 1)⁻¹ * ((2 * (Real.exp 1 - 1) ^ 2 + 2) * OrliczFun.expSubOneSub t) :=
        mul_le_mul_of_nonneg_left (expSubOneSub_two_mul_le_on_unit ht0 ht1) hpos.le
    _ = (2 * (Real.exp 1 - 1) ^ 2 + 2) *
          ((|(m : ℝ)| + 1)⁻¹ * OrliczFun.expSubOneSub t) := by ring

/-- Negative witness: the flat exponential-barrier Orlicz function `OrliczFun.expSubInv` fails
`OrliczFun.Delta2AtZero`. -/
theorem not_delta2AtZero_expSubInv : ¬ OrliczFun.expSubInv.Delta2AtZero := by
  rintro ⟨η, hη, t₀, ht₀, hbound⟩
  -- For `t > 0`, `expSubInv (2 * t) / expSubInv t = exp (t + (2 * t)⁻¹) ≥ exp ((2 * t)⁻¹)`.
  -- Choose `t ∈ (0, t₀]` small enough that `η < exp ((2 * t)⁻¹)`.
  set M : ℝ := max 1 (Real.log η + 1)
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  set t : ℝ := min t₀ (1 / (2 * M))
  have htpos : 0 < t := lt_min ht₀ (by positivity)
  have ht_le_t₀ : t ≤ t₀ := min_le_left _ _
  have ht_le_inv : t ≤ 1 / (2 * M) := min_le_right _ _
  have h2t_inv : M ≤ (2 * t)⁻¹ := by
    rw [le_inv_comm₀ hM (by positivity)]
    have hmul : 2 * (1 / (2 * M)) = M⁻¹ := by field_simp [hM.ne']
    linarith
  have hle := hbound t ⟨htpos.le, ht_le_t₀⟩
  rw [OrliczFun.expSubInv_apply_of_pos (mul_pos two_pos htpos),
    OrliczFun.expSubInv_apply_of_pos htpos] at hle
  have hratio : Real.exp (t + (2 * t)⁻¹) * Real.exp (t - t⁻¹) =
      Real.exp (2 * t - (2 * t)⁻¹) := by
    rw [← Real.exp_add]
    congr 1
    field_simp [htpos.ne']
    ring
  rw [← hratio] at hle
  have hη_ge : Real.exp (t + (2 * t)⁻¹) ≤ η :=
    le_of_mul_le_mul_right hle (Real.exp_pos _)
  have hlt : η < Real.exp (t + (2 * t)⁻¹) := by
    calc η = Real.exp (Real.log η) := (Real.exp_log hη).symm
      _ < Real.exp M := Real.exp_lt_exp.2 (lt_of_lt_of_le (lt_add_one _) (le_max_right _ _))
      _ < Real.exp (t + (2 * t)⁻¹) := Real.exp_lt_exp.2 (by linarith)
  linarith

/-- Positive witness: any constant power family `fun _ : ι ↦ OrliczFun.power α hα` (`1 ≤ α`)
satisfies `UniformGlobalDelta2`. -/
theorem uniformGlobalDelta2_power_const {ι : Type*} {α : ℝ} (hα : 1 ≤ α) :
    UniformGlobalDelta2 (fun _ : ι ↦ OrliczFun.power α hα) :=
  uniformGlobalDelta2_power_of_bdd (fun _ ↦ hα) ⟨α, fun _ ↦ le_rfl⟩

end Witnesses

end PaperLib.MusielakOrliczSeq
