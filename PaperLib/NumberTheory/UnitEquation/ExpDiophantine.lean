module

public import PaperLib.NumberTheory.UnitEquation.EvertseBound

import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Set.Card
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exponential Diophantine Finiteness from Evertse's Rational $S$-Unit Bound

This module applies Evertse's theorem for the two-term rational $S$-unit equation
(`TauCeti.finite_ratSUnitSolutionSet` and `TauCeti.ncard_ratSUnitSolutionSet_le_evertse` in
`PaperLib/NumberTheory/UnitEquation/EvertseBound.lean`) to two-base exponential Diophantine
equations and small-difference inequalities over `ℕ`, `ℤ`, `ℚ`, and `ℝ`:

1. **Exact exponential equations (`d ^ m * u₁ - e ^ n * u₂ = v`)**: for `2 ≤ d`, `2 ≤ e`,
   `0 < u₁`, `0 < u₂`, and `v ≠ 0`, the solution set `{p : ℕ × ℕ | (d : ℤ) ^ p.1 * u₁ -
   (e : ℤ) ^ p.2 * u₂ = v}` injects into `TauCeti.ratSUnitSolutionSet S` where `S` is the union of
   prime factors of `d`, `e`, `u₁`, `u₂`, and `v.natAbs`, yielding both finiteness and Evertse's
   explicit cardinality bound `3 * 7 ^ (2 * S.card + 3)`.
2. **Bounded nonzero exponential differences**: clearing rational denominators reduces
   `|d ^ m * u₁ - e ^ n * u₂| ≤ c` with `d ^ m * u₁ ≠ e ^ n * u₂` (`u₁, u₂ : ℚ`, `0 < u₁, u₂`)
   to a finite union of exact equations with nonzero right-hand sides, hence finiteness.
3. **Multiplicative dependence and arithmetic-progression extraction**: any infinite set
   `I : Set (ℕ × ℕ)` on which `|d ^ m * u₁ - e ^ n * u₂| ≤ c` must contain infinitely many
   equalities `d ^ m * u₁ = e ^ n * u₂`, forcing coprime positive exponents `r, s` with
   `d ^ r = e ^ s` and an infinite arithmetic progression `(r * k + a, s * k + b) ∈ I`.
   Conversely, if no positive powers of `d` and `e` coincide, the full set
   `{p : ℕ × ℕ | |d ^ p.1 * u₁ - e ^ p.2 * u₂| ≤ c}` is finite.
4. **Concrete witnesses**: finiteness of the Catalan-type equation `2 ^ m - 3 ^ n = 1` and of
   `|2 ^ m - 3 ^ n| ≤ c`, contrasted with the infinite family `(3 * k, 2 * k)` solving
   `|4 ^ m - 8 ^ n| ≤ 1`.

## Main declarations

- `NumberTheory.finite_setOf_mul_pow_sub_mul_pow_eq`: finiteness of solutions to
  `d ^ m * u₁ - e ^ n * u₂ = v` (`v ≠ 0`)
- `NumberTheory.ncard_setOf_mul_pow_sub_mul_pow_eq_le`: Evertse cardinality bound for
  `d ^ m * u₁ - e ^ n * u₂ = v` (`v ≠ 0`)
- `NumberTheory.finite_setOf_abs_mul_pow_sub_mul_pow_le_and_ne`: finiteness of nonzero differences
  `|d ^ m * u₁ - e ^ n * u₂| ≤ c` for rational coefficients `u₁, u₂ > 0`
- `NumberTheory.pow_eq_pow_iff_exists_mul`: classification of `d ^ l₁ = e ^ l₂` when `d ^ r = e ^ s`
  with `Nat.Coprime r s`
- `NumberTheory.exists_coprime_pow_eq_pow_and_arithProg_of_infinite_abs_sub_le`: extraction of
  coprime `d ^ r = e ^ s` and an infinite arithmetic progression inside any infinite bounded set
- `NumberTheory.finite_of_not_exists_pos_pow_eq_pow`: finiteness of
  `{p : ℕ × ℕ | |d ^ p.1 * u₁ - e ^ p.2 * u₂| ≤ c}` for multiplicatively independent bases `d, e`
- `NumberTheory.finite_catalan_two_pow_sub_three_pow_eq_one`,
  `NumberTheory.finite_two_pow_three_pow_abs_sub_le`, `NumberTheory.infinite_four_pow_eight_pow_eq`:
  concrete finiteness and multiplicative-dependence separation witnesses
-/

@[expose] public section

open IsDedekindDomain NumberField Rat.HeightOneSpectrum TauCeti

namespace NumberTheory

/-! ### Exact Exponential Equations `d ^ m * u₁ - e ^ n * u₂ = v` -/

private lemma pow_mul_mem_factoredNumbers {S : Finset ℕ} {d u : ℕ}
    (hd : d.primeFactors ⊆ S) (hu : u.primeFactors ⊆ S) (hu0 : u ≠ 0) (hd0 : d ≠ 0) (m : ℕ) :
    d ^ m * u ∈ Nat.factoredNumbers S := by
  refine Nat.mem_factoredNumbers'.mpr fun p hp hpdvd ↦ ?_
  rcases hp.dvd_mul.mp hpdvd with hdm | hdu
  · exact hd (Nat.mem_primeFactors.mpr ⟨hp, hp.dvd_of_dvd_pow hdm, hd0⟩)
  · exact hu (Nat.mem_primeFactors.mpr ⟨hp, hdu, hu0⟩)

private lemma mk0_int_div_mem_sUnits_rat {S : Finset ℕ} {a v : ℤ}
    (ha : a.natAbs ∈ Nat.factoredNumbers S) (hv : v.natAbs ∈ Nat.factoredNumbers S)
    (hne : (a : ℚ) / v ≠ 0) :
    Units.mk0 ((a : ℚ) / v) hne ∈
      Set.unit {w : HeightOneSpectrum (𝓞 ℚ) | (primesEquiv w : ℕ) ∈ S} ℚ := by
  have hv0 : v ≠ 0 := Int.natAbs_ne_zero.mp (Nat.ne_zero_of_mem_factoredNumbers hv)
  refine mem_sUnits_rat_iff_num_den.mpr ⟨?_, ?_⟩
  · rw [Units.val_mk0, Rat.intCast_div_eq_divInt]
    exact Nat.mem_factoredNumbers_of_dvd ha (Int.natAbs_dvd_natAbs.mpr (Rat.num_dvd a hv0))
  · rw [Units.val_mk0, Rat.intCast_div_eq_divInt]
    exact Nat.mem_factoredNumbers_of_dvd hv (Int.natCast_dvd.mp (Rat.den_dvd a v))

private lemma exists_inj_into_ratSUnitSolutionSet {d e u₁ u₂ : ℕ}
    (hd : 2 ≤ d) (he : 2 ≤ e) (hu₁ : 0 < u₁) (hu₂ : 0 < u₂) {v : ℤ} (hv : v ≠ 0) :
    let S : Finset ℕ :=
      d.primeFactors ∪ e.primeFactors ∪ u₁.primeFactors ∪ u₂.primeFactors ∪ v.natAbs.primeFactors
    ∃ f : ℕ × ℕ → ℚˣ × ℚˣ,
      Function.Injective f ∧
      ∀ p ∈ {p : ℕ × ℕ | (d : ℤ) ^ p.1 * u₁ - (e : ℤ) ^ p.2 * u₂ = v},
        f p ∈ ratSUnitSolutionSet S := by
  intro S
  have hd0 : (d : ℚ) ≠ 0 := by positivity
  have he0 : (e : ℚ) ≠ 0 := by positivity
  have hu₁0 : (u₁ : ℚ) ≠ 0 := by positivity
  have hu₂0 : (u₂ : ℚ) ≠ 0 := by positivity
  have hv0 : (v : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hv
  have hx_ne (m : ℕ) : ((d : ℚ) ^ m * u₁) / v ≠ 0 := by positivity
  have hy_ne (n : ℕ) : -((e : ℚ) ^ n * u₂) / v ≠ 0 := by
    rw [neg_div, neg_ne_zero]; positivity
  let f : ℕ × ℕ → ℚˣ × ℚˣ := fun p ↦
    (Units.mk0 (((d : ℚ) ^ p.1 * u₁) / v) (hx_ne p.1),
      Units.mk0 (-((e : ℚ) ^ p.2 * u₂) / v) (hy_ne p.2))
  refine ⟨f, ?_, ?_⟩
  · rintro ⟨m₁, n₁⟩ ⟨m₂, n₂⟩ heq
    have hfst := congrArg (fun q : ℚˣ × ℚˣ ↦ (q.1 : ℚ)) heq
    have hsnd := congrArg (fun q : ℚˣ × ℚˣ ↦ (q.2 : ℚ)) heq
    simp only [f, Units.val_mk0] at hfst hsnd
    have hdm : d ^ m₁ = d ^ m₂ := by
      have h1 : (d : ℚ) ^ m₁ = (d : ℚ) ^ m₂ :=
        mul_right_cancel₀ hu₁0 ((div_left_inj₀ hv0).mp hfst)
      exact_mod_cast h1
    have hen : e ^ n₁ = e ^ n₂ := by
      have h1 : (e : ℚ) ^ n₁ = (e : ℚ) ^ n₂ :=
        mul_right_cancel₀ hu₂0 (neg_inj.mp ((div_left_inj₀ hv0).mp hsnd))
      exact_mod_cast h1
    exact Prod.ext (Nat.pow_right_injective hd hdm) (Nat.pow_right_injective he hen)
  · rintro ⟨m, n⟩ hmn
    have hd_sub : d.primeFactors ⊆ S := by
      intro p hp; simp only [S, Finset.mem_union]; exact Or.inl (Or.inl (Or.inl (Or.inl hp)))
    have he_sub : e.primeFactors ⊆ S := by
      intro p hp; simp only [S, Finset.mem_union]; exact Or.inl (Or.inl (Or.inl (Or.inr hp)))
    have hu₁_sub : u₁.primeFactors ⊆ S := by
      intro p hp; simp only [S, Finset.mem_union]; exact Or.inl (Or.inl (Or.inr hp))
    have hu₂_sub : u₂.primeFactors ⊆ S := by
      intro p hp; simp only [S, Finset.mem_union]; exact Or.inl (Or.inr hp)
    have hv_sub : v.natAbs.primeFactors ⊆ S := by
      intro p hp; simp only [S, Finset.mem_union]; exact Or.inr hp
    have hvS : v.natAbs ∈ Nat.factoredNumbers S :=
      Nat.mem_factoredNumbers_of_primeFactors_subset (Int.natAbs_ne_zero.mpr hv) hv_sub
    have ha1 : (((d ^ m * u₁ : ℕ) : ℤ)).natAbs ∈ Nat.factoredNumbers S := by
      rw [Int.natAbs_natCast]
      exact pow_mul_mem_factoredNumbers hd_sub hu₁_sub hu₁.ne' (by omega) m
    have ha2 : (-((e ^ n * u₂ : ℕ) : ℤ)).natAbs ∈ Nat.factoredNumbers S := by
      rw [Int.natAbs_neg, Int.natAbs_natCast]
      exact pow_mul_mem_factoredNumbers he_sub hu₂_sub hu₂.ne' (by omega) n
    have hx_mem : (f (m, n)).1 ∈
        Set.unit {w : HeightOneSpectrum (𝓞 ℚ) | (primesEquiv w : ℕ) ∈ S} ℚ := by
      have hcast : (((d ^ m * u₁ : ℕ) : ℤ) : ℚ) / v = ((d : ℚ) ^ m * u₁) / v := by push_cast; rfl
      convert mk0_int_div_mem_sUnits_rat ha1 hvS (by simpa [hcast] using hx_ne m) using 1
      exact Units.ext hcast.symm
    have hy_mem : (f (m, n)).2 ∈
        Set.unit {w : HeightOneSpectrum (𝓞 ℚ) | (primesEquiv w : ℕ) ∈ S} ℚ := by
      have hcast : (-((e ^ n * u₂ : ℕ) : ℤ) : ℚ) / v = -((e : ℚ) ^ n * u₂) / v := by
        push_cast; rfl
      convert mk0_int_div_mem_sUnits_rat ha2 hvS (by simpa [hcast] using hy_ne n) using 1
      exact Units.ext hcast.symm
    refine ⟨hx_mem, hy_mem, ?_⟩
    simp only [f, Units.val_mk0]
    have hq : (d : ℚ) ^ m * u₁ - (e : ℚ) ^ n * u₂ = v := by exact_mod_cast hmn
    calc ((d : ℚ) ^ m * u₁) / v + -((e : ℚ) ^ n * u₂) / v
        = ((d : ℚ) ^ m * u₁ - (e : ℚ) ^ n * u₂) / v := by ring
      _ = (v : ℚ) / v := by rw [hq]
      _ = 1 := div_self hv0

/-- Finiteness of solutions `(m, n) ∈ ℕ × ℕ` to `d ^ m * u₁ - e ^ n * u₂ = v` for `2 ≤ d`,
`2 ≤ e`, `0 < u₁`, `0 < u₂`, and `v ≠ 0`, deduced from `TauCeti.finite_ratSUnitSolutionSet`. -/
theorem finite_setOf_mul_pow_sub_mul_pow_eq {d e u₁ u₂ : ℕ}
    (hd : 2 ≤ d) (he : 2 ≤ e) (hu₁ : 0 < u₁) (hu₂ : 0 < u₂) {v : ℤ} (hv : v ≠ 0) :
    {p : ℕ × ℕ | (d : ℤ) ^ p.1 * u₁ - (e : ℤ) ^ p.2 * u₂ = v}.Finite := by
  let S : Finset ℕ :=
    d.primeFactors ∪ e.primeFactors ∪ u₁.primeFactors ∪ u₂.primeFactors ∪ v.natAbs.primeFactors
  obtain ⟨f, hf_inj, hmaps⟩ := exists_inj_into_ratSUnitSolutionSet hd he hu₁ hu₂ hv
  exact ((finite_ratSUnitSolutionSet S).preimage hf_inj.injOn).subset fun p hp ↦ hmaps p hp

/-- Quantitative Evertse bound for `d ^ m * u₁ - e ^ n * u₂ = v`: for `2 ≤ d`, `2 ≤ e`,
`0 < u₁`, `0 < u₂`, and `v ≠ 0`, the solution set has `ncard` at most `3 * 7 ^ (2 * S.card + 3)`,
where `S` is the union of prime factors of `d`, `e`, `u₁`, `u₂`, and `v.natAbs`. -/
theorem ncard_setOf_mul_pow_sub_mul_pow_eq_le {d e u₁ u₂ : ℕ}
    (hd : 2 ≤ d) (he : 2 ≤ e) (hu₁ : 0 < u₁) (hu₂ : 0 < u₂) {v : ℤ} (hv : v ≠ 0) :
    {p : ℕ × ℕ | (d : ℤ) ^ p.1 * u₁ - (e : ℤ) ^ p.2 * u₂ = v}.ncard ≤
      3 * 7 ^ (2 * (d.primeFactors ∪ e.primeFactors ∪ u₁.primeFactors ∪ u₂.primeFactors ∪
        v.natAbs.primeFactors).card + 3) := by
  let S : Finset ℕ :=
    d.primeFactors ∪ e.primeFactors ∪ u₁.primeFactors ∪ u₂.primeFactors ∪ v.natAbs.primeFactors
  obtain ⟨f, hf_inj, hmaps⟩ := exists_inj_into_ratSUnitSolutionSet hd he hu₁ hu₂ hv
  exact (Set.ncard_le_ncard_of_injOn f hmaps hf_inj.injOn (finite_ratSUnitSolutionSet S)).trans
    (ncard_ratSUnitSolutionSet_le_evertse S)

/-! ### Bounded Nonzero Differences over `ℚ` and `ℝ` -/

private lemma den_mul_rat_eq_natAbs {u : ℚ} (hu : 0 < u) :
    (u.den : ℚ) * u = (u.num.natAbs : ℚ) := by
  have hnum : (u.num.natAbs : ℚ) = (u.num : ℚ) := by
    rw [← Int.cast_natCast, Int.natAbs_of_nonneg (Rat.num_pos.mpr hu).le]
  rw [hnum, mul_comm, Rat.mul_den_eq_num]

/-- For `2 ≤ d`, `2 ≤ e`, `0 < u₁`, `0 < u₂` in `ℚ`, and any `c : ℝ`, only finitely many pairs
`p : ℕ × ℕ` satisfy `|d ^ p.1 * u₁ - e ^ p.2 * u₂| ≤ c` with `d ^ p.1 * u₁ ≠ e ^ p.2 * u₂`. -/
theorem finite_setOf_abs_mul_pow_sub_mul_pow_le_and_ne {d e : ℕ}
    (hd : 2 ≤ d) (he : 2 ≤ e) {u₁ u₂ : ℚ} (hu₁ : 0 < u₁) (hu₂ : 0 < u₂) (c : ℝ) :
    {p : ℕ × ℕ | |(d : ℝ) ^ p.1 * (u₁ : ℝ) - (e : ℝ) ^ p.2 * (u₂ : ℝ)| ≤ c ∧
      (d : ℚ) ^ p.1 * u₁ ≠ (e : ℚ) ^ p.2 * u₂}.Finite := by
  let D : ℕ := u₁.den * u₂.den
  let a₁ : ℕ := u₁.num.natAbs * u₂.den
  let a₂ : ℕ := u₂.num.natAbs * u₁.den
  have hD_pos : 0 < D := Nat.mul_pos u₁.den_pos u₂.den_pos
  have ha₁_pos : 0 < a₁ :=
    Nat.mul_pos (Int.natAbs_pos.mpr (Rat.num_pos.mpr hu₁).ne') u₂.den_pos
  have ha₂_pos : 0 < a₂ :=
    Nat.mul_pos (Int.natAbs_pos.mpr (Rat.num_pos.mpr hu₂).ne') u₁.den_pos
  have hDu₁ : (D : ℚ) * u₁ = (a₁ : ℚ) := by
    calc (D : ℚ) * u₁ = (u₂.den : ℚ) * ((u₁.den : ℚ) * u₁) := by push_cast [D]; ring
      _ = (u₂.den : ℚ) * (u₁.num.natAbs : ℚ) := by rw [den_mul_rat_eq_natAbs hu₁]
      _ = (a₁ : ℚ) := by push_cast [a₁]; ring
  have hDu₂ : (D : ℚ) * u₂ = (a₂ : ℚ) := by
    calc (D : ℚ) * u₂ = (u₁.den : ℚ) * ((u₂.den : ℚ) * u₂) := by push_cast [D]; ring
      _ = (u₁.den : ℚ) * (u₂.num.natAbs : ℚ) := by rw [den_mul_rat_eq_natAbs hu₂]
      _ = (a₂ : ℚ) := by push_cast [a₂]; ring
  have hDu₁_real : (D : ℝ) * (u₁ : ℝ) = (a₁ : ℝ) := by exact_mod_cast hDu₁
  have hDu₂_real : (D : ℝ) * (u₂ : ℝ) = (a₂ : ℝ) := by exact_mod_cast hDu₂
  let M : ℤ := ⌈(D : ℝ) * c⌉
  let V : Finset ℤ := (Finset.Icc (-M) M).erase 0
  have hsub : {p : ℕ × ℕ | |(d : ℝ) ^ p.1 * (u₁ : ℝ) - (e : ℝ) ^ p.2 * (u₂ : ℝ)| ≤ c ∧
      (d : ℚ) ^ p.1 * u₁ ≠ (e : ℚ) ^ p.2 * u₂} ⊆
      ⋃ v ∈ (V : Set ℤ), {p : ℕ × ℕ | (d : ℤ) ^ p.1 * a₁ - (e : ℤ) ^ p.2 * a₂ = v} := by
    rintro ⟨m, n⟩ ⟨hle, hne⟩
    let v : ℤ := (d : ℤ) ^ m * a₁ - (e : ℤ) ^ n * a₂
    have hvq : (v : ℚ) = (D : ℚ) * ((d : ℚ) ^ m * u₁ - (e : ℚ) ^ n * u₂) := by
      calc (v : ℚ) = (d : ℚ) ^ m * (a₁ : ℚ) - (e : ℚ) ^ n * (a₂ : ℚ) := by push_cast [v]; rfl
        _ = (d : ℚ) ^ m * ((D : ℚ) * u₁) - (e : ℚ) ^ n * ((D : ℚ) * u₂) := by rw [hDu₁, hDu₂]
        _ = (D : ℚ) * ((d : ℚ) ^ m * u₁ - (e : ℚ) ^ n * u₂) := by ring
    have hv_ne : v ≠ 0 := by
      intro hv0
      have hq0 : (D : ℚ) * ((d : ℚ) ^ m * u₁ - (e : ℚ) ^ n * u₂) = 0 := by
        rw [← hvq, hv0, Int.cast_zero]
      have hD0 : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
      exact hne (sub_eq_zero.mp ((mul_eq_zero.mp hq0).resolve_left hD0))
    have hv_real : (v : ℝ) = (D : ℝ) * ((d : ℝ) ^ m * (u₁ : ℝ) - (e : ℝ) ^ n * (u₂ : ℝ)) := by
      calc (v : ℝ) = (d : ℝ) ^ m * (a₁ : ℝ) - (e : ℝ) ^ n * (a₂ : ℝ) := by push_cast [v]; rfl
        _ = (d : ℝ) ^ m * ((D : ℝ) * (u₁ : ℝ)) - (e : ℝ) ^ n * ((D : ℝ) * (u₂ : ℝ)) := by
          rw [hDu₁_real, hDu₂_real]
        _ = (D : ℝ) * ((d : ℝ) ^ m * (u₁ : ℝ) - (e : ℝ) ^ n * (u₂ : ℝ)) := by ring
    have hv_abs : |(v : ℝ)| ≤ (D : ℝ) * c := by
      rw [hv_real, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (D : ℝ))]
      exact mul_le_mul_of_nonneg_left hle (by positivity)
    have hv_pair := abs_le.mp hv_abs
    have hceil := Int.le_ceil ((D : ℝ) * c)
    have hv_le : v ≤ M := by
      exact_mod_cast hv_pair.2.trans hceil
    have hv_ge : -M ≤ v := by
      exact_mod_cast (neg_le_neg hceil).trans hv_pair.1
    refine Set.mem_iUnion₂.mpr ⟨v, Finset.mem_coe.mpr
      (Finset.mem_erase.mpr ⟨hv_ne, Finset.mem_Icc.mpr ⟨hv_ge, hv_le⟩⟩), rfl⟩
  refine (V.finite_toSet.biUnion fun v hv ↦ ?_).subset hsub
  exact finite_setOf_mul_pow_sub_mul_pow_eq hd he ha₁_pos ha₂_pos (Finset.mem_erase.mp hv).1

/-! ### Multiplicative Dependence and Arithmetic-Progression Extraction -/

/-- Multiplicative dependence classification: if `2 ≤ e`, `0 < r`, `Nat.Coprime r s`, and
`d ^ r = e ^ s`, then `d ^ l₁ = e ^ l₂` holds if and only if `(l₁, l₂) = (r * k, s * k)` for
some `k : ℕ`. -/
theorem pow_eq_pow_iff_exists_mul {d e r s l₁ l₂ : ℕ}
    (he : 2 ≤ e) (hr : 0 < r) (hcop : Nat.Coprime r s) (hpow : d ^ r = e ^ s) :
    d ^ l₁ = e ^ l₂ ↔ ∃ k : ℕ, l₁ = r * k ∧ l₂ = s * k := by
  refine ⟨fun hl ↦ ?_, ?_⟩
  · have he_eq : e ^ (s * l₁) = e ^ (r * l₂) := by
      calc e ^ (s * l₁) = (e ^ s) ^ l₁ := by rw [pow_mul]
        _ = (d ^ r) ^ l₁ := by rw [hpow]
        _ = (d ^ l₁) ^ r := by rw [← pow_mul, mul_comm, pow_mul]
        _ = (e ^ l₂) ^ r := by rw [hl]
        _ = e ^ (r * l₂) := by rw [← pow_mul, mul_comm]
    have hmul : s * l₁ = r * l₂ := Nat.pow_right_injective he he_eq
    have hdvd : r ∣ l₁ := hcop.dvd_of_dvd_mul_left ⟨l₂, by linarith⟩
    obtain ⟨k, rfl⟩ := hdvd
    refine ⟨k, rfl, ?_⟩
    exact Nat.eq_of_mul_eq_mul_left hr (by linarith)
  · rintro ⟨k, rfl, rfl⟩
    rw [pow_mul, hpow, ← pow_mul]

/-- If `I : Set (ℕ × ℕ)` is infinite and `|d ^ p.1 * u₁ - e ^ p.2 * u₂| ≤ c` for all `p ∈ I`
(`2 ≤ d, e`, `0 < u₁, u₂ : ℚ`), then there exist coprime positive integers `r, s` with
`d ^ r = e ^ s` and a base solution `(a, b) ∈ I` such that `(r * k + a, s * k + b) ∈ I` for
infinitely many `k : ℕ`. -/
theorem exists_coprime_pow_eq_pow_and_arithProg_of_infinite_abs_sub_le
    {d e : ℕ} (hd : 2 ≤ d) (he : 2 ≤ e) {u₁ u₂ : ℚ} (hu₁ : 0 < u₁) (hu₂ : 0 < u₂)
    {c : ℝ} {I : Set (ℕ × ℕ)} (hI : I.Infinite)
    (hbdd : ∀ p ∈ I, |(d : ℝ) ^ p.1 * (u₁ : ℝ) - (e : ℝ) ^ p.2 * (u₂ : ℝ)| ≤ c) :
    ∃ r s a b : ℕ, 0 < r ∧ 0 < s ∧ Nat.Coprime r s ∧ d ^ r = e ^ s ∧ (a, b) ∈ I ∧
      {k : ℕ | (r * k + a, s * k + b) ∈ I}.Infinite := by
  classical
  let I_eq : Set (ℕ × ℕ) := {p ∈ I | (d : ℚ) ^ p.1 * u₁ = (e : ℚ) ^ p.2 * u₂}
  let I_ne : Set (ℕ × ℕ) := {p ∈ I | (d : ℚ) ^ p.1 * u₁ ≠ (e : ℚ) ^ p.2 * u₂}
  have hI_ne_fin : I_ne.Finite :=
    (finite_setOf_abs_mul_pow_sub_mul_pow_le_and_ne hd he hu₁ hu₂ c).subset
      fun p hp ↦ ⟨hbdd p hp.1, hp.2⟩
  have hI_union : I = I_eq ∪ I_ne := by
    ext p
    simp only [I_eq, I_ne, Set.mem_union, Set.mem_ofPred_eq]
    constructor
    · intro hp
      by_cases heq : (d : ℚ) ^ p.1 * u₁ = (e : ℚ) ^ p.2 * u₂
      · exact Or.inl ⟨hp, heq⟩
      · exact Or.inr ⟨hp, heq⟩
    · exact fun h ↦ h.elim And.left And.left
  have hI_eq_inf : I_eq.Infinite := by
    intro hfin
    exact hI (hI_union ▸ hfin.union hI_ne_fin)
  have hEx : ∃ a : ℕ, ∃ b : ℕ, (a, b) ∈ I_eq := by
    obtain ⟨⟨a, b⟩, hab⟩ := hI_eq_inf.nonempty
    exact ⟨a, b, hab⟩
  let a : ℕ := Nat.find hEx
  obtain ⟨b, hab_eq⟩ := Nat.find_spec hEx
  have ha_min : ∀ m n : ℕ, (m, n) ∈ I_eq → a ≤ m := fun m n hmn ↦
    Nat.find_min' hEx ⟨n, hmn⟩
  have hd_gt1 : (1 : ℚ) < (d : ℚ) := by exact_mod_cast (by omega : 1 < d)
  have he_gt1 : (1 : ℚ) < (e : ℚ) := by exact_mod_cast (by omega : 1 < e)
  have hstep : ∀ m n : ℕ, (m, n) ∈ I_eq → a ≤ m ∧ b ≤ n ∧ d ^ (m - a) = e ^ (n - b) := by
    intro m n hmn
    have ham : a ≤ m := ha_min m n hmn
    have hda_le : (d : ℚ) ^ a ≤ (d : ℚ) ^ m := (pow_le_pow_iff_right₀ hd_gt1).mpr ham
    have heb_le_hen : (e : ℚ) ^ b ≤ (e : ℚ) ^ n := by
      have hmul : (e : ℚ) ^ b * u₂ ≤ (e : ℚ) ^ n * u₂ := by
        rw [← hab_eq.2, ← hmn.2]
        exact mul_le_mul_of_nonneg_right hda_le hu₁.le
      exact (mul_le_mul_iff_left₀ hu₂).mp hmul
    have hbn : b ≤ n := (pow_le_pow_iff_right₀ he_gt1).mp heb_le_hen
    have hpow_q : (d : ℚ) ^ (m - a) = (e : ℚ) ^ (n - b) := by
      have hpos : (d : ℚ) ^ a * u₁ ≠ 0 := by positivity
      have h1 : (d : ℚ) ^ (m - a) * ((d : ℚ) ^ a * u₁) =
          (e : ℚ) ^ (n - b) * ((d : ℚ) ^ a * u₁) := by
        calc (d : ℚ) ^ (m - a) * ((d : ℚ) ^ a * u₁)
            = (d : ℚ) ^ (m - a + a) * u₁ := by rw [pow_add, mul_assoc]
          _ = (d : ℚ) ^ m * u₁ := by rw [Nat.sub_add_cancel ham]
          _ = (e : ℚ) ^ n * u₂ := hmn.2
          _ = (e : ℚ) ^ (n - b + b) * u₂ := by rw [Nat.sub_add_cancel hbn]
          _ = (e : ℚ) ^ (n - b) * ((e : ℚ) ^ b * u₂) := by rw [pow_add, mul_assoc]
          _ = (e : ℚ) ^ (n - b) * ((d : ℚ) ^ a * u₁) := by rw [hab_eq.2]
      exact mul_right_cancel₀ hpos h1
    refine ⟨ham, hbn, ?_⟩
    exact_mod_cast hpow_q
  obtain ⟨⟨m₀, n₀⟩, hm₀n₀_mem, hm₀n₀_ne⟩ :=
    (hI_eq_inf.sdiff (Set.finite_singleton (a, b))).nonempty
  rw [Set.mem_singleton_iff] at hm₀n₀_ne
  obtain ⟨hm₀_ge, hn₀_ge, hpow₀⟩ := hstep m₀ n₀ hm₀n₀_mem
  have hm₀_gt : a < m₀ := by
    refine lt_of_le_of_ne hm₀_ge fun heqa ↦ hm₀n₀_ne (Prod.ext heqa.symm ?_)
    have he_eq : (e : ℚ) ^ n₀ * u₂ = (e : ℚ) ^ b * u₂ := by
      rw [← hm₀n₀_mem.2, ← heqa, hab_eq.2]
    have hen_eq : e ^ n₀ = e ^ b := by
      exact_mod_cast mul_right_cancel₀ hu₂.ne' he_eq
    exact Nat.pow_right_injective he hen_eq
  have hl₁_pos : 0 < m₀ - a := Nat.sub_pos_of_lt hm₀_gt
  have hl₂_pos : 0 < n₀ - b := by
    by_contra h0
    have h0eq : n₀ - b = 0 := by omega
    rw [h0eq, pow_zero] at hpow₀
    have hgt1 : 1 < d ^ (m₀ - a) := one_lt_pow₀ (by omega) hl₁_pos.ne'
    omega
  let g : ℕ := Nat.gcd (m₀ - a) (n₀ - b)
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left _ hl₁_pos
  let r : ℕ := (m₀ - a) / g
  let s : ℕ := (n₀ - b) / g
  have hcop : Nat.Coprime r s := Nat.coprime_div_gcd_div_gcd hg_pos
  have hrg : r * g = m₀ - a := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have hsg : s * g = n₀ - b := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  have hr_pos : 0 < r := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, zero_mul] at hrg; omega
  have hs_pos : 0 < s := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, zero_mul] at hsg; omega
  have hpow_rs : d ^ r = e ^ s := by
    apply Nat.pow_left_injective hg_pos.ne'
    dsimp only
    rw [← pow_mul, ← pow_mul, hrg, hsg, hpow₀]
  refine ⟨r, s, a, b, hr_pos, hs_pos, hcop, hpow_rs, hab_eq.1, ?_⟩
  let f : ℕ → ℕ × ℕ := fun k ↦ (r * k + a, s * k + b)
  let K : Set ℕ := {k : ℕ | f k ∈ I}
  have hsub_img : I_eq ⊆ f '' K := by
    rintro ⟨m, n⟩ hmn
    obtain ⟨ham, hbn, hpow_mn⟩ := hstep m n hmn
    obtain ⟨k, hk1, hk2⟩ := (pow_eq_pow_iff_exists_mul he hr_pos hcop hpow_rs).mp hpow_mn
    refine ⟨k, ?_, ?_⟩
    · change (r * k + a, s * k + b) ∈ I
      rw [← hk1, ← hk2, Nat.sub_add_cancel ham, Nat.sub_add_cancel hbn]
      exact hmn.1
    · simp only [f, ← hk1, ← hk2, Nat.sub_add_cancel ham, Nat.sub_add_cancel hbn]
  intro hK_fin
  exact hI_eq_inf ((hK_fin.image f).subset hsub_img)

/-- If no positive powers of `d` and `e` agree (`¬ ∃ r s, 0 < r ∧ 0 < s ∧ d ^ r = e ^ s`), then
`{p : ℕ × ℕ | |d ^ p.1 * u₁ - e ^ p.2 * u₂| ≤ c}` is finite for all `u₁, u₂ > 0` in `ℚ` and
`c : ℝ`. -/
theorem finite_of_not_exists_pos_pow_eq_pow {d e : ℕ}
    (hd : 2 ≤ d) (he : 2 ≤ e) {u₁ u₂ : ℚ} (hu₁ : 0 < u₁) (hu₂ : 0 < u₂) (c : ℝ)
    (hnopow : ¬ ∃ r s : ℕ, 0 < r ∧ 0 < s ∧ d ^ r = e ^ s) :
    {p : ℕ × ℕ | |(d : ℝ) ^ p.1 * (u₁ : ℝ) - (e : ℝ) ^ p.2 * (u₂ : ℝ)| ≤ c}.Finite := by
  by_contra hinf
  obtain ⟨r, s, _, _, hr, hs, _, hpow, _, _⟩ :=
    exists_coprime_pow_eq_pow_and_arithProg_of_infinite_abs_sub_le hd he hu₁ hu₂ hinf
      fun _ hp ↦ hp
  exact hnopow ⟨r, s, hr, hs, hpow⟩

/-! ### Concrete `[Nontrivial]` and Separation Witnesses -/

/-- Finiteness of solutions `(m, n) ∈ ℕ × ℕ` to `2 ^ m - 3 ^ n = 1`. -/
theorem finite_catalan_two_pow_sub_three_pow_eq_one :
    {p : ℕ × ℕ | (2 : ℤ) ^ p.1 - (3 : ℤ) ^ p.2 = 1}.Finite := by
  simpa only [Nat.cast_ofNat, Nat.cast_one, mul_one] using
    finite_setOf_mul_pow_sub_mul_pow_eq (d := 2) (e := 3) (u₁ := 1) (u₂ := 1)
      (by decide) (by decide) zero_lt_one zero_lt_one (v := 1) one_ne_zero

/-- For every `c : ℝ`, only finitely many `(m, n) ∈ ℕ × ℕ` satisfy `|2 ^ m - 3 ^ n| ≤ c`. -/
theorem finite_two_pow_three_pow_abs_sub_le (c : ℝ) :
    {p : ℕ × ℕ | |(2 : ℝ) ^ p.1 - (3 : ℝ) ^ p.2| ≤ c}.Finite := by
  have hnopow : ¬ ∃ r s : ℕ, 0 < r ∧ 0 < s ∧ 2 ^ r = 3 ^ s := by
    rintro ⟨r, s, hr, _, h⟩
    have h2 : 2 ∣ 3 ^ s := h ▸ dvd_pow_self 2 hr.ne'
    have h23 : 2 ∣ 3 := Nat.Prime.dvd_of_dvd_pow Nat.prime_two h2
    omega
  simpa only [Nat.cast_ofNat, Rat.cast_one, mul_one] using
    finite_of_not_exists_pos_pow_eq_pow (d := 2) (e := 3) (u₁ := 1) (u₂ := 1)
      (by decide) (by decide) zero_lt_one zero_lt_one c hnopow

/-- Sharpness witness for multiplicative dependence: infinitely many pairs `(m, n) ∈ ℕ × ℕ`
satisfy `|4 ^ m - 8 ^ n| ≤ 1`, via the family `(3 * k, 2 * k)`. -/
theorem infinite_four_pow_eight_pow_eq :
    {p : ℕ × ℕ | |(4 : ℝ) ^ p.1 - (8 : ℝ) ^ p.2| ≤ 1}.Infinite := by
  let f : ℕ → ℕ × ℕ := fun k ↦ (3 * k, 2 * k)
  have hf_inj : Function.Injective f := fun k₁ k₂ h ↦ by
    have h1 := congrArg Prod.fst h
    dsimp only [f] at h1
    omega
  refine (Set.infinite_range_of_injective hf_inj).mono ?_
  rintro _ ⟨k, rfl⟩
  have heq : (4 : ℝ) ^ (3 * k) - (8 : ℝ) ^ (2 * k) = 0 := by
    rw [pow_mul, pow_mul]
    norm_num
  simp only [f, Set.mem_ofPred_eq, heq, abs_zero]
  norm_num

end NumberTheory
