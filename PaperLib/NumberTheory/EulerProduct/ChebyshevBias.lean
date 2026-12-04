module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.LegendreSymbol.ZModChar
public import Mathlib.NumberTheory.PrimeCounting

import PaperLib.NumberTheory.EulerProduct.MeisselMertens
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.NumberTheory.PrimeCounting

/-!
# Aoki–Koyama Chebyshev Bias Framework and Weighted Prime Counting

This module formalizes the Aoki–Koyama asymptotic framework for Chebyshev's bias of real-valued
prime-indexed sequences `c : ℕ → ℝ`, together with the weighted prime-counting function
`π_s(x; q, a)` and its relation to the quadratic character `ZMod.χ₄`:

* `EulerProduct.ChebyshevBias.primeSqrtSum`: the prime square-root weighted partial sum
  $\sum_{p \le \lfloor x \rfloor} c(p) / \sqrt{p}$, with full linearity, congruence, and boundary
  API;
* `EulerProduct.ChebyshevBias.SignEquidistributed`: asymptotic sign equidistribution
  $\#\{p \le \lfloor x \rfloor : c(p) > 0\} / \#\{p \le \lfloor x \rfloor : c(p) < 0\} \to 1$,
  along with sign-congruence, negation/scaling invariance, and prime-density inference;
* `EulerProduct.ChebyshevBias.HasPositiveChebyshevBiasOn`,
  `EulerProduct.ChebyshevBias.HasNegativeChebyshevBiasOn`, and
  `EulerProduct.ChebyshevBias.IsChebyshevUnbiasedOn` (plus `atTop` abbreviations
  `HasPositiveChebyshevBias`, `HasNegativeChebyshevBias`, `IsChebyshevUnbiased`), together with
  negation equivalences, filter monotonicity, mutual exclusivity, and asymptotic inference helpers
  from `C * log (log x) + c₀ + o(1)` and `C * log (log x) + O(1)` asymptotics;
* `EulerProduct.ChebyshevBias.piWeighted`: the weighted prime-counting function
  $\pi_s(x; q, a) = \sum_{p \le \lfloor x \rfloor,\, p \equiv a \pmod q} p^{-s}$ and the exact
  character identity
  $\sum_{p \le \lfloor x \rfloor} \chi_4(p) / \sqrt{p} = \pi_{1/2}(x; 4, 1) - \pi_{1/2}(x; 4, 3)$;
* domain-authentic positive and negative witnesses for `SignEquidistributed`,
  `IsChebyshevUnbiased`, `HasPositiveChebyshevBias`, and `HasNegativeChebyshevBias`.

## Main declarations

- `EulerProduct.ChebyshevBias.primeSqrtSum`, `EulerProduct.ChebyshevBias.primeSqrtSum_def`,
  `EulerProduct.ChebyshevBias.primeSqrtSum_neg`, `EulerProduct.ChebyshevBias.primeSqrtSum_add`,
  `EulerProduct.ChebyshevBias.primeSqrtSum_congr`
- `EulerProduct.ChebyshevBias.SignEquidistributed`,
  `EulerProduct.ChebyshevBias.signEquidistributed_neg`,
  `EulerProduct.ChebyshevBias.signEquidistributed_of_prime_densities`
- `EulerProduct.ChebyshevBias.HasPositiveChebyshevBiasOn`,
  `EulerProduct.ChebyshevBias.HasNegativeChebyshevBiasOn`,
  `EulerProduct.ChebyshevBias.IsChebyshevUnbiasedOn`,
  `EulerProduct.ChebyshevBias.HasPositiveChebyshevBias`,
  `EulerProduct.ChebyshevBias.HasNegativeChebyshevBias`,
  `EulerProduct.ChebyshevBias.IsChebyshevUnbiased`
- `EulerProduct.ChebyshevBias.hasPositiveChebyshevBiasOn_of_tendsto_sub_log_log`,
  `EulerProduct.ChebyshevBias.hasNegativeChebyshevBiasOn_of_tendsto_sub_log_log`,
  `EulerProduct.ChebyshevBias.hasPositiveChebyshevBiasOn_of_sub_log_log_isBigO`,
  `EulerProduct.ChebyshevBias.hasNegativeChebyshevBiasOn_of_sub_log_log_isBigO`
- `EulerProduct.ChebyshevBias.piWeighted`,
  `EulerProduct.ChebyshevBias.primeSqrtSum_chi4_eq_piWeighted_sub`
- `EulerProduct.ChebyshevBias.not_signEquidistributed_const_one`,
  `EulerProduct.ChebyshevBias.not_hasPositiveChebyshevBias_const_one`,
  `EulerProduct.ChebyshevBias.signEquidistributed_neg_one_pow_primeCount`,
  `EulerProduct.ChebyshevBias.isChebyshevUnbiased_neg_one_pow_primeCount`,
  `EulerProduct.ChebyshevBias.hasPositiveChebyshevBias_alt_add_inv_sqrt`,
  `EulerProduct.ChebyshevBias.hasNegativeChebyshevBias_neg_alt_sub_inv_sqrt`
-/

@[expose] public section

open Filter Finset
open scoped Asymptotics Topology

namespace EulerProduct.ChebyshevBias

/-! ### Prime Square-Root Weighted Summatory Function -/

section PrimeSqrtSum

/-- The prime square-root weighted summatory function `∑_{p ≤ ⌊x⌋₊} c p / √p` of a real-valued
arithmetic sequence `c`. -/
noncomputable def primeSqrtSum (c : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑ p ∈ Nat.primesLE ⌊x⌋₊, c p / Real.sqrt (p : ℝ)

/-- Defining equation for `EulerProduct.ChebyshevBias.primeSqrtSum`. -/
lemma primeSqrtSum_def (c : ℕ → ℝ) (x : ℝ) :
    primeSqrtSum c x = ∑ p ∈ Nat.primesLE ⌊x⌋₊, c p / Real.sqrt (p : ℝ) := rfl

@[simp, grind =]
theorem primeSqrtSum_zero (x : ℝ) : primeSqrtSum (fun _ ↦ 0) x = 0 := by
  simp [primeSqrtSum_def]

@[simp, grind =]
theorem primeSqrtSum_neg (c : ℕ → ℝ) (x : ℝ) :
    primeSqrtSum (-c) x = -primeSqrtSum c x := by
  simp [primeSqrtSum_def, neg_div, Finset.sum_neg_distrib]

@[simp, grind =]
theorem primeSqrtSum_add (c₁ c₂ : ℕ → ℝ) (x : ℝ) :
    primeSqrtSum (c₁ + c₂) x = primeSqrtSum c₁ x + primeSqrtSum c₂ x := by
  simp [primeSqrtSum_def, add_div, Finset.sum_add_distrib]

@[simp, grind =]
theorem primeSqrtSum_sub (c₁ c₂ : ℕ → ℝ) (x : ℝ) :
    primeSqrtSum (c₁ - c₂) x = primeSqrtSum c₁ x - primeSqrtSum c₂ x := by
  simp [primeSqrtSum_def, sub_div, Finset.sum_sub_distrib]

@[simp, grind =]
theorem primeSqrtSum_smul (a : ℝ) (c : ℕ → ℝ) (x : ℝ) :
    primeSqrtSum (a • c) x = a * primeSqrtSum c x := by
  simp [primeSqrtSum_def, mul_div_assoc, Finset.mul_sum]

/-- Below `2`, there are no primes at most `⌊x⌋₊`, so `primeSqrtSum c x = 0`. -/
theorem primeSqrtSum_of_lt_two (c : ℕ → ℝ) {x : ℝ} (hx : x < 2) : primeSqrtSum c x = 0 := by
  rw [primeSqrtSum_def]
  refine Finset.sum_eq_zero fun p hp ↦ ?_
  have hp2 : 2 ≤ p := Nat.two_le_of_mem_primesLE hp
  have hp_le : p ≤ ⌊x⌋₊ := Nat.le_of_mem_primesLE hp
  by_cases hx0 : 0 ≤ x
  · have hlt : ⌊x⌋₊ < 2 := (Nat.floor_lt hx0).mpr (by exact_mod_cast hx); omega
  · rw [Nat.floor_of_nonpos (le_of_not_ge hx0)] at hp_le; omega

/-- Two sequences agreeing on all primes have the same `primeSqrtSum`. -/
theorem primeSqrtSum_congr {c₁ c₂ : ℕ → ℝ} (h : ∀ p, p.Prime → c₁ p = c₂ p) (x : ℝ) :
    primeSqrtSum c₁ x = primeSqrtSum c₂ x :=
  Finset.sum_congr rfl fun p hp ↦ by rw [h p (Nat.prime_of_mem_primesLE hp)]

@[simp, grind =]
theorem primeSqrtSum_floor (c : ℕ → ℝ) (x : ℝ) :
    primeSqrtSum c (⌊x⌋₊ : ℝ) = primeSqrtSum c x := by
  rw [primeSqrtSum_def, primeSqrtSum_def, Nat.floor_natCast]

end PrimeSqrtSum

/-! ### Sign Equidistribution over Primes -/

section SignEquidistributed

/-- A real-valued sequence `c` is **sign-equidistributed over the primes** if the ratio
`#{p ≤ ⌊x⌋₊ : c p > 0} / #{p ≤ ⌊x⌋₊ : c p < 0}` converges to `1` as `x → ∞`. -/
def SignEquidistributed (c : ℕ → ℝ) : Prop :=
  Tendsto
    (fun x : ℝ ↦
      (((Nat.primesLE ⌊x⌋₊).filter (fun p ↦ 0 < c p)).card : ℝ) /
        (((Nat.primesLE ⌊x⌋₊).filter (fun p ↦ c p < 0)).card : ℝ))
    atTop (𝓝 1)

/-- Defining equivalence for `EulerProduct.ChebyshevBias.SignEquidistributed`. -/
lemma signEquidistributed_iff (c : ℕ → ℝ) :
    SignEquidistributed c ↔
      Tendsto
        (fun x : ℝ ↦
          (((Nat.primesLE ⌊x⌋₊).filter (fun p ↦ 0 < c p)).card : ℝ) /
            (((Nat.primesLE ⌊x⌋₊).filter (fun p ↦ c p < 0)).card : ℝ))
        atTop (𝓝 1) := Iff.rfl

/-- Two sequences with identical signs on all primes share `SignEquidistributed`. -/
theorem signEquidistributed_congr_sign {c₁ c₂ : ℕ → ℝ}
    (hpos : ∀ p, p.Prime → (0 < c₁ p ↔ 0 < c₂ p))
    (hneg : ∀ p, p.Prime → (c₁ p < 0 ↔ c₂ p < 0)) :
    SignEquidistributed c₁ ↔ SignEquidistributed c₂ := by
  have heq :
      (fun x : ℝ ↦
        (((Nat.primesLE ⌊x⌋₊).filter (fun p ↦ 0 < c₁ p)).card : ℝ) /
          (((Nat.primesLE ⌊x⌋₊).filter (fun p ↦ c₁ p < 0)).card : ℝ)) =
      (fun x : ℝ ↦
        (((Nat.primesLE ⌊x⌋₊).filter (fun p ↦ 0 < c₂ p)).card : ℝ) /
          (((Nat.primesLE ⌊x⌋₊).filter (fun p ↦ c₂ p < 0)).card : ℝ)) := by
    funext x
    have h1 : (Nat.primesLE ⌊x⌋₊).filter (fun p ↦ 0 < c₁ p) =
        (Nat.primesLE ⌊x⌋₊).filter (fun p ↦ 0 < c₂ p) :=
      Finset.filter_congr fun p hp ↦ hpos p (Nat.prime_of_mem_primesLE hp)
    have h2 : (Nat.primesLE ⌊x⌋₊).filter (fun p ↦ c₁ p < 0) =
        (Nat.primesLE ⌊x⌋₊).filter (fun p ↦ c₂ p < 0) :=
      Finset.filter_congr fun p hp ↦ hneg p (Nat.prime_of_mem_primesLE hp)
    rw [h1, h2]
  rw [signEquidistributed_iff, signEquidistributed_iff, heq]

/-- Two sequences agreeing on all primes share `SignEquidistributed`. -/
theorem signEquidistributed_congr {c₁ c₂ : ℕ → ℝ} (h : ∀ p, p.Prime → c₁ p = c₂ p) :
    SignEquidistributed c₁ ↔ SignEquidistributed c₂ :=
  signEquidistributed_congr_sign (fun p hp ↦ by rw [h p hp]) (fun p hp ↦ by rw [h p hp])

@[simp, grind =]
theorem signEquidistributed_neg (c : ℕ → ℝ) :
    SignEquidistributed (-c) ↔ SignEquidistributed c := by
  have hinv (f : ℕ → ℝ) :
      (fun x : ℝ ↦
        (((Nat.primesLE ⌊x⌋₊).filter (fun p ↦ 0 < (-f) p)).card : ℝ) /
          (((Nat.primesLE ⌊x⌋₊).filter (fun p ↦ (-f) p < 0)).card : ℝ)) =
      (fun x : ℝ ↦
        ((((Nat.primesLE ⌊x⌋₊).filter (fun p ↦ 0 < f p)).card : ℝ) /
          (((Nat.primesLE ⌊x⌋₊).filter (fun p ↦ f p < 0)).card : ℝ))⁻¹) := by
    funext x
    rw [inv_div]
    have h1 : (Nat.primesLE ⌊x⌋₊).filter (fun p ↦ 0 < (-f) p) =
        (Nat.primesLE ⌊x⌋₊).filter (fun p ↦ f p < 0) :=
      Finset.filter_congr fun p _ ↦ neg_pos
    have h2 : (Nat.primesLE ⌊x⌋₊).filter (fun p ↦ (-f) p < 0) =
        (Nat.primesLE ⌊x⌋₊).filter (fun p ↦ 0 < f p) :=
      Finset.filter_congr fun p _ ↦ neg_lt_zero
    rw [h1, h2]
  constructor
  · intro h
    rw [signEquidistributed_iff, hinv] at h
    have h' := h.inv₀ one_ne_zero
    rw [inv_one] at h'
    exact h'.congr fun _ ↦ inv_inv _
  · intro h
    rw [signEquidistributed_iff, hinv]
    simpa only [inv_one] using h.inv₀ one_ne_zero

/-- Multiplying a sequence by a nonzero real constant preserves `SignEquidistributed`. -/
theorem signEquidistributed_const_mul {a : ℝ} (ha : a ≠ 0) (c : ℕ → ℝ) :
    SignEquidistributed (a • c) ↔ SignEquidistributed c := by
  rcases ha.lt_or_gt with hlt | hgt
  · rw [← signEquidistributed_neg c]
    exact signEquidistributed_congr_sign
      (fun p _ ↦ by
        change 0 < a * c p ↔ 0 < (-c) p
        rw [Pi.neg_apply, neg_pos, mul_pos_iff]
        exact ⟨fun h ↦ h.elim (fun h1 ↦ absurd h1.1 hlt.not_gt) (fun h2 ↦ h2.2),
          fun h ↦ Or.inr ⟨hlt, h⟩⟩)
      (fun p _ ↦ by
        change a * c p < 0 ↔ (-c) p < 0
        rw [Pi.neg_apply, neg_lt_zero, mul_neg_iff]
        exact ⟨fun h ↦ h.elim (fun h1 ↦ absurd h1.1 hlt.not_gt) (fun h2 ↦ h2.2),
          fun h ↦ Or.inr ⟨hlt, h⟩⟩)
  · exact signEquidistributed_congr_sign
      (fun p _ ↦ by
        change 0 < a * c p ↔ 0 < c p
        exact mul_pos_iff_of_pos_left hgt)
      (fun p _ ↦ by
        change a * c p < 0 ↔ c p < 0
        rw [mul_neg_iff]
        exact ⟨fun h ↦ h.elim (fun h1 ↦ h1.2) (fun h2 ↦ absurd h2.1 hgt.not_gt),
          fun h ↦ Or.inl ⟨hgt, h⟩⟩)

/-- If the positive and negative prime sets of `c` both have the same positive natural prime
density `δ > 0`, then `c` is sign-equidistributed. -/
theorem signEquidistributed_of_prime_densities {c : ℕ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hpos : Tendsto
      (fun x : ℝ ↦ (((Nat.primesLE ⌊x⌋₊).filter (fun p ↦ 0 < c p)).card : ℝ) /
        ((Nat.primeCounting ⌊x⌋₊ : ℕ) : ℝ))
      atTop (𝓝 δ))
    (hneg : Tendsto
      (fun x : ℝ ↦ (((Nat.primesLE ⌊x⌋₊).filter (fun p ↦ c p < 0)).card : ℝ) /
        ((Nat.primeCounting ⌊x⌋₊ : ℕ) : ℝ))
      atTop (𝓝 δ)) :
    SignEquidistributed c := by
  have hdiv : Tendsto
      (fun x : ℝ ↦
        ((((Nat.primesLE ⌊x⌋₊).filter (fun p ↦ 0 < c p)).card : ℝ) /
          ((Nat.primeCounting ⌊x⌋₊ : ℕ) : ℝ)) /
        ((((Nat.primesLE ⌊x⌋₊).filter (fun p ↦ c p < 0)).card : ℝ) /
          ((Nat.primeCounting ⌊x⌋₊ : ℕ) : ℝ)))
      atTop (𝓝 1) := by
    have h' := hpos.div hneg hδ.ne'
    rw [div_self hδ.ne'] at h'
    exact h'
  refine hdiv.congr' ?_
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
  have hpi : ((Nat.primeCounting ⌊x⌋₊ : ℕ) : ℝ) ≠ 0 := by
    have h2 : 2 ≤ ⌊x⌋₊ := Nat.le_floor hx
    have hpos_pi : 0 < Nat.primeCounting ⌊x⌋₊ :=
      lt_of_lt_of_le (by decide : 0 < Nat.primeCounting 2) (Nat.monotone_primeCounting h2)
    exact_mod_cast hpos_pi.ne'
  field_simp [hpi]

end SignEquidistributed

/-! ### Aoki–Koyama Chebyshev Bias Predicates -/

section ChebyshevBiasPredicates

/-- A real-valued sequence `c` has a **positive Chebyshev bias along `F`** (in the sense of
Aoki–Koyama) if `c` is sign-equidistributed over primes and there exists `C > 0` such that
`primeSqrtSum c x ~ C * log (log x)` along `F`. -/
def HasPositiveChebyshevBiasOn (c : ℕ → ℝ) (F : Filter ℝ) : Prop :=
  SignEquidistributed c ∧
    ∃ C : ℝ, 0 < C ∧
      Tendsto (fun x : ℝ ↦ primeSqrtSum c x / (C * Real.log (Real.log x))) F (𝓝 1)

/-- A real-valued sequence `c` has a **negative Chebyshev bias along `F`** if `-c` has a positive
Chebyshev bias along `F`. -/
def HasNegativeChebyshevBiasOn (c : ℕ → ℝ) (F : Filter ℝ) : Prop :=
  HasPositiveChebyshevBiasOn (-c) F

/-- A real-valued sequence `c` is **Chebyshev unbiased along `F`** if `c` is sign-equidistributed
over primes and `primeSqrtSum c =O[F] 1`. -/
def IsChebyshevUnbiasedOn (c : ℕ → ℝ) (F : Filter ℝ) : Prop :=
  SignEquidistributed c ∧ primeSqrtSum c =O[F] (fun _ : ℝ ↦ (1 : ℝ))

/-- Positive Chebyshev bias along `Filter.atTop`. -/
abbrev HasPositiveChebyshevBias (c : ℕ → ℝ) : Prop :=
  HasPositiveChebyshevBiasOn c atTop

/-- Negative Chebyshev bias along `Filter.atTop`. -/
abbrev HasNegativeChebyshevBias (c : ℕ → ℝ) : Prop :=
  HasNegativeChebyshevBiasOn c atTop

/-- Chebyshev unbiasedness along `Filter.atTop`. -/
abbrev IsChebyshevUnbiased (c : ℕ → ℝ) : Prop :=
  IsChebyshevUnbiasedOn c atTop

/-- Defining equivalence for `EulerProduct.ChebyshevBias.HasPositiveChebyshevBiasOn`. -/
lemma hasPositiveChebyshevBiasOn_iff (c : ℕ → ℝ) (F : Filter ℝ) :
    HasPositiveChebyshevBiasOn c F ↔
      SignEquidistributed c ∧
        ∃ C : ℝ, 0 < C ∧
          Tendsto (fun x : ℝ ↦ primeSqrtSum c x / (C * Real.log (Real.log x))) F (𝓝 1) :=
  Iff.rfl

/-- Defining equivalence for `EulerProduct.ChebyshevBias.HasNegativeChebyshevBiasOn`. -/
lemma hasNegativeChebyshevBiasOn_def (c : ℕ → ℝ) (F : Filter ℝ) :
    HasNegativeChebyshevBiasOn c F ↔ HasPositiveChebyshevBiasOn (-c) F :=
  Iff.rfl

/-- Characterization of `HasNegativeChebyshevBiasOn` in terms of a strictly negative bias constant
`C < 0`. -/
theorem hasNegativeChebyshevBiasOn_iff (c : ℕ → ℝ) (F : Filter ℝ) :
    HasNegativeChebyshevBiasOn c F ↔
      SignEquidistributed c ∧
        ∃ C : ℝ, C < 0 ∧
          Tendsto (fun x : ℝ ↦ primeSqrtSum c x / (C * Real.log (Real.log x))) F (𝓝 1) := by
  rw [hasNegativeChebyshevBiasOn_def, hasPositiveChebyshevBiasOn_iff, signEquidistributed_neg]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · rintro ⟨C, hC, ht⟩
    refine ⟨-C, neg_lt_zero.mpr hC, ht.congr fun x ↦ ?_⟩
    rw [primeSqrtSum_neg, neg_mul, neg_div, div_neg]
  · rintro ⟨C, hC, ht⟩
    refine ⟨-C, neg_pos.mpr hC, ht.congr fun x ↦ ?_⟩
    rw [primeSqrtSum_neg, neg_mul, neg_div, div_neg, neg_neg]

/-- Defining equivalence for `EulerProduct.ChebyshevBias.IsChebyshevUnbiasedOn`. -/
lemma isChebyshevUnbiasedOn_iff (c : ℕ → ℝ) (F : Filter ℝ) :
    IsChebyshevUnbiasedOn c F ↔
      SignEquidistributed c ∧ primeSqrtSum c =O[F] (fun _ : ℝ ↦ (1 : ℝ)) :=
  Iff.rfl

@[simp, grind =]
theorem hasPositiveChebyshevBiasOn_neg (c : ℕ → ℝ) (F : Filter ℝ) :
    HasPositiveChebyshevBiasOn (-c) F ↔ HasNegativeChebyshevBiasOn c F :=
  Iff.rfl

@[simp, grind =]
theorem hasNegativeChebyshevBiasOn_neg (c : ℕ → ℝ) (F : Filter ℝ) :
    HasNegativeChebyshevBiasOn (-c) F ↔ HasPositiveChebyshevBiasOn c F := by
  rw [hasNegativeChebyshevBiasOn_def, neg_neg]

@[simp, grind =]
theorem isChebyshevUnbiasedOn_neg (c : ℕ → ℝ) (F : Filter ℝ) :
    IsChebyshevUnbiasedOn (-c) F ↔ IsChebyshevUnbiasedOn c F := by
  rw [isChebyshevUnbiasedOn_iff, isChebyshevUnbiasedOn_iff, signEquidistributed_neg]
  refine and_congr_right fun _ ↦ ?_
  have hneg : primeSqrtSum (-c) = fun x ↦ -primeSqrtSum c x := by
    funext x; exact primeSqrtSum_neg c x
  rw [hneg, Asymptotics.isBigO_neg_left]

/-- Positive Chebyshev bias depends only on the values of `c` at primes. -/
theorem hasPositiveChebyshevBiasOn_congr {c₁ c₂ : ℕ → ℝ} (h : ∀ p, p.Prime → c₁ p = c₂ p)
    (F : Filter ℝ) :
    HasPositiveChebyshevBiasOn c₁ F ↔ HasPositiveChebyshevBiasOn c₂ F := by
  rw [hasPositiveChebyshevBiasOn_iff, hasPositiveChebyshevBiasOn_iff,
    signEquidistributed_congr h]
  have hsum : primeSqrtSum c₁ = primeSqrtSum c₂ := funext fun x ↦ primeSqrtSum_congr h x
  rw [hsum]

/-- Negative Chebyshev bias depends only on the values of `c` at primes. -/
theorem hasNegativeChebyshevBiasOn_congr {c₁ c₂ : ℕ → ℝ} (h : ∀ p, p.Prime → c₁ p = c₂ p)
    (F : Filter ℝ) :
    HasNegativeChebyshevBiasOn c₁ F ↔ HasNegativeChebyshevBiasOn c₂ F :=
  hasPositiveChebyshevBiasOn_congr (fun p hp ↦ congrArg Neg.neg (h p hp)) F

/-- Chebyshev unbiasedness depends only on the values of `c` at primes. -/
theorem isChebyshevUnbiasedOn_congr {c₁ c₂ : ℕ → ℝ} (h : ∀ p, p.Prime → c₁ p = c₂ p)
    (F : Filter ℝ) :
    IsChebyshevUnbiasedOn c₁ F ↔ IsChebyshevUnbiasedOn c₂ F := by
  rw [isChebyshevUnbiasedOn_iff, isChebyshevUnbiasedOn_iff, signEquidistributed_congr h]
  have hsum : primeSqrtSum c₁ = primeSqrtSum c₂ := funext fun x ↦ primeSqrtSum_congr h x
  rw [hsum]

/-- Positive Chebyshev bias passes to finer filters. -/
theorem HasPositiveChebyshevBiasOn.mono {c : ℕ → ℝ} {F F' : Filter ℝ} (hF : F' ≤ F)
    (h : HasPositiveChebyshevBiasOn c F) : HasPositiveChebyshevBiasOn c F' :=
  ⟨h.1, let ⟨C, hC, ht⟩ := h.2; ⟨C, hC, ht.mono_left hF⟩⟩

/-- Negative Chebyshev bias passes to finer filters. -/
theorem HasNegativeChebyshevBiasOn.mono {c : ℕ → ℝ} {F F' : Filter ℝ} (hF : F' ≤ F)
    (h : HasNegativeChebyshevBiasOn c F) : HasNegativeChebyshevBiasOn c F' :=
  HasPositiveChebyshevBiasOn.mono hF h

/-- Chebyshev unbiasedness passes to finer filters. -/
theorem IsChebyshevUnbiasedOn.mono {c : ℕ → ℝ} {F F' : Filter ℝ} (hF : F' ≤ F)
    (h : IsChebyshevUnbiasedOn c F) : IsChebyshevUnbiasedOn c F' :=
  ⟨h.1, h.2.mono hF⟩

/-- On any nontrivial filter, positive and negative Chebyshev bias are mutually exclusive. -/
theorem HasPositiveChebyshevBiasOn.not_hasNegativeChebyshevBiasOn {c : ℕ → ℝ} {F : Filter ℝ}
    [F.NeBot] (hpos : HasPositiveChebyshevBiasOn c F) : ¬ HasNegativeChebyshevBiasOn c F := by
  intro hneg
  obtain ⟨_, C₁, hC₁, ht₁⟩ := hpos
  obtain ⟨_, C₂, hC₂, ht₂⟩ := (hasNegativeChebyshevBiasOn_iff c F).mp hneg
  have hratio : Tendsto (fun x : ℝ ↦ primeSqrtSum c x / (C₁ * Real.log (Real.log x)))
      F (𝓝 (C₂ / C₁)) := by
    have hmul : Tendsto
        (fun x : ℝ ↦ (C₂ / C₁) * (primeSqrtSum c x / (C₂ * Real.log (Real.log x))))
        F (𝓝 (C₂ / C₁)) := by
      simpa only [mul_one] using ht₂.const_mul (C₂ / C₁)
    refine hmul.congr fun x ↦ ?_
    have hC₁ne : C₁ ≠ 0 := hC₁.ne'
    have hC₂ne : C₂ ≠ 0 := hC₂.ne
    by_cases hlog : Real.log (Real.log x) = 0
    · simp [hlog]
    · field_simp [hC₁ne, hC₂ne, hlog]
  have heq : (1 : ℝ) = C₂ / C₁ := tendsto_nhds_unique ht₁ hratio
  have hlt : C₂ / C₁ < 0 := div_neg_of_neg_of_pos hC₂ hC₁
  linarith

private lemma tendsto_log_log_atTop :
    Tendsto (fun x : ℝ ↦ Real.log (Real.log x)) atTop atTop :=
  Real.tendsto_log_atTop.comp Real.tendsto_log_atTop

/-- Along a nontrivial filter `F ≤ atTop`, positive Chebyshev bias excludes unbiasedness. -/
theorem HasPositiveChebyshevBiasOn.not_isChebyshevUnbiasedOn {c : ℕ → ℝ} {F : Filter ℝ}
    [F.NeBot] (hF : F ≤ atTop) (hpos : HasPositiveChebyshevBiasOn c F) :
    ¬ IsChebyshevUnbiasedOn c F := by
  intro hunb
  obtain ⟨_, C, hC, ht⟩ := hpos
  have hden : Tendsto (fun x : ℝ ↦ C * Real.log (Real.log x)) F atTop :=
    (tendsto_log_log_atTop.const_mul_atTop hC).mono_left hF
  have hinv : (fun x : ℝ ↦ (C * Real.log (Real.log x))⁻¹) =o[F] (fun _ : ℝ ↦ (1 : ℝ)) :=
    (Asymptotics.isLittleO_one_iff ℝ).mpr (tendsto_inv_atTop_zero.comp hden)
  have hzero : Tendsto (fun x : ℝ ↦ primeSqrtSum c x / (C * Real.log (Real.log x))) F (𝓝 0) := by
    have ho : (fun x : ℝ ↦ primeSqrtSum c x * (C * Real.log (Real.log x))⁻¹) =o[F]
        (fun _ : ℝ ↦ (1 : ℝ)) := by
      simpa only [mul_one] using hunb.2.mul_isLittleO hinv
    exact ((Asymptotics.isLittleO_one_iff ℝ).mp ho).congr fun x ↦ (div_eq_mul_inv _ _).symm
  exact one_ne_zero (tendsto_nhds_unique ht hzero)

/-- Along a nontrivial filter `F ≤ atTop`, negative Chebyshev bias excludes unbiasedness. -/
theorem HasNegativeChebyshevBiasOn.not_isChebyshevUnbiasedOn {c : ℕ → ℝ} {F : Filter ℝ}
    [F.NeBot] (hF : F ≤ atTop) (hneg : HasNegativeChebyshevBiasOn c F) :
    ¬ IsChebyshevUnbiasedOn c F := fun hunb ↦
  HasPositiveChebyshevBiasOn.not_isChebyshevUnbiasedOn hF hneg
    ((isChebyshevUnbiasedOn_neg c F).mpr hunb)

end ChebyshevBiasPredicates

/-! ### Asymptotic Inference Helpers -/

section InferenceHelpers

/-- If `c` is sign-equidistributed and `primeSqrtSum c x - C * log (log x) = O(1)` along a filter
`F ≤ atTop` with `C > 0`, then `c` has a positive Chebyshev bias along `F`. -/
theorem hasPositiveChebyshevBiasOn_of_sub_log_log_isBigO {c : ℕ → ℝ} {F : Filter ℝ} {C : ℝ}
    (hsign : SignEquidistributed c) (hF : F ≤ atTop) (hC : 0 < C)
    (hO : (fun x : ℝ ↦ primeSqrtSum c x - C * Real.log (Real.log x)) =O[F]
      (fun _ : ℝ ↦ (1 : ℝ))) :
    HasPositiveChebyshevBiasOn c F := by
  refine ⟨hsign, C, hC, ?_⟩
  have hden : Tendsto (fun x : ℝ ↦ C * Real.log (Real.log x)) F atTop :=
    (tendsto_log_log_atTop.const_mul_atTop hC).mono_left hF
  have hinv : (fun x : ℝ ↦ (C * Real.log (Real.log x))⁻¹) =o[F] (fun _ : ℝ ↦ (1 : ℝ)) :=
    (Asymptotics.isLittleO_one_iff ℝ).mpr (tendsto_inv_atTop_zero.comp hden)
  have hrem : Tendsto
      (fun x : ℝ ↦ (primeSqrtSum c x - C * Real.log (Real.log x)) / (C * Real.log (Real.log x)))
      F (𝓝 0) := by
    have ho : (fun x : ℝ ↦
        (primeSqrtSum c x - C * Real.log (Real.log x)) * (C * Real.log (Real.log x))⁻¹) =o[F]
        (fun _ : ℝ ↦ (1 : ℝ)) := by
      simpa only [mul_one] using hO.mul_isLittleO hinv
    exact ((Asymptotics.isLittleO_one_iff ℝ).mp ho).congr fun x ↦ (div_eq_mul_inv _ _).symm
  have h1 : Tendsto
      (fun x : ℝ ↦
        1 + (primeSqrtSum c x - C * Real.log (Real.log x)) / (C * Real.log (Real.log x)))
      F (𝓝 1) := by
    simpa only [add_zero] using hrem.const_add (1 : ℝ)
  refine h1.congr' ?_
  filter_upwards [hden.eventually_ne_atTop 0] with x hx
  have hCne : C ≠ 0 := hC.ne'
  have hlogne : Real.log (Real.log x) ≠ 0 := fun h0 ↦ hx (by simp [h0])
  field_simp [hCne, hlogne]
  ring

/-- If `c` is sign-equidistributed and `primeSqrtSum c x - C * log (log x) = O(1)` along a filter
`F ≤ atTop` with `C < 0`, then `c` has a negative Chebyshev bias along `F`. -/
theorem hasNegativeChebyshevBiasOn_of_sub_log_log_isBigO {c : ℕ → ℝ} {F : Filter ℝ} {C : ℝ}
    (hsign : SignEquidistributed c) (hF : F ≤ atTop) (hC : C < 0)
    (hO : (fun x : ℝ ↦ primeSqrtSum c x - C * Real.log (Real.log x)) =O[F]
      (fun _ : ℝ ↦ (1 : ℝ))) :
    HasNegativeChebyshevBiasOn c F := by
  refine hasPositiveChebyshevBiasOn_of_sub_log_log_isBigO
    ((signEquidistributed_neg c).mpr hsign) hF (neg_pos.mpr hC) ?_
  have heq : (fun x : ℝ ↦ primeSqrtSum (-c) x - (-C) * Real.log (Real.log x)) =
      fun x : ℝ ↦ -(primeSqrtSum c x - C * Real.log (Real.log x)) := by
    funext x
    rw [primeSqrtSum_neg]
    ring
  rw [heq, Asymptotics.isBigO_neg_left]
  exact hO

/-- If `c` is sign-equidistributed, `C > 0`, and
`primeSqrtSum c x - (C * log (log x) + c₀) → 0` along a filter `F ≤ atTop`, then `c` has a
positive Chebyshev bias along `F`. -/
theorem hasPositiveChebyshevBiasOn_of_tendsto_sub_log_log {c : ℕ → ℝ} {F : Filter ℝ} {C c₀ : ℝ}
    (hsign : SignEquidistributed c) (hF : F ≤ atTop) (hC : 0 < C)
    (htend : Tendsto
      (fun x : ℝ ↦ primeSqrtSum c x - (C * Real.log (Real.log x) + c₀)) F (𝓝 0)) :
    HasPositiveChebyshevBiasOn c F := by
  refine hasPositiveChebyshevBiasOn_of_sub_log_log_isBigO hsign hF hC ?_
  have ht : Tendsto (fun x : ℝ ↦ primeSqrtSum c x - C * Real.log (Real.log x)) F (𝓝 c₀) := by
    have hadd := htend.add_const c₀
    rw [zero_add] at hadd
    exact hadd.congr fun x ↦ by ring
  exact ht.isBigO_one ℝ

/-- If `c` is sign-equidistributed, `C < 0`, and
`primeSqrtSum c x - (C * log (log x) + c₀) → 0` along a filter `F ≤ atTop`, then `c` has a
negative Chebyshev bias along `F`. -/
theorem hasNegativeChebyshevBiasOn_of_tendsto_sub_log_log {c : ℕ → ℝ} {F : Filter ℝ} {C c₀ : ℝ}
    (hsign : SignEquidistributed c) (hF : F ≤ atTop) (hC : C < 0)
    (htend : Tendsto
      (fun x : ℝ ↦ primeSqrtSum c x - (C * Real.log (Real.log x) + c₀)) F (𝓝 0)) :
    HasNegativeChebyshevBiasOn c F := by
  refine hasPositiveChebyshevBiasOn_of_tendsto_sub_log_log
    ((signEquidistributed_neg c).mpr hsign) hF (neg_pos.mpr hC) (c₀ := -c₀) ?_
  have hneg : Tendsto
      (fun x : ℝ ↦ -(primeSqrtSum c x - (C * Real.log (Real.log x) + c₀))) F (𝓝 0) := by
    simpa only [neg_zero] using htend.neg
  exact hneg.congr fun x ↦ by rw [primeSqrtSum_neg]; ring

/-- If `c` is sign-equidistributed and `primeSqrtSum c` converges to a finite limit along `F`,
then `c` is Chebyshev unbiased along `F`. -/
theorem isChebyshevUnbiasedOn_of_tendsto {c : ℕ → ℝ} {F : Filter ℝ} {c₀ : ℝ}
    (hsign : SignEquidistributed c) (htend : Tendsto (primeSqrtSum c) F (𝓝 c₀)) :
    IsChebyshevUnbiasedOn c F :=
  ⟨hsign, htend.isBigO_one ℝ⟩

end InferenceHelpers

/-! ### Weighted Prime Counting Function and the Mod 4 Character Identity -/

section WeightedPrimeCounting

/-- The weighted prime-counting function in an arithmetic progression:
`π_s(x; q, a) = ∑_{p ≤ ⌊x⌋₊, p ≡ a [MOD q]} p^(-s)`. -/
noncomputable def piWeighted (s : ℝ) (q a : ℕ) (x : ℝ) : ℝ :=
  ∑ p ∈ (Nat.primesLE ⌊x⌋₊).filter (fun p ↦ p ≡ a [MOD q]), (p : ℝ) ^ (-s)

/-- Defining equation for `EulerProduct.ChebyshevBias.piWeighted`. -/
lemma piWeighted_def (s : ℝ) (q a : ℕ) (x : ℝ) :
    piWeighted s q a x =
      ∑ p ∈ (Nat.primesLE ⌊x⌋₊).filter (fun p ↦ p ≡ a [MOD q]), (p : ℝ) ^ (-s) := rfl

/-- Below `2`, there are no primes at most `⌊x⌋₊`, so `piWeighted s q a x = 0`. -/
theorem piWeighted_of_lt_two (s : ℝ) (q a : ℕ) {x : ℝ} (hx : x < 2) :
    piWeighted s q a x = 0 := by
  rw [piWeighted_def]
  refine Finset.sum_eq_zero fun p hp ↦ ?_
  have hp' : p ∈ Nat.primesLE ⌊x⌋₊ := (Finset.mem_filter.mp hp).1
  have hp2 : 2 ≤ p := Nat.two_le_of_mem_primesLE hp'
  have hp_le : p ≤ ⌊x⌋₊ := Nat.le_of_mem_primesLE hp'
  by_cases hx0 : 0 ≤ x
  · have hlt : ⌊x⌋₊ < 2 := (Nat.floor_lt hx0).mpr (by exact_mod_cast hx); omega
  · rw [Nat.floor_of_nonpos (le_of_not_ge hx0)] at hp_le; omega

/-- The weighted prime-counting function `piWeighted s q a x` is nonnegative everywhere. -/
theorem piWeighted_nonneg (s : ℝ) (q a : ℕ) (x : ℝ) : 0 ≤ piWeighted s q a x := by
  rw [piWeighted_def]
  exact Finset.sum_nonneg fun p _ ↦ Real.rpow_nonneg (Nat.cast_nonneg p) (-s)

/-- At weight `s = 0`, `piWeighted 0 q a x` counts primes `p ≤ ⌊x⌋₊` congruent to `a` modulo `q`. -/
theorem piWeighted_zero (q a : ℕ) (x : ℝ) :
    piWeighted 0 q a x = (((Nat.primesLE ⌊x⌋₊).filter (fun p ↦ p ≡ a [MOD q])).card : ℝ) := by
  rw [piWeighted_def]
  simp only [neg_zero, Real.rpow_zero, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- At weight `s = 1 / 2`, `piWeighted (1 / 2) q a x` sums `1 / √p` over primes `p ≤ ⌊x⌋₊`
congruent to `a` modulo `q`. -/
theorem piWeighted_half (q a : ℕ) (x : ℝ) :
    piWeighted (1 / 2) q a x =
      ∑ p ∈ (Nat.primesLE ⌊x⌋₊).filter (fun p ↦ p ≡ a [MOD q]), 1 / Real.sqrt (p : ℝ) := by
  rw [piWeighted_def]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Real.rpow_neg (Nat.cast_nonneg p), ← Real.sqrt_eq_rpow, one_div]

/-- For the nontrivial quadratic character `ZMod.χ₄` modulo `4`,
`primeSqrtSum (fun p ↦ (ZMod.χ₄ p : ℝ)) x = piWeighted (1 / 2) 4 1 x - piWeighted (1 / 2) 4 3 x`.
-/
theorem primeSqrtSum_chi4_eq_piWeighted_sub (x : ℝ) :
    primeSqrtSum (fun p ↦ (ZMod.χ₄ p : ℝ)) x =
      piWeighted (1 / 2) 4 1 x - piWeighted (1 / 2) 4 3 x := by
  rw [primeSqrtSum_def, piWeighted_half, piWeighted_half, Finset.sum_filter, Finset.sum_filter,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [ZMod.χ₄_nat_eq_if_mod_four]
  simp only [Nat.ModEq]
  have hlt : p % 4 < 4 := Nat.mod_lt p (by decide)
  have hmod : p % 4 = 0 ∨ p % 4 = 1 ∨ p % 4 = 2 ∨ p % 4 = 3 := by omega
  rcases hmod with h | h | h | h
  · have h2 : p % 2 = 0 := by omega
    simp [h, h2]
  · have h2 : p % 2 = 1 := by omega
    simp [h, h2]
  · have h2 : p % 2 = 0 := by omega
    simp [h, h2]
  · have h2 : p % 2 = 1 := by omega
    simp [h, h2, neg_div]

end WeightedPrimeCounting

/-! ### Domain-Authentic Positive and Negative Witnesses -/

section Witnesses

/-- Negative witness: the constant sequence `1` is not sign-equidistributed over primes. -/
theorem not_signEquidistributed_const_one : ¬ SignEquidistributed (fun _ ↦ (1 : ℝ)) := by
  intro h
  have hzero : Tendsto
      (fun x : ℝ ↦
        (((Nat.primesLE ⌊x⌋₊).filter (fun _ ↦ (0 : ℝ) < 1)).card : ℝ) /
          (((Nat.primesLE ⌊x⌋₊).filter (fun _ ↦ (1 : ℝ) < 0)).card : ℝ))
      atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr fun x ↦ ?_
    have hempty : (Nat.primesLE ⌊x⌋₊).filter (fun _ ↦ (1 : ℝ) < 0) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun _ _ ↦ by norm_num
    rw [hempty, Finset.card_empty, Nat.cast_zero, div_zero]
  exact zero_ne_one (tendsto_nhds_unique hzero h)

/-- Negative witness: the constant sequence `1` does not have a positive Chebyshev bias. -/
theorem not_hasPositiveChebyshevBias_const_one : ¬ HasPositiveChebyshevBias (fun _ ↦ (1 : ℝ)) :=
  fun h ↦ not_signEquidistributed_const_one h.1

/-- Negative witness: the constant sequence `1` does not have a negative Chebyshev bias. -/
theorem not_hasNegativeChebyshevBias_const_one : ¬ HasNegativeChebyshevBias (fun _ ↦ (1 : ℝ)) :=
  fun h ↦ not_signEquidistributed_const_one ((signEquidistributed_neg _).mp h.1)

/-- Negative witness: the constant sequence `1` is not Chebyshev unbiased. -/
theorem not_isChebyshevUnbiased_const_one : ¬ IsChebyshevUnbiased (fun _ ↦ (1 : ℝ)) :=
  fun h ↦ not_signEquidistributed_const_one h.1

private lemma card_filter_even_range (n : ℕ) :
    ((Finset.range n).filter Even).card = (n + 1) / 2 := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.range_add_one, Finset.filter_insert]
    split_ifs with hm
    · rw [Finset.card_insert_of_notMem (by simp), ih]
      rcases hm with ⟨k, rfl⟩
      omega
    · rw [ih]
      rw [Nat.not_even_iff_odd] at hm
      rcases hm with ⟨k, rfl⟩
      omega

private lemma card_filter_odd_range (n : ℕ) :
    ((Finset.range n).filter Odd).card = n / 2 := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.range_add_one, Finset.filter_insert]
    split_ifs with hm
    · rw [Finset.card_insert_of_notMem (by simp), ih]
      rcases hm with ⟨k, rfl⟩
      omega
    · rw [ih]
      rw [Nat.not_odd_iff_even] at hm
      rcases hm with ⟨k, rfl⟩
      omega

private lemma neg_one_pow_pos_iff (k : ℕ) : (0 : ℝ) < (-1 : ℝ) ^ k ↔ Even k := by
  rcases Nat.even_or_odd k with hk | hk
  · simp [hk, hk.neg_one_pow]
  · simp [hk.neg_one_pow, Nat.not_even_iff_odd.mpr hk]

private lemma neg_one_pow_neg_iff (k : ℕ) : (-1 : ℝ) ^ k < 0 ↔ Odd k := by
  rcases Nat.even_or_odd k with hk | hk
  · simp [hk.neg_one_pow, Nat.not_odd_iff_even.mpr hk]
  · simp [hk, hk.neg_one_pow]

private lemma card_primesLE_filter_neg_one_pow_pos (n : ℕ) :
    ((Nat.primesLE n).filter (fun p ↦ (0 : ℝ) < (-1 : ℝ) ^ Nat.count Nat.Prime p)).card =
      (Nat.primeCounting n + 1) / 2 := by
  have hinj : Function.Injective (Nat.nth Nat.Prime) :=
    Nat.nth_injective Nat.infinite_setOfPred_prime
  have hfilt : (Nat.primesLE n).filter (fun p ↦ (0 : ℝ) < (-1 : ℝ) ^ Nat.count Nat.Prime p) =
      ((Finset.range (Nat.primeCounting n)).filter Even).image (Nat.nth Nat.Prime) := by
    rw [Nat.primesLE_eq_image_nth, Finset.filter_image]
    congr 1
    refine Finset.filter_congr fun k _ ↦ ?_
    rw [Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime k, neg_one_pow_pos_iff]
  rw [hfilt, Finset.card_image_of_injective _ hinj, card_filter_even_range]

private lemma card_primesLE_filter_neg_one_pow_neg (n : ℕ) :
    ((Nat.primesLE n).filter (fun p ↦ (-1 : ℝ) ^ Nat.count Nat.Prime p < 0)).card =
      Nat.primeCounting n / 2 := by
  have hinj : Function.Injective (Nat.nth Nat.Prime) :=
    Nat.nth_injective Nat.infinite_setOfPred_prime
  have hfilt : (Nat.primesLE n).filter (fun p ↦ (-1 : ℝ) ^ Nat.count Nat.Prime p < 0) =
      ((Finset.range (Nat.primeCounting n)).filter Odd).image (Nat.nth Nat.Prime) := by
    rw [Nat.primesLE_eq_image_nth, Finset.filter_image]
    congr 1
    refine Finset.filter_congr fun k _ ↦ ?_
    rw [Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime k, neg_one_pow_neg_iff]
  rw [hfilt, Finset.card_image_of_injective _ hinj, card_filter_odd_range]

private lemma tendsto_half_ratio_atTop :
    Tendsto (fun m : ℕ ↦ (((m + 1) / 2 : ℕ) : ℝ) / ((m / 2 : ℕ) : ℝ)) atTop (𝓝 1) := by
  have hupper : Tendsto (fun m : ℕ ↦ 1 + 1 / ((m / 2 : ℕ) : ℝ)) atTop (𝓝 1) := by
    have hdiv : Tendsto (fun m : ℕ ↦ m / 2) atTop atTop :=
      tendsto_atTop_atTop.mpr fun b ↦ ⟨2 * b, fun m hm ↦ by omega⟩
    have hinv : Tendsto (fun m : ℕ ↦ 1 / ((m / 2 : ℕ) : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hdiv)
    simpa only [add_zero] using hinv.const_add (1 : ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with m hm
    have hpos : (0 : ℝ) < ((m / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m / 2)
    rw [le_div_iff₀ hpos, one_mul]
    exact_mod_cast (by omega : m / 2 ≤ (m + 1) / 2)
  · filter_upwards [eventually_ge_atTop 2] with m hm
    have hpos : (0 : ℝ) < ((m / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m / 2)
    have hle : (((m + 1) / 2 : ℕ) : ℝ) ≤ ((m / 2 : ℕ) : ℝ) + 1 := by
      exact_mod_cast (by omega : (m + 1) / 2 ≤ m / 2 + 1)
    rw [div_le_iff₀ hpos]
    have hmul : (1 + 1 / ((m / 2 : ℕ) : ℝ)) * ((m / 2 : ℕ) : ℝ) = ((m / 2 : ℕ) : ℝ) + 1 := by
      field_simp [hpos.ne']
    linarith

/-- Positive witness: the prime-alternating sign sequence `p ↦ (-1) ^ (Nat.count Nat.Prime p)`
is sign-equidistributed over the primes. -/
theorem signEquidistributed_neg_one_pow_primeCount :
    SignEquidistributed (fun p : ℕ ↦ (-1 : ℝ) ^ Nat.count Nat.Prime p) := by
  rw [signEquidistributed_iff]
  have hcomp : Tendsto (fun x : ℝ ↦ Nat.primeCounting ⌊x⌋₊) atTop atTop :=
    Nat.tendsto_primeCounting.comp tendsto_nat_floor_atTop
  refine (tendsto_half_ratio_atTop.comp hcomp).congr fun x ↦ ?_
  simp only [Function.comp_apply, card_primesLE_filter_neg_one_pow_pos,
    card_primesLE_filter_neg_one_pow_neg]

private lemma alternating_sum_bounds {a : ℕ → ℝ} (ha_nonneg : ∀ k, 0 ≤ a k)
    (ha_anti : Antitone a) :
    ∀ m : ℕ,
      (0 ≤ ∑ k ∈ Finset.range (2 * m), (-1 : ℝ) ^ k * a k ∧
        ∑ k ∈ Finset.range (2 * m), (-1 : ℝ) ^ k * a k ≤ a 0) ∧
      (a (2 * m) ≤ ∑ k ∈ Finset.range (2 * m + 1), (-1 : ℝ) ^ k * a k ∧
        ∑ k ∈ Finset.range (2 * m + 1), (-1 : ℝ) ^ k * a k ≤ a 0) := by
  intro m
  induction m with
  | zero =>
    simp [ha_nonneg 0]
  | succ m ih =>
    rcases ih with ⟨⟨_, _⟩, ⟨hodd_lo, hodd_hi⟩⟩
    have h2m1_odd : Odd (2 * m + 1) := ⟨m, by omega⟩
    have h2m2_even : Even (2 * m + 2) := ⟨m + 1, by omega⟩
    have hstep1 :
        ∑ k ∈ Finset.range (2 * (m + 1)), (-1 : ℝ) ^ k * a k =
          (∑ k ∈ Finset.range (2 * m + 1), (-1 : ℝ) ^ k * a k) - a (2 * m + 1) := by
      rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, Finset.sum_range_succ,
        h2m1_odd.neg_one_pow]
      ring
    have hstep2 :
        ∑ k ∈ Finset.range (2 * (m + 1) + 1), (-1 : ℝ) ^ k * a k =
          (∑ k ∈ Finset.range (2 * (m + 1)), (-1 : ℝ) ^ k * a k) + a (2 * m + 2) := by
      rw [Finset.sum_range_succ, show 2 * (m + 1) = 2 * m + 2 by omega, h2m2_even.neg_one_pow,
        one_mul]
    have hanti1 : a (2 * m + 1) ≤ a (2 * m) := ha_anti (by omega)
    have hanti2 : a (2 * m + 2) ≤ a (2 * m + 1) := ha_anti (by omega)
    have heven_lo : 0 ≤ ∑ k ∈ Finset.range (2 * (m + 1)), (-1 : ℝ) ^ k * a k := by
      linarith [hstep1, hodd_lo, hanti1]
    have heven_hi : ∑ k ∈ Finset.range (2 * (m + 1)), (-1 : ℝ) ^ k * a k ≤ a 0 := by
      linarith [hstep1, hodd_hi, ha_nonneg (2 * m + 1)]
    refine ⟨⟨heven_lo, heven_hi⟩, ?_, ?_⟩
    · rw [show 2 * (m + 1) = 2 * m + 2 by omega] at *
      linarith [hstep2, heven_lo]
    · linarith [hstep1, hstep2, hodd_hi, hanti2]

private lemma abs_primeSqrtSum_neg_one_pow_primeCount_le_one (x : ℝ) :
    |primeSqrtSum (fun p : ℕ ↦ (-1 : ℝ) ^ Nat.count Nat.Prime p) x| ≤ 1 := by
  let a : ℕ → ℝ := fun k ↦ 1 / Real.sqrt (Nat.nth Nat.Prime k : ℝ)
  have ha_nonneg : ∀ k, 0 ≤ a k := fun k ↦ by positivity
  have ha_anti : Antitone a := fun i j hij ↦ by
    have hp_i : (0 : ℝ) < (Nat.nth Nat.Prime i : ℝ) :=
      Nat.cast_pos.mpr (Nat.prime_nth_prime i).pos
    have hle : (Nat.nth Nat.Prime i : ℝ) ≤ (Nat.nth Nat.Prime j : ℝ) :=
      Nat.cast_le.mpr ((Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone hij)
    exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr hp_i) (Real.sqrt_le_sqrt hle)
  have hsum :
      primeSqrtSum (fun p : ℕ ↦ (-1 : ℝ) ^ Nat.count Nat.Prime p) x =
        ∑ k ∈ Finset.range (Nat.primeCounting ⌊x⌋₊), (-1 : ℝ) ^ k * a k := by
    rw [primeSqrtSum_def, Nat.sum_primesLE_eq_sum_range_nth]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime k]
    simp only [a, mul_one_div]
  have ha0 : a 0 ≤ 1 := by
    have h2 : Nat.nth Nat.Prime 0 = 2 := Nat.nth_prime_zero_eq_two
    simp only [a, h2, Nat.cast_ofNat]
    have hsq : (1 : ℝ) ≤ Real.sqrt 2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
    exact (div_le_one (by positivity)).mpr hsq
  have hbounds :
      0 ≤ ∑ k ∈ Finset.range (Nat.primeCounting ⌊x⌋₊), (-1 : ℝ) ^ k * a k ∧
      ∑ k ∈ Finset.range (Nat.primeCounting ⌊x⌋₊), (-1 : ℝ) ^ k * a k ≤ a 0 := by
    rcases Nat.even_or_odd (Nat.primeCounting ⌊x⌋₊) with ⟨m, hm⟩ | ⟨m, hm⟩
    · rw [hm, ← two_mul]
      exact (alternating_sum_bounds ha_nonneg ha_anti m).1
    · rw [hm]
      have h := (alternating_sum_bounds ha_nonneg ha_anti m).2
      exact ⟨(ha_nonneg (2 * m)).trans h.1, h.2⟩
  rw [hsum, abs_of_nonneg hbounds.1]
  exact hbounds.2.trans ha0

/-- Positive witness: the prime-alternating sign sequence `p ↦ (-1) ^ (Nat.count Nat.Prime p)`
is Chebyshev unbiased. -/
theorem isChebyshevUnbiased_neg_one_pow_primeCount :
    IsChebyshevUnbiased (fun p : ℕ ↦ (-1 : ℝ) ^ Nat.count Nat.Prime p) := by
  refine ⟨signEquidistributed_neg_one_pow_primeCount, Asymptotics.IsBigO.of_bound 1 ?_⟩
  refine Eventually.of_forall fun x ↦ ?_
  simpa [Real.norm_eq_abs] using abs_primeSqrtSum_neg_one_pow_primeCount_le_one x

/-- Positive witness: the sequence `p ↦ (-1) ^ (Nat.count Nat.Prime p) + 1 / √p` has a positive
Chebyshev bias (with bias constant `C = 1`). -/
theorem hasPositiveChebyshevBias_alt_add_inv_sqrt :
    HasPositiveChebyshevBias
      (fun p : ℕ ↦ (-1 : ℝ) ^ Nat.count Nat.Prime p + 1 / Real.sqrt (p : ℝ)) := by
  let alt : ℕ → ℝ := fun p ↦ (-1 : ℝ) ^ Nat.count Nat.Prime p
  let invSqrt : ℕ → ℝ := fun p ↦ 1 / Real.sqrt (p : ℝ)
  let c : ℕ → ℝ := alt + invSqrt
  have hlt1 : ∀ p : ℕ, p.Prime → invSqrt p < 1 := fun p hp ↦ by
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    have hsq : (1 : ℝ) < Real.sqrt (p : ℝ) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by linarith)
    exact (div_lt_one (zero_lt_one.trans hsq)).mpr hsq
  have hsign : SignEquidistributed c := by
    refine (signEquidistributed_congr_sign (c₁ := alt) (c₂ := c) ?_ ?_).mp
      signEquidistributed_neg_one_pow_primeCount
    · intro p hp
      have h0 : 0 < invSqrt p := by
        have : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
        simp only [invSqrt]; positivity
      have h1 := hlt1 p hp
      rcases Nat.even_or_odd (Nat.count Nat.Prime p) with hk | hk
      · simp only [c, Pi.add_apply, alt, hk.neg_one_pow]; constructor <;> intro _ <;> linarith
      · simp only [c, Pi.add_apply, alt, hk.neg_one_pow]; constructor <;> intro h <;> linarith
    · intro p hp
      have h0 : 0 < invSqrt p := by
        have : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
        simp only [invSqrt]; positivity
      have h1 := hlt1 p hp
      rcases Nat.even_or_odd (Nat.count Nat.Prime p) with hk | hk
      · simp only [c, Pi.add_apply, alt, hk.neg_one_pow]; constructor <;> intro h <;> linarith
      · simp only [c, Pi.add_apply, alt, hk.neg_one_pow]; constructor <;> intro _ <;> linarith
  have hsum : ∀ x : ℝ, primeSqrtSum c x = primeSqrtSum alt x + mertensSecondSum x := fun x ↦ by
    rw [show c = alt + invSqrt from rfl, primeSqrtSum_add, primeSqrtSum_def, mertensSecondSum_eq]
    congr 1
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp only [invSqrt, div_div, Real.mul_self_sqrt (Nat.cast_nonneg p)]
  have hO_alt : primeSqrtSum alt =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)) :=
    isChebyshevUnbiased_neg_one_pow_primeCount.2
  have hO_mert : (fun x : ℝ ↦ mertensSecondSum x - Real.log (Real.log x)) =O[atTop]
      (fun _ : ℝ ↦ (1 : ℝ)) :=
    tendsto_mertensSecondSum_sub_log_log.isBigO_one ℝ
  have hO : (fun x : ℝ ↦ primeSqrtSum c x - 1 * Real.log (Real.log x)) =O[atTop]
      (fun _ : ℝ ↦ (1 : ℝ)) := by
    have heq : (fun x : ℝ ↦ primeSqrtSum c x - 1 * Real.log (Real.log x)) =
        fun x : ℝ ↦ primeSqrtSum alt x + (mertensSecondSum x - Real.log (Real.log x)) := by
      funext x; rw [hsum x]; ring
    rw [heq]
    exact hO_alt.add hO_mert
  exact hasPositiveChebyshevBiasOn_of_sub_log_log_isBigO hsign le_rfl one_pos hO

/-- Positive witness for negative bias: the negated sequence
`p ↦ -((-1) ^ (Nat.count Nat.Prime p) + 1 / √p)` has a negative Chebyshev bias. -/
theorem hasNegativeChebyshevBias_neg_alt_sub_inv_sqrt :
    HasNegativeChebyshevBias
      (fun p : ℕ ↦ -((-1 : ℝ) ^ Nat.count Nat.Prime p + 1 / Real.sqrt (p : ℝ))) :=
  (hasNegativeChebyshevBiasOn_neg _ atTop).mpr hasPositiveChebyshevBias_alt_add_inv_sqrt

end Witnesses

end EulerProduct.ChebyshevBias
