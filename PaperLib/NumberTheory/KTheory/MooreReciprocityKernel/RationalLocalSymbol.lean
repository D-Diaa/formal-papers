module

public import PaperLib.AlgebraicTopology.HigherKTheoryChromatic.MilnorKTheory
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
public import TauCeti.NumberTheory.LocalField.QuadraticForm.PadicTwo

import TauCeti.NumberTheory.LocalField.QuadraticForm.Bimultiplicativity
import TauCeti.NumberTheory.LocalField.QuadraticForm.OddResidue.Padic
import TauCeti.NumberTheory.Padics.Basic
import TauCeti.NumberTheory.Padics.PadicIntegers

/-!
# Rational Local Quadratic Hilbert Symbols and Induced $K_2(\mathbb{Q})$ Characters

Following J. Milnor (*Introduction to Algebraic K-Theory*, Princeton University Press, 1971, §11,
Theorems 11.6 and 11.9) and C. C. Moore (*Publications Mathématiques de l'IHÉS* 35, 1968, 5–70,
§7), this module constructs the local quadratic Hilbert symbols on $\mathbb{Q}^\times$ at the real
place $\infty$, the dyadic prime $2$, and every odd prime $p$, establishes their closed local
formulas and exact agreement with the norm-equation Hilbert symbols on $\mathbb{R}$,
$\mathbb{Q}_2$, and $\mathbb{Q}_p$, proves their Steinberg symbol laws and descent to surjective
group homomorphisms out of $K_2^{\mathrm{M}}(\mathbb{Q})$, computes their closed evaluations on the
prime-and-sign generators $-1$, $2$, and odd primes $p \neq q$, and proves finite multiplicative
support across all odd primes on both $\mathbb{Q}^\times$ and $K_2^{\mathrm{M}}(\mathbb{Q})$.

## Main declarations

- `NumberTheory.KTheory.RationalLocalSymbol.twoRatUnit`,
  `NumberTheory.KTheory.RationalLocalSymbol.primeRatUnit`,
  `NumberTheory.KTheory.RationalLocalSymbol.ratRealHilbert`,
  `NumberTheory.KTheory.RationalLocalSymbol.ratDyadicHilbert`,
  `NumberTheory.KTheory.RationalLocalSymbol.ratTameSymbol`,
  `NumberTheory.KTheory.RationalLocalSymbol.oddEulerSignHom`,
  `NumberTheory.KTheory.RationalLocalSymbol.ratOddHilbert`.
- `NumberTheory.KTheory.RationalLocalSymbol.ratRealHilbert_eq_hilbertSymbol_real`,
  `NumberTheory.KTheory.RationalLocalSymbol.ratDyadicHilbert_eq_serreFormula`,
  `NumberTheory.KTheory.RationalLocalSymbol.exists_two_zpow_mul_odd_mul_sq`,
  `NumberTheory.KTheory.RationalLocalSymbol.ratDyadicHilbert_two_zpow_mul_odd`,
  `NumberTheory.KTheory.RationalLocalSymbol.ratOddHilbert_eq_quadraticChar_tameSymbol`,
  `NumberTheory.KTheory.RationalLocalSymbol.cast_ratOddHilbert_eq_tameSymbol_pow`,
  `NumberTheory.KTheory.RationalLocalSymbol.ratOddHilbert_eq_hilbertSymbol_padic`.
- `NumberTheory.KTheory.RationalLocalSymbol.isSteinbergSymbol_ratRealHilbert`,
  `NumberTheory.KTheory.RationalLocalSymbol.isSteinbergSymbol_ratDyadicHilbert`,
  `NumberTheory.KTheory.RationalLocalSymbol.isSteinbergSymbol_ratOddHilbert`,
  `NumberTheory.KTheory.RationalLocalSymbol.ratRealHilbertK2Hom`,
  `NumberTheory.KTheory.RationalLocalSymbol.ratDyadicHilbertK2Hom`,
  `NumberTheory.KTheory.RationalLocalSymbol.ratOddHilbertK2Hom`,
  `NumberTheory.KTheory.RationalLocalSymbol.ratRealHilbertK2Hom_surjective`,
  `NumberTheory.KTheory.RationalLocalSymbol.ratDyadicHilbertK2Hom_surjective`,
  `NumberTheory.KTheory.RationalLocalSymbol.ratOddHilbertK2Hom_surjective`.
- `NumberTheory.KTheory.RationalLocalSymbol.finite_mulSupport_ratTameSymbol`,
  `NumberTheory.KTheory.RationalLocalSymbol.finite_mulSupport_ratOddHilbert`,
  `NumberTheory.KTheory.RationalLocalSymbol.finite_mulSupport_ratOddHilbertK2Hom`.
-/

@[expose] public section

namespace NumberTheory.KTheory.RationalLocalSymbol

/-! ### Elementary $\mathbb{Z}^\times$ Sign Lemmas and Prime Generators in $\mathbb{Q}^\times$ -/

private theorem intUnits_inv_eq_self (ε : ℤˣ) : ε⁻¹ = ε := by
  rcases Int.units_eq_one_or ε with rfl | rfl
  · rfl
  · decide

private theorem intUnits_mul_self (ε : ℤˣ) : ε * ε = 1 := by
  rcases Int.units_eq_one_or ε with rfl | rfl
  · rfl
  · decide

private theorem intUnits_mul_eq_one_iff (ε₁ ε₂ : ℤˣ) : ε₁ * ε₂ = 1 ↔ ε₁ = ε₂ := by
  constructor
  · intro h
    have hinv : ε₁ = ε₂⁻¹ := eq_inv_of_mul_eq_one_left h
    rwa [intUnits_inv_eq_self] at hinv
  · rintro rfl
    exact intUnits_mul_self ε₁

private theorem intUnits_zpow_neg (ε : ℤˣ) (n : ℤ) : ε ^ (-n) = ε ^ n := by
  rw [zpow_neg]
  exact intUnits_inv_eq_self (ε ^ n)

/-- The prime $2$ viewed as a unit in $\mathbb{Q}^\times$. -/
def twoRatUnit : ℚˣ := Units.mk0 2 two_ne_zero

/-- Unfolding theorem for `twoRatUnit`. -/
theorem twoRatUnit_def : twoRatUnit = Units.mk0 2 two_ne_zero := rfl

/-- Coercion of `twoRatUnit` to $\mathbb{Q}$ equals $2$. -/
@[simp] theorem val_twoRatUnit : (twoRatUnit : ℚ) = 2 := rfl

/-- A rational prime $p$ viewed as a unit in $\mathbb{Q}^\times$. -/
def primeRatUnit (p : ℕ) [Fact p.Prime] : ℚˣ :=
  Units.mk0 (p : ℚ) (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)

/-- Unfolding theorem for `primeRatUnit`. -/
theorem primeRatUnit_def (p : ℕ) [Fact p.Prime] :
    primeRatUnit p = Units.mk0 (p : ℚ) (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero) := rfl

/-- Coercion of `primeRatUnit p` to $\mathbb{Q}$ equals $(p : \mathbb{Q})$. -/
@[simp] theorem val_primeRatUnit (p : ℕ) [Fact p.Prime] : (primeRatUnit p : ℚ) = (p : ℚ) := rfl

/-! ### Local Quadratic Hilbert Symbols on $\mathbb{Q}^\times$ -/

/-- **Rational real quadratic Hilbert symbol** $(a, b)_\infty \in \mathbb{Z}^\times$: equals $-1$
when both $a < 0$ and $b < 0$ in $\mathbb{Q}$, and $1$ otherwise. -/
def ratRealHilbert (a b : ℚˣ) : ℤˣ :=
  if (a : ℚ) < 0 ∧ (b : ℚ) < 0 then -1 else 1

/-- Unfolding theorem for `ratRealHilbert`. -/
theorem ratRealHilbert_def (a b : ℚˣ) :
    ratRealHilbert a b = if (a : ℚ) < 0 ∧ (b : ℚ) < 0 then -1 else 1 := rfl

/-- $(a, b)_\infty = -1$ holds if and only if both $a$ and $b$ are negative in $\mathbb{Q}$. -/
@[simp] theorem ratRealHilbert_eq_neg_one_iff (a b : ℚˣ) :
    ratRealHilbert a b = -1 ↔ (a : ℚ) < 0 ∧ (b : ℚ) < 0 := by
  rw [ratRealHilbert_def]
  split_ifs with h
  · simp [h]
  · simp [h]

/-- $(a, b)_\infty = 1$ holds if and only if $0 < a$ or $0 < b$ in $\mathbb{Q}$. -/
theorem ratRealHilbert_eq_one_iff (a b : ℚˣ) :
    ratRealHilbert a b = 1 ↔ 0 < (a : ℚ) ∨ 0 < (b : ℚ) := by
  have ha : (a : ℚ) ≠ 0 := a.ne_zero
  have hb : (b : ℚ) ≠ 0 := b.ne_zero
  rw [ratRealHilbert_def]
  split_ifs with h
  · refine ⟨fun h1 ↦ absurd h1 (by decide), fun hpos ↦ ?_⟩
    rcases hpos with ha_pos | hb_pos
    · exact False.elim (lt_asymm ha_pos h.1)
    · exact False.elim (lt_asymm hb_pos h.2)
  · simp only [true_iff]
    rw [not_and_or] at h
    rcases h with ha_nlt | hb_nlt
    · exact Or.inl (lt_of_le_of_ne (not_lt.mp ha_nlt) ha.symm)
    · exact Or.inr (lt_of_le_of_ne (not_lt.mp hb_nlt) hb.symm)

/-- **Rational dyadic quadratic Hilbert symbol** $(a, b)_2 \in \mathbb{Z}^\times$, defined by
pulling back the norm-equation Hilbert symbol along $\mathbb{Q}^\times \to \mathbb{Q}_2^\times$. -/
noncomputable def ratDyadicHilbert (a b : ℚˣ) : ℤˣ :=
  TauCeti.hilbertSymbol (Units.map (algebraMap ℚ ℚ_[2]).toMonoidHom a)
    (Units.map (algebraMap ℚ ℚ_[2]).toMonoidHom b)

/-- Unfolding theorem for `ratDyadicHilbert`. -/
theorem ratDyadicHilbert_def (a b : ℚˣ) :
    ratDyadicHilbert a b =
      TauCeti.hilbertSymbol (Units.map (algebraMap ℚ ℚ_[2]).toMonoidHom a)
        (Units.map (algebraMap ℚ ℚ_[2]).toMonoidHom b) := rfl

/-- **Rational $p$-adic tame symbol** $\partial_p : \mathbb{Q}^\times \times \mathbb{Q}^\times \to
(\mathbb{Z} / p\mathbb{Z})^\times$ for a prime $p$, obtained from Milnor's tame symbol on
$\mathbb{Z}_p \subset \mathbb{Q}_p$ via $\kappa(\mathbb{Z}_p) \simeq \mathbb{Z} / p\mathbb{Z}$. -/
noncomputable def ratTameSymbol (p : ℕ) [Fact p.Prime] (a b : ℚˣ) : (ZMod p)ˣ :=
  Units.map (PadicInt.residueField (p := p) : IsLocalRing.ResidueField ℤ_[p] →* ZMod p)
    (TauCeti.tameSymbol ℤ_[p] ℚ_[p]
      (Units.map (algebraMap ℚ ℚ_[p]).toMonoidHom a)
      (Units.map (algebraMap ℚ ℚ_[p]).toMonoidHom b))

/-- Unfolding theorem for `ratTameSymbol`. -/
theorem ratTameSymbol_def (p : ℕ) [Fact p.Prime] (a b : ℚˣ) :
    ratTameSymbol p a b =
      Units.map (PadicInt.residueField (p := p) : IsLocalRing.ResidueField ℤ_[p] →* ZMod p)
        (TauCeti.tameSymbol ℤ_[p] ℚ_[p]
          (Units.map (algebraMap ℚ ℚ_[p]).toMonoidHom a)
          (Units.map (algebraMap ℚ ℚ_[p]).toMonoidHom b)) := rfl

/-- **Euler sign uniqueness at an odd prime**: for any prime $p \neq 2$ and every residue unit
$u \in (\mathbb{Z} / p\mathbb{Z})^\times$, there is a unique sign $\varepsilon \in
\mathbb{Z}^\times$ whose image in $(\mathbb{Z} / p\mathbb{Z})^\times$ equals $u^{(p - 1) / 2}$. -/
theorem odd_prime_euler_existsUnique (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (u : (ZMod p)ˣ) :
    ∃! ε : ℤˣ, Units.map (Int.castRingHom (ZMod p) : ℤ →* ZMod p) ε = u ^ ((p - 1) / 2) := by
  have hp_prime : p.Prime := Fact.out
  obtain ⟨k, hk⟩ := hp_prime.odd_of_ne_two hp
  have hchar : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    exact hp
  have hdiv : (p - 1) / 2 = Fintype.card (ZMod p) / 2 := by
    rw [ZMod.card p]
    omega
  have hpow : ((u ^ ((p - 1) / 2) : (ZMod p)ˣ) : ZMod p) = 1 ∨
      ((u ^ ((p - 1) / 2) : (ZMod p)ˣ) : ZMod p) = -1 := by
    rw [hdiv, Units.val_pow_eq_pow_val]
    exact FiniteField.pow_dichotomy hchar u.ne_zero
  have hne : (1 : ZMod p) ≠ -1 := ZMod.ne_neg_self (hp_prime.odd_of_ne_two hp) one_ne_zero
  rcases hpow with h1 | hm1
  · refine ⟨1, Units.ext (by simp [h1]), fun ε hε ↦ ?_⟩
    rcases Int.units_eq_one_or ε with rfl | rfl
    · rfl
    · exact False.elim (hne (by simpa [h1] using (congrArg Units.val hε).symm))
  · refine ⟨-1, Units.ext (by simp [hm1]), fun ε hε ↦ ?_⟩
    rcases Int.units_eq_one_or ε with rfl | rfl
    · exact False.elim (hne (by simpa [hm1] using congrArg Units.val hε))
    · rfl

/-- At $p = 2$, Euler sign uniqueness fails because $1$ and $-1$ coincide in
$(\mathbb{Z} / 2\mathbb{Z})^\times$, witnessing the necessity of $p \neq 2$. -/
theorem not_existsUnique_eulerSign_two :
    ¬ ∃! ε : ℤˣ, Units.map (Int.castRingHom (ZMod 2) : ℤ →* ZMod 2) ε =
      (1 : (ZMod 2)ˣ) ^ ((2 - 1) / 2) := by
  rintro ⟨_, -, huniq⟩
  have h1 : Units.map (Int.castRingHom (ZMod 2) : ℤ →* ZMod 2) (1 : ℤˣ) = 1 := by decide
  have hm1 : Units.map (Int.castRingHom (ZMod 2) : ℤ →* ZMod 2) (-1 : ℤˣ) = 1 := by decide
  exact absurd ((huniq 1 h1).trans (huniq (-1) hm1).symm) (by decide)

/-- Multiplicativity of the unique Euler $(p - 1) / 2$-power sign lift at an odd prime $p$. -/
theorem oddEulerSign_choose_mul (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (u v : (ZMod p)ˣ) :
    (odd_prime_euler_existsUnique p hp (u * v)).choose =
      (odd_prime_euler_existsUnique p hp u).choose *
        (odd_prime_euler_existsUnique p hp v).choose := by
  symm
  apply (odd_prime_euler_existsUnique p hp (u * v)).choose_spec.2
  rw [map_mul, (odd_prime_euler_existsUnique p hp u).choose_spec.1,
    (odd_prime_euler_existsUnique p hp v).choose_spec.1, mul_pow]

/-- **Euler $(p - 1) / 2$-power sign homomorphism** $(\mathbb{Z} / p\mathbb{Z})^\times \to
\mathbb{Z}^\times$ at an odd prime $p$, sending $u$ to the unique sign lifting
$u^{(p - 1) / 2} \in \{\pm 1\} \subset (\mathbb{Z} / p\mathbb{Z})^\times$. -/
noncomputable def oddEulerSignHom (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) : (ZMod p)ˣ →* ℤˣ :=
  MonoidHom.mk' (fun u ↦ (odd_prime_euler_existsUnique p hp u).choose)
    (oddEulerSign_choose_mul p hp)

/-- Unfolding theorem for `oddEulerSignHom`. -/
theorem oddEulerSignHom_def (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (u : (ZMod p)ˣ) :
    oddEulerSignHom p hp u = (odd_prime_euler_existsUnique p hp u).choose := rfl

/-- Casting `oddEulerSignHom p hp u` to $(\mathbb{Z} / p\mathbb{Z})^\times$ recovers Euler's power
$u^{(p - 1) / 2}$. -/
theorem map_oddEulerSignHom_eq_pow (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (u : (ZMod p)ˣ) :
    Units.map (Int.castRingHom (ZMod p) : ℤ →* ZMod p) (oddEulerSignHom p hp u) =
      u ^ ((p - 1) / 2) :=
  (odd_prime_euler_existsUnique p hp u).choose_spec.1

/-- By Euler's criterion, `oddEulerSignHom p hp` agrees with
`(quadraticChar (ZMod p)).toUnitHom`. -/
theorem oddEulerSignHom_eq_quadraticChar (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) :
    oddEulerSignHom p hp = (quadraticChar (ZMod p)).toUnitHom := by
  ext1 u
  rw [oddEulerSignHom_def]
  symm
  apply (odd_prime_euler_existsUnique p hp u).choose_spec.2
  obtain ⟨k, hk⟩ := (Fact.out : p.Prime).odd_of_ne_two hp
  have hchar : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    exact hp
  have hdiv : (p - 1) / 2 = Fintype.card (ZMod p) / 2 := by
    rw [ZMod.card p]
    omega
  ext
  simp only [Units.coe_map, MonoidHom.coe_ofClass, Int.coe_castRingHom, MulChar.coe_toUnitHom,
    Units.val_pow_eq_pow_val, hdiv]
  rw [quadraticChar_eq_pow_of_char_ne_two' hchar (u : ZMod p)]

/-- **Rational odd-prime quadratic Hilbert symbol** $(a, b)_p \in \mathbb{Z}^\times$ at an odd prime
$p \neq 2$, defined as $\partial_p(a, b)^{(p - 1) / 2}$ via `oddEulerSignHom` applied to the
$p$-adic tame symbol `ratTameSymbol p a b`. -/
noncomputable def ratOddHilbert (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (a b : ℚˣ) : ℤˣ :=
  oddEulerSignHom p hp (ratTameSymbol p a b)

/-- Unfolding theorem for `ratOddHilbert`. -/
theorem ratOddHilbert_def (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (a b : ℚˣ) :
    ratOddHilbert p hp a b = oddEulerSignHom p hp (ratTameSymbol p a b) := rfl

/-! ### Closed Local Formulas and Agreement with Completion Hilbert Symbols -/

/-- **Real completion bridge**: `ratRealHilbert a b` coincides with `TauCeti.hilbertSymbol` on the
archimedean completion $\mathbb{R}^\times$. -/
theorem ratRealHilbert_eq_hilbertSymbol_real (a b : ℚˣ) :
    ratRealHilbert a b =
      TauCeti.hilbertSymbol (Units.map (Rat.castHom ℝ : ℚ →* ℝ) a)
        (Units.map (Rat.castHom ℝ : ℚ →* ℝ) b) := by
  rw [ratRealHilbert_def, TauCeti.hilbertSymbol_real]
  have ha : (((Units.map (Rat.castHom ℝ : ℚ →* ℝ) a : ℝˣ) : ℝ) < 0) ↔ (a : ℚ) < 0 :=
    Rat.cast_lt_zero
  have hb : (((Units.map (Rat.castHom ℝ : ℚ →* ℝ) b : ℝˣ) : ℝ) < 0) ↔ (b : ℚ) < 0 :=
    Rat.cast_lt_zero
  simp only [ha, hb]

/-- **Serre's dyadic unit formula on $\mathbb{Q}^\times$**: if $(a : \mathbb{Q}_2) = 2^j u$ and
$(b : \mathbb{Q}_2) = 2^k v$ with $u, v \in \mathbb{Z}_2^\times$, then
$(a, b)_2 = (-1)^{\varepsilon(u)\varepsilon(v) + j\omega(v) + k\omega(u)}$. -/
theorem ratDyadicHilbert_eq_serreFormula {a b : ℚˣ} {j k : ℤ} {u v : ℤ_[2]ˣ}
    (ha : ((a : ℚ) : ℚ_[2]) = 2 ^ j * u) (hb : ((b : ℚ) : ℚ_[2]) = 2 ^ k * v) :
    ratDyadicHilbert a b =
      (-1 : ℤˣ) ^ (TauCeti.serreEps u * TauCeti.serreEps v +
        (j : ZMod 2) * TauCeti.serreOmega v + (k : ZMod 2) * TauCeti.serreOmega u) := by
  rw [ratDyadicHilbert_def]
  refine TauCeti.hilbertSymbol_padicTwo ?_ ?_
  · simpa [eq_ratCast] using ha
  · simpa [eq_ratCast] using hb

private theorem serreEps_intCast {u : ℤ_[2]ˣ} {m : ℤ} (hm : Odd m) (hu : (u : ℤ_[2]) = m) :
    TauCeti.serreEps u = (((m - 1) / 2 : ℤ) : ZMod 2) := by
  obtain ⟨q, rfl⟩ := hm
  let t : ℤ := q / 4
  let s : ℤ := q % 4
  have hs0 : 0 ≤ s := Int.emod_nonneg q (by norm_num)
  have hs4 : s < 4 := Int.emod_lt_of_pos q (by norm_num)
  have hm8 : 2 * q + 1 = 8 * t + (2 * s + 1) := by omega
  have hres : PadicInt.toZModPow 3 (u : ℤ_[2]) = ((2 * s + 1 : ℤ) : ZMod (2 ^ 3)) := by
    rw [hu, hm8, map_intCast]
    push_cast
    have h8 : (8 : ZMod (2 ^ 3)) = 0 := by decide
    rw [h8, zero_mul, zero_add]
  have hdiv : (2 * q + 1 - 1) / 2 = 4 * t + s := by omega
  have h2 : (((2 * q + 1 - 1) / 2 : ℤ) : ZMod 2) = (s : ZMod 2) := by
    rw [hdiv]
    push_cast
    have h4 : (4 : ZMod 2) = 0 := by decide
    rw [h4, zero_mul, zero_add]
  rw [h2]
  interval_cases s
  · exact (TauCeti.serreEps_eq_zero_iff u).mpr (Or.inl (by simpa using hres))
  · exact (TauCeti.serreEps_eq_one_iff u).mpr (Or.inl (by simpa using hres))
  · rw [show ((2 : ℤ) : ZMod 2) = 0 by decide]
    exact (TauCeti.serreEps_eq_zero_iff u).mpr (Or.inr (by simpa using hres))
  · rw [show ((3 : ℤ) : ZMod 2) = 1 by decide]
    exact (TauCeti.serreEps_eq_one_iff u).mpr (Or.inr (by simpa using hres))

private theorem serreOmega_intCast {u : ℤ_[2]ˣ} {m : ℤ} (hm : Odd m) (hu : (u : ℤ_[2]) = m) :
    TauCeti.serreOmega u = (((m ^ 2 - 1) / 8 : ℤ) : ZMod 2) := by
  obtain ⟨q, rfl⟩ := hm
  let t : ℤ := q / 4
  let s : ℤ := q % 4
  have hs0 : 0 ≤ s := Int.emod_nonneg q (by norm_num)
  have hs4 : s < 4 := Int.emod_lt_of_pos q (by norm_num)
  have hm8 : 2 * q + 1 = 8 * t + (2 * s + 1) := by omega
  have hres : PadicInt.toZModPow 3 (u : ℤ_[2]) = ((2 * s + 1 : ℤ) : ZMod (2 ^ 3)) := by
    rw [hu, hm8, map_intCast]
    push_cast
    have h8 : (8 : ZMod (2 ^ 3)) = 0 := by decide
    rw [h8, zero_mul, zero_add]
  have hsq : (2 * q + 1) ^ 2 - 1 =
      8 * (8 * t ^ 2 + 2 * t * (2 * s + 1)) + ((2 * s + 1) ^ 2 - 1) := by
    rw [hm8]
    ring
  have hdiv : ((2 * q + 1) ^ 2 - 1) / 8 =
      8 * t ^ 2 + 2 * t * (2 * s + 1) + ((2 * s + 1) ^ 2 - 1) / 8 := by
    rw [hsq, Int.mul_add_ediv_left _ _ (by norm_num)]
  have h2 : ((((2 * q + 1) ^ 2 - 1) / 8 : ℤ) : ZMod 2) =
      ((((2 * s + 1) ^ 2 - 1) / 8 : ℤ) : ZMod 2) := by
    rw [hdiv]
    push_cast
    have h8z : (8 : ZMod 2) = 0 := by decide
    have h2z : (2 : ZMod 2) = 0 := by decide
    rw [h8z, h2z, zero_mul, zero_mul, zero_mul, add_zero, zero_add]
  rw [h2]
  interval_cases s
  · exact (TauCeti.serreOmega_eq_zero_iff u).mpr (Or.inl (by simpa using hres))
  · exact (TauCeti.serreOmega_eq_one_iff u).mpr (Or.inl (by simpa using hres))
  · rw [show (((((2 * (2 : ℤ) + 1) ^ 2 - 1) / 8 : ℤ)) : ZMod 2) = 1 by decide]
    exact (TauCeti.serreOmega_eq_one_iff u).mpr (Or.inr (by simpa using hres))
  · rw [show (((((2 * (3 : ℤ) + 1) ^ 2 - 1) / 8 : ℤ)) : ZMod 2) = 0 by decide]
    exact (TauCeti.serreOmega_eq_zero_iff u).mpr (Or.inr (by simpa using hres))

private theorem exists_two_pow_mul_odd_nat :
    ∀ n : ℕ, n ≠ 0 → ∃ (e : ℕ) (m : ℕ), Odd m ∧ n = 2 ^ e * m
  | 0, hn => False.elim (hn rfl)
  | n + 1, _ => by
    rcases Nat.even_or_odd (n + 1) with ⟨k, hk⟩ | hodd
    · have hk0 : k ≠ 0 := by omega
      have hlt : k < n + 1 := by omega
      obtain ⟨e, m, hm, hkm⟩ := exists_two_pow_mul_odd_nat k hk0
      refine ⟨e + 1, m, hm, ?_⟩
      rw [hk, ← two_mul, hkm, pow_succ']
      ring
    · exact ⟨0, n + 1, hodd, by simp⟩

/-- Every rational unit $a \in \mathbb{Q}^\times$ admits a factorization
$a = 2^j \cdot u \cdot r^2$ with $j \in \mathbb{Z}$, $u \in \mathbb{Z}$ odd, and
$r \in \mathbb{Q}^\times$. -/
theorem exists_two_zpow_mul_odd_mul_sq (a : ℚˣ) :
    ∃ (j : ℤ) (u : ℤ) (r : ℚˣ), Odd u ∧
      (a : ℚ) = (2 : ℚ) ^ j * (u : ℚ) * (r : ℚ) ^ 2 := by
  have hnum0 : (a : ℚ).num.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr a.ne_zero)
  obtain ⟨e₁, m₁, hm₁, hfac₁⟩ := exists_two_pow_mul_odd_nat (a : ℚ).num.natAbs hnum0
  obtain ⟨e₂, m₂, hm₂, hfac₂⟩ := exists_two_pow_mul_odd_nat (a : ℚ).den (a : ℚ).den_nz
  let sgn : ℤ := if 0 ≤ (a : ℚ).num then 1 else -1
  have hsgn_odd : Odd sgn := by
    dsimp only [sgn]
    split_ifs
    · exact odd_one
    · exact Odd.neg odd_one
  have hnum_eq : (a : ℚ).num = sgn * ((2 : ℤ) ^ e₁ * (m₁ : ℤ)) := by
    have habs : ((a : ℚ).num.natAbs : ℤ) = (2 : ℤ) ^ e₁ * (m₁ : ℤ) := by exact_mod_cast hfac₁
    dsimp only [sgn]
    split_ifs with hnonneg
    · rw [one_mul, ← habs, Int.natAbs_of_nonneg hnonneg]
    · rw [neg_one_mul, ← habs, Int.ofNat_natAbs_of_nonpos (le_of_lt (not_le.mp hnonneg)), neg_neg]
  have hm₁_odd : Odd (m₁ : ℤ) := by
    obtain ⟨k, hk⟩ := hm₁
    exact ⟨k, by exact_mod_cast hk⟩
  have hm₂_odd : Odd (m₂ : ℤ) := by
    obtain ⟨k, hk⟩ := hm₂
    exact ⟨k, by exact_mod_cast hk⟩
  have hm₂_ne : (m₂ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm₂.pos.ne'
  let r : ℚˣ := (Units.mk0 (m₂ : ℚ) hm₂_ne)⁻¹
  refine ⟨(e₁ : ℤ) - (e₂ : ℤ), sgn * (m₁ : ℤ) * (m₂ : ℤ), r,
    (hsgn_odd.mul hm₁_odd).mul hm₂_odd, ?_⟩
  have hrat : (a : ℚ) = ((a : ℚ).num : ℚ) / ((a : ℚ).den : ℚ) := ((a : ℚ).num_div_den).symm
  have hr_val : (r : ℚ) = (m₂ : ℚ)⁻¹ := by simp [r]
  conv_lhs => rw [hrat]
  rw [hnum_eq, hfac₂, hr_val]
  push_cast
  rw [zpow_sub₀ two_ne_zero, zpow_natCast, zpow_natCast]
  field_simp [two_ne_zero, hm₂_ne]

/-- **Explicit Gauss–Hilbert integer formula for the dyadic symbol**: if
$a = 2^j u r^2$ and $b = 2^k v s^2$ in $\mathbb{Q}^\times$ with $j, k \in \mathbb{Z}$, odd integers
$u, v \in \mathbb{Z}$, and $r, s \in \mathbb{Q}^\times$, then
$(a, b)_2 = (-1)^{((u - 1)/2)((v - 1)/2) + j((v^2 - 1)/8) + k((u^2 - 1)/8)}$. -/
theorem ratDyadicHilbert_two_zpow_mul_odd {a b : ℚˣ} {j k : ℤ} {u v : ℤ} {r s : ℚˣ}
    (hu : Odd u) (hv : Odd v)
    (ha : (a : ℚ) = (2 : ℚ) ^ j * (u : ℚ) * (r : ℚ) ^ 2)
    (hb : (b : ℚ) = (2 : ℚ) ^ k * (v : ℚ) * (s : ℚ) ^ 2) :
    ratDyadicHilbert a b =
      (-1 : ℤˣ) ^ (((u - 1) / 2) * ((v - 1) / 2) +
        j * ((v ^ 2 - 1) / 8) + k * ((u ^ 2 - 1) / 8)) := by
  have hu0 : (u : ℚ) ≠ 0 := Int.cast_ne_zero.mpr fun h0 ↦
    Int.not_even_iff_odd.mpr hu (h0 ▸ Even.zero)
  have hv0 : (v : ℚ) ≠ 0 := Int.cast_ne_zero.mpr fun h0 ↦
    Int.not_even_iff_odd.mpr hv (h0 ▸ Even.zero)
  let a₀ : ℚˣ := twoRatUnit ^ j * Units.mk0 (u : ℚ) hu0
  let b₀ : ℚˣ := twoRatUnit ^ k * Units.mk0 (v : ℚ) hv0
  have ha_sq : a = a₀ * r ^ 2 := Units.ext (by simpa [a₀] using ha)
  have hb_sq : b = b₀ * s ^ 2 := Units.ext (by simpa [b₀] using hb)
  have hsq : ratDyadicHilbert a b = ratDyadicHilbert a₀ b₀ := by
    rw [ratDyadicHilbert_def, ratDyadicHilbert_def, ha_sq, hb_sq]
    simp only [map_mul, map_pow, TauCeti.hilbertSymbol_mul_sq_left,
      TauCeti.hilbertSymbol_mul_sq_right]
  have hu2 : IsUnit (u : ℤ_[2]) := PadicInt.isUnit_intCast_iff.mpr fun hdvd ↦
    Int.not_even_iff_odd.mpr hu (even_iff_two_dvd.mpr hdvd)
  have hv2 : IsUnit (v : ℤ_[2]) := PadicInt.isUnit_intCast_iff.mpr fun hdvd ↦
    Int.not_even_iff_odd.mpr hv (even_iff_two_dvd.mpr hdvd)
  have ha₀_padic : ((a₀ : ℚ) : ℚ_[2]) = 2 ^ j * (hu2.unit : ℤ_[2]) := by
    simp [a₀, IsUnit.unit_spec]
  have hb₀_padic : ((b₀ : ℚ) : ℚ_[2]) = 2 ^ k * (hv2.unit : ℤ_[2]) := by
    simp [b₀, IsUnit.unit_spec]
  rw [hsq, ratDyadicHilbert_eq_serreFormula ha₀_padic hb₀_padic,
    serreEps_intCast hu hu2.unit_spec, serreEps_intCast hv hv2.unit_spec,
    serreOmega_intCast hu hu2.unit_spec, serreOmega_intCast hv hv2.unit_spec,
    ← uzpow_intCast (R := ZMod 2)]
  congr 1
  push_cast
  rfl

/-- Specialization of `ratDyadicHilbert_two_zpow_mul_odd` to $a = 2^j u$ and $b = 2^k v$ with odd
integers $u, v \in \mathbb{Z}$. -/
theorem ratDyadicHilbert_two_zpow_mul_odd_int {a b : ℚˣ} {j k : ℤ} {u v : ℤ}
    (hu : Odd u) (hv : Odd v)
    (ha : (a : ℚ) = (2 : ℚ) ^ j * (u : ℚ))
    (hb : (b : ℚ) = (2 : ℚ) ^ k * (v : ℚ)) :
    ratDyadicHilbert a b =
      (-1 : ℤˣ) ^ (((u - 1) / 2) * ((v - 1) / 2) +
        j * ((v ^ 2 - 1) / 8) + k * ((u ^ 2 - 1) / 8)) :=
  ratDyadicHilbert_two_zpow_mul_odd (r := 1) (s := 1) hu hv (by simpa using ha) (by simpa using hb)

private theorem tameSymbol_padic_eq_formula (p : ℕ) [Fact p.Prime] {a b : ℚ_[p]ˣ} {α β : ℤ}
    {u v : ℤ_[p]ˣ} (ha : (a : ℚ_[p]) = (p : ℚ_[p]) ^ α * u)
    (hb : (b : ℚ_[p]) = (p : ℚ_[p]) ^ β * v) :
    Units.map (PadicInt.residueField (p := p) : IsLocalRing.ResidueField ℤ_[p] →* ZMod p)
      (TauCeti.tameSymbol ℤ_[p] ℚ_[p] a b) =
      (-1 : (ZMod p)ˣ) ^ (α * β) *
        Units.map (PadicInt.toZMod (p := p) : ℤ_[p] →* ZMod p) u ^ β *
        Units.map (PadicInt.toZMod (p := p) : ℤ_[p] →* ZMod p) v ^ (-α) := by
  have hp_prime : p.Prime := Fact.out
  have hϖ : Irreducible (p : ℤ_[p]) :=
    IsDiscreteValuationRing.irreducible_of_span_eq_maximalIdeal (p : ℤ_[p])
      (Nat.cast_ne_zero.mpr hp_prime.ne_zero) (PadicInt.maximalIdeal_eq_span_p (p := p))
  have hπ : algebraMap ℤ_[p] ℚ_[p] (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp_prime.ne_zero
  have ha' : a = Units.map (algebraMap ℤ_[p] ℚ_[p] : ℤ_[p] →* ℚ_[p]) u *
      Units.mk0 (algebraMap ℤ_[p] ℚ_[p] (p : ℤ_[p])) hπ ^ α := by
    ext
    rw [ha]
    simp only [Units.val_mul, Units.coe_map, MonoidHom.coe_ofClass, Units.val_zpow_eq_zpow_val,
      Units.val_mk0]
    change (p : ℚ_[p]) ^ α * (u : ℚ_[p]) = (u : ℚ_[p]) * (p : ℚ_[p]) ^ α
    ring
  have hb' : b = Units.map (algebraMap ℤ_[p] ℚ_[p] : ℤ_[p] →* ℚ_[p]) v *
      Units.mk0 (algebraMap ℤ_[p] ℚ_[p] (p : ℤ_[p])) hπ ^ β := by
    ext
    rw [hb]
    simp only [Units.val_mul, Units.coe_map, MonoidHom.coe_ofClass, Units.val_zpow_eq_zpow_val,
      Units.val_mk0]
    change (p : ℚ_[p]) ^ β * (v : ℚ_[p]) = (v : ℚ_[p]) * (p : ℚ_[p]) ^ β
    ring
  rw [TauCeti.tameSymbol_of_irreducible ℤ_[p] ℚ_[p] hϖ hπ ha' hb']
  have hmap (w : ℤ_[p]ˣ) :
      Units.map (PadicInt.residueField (p := p) : IsLocalRing.ResidueField ℤ_[p] →* ZMod p)
        (Units.map (IsLocalRing.residue ℤ_[p] : ℤ_[p] →* IsLocalRing.ResidueField ℤ_[p]) w) =
      Units.map (PadicInt.toZMod (p := p) : ℤ_[p] →* ZMod p) w := by
    ext
    simp [PadicInt.toZMod_eq_residueField_comp_residue]
  have hneg1 :
      Units.map (PadicInt.residueField (p := p) : IsLocalRing.ResidueField ℤ_[p] →* ZMod p) (-1) =
        (-1 : (ZMod p)ˣ) := by
    ext
    simp
  simp only [map_mul, map_zpow, hmap, hneg1]

/-- **Quadratic-character formula for the odd-prime Hilbert symbol**: `ratOddHilbert p hp a b`
equals `(quadraticChar (ZMod p)).toUnitHom (ratTameSymbol p a b)`. -/
theorem ratOddHilbert_eq_quadraticChar_tameSymbol (p : ℕ) [Fact p.Prime] (hp : p ≠ 2)
    (a b : ℚˣ) :
    ratOddHilbert p hp a b = (quadraticChar (ZMod p)).toUnitHom (ratTameSymbol p a b) := by
  rw [ratOddHilbert_def, oddEulerSignHom_eq_quadraticChar]

/-- **Milnor–Moore tame-power identity**: casting `ratOddHilbert p hp a b` to
$(\mathbb{Z} / p\mathbb{Z})^\times$ equals $\partial_p(a, b)^{(p - 1) / 2}$. -/
theorem cast_ratOddHilbert_eq_tameSymbol_pow (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (a b : ℚˣ) :
    Units.map (Int.castRingHom (ZMod p) : ℤ →* ZMod p) (ratOddHilbert p hp a b) =
      ratTameSymbol p a b ^ ((p - 1) / 2) :=
  map_oddEulerSignHom_eq_pow p hp (ratTameSymbol p a b)

/-- **Odd-prime completion bridge**: for every prime $p \neq 2$, `ratOddHilbert p hp a b` coincides
with `TauCeti.hilbertSymbol` on the $p$-adic completion $\mathbb{Q}_p^\times$. -/
theorem ratOddHilbert_eq_hilbertSymbol_padic (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (a b : ℚˣ) :
    ratOddHilbert p hp a b =
      TauCeti.hilbertSymbol (Units.map (algebraMap ℚ ℚ_[p]).toMonoidHom a)
        (Units.map (algebraMap ℚ ℚ_[p]).toMonoidHom b) := by
  rw [ratOddHilbert_eq_quadraticChar_tameSymbol, ratTameSymbol_def]
  let ap : ℚ_[p]ˣ := Units.map (algebraMap ℚ ℚ_[p]).toMonoidHom a
  let bp : ℚ_[p]ˣ := Units.map (algebraMap ℚ ℚ_[p]).toMonoidHom b
  obtain ⟨u, ha⟩ := _root_.Padic.exists_eq_zpow_valuation_mul ap.ne_zero
  obtain ⟨v, hb⟩ := _root_.Padic.exists_eq_zpow_valuation_mul bp.ne_zero
  have ha' : (ap : ℚ_[p]) = (p : ℚ_[p]) ^ ap.1.valuation * u := by exact_mod_cast ha
  have hb' : (bp : ℚ_[p]) = (p : ℚ_[p]) ^ bp.1.valuation * v := by exact_mod_cast hb
  change (quadraticChar (ZMod p)).toUnitHom
      (Units.map (PadicInt.residueField (p := p) : IsLocalRing.ResidueField ℤ_[p] →* ZMod p)
        (TauCeti.tameSymbol ℤ_[p] ℚ_[p] ap bp)) =
    TauCeti.hilbertSymbol ap bp
  rw [tameSymbol_padic_eq_formula p ha' hb',
    TauCeti.Padic.hilbertSymbol_formula_of_ne_two hp ha' hb']
  simp only [map_mul, map_zpow]
  have hneg : (quadraticChar (ZMod p)).toUnitHom (-1) = (-1 : ℤˣ) ^ ((p - 1) / 2) := by
    have hp_odd : Odd p := (Fact.out : p.Prime).odd_of_ne_two hp
    obtain ⟨k, hk⟩ := hp_odd
    have hchar : ringChar (ZMod p) ≠ 2 := by
      rw [ZMod.ringChar_zmod_n]
      exact hp
    ext
    simp only [MulChar.coe_toUnitHom, Units.val_neg, Units.val_one, Units.val_pow_eq_pow_val]
    rw [quadraticChar_neg_one hchar, ZMod.card p,
      ZMod.χ₄_eq_neg_one_pow (Nat.odd_iff.mp ((Fact.out : p.Prime).odd_of_ne_two hp))]
    congr 1
    omega
  rw [hneg, intUnits_zpow_neg]

/-! ### Steinberg Symbol Laws and Surjective Characters on $K_2^{\mathrm{M}}(\mathbb{Q})$ -/

private theorem isSteinbergSymbol_pullback {F K A : Type*} [Field F] [Field K] [CommGroup A]
    (φ : F →+* K) {s : Kˣ → Kˣ → A} (hs : TauCeti.IsSteinbergSymbol s) :
    TauCeti.IsSteinbergSymbol
      (fun a b : Fˣ ↦ s (Units.map (φ : F →* K) a) (Units.map (φ : F →* K) b)) := by
  rw [TauCeti.isSteinbergSymbol_iff]
  refine ⟨fun a₁ a₂ b ↦ by rw [map_mul, hs.map_mul_left],
    fun a b₁ b₂ ↦ by rw [map_mul, hs.map_mul_right], fun a h ↦ ?_⟩
  have hK : (1 : K) - (Units.map (φ : F →* K) a : Kˣ) ≠ 0 := fun h0 ↦
    h (φ.injective (by
      rw [map_sub, map_one, map_zero]
      exact h0))
  have hmk : Units.map (φ : F →* K) (Units.mk0 ((1 : F) - a) h) =
      Units.mk0 ((1 : K) - (Units.map (φ : F →* K) a : Kˣ)) hK := by
    ext
    simp
  rw [hmk]
  exact hs.map_steinberg _ hK

/-- Postcomposing a Steinberg symbol with a group homomorphism yields a Steinberg symbol. -/
theorem isSteinbergSymbol_comp_hom {F A B : Type*} [Field F] [CommGroup A] [CommGroup B]
    (f : A →* B) {s : Fˣ → Fˣ → A} (hs : TauCeti.IsSteinbergSymbol s) :
    TauCeti.IsSteinbergSymbol (fun a b : Fˣ ↦ f (s a b)) := by
  rw [TauCeti.isSteinbergSymbol_iff]
  exact ⟨fun a₁ a₂ b ↦ by rw [hs.map_mul_left, map_mul],
    fun a b₁ b₂ ↦ by rw [hs.map_mul_right, map_mul],
    fun a h ↦ by rw [hs.map_steinberg a h, map_one]⟩

/-- `ratRealHilbert` is a Steinberg symbol on $\mathbb{Q}^\times$. -/
theorem isSteinbergSymbol_ratRealHilbert : TauCeti.IsSteinbergSymbol ratRealHilbert := by
  have heq : ratRealHilbert = fun a b : ℚˣ ↦
      TauCeti.hilbertSymbol (Units.map (Rat.castHom ℝ : ℚ →* ℝ) a)
        (Units.map (Rat.castHom ℝ : ℚ →* ℝ) b) :=
    funext fun a ↦ funext fun b ↦ ratRealHilbert_eq_hilbertSymbol_real a b
  rw [heq]
  exact isSteinbergSymbol_pullback (Rat.castHom ℝ) TauCeti.isSteinbergSymbol_hilbertSymbol_real

/-- Explicit unit-sum Steinberg law $(a, b)_\infty = 1$ when $a + b = 1$ in $\mathbb{Q}$. -/
theorem ratRealHilbert_add_eq_one {a b : ℚˣ} (hab : (a : ℚ) + (b : ℚ) = 1) :
    ratRealHilbert a b = 1 := by
  have hb_eq : (b : ℚ) = (1 : ℚ) - a := eq_sub_of_add_eq' hab
  have h1 : (1 : ℚ) - a ≠ 0 := hb_eq ▸ b.ne_zero
  rw [show b = Units.mk0 ((1 : ℚ) - a) h1 from Units.ext hb_eq]
  exact isSteinbergSymbol_ratRealHilbert.map_steinberg a h1

/-- `ratDyadicHilbert` is a Steinberg symbol on $\mathbb{Q}^\times$. -/
theorem isSteinbergSymbol_ratDyadicHilbert : TauCeti.IsSteinbergSymbol ratDyadicHilbert := by
  have hs_two : TauCeti.IsSteinbergSymbol (TauCeti.hilbertSymbol (K := ℚ_[2])) :=
    TauCeti.isSteinbergSymbol_iff.mpr
      ⟨fun a₁ a₂ b ↦ TauCeti.hilbertSymbol_mul_left two_ne_zero b a₁ a₂,
        fun a b₁ b₂ ↦ TauCeti.hilbertSymbol_mul_right two_ne_zero a b₁ b₂,
        TauCeti.hilbertSymbol_one_sub⟩
  exact isSteinbergSymbol_pullback (algebraMap ℚ ℚ_[2]) hs_two

/-- Explicit unit-sum Steinberg law $(a, b)_2 = 1$ when $a + b = 1$ in $\mathbb{Q}$. -/
theorem ratDyadicHilbert_add_eq_one {a b : ℚˣ} (hab : (a : ℚ) + (b : ℚ) = 1) :
    ratDyadicHilbert a b = 1 := by
  have hb_eq : (b : ℚ) = (1 : ℚ) - a := eq_sub_of_add_eq' hab
  have h1 : (1 : ℚ) - a ≠ 0 := hb_eq ▸ b.ne_zero
  rw [show b = Units.mk0 ((1 : ℚ) - a) h1 from Units.ext hb_eq]
  exact isSteinbergSymbol_ratDyadicHilbert.map_steinberg a h1

/-- For every prime $p$, the rational $p$-adic tame symbol `ratTameSymbol p` is a Steinberg symbol
into $(\mathbb{Z} / p\mathbb{Z})^\times$. -/
theorem isSteinbergSymbol_ratTameSymbol (p : ℕ) [Fact p.Prime] :
    TauCeti.IsSteinbergSymbol (ratTameSymbol p) :=
  isSteinbergSymbol_comp_hom
    (Units.map (PadicInt.residueField (p := p) : IsLocalRing.ResidueField ℤ_[p] →* ZMod p))
    (isSteinbergSymbol_pullback (algebraMap ℚ ℚ_[p])
      (TauCeti.isSteinbergSymbol_tameSymbol ℤ_[p] ℚ_[p]))

/-- For every odd prime $p \neq 2$, `ratOddHilbert p hp` is a Steinberg symbol on
$\mathbb{Q}^\times$. -/
theorem isSteinbergSymbol_ratOddHilbert (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) :
    TauCeti.IsSteinbergSymbol (ratOddHilbert p hp) :=
  isSteinbergSymbol_comp_hom (oddEulerSignHom p hp) (isSteinbergSymbol_ratTameSymbol p)

/-- Explicit unit-sum Steinberg law $(a, b)_p = 1$ when $a + b = 1$ in $\mathbb{Q}$. -/
theorem ratOddHilbert_add_eq_one (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) {a b : ℚˣ}
    (hab : (a : ℚ) + (b : ℚ) = 1) :
    ratOddHilbert p hp a b = 1 := by
  have hb_eq : (b : ℚ) = (1 : ℚ) - a := eq_sub_of_add_eq' hab
  have h1 : (1 : ℚ) - a ≠ 0 := hb_eq ▸ b.ne_zero
  rw [show b = Units.mk0 ((1 : ℚ) - a) h1 from Units.ext hb_eq]
  exact (isSteinbergSymbol_ratOddHilbert p hp).map_steinberg a h1

/-- **Real $K_2(\mathbb{Q})$ character** descending `ratRealHilbert` via Milnor's Steinberg
universal property. -/
noncomputable def ratRealHilbertK2Hom :
    Multiplicative (MilnorKTheory.MilnorKGroup ℚ 2) →* ℤˣ :=
  (MilnorKTheory.steinbergSymbolEquiv ℚ ℤˣ).symm ⟨ratRealHilbert, isSteinbergSymbol_ratRealHilbert⟩

/-- Unfolding theorem for `ratRealHilbertK2Hom`. -/
theorem ratRealHilbertK2Hom_def :
    ratRealHilbertK2Hom =
      (MilnorKTheory.steinbergSymbolEquiv ℚ ℤˣ).symm
        ⟨ratRealHilbert, isSteinbergSymbol_ratRealHilbert⟩ := rfl

/-- Evaluation of `ratRealHilbertK2Hom` on $\{a, b\} \in K_2^{\mathrm{M}}(\mathbb{Q})$. -/
@[simp] theorem ratRealHilbertK2Hom_ofAdd_symbol₂ (a b : ℚˣ) :
    ratRealHilbertK2Hom (Multiplicative.ofAdd (MilnorKTheory.symbol₂ a b)) =
      ratRealHilbert a b :=
  MilnorKTheory.steinbergSymbolEquiv_symm_apply_symbol₂ ℚ ℤˣ
    ⟨ratRealHilbert, isSteinbergSymbol_ratRealHilbert⟩ a b

/-- **Dyadic $K_2(\mathbb{Q})$ character** descending `ratDyadicHilbert` via Milnor's Steinberg
universal property. -/
noncomputable def ratDyadicHilbertK2Hom :
    Multiplicative (MilnorKTheory.MilnorKGroup ℚ 2) →* ℤˣ :=
  (MilnorKTheory.steinbergSymbolEquiv ℚ ℤˣ).symm
    ⟨ratDyadicHilbert, isSteinbergSymbol_ratDyadicHilbert⟩

/-- Unfolding theorem for `ratDyadicHilbertK2Hom`. -/
theorem ratDyadicHilbertK2Hom_def :
    ratDyadicHilbertK2Hom =
      (MilnorKTheory.steinbergSymbolEquiv ℚ ℤˣ).symm
        ⟨ratDyadicHilbert, isSteinbergSymbol_ratDyadicHilbert⟩ := rfl

/-- Evaluation of `ratDyadicHilbertK2Hom` on $\{a, b\} \in K_2^{\mathrm{M}}(\mathbb{Q})$. -/
@[simp] theorem ratDyadicHilbertK2Hom_ofAdd_symbol₂ (a b : ℚˣ) :
    ratDyadicHilbertK2Hom (Multiplicative.ofAdd (MilnorKTheory.symbol₂ a b)) =
      ratDyadicHilbert a b :=
  MilnorKTheory.steinbergSymbolEquiv_symm_apply_symbol₂ ℚ ℤˣ
    ⟨ratDyadicHilbert, isSteinbergSymbol_ratDyadicHilbert⟩ a b

/-- **Odd-prime $K_2(\mathbb{Q})$ character** descending `ratOddHilbert p hp` via Milnor's
Steinberg universal property. -/
noncomputable def ratOddHilbertK2Hom (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) :
    Multiplicative (MilnorKTheory.MilnorKGroup ℚ 2) →* ℤˣ :=
  (MilnorKTheory.steinbergSymbolEquiv ℚ ℤˣ).symm
    ⟨ratOddHilbert p hp, isSteinbergSymbol_ratOddHilbert p hp⟩

/-- Unfolding theorem for `ratOddHilbertK2Hom`. -/
theorem ratOddHilbertK2Hom_def (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) :
    ratOddHilbertK2Hom p hp =
      (MilnorKTheory.steinbergSymbolEquiv ℚ ℤˣ).symm
        ⟨ratOddHilbert p hp, isSteinbergSymbol_ratOddHilbert p hp⟩ := rfl

/-- Evaluation of `ratOddHilbertK2Hom p hp` on $\{a, b\} \in K_2^{\mathrm{M}}(\mathbb{Q})$. -/
@[simp] theorem ratOddHilbertK2Hom_ofAdd_symbol₂ (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (a b : ℚˣ) :
    ratOddHilbertK2Hom p hp (Multiplicative.ofAdd (MilnorKTheory.symbol₂ a b)) =
      ratOddHilbert p hp a b :=
  MilnorKTheory.steinbergSymbolEquiv_symm_apply_symbol₂ ℚ ℤˣ
    ⟨ratOddHilbert p hp, isSteinbergSymbol_ratOddHilbert p hp⟩ a b

/-! ### Closed Evaluations on Generators and Finite Multiplicative Support -/

/-- $(-1, -1)_\infty = -1$. -/
@[simp] theorem ratRealHilbert_neg_one_neg_one : ratRealHilbert (-1) (-1) = -1 := by
  rw [ratRealHilbert_eq_neg_one_iff]
  norm_num

/-- $(-1, 2)_\infty = 1$. -/
@[simp] theorem ratRealHilbert_neg_one_two : ratRealHilbert (-1) twoRatUnit = 1 := by
  rw [ratRealHilbert_eq_one_iff]
  exact Or.inr (by norm_num [val_twoRatUnit])

/-- $(-1, p)_\infty = 1$ for every prime $p$. -/
@[simp] theorem ratRealHilbert_neg_one_prime (p : ℕ) [Fact p.Prime] :
    ratRealHilbert (-1) (primeRatUnit p) = 1 := by
  rw [ratRealHilbert_eq_one_iff]
  exact Or.inr (Nat.cast_pos.mpr (Fact.out : p.Prime).pos)

/-- $(2, p)_\infty = 1$ for every prime $p$. -/
@[simp] theorem ratRealHilbert_two_prime (p : ℕ) [Fact p.Prime] :
    ratRealHilbert twoRatUnit (primeRatUnit p) = 1 := by
  rw [ratRealHilbert_eq_one_iff]
  exact Or.inl (by norm_num [val_twoRatUnit])

/-- $(p, q)_\infty = 1$ for all primes $p$ and $q$. -/
@[simp] theorem ratRealHilbert_prime_prime (p q : ℕ) [Fact p.Prime] [Fact q.Prime] :
    ratRealHilbert (primeRatUnit p) (primeRatUnit q) = 1 := by
  rw [ratRealHilbert_eq_one_iff]
  exact Or.inl (Nat.cast_pos.mpr (Fact.out : p.Prime).pos)

/-- $(-1, -1)_2 = -1$. -/
@[simp] theorem ratDyadicHilbert_neg_one_neg_one : ratDyadicHilbert (-1) (-1) = -1 := by
  rw [ratDyadicHilbert_two_zpow_mul_odd_int (j := 0) (k := 0) (u := -1) (v := -1)
    (Odd.neg odd_one) (Odd.neg odd_one) (by norm_num) (by norm_num)]
  decide

/-- $(-1, 2)_2 = 1$. -/
@[simp] theorem ratDyadicHilbert_neg_one_two : ratDyadicHilbert (-1) twoRatUnit = 1 := by
  rw [ratDyadicHilbert_two_zpow_mul_odd_int (j := 0) (k := 1) (u := -1) (v := 1)
    (Odd.neg odd_one) odd_one (by norm_num) (by norm_num [val_twoRatUnit])]
  decide

/-- $(-1, p)_2 = (-1)^{(p - 1) / 2}$ for every odd prime $p \neq 2$. -/
theorem ratDyadicHilbert_neg_one_oddPrime (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) :
    ratDyadicHilbert (-1) (primeRatUnit p) = (-1 : ℤˣ) ^ ((p - 1) / 2) := by
  have hp_prime : p.Prime := Fact.out
  have hp_odd : Odd (p : ℤ) := by
    obtain ⟨k, hk⟩ := hp_prime.odd_of_ne_two hp
    exact ⟨k, by exact_mod_cast hk⟩
  rw [ratDyadicHilbert_two_zpow_mul_odd_int (j := 0) (k := 0) (u := -1) (v := (p : ℤ))
    (Odd.neg odd_one) hp_odd (by norm_num) (by simp)]
  have hexp : (((-1 : ℤ) - 1) / 2) * (((p : ℤ) - 1) / 2) +
      0 * (((p : ℤ) ^ 2 - 1) / 8) + 0 * (((-1 : ℤ) ^ 2 - 1) / 8) =
      -(((p - 1) / 2 : ℕ) : ℤ) := by
    have hp1 : 1 ≤ p := hp_prime.pos
    omega
  rw [hexp, intUnits_zpow_neg, zpow_natCast]

/-- $(2, p)_2 = (-1)^{(p^2 - 1) / 8}$ for every odd prime $p \neq 2$. -/
theorem ratDyadicHilbert_two_oddPrime (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) :
    ratDyadicHilbert twoRatUnit (primeRatUnit p) = (-1 : ℤˣ) ^ ((p ^ 2 - 1) / 8) := by
  have hp_prime : p.Prime := Fact.out
  have hp_odd : Odd (p : ℤ) := by
    obtain ⟨k, hk⟩ := hp_prime.odd_of_ne_two hp
    exact ⟨k, by exact_mod_cast hk⟩
  rw [ratDyadicHilbert_two_zpow_mul_odd_int (j := 1) (k := 0) (u := 1) (v := (p : ℤ))
    odd_one hp_odd (by norm_num [val_twoRatUnit]) (by simp)]
  have hexp : (((1 : ℤ) - 1) / 2) * (((p : ℤ) - 1) / 2) +
      1 * (((p : ℤ) ^ 2 - 1) / 8) + 0 * (((1 : ℤ) ^ 2 - 1) / 8) =
      (((p ^ 2 - 1) / 8 : ℕ) : ℤ) := by
    have hp1 : 1 ≤ p ^ 2 := Nat.one_le_pow 2 p hp_prime.pos
    have hsub : ((p ^ 2 - 1 : ℕ) : ℤ) = (p : ℤ) ^ 2 - 1 := by
      rw [Nat.cast_sub hp1, Nat.cast_pow, Nat.cast_one]
    have hdiv : (((p ^ 2 - 1) / 8 : ℕ) : ℤ) = ((p : ℤ) ^ 2 - 1) / 8 := by
      rw [← hsub]
      exact (Int.natCast_ediv (p ^ 2 - 1) 8).symm
    omega
  rw [hexp, zpow_natCast]

/-- For any odd natural number $n$, $(-1)^{(n^2 - 1) / 8}$ coincides with $\chi_8(n)$ in
$\mathbb{Z}$. -/
theorem coe_neg_one_pow_sq_sub_one_div_eight {n : ℕ} (hn : Odd n) :
    (((-1 : ℤˣ) ^ ((n ^ 2 - 1) / 8) : ℤˣ) : ℤ) = ZMod.χ₈ n := by
  have hn_int : Odd (n : ℤ) := by
    obtain ⟨k, hk⟩ := hn
    exact ⟨k, by exact_mod_cast hk⟩
  have hu2 : IsUnit ((n : ℤ) : ℤ_[2]) := PadicInt.isUnit_intCast_iff.mpr fun hdvd ↦
    Int.not_even_iff_odd.mpr hn_int (even_iff_two_dvd.mpr hdvd)
  have h1 : 1 ≤ n ^ 2 := Nat.one_le_pow 2 n hn.pos
  have hdiv : (((n ^ 2 - 1) / 8 : ℕ) : ℤ) = ((n : ℤ) ^ 2 - 1) / 8 := by
    have hsub : ((n ^ 2 - 1 : ℕ) : ℤ) = (n : ℤ) ^ 2 - 1 := by
      rw [Nat.cast_sub h1, Nat.cast_pow, Nat.cast_one]
    omega
  have hpow : (-1 : ℤˣ) ^ ((n ^ 2 - 1) / 8) = (-1 : ℤˣ) ^ TauCeti.serreOmega hu2.unit := by
    rw [serreOmega_intCast hn_int hu2.unit_spec, ← hdiv, uzpow_intCast, zpow_natCast]
  rw [hpow, TauCeti.coe_neg_one_uzpow_serreOmega, hu2.unit_spec, map_intCast, Int.cast_natCast]

/-- Integer-cast form $(2, p)_2 = \chi_8(p)$ for every odd prime $p \neq 2$. -/
theorem coe_ratDyadicHilbert_two_oddPrime (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) :
    ((ratDyadicHilbert twoRatUnit (primeRatUnit p) : ℤˣ) : ℤ) = ZMod.χ₈ p := by
  rw [ratDyadicHilbert_two_oddPrime p hp]
  exact coe_neg_one_pow_sq_sub_one_div_eight ((Fact.out : p.Prime).odd_of_ne_two hp)

/-- $(p, q)_2 = (-1)^{((p - 1) / 2)((q - 1) / 2)}$ for all odd primes $p, q \neq 2$. -/
theorem ratDyadicHilbert_oddPrime_oddPrime (p q : ℕ) [Fact p.Prime] [Fact q.Prime]
    (hp : p ≠ 2) (hq : q ≠ 2) :
    ratDyadicHilbert (primeRatUnit p) (primeRatUnit q) =
      (-1 : ℤˣ) ^ (((p - 1) / 2) * ((q - 1) / 2)) := by
  have hp_prime : p.Prime := Fact.out
  have hq_prime : q.Prime := Fact.out
  have hp_odd : Odd (p : ℤ) := by
    obtain ⟨k, hk⟩ := hp_prime.odd_of_ne_two hp
    exact ⟨k, by exact_mod_cast hk⟩
  have hq_odd : Odd (q : ℤ) := by
    obtain ⟨k, hk⟩ := hq_prime.odd_of_ne_two hq
    exact ⟨k, by exact_mod_cast hk⟩
  rw [ratDyadicHilbert_two_zpow_mul_odd_int (j := 0) (k := 0) (u := (p : ℤ)) (v := (q : ℤ))
    hp_odd hq_odd (by simp) (by simp)]
  have hexp : (((p : ℤ) - 1) / 2) * (((q : ℤ) - 1) / 2) +
      0 * (((q : ℤ) ^ 2 - 1) / 8) + 0 * (((p : ℤ) ^ 2 - 1) / 8) =
      ((((p - 1) / 2) * ((q - 1) / 2) : ℕ) : ℤ) := by
    have hp1 : 1 ≤ p := hp_prime.pos
    have hq1 : 1 ≤ q := hq_prime.pos
    have h1 : (((p - 1) / 2 : ℕ) : ℤ) = ((p : ℤ) - 1) / 2 := by omega
    have h2 : (((q - 1) / 2 : ℕ) : ℤ) = ((q : ℤ) - 1) / 2 := by omega
    rw [Nat.cast_mul, h1, h2]
    ring
  rw [hexp, zpow_natCast]

/-- If $a, b \in \mathbb{Q}^\times$ have numerators and denominators coprime to $p$, then
$\partial_p(a, b) = 1$ in $(\mathbb{Z} / p\mathbb{Z})^\times$. -/
theorem ratTameSymbol_units_eq_one (p : ℕ) [Fact p.Prime] {a b : ℚˣ}
    (ha_num : ¬ (p : ℤ) ∣ (a : ℚ).num) (ha_den : ¬ p ∣ (a : ℚ).den)
    (hb_num : ¬ (p : ℤ) ∣ (b : ℚ).num) (hb_den : ¬ p ∣ (b : ℚ).den) :
    ratTameSymbol p a b = 1 := by
  have mk_unit {c : ℚˣ} (hnum : ¬ (p : ℤ) ∣ (c : ℚ).num) (hden : ¬ p ∣ (c : ℚ).den) :
      ∃ u : ℤ_[p]ˣ, Units.map (algebraMap ℤ_[p] ℚ_[p] : ℤ_[p] →* ℚ_[p]) u =
        Units.map (algebraMap ℚ ℚ_[p]).toMonoidHom c := by
    have hu_num : IsUnit ((c : ℚ).num : ℤ_[p]) := PadicInt.isUnit_intCast_iff.mpr hnum
    have hu_den : IsUnit (((c : ℚ).den : ℤ) : ℤ_[p]) :=
      PadicInt.isUnit_intCast_iff.mpr (by exact_mod_cast hden)
    let uden_inv : ℤ_[p]ˣ := (hu_den.unit)⁻¹
    refine ⟨hu_num.unit * uden_inv, ?_⟩
    ext
    have hrat : (c : ℚ) = ((c : ℚ).num : ℚ) / ((c : ℚ).den : ℚ) := ((c : ℚ).num_div_den).symm
    have hcast : (algebraMap ℚ ℚ_[p]) (c : ℚ) =
        ((c : ℚ).num : ℚ_[p]) * ((c : ℚ).den : ℚ_[p])⁻¹ := by
      conv_lhs => rw [eq_ratCast, hrat]
      rw [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast, div_eq_mul_inv]
    change (algebraMap ℤ_[p] ℚ_[p]) (hu_num.unit * uden_inv : ℤ_[p]) =
      (algebraMap ℚ ℚ_[p]) (c : ℚ)
    rw [hcast, map_mul]
    have h1 : (algebraMap ℤ_[p] ℚ_[p]) (hu_num.unit : ℤ_[p]) = ((c : ℚ).num : ℚ_[p]) := by
      rw [IsUnit.unit_spec]
      exact PadicInt.coe_intCast (c : ℚ).num
    have h2 : (algebraMap ℤ_[p] ℚ_[p]) (uden_inv : ℤ_[p]) = ((c : ℚ).den : ℚ_[p])⁻¹ := by
      have hd : (algebraMap ℤ_[p] ℚ_[p]) (hu_den.unit : ℤ_[p]) = ((c : ℚ).den : ℚ_[p]) := by
        rw [IsUnit.unit_spec]
        simp
      have hmul : (algebraMap ℤ_[p] ℚ_[p]) (hu_den.unit : ℤ_[p]) *
          (algebraMap ℤ_[p] ℚ_[p]) (uden_inv : ℤ_[p]) = 1 := by
        rw [← map_mul]
        change (algebraMap ℤ_[p] ℚ_[p]) ((hu_den.unit * (hu_den.unit)⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) = 1
        simp
      rw [hd] at hmul
      exact inv_eq_of_mul_eq_one_right hmul |>.symm
    rw [h1, h2]
  obtain ⟨ua, hua⟩ := mk_unit ha_num ha_den
  obtain ⟨ub, hub⟩ := mk_unit hb_num hb_den
  rw [ratTameSymbol_def, ← hua, ← hub, TauCeti.tameSymbol_units_map, map_one]

/-- When $a, b \in \mathbb{Q}^\times$ have numerators and denominators not divisible by $p$,
`ratOddHilbert p hp a b = 1`. -/
theorem ratOddHilbert_units_eq_one (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) {a b : ℚˣ}
    (ha_num : ¬ (p : ℤ) ∣ (a : ℚ).num) (ha_den : ¬ p ∣ (a : ℚ).den)
    (hb_num : ¬ (p : ℤ) ∣ (b : ℚ).num) (hb_den : ¬ p ∣ (b : ℚ).den) :
    ratOddHilbert p hp a b = 1 := by
  rw [ratOddHilbert_def, ratTameSymbol_units_eq_one p ha_num ha_den hb_num hb_den, map_one]

/-- Evaluation of $\partial_p(n, p)$ for an integer $n \in \mathbb{Z}$ not divisible by $p$:
$\partial_p(n, p) = (n \bmod p) \in (\mathbb{Z} / p\mathbb{Z})^\times$. -/
theorem val_ratTameSymbol_int_prime (p : ℕ) [Fact p.Prime] {n : ℤ} (hn : ¬ (p : ℤ) ∣ n)
    (hn0 : (n : ℚ) ≠ 0) :
    (ratTameSymbol p (Units.mk0 (n : ℚ) hn0) (primeRatUnit p) : ZMod p) = (n : ZMod p) := by
  rw [ratTameSymbol_def]
  have hun : IsUnit (n : ℤ_[p]) := PadicInt.isUnit_intCast_iff.mpr hn
  let un_p : ℚ_[p]ˣ :=
    Units.map (algebraMap ℚ ℚ_[p]).toMonoidHom (Units.mk0 (n : ℚ) hn0)
  let up_p : ℚ_[p]ˣ :=
    Units.map (algebraMap ℚ ℚ_[p]).toMonoidHom (primeRatUnit p)
  have ha : (un_p : ℚ_[p]) = (p : ℚ_[p]) ^ (0 : ℤ) * (hun.unit : ℤ_[p]) := by
    change (algebraMap ℚ ℚ_[p]) (n : ℚ) = (p : ℚ_[p]) ^ (0 : ℤ) * (hun.unit : ℤ_[p])
    rw [eq_ratCast, Rat.cast_intCast, zpow_zero, one_mul, IsUnit.unit_spec, PadicInt.coe_intCast]
  have hb : (up_p : ℚ_[p]) = (p : ℚ_[p]) ^ (1 : ℤ) * ((1 : ℤ_[p]ˣ) : ℤ_[p]) := by
    change (algebraMap ℚ ℚ_[p]) (p : ℚ) = (p : ℚ_[p]) ^ (1 : ℤ) * ((1 : ℤ_[p]ˣ) : ℤ_[p])
    rw [eq_ratCast, Rat.cast_natCast, zpow_one, Units.val_one, PadicInt.coe_one, mul_one]
  change (Units.map (PadicInt.residueField (p := p) : IsLocalRing.ResidueField ℤ_[p] →* ZMod p)
    (TauCeti.tameSymbol ℤ_[p] ℚ_[p] un_p up_p) : ZMod p) = (n : ZMod p)
  rw [tameSymbol_padic_eq_formula p ha hb]
  simp [IsUnit.unit_spec]

/-- **Legendre-symbol evaluation**: for every odd prime $p \neq 2$ and every integer $n \in
\mathbb{Z}$ with $p \nmid n$, $(n, p)_p = (n / p)$ as integers. -/
theorem coe_ratOddHilbert_int_prime (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) {n : ℤ}
    (hn : ¬ (p : ℤ) ∣ n) (hn0 : (n : ℚ) ≠ 0) :
    ((ratOddHilbert p hp (Units.mk0 (n : ℚ) hn0) (primeRatUnit p) : ℤˣ) : ℤ) =
      legendreSym p n := by
  rw [ratOddHilbert_eq_quadraticChar_tameSymbol, MulChar.coe_toUnitHom,
    val_ratTameSymbol_int_prime p hn hn0, legendreSym]

/-- $(-1, p)_p = (-1)^{(p - 1) / 2}$ for every odd prime $p \neq 2$. -/
theorem ratOddHilbert_neg_one_self (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) :
    ratOddHilbert p hp (-1) (primeRatUnit p) = (-1 : ℤˣ) ^ ((p - 1) / 2) := by
  have hp_prime : p.Prime := Fact.out
  obtain ⟨k, hk⟩ := hp_prime.odd_of_ne_two hp
  have hndvd : ¬ (p : ℤ) ∣ (-1 : ℤ) := by
    rw [dvd_neg]
    exact_mod_cast hp_prime.not_dvd_one
  have hm1 : (-1 : ℚˣ) = Units.mk0 ((-1 : ℤ) : ℚ) (by norm_num) := by
    ext
    norm_num
  apply Units.ext
  rw [hm1, coe_ratOddHilbert_int_prime p hp hndvd, legendreSym.at_neg_one hp,
    ZMod.χ₄_eq_neg_one_pow (Nat.odd_iff.mp (hp_prime.odd_of_ne_two hp)),
    Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]
  congr 1
  omega

/-- $(2, p)_p = (-1)^{(p^2 - 1) / 8}$ for every odd prime $p \neq 2$. -/
theorem ratOddHilbert_two_self (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) :
    ratOddHilbert p hp twoRatUnit (primeRatUnit p) = (-1 : ℤˣ) ^ ((p ^ 2 - 1) / 8) := by
  have hp_prime : p.Prime := Fact.out
  have hndvd : ¬ (p : ℤ) ∣ (2 : ℤ) := fun hdvd ↦
    hp ((Nat.dvd_prime Nat.prime_two).mp (Int.ofNat_dvd.mp hdvd) |>.resolve_left hp_prime.ne_one)
  have h2 : twoRatUnit = Units.mk0 ((2 : ℤ) : ℚ) two_ne_zero := by
    ext
    norm_num [val_twoRatUnit]
  apply Units.ext
  rw [h2, coe_ratOddHilbert_int_prime p hp hndvd, legendreSym.at_two hp,
    coe_neg_one_pow_sq_sub_one_div_eight (hp_prime.odd_of_ne_two hp)]

/-- Integer-cast form $(2, p)_p = \chi_8(p)$ for every odd prime $p \neq 2$. -/
theorem coe_ratOddHilbert_two_self (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) :
    ((ratOddHilbert p hp twoRatUnit (primeRatUnit p) : ℤˣ) : ℤ) = ZMod.χ₈ p := by
  rw [ratOddHilbert_two_self p hp]
  exact coe_neg_one_pow_sq_sub_one_div_eight ((Fact.out : p.Prime).odd_of_ne_two hp)

/-- For distinct primes $q \neq p$ with $p \neq 2$, $(q, p)_p = (q / p)$ (Legendre symbol). -/
theorem coe_ratOddHilbert_prime_self (p q : ℕ) [Fact p.Prime] [Fact q.Prime]
    (hp : p ≠ 2) (hpq : q ≠ p) :
    ((ratOddHilbert p hp (primeRatUnit q) (primeRatUnit p) : ℤˣ) : ℤ) = legendreSym p q := by
  have hp_prime : p.Prime := Fact.out
  have hq_prime : q.Prime := Fact.out
  have hndvd : ¬ (p : ℤ) ∣ (q : ℤ) := fun hdvd ↦
    hpq ((Nat.dvd_prime hq_prime).mp (Int.ofNat_dvd.mp hdvd)
      |>.resolve_left hp_prime.ne_one).symm
  have hq_unit : primeRatUnit q =
      Units.mk0 (((q : ℤ) : ℚ)) (Nat.cast_ne_zero.mpr hq_prime.ne_zero) := by
    ext
    simp
  rw [hq_unit, coe_ratOddHilbert_int_prime p hp hndvd]

/-- `ratRealHilbertK2Hom` is surjective onto $\mathbb{Z}^\times$. -/
theorem ratRealHilbertK2Hom_surjective : Function.Surjective ratRealHilbertK2Hom := fun ε ↦ by
  rcases Int.units_eq_one_or ε with rfl | rfl
  · exact ⟨1, map_one ratRealHilbertK2Hom⟩
  · exact ⟨Multiplicative.ofAdd (MilnorKTheory.symbol₂ (-1) (-1)),
      by simp [ratRealHilbert_neg_one_neg_one]⟩

/-- `ratDyadicHilbertK2Hom` is surjective onto $\mathbb{Z}^\times$. -/
theorem ratDyadicHilbertK2Hom_surjective : Function.Surjective ratDyadicHilbertK2Hom := fun ε ↦ by
  rcases Int.units_eq_one_or ε with rfl | rfl
  · exact ⟨1, map_one ratDyadicHilbertK2Hom⟩
  · exact ⟨Multiplicative.ofAdd (MilnorKTheory.symbol₂ (-1) (-1)),
      by simp [ratDyadicHilbert_neg_one_neg_one]⟩

/-- For every odd prime $p \neq 2$, `ratOddHilbertK2Hom p hp` is surjective onto
$\mathbb{Z}^\times$. -/
theorem ratOddHilbertK2Hom_surjective (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) :
    Function.Surjective (ratOddHilbertK2Hom p hp) := fun ε ↦ by
  rcases Int.units_eq_one_or ε with rfl | rfl
  · exact ⟨1, map_one (ratOddHilbertK2Hom p hp)⟩
  · have hchar : ringChar (ZMod p) ≠ 2 := by
      rw [ZMod.ringChar_zmod_n]
      exact hp
    obtain ⟨x, hx⟩ := FiniteField.exists_nonsquare hchar
    have hx0 : x ≠ 0 := fun h0 ↦ hx (h0 ▸ IsSquare.zero)
    have hval0 : x.val ≠ 0 := fun h0 ↦ hx0 (by rw [← ZMod.natCast_zmod_val x, h0, Nat.cast_zero])
    have hndvd : ¬ (p : ℤ) ∣ (x.val : ℤ) := fun hdvd ↦
      Nat.not_lt.mpr (Nat.le_of_dvd (Nat.pos_of_ne_zero hval0) (Int.ofNat_dvd.mp hdvd))
        (ZMod.val_lt x)
    let u : ℚˣ := Units.mk0 (((x.val : ℤ) : ℚ)) (by exact_mod_cast hval0)
    refine ⟨Multiplicative.ofAdd (MilnorKTheory.symbol₂ u (primeRatUnit p)), ?_⟩
    rw [ratOddHilbertK2Hom_ofAdd_symbol₂]
    apply Units.ext
    rw [coe_ratOddHilbert_int_prime p hp hndvd, legendreSym]
    simp only [Int.cast_natCast, ZMod.natCast_zmod_val, Units.val_neg, Units.val_one]
    exact quadraticChar_neg_one_iff_not_isSquare.mpr hx

/-- For every $a, b \in \mathbb{Q}^\times$, $\partial_p(a, b) = 1$ for all but finitely many odd
primes $p$. -/
theorem finite_mulSupport_ratTameSymbol (a b : ℚˣ) :
    {p : {p : ℕ // p.Prime ∧ p ≠ 2} | @ratTameSymbol p.1 ⟨p.2.1⟩ a b ≠ 1}.Finite := by
  let N : ℕ := (a : ℚ).num.natAbs * (a : ℚ).den * (b : ℚ).num.natAbs * (b : ℚ).den
  have hN0 : N ≠ 0 := mul_ne_zero
    (mul_ne_zero
      (mul_ne_zero (Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr a.ne_zero)) (a : ℚ).den_nz)
      (Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr b.ne_zero)))
    (b : ℚ).den_nz
  refine (N.primeFactors.finite_toSet.preimage Subtype.val_injective.injOn).subset fun p hp ↦ ?_
  by_contra hnot
  have hndvdN : ¬ p.1 ∣ N := fun hdvd ↦ hnot (Nat.mem_primeFactors.mpr ⟨p.2.1, hdvd, hN0⟩)
  have ha_num : ¬ (p.1 : ℤ) ∣ (a : ℚ).num := fun hd ↦ hndvdN
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (Int.ofNat_dvd_left.mp hd) _) _) _)
  have ha_den : ¬ p.1 ∣ (a : ℚ).den := fun hd ↦ hndvdN
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd _) _) _)
  have hb_num : ¬ (p.1 : ℤ) ∣ (b : ℚ).num := fun hd ↦ hndvdN
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Int.ofNat_dvd_left.mp hd) _) _)
  have hb_den : ¬ p.1 ∣ (b : ℚ).den := fun hd ↦ hndvdN (dvd_mul_of_dvd_right hd _)
  exact hp (@ratTameSymbol_units_eq_one p.1 ⟨p.2.1⟩ a b ha_num ha_den hb_num hb_den)

/-- **Finite multiplicative support of the odd-prime Hilbert symbols** on $\mathbb{Q}^\times$: for
every $a, b \in \mathbb{Q}^\times$, $(a, b)_p = 1$ for all but finitely many odd primes $p$. -/
theorem finite_mulSupport_ratOddHilbert (a b : ℚˣ) :
    {p : {p : ℕ // p.Prime ∧ p ≠ 2} | @ratOddHilbert p.1 ⟨p.2.1⟩ p.2.2 a b ≠ 1}.Finite := by
  refine (finite_mulSupport_ratTameSymbol a b).subset fun p hp htame ↦ hp ?_
  have : Fact p.1.Prime := ⟨p.2.1⟩
  rw [ratOddHilbert_def, htame, map_one]

/-- **Finite multiplicative support on $K_2^{\mathrm{M}}(\mathbb{Q})$**: for every element
$x \in K_2^{\mathrm{M}}(\mathbb{Q})$, `ratOddHilbertK2Hom` evaluates to $1$ at all but finitely
many odd primes $p$. -/
theorem finite_mulSupport_ratOddHilbertK2Hom (x : MilnorKTheory.MilnorKGroup ℚ 2) :
    {p : {p : ℕ // p.Prime ∧ p ≠ 2} |
      @ratOddHilbertK2Hom p.1 ⟨p.2.1⟩ p.2.2 (Multiplicative.ofAdd x) ≠ 1}.Finite := by
  have hmem : x ∈ AddSubgroup.closure
      (Set.range fun uv : ℚˣ × ℚˣ ↦ MilnorKTheory.symbol₂ uv.1 uv.2) := by
    rw [MilnorKTheory.span_symbol₂_eq_top]
    trivial
  induction hmem using AddSubgroup.closure_induction with
  | mem y hy =>
    obtain ⟨⟨a, b⟩, rfl⟩ := hy
    refine (finite_mulSupport_ratOddHilbert a b).subset fun p hp ↦ ?_
    change @ratOddHilbertK2Hom p.1 ⟨p.2.1⟩ p.2.2
      (Multiplicative.ofAdd (MilnorKTheory.symbol₂ a b)) ≠ 1 at hp
    rwa [@ratOddHilbertK2Hom_ofAdd_symbol₂ p.1 ⟨p.2.1⟩ p.2.2 a b] at hp
  | zero =>
    refine Set.finite_empty.subset fun p hp ↦ False.elim ?_
    change @ratOddHilbertK2Hom p.1 ⟨p.2.1⟩ p.2.2 (Multiplicative.ofAdd 0) ≠ 1 at hp
    exact hp (by rw [ofAdd_zero, map_one])
  | add y z _ _ ihy ihz =>
    refine (ihy.union ihz).subset fun p hp ↦ ?_
    by_contra hnot
    rw [Set.mem_union, not_or] at hnot
    have hy1 : @ratOddHilbertK2Hom p.1 ⟨p.2.1⟩ p.2.2 (Multiplicative.ofAdd y) = 1 :=
      not_ne_iff.mp hnot.1
    have hz1 : @ratOddHilbertK2Hom p.1 ⟨p.2.1⟩ p.2.2 (Multiplicative.ofAdd z) = 1 :=
      not_ne_iff.mp hnot.2
    exact hp (by rw [ofAdd_add, map_mul, hy1, hz1, mul_one])
  | neg y _ ihy =>
    refine ihy.subset fun p hp hy1 ↦ hp ?_
    rw [ofAdd_neg, map_inv, hy1, inv_one]


end NumberTheory.KTheory.RationalLocalSymbol
