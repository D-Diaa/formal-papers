module

public import PaperLib.NumberTheory.EtaleCohomology.IwasawaDescent.TamePrimeOrder
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.QuotSMulTop

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic.FinCases
import TauCeti.NumberTheory.Padics.PadicIntegers
import TauCeti.NumberTheory.Padics.RingHoms
import TauCeti.RingTheory.QuotSMulTop

/-!
# Noncentral Character Twists, Tower Coinvariant Bounds, and Concrete Witnesses

Building on `PaperLib.NumberTheory.EtaleCohomology.IwasawaDescent.TamePrimeOrder`, this module
establishes exact finite cardinalities and $\ell$-adic valuation bounds for noncentral character
twists along finite layers $G_n \cong \mathbb{Z} / p^n \mathbb{Z}$ of a $\mathbb{Z}_p$-tower when
$\ell \neq p$, together with Shapiro descent on induced layers, transition coherence and $O(1)$
stabilization from any fixed level $n_0$, concrete tame witnesses, and wild $\ell = p = 3$
sharpness counterexamples, following C. Soulé (1999), *Perfect forms and the Vandiver conjecture*,
J. Reine Angew. Math. **517**, 209–221 (§§1.1–1.2), J. Neukirch, A. Schmidt, and K. Wingberg
(2008), *Cohomology of Number Fields*, 2nd ed., Springer, Ch. VIII (§8.3) and Ch. X (§10.3), and
L. C. Washington (1997), *Introduction to Cyclotomic Fields*, 2nd ed., Springer, Ch. 16.

1. **Noncentral character-twist and root-of-unity quotients**: for characters
   $\chi, \psi : \mathbb{Z}/p^n\mathbb{Z} \to \mathbb{Z}_\ell^\times$, a nontrivial principal unit
   $u \in 1 + \ell \mathbb{Z}_\ell$ ($u \in 1 + 4\mathbb{Z}_2$ if $\ell = 2$), nonzero
   $i \in \mathbb{Z}$, and a finite free $\mathbb{Z}_\ell$-module $M$ of rank $r$, the difference
   $\delta = \chi(\gamma) - u^i \psi(\gamma)$ is nonzero with
   $|M / \delta M| = \ell^{r v_\ell(\delta)}$, equal to $\ell^{r v_\ell(u^i - 1)}$ when
   $\psi(\gamma) = \chi(\gamma)$ and $1$ otherwise, while nontrivial $p^n$-th root-of-unity twists
   give trivial quotients of order $1$.
2. **Exponential-in-$p^n$ tower bounds, Shapiro descent, and $O(1)$ stabilization**: level-$n$
   character-twist products satisfy $v_\ell(|Q_n|) \le (r v_\ell(u^i - 1)) p^n$, induced modules
   $M_n = (\mathbb{Z}/p^n\mathbb{Z} \to \mathbb{Z}_\ell^r)$ satisfy
   $v_\ell(|M_n / (1 - u^{i p^n}) M_n|) = (r v_\ell(u^i - 1)) p^n$ with $G_n$-coinvariants
   canonically isomorphic to the base module, and inflating along $G_n \twoheadrightarrow G_{n_0}$
   leaves `reynoldsProj`, invariants, coinvariants, and their valuations constant in $n$.
3. **Concrete tame witnesses and equal-prime wild sharpness**: explicit witnesses at
   $(\ell, p) = (5, 3)$, $(3, 2)$, and $(2, 3)$, paired with $\mathbb{Z}/9\mathbb{Z}$ splitting
   failure and unbounded wild valuations $v_3(4^{3^n} - 1) = n + 1$ and $r(n + 1)3^n$ at
   $\ell = p = 3$.

## Main declarations

* `EtaleCohomology.TowerDescent.twistDiffScalar`,
  `EtaleCohomology.TowerDescent.twistDiffScalar_ne_zero`,
  `EtaleCohomology.TowerDescent.natCard_quotSMulTop_twistDiffScalar`,
  `EtaleCohomology.TowerDescent.padicValNat_natCard_quotSMulTop_twistDiffScalar_le`,
  `EtaleCohomology.TowerDescent.natCard_quotSMulTop_rootOfUnity_twist_eq_one`: exact cardinalities
  and bounds for character-twisted and root-of-unity free $\mathbb{Z}_\ell$-module quotients.
* `EtaleCohomology.TowerDescent.padicValNat_natCard_pi_twistDiffScalar_le_mul_pow`,
  `EtaleCohomology.TowerDescent.padicValNat_natCard_level_free_pow_twist_eq_mul_pow`,
  `EtaleCohomology.TowerDescent.inducedLevelCoinvariantsEquiv`,
  `EtaleCohomology.TowerDescent.reynoldsProj_comp_surjective`,
  `EtaleCohomology.TowerDescent.padicValNat_natCard_coinvariants_comp_towerCastHom_eq`:
  exponential-in-$p^n$ bounds, Shapiro descent, and $O(1)$ level-$n_0$ stabilization.
* `EtaleCohomology.TowerDescent.witness_five_three_valuation_eq_one`,
  `EtaleCohomology.TowerDescent.witness_five_three_rank_two_splitting`,
  `EtaleCohomology.TowerDescent.witness_three_two_swap_nontrivial_splitting`,
  `EtaleCohomology.TowerDescent.witness_two_three_dyadic_valuation_eq_two`,
  `EtaleCohomology.TowerDescent.counterexample_three_zmod_nine_not_isCompl`,
  `EtaleCohomology.TowerDescent.counterexample_three_wild_valuation_unbounded`: concrete tame
  witnesses and wild $\ell = p = 3$ sharpness counterexamples.
-/

@[expose] public section

namespace EtaleCohomology.TowerDescent

/-! ### 1. Noncentral Character Twists on Finite Free Modules -/

section TwistedQuotientCard

private lemma valuation_eq_of_associated {ℓ : ℕ} [Fact ℓ.Prime] {a b : ℤ_[ℓ]}
    (hab : Associated a b) : a.valuation = b.valuation := by
  obtain ⟨u, rfl⟩ := hab
  rcases eq_or_ne a 0 with rfl | ha
  · rw [zero_mul]
  · have hb : a * (u : ℤ_[ℓ]) ≠ 0 := mul_ne_zero ha u.ne_zero
    have hle1 : (a * (u : ℤ_[ℓ])).valuation ≤ a.valuation := by
      rw [← PadicInt.mem_span_pow_iff_le_valuation a ha,
        ← PadicInt.span_singleton_eq_span_pow_valuation hb,
        Ideal.span_singleton_mul_right_unit u.isUnit]
      exact Ideal.mem_span_singleton_self a
    have hle2 : a.valuation ≤ (a * (u : ℤ_[ℓ])).valuation := by
      rw [← PadicInt.mem_span_pow_iff_le_valuation (a * (u : ℤ_[ℓ])) hb,
        ← PadicInt.span_singleton_eq_span_pow_valuation ha,
        ← Ideal.span_singleton_mul_right_unit u.isUnit]
      exact Ideal.mem_span_singleton_self (a * (u : ℤ_[ℓ]))
    exact le_antisymm hle2 hle1

private lemma dvd_zpow_sub_one_of_dvd_sub_one {ℓ : ℕ} [Fact ℓ.Prime] {u : ℤ_[ℓ]ˣ}
    (hu₁ : (ℓ : ℤ_[ℓ]) ∣ (u : ℤ_[ℓ]) - 1) (i : ℤ) :
    (ℓ : ℤ_[ℓ]) ∣ ((u ^ i : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) - 1 := by
  have hpow_dvd : ∀ j : ℕ, (ℓ : ℤ_[ℓ]) ∣ (u : ℤ_[ℓ]) ^ j - 1 := fun j ↦ by
    refine hu₁.trans ⟨∑ r ∈ Finset.range j, (u : ℤ_[ℓ]) ^ r, ?_⟩
    rw [mul_comm, geom_sum_mul]
  rcases Int.natAbs_eq i with hpos | hneg
  · rw [hpos, zpow_natCast, Units.val_pow_eq_pow_val]
    exact hpow_dvd i.natAbs
  · rw [hneg, zpow_neg, zpow_natCast]
    set w : ℤ_[ℓ]ˣ := u ^ i.natAbs
    have hd : (ℓ : ℤ_[ℓ]) ∣ (w : ℤ_[ℓ]) - 1 := by
      rw [Units.val_pow_eq_pow_val]
      exact hpow_dvd i.natAbs
    have hinv : (((w⁻¹ : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) - 1) = ((w : ℤ_[ℓ]) - 1) * -((w⁻¹ : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) := by
      rw [mul_neg, sub_mul, one_mul, Units.mul_inv]
      ring
    rw [hinv]
    exact hd.mul_right _

private lemma multiplicative_zmod_pow_card_eq_one {p n : ℕ}
    (γ : Multiplicative (ZMod (p ^ n))) : γ ^ (p ^ n) = 1 := by
  apply Multiplicative.toAdd.injective
  rw [toAdd_pow, toAdd_one, nsmul_eq_mul, CharP.cast_eq_zero (ZMod (p ^ n)) (p ^ n), zero_mul]

/-- The twisted scalar difference $\delta = \chi(\gamma) - u^i \psi(\gamma) \in \mathbb{Z}_\ell$
governing the quotient $M / (\chi(\gamma) - u^i \psi(\gamma)) M$ under a base character $\chi$
and twist $u^i \psi$. -/
noncomputable def twistDiffScalar {ℓ : ℕ} [Fact ℓ.Prime] {G : Type*} [Group G]
    (χ ψ : G →* ℤ_[ℓ]ˣ) (γ : G) (u : ℤ_[ℓ]ˣ) (i : ℤ) : ℤ_[ℓ] :=
  (χ γ : ℤ_[ℓ]) - ((u ^ i * ψ γ : ℤ_[ℓ]ˣ) : ℤ_[ℓ])

/-- Definitional expansion of `twistDiffScalar`. -/
theorem twistDiffScalar_def {ℓ : ℕ} [Fact ℓ.Prime] {G : Type*} [Group G]
    (χ ψ : G →* ℤ_[ℓ]ˣ) (γ : G) (u : ℤ_[ℓ]ˣ) (i : ℤ) :
    twistDiffScalar χ ψ γ u i = (χ γ : ℤ_[ℓ]) - ((u ^ i * ψ γ : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) :=
  rfl

private lemma twistDiffScalar_eq_mul {ℓ : ℕ} [Fact ℓ.Prime] {G : Type*} [Group G]
    (χ ψ : G →* ℤ_[ℓ]ˣ) (γ : G) (u : ℤ_[ℓ]ˣ) (i : ℤ) :
    twistDiffScalar χ ψ γ u i =
      -((χ γ : ℤ_[ℓ]) * (((u ^ i * ((χ γ)⁻¹ * ψ γ) : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) - 1)) := by
  rw [twistDiffScalar_def, Units.val_mul, Units.val_mul]
  calc
    (χ γ : ℤ_[ℓ]) - (u ^ i : ℤ_[ℓ]ˣ) * (ψ γ : ℤ_[ℓ]) =
        (χ γ : ℤ_[ℓ]) -
          (u ^ i : ℤ_[ℓ]ˣ) * (((χ γ : ℤ_[ℓ]) * ((χ γ)⁻¹ : ℤ_[ℓ]ˣ)) * (ψ γ : ℤ_[ℓ])) := by
          rw [Units.mul_inv, one_mul]
    _ = -((χ γ : ℤ_[ℓ]) * ((u ^ i : ℤ_[ℓ]ˣ) * (((χ γ)⁻¹ : ℤ_[ℓ]ˣ) * (ψ γ : ℤ_[ℓ])) - 1)) := by
          ring

/-- For distinct primes $\ell \neq p$, $u \in 1 + \ell\mathbb{Z}_\ell$ ($u \in 1 + 4\mathbb{Z}_2$
if $\ell = 2$), $u \neq 1$, and $i \neq 0$, the twisted difference
$\chi(\gamma) - u^i \psi(\gamma)$ on $G_n = \mathrm{Multiplicative}(\mathbb{Z}/p^n\mathbb{Z})$
is always nonzero. -/
theorem twistDiffScalar_ne_zero {ℓ p n : ℕ} [Fact ℓ.Prime] [Fact p.Prime]
    (χ ψ : Multiplicative (ZMod (p ^ n)) →* ℤ_[ℓ]ˣ) (γ : Multiplicative (ZMod (p ^ n)))
    {u : ℤ_[ℓ]ˣ} (hu₁ : (ℓ : ℤ_[ℓ]) ∣ (u : ℤ_[ℓ]) - 1)
    (hu₂ : ℓ = 2 → (4 : ℤ_[ℓ]) ∣ (u : ℤ_[ℓ]) - 1) (hu_ne : u ≠ 1)
    {i : ℤ} (hi : i ≠ 0) :
    twistDiffScalar χ ψ γ u i ≠ 0 := by
  intro h0
  have heq : χ γ = u ^ i * ψ γ := Units.ext (sub_eq_zero.mp h0)
  have hpow : (χ γ) ^ (p ^ n) = (u ^ i) ^ (p ^ n) * (ψ γ) ^ (p ^ n) := by
    rw [heq, mul_pow]
  have hχ1 : (χ γ) ^ (p ^ n) = 1 := by
    rw [← map_pow, multiplicative_zmod_pow_card_eq_one, map_one]
  have hψ1 : (ψ γ) ^ (p ^ n) = 1 := by
    rw [← map_pow, multiplicative_zmod_pow_card_eq_one, map_one]
  have hu_pow : u ^ (i * (p : ℤ) ^ n) = 1 := by
    rw [hχ1, hψ1, mul_one, ← zpow_natCast, ← zpow_mul, Nat.cast_pow] at hpow
    exact hpow.symm
  have hp0 : (p : ℤ) ^ n ≠ 0 := pow_ne_zero n (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  exact padicInt_zpow_ne_one hu₁ hu₂ hu_ne (mul_ne_zero hi hp0) hu_pow

/-- When $\psi(\gamma) = \chi(\gamma)$, the $\ell$-adic valuation of
$\chi(\gamma) - u^i \psi(\gamma)$ equals $v_\ell(u^i - 1)$. -/
theorem valuation_twistDiffScalar_of_eq {ℓ : ℕ} [Fact ℓ.Prime] {G : Type*} [Group G]
    (χ ψ : G →* ℤ_[ℓ]ˣ) (γ : G) (u : ℤ_[ℓ]ˣ) (i : ℤ) (heq : ψ γ = χ γ) :
    (twistDiffScalar χ ψ γ u i).valuation = (((u ^ i : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) - 1).valuation := by
  have hassoc : Associated (twistDiffScalar χ ψ γ u i) (((u ^ i : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) - 1) := by
    refine Associated.symm ⟨-(χ γ), ?_⟩
    rw [twistDiffScalar_def, heq, Units.val_mul, Units.val_neg]
    ring
  exact valuation_eq_of_associated hassoc

/-- When $\ell \neq p$ and $\psi(\gamma) \neq \chi(\gamma)$ on
$G_n = \mathrm{Multiplicative}(\mathbb{Z}/p^n\mathbb{Z})$, the twisted difference
$\chi(\gamma) - u^i \psi(\gamma)$ is a unit in $\mathbb{Z}_\ell$. -/
theorem isUnit_twistDiffScalar_of_ne {ℓ p n : ℕ} [Fact ℓ.Prime] [Fact p.Prime] (hℓp : ℓ ≠ p)
    (χ ψ : Multiplicative (ZMod (p ^ n)) →* ℤ_[ℓ]ˣ) (γ : Multiplicative (ZMod (p ^ n)))
    {u : ℤ_[ℓ]ˣ} (hu₁ : (ℓ : ℤ_[ℓ]) ∣ (u : ℤ_[ℓ]) - 1) (i : ℤ) (hne : ψ γ ≠ χ γ) :
    IsUnit (twistDiffScalar χ ψ γ u i) := by
  rw [twistDiffScalar_eq_mul]
  refine IsUnit.neg ((χ γ).isUnit.mul ?_)
  set ω : ℤ_[ℓ]ˣ := (χ γ)⁻¹ * ψ γ
  have hω_ne : ω ≠ 1 := by
    intro h1
    apply hne
    have hmul : χ γ * ω = χ γ * 1 := congrArg (χ γ * ·) h1
    rwa [mul_inv_cancel_left, mul_one] at hmul
  have hω_pow : ω ^ (p ^ n) = 1 := by
    have h1 : (χ γ) ^ (p ^ n) = 1 := by
      rw [← map_pow, multiplicative_zmod_pow_card_eq_one, map_one]
    have h2 : (ψ γ) ^ (p ^ n) = 1 := by
      rw [← map_pow, multiplicative_zmod_pow_card_eq_one, map_one]
    rw [mul_pow, inv_pow, h1, h2, inv_one, one_mul]
  have huω : IsUnit ((ω : ℤ_[ℓ]) - 1) :=
    padicInt_isUnit_sub_one_of_pow_prime_pow_eq_one hℓp hω_pow hω_ne
  obtain ⟨z, hz⟩ := dvd_zpow_sub_one_of_dvd_sub_one hu₁ i
  have hui : ((u ^ i : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) = (ℓ : ℤ_[ℓ]) * z + 1 := sub_eq_iff_eq_add.mp hz
  have hdecomp : ((u ^ i * ω : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) - 1 =
      ((ω : ℤ_[ℓ]) - 1) * (1 + ↑huω.unit⁻¹ * ((ℓ : ℤ_[ℓ]) * (z * (ω : ℤ_[ℓ])))) := by
    rw [Units.val_mul]
    calc
      ((u ^ i : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) * (ω : ℤ_[ℓ]) - 1 =
          ((ω : ℤ_[ℓ]) - 1) + (ℓ : ℤ_[ℓ]) * (z * (ω : ℤ_[ℓ])) := by
            rw [hui]
            ring
      _ = ((ω : ℤ_[ℓ]) - 1) +
            (((ω : ℤ_[ℓ]) - 1) * ↑huω.unit⁻¹) * ((ℓ : ℤ_[ℓ]) * (z * (ω : ℤ_[ℓ]))) := by
            rw [IsUnit.mul_val_inv, one_mul]
      _ = ((ω : ℤ_[ℓ]) - 1) * (1 + ↑huω.unit⁻¹ * ((ℓ : ℤ_[ℓ]) * (z * (ω : ℤ_[ℓ])))) := by ring
  rw [hdecomp]
  exact huω.mul (PadicInt.isUnit_one_add_of_dvd ⟨↑huω.unit⁻¹ * (z * (ω : ℤ_[ℓ])), by ring⟩)

/-- When $\ell \neq p$ and $\psi(\gamma) \neq \chi(\gamma)$, the $\ell$-adic valuation of
$\chi(\gamma) - u^i \psi(\gamma)$ vanishes. -/
theorem valuation_twistDiffScalar_of_ne {ℓ p n : ℕ} [Fact ℓ.Prime] [Fact p.Prime] (hℓp : ℓ ≠ p)
    (χ ψ : Multiplicative (ZMod (p ^ n)) →* ℤ_[ℓ]ˣ) (γ : Multiplicative (ZMod (p ^ n)))
    {u : ℤ_[ℓ]ˣ} (hu₁ : (ℓ : ℤ_[ℓ]) ∣ (u : ℤ_[ℓ]) - 1) (i : ℤ) (hne : ψ γ ≠ χ γ) :
    (twistDiffScalar χ ψ γ u i).valuation = 0 :=
  PadicInt.valuation_eq_zero_of_isUnit (isUnit_twistDiffScalar_of_ne hℓp χ ψ γ hu₁ i hne)

/-- Uniform upper bound $v_\ell(\chi(\gamma) - u^i \psi(\gamma)) \le v_\ell(u^i - 1)$ across all
characters $\chi, \psi$ of $G_n = \mathrm{Multiplicative}(\mathbb{Z}/p^n\mathbb{Z})$. -/
theorem valuation_twistDiffScalar_le {ℓ p n : ℕ} [Fact ℓ.Prime] [Fact p.Prime] (hℓp : ℓ ≠ p)
    (χ ψ : Multiplicative (ZMod (p ^ n)) →* ℤ_[ℓ]ˣ) (γ : Multiplicative (ZMod (p ^ n)))
    {u : ℤ_[ℓ]ˣ} (hu₁ : (ℓ : ℤ_[ℓ]) ∣ (u : ℤ_[ℓ]) - 1) (i : ℤ) :
    (twistDiffScalar χ ψ γ u i).valuation ≤ (((u ^ i : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) - 1).valuation := by
  by_cases h : ψ γ = χ γ
  · rw [valuation_twistDiffScalar_of_eq χ ψ γ u i h]
  · rw [valuation_twistDiffScalar_of_ne hℓp χ ψ γ hu₁ i h]
    exact Nat.zero_le _

/-- **Exact finite cardinality**
$|M / (\chi(\gamma) - u^i \psi(\gamma)) M| = \ell^{r v_\ell(\delta)}$ for any finite free
$\mathbb{Z}_\ell$-module $M$ of rank $r$. -/
theorem natCard_quotSMulTop_twistDiffScalar {ℓ p n : ℕ} [Fact ℓ.Prime] [Fact p.Prime]
    (χ ψ : Multiplicative (ZMod (p ^ n)) →* ℤ_[ℓ]ˣ) (γ : Multiplicative (ZMod (p ^ n)))
    {u : ℤ_[ℓ]ˣ} (hu₁ : (ℓ : ℤ_[ℓ]) ∣ (u : ℤ_[ℓ]) - 1)
    (hu₂ : ℓ = 2 → (4 : ℤ_[ℓ]) ∣ (u : ℤ_[ℓ]) - 1) (hu_ne : u ≠ 1)
    {i : ℤ} (hi : i ≠ 0) (M : Type*) [AddCommGroup M] [Module ℤ_[ℓ] M]
    [Module.Free ℤ_[ℓ] M] [Module.Finite ℤ_[ℓ] M] :
    Nat.card (QuotSMulTop (twistDiffScalar χ ψ γ u i) M) =
      ℓ ^ (Module.finrank ℤ_[ℓ] M * (twistDiffScalar χ ψ γ u i).valuation) := by
  have hd : twistDiffScalar χ ψ γ u i ≠ 0 :=
    twistDiffScalar_ne_zero χ ψ γ hu₁ hu₂ hu_ne hi
  rw [QuotSMulTop.natCard_eq_pow_finrank, PadicInt.natCard_quotient_span hd, ← pow_mul, mul_comm]

/-- When $\psi(\gamma) = \chi(\gamma)$, $|M / \delta M| = \ell^{r v_\ell(u^i - 1)}$. -/
theorem natCard_quotSMulTop_twistDiffScalar_of_eq {ℓ p n : ℕ} [Fact ℓ.Prime] [Fact p.Prime]
    (χ ψ : Multiplicative (ZMod (p ^ n)) →* ℤ_[ℓ]ˣ) (γ : Multiplicative (ZMod (p ^ n)))
    {u : ℤ_[ℓ]ˣ} (hu₁ : (ℓ : ℤ_[ℓ]) ∣ (u : ℤ_[ℓ]) - 1)
    (hu₂ : ℓ = 2 → (4 : ℤ_[ℓ]) ∣ (u : ℤ_[ℓ]) - 1) (hu_ne : u ≠ 1)
    {i : ℤ} (hi : i ≠ 0) (heq : ψ γ = χ γ) (M : Type*) [AddCommGroup M] [Module ℤ_[ℓ] M]
    [Module.Free ℤ_[ℓ] M] [Module.Finite ℤ_[ℓ] M] :
    Nat.card (QuotSMulTop (twistDiffScalar χ ψ γ u i) M) =
      ℓ ^ (Module.finrank ℤ_[ℓ] M * (((u ^ i : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) - 1).valuation) := by
  rw [natCard_quotSMulTop_twistDiffScalar χ ψ γ hu₁ hu₂ hu_ne hi M,
    valuation_twistDiffScalar_of_eq χ ψ γ u i heq]

/-- When $\ell \neq p$ and $\psi(\gamma) \neq \chi(\gamma)$, the twisted quotient $M / \delta M$
is trivial of cardinality $1$. -/
theorem natCard_quotSMulTop_twistDiffScalar_of_ne {ℓ p n : ℕ} [Fact ℓ.Prime] [Fact p.Prime]
    (hℓp : ℓ ≠ p) (χ ψ : Multiplicative (ZMod (p ^ n)) →* ℤ_[ℓ]ˣ)
    (γ : Multiplicative (ZMod (p ^ n))) {u : ℤ_[ℓ]ˣ} (hu₁ : (ℓ : ℤ_[ℓ]) ∣ (u : ℤ_[ℓ]) - 1)
    (i : ℤ) (hne : ψ γ ≠ χ γ) (M : Type*) [AddCommGroup M] [Module ℤ_[ℓ] M] :
    Nat.card (QuotSMulTop (twistDiffScalar χ ψ γ u i) M) = 1 := by
  have hsub : Subsingleton (QuotSMulTop (twistDiffScalar χ ψ γ u i) M) :=
    QuotSMulTop.subsingleton_of_isUnit (isUnit_twistDiffScalar_of_ne hℓp χ ψ γ hu₁ i hne)
  exact Nat.card_unique

/-- Finiteness of $M / (\chi(\gamma) - u^i \psi(\gamma)) M$ for any finite free
$\mathbb{Z}_\ell$-module $M$. -/
theorem finite_quotSMulTop_twistDiffScalar {ℓ p n : ℕ} [Fact ℓ.Prime] [Fact p.Prime]
    (χ ψ : Multiplicative (ZMod (p ^ n)) →* ℤ_[ℓ]ˣ) (γ : Multiplicative (ZMod (p ^ n)))
    {u : ℤ_[ℓ]ˣ} (hu₁ : (ℓ : ℤ_[ℓ]) ∣ (u : ℤ_[ℓ]) - 1)
    (hu₂ : ℓ = 2 → (4 : ℤ_[ℓ]) ∣ (u : ℤ_[ℓ]) - 1) (hu_ne : u ≠ 1)
    {i : ℤ} (hi : i ≠ 0) (M : Type*) [AddCommGroup M] [Module ℤ_[ℓ] M]
    [Module.Free ℤ_[ℓ] M] [Module.Finite ℤ_[ℓ] M] :
    Finite (QuotSMulTop (twistDiffScalar χ ψ γ u i) M) := by
  refine Nat.finite_of_card_ne_zero ?_
  rw [natCard_quotSMulTop_twistDiffScalar χ ψ γ hu₁ hu₂ hu_ne hi M]
  exact pow_ne_zero _ (Fact.out : ℓ.Prime).ne_zero

/-- Uniform rank-times-valuation upper bound
$v_\ell(|M / (\chi(\gamma) - u^i \psi(\gamma)) M|) \le r \, v_\ell(u^i - 1)$ for any finite free
$\mathbb{Z}_\ell$-module $M$ of rank $r$. -/
theorem padicValNat_natCard_quotSMulTop_twistDiffScalar_le {ℓ p n : ℕ} [Fact ℓ.Prime]
    [Fact p.Prime] (hℓp : ℓ ≠ p)
    (χ ψ : Multiplicative (ZMod (p ^ n)) →* ℤ_[ℓ]ˣ) (γ : Multiplicative (ZMod (p ^ n)))
    {u : ℤ_[ℓ]ˣ} (hu₁ : (ℓ : ℤ_[ℓ]) ∣ (u : ℤ_[ℓ]) - 1)
    (hu₂ : ℓ = 2 → (4 : ℤ_[ℓ]) ∣ (u : ℤ_[ℓ]) - 1) (hu_ne : u ≠ 1)
    {i : ℤ} (hi : i ≠ 0) (M : Type*) [AddCommGroup M] [Module ℤ_[ℓ] M]
    [Module.Free ℤ_[ℓ] M] [Module.Finite ℤ_[ℓ] M] :
    padicValNat ℓ (Nat.card (QuotSMulTop (twistDiffScalar χ ψ γ u i) M)) ≤
      Module.finrank ℤ_[ℓ] M * (((u ^ i : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) - 1).valuation := by
  rw [natCard_quotSMulTop_twistDiffScalar χ ψ γ hu₁ hu₂ hu_ne hi M, Nat.padicValNat_def,
    Nat.multiplicity_prime_pow]
  exact Nat.mul_le_mul_left _ (valuation_twistDiffScalar_le hℓp χ ψ γ hu₁ i)

/-- **Root-of-unity twist collapse**: if $\zeta \in \mathbb{Z}_\ell^\times$ is a $p^n$-th root of
unity ($\zeta^{p^n} = 1$) with $\ell \neq p$ and $\zeta \psi(\gamma) \neq \chi(\gamma)$, then the
quotient $M / (\chi(\gamma) - \zeta \psi(\gamma)) M$ has exact cardinality $1$. -/
theorem natCard_quotSMulTop_rootOfUnity_twist_eq_one {ℓ p n : ℕ} [Fact ℓ.Prime] [Fact p.Prime]
    (hℓp : ℓ ≠ p) (χ ψ : Multiplicative (ZMod (p ^ n)) →* ℤ_[ℓ]ˣ)
    (γ : Multiplicative (ZMod (p ^ n))) {ζ : ℤ_[ℓ]ˣ} (hζ : ζ ^ (p ^ n) = 1)
    (hne : ζ * ψ γ ≠ χ γ) (M : Type*) [AddCommGroup M] [Module ℤ_[ℓ] M] :
    Nat.card (QuotSMulTop ((χ γ : ℤ_[ℓ]) - ((ζ * ψ γ : ℤ_[ℓ]ˣ) : ℤ_[ℓ])) M) = 1 := by
  set η : ℤ_[ℓ]ˣ := (χ γ)⁻¹ * (ζ * ψ γ)
  have hη_ne : η ≠ 1 := by
    intro h1
    apply hne
    have hmul : χ γ * η = χ γ * 1 := congrArg (χ γ * ·) h1
    rwa [mul_inv_cancel_left, mul_one] at hmul
  have hη_pow : η ^ (p ^ n) = 1 := by
    have h1 : (χ γ) ^ (p ^ n) = 1 := by
      rw [← map_pow, multiplicative_zmod_pow_card_eq_one, map_one]
    have h2 : (ψ γ) ^ (p ^ n) = 1 := by
      rw [← map_pow, multiplicative_zmod_pow_card_eq_one, map_one]
    rw [mul_pow, mul_pow, inv_pow, h1, hζ, h2, inv_one, one_mul, one_mul]
  have huη : IsUnit ((η : ℤ_[ℓ]) - 1) :=
    padicInt_isUnit_sub_one_of_pow_prime_pow_eq_one hℓp hη_pow hη_ne
  have hfac : (χ γ : ℤ_[ℓ]) - ((ζ * ψ γ : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) =
      -((χ γ : ℤ_[ℓ]) * ((η : ℤ_[ℓ]) - 1)) := by
    rw [Units.val_mul, Units.val_mul]
    calc
      (χ γ : ℤ_[ℓ]) - (ζ : ℤ_[ℓ]) * (ψ γ : ℤ_[ℓ]) =
          (χ γ : ℤ_[ℓ]) - ((χ γ : ℤ_[ℓ]) * ((χ γ)⁻¹ : ℤ_[ℓ]ˣ)) * ((ζ : ℤ_[ℓ]) * (ψ γ : ℤ_[ℓ])) := by
            rw [Units.mul_inv, one_mul]
      _ = -((χ γ : ℤ_[ℓ]) * ((((χ γ)⁻¹ : ℤ_[ℓ]ˣ) * ((ζ : ℤ_[ℓ]) * (ψ γ : ℤ_[ℓ]))) - 1)) := by ring
  have hu : IsUnit ((χ γ : ℤ_[ℓ]) - ((ζ * ψ γ : ℤ_[ℓ]ˣ) : ℤ_[ℓ])) := by
    rw [hfac]
    exact IsUnit.neg ((χ γ).isUnit.mul huη)
  have hsub : Subsingleton (QuotSMulTop ((χ γ : ℤ_[ℓ]) - ((ζ * ψ γ : ℤ_[ℓ]ˣ) : ℤ_[ℓ])) M) :=
    QuotSMulTop.subsingleton_of_isUnit hu
  exact Nat.card_unique

end TwistedQuotientCard

/-! ### 2. Exponential-in-$p^n$ Tower Bounds, Induced Descent, and Stabilization -/

section TowerGrowthAndDescent

private lemma padicValNat_prod_pow {ℓ : ℕ} [Fact ℓ.Prime] {ι : Type*} [Fintype ι] (e : ι → ℕ) :
    padicValNat ℓ (∏ s : ι, ℓ ^ e s) = ∑ s : ι, e s := by
  rw [Finset.prod_pow_eq_pow_sum, Nat.padicValNat_def, Nat.multiplicity_prime_pow]

/-- Finiteness of the level-$n$ product quotient
$\prod_{s \in \mathbb{Z}/p^n\mathbb{Z}} (\mathbb{Z}_\ell^r / \delta_s \mathbb{Z}_\ell^r)$. -/
theorem finite_pi_twistDiffScalar {ℓ p n r : ℕ} [Fact ℓ.Prime] [Fact p.Prime]
    (χ ψ : ZMod (p ^ n) → Multiplicative (ZMod (p ^ n)) →* ℤ_[ℓ]ˣ)
    (γ : Multiplicative (ZMod (p ^ n)))
    {u : ℤ_[ℓ]ˣ} (hu₁ : (ℓ : ℤ_[ℓ]) ∣ (u : ℤ_[ℓ]) - 1)
    (hu₂ : ℓ = 2 → (4 : ℤ_[ℓ]) ∣ (u : ℤ_[ℓ]) - 1) (hu_ne : u ≠ 1)
    {i : ℤ} (hi : i ≠ 0) :
    Finite (∀ s : ZMod (p ^ n),
      QuotSMulTop (twistDiffScalar (χ s) (ψ s) γ u i) (Fin r → ℤ_[ℓ])) := by
  have hfin : ∀ s : ZMod (p ^ n),
      Finite (QuotSMulTop (twistDiffScalar (χ s) (ψ s) γ u i) (Fin r → ℤ_[ℓ])) :=
    fun s ↦ finite_quotSMulTop_twistDiffScalar (χ s) (ψ s) γ hu₁ hu₂ hu_ne hi (Fin r → ℤ_[ℓ])
  exact Pi.finite

/-- **Exponential-in-$p^n$ tame valuation bound on character-twisted level-$n$ products**: for any
family $(\chi_s, \psi_s)_{s \in \mathbb{Z}/p^n\mathbb{Z}}$ of characters of $G_n$ on
$\mathbb{Z}_\ell^r$, the product quotient has $\ell$-adic valuation bounded by
$(r \, v_\ell(u^i - 1)) p^n$. -/
theorem padicValNat_natCard_pi_twistDiffScalar_le_mul_pow {ℓ p n r : ℕ} [Fact ℓ.Prime]
    [Fact p.Prime] (hℓp : ℓ ≠ p)
    (χ ψ : ZMod (p ^ n) → Multiplicative (ZMod (p ^ n)) →* ℤ_[ℓ]ˣ)
    (γ : Multiplicative (ZMod (p ^ n)))
    {u : ℤ_[ℓ]ˣ} (hu₁ : (ℓ : ℤ_[ℓ]) ∣ (u : ℤ_[ℓ]) - 1)
    (hu₂ : ℓ = 2 → (4 : ℤ_[ℓ]) ∣ (u : ℤ_[ℓ]) - 1) (hu_ne : u ≠ 1)
    {i : ℤ} (hi : i ≠ 0) :
    padicValNat ℓ
      (Nat.card (∀ s : ZMod (p ^ n),
        QuotSMulTop (twistDiffScalar (χ s) (ψ s) γ u i) (Fin r → ℤ_[ℓ]))) ≤
      (r * (((u ^ i : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) - 1).valuation) * p ^ n := by
  have hfin : ∀ s : ZMod (p ^ n),
      Finite (QuotSMulTop (twistDiffScalar (χ s) (ψ s) γ u i) (Fin r → ℤ_[ℓ])) :=
    fun s ↦ finite_quotSMulTop_twistDiffScalar (χ s) (ψ s) γ hu₁ hu₂ hu_ne hi (Fin r → ℤ_[ℓ])
  rw [Nat.card_pi]
  have hprod : (∏ s : ZMod (p ^ n),
      Nat.card (QuotSMulTop (twistDiffScalar (χ s) (ψ s) γ u i) (Fin r → ℤ_[ℓ]))) =
      ∏ s : ZMod (p ^ n), ℓ ^ (r * (twistDiffScalar (χ s) (ψ s) γ u i).valuation) := by
    refine Finset.prod_congr rfl fun s _hs ↦ ?_
    rw [natCard_quotSMulTop_twistDiffScalar (χ s) (ψ s) γ hu₁ hu₂ hu_ne hi (Fin r → ℤ_[ℓ]),
      Module.finrank_fin_fun]
  rw [hprod, padicValNat_prod_pow]
  calc
    (∑ s : ZMod (p ^ n), r * (twistDiffScalar (χ s) (ψ s) γ u i).valuation) ≤
        ∑ _s : ZMod (p ^ n), r * (((u ^ i : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) - 1).valuation :=
          Finset.sum_le_sum fun s _hs ↦
            Nat.mul_le_mul_left r (valuation_twistDiffScalar_le hℓp (χ s) (ψ s) γ hu₁ i)
    _ = (r * (((u ^ i : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) - 1).valuation) * p ^ n := by
          rw [Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul, mul_comm]

/-- **Exact cardinality on the induced level-$n$ module**
$M_n = (\mathbb{Z}/p^n\mathbb{Z} \to \mathbb{Z}_\ell^r)$ under $1 - u^{i p^n}$ for $\ell \neq p$. -/
theorem natCard_level_free_pow_twist_eq {ℓ p n r : ℕ} [Fact ℓ.Prime] [Fact p.Prime] (hℓp : ℓ ≠ p)
    {u : ℤ_[ℓ]ˣ} (hu₁ : (ℓ : ℤ_[ℓ]) ∣ (u : ℤ_[ℓ]) - 1)
    (hu₂ : ℓ = 2 → (4 : ℤ_[ℓ]) ∣ (u : ℤ_[ℓ]) - 1) (hu_ne : u ≠ 1)
    {i : ℤ} (hi : i ≠ 0) :
    Nat.card (QuotSMulTop
      (1 - ((u ^ (i * (p : ℤ) ^ n) : ℤ_[ℓ]ˣ) : ℤ_[ℓ]))
      (ZMod (p ^ n) → Fin r → ℤ_[ℓ])) =
      ℓ ^ ((r * (((u ^ i : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) - 1).valuation) * p ^ n) := by
  set d : ℤ_[ℓ] := 1 - ((u ^ (i * (p : ℤ) ^ n) : ℤ_[ℓ]ˣ) : ℤ_[ℓ])
  have hd_neg : d = -(((u ^ (i * (p : ℤ) ^ n) : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) - 1) := by ring
  have hd_ne : d ≠ 0 := by
    rw [hd_neg, neg_ne_zero]
    exact padicInt_zpow_mul_prime_pow_sub_one_ne_zero hu₁ hu₂ hu_ne hi n
  have hd_val : d.valuation = (((u ^ i : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) - 1).valuation := by
    have hassoc : Associated d (((u ^ (i * (p : ℤ) ^ n) : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) - 1) := by
      refine ⟨-1, ?_⟩
      rw [hd_neg, Units.val_neg, Units.val_one]
      ring
    exact (valuation_eq_of_associated hassoc).trans
      (padicInt_valuation_zpow_mul_prime_pow_sub_one hℓp hu₁ hu₂ hu_ne hi n)
  have hrank : Module.finrank ℤ_[ℓ] (ZMod (p ^ n) → Fin r → ℤ_[ℓ]) = p ^ n * r := by
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, ZMod.card,
      Module.finrank_fin_fun, smul_eq_mul]
  rw [QuotSMulTop.natCard_eq_pow_finrank, PadicInt.natCard_quotient_span hd_ne, hrank, hd_val,
    ← pow_mul]
  congr 1
  ring

/-- **Exact exponential-in-$p^n$ valuation law on the induced level-$n$ module**
$M_n = (\mathbb{Z}/p^n\mathbb{Z} \to \mathbb{Z}_\ell^r)$: the $\Gamma_n$-coinvariant quotient
$M_n / (1 - u^{i p^n}) M_n$ has $\ell$-adic valuation equal to $(r \, v_\ell(u^i - 1)) p^n$. -/
theorem padicValNat_natCard_level_free_pow_twist_eq_mul_pow {ℓ p n r : ℕ} [Fact ℓ.Prime]
    [Fact p.Prime] (hℓp : ℓ ≠ p)
    {u : ℤ_[ℓ]ˣ} (hu₁ : (ℓ : ℤ_[ℓ]) ∣ (u : ℤ_[ℓ]) - 1)
    (hu₂ : ℓ = 2 → (4 : ℤ_[ℓ]) ∣ (u : ℤ_[ℓ]) - 1) (hu_ne : u ≠ 1)
    {i : ℤ} (hi : i ≠ 0) :
    padicValNat ℓ
      (Nat.card (QuotSMulTop
        (1 - ((u ^ (i * (p : ℤ) ^ n) : ℤ_[ℓ]ˣ) : ℤ_[ℓ]))
        (ZMod (p ^ n) → Fin r → ℤ_[ℓ]))) =
      (r * (((u ^ i : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) - 1).valuation) * p ^ n := by
  rw [natCard_level_free_pow_twist_eq hℓp hu₁ hu₂ hu_ne hi, Nat.padicValNat_def,
    Nat.multiplicity_prime_pow]

/-- The induced level-$n$ translation representation $([a] \cdot f)(s) = f(s - a)$ of
$G_n = \mathrm{Multiplicative}(\mathbb{Z}/p^n\mathbb{Z})$ on $(\mathbb{Z}/p^n\mathbb{Z} \to N)$. -/
def inducedLevelRep (R : Type*) [CommRing R] (p n : ℕ) (N : Type*) [AddCommGroup N]
    [Module R N] :
    Representation R (Multiplicative (ZMod (p ^ n))) (ZMod (p ^ n) → N) where
  toFun g :=
    { toFun := fun f s ↦ f (s - Multiplicative.toAdd g)
      map_add' := fun _f₁ _f₂ ↦ rfl
      map_smul' := fun _r _f ↦ rfl }
  map_one' := LinearMap.ext fun f ↦ funext fun s ↦ by
    change f (s - Multiplicative.toAdd (1 : Multiplicative (ZMod (p ^ n)))) = f s
    rw [toAdd_one, sub_zero]
  map_mul' g h := LinearMap.ext fun f ↦ funext fun s ↦ by
    change f (s - Multiplicative.toAdd (g * h)) =
      f ((s - Multiplicative.toAdd g) - Multiplicative.toAdd h)
    rw [toAdd_mul, sub_sub]

/-- Pointwise evaluation of `inducedLevelRep` at a group element and index. -/
@[scoped simp]
theorem inducedLevelRep_apply {R : Type*} [CommRing R] {p n : ℕ} {N : Type*}
    [AddCommGroup N] [Module R N] (g : Multiplicative (ZMod (p ^ n)))
    (f : ZMod (p ^ n) → N) (s : ZMod (p ^ n)) :
    inducedLevelRep R p n N g f s = f (s - Multiplicative.toAdd g) :=
  rfl

/-- **Shapiro coinvariant isomorphism on induced tower layers**: summing over
$\mathbb{Z}/p^n\mathbb{Z}$ identifies the $G_n$-coinvariants of
$\mathrm{Ind}_1^{G_n}(N) = (\mathbb{Z}/p^n\mathbb{Z} \to N)$ with $N$. -/
noncomputable def inducedLevelCoinvariantsEquiv (R : Type*) [CommRing R] (p n : ℕ)
    [Fact p.Prime] (N : Type*) [AddCommGroup N] [Module R N] :
    (inducedLevelRep R p n N).Coinvariants ≃ₗ[R] N := by
  set ρ := inducedLevelRep R p n N
  let sumLin : (ZMod (p ^ n) → N) →ₗ[R] N :=
    { toFun := fun f ↦ ∑ s : ZMod (p ^ n), f s
      map_add' := fun f₁ f₂ ↦ Finset.sum_add_distrib
      map_smul' := fun r f ↦ by
        simp only [Pi.smul_apply, RingHom.id_apply, ← Finset.smul_sum] }
  have hsum_inv : ∀ g : Multiplicative (ZMod (p ^ n)), sumLin ∘ₗ ρ g = sumLin := fun g ↦
    LinearMap.ext fun f ↦
      Function.Bijective.sum_comp (Equiv.subRight (Multiplicative.toAdd g)).bijective f
  let inclZero : N →ₗ[R] (ZMod (p ^ n) → N) :=
    LinearMap.single R (fun _ : ZMod (p ^ n) ↦ N) 0
  refine LinearEquiv.ofLinearMap
    (Representation.Coinvariants.lift ρ sumLin hsum_inv)
    (Representation.Coinvariants.mk ρ ∘ₗ inclZero)
    (LinearMap.ext fun m ↦ ?_)
    (LinearMap.ext fun q ↦ Representation.Coinvariants.induction_on q fun f ↦ ?_)
  · change ∑ s : ZMod (p ^ n), Pi.single (M := fun _ : ZMod (p ^ n) ↦ N) 0 m s = m
    rw [Finset.sum_eq_single 0]
    · exact Pi.single_eq_same (M := fun _ : ZMod (p ^ n) ↦ N) 0 m
    · intro b _hb hb0
      exact Pi.single_eq_of_ne (M := fun _ : ZMod (p ^ n) ↦ N) hb0 m
    · intro h0
      exact absurd (Finset.mem_univ 0) h0
  · simp only [LinearMap.coe_comp, Function.comp_apply, Representation.Coinvariants.lift_mk,
      LinearMap.id_apply]
    have hshift : ∀ (s : ZMod (p ^ n)) (m : N),
        ρ (Multiplicative.ofAdd s) (Pi.single (M := fun _ : ZMod (p ^ n) ↦ N) 0 m) =
          Pi.single (M := fun _ : ZMod (p ^ n) ↦ N) s m := fun s m ↦ by
      refine funext fun t ↦ ?_
      change Pi.single (M := fun _ : ZMod (p ^ n) ↦ N) 0 m (t - s) =
        Pi.single (M := fun _ : ZMod (p ^ n) ↦ N) s m t
      by_cases hts : t = s
      · subst hts
        rw [sub_self, Pi.single_eq_same, Pi.single_eq_same]
      · rw [Pi.single_eq_of_ne (sub_ne_zero.mpr hts), Pi.single_eq_of_ne hts]
    have hf_eq : f = ∑ s : ZMod (p ^ n), Pi.single (M := fun _ : ZMod (p ^ n) ↦ N) s (f s) := by
      refine funext fun t ↦ ?_
      rw [Finset.sum_apply, Finset.sum_eq_single t]
      · exact (Pi.single_eq_same (M := fun _ : ZMod (p ^ n) ↦ N) t (f t)).symm
      · intro s _hs hts
        exact Pi.single_eq_of_ne (M := fun _ : ZMod (p ^ n) ↦ N) (Ne.symm hts) (f s)
      · intro ht
        exact absurd (Finset.mem_univ t) ht
    calc
      Representation.Coinvariants.mk ρ (inclZero (sumLin f)) =
          Representation.Coinvariants.mk ρ (∑ s : ZMod (p ^ n), inclZero (f s)) := by
            change Representation.Coinvariants.mk ρ (inclZero (∑ s : ZMod (p ^ n), f s)) = _
            rw [map_sum]
      _ = ∑ s : ZMod (p ^ n),
            Representation.Coinvariants.mk ρ
              (Pi.single (M := fun _ : ZMod (p ^ n) ↦ N) 0 (f s)) :=
            map_sum (Representation.Coinvariants.mk ρ) _ _
      _ = ∑ s : ZMod (p ^ n),
            Representation.Coinvariants.mk ρ
              (Pi.single (M := fun _ : ZMod (p ^ n) ↦ N) s (f s)) := by
            refine Finset.sum_congr rfl fun s _hs ↦ ?_
            rw [← hshift s (f s), Representation.Coinvariants.mk_self_apply]
      _ = Representation.Coinvariants.mk ρ
            (∑ s : ZMod (p ^ n), Pi.single (M := fun _ : ZMod (p ^ n) ↦ N) s (f s)) :=
            (map_sum (Representation.Coinvariants.mk ρ) _ _).symm
      _ = Representation.Coinvariants.mk ρ f := by rw [← hf_eq]

/-- Forward evaluation of `inducedLevelCoinvariantsEquiv` on a coinvariant class. -/
@[scoped simp]
theorem inducedLevelCoinvariantsEquiv_mk {R : Type*} [CommRing R] {p n : ℕ}
    [Fact p.Prime] {N : Type*} [AddCommGroup N] [Module R N] (f : ZMod (p ^ n) → N) :
    inducedLevelCoinvariantsEquiv R p n N
      (Representation.Coinvariants.mk (inducedLevelRep R p n N) f) =
      ∑ s : ZMod (p ^ n), f s :=
  rfl

/-- **Tower coherence of the Reynolds projector**: along any surjective homomorphism
$\pi : H \twoheadrightarrow G$ of finite groups whose orders are units in $R$, inflating $\rho$
along $\pi$ leaves `reynoldsProj` identically unchanged. -/
theorem reynoldsProj_comp_surjective {R H G N : Type*} [CommRing R] [Group H] [Group G]
    [Fintype H] [Fintype G] [AddCommGroup N] [Module R N]
    {π : H →* G} (hπ : Function.Surjective π)
    (hH : IsUnit (Fintype.card H : R)) (hG : IsUnit (Fintype.card G : R))
    (ρ : Representation R G N) :
    reynoldsProj (ρ.comp π : Representation R H N) = reynoldsProj ρ := by
  classical
  ext x
  rw [reynoldsProj_apply, reynoldsProj_apply]
  have hcard_mul : Fintype.card H = Fintype.card G * Nat.card π.ker := by
    have hidx := Subgroup.card_mul_index π.ker
    rw [Subgroup.index_ker, MonoidHom.range_eq_top_of_surjective π hπ, Subgroup.card_top,
      Nat.card_eq_fintype_card (α := H), Nat.card_eq_fintype_card (α := G), mul_comm] at hidx
    exact hidx.symm
  have hsum : (∑ h : H, (ρ.comp π : Representation R H N) h x) =
      Nat.card π.ker • ∑ g : G, ρ g x := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun h : H ↦ π h)
      (fun _h _hh ↦ Finset.mem_univ _), Finset.smul_sum]
    refine Finset.sum_congr rfl fun g _hg ↦ ?_
    obtain ⟨h₀, rfl⟩ := hπ g
    have hconst : (∑ h ∈ Finset.univ.filter (fun h : H ↦ π h = π h₀),
        (ρ.comp π : Representation R H N) h x) =
        (Finset.univ.filter (fun h : H ↦ π h = π h₀)).card • ρ (π h₀) x := by
      rw [← Finset.sum_const]
      exact Finset.sum_congr rfl fun h hh ↦ by
        change ρ (π h) x = ρ (π h₀) x
        rw [(Finset.mem_filter.mp hh).2]
    rw [hconst]
    have hfib : (Finset.univ.filter (fun h : H ↦ π h = π h₀)).card = Nat.card π.ker := by
      rw [Nat.card_eq_fintype_card, ← Fintype.card_coe]
      let fibMap : π.ker → {h : H // h ∈ Finset.univ.filter (fun h : H ↦ π h = π h₀)} :=
        fun k ↦ ⟨h₀ * k.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rw [map_mul, MonoidHom.mem_ker.mp k.2, mul_one]⟩⟩
      refine (Fintype.card_of_bijective (f := fibMap) ⟨fun a b hab ↦ ?_, fun y ↦ ?_⟩).symm
      · have heq : h₀ * a.1 = h₀ * b.1 := congrArg Subtype.val hab
        exact Subtype.ext (mul_left_cancel heq)
      · have hmem : h₀⁻¹ * y.1 ∈ π.ker := by
          rw [MonoidHom.mem_ker, map_mul, map_inv, (Finset.mem_filter.mp y.2).2, inv_mul_cancel]
        exact ⟨⟨h₀⁻¹ * y.1, hmem⟩, Subtype.ext (mul_inv_cancel_left h₀ y.1)⟩
    rw [hfib]
  rw [hsum, ← Nat.cast_smul_eq_nsmul R, smul_smul]
  congr 1
  apply hG.mul_right_inj.mp
  have hcast : (Fintype.card H : R) = (Fintype.card G : R) * (Nat.card π.ker : R) := by
    rw [hcard_mul, Nat.cast_mul]
  calc
    (Fintype.card G : R) * (Ring.inverse (Fintype.card H : R) * (Nat.card π.ker : R)) =
        ((Fintype.card G : R) * (Nat.card π.ker : R)) * Ring.inverse (Fintype.card H : R) := by
          ring
    _ = (Fintype.card H : R) * Ring.inverse (Fintype.card H : R) := by rw [← hcast]
    _ = 1 := Ring.mul_inverse_cancel _ hH
    _ = (Fintype.card G : R) * Ring.inverse (Fintype.card G : R) :=
          (Ring.mul_inverse_cancel _ hG).symm

/-- Inflating a representation along a surjective group homomorphism $\pi : H \twoheadrightarrow G$
leaves the invariant submodule $N^H = N^G$ unchanged. -/
theorem invariants_comp_surjective {R H G N : Type*} [CommRing R] [Group H] [Group G]
    [AddCommGroup N] [Module R N] {π : H →* G} (hπ : Function.Surjective π)
    (ρ : Representation R G N) :
    Representation.invariants (ρ.comp π) = ρ.invariants := by
  ext x
  refine ⟨fun hx g ↦ ?_, fun hx h ↦ hx (π h)⟩
  obtain ⟨h, rfl⟩ := hπ g
  exact hx h

/-- Inflating a representation along a surjective group homomorphism $\pi : H \twoheadrightarrow G$
leaves the augmentation submodule $I_H N = I_G N$ unchanged. -/
theorem coinvariantsKer_comp_surjective {R H G N : Type*} [CommRing R] [Group H] [Group G]
    [AddCommGroup N] [Module R N] {π : H →* G} (hπ : Function.Surjective π)
    (ρ : Representation R G N) :
    Representation.Coinvariants.ker (ρ.comp π) = Representation.Coinvariants.ker ρ := by
  refine le_antisymm ?_ ?_
  · rw [Representation.Coinvariants.ker, Submodule.span_le]
    rintro _ ⟨⟨h, x⟩, rfl⟩
    exact Representation.Coinvariants.sub_mem_ker (π h) x
  · rw [Representation.Coinvariants.ker, Submodule.span_le]
    rintro _ ⟨⟨g, x⟩, rfl⟩
    obtain ⟨h, rfl⟩ := hπ g
    exact Representation.Coinvariants.sub_mem_ker (ρ := ρ.comp π) h x

/-- Canonical $R$-linear equivalence $N_H \simeq_R N_G$ of coinvariants under inflation along a
surjective group homomorphism $\pi : H \twoheadrightarrow G$. -/
noncomputable def coinvariantsEquivOfSurjective {R H G N : Type*} [CommRing R] [Group H]
    [Group G] [AddCommGroup N] [Module R N] {π : H →* G} (hπ : Function.Surjective π)
    (ρ : Representation R G N) :
    Representation.Coinvariants (ρ.comp π) ≃ₗ[R] ρ.Coinvariants :=
  Submodule.quotEquivOfEq _ _ (coinvariantsKer_comp_surjective hπ ρ)

/-- The canonical transition homomorphism
$G_n = \mathrm{Multiplicative}(\mathbb{Z}/p^n\mathbb{Z}) \twoheadrightarrow
\mathrm{Multiplicative}(\mathbb{Z}/p^m\mathbb{Z})$ for $m \le n$. -/
def towerCastHom (p : ℕ) {m n : ℕ} (hmn : m ≤ n) :
    Multiplicative (ZMod (p ^ n)) →* Multiplicative (ZMod (p ^ m)) :=
  AddMonoidHom.toMultiplicative (ZMod.castHom (pow_dvd_pow p hmn) (ZMod (p ^ m))).toAddMonoidHom

private lemma towerCastHom_surjective (p : ℕ) {m n : ℕ} (hmn : m ≤ n) :
    Function.Surjective (towerCastHom p hmn) := by
  intro y
  obtain ⟨x, hx⟩ := ZMod.ringHom_surjective (ZMod.castHom (pow_dvd_pow p hmn) (ZMod (p ^ m)))
    (Multiplicative.toAdd y)
  exact ⟨Multiplicative.ofAdd x, Multiplicative.toAdd.injective hx⟩

/-- **$O(1)$ cardinality stabilization from a fixed level $n_0$**: when a representation $\rho_0$
of $G_{n_0}$ is inflated along `towerCastHom` to $G_n$ for $n \ge n_0$, the coinvariant cardinality
$|N_{G_n}| = |N_{G_{n_0}}|$ is completely independent of $n$. -/
theorem natCard_coinvariants_comp_towerCastHom_eq {R N : Type*} [CommRing R] [AddCommGroup N]
    [Module R N] {p n₀ n : ℕ} (hn : n₀ ≤ n)
    (ρ₀ : Representation R (Multiplicative (ZMod (p ^ n₀))) N) :
    Nat.card (Representation.Coinvariants (ρ₀.comp (towerCastHom p hn))) =
      Nat.card ρ₀.Coinvariants :=
  Nat.card_congr (coinvariantsEquivOfSurjective (towerCastHom_surjective p hn) ρ₀).toEquiv

/-- **$O(1)$ $\ell$-adic valuation stabilization from a fixed level $n_0$**: for any representation
$\rho_0$ of $G_{n_0}$ inflated to $G_n$ ($n \ge n_0$), $v_\ell(|N_{G_n}|) = v_\ell(|N_{G_{n_0}}|)$
is constant in $n$. -/
theorem padicValNat_natCard_coinvariants_comp_towerCastHom_eq {R N : Type*} [CommRing R]
    [AddCommGroup N] [Module R N] (ℓ p : ℕ) {n₀ n : ℕ} (hn : n₀ ≤ n)
    (ρ₀ : Representation R (Multiplicative (ZMod (p ^ n₀))) N) :
    padicValNat ℓ (Nat.card (Representation.Coinvariants (ρ₀.comp (towerCastHom p hn)))) =
      padicValNat ℓ (Nat.card ρ₀.Coinvariants) := by
  rw [natCard_coinvariants_comp_towerCastHom_eq hn ρ₀]

end TowerGrowthAndDescent

/-! ### 3. Concrete Tame Witnesses and Wild Tower Sharpness -/

section ConcreteWitnessesAndWildSharpness

/-- **Concrete Witness 1a ($(\ell, p) = (5, 3)$, $u = 6 \in 1 + 5\mathbb{Z}_5$, twist $i = 2$)**:
for every tower level $n \in \mathbb{N}$, $v_5(6^{2 \cdot 3^n} - 1) = 1$ in $\mathbb{Z}_5$. -/
theorem witness_five_three_valuation_eq_one (n : ℕ) :
    have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    (((6 : ℤ_[5]) ^ (2 * 3 ^ n) - 1)).valuation = 1 := by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  dsimp only
  have h6 : IsUnit (6 : ℤ_[5]) :=
    PadicInt.isUnit_natCast_of_coprime (by decide : Nat.Coprime 5 6)
  set u6 : ℤ_[5]ˣ := h6.unit
  have hu1 : (5 : ℤ_[5]) ∣ (u6 : ℤ_[5]) - 1 := by
    rw [IsUnit.unit_spec]
    exact ⟨1, by ring⟩
  have hu2 : (5 : ℕ) = 2 → (4 : ℤ_[5]) ∣ (u6 : ℤ_[5]) - 1 := fun h ↦ absurd h (by decide)
  have hne : u6 ≠ 1 := by
    intro h
    have hv : (u6 : ℤ_[5]) = 1 := congrArg Units.val h
    rw [IsUnit.unit_spec] at hv
    exact (by norm_num : (6 : ℤ_[5]) ≠ 1) hv
  have hval6 : ((u6 : ℤ_[5]) - 1).valuation = 1 := by
    rw [IsUnit.unit_spec, show (6 : ℤ_[5]) - 1 = ((5 : ℕ) : ℤ_[5]) by norm_num,
      PadicInt.valuation_natCast, Nat.padicValNat_def, Nat.Prime.multiplicity_self]
  have hstep := padicInt_valuation_zpow_mul_prime_pow_sub_one (ℓ := 5) (p := 3) (by decide)
    hu1 hu2 hne (i := 2) (by decide) n
  have hi2 := padicInt_valuation_zpow_sub_one hu1 hu2 hne (i := 2) (by decide)
  have hpow : ((u6 ^ ((2 : ℤ) * ((3 : ℕ) : ℤ) ^ n) : ℤ_[5]ˣ) : ℤ_[5]) =
      (6 : ℤ_[5]) ^ (2 * 3 ^ n) := by
    have he : ((2 : ℤ) * ((3 : ℕ) : ℤ) ^ n) = ((2 * 3 ^ n : ℕ) : ℤ) := by
      push_cast
      rfl
    rw [he, zpow_natCast, Units.val_pow_eq_pow_val, IsUnit.unit_spec]
  rw [← hpow, hstep, hi2, hval6]
  have hpv : padicValNat 5 (2 : ℤ).natAbs = 0 := by
    change padicValNat 5 2 = 0
    rw [Nat.padicValNat_def]
    exact multiplicity_eq_zero_of_not_dvd (by decide)
  rw [hpv, add_zero]

/-- **Concrete Witness 1b**: on the rank-$2$ free $\mathbb{Z}_5$-module $\mathbb{Z}_5^2$, the
twisted quotient $\mathbb{Z}_5^2 / (1 - 6^{2 \cdot 3^n})\mathbb{Z}_5^2$ has exact cardinality $25$
for every $n \in \mathbb{N}$. -/
theorem witness_five_three_natCard_rank_two_eq (n : ℕ) :
    have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    Nat.card (QuotSMulTop (1 - (6 : ℤ_[5]) ^ (2 * 3 ^ n)) (Fin 2 → ℤ_[5])) = 25 := by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  dsimp only
  set d : ℤ_[5] := 1 - (6 : ℤ_[5]) ^ (2 * 3 ^ n)
  have hd_assoc : Associated d ((6 : ℤ_[5]) ^ (2 * 3 ^ n) - 1) := by
    refine ⟨-1, ?_⟩
    rw [Units.val_neg, Units.val_one]
    ring
  have hd_val : d.valuation = 1 :=
    (valuation_eq_of_associated hd_assoc).trans (witness_five_three_valuation_eq_one n)
  have hd_ne : d ≠ 0 := by
    intro h0
    have hv0 : ((0 : ℤ_[5])).valuation = 1 := by
      rw [← h0]
      exact hd_val
    have hv_zero : ((0 : ℤ_[5])).valuation = 0 := PadicInt.valuation_zero
    omega
  rw [QuotSMulTop.natCard_eq_pow_finrank, PadicInt.natCard_quotient_span hd_ne,
    Module.finrank_fin_fun, hd_val]
  norm_num

/-- Order-$3$ companion endomorphism $(x, y) \mapsto (-y, x - y)$ on $R^2$. -/
def companionOrderThreeEnd (R : Type*) [CommRing R] :
    (Fin 2 → R) →ₗ[R] (Fin 2 → R) where
  toFun v := ![-(v 1), v 0 - v 1]
  map_add' u v := by
    ext j
    fin_cases j
    · simp only [Fin.zero_eta, Matrix.cons_val_zero, Pi.add_apply]
      ring
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one, Pi.add_apply]
      ring
  map_smul' r v := by
    ext j
    fin_cases j
    · simp only [Fin.zero_eta, Matrix.cons_val_zero, Pi.smul_apply, smul_eq_mul,
        RingHom.id_apply]
      ring
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one, Pi.smul_apply,
        smul_eq_mul, RingHom.id_apply]
      ring

/-- Vector evaluation formula for `companionOrderThreeEnd`. -/
@[scoped simp]
theorem companionOrderThreeEnd_apply (R : Type*) [CommRing R] (v : Fin 2 → R) :
    companionOrderThreeEnd R v = ![-(v 1), v 0 - v 1] :=
  rfl

private lemma companionOrderThreeEnd_cubed (R : Type*) [CommRing R] :
    companionOrderThreeEnd R ^ 3 = 1 := by
  refine LinearMap.ext fun v ↦ funext fun j ↦ ?_
  have happ : (companionOrderThreeEnd R ^ 3) v =
      companionOrderThreeEnd R (companionOrderThreeEnd R (companionOrderThreeEnd R v)) := by
    rw [pow_succ, pow_succ, pow_one]
    rfl
  rw [happ]
  change companionOrderThreeEnd R (companionOrderThreeEnd R (companionOrderThreeEnd R v)) j = v j
  fin_cases j
  · simp only [companionOrderThreeEnd_apply, Fin.zero_eta, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  · simp only [companionOrderThreeEnd_apply, Fin.mk_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring

/-- Explicit order-$3$ companion representation $(x, y) \mapsto (-y, x - y)$ of
$\mathrm{Multiplicative}(\mathbb{Z}/3\mathbb{Z})$ on the rank-$2$ module $R^2$. -/
def companionOrderThreeRep (R : Type*) [CommRing R] :
    Representation R (Multiplicative (ZMod 3)) (Fin 2 → R) where
  toFun g := companionOrderThreeEnd R ^ (Multiplicative.toAdd g).val
  map_one' := by
    rw [toAdd_one, ZMod.val_zero, pow_zero]
  map_mul' g h := by
    rw [toAdd_mul, ZMod.val_add]
    conv_rhs => rw [← pow_add]
    nth_rw 2 [← Nat.div_add_mod ((Multiplicative.toAdd g).val + (Multiplicative.toAdd h).val) 3]
    rw [pow_add, pow_mul, companionOrderThreeEnd_cubed, one_pow, one_mul]

/-- **Concrete Witness 1c (explicit rank-$2$ splitting at $(\ell, p) = (5, 3)$)**: the order-$3$
representation on $\mathbb{Z}_5^2$ is nontrivial and splits into invariants and augmentation
kernel, with $e_G$ a projection onto invariants. -/
theorem witness_five_three_rank_two_splitting :
    have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    companionOrderThreeRep ℤ_[5] (Multiplicative.ofAdd (1 : ZMod 3)) ![1, 0] ≠ ![1, 0] ∧
      LinearMap.IsProj (companionOrderThreeRep ℤ_[5]).invariants
        (reynoldsProj (companionOrderThreeRep ℤ_[5])) ∧
      IsCompl (companionOrderThreeRep ℤ_[5]).invariants
        (Representation.Coinvariants.ker (companionOrderThreeRep ℤ_[5])) := by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  dsimp only
  have hcard : IsUnit (Fintype.card (Multiplicative (ZMod 3)) : ℤ_[5]) := by
    rw [Fintype.card_multiplicative, ZMod.card]
    exact padicInt_isUnit_prime (by decide : 5 ≠ 3)
  refine ⟨?_, isProj_reynoldsProj (companionOrderThreeRep ℤ_[5]) hcard,
    isCompl_invariants_coinvariantsKer (companionOrderThreeRep ℤ_[5]) hcard⟩
  intro heq
  have h0 := congrFun heq 0
  have hlhs : companionOrderThreeRep ℤ_[5] (Multiplicative.ofAdd (1 : ZMod 3))
      ![1, 0] 0 = 0 := by
    change (companionOrderThreeEnd ℤ_[5] ^ (1 : ZMod 3).val) ![1, 0] 0 = 0
    have hv1 : (1 : ZMod 3).val = 1 := rfl
    rw [hv1, pow_one]
    simp
  rw [hlhs] at h0
  exact zero_ne_one h0

/-- **Concrete Witness 1d (induced tower valuation at $(\ell, p) = (5, 3)$)**: on
$M_n = (\mathbb{Z}/3^n\mathbb{Z} \to \mathbb{Z}_5^2)$, the $5$-adic valuation of
$|M_n / (1 - 6^{2 \cdot 3^n}) M_n|$ equals $2 \cdot 3^n$ for every $n \in \mathbb{N}$. -/
theorem witness_five_three_level_tower_valuation_eq (n : ℕ) :
    have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    padicValNat 5
      (Nat.card (QuotSMulTop (1 - (6 : ℤ_[5]) ^ (2 * 3 ^ n))
        (ZMod (3 ^ n) → Fin 2 → ℤ_[5]))) = 2 * 3 ^ n := by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  dsimp only
  have h6 : IsUnit (6 : ℤ_[5]) :=
    PadicInt.isUnit_natCast_of_coprime (by decide : Nat.Coprime 5 6)
  set u6 : ℤ_[5]ˣ := h6.unit
  have hu1 : (5 : ℤ_[5]) ∣ (u6 : ℤ_[5]) - 1 := by
    rw [IsUnit.unit_spec]
    exact ⟨1, by ring⟩
  have hu2 : (5 : ℕ) = 2 → (4 : ℤ_[5]) ∣ (u6 : ℤ_[5]) - 1 := fun h ↦ absurd h (by decide)
  have hne : u6 ≠ 1 := by
    intro h
    have hv : (u6 : ℤ_[5]) = 1 := congrArg Units.val h
    rw [IsUnit.unit_spec] at hv
    exact (by norm_num : (6 : ℤ_[5]) ≠ 1) hv
  have hlaw := padicValNat_natCard_level_free_pow_twist_eq_mul_pow (ℓ := 5) (p := 3) (n := n)
    (r := 2) (by decide) hu1 hu2 hne (i := 2) (by decide)
  have hpow : ((u6 ^ ((2 : ℤ) * ((3 : ℕ) : ℤ) ^ n) : ℤ_[5]ˣ) : ℤ_[5]) =
      (6 : ℤ_[5]) ^ (2 * 3 ^ n) := by
    have he : ((2 : ℤ) * ((3 : ℕ) : ℤ) ^ n) = ((2 * 3 ^ n : ℕ) : ℤ) := by
      push_cast
      rfl
    rw [he, zpow_natCast, Units.val_pow_eq_pow_val, IsUnit.unit_spec]
  have hu2_val : (((u6 ^ (2 : ℤ) : ℤ_[5]ˣ) : ℤ_[5]) - 1).valuation = 1 := by
    have hv0 := witness_five_three_valuation_eq_one 0
    dsimp only at hv0
    rw [pow_zero, mul_one, ← IsUnit.unit_spec h6, ← Units.val_pow_eq_pow_val,
      ← zpow_ofNat u6 2] at hv0
    exact hv0
  rw [← hpow, hlaw, hu2_val, mul_one]

/-- **Concrete Witness 2a ($(\ell, p) = (3, 2)$, $u = 4 \in 1 + 3\mathbb{Z}_3$)**:
for every $n \in \mathbb{N}$, $v_3(4^{2^n} - 1) = 1$ in $\mathbb{Z}_3$. -/
theorem witness_three_two_valuation_eq_one (n : ℕ) :
    (((4 : ℤ_[3]) ^ (2 ^ n) - 1)).valuation = 1 := by
  have h4 : IsUnit (4 : ℤ_[3]) :=
    PadicInt.isUnit_natCast_of_coprime (by decide : Nat.Coprime 3 4)
  have hu1 : (3 : ℤ_[3]) ∣ (h4.unit : ℤ_[3]) - 1 := by
    rw [IsUnit.unit_spec]
    exact ⟨1, by ring⟩
  have hstep := padicInt_valuation_pow_prime_pow_sub_one (ℓ := 3) (p := 2) (by decide) hu1 n
  rw [Units.val_pow_eq_pow_val, IsUnit.unit_spec] at hstep
  rw [hstep, show (4 : ℤ_[3]) - 1 = ((3 : ℕ) : ℤ_[3]) by norm_num, PadicInt.valuation_natCast,
    Nat.padicValNat_def, Nat.Prime.multiplicity_self]

/-- Coordinate-swap endomorphism $(x, y) \mapsto (y, x)$ on $R^2$. -/
def swapEnd (R : Type*) [CommRing R] : (Fin 2 → R) →ₗ[R] (Fin 2 → R) where
  toFun v := ![v 1, v 0]
  map_add' u v := by
    ext j
    fin_cases j
    · simp
    · simp
  map_smul' r v := by
    ext j
    fin_cases j
    · simp
    · simp

/-- Vector evaluation formula for `swapEnd`. -/
@[scoped simp]
theorem swapEnd_apply (R : Type*) [CommRing R] (v : Fin 2 → R) :
    swapEnd R v = ![v 1, v 0] :=
  rfl

private lemma swapEnd_sq (R : Type*) [CommRing R] : swapEnd R ^ 2 = 1 := by
  refine LinearMap.ext fun v ↦ funext fun j ↦ ?_
  have happ : (swapEnd R ^ 2) v = swapEnd R (swapEnd R v) := by
    rw [pow_two]
    rfl
  rw [happ]
  change swapEnd R (swapEnd R v) j = v j
  fin_cases j
  · simp
  · simp

/-- Coordinate-swap representation of $\mathrm{Multiplicative}(\mathbb{Z}/2\mathbb{Z})$ on
$\mathbb{Z}_3^2$. -/
noncomputable def swapOrderTwoRep :
    Representation ℤ_[3] (Multiplicative (ZMod 2)) (Fin 2 → ℤ_[3]) where
  toFun g := swapEnd ℤ_[3] ^ (Multiplicative.toAdd g).val
  map_one' := by
    rw [toAdd_one, ZMod.val_zero, pow_zero]
  map_mul' g h := by
    rw [toAdd_mul, ZMod.val_add]
    conv_rhs => rw [← pow_add]
    nth_rw 2 [← Nat.div_add_mod ((Multiplicative.toAdd g).val + (Multiplicative.toAdd h).val) 2]
    rw [pow_add, pow_mul, swapEnd_sq, one_pow, one_mul]

/-- **Concrete Witness 2b (both summands nonzero at $(\ell, p) = (3, 2)$)**: under coordinate swap
on $\mathbb{Z}_3^2$, both the invariant submodule and the augmentation submodule are nonzero and
complementary. -/
theorem witness_three_two_swap_nontrivial_splitting :
    swapOrderTwoRep.invariants ≠ ⊥ ∧
      Representation.Coinvariants.ker swapOrderTwoRep ≠ ⊥ ∧
      IsCompl swapOrderTwoRep.invariants
        (Representation.Coinvariants.ker swapOrderTwoRep) := by
  have hcard : IsUnit (Fintype.card (Multiplicative (ZMod 2)) : ℤ_[3]) := by
    rw [Fintype.card_multiplicative, ZMod.card]
    exact padicInt_isUnit_prime (by decide : 3 ≠ 2)
  refine ⟨?_, ?_, isCompl_invariants_coinvariantsKer swapOrderTwoRep hcard⟩
  · intro hbot
    have hmem : (![1, 1] : Fin 2 → ℤ_[3]) ∈ swapOrderTwoRep.invariants := by
      intro g
      have hlt : (Multiplicative.toAdd g).val < 2 := ZMod.val_lt _
      rcases (by omega : (Multiplicative.toAdd g).val = 0 ∨ (Multiplicative.toAdd g).val = 1) with
        h0 | h1
      · change (swapEnd ℤ_[3] ^ (Multiplicative.toAdd g).val) ![1, 1] = ![1, 1]
        rw [h0, pow_zero]
        rfl
      · refine funext fun j ↦ ?_
        change (swapEnd ℤ_[3] ^ (Multiplicative.toAdd g).val) ![1, 1] j =
          (![1, 1] : Fin 2 → ℤ_[3]) j
        rw [h1, pow_one]
        fin_cases j
        · simp
        · simp
    rw [hbot, Submodule.mem_bot] at hmem
    exact one_ne_zero (congrFun hmem 0)
  · intro hbot
    set diffVec : Fin 2 → ℤ_[3] :=
      swapOrderTwoRep (Multiplicative.ofAdd (1 : ZMod 2)) ![1, 0] - ![1, 0]
    have hmem : diffVec ∈ Representation.Coinvariants.ker swapOrderTwoRep :=
      Representation.Coinvariants.sub_mem_ker _ _
    rw [hbot, Submodule.mem_bot] at hmem
    have h0 : diffVec 0 = 0 := congrFun hmem 0
    have hlhs : diffVec 0 = -1 := by
      change (swapEnd ℤ_[3] ^ (1 : ZMod 2).val) ![1, 0] 0 - (![1, 0] : Fin 2 → ℤ_[3]) 0 = -1
      have hv1 : (1 : ZMod 2).val = 1 := rfl
      rw [hv1, pow_one]
      simp
    rw [hlhs] at h0
    exact (by norm_num : (-1 : ℤ_[3]) ≠ 0) h0

/-- **Concrete Witness 2c (dyadic tame prime $(\ell, p) = (2, 3)$, $u = 5 \in 1 + 4\mathbb{Z}_2$)**:
for every $n \in \mathbb{N}$, $v_2(5^{3^n} - 1) = 2$ in $\mathbb{Z}_2$. -/
theorem witness_two_three_dyadic_valuation_eq_two (n : ℕ) :
    (((5 : ℤ_[2]) ^ (3 ^ n) - 1)).valuation = 2 := by
  have h5 : IsUnit (5 : ℤ_[2]) :=
    PadicInt.isUnit_natCast_of_coprime (by decide : Nat.Coprime 2 5)
  have hu1 : (2 : ℤ_[2]) ∣ (h5.unit : ℤ_[2]) - 1 := by
    rw [IsUnit.unit_spec]
    exact ⟨2, by ring⟩
  have hstep := padicInt_valuation_pow_prime_pow_sub_one (ℓ := 2) (p := 3) (by decide) hu1 n
  rw [Units.val_pow_eq_pow_val, IsUnit.unit_spec] at hstep
  rw [hstep, show (5 : ℤ_[2]) - 1 = ((2 ^ 2 : ℕ) : ℤ_[2]) by norm_num,
    PadicInt.valuation_natCast, Nat.padicValNat_def, Nat.multiplicity_prime_pow]

/-- **Concrete Witness 2d (dyadic tame prime $(\ell, p) = (2, 3)$ with even twist $i = 2$)**:
for every $n \in \mathbb{N}$, $v_2(5^{2 \cdot 3^n} - 1) = 3$ in $\mathbb{Z}_2$. -/
theorem witness_two_three_dyadic_twist_two_valuation_eq_three (n : ℕ) :
    (((5 : ℤ_[2]) ^ (2 * 3 ^ n) - 1)).valuation = 3 := by
  have h5 : IsUnit (5 : ℤ_[2]) :=
    PadicInt.isUnit_natCast_of_coprime (by decide : Nat.Coprime 2 5)
  set u5 : ℤ_[2]ˣ := h5.unit
  have hu1 : (2 : ℤ_[2]) ∣ (u5 : ℤ_[2]) - 1 := by
    rw [IsUnit.unit_spec]
    exact ⟨2, by ring⟩
  have hu2 : (2 : ℕ) = 2 → (4 : ℤ_[2]) ∣ (u5 : ℤ_[2]) - 1 := fun _h ↦ by
    rw [IsUnit.unit_spec]
    exact ⟨1, by ring⟩
  have hne : u5 ≠ 1 := by
    intro h
    have hv : (u5 : ℤ_[2]) = 1 := congrArg Units.val h
    rw [IsUnit.unit_spec] at hv
    exact (by norm_num : (5 : ℤ_[2]) ≠ 1) hv
  have hstep := padicInt_valuation_zpow_mul_prime_pow_sub_one (ℓ := 2) (p := 3) (by decide)
    hu1 hu2 hne (i := 2) (by decide) n
  have hi2 := padicInt_valuation_zpow_sub_one hu1 hu2 hne (i := 2) (by decide)
  have hpow : ((u5 ^ ((2 : ℤ) * ((3 : ℕ) : ℤ) ^ n) : ℤ_[2]ˣ) : ℤ_[2]) =
      (5 : ℤ_[2]) ^ (2 * 3 ^ n) := by
    have he : ((2 : ℤ) * ((3 : ℕ) : ℤ) ^ n) = ((2 * 3 ^ n : ℕ) : ℤ) := by
      push_cast
      rfl
    rw [he, zpow_natCast, Units.val_pow_eq_pow_val, IsUnit.unit_spec]
  have hval5 : ((u5 : ℤ_[2]) - 1).valuation = 2 := by
    rw [IsUnit.unit_spec, show (5 : ℤ_[2]) - 1 = ((2 ^ 2 : ℕ) : ℤ_[2]) by norm_num,
      PadicInt.valuation_natCast, Nat.padicValNat_def, Nat.multiplicity_prime_pow]
  have hpv2 : padicValNat 2 (2 : ℤ).natAbs = 1 := by
    change padicValNat 2 2 = 1
    rw [Nat.padicValNat_def, Nat.Prime.multiplicity_self]
  rw [← hpow, hstep, hi2, hval5, hpv2]

/-- Unipotent $\mathbb{Z}/3\mathbb{Z}$-representation $[a] \cdot x = (1 + 3 a) x$ on
$\mathbb{Z}/9\mathbb{Z}$. -/
def unipotentZModNineRep :
    Representation (ZMod 9) (Multiplicative (ZMod 3)) (ZMod 9) where
  toFun g :=
    { toFun := fun x ↦ (1 + 3 * ((Multiplicative.toAdd g).val : ZMod 9)) * x
      map_add' := fun x y ↦ mul_add _ x y
      map_smul' := fun r x ↦ by
        simp only [smul_eq_mul, RingHom.id_apply]
        ring }
  map_one' := LinearMap.ext fun x ↦ by simp
  map_mul' g h := LinearMap.ext fun x ↦ by
    change (1 + 3 * ((Multiplicative.toAdd (g * h)).val : ZMod 9)) * x =
      (1 + 3 * ((Multiplicative.toAdd g).val : ZMod 9)) *
        ((1 + 3 * ((Multiplicative.toAdd h).val : ZMod 9)) * x)
    rw [toAdd_mul]
    set a := Multiplicative.toAdd g
    set b := Multiplicative.toAdd h
    have hab : ∀ u v : ZMod 3,
        (1 + 3 * (u.val : ZMod 9)) * (1 + 3 * (v.val : ZMod 9)) =
          1 + 3 * (((u + v).val : ℕ) : ZMod 9) := by decide
    rw [← mul_assoc, hab a b]

/-- **Equal-prime sharpness on $\mathbb{Z}/9\mathbb{Z}$**: direct-sum splitting between invariants
and augmentation submodule fails (`¬ IsCompl`). -/
theorem counterexample_three_zmod_nine_not_isCompl :
    ¬ IsCompl unipotentZModNineRep.invariants
      (Representation.Coinvariants.ker unipotentZModNineRep) := by
  intro hc
  have h3_inv : (3 : ZMod 9) ∈ unipotentZModNineRep.invariants := by
    intro g
    set a := Multiplicative.toAdd g
    have h : ∀ u : ZMod 3, (1 + 3 * (u.val : ZMod 9)) * (3 : ZMod 9) = 3 := by decide
    exact h a
  have h3_ker : (3 : ZMod 9) ∈
      Representation.Coinvariants.ker unipotentZModNineRep :=
    Representation.Coinvariants.mem_ker_of_eq (Multiplicative.ofAdd (1 : ZMod 3))
      (1 : ZMod 9) (3 : ZMod 9) (by decide)
  have hmem : (3 : ZMod 9) ∈
      unipotentZModNineRep.invariants ⊓
        Representation.Coinvariants.ker unipotentZModNineRep :=
    ⟨h3_inv, h3_ker⟩
  rw [hc.inf_eq_bot, Submodule.mem_bot] at hmem
  exact (by decide : (3 : ZMod 9) ≠ 0) hmem

/-- **Equal-prime wild valuation formula ($\ell = p = 3$)**: for $u = 4 \in 1 + 3\mathbb{Z}_3$ and
every $n \in \mathbb{N}$, $v_3(4^{3^n} - 1) = n + 1$. -/
theorem counterexample_three_wild_valuation_eq_add_one (n : ℕ) :
    (((4 : ℤ_[3]) ^ (3 ^ n) - 1)).valuation = n + 1 := by
  have h4 : IsUnit (4 : ℤ_[3]) :=
    PadicInt.isUnit_natCast_of_coprime (by decide : Nat.Coprime 3 4)
  set u4 : ℤ_[3]ˣ := h4.unit
  have hu1 : (3 : ℤ_[3]) ∣ (u4 : ℤ_[3]) - 1 := by
    rw [IsUnit.unit_spec]
    exact ⟨1, by ring⟩
  have hu2 : (3 : ℕ) = 2 → (4 : ℤ_[3]) ∣ (u4 : ℤ_[3]) - 1 := fun h ↦ absurd h (by decide)
  have hne : u4 ≠ 1 := by
    intro h
    have hv : (u4 : ℤ_[3]) = 1 := congrArg Units.val h
    rw [IsUnit.unit_spec] at hv
    exact (by norm_num : (4 : ℤ_[3]) ≠ 1) hv
  have hstep := padicInt_wild_valuation_zpow_mul_prime_pow_sub_one (p := 3) hu1 hu2 hne
    (i := 1) (by decide) n
  have hpow : ((u4 ^ ((1 : ℤ) * ((3 : ℕ) : ℤ) ^ n) : ℤ_[3]ˣ) : ℤ_[3]) =
      (4 : ℤ_[3]) ^ (3 ^ n) := by
    have he : ((1 : ℤ) * ((3 : ℕ) : ℤ) ^ n) = ((3 ^ n : ℕ) : ℤ) := by simp
    rw [he, zpow_natCast, Units.val_pow_eq_pow_val, IsUnit.unit_spec]
  rw [← hpow, hstep, zpow_one, IsUnit.unit_spec,
    show (4 : ℤ_[3]) - 1 = ((3 : ℕ) : ℤ_[3]) by norm_num, PadicInt.valuation_natCast,
    Nat.padicValNat_def, Nat.Prime.multiplicity_self, add_comm]

/-- **Equal-prime wild unboundedness**: at $\ell = p = 3$ and $u = 4$, for every bound
$B \in \mathbb{N}$ there exists $n \in \mathbb{N}$ with $B < v_3(4^{3^n} - 1)$. -/
theorem counterexample_three_wild_valuation_unbounded (B : ℕ) :
    ∃ n : ℕ, B < (((4 : ℤ_[3]) ^ (3 ^ n) - 1)).valuation := by
  refine ⟨B, ?_⟩
  rw [counterexample_three_wild_valuation_eq_add_one B]
  omega

/-- **Wild induced-layer linear-times-exponential growth ($\ell = p = 3$)**: on
$M_n = (\mathbb{Z}/3^n\mathbb{Z} \to \mathbb{Z}_3^r)$, the $3$-adic valuation of
$|M_n / (1 - 4^{3^n}) M_n|$ equals $r (n + 1) 3^n$ (strictly violating pure $C \cdot 3^n$ bounds
for $r \ge 1$). -/
theorem counterexample_three_wild_level_valuation_eq (r n : ℕ) :
    padicValNat 3
      (Nat.card (QuotSMulTop (1 - (4 : ℤ_[3]) ^ (3 ^ n))
        (ZMod (3 ^ n) → Fin r → ℤ_[3]))) = r * (n + 1) * 3 ^ n := by
  set d : ℤ_[3] := 1 - (4 : ℤ_[3]) ^ (3 ^ n)
  have hd_assoc : Associated d ((4 : ℤ_[3]) ^ (3 ^ n) - 1) := by
    refine ⟨-1, ?_⟩
    rw [Units.val_neg, Units.val_one]
    ring
  have hd_val : d.valuation = n + 1 :=
    (valuation_eq_of_associated hd_assoc).trans (counterexample_three_wild_valuation_eq_add_one n)
  have hd_ne : d ≠ 0 := by
    intro h0
    have hv0 : ((0 : ℤ_[3])).valuation = n + 1 := by
      rw [← h0]
      exact hd_val
    have hv_zero : ((0 : ℤ_[3])).valuation = 0 := PadicInt.valuation_zero
    omega
  have hrank : Module.finrank ℤ_[3] (ZMod (3 ^ n) → Fin r → ℤ_[3]) = 3 ^ n * r := by
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, ZMod.card,
      Module.finrank_fin_fun, smul_eq_mul]
  rw [QuotSMulTop.natCard_eq_pow_finrank, PadicInt.natCard_quotient_span hd_ne, hrank, hd_val,
    ← pow_mul, Nat.padicValNat_def, Nat.multiplicity_prime_pow]
  ring

end ConcreteWitnessesAndWildSharpness

end EtaleCohomology.TowerDescent
