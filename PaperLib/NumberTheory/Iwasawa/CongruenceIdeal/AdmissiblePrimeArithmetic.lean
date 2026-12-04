/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.NumberTheory.Padics.PadicIntegers

import Mathlib.Data.Nat.Totient
import Mathlib.Data.ZMod.Units
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.ZMod.UnitsCyclic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Admissible-Prime Arithmetic and Cyclotomic Character Separation Modulo $\ell$

Elementary number-theoretic admissibility conditions and mod-$\ell$ unit character separation used
in rank-$3$ unitary congruence and plus-Shafarevich–Tate descent:

* `IsU3CongruenceAdmissiblePrime`: prime $\ell \nmid 2N$ lying either in the Fontaine–Laffaille
  regime $2e + 1 < \ell$ or the large-prime regime $\ell \ge 11$ with $\varphi(\ell) \nmid 2e$ and
  $\ell \nmid [E : \mathbb{Q}]$.
* `five_le_and_not_totient_dvd_of_isU3CongruenceAdmissiblePrime`: deduces $\ell \ge 5$,
  $\varphi(\ell) \nmid 2e$, $\varphi(\ell) \nmid e$, invertibility of $2, 3$ in $\mathbb{Z}_\ell$,
  and nonvanishing of $2, 3$ in $\mathbb{Z}/\ell\mathbb{Z}$.
* `eisenstein_modEll_characters_pairwise_distinct`: exhibits
  $u \in (\mathbb{Z}/\ell\mathbb{Z})^\times$ for which $1$, $u^e$, and $u^{2e}$ are pairwise
  distinct.

## References

* J. Bellaïche and G. Chenevier, *Families of Galois representations and Selmer groups*,
  Astérisque **324** (2009), Société Mathématique de France.
* J. A. Thorne, *On the automorphy of $\ell$-adic Galois representations with small residual
  image*, J. Inst. Math. Jussieu **11** (2012), no. 4, 855–920.
-/

public section

noncomputable section

namespace PaperLib.NumberTheory.Iwasawa.CongruenceIdeal

/-- **Admissible Prime for Rank-$3$ Unitary Congruences**: prime `ℓ` in either the
Fontaine–Laffaille regime `2 * e + 1 < ℓ` or the non-FL large-prime regime
`11 ≤ ℓ ∧ ¬ (ℓ.totient ∣ 2 * e) ∧ ¬ (ℓ ∣ [E : ℚ])`, with `¬ (ℓ ∣ 2 * N)`. -/
@[expose] def IsU3CongruenceAdmissiblePrime (E : Type*) [Field E] [NumberField E]
    (N e ℓ : ℕ) : Prop :=
  ℓ.Prime ∧
    (2 * e + 1 < ℓ ∨
      (11 ≤ ℓ ∧ ¬ (ℓ.totient ∣ 2 * e) ∧ ¬ (ℓ ∣ Module.finrank ℚ E))) ∧
    ¬ (ℓ ∣ 2 * N)

/-- **Uniform Arithmetic Consequences of Both Admissibility Branches**:
for any `1 ≤ e` and `IsU3CongruenceAdmissiblePrime E N e ℓ`, unconditionally deduces `5 ≤ ℓ`,
`¬ (ℓ.totient ∣ 2 * e)`, `¬ (ℓ.totient ∣ e)`, invertibility of `2` and `3` in `ℤ_[ℓ]`, and
nonvanishing of `2` and `3` in `ZMod ℓ`. -/
theorem five_le_and_not_totient_dvd_of_isU3CongruenceAdmissiblePrime
    {E : Type*} [Field E] [NumberField E] {N e ℓ : ℕ} [hℓFact : Fact ℓ.Prime]
    (he : 1 ≤ e) (hAdm : IsU3CongruenceAdmissiblePrime E N e ℓ) :
    5 ≤ ℓ ∧ ¬ (ℓ.totient ∣ 2 * e) ∧ ¬ (ℓ.totient ∣ e) ∧
      IsUnit (2 : ℤ_[ℓ]) ∧ IsUnit (3 : ℤ_[ℓ]) ∧
      (2 : ZMod ℓ) ≠ 0 ∧ (3 : ZMod ℓ) ≠ 0 := by
  rcases hAdm with ⟨hℓ, hBr, _⟩
  have h5 : 5 ≤ ℓ := by
    rcases hBr with hFL | ⟨h11, _, _⟩
    · by_contra hlt
      have hgt3 : 3 < ℓ := by omega
      have h4 : ℓ = 4 := by omega
      subst h4
      exact absurd hℓ (by decide)
    · omega
  have hnot2e : ¬ (ℓ.totient ∣ 2 * e) := by
    rcases hBr with hFL | ⟨_, hnd, _⟩
    · rw [Nat.totient_prime hℓ]
      intro hdvd
      have hle : ℓ - 1 ≤ 2 * e := Nat.le_of_dvd (by omega) hdvd
      omega
    · exact hnd
  have hnote : ¬ (ℓ.totient ∣ e) := fun hdvd ↦ hnot2e (dvd_mul_of_dvd_right hdvd 2)
  have hcop2 : ¬ (ℓ ∣ 2) := fun hdvd ↦ by
    have := Nat.le_of_dvd (by norm_num) hdvd; omega
  have hcop3 : ¬ (ℓ ∣ 3) := fun hdvd ↦ by
    have := Nat.le_of_dvd (by norm_num) hdvd; omega
  have hu2 : IsUnit (2 : ℤ_[ℓ]) :=
    PadicInt.isUnit_iff.mpr
      (PadicInt.norm_natCast_eq_one_iff.mpr (hℓ.coprime_iff_not_dvd.mpr hcop2))
  have hu3 : IsUnit (3 : ℤ_[ℓ]) :=
    PadicInt.isUnit_iff.mpr
      (PadicInt.norm_natCast_eq_one_iff.mpr (hℓ.coprime_iff_not_dvd.mpr hcop3))
  have hz2 : (2 : ZMod ℓ) ≠ 0 := fun h0 ↦ hcop2 ((ZMod.natCast_eq_zero_iff 2 ℓ).mp h0)
  have hz3 : (3 : ZMod ℓ) ≠ 0 := fun h0 ↦ hcop3 ((ZMod.natCast_eq_zero_iff 3 ℓ).mp h0)
  exact ⟨h5, hnot2e, hnote, hu2, hu3, hz2, hz3⟩

/-- **Pairwise Distinct Residual Eisenstein Characters Modulo `ℓ`**:
for any `1 ≤ e` and `IsU3CongruenceAdmissiblePrime E N e ℓ`, there exists a primitive
unit `u : (ZMod ℓ)ˣ` (any generator of `(ZMod ℓ)ˣ`) for which `1`, `u ^ e`, and
`u ^ (2 * e)` are pairwise distinct in `(ZMod ℓ)ˣ`. -/
theorem eisenstein_modEll_characters_pairwise_distinct
    {E : Type*} [Field E] [NumberField E] {N e ℓ : ℕ} [hℓFact : Fact ℓ.Prime]
    (he : 1 ≤ e) (hAdm : IsU3CongruenceAdmissiblePrime E N e ℓ) :
    ∃ u : (ZMod ℓ)ˣ, u ^ (2 * e) ≠ 1 ∧ u ^ e ≠ 1 ∧ u ^ (2 * e) ≠ u ^ e := by
  have ⟨_, hnot2e, hnote, _, _, _, _⟩ :=
    five_le_and_not_totient_dvd_of_isU3CongruenceAdmissiblePrime he hAdm
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod ℓ)ˣ)
  have hord : orderOf g = ℓ.totient := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units,
      Nat.totient_prime hℓFact.out]
  have h2e : g ^ (2 * e) ≠ 1 := fun h1 ↦ hnot2e (hord ▸ orderOf_dvd_of_pow_eq_one h1)
  have he1 : g ^ e ≠ 1 := fun h1 ↦ hnote (hord ▸ orderOf_dvd_of_pow_eq_one h1)
  have hne : g ^ (2 * e) ≠ g ^ e := fun heq ↦ he1 <| by
    have hmul : g ^ e * g ^ e = g ^ e * 1 := by
      rw [← pow_add, ← two_mul, mul_one]; exact heq
    exact mul_left_cancel hmul
  exact ⟨g, h2e, he1, hne⟩

end PaperLib.NumberTheory.Iwasawa.CongruenceIdeal
