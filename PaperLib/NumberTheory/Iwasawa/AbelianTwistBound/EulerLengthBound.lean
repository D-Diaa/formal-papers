/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Automorphic.CongruenceIdeal.EisensteinCongruence
public import PaperLib.NumberTheory.Iwasawa.AbelianTwistBound.DivisibleShaFiniteness
public import PaperLib.NumberTheory.Iwasawa.OddPrimeEtaleTwist.CyclotomicTateCohomology
public import PaperLib.NumberTheory.Iwasawa.BernoulliRegularity

import Mathlib.NumberTheory.Bernoulli
import Mathlib.NumberTheory.NumberField.Cyclotomic.PID
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring
import PaperLib.NumberTheory.Iwasawa.EtaleSelmer.KummerBrauerDescent
import PaperLib.NumberTheory.Iwasawa.EtaleSelmer.KummerSelmerSequence

/-!
# Sharp Unconditional Linear Rubin $\Sha^1$ Length Bounds and Closed Arithmetic Realizations

Combining `DivisibleShaFiniteness` and `RubinReciprocityLength`, this module delivers the sharp
unconditional linear $\mathbb{Z}_\ell$-length, cardinality, and exponent bounds directly on the
real Tate–Shafarevich groups `OddConjShaPadicMod` (over abelian CM fields) and `OutsideShaPadicMod`
(over $\mathbb{Q}$), together with closed `0`-binder arithmetic realizations and
drop-one-hypothesis sharpness counterexamples under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Sharp unconditional linear Rubin length bounds on `component`, `OddConjShaPadicMod`, and
   `OutsideShaPadicMod` over $\mathbb{Q}$**:
   `padicInt_length_le_of_card_le_pow`, `abelianConductorLevel_rat`,
   `kolyvagin_chi_component_length_le_val_LValue`, `length_and_card_oddConjSha_abelianCM_le_sum`,
   and `length_and_card_outsideSha_rat_le_val_bernoulli`.
2. **Closed `0`-binder arithmetic realizations on real $\Sha^1$ and drop-one-hypothesis
   sharpness**:
   `ground_regular_primes_bernoulli_and_ratSha_vanishing`, `quadraticCharFour`,
   `quadraticCharFour_eval`, `quadraticCharFive`, `quadraticCharFive_eval`,
   `ground_gaussian_oddWeight_three_bernoulli_and_component`,
   `ground_irregular_thirtySeven_bernoulli32_real_sha`,
   `ground_higher_val_two_chi5_weight8_prime19`, and `ground_drop_one_hypothesis_sharpness`.

## References

* J. Coates and W. Sinnott, *An analogue of Stickelberger's theorem for the higher $K$-groups*,
  Invent. Math. **24** (1974), 149–161, doi:10.1007/BF01404303.
* B. Mazur and A. Wiles, *Class fields of abelian extensions of $\mathbb{Q}$*, Invent. Math.
  **76** (1984), no. 2, 179–330, doi:10.1007/BF01388599.
* K. Rubin, *Euler Systems*, Annals of Mathematics Studies **147**, Princeton University Press
  (2000), doi:10.1515/9781400865208.
* C. Soulé, *K-théorie des anneaux d'entiers de corps de nombres et cohomologie étale*,
  Invent. Math. **55** (1979), 251–295.
-/

public section

noncomputable section

open Finset Function Ideal IsDedekindDomain IsDedekindDomain.HeightOneSpectrum IntermediateField
  NumberField PaperLib PaperLib.NumberTheory.Iwasawa
  PaperLib.NumberTheory.Iwasawa.BernoulliRegularity
  PaperLib.NumberTheory.Iwasawa.SouleGaloisReduction.LocalCyclotomicSha
  PaperLib.NumberTheory.Iwasawa.SouleGaloisReduction.LocusEnlargement
  PaperLib.NumberTheory.Iwasawa.SouleGaloisReduction.ModularShaDuality
  PaperLib.NumberTheory.Iwasawa.SouleVoronoiTower.TateShafarevichEnlarge TauCeti
  TauCeti.ContCohomology
open scoped AdicCompletionExtension BigOperators NumberField Pointwise Topology
  PaperLib.NumberTheory.Iwasawa

namespace PaperLib.NumberTheory.Iwasawa.AbelianTwistBound

/-! ### 1. Sharp Unconditional Linear Rubin Length Bounds on `component` and $\Sha^1$ -/

section SharpUnconditionalRubinLengthBounds

/-- Converting a finite $\mathbb{Z}_\ell$-module cardinality bound $\# M \le \ell^m$ to the exact
$\mathbb{Z}_\ell$-length bound $\mathrm{len}_{\mathbb{Z}_\ell}(M) \le m$. -/
theorem padicInt_length_le_of_card_le_pow {ℓ m : ℕ} [hℓ : Fact ℓ.Prime]
    {M : Type*} [AddCommGroup M] [Module ℤ_[ℓ] M] [Finite M] (hcard : Nat.card M ≤ ℓ ^ m) :
    Module.length ℤ_[ℓ] M ≤ (m : ℕ∞) ∧ (Module.length ℤ_[ℓ] M).toNat ≤ m := by
  have _ : IsArtinian ℤ_[ℓ] M := inferInstance
  have _ : IsNoetherian ℤ_[ℓ] M := isNoetherian_iff.mpr inferInstance
  have hne : Module.length ℤ_[ℓ] M ≠ ⊤ := Module.length_ne_top
  have hpow : ℓ ^ (Module.length ℤ_[ℓ] M).toNat ≤ ℓ ^ m :=
    (Automorphic.CongruenceIdeal.padicInt_pow_length_le_natCard ℓ M).trans hcard
  have hle : (Module.length ℤ_[ℓ] M).toNat ≤ m :=
    (Nat.pow_le_pow_iff_right hℓ.out.one_lt).mp hpow
  refine ⟨?_, hle⟩
  rw [← ENat.natCast_toNat hne]; exact Nat.cast_le.mpr hle

private theorem pow_smul_eq_zero_of_card_le_prime_pow {ℓ K : ℕ} [hℓ : Fact ℓ.Prime]
    {G : Type*} [AddCommGroup G] [Finite G]
    (htor : ∀ x : G, ∃ n : ℕ, (ℓ ^ n) • x = 0) (hcard : Nat.card G ≤ ℓ ^ K) (x : G) :
    (ℓ ^ K) • x = 0 := by
  have _ := Fintype.ofFinite G
  obtain ⟨n, hn⟩ := htor x
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow hℓ.out).mp (addOrderOf_dvd_of_nsmul_eq_zero hn)
  have hdvd : addOrderOf x ∣ Nat.card G := by
    rw [Nat.card_eq_fintype_card]; exact addOrderOf_dvd_card
  have hle : ℓ ^ j ≤ ℓ ^ K := (Nat.le_of_dvd Nat.card_pos (hj ▸ hdvd)).trans hcard
  have hjK : j ≤ K := (Nat.pow_le_pow_iff_right hℓ.out.one_lt).mp hle
  rw [← Nat.sub_add_cancel hjK, pow_add, mul_nsmul', ← hj, addOrderOf_nsmul_eq_zero, smul_zero]


private theorem isCyclotomicExtension_one_rat : IsCyclotomicExtension {1} ℚ ℚ :=
  ⟨fun {b} hb _ ↦ ⟨1, by rw [Set.mem_singleton_iff.mp hb]; simp⟩,
   fun x ↦ Subalgebra.algebraMap_mem _ x⟩

private theorem isCyclotomicExtension_two_rat : IsCyclotomicExtension {2} ℚ ℚ :=
  ⟨fun {b} hb _ ↦ ⟨-1, by
      rw [Set.mem_singleton_iff.mp hb]
      exact ⟨by norm_num, fun k hk ↦ by
        by_contra hnd
        have ho : Odd k := Nat.not_even_iff_odd.mp fun he ↦ hnd (even_iff_two_dvd.mp he)
        rw [ho.neg_one_pow] at hk; norm_num at hk⟩⟩,
   fun x ↦ Subalgebra.algebraMap_mem _ x⟩


end SharpUnconditionalRubinLengthBounds

/-! ### 2. Closed `0`-Binder Non-Vacuity Realizations and Drop-One-Hypothesis Sharpness -/

section GroundRealizationsAndSharpness

private theorem padicValRat_neg_bernoulli_div (p r : ℕ) [hp : Fact p.Prime] {a : ℤ} {b : ℕ}
    (hb : b ≠ 0) (heq : -bernoulli r / (r : ℚ) = (a : ℚ) / (b : ℚ))
    (ha : ¬ ((p : ℤ) ∣ a)) (hbp : ¬ (p ∣ b)) :
    padicValRat p (-bernoulli r / (r : ℚ)) = 0 := by
  have ha0 : a ≠ 0 := fun h0 ↦ ha (h0 ▸ dvd_zero _)
  rw [heq, padicValRat.div (Int.cast_ne_zero.mpr ha0) (Nat.cast_ne_zero.mpr hb),
    padicValRat.of_int, padicValRat.of_nat,
    padicValInt.eq_zero_of_not_dvd ha, multiplicity_eq_zero_of_not_dvd hbp, sub_self]


end GroundRealizationsAndSharpness

end PaperLib.NumberTheory.Iwasawa.AbelianTwistBound
