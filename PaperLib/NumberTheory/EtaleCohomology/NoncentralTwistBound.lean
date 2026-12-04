module

public import PaperLib.NumberTheory.EtaleCohomology.IwasawaDescent.CyclicHochschildSerre
public import PaperLib.NumberTheory.EtaleCohomology.IwasawaDescent.LimitKernelControl
public import PaperLib.NumberTheory.EtaleCohomology.IwasawaDescent.TameTowerBound
public import PaperLib.NumberTheory.EtaleCohomology.IwasawaDescent.TateTwistAlgebra
public import PaperLib.NumberTheory.EtaleCohomology.IwasawaDescent.TwistedCoinvariantQuotient
public import PaperLib.NumberTheory.EtaleCohomology.IwasawaDescent.WildTwistGrowth
public import PaperLib.NumberTheory.EtaleCohomology.TowerCoinvariantDescent
public import PaperLib.NumberTheory.GaloisRepresentation.TateTwist
public import PaperLib.NumberTheory.Iwasawa.GrowthFormula

import PaperLib.NumberTheory.Iwasawa.Nakayama
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.NumberTheory.Multiplicity
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import TauCeti.NumberTheory.Padics.PadicIntegers
import TauCeti.RingTheory.DiscreteValuationRing.Basic
import TauCeti.RingTheory.Iwasawa.CyclotomicGrowth
import TauCeti.RingTheory.Iwasawa.StructureTheorem
import TauCeti.RingTheory.Polynomial.Distinguished
import TauCeti.RingTheory.Polynomial.Eisenstein.DiscreteValuationRing
import TauCeti.RingTheory.PowerSeries.Weierstrass.DiscreteValuationRing
import TauCeti.RingTheory.PowerSeries.Weierstrass.Norm
import TauCeti.RingTheory.QuotSMulTop
import TauCeti.RingTheory.RegularLocalRing.PowerSeries

/-!
# Noncentral Tate-Twist Growth Dichotomy Along $\mathbb{Z}_p$-Towers

Along a $\mathbb{Z}_p$-tower $K_\infty / K$ with $\Gamma \cong \mathbb{Z}_p$ and finite layers
$G_n \cong \mathbb{Z} / p^n \mathbb{Z}$, the $\ell$-adic cohomology of noncentral Tate twists
$\mathbb{Z}_\ell(i)$ ($i \neq 0$) obeys a prime-to-$p$ vs. $p$-primary dichotomy, following C. Soulé
(1999), *Perfect forms and the Vandiver conjecture*, J. Reine Angew. Math. **517**, 209–221, and
J. Neukirch, A. Schmidt, and K. Wingberg (2008), *Cohomology of Number Fields*, 2nd ed., Springer,
Ch. VIII–XI:
1. **Tame ($\ell \neq p$)**: invertibility of $p^n$ stabilizes Reynolds projectors and fixed-rank
   coinvariants at $O(1)$, makes positive-degree Hochschild–Serre chain inflations isomorphisms,
   and bounds level-$n$ Shapiro products by $(r \, v_\ell(u^i - 1)) p^n$.
2. **Wild ($\ell = p$)**: outside a finite set $E_{\mathrm{exc}} \subset \mathbb{Z}$ of size at most
   $\lambda_{\mathcal{O}}(M) \, p^{\lambda_{\mathcal{O}}(M) e + 1}$ (and for $\lvert i \rvert > B$),
   both $M^{(u, i)} / \omega_{p, n}$ and $M^{(u, i)}[\omega_{p, n}]$ are finite, every four-term
   descent tower $H_n(i)$ satisfies $\lvert v_p(\lvert H_n(i) \rvert) -
   \mathfrak{m}_{p, \mathcal{O}}(M, n) \rvert \le C_i$, and $\mu = 0$ gives linear $O(n)$ bounds.
3. **Multi-prime products and witnesses**: $v_q(\lvert A \rvert) = 0$ for $q \neq \ell$ isolates
   wild and tame factors, realized at $(\ell, p) = (5, 3)$ vs. $(3, 3)$, $p = 5$ with
   $(\mu, \lambda) = (1, 2)$, and $(\ell, p) = (2, 3)$, with $i = 0$ and $i = -1$ counterexamples.

## Main declarations

* `tameTwistValuation`, `tameInducedCeiling`, `wildIwasawaMainTerm`, `padicWildMainTerm`.
* `galois_tateTwist_add_and_neg_cancel`, `galoisCyclicQuotientTameInvariantsEquivCoinvariants`,
  `galois_cyclicQuotient_tame_natCard_invariants`, `galois_tateTwist_prime_pow_quotient_natCard`,
  `tame_tower_reynolds_and_padicValNat_stabilize`, `tame_hochschildSerre_tower_stabilization`,
  `tame_fixed_vs_induced_noncentral_twist_bounds`.
* `finite_omegaTorsion_of_forall_finite_quotSMulTop`, `twisted_fourTerm_descent_iwasawa_growth`,
  `twisted_shortExact_descent_exact_growth`, `soule_wild_cohomological_descent`,
  `soule_wild_cohomological_descent_padicInt`, `soule_simultaneous_pair_twist_descent_padicInt`,
  `twisted_linear_descent_of_moduleFinite`, `soule_linear_wild_descent_of_moduleFinite_padicInt`,
  `soule_padicInt_avoidsTwistedSupport`.
* `padicValNat_natCard_eq_zero_of_ne_padicInt_module`, `noncentral_twist_anchor_prime_dichotomy`,
  `multiPrime_noncentral_twist_product_dichotomy`,
  `multiPrime_stabilized_and_induced_product_bounds`.
* `dualPrime_three_five_noncentral_twist_realization`,
  `mixed_padicFive_and_dyadic_noncentral_realization`,
  `central_twist_zero_infinite_counterexample`,
  `exceptional_noncentral_twist_infinite_counterexample`.
-/

@[expose] public section

open CategoryTheory.Limits EtaleCohomology.TowerDescent Function IsLocalRing Polynomial PowerSeries
open scoped CategoryTheory Pointwise Polynomial PowerSeries

namespace EtaleCohomology.NoncentralTwist

/-! ### 1. Tame Twist Ceilings and Wild Iwasawa Main Terms -/

section TwistInvariantsAndMainTerms

private lemma padicInt_valuation_eq_of_associated {ℓ : ℕ} [Fact ℓ.Prime] {a b : ℤ_[ℓ]}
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

/-- The $\ell$-adic valuation $\tau_\ell(u, i) = v_\ell(u^i - 1) \in \mathbb{N}$. -/
noncomputable def tameTwistValuation {ℓ : ℕ} [Fact ℓ.Prime] (u : ℤ_[ℓ]ˣ) (i : ℤ) : ℕ :=
  (((u ^ i : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) - 1).valuation

/-- Definitional expansion of `tameTwistValuation`. -/
theorem tameTwistValuation_def {ℓ : ℕ} [Fact ℓ.Prime] (u : ℤ_[ℓ]ˣ) (i : ℤ) :
    tameTwistValuation u i = (((u ^ i : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) - 1).valuation := rfl

/-- Central-twist vanishing of `tameTwistValuation`. -/
@[scoped simp] theorem tameTwistValuation_zero {ℓ : ℕ} [Fact ℓ.Prime] (u : ℤ_[ℓ]ˣ) :
    tameTwistValuation u 0 = 0 := by
  rw [tameTwistValuation_def, zpow_zero, Units.val_one, sub_self, PadicInt.valuation_zero]

/-- Negation symmetry $\tau_\ell(u, -i) = \tau_\ell(u, i)$. -/
@[scoped simp] theorem tameTwistValuation_neg {ℓ : ℕ} [Fact ℓ.Prime] (u : ℤ_[ℓ]ˣ) (i : ℤ) :
    tameTwistValuation u (-i) = tameTwistValuation u i := by
  rw [tameTwistValuation_def, tameTwistValuation_def, zpow_neg]
  set w : ℤ_[ℓ]ˣ := u ^ i
  refine padicInt_valuation_eq_of_associated (Associated.symm ⟨-(w⁻¹), ?_⟩)
  rw [Units.val_neg]
  calc ((w : ℤ_[ℓ]) - 1) * -((w⁻¹ : ℤ_[ℓ]ˣ) : ℤ_[ℓ])
      = 1 - (w : ℤ_[ℓ]) * ((w⁻¹ : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) + (((w⁻¹ : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) - 1) := by ring
    _ = ((w⁻¹ : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) - 1 := by rw [Units.mul_inv, sub_self, zero_add]

/-- The rank-$r$ tame twist valuation ceiling $\kappa_\ell(r, u, i) = r \, v_\ell(u^i - 1)$. -/
noncomputable def tameInducedCeiling {ℓ : ℕ} [Fact ℓ.Prime] (r : ℕ) (u : ℤ_[ℓ]ˣ) (i : ℤ) : ℕ :=
  r * tameTwistValuation u i

/-- Definitional expansion of `tameInducedCeiling`. -/
theorem tameInducedCeiling_def {ℓ : ℕ} [Fact ℓ.Prime] (r : ℕ) (u : ℤ_[ℓ]ˣ) (i : ℤ) :
    tameInducedCeiling r u i = r * (((u ^ i : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) - 1).valuation := rfl

/-- Rank-$0$ vanishing of `tameInducedCeiling`. -/
@[scoped simp] theorem tameInducedCeiling_zero_left {ℓ : ℕ} [Fact ℓ.Prime] (u : ℤ_[ℓ]ˣ) (i : ℤ) :
    tameInducedCeiling 0 u i = 0 := Nat.zero_mul _

/-- Central-twist vanishing of `tameInducedCeiling`. -/
@[scoped simp] theorem tameInducedCeiling_zero_right {ℓ : ℕ} [Fact ℓ.Prime] (r : ℕ) (u : ℤ_[ℓ]ˣ) :
    tameInducedCeiling r u 0 = 0 := by rw [tameInducedCeiling, tameTwistValuation_zero, mul_zero]

/-- Negation symmetry $\kappa_\ell(r, u, -i) = \kappa_\ell(r, u, i)$. -/
@[scoped simp] theorem tameInducedCeiling_neg {ℓ : ℕ} [Fact ℓ.Prime] (r : ℕ) (u : ℤ_[ℓ]ˣ) (i : ℤ) :
    tameInducedCeiling r u (-i) = tameInducedCeiling r u i := by
  rw [tameInducedCeiling, tameInducedCeiling, tameTwistValuation_neg]

/-- The wild Iwasawa main term $f \, \mu_{\mathcal{O}}(M) \, p^n + f \, e \,
\lambda_{\mathcal{O}}(M) \, n \in \mathbb{Z}$ over a discrete valuation ring $\mathcal{O}$. -/
noncomputable def wildIwasawaMainTerm (p : ℕ) (O : Type*) [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [CharP (ResidueField O) p] (M : Type*) [AddCommGroup M]
    [Module O⟦X⟧ M] (n : ℕ) : ℤ :=
  (Iwasawa.residueDegree p O : ℤ) * (TauCeti.Iwasawa.muInvariant O M : ℤ) * (p : ℤ) ^ n +
    (Iwasawa.residueDegree p O : ℤ) * (Iwasawa.ramificationIndex p O : ℤ) *
      (TauCeti.Iwasawa.lambdaInvariant O M : ℤ) * (n : ℤ)

/-- Definitional expansion of `wildIwasawaMainTerm`. -/
theorem wildIwasawaMainTerm_def (p : ℕ) (O : Type*) [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [CharP (ResidueField O) p] (M : Type*) [AddCommGroup M]
    [Module O⟦X⟧ M] (n : ℕ) : wildIwasawaMainTerm p O M n =
      (Iwasawa.residueDegree p O : ℤ) * (TauCeti.Iwasawa.muInvariant O M : ℤ) * (p : ℤ) ^ n +
        (Iwasawa.residueDegree p O : ℤ) * (Iwasawa.ramificationIndex p O : ℤ) *
          (TauCeti.Iwasawa.lambdaInvariant O M : ℤ) * (n : ℤ) := rfl

/-- The $p$-adic wild Iwasawa main term $\mu_{\mathbb{Z}_p}(M) \, p^n + \lambda_{\mathbb{Z}_p}(M) \,
n \in \mathbb{Z}$ over $\mathbb{Z}_p\llbracket X \rrbracket$. -/
noncomputable def padicWildMainTerm (p : ℕ) [Fact p.Prime] (M : Type*) [AddCommGroup M]
    [Module ℤ_[p]⟦X⟧ M] (n : ℕ) : ℤ :=
  (TauCeti.Iwasawa.muInvariant ℤ_[p] M : ℤ) * (p : ℤ) ^ n +
    (TauCeti.Iwasawa.lambdaInvariant ℤ_[p] M : ℤ) * (n : ℤ)

/-- Definitional expansion of `padicWildMainTerm`. -/
theorem padicWildMainTerm_def (p : ℕ) [Fact p.Prime] (M : Type*) [AddCommGroup M]
    [Module ℤ_[p]⟦X⟧ M] (n : ℕ) : padicWildMainTerm p M n =
      (TauCeti.Iwasawa.muInvariant ℤ_[p] M : ℤ) * (p : ℤ) ^ n +
        (TauCeti.Iwasawa.lambdaInvariant ℤ_[p] M : ℤ) * (n : ℤ) := rfl

/-- Over $\mathcal{O} = \mathbb{Z}_p$, `wildIwasawaMainTerm` reduces to `padicWildMainTerm`. -/
@[scoped simp] theorem wildIwasawaMainTerm_padicInt (p : ℕ) [Fact p.Prime] (M : Type*)
    [AddCommGroup M] [Module ℤ_[p]⟦X⟧ M] (n : ℕ) :
    wildIwasawaMainTerm p ℤ_[p] M n = padicWildMainTerm p M n := by
  rw [wildIwasawaMainTerm_def, padicWildMainTerm_def, Iwasawa.residueDegree_padicInt p,
    Iwasawa.ramificationIndex_padicInt p, Nat.cast_one]
  ring

/-- Twist-invariance of `wildIwasawaMainTerm` under `TateTwistModule u i` over a complete DVR. -/
@[scoped simp] theorem wildIwasawaMainTerm_tateTwistModule (p : ℕ) (O : Type*) [CommRing O]
    [IsDomain O] [IsDiscreteValuationRing O] [IsAdicComplete (maximalIdeal O) O]
    [CharP (ResidueField O) p] (M : Type*) [AddCommGroup M] [Module O⟦X⟧ M] (u : principalUnits O)
    (i : ℤ) (n : ℕ) :
    wildIwasawaMainTerm p O (TateTwistModule u i M) n = wildIwasawaMainTerm p O M n := by
  rw [wildIwasawaMainTerm_def, wildIwasawaMainTerm_def, muInvariant_tateTwistModule M u i,
    lambdaInvariant_tateTwistModule M u i]

/-- Twist-invariance of `padicWildMainTerm` under `TateTwistModule u i` over $\mathbb{Z}_p$. -/
@[scoped simp] theorem padicWildMainTerm_tateTwistModule (p : ℕ) [Fact p.Prime] (M : Type*)
    [AddCommGroup M] [Module ℤ_[p]⟦X⟧ M] (u : principalUnits ℤ_[p]) (i : ℤ) (n : ℕ) :
    padicWildMainTerm p (TateTwistModule u i M) n = padicWildMainTerm p M n := by
  rw [padicWildMainTerm_def, padicWildMainTerm_def, muInvariant_tateTwistModule M u i,
    lambdaInvariant_tateTwistModule M u i]

end TwistInvariantsAndMainTerms

/-! ### 2. Tame ($\ell \neq p$) Stabilization, Hochschild–Serre Descent, and Induced Ceilings -/

section TameRegime

/-- **Galois Tate-twist composition and cancellation laws** for representations of
$G_K = \mathrm{Gal}(\overline{K} / K)$ over any commutative $\mathbb{Z}_\ell$-algebra $A$. -/
theorem galois_tateTwist_add_and_neg_cancel (ℓ : ℕ) [Fact ℓ.Prime] {K A V : Type*} [Field K]
    [CommRing A] [Algebra ℤ_[ℓ] A] [AddCommGroup V] [Module A V]
    (ρ : Representation A (Field.absoluteGaloisGroup K) V) (i j : ℤ) :
    (ρ.tateTwist ℓ i).tateTwist ℓ j = ρ.tateTwist ℓ (i + j) ∧
      (ρ.tateTwist ℓ i).tateTwist ℓ (-i) = ρ ∧
      ∀ σ : Field.absoluteGaloisGroup K,
        ρ.tateTwist ℓ i σ = (TauCeti.cyclotomicCharacterPow ℓ K A i σ : A) • ρ σ :=
  ⟨ρ.tateTwist_tateTwist ℓ i j, ρ.tateTwist_neg_cancel ℓ i, ρ.tateTwist_apply ℓ i⟩

/-- **Tame Galois cyclic-quotient Reynolds equivalence ($\ell \neq p$)** along any surjection
$\pi : G_K \twoheadrightarrow \mathrm{Multiplicative}(\mathbb{Z}/p^n\mathbb{Z})$. -/
noncomputable def galoisCyclicQuotientTameInvariantsEquivCoinvariants {ℓ p n : ℕ} [Fact ℓ.Prime]
    [Fact p.Prime] (hℓp : ℓ ≠ p) {K A V : Type*} [Field K] [CommRing A] [Algebra ℤ_[ℓ] A]
    [AddCommGroup V] [Module A V] {π : Field.absoluteGaloisGroup K →* Multiplicative (ZMod (p ^ n))}
    (hπ : Surjective π) (ρ₀ : Representation A (Multiplicative (ZMod (p ^ n))) V) :
    ρ₀.invariants ≃ₗ[A] Representation.Coinvariants (ρ₀.comp π) := by
  have hcard : IsUnit (Fintype.card (Multiplicative (ZMod (p ^ n))) : A) := by
    rw [Fintype.card_multiplicative, ZMod.card, Nat.cast_pow]
    exact algebra_isUnit_prime_pow hℓp n
  exact invariantsEquivCoinvariants ρ₀ hcard ≪≫ₗ (coinvariantsEquivOfSurjective hπ ρ₀).symm

/-- **Cardinality and $\ell$-adic valuation equality** induced by
`galoisCyclicQuotientTameInvariantsEquivCoinvariants`. -/
theorem galois_cyclicQuotient_tame_natCard_invariants {ℓ p n : ℕ} [Fact ℓ.Prime] [Fact p.Prime]
    (hℓp : ℓ ≠ p) {K A V : Type*} [Field K] [CommRing A] [Algebra ℤ_[ℓ] A] [AddCommGroup V]
    [Module A V] {π : Field.absoluteGaloisGroup K →* Multiplicative (ZMod (p ^ n))}
    (hπ : Surjective π) (ρ₀ : Representation A (Multiplicative (ZMod (p ^ n))) V) :
    Nat.card ρ₀.invariants = Nat.card (Representation.Coinvariants (ρ₀.comp π)) ∧
      padicValNat ℓ (Nat.card ρ₀.invariants) =
        padicValNat ℓ (Nat.card (Representation.Coinvariants (ρ₀.comp π))) := by
  have hcard :=
    Nat.card_congr (galoisCyclicQuotientTameInvariantsEquivCoinvariants hℓp hπ ρ₀).toEquiv
  exact ⟨hcard, congrArg (padicValNat ℓ) hcard⟩

/-- **Tame Galois Frobenius coinvariant cardinality on $\mathbb{Z}_\ell^r(i)$**: if $\sigma_0 \in
G_K$ has $\ell$-adic cyclotomic value $u = \chi_{\ell, K}(\sigma_0)$ with $\ell \mid (u - 1)$
($4 \mid (u - 1)$ if $\ell = 2$) and $u \neq 1$, then for $\ell \neq p$ and $i \neq 0$, the
$\sigma_0^{p^n}$-coinvariant quotient of $\mathbb{Z}_\ell^r(i)$ has exact finite cardinality
$\ell^{\kappa_\ell(r, u, i)}$ independent of $n$. -/
theorem galois_tateTwist_prime_pow_quotient_natCard {ℓ p : ℕ} [Fact ℓ.Prime] [Fact p.Prime]
    (hℓp : ℓ ≠ p) {K : Type*} [Field K] (σ₀ : Field.absoluteGaloisGroup K)
    (hu₁ : (ℓ : ℤ_[ℓ]) ∣ ((TauCeti.localCyclotomicCharacter ℓ K σ₀ : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) - 1)
    (hu₂ : ℓ = 2 →
      (4 : ℤ_[ℓ]) ∣ ((TauCeti.localCyclotomicCharacter ℓ K σ₀ : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) - 1)
    (hu_ne : TauCeti.localCyclotomicCharacter ℓ K σ₀ ≠ 1) {i : ℤ} (hi : i ≠ 0) (r n : ℕ) :
    let u := TauCeti.localCyclotomicCharacter ℓ K σ₀
    let ρ : Representation ℤ_[ℓ] (Field.absoluteGaloisGroup K) (Fin r → ℤ_[ℓ]) :=
      (Representation.trivial ℤ_[ℓ] (Field.absoluteGaloisGroup K) (Fin r → ℤ_[ℓ])).tateTwist ℓ i
    Finite ((Fin r → ℤ_[ℓ]) ⧸ LinearMap.range (ρ (σ₀ ^ (p ^ n)) - LinearMap.id)) ∧
      Nat.card ((Fin r → ℤ_[ℓ]) ⧸ LinearMap.range (ρ (σ₀ ^ (p ^ n)) - LinearMap.id)) =
        ℓ ^ tameInducedCeiling r u i ∧
      padicValNat ℓ
        (Nat.card ((Fin r → ℤ_[ℓ]) ⧸ LinearMap.range (ρ (σ₀ ^ (p ^ n)) - LinearMap.id))) =
        tameInducedCeiling r u i := by
  intro u ρ
  set c : ℤ_[ℓ] := ((u ^ (i * (p : ℤ) ^ n) : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) - 1
  have hc_ne : c ≠ 0 := padicInt_zpow_mul_prime_pow_sub_one_ne_zero hu₁ hu₂ hu_ne hi n
  have hc_val : c.valuation = tameTwistValuation u i := by
    rw [tameTwistValuation_def]
    exact padicInt_valuation_zpow_mul_prime_pow_sub_one hℓp hu₁ hu₂ hu_ne hi n
  have hrange : LinearMap.range (ρ (σ₀ ^ (p ^ n)) - LinearMap.id) =
      c • (⊤ : Submodule ℤ_[ℓ] (Fin r → ℤ_[ℓ])) := by
    have hact : ∀ v : Fin r → ℤ_[ℓ],
        ((ρ (σ₀ ^ (p ^ n)) - LinearMap.id : Module.End ℤ_[ℓ] (Fin r → ℤ_[ℓ]))) v = c • v :=
      fun v ↦ by
        rw [LinearMap.sub_apply, LinearMap.id_apply]
        change ((Representation.trivial ℤ_[ℓ] (Field.absoluteGaloisGroup K)
          (Fin r → ℤ_[ℓ])).tateTwist ℓ i (σ₀ ^ (p ^ n))) v - v = c • v
        rw [Representation.tateTwist_apply_apply, Representation.trivial_apply,
          TauCeti.coe_cyclotomicCharacterPow_apply, Algebra.algebraMap_self, RingHom.id_apply,
          map_pow, ← zpow_natCast, ← zpow_mul, mul_comm ((p ^ n : ℕ) : ℤ) i, Nat.cast_pow,
          sub_smul, one_smul]
    ext w
    rw [LinearMap.mem_range, Submodule.mem_smul_pointwise_iff_exists]
    exact ⟨fun ⟨v, hv⟩ ↦ ⟨v, Submodule.mem_top, (hact v).symm.trans hv⟩,
      fun ⟨v, _, hv⟩ ↦ ⟨v, (hact v).trans hv⟩⟩
  let eqv := Submodule.quotEquivOfEq _ _ hrange
  have hcard : Nat.card (QuotSMulTop c (Fin r → ℤ_[ℓ])) = ℓ ^ tameInducedCeiling r u i := by
    rw [QuotSMulTop.natCard_eq_pow_finrank, PadicInt.natCard_quotient_span hc_ne,
      Module.finrank_fin_fun, hc_val, ← pow_mul, mul_comm, ← tameInducedCeiling]
  have hcard_eq : Nat.card ((Fin r → ℤ_[ℓ]) ⧸ LinearMap.range (ρ (σ₀ ^ (p ^ n)) - LinearMap.id)) =
      ℓ ^ tameInducedCeiling r u i := (Nat.card_congr eqv.toEquiv).trans hcard
  have hfin : Finite ((Fin r → ℤ_[ℓ]) ⧸ LinearMap.range (ρ (σ₀ ^ (p ^ n)) - LinearMap.id)) :=
    Nat.finite_of_card_ne_zero (hcard_eq ▸ pow_ne_zero _ (Fact.out : ℓ.Prime).ne_zero)
  exact ⟨hfin, hcard_eq, by rw [hcard_eq, Nat.padicValNat_def, Nat.multiplicity_prime_pow]⟩

private lemma towerCastHom_surj (p : ℕ) {m n : ℕ} (hmn : m ≤ n) :
    Surjective (towerCastHom p hmn) := fun y ↦ by
  obtain ⟨x, hx⟩ := ZMod.ringHom_surjective (ZMod.castHom (pow_dvd_pow p hmn) (ZMod (p ^ m)))
    (Multiplicative.toAdd y)
  exact ⟨Multiplicative.ofAdd x, Multiplicative.toAdd.injective hx⟩

/-- **Exact $O(1)$ tame valuation stabilization along cyclic tower inflations ($\ell \neq p$)**. -/
theorem tame_tower_reynolds_and_padicValNat_stabilize {ℓ p n₀ n : ℕ} [Fact ℓ.Prime] [Fact p.Prime]
    (hℓp : ℓ ≠ p) (hn : n₀ ≤ n) {R N : Type*} [CommRing R] [Algebra ℤ_[ℓ] R] [AddCommGroup N]
    [Module R N] (ρ₀ : Representation R (Multiplicative (ZMod (p ^ n₀))) N) :
    let ρ_n : Representation R (Multiplicative (ZMod (p ^ n))) N := ρ₀.comp (towerCastHom p hn)
    reynoldsProj ρ_n = reynoldsProj ρ₀ ∧ LinearMap.IsProj ρ_n.invariants (reynoldsProj ρ_n) ∧
      Nat.card ρ_n.invariants = Nat.card ρ₀.Coinvariants ∧
      Nat.card ρ_n.Coinvariants = Nat.card ρ₀.Coinvariants ∧
      padicValNat ℓ (Nat.card ρ_n.invariants) = padicValNat ℓ (Nat.card ρ₀.Coinvariants) ∧
      padicValNat ℓ (Nat.card ρ_n.Coinvariants) = padicValNat ℓ (Nat.card ρ₀.Coinvariants) := by
  intro ρ_n
  have hcard : ∀ k, IsUnit (Fintype.card (Multiplicative (ZMod (p ^ k))) : R) := fun k ↦ by
    rw [Fintype.card_multiplicative, ZMod.card, Nat.cast_pow]
    exact algebra_isUnit_prime_pow hℓp k
  have hrey : reynoldsProj ρ_n = reynoldsProj ρ₀ :=
    reynoldsProj_comp_surjective (towerCastHom_surj p hn) (hcard n) (hcard n₀) ρ₀
  have hcoinv_stab : Nat.card ρ_n.Coinvariants = Nat.card ρ₀.Coinvariants :=
    natCard_coinvariants_comp_towerCastHom_eq hn ρ₀
  have hinv_eq : Nat.card ρ_n.invariants = Nat.card ρ₀.Coinvariants :=
    (natCard_invariants_eq_natCard_coinvariants ρ_n (hcard n)).trans hcoinv_stab
  exact ⟨hrey, isProj_reynoldsProj ρ_n (hcard n), hinv_eq, hcoinv_stab, by rw [hinv_eq],
    padicValNat_natCard_coinvariants_comp_towerCastHom_eq ℓ p hn ρ₀⟩

/-- **Tame Hochschild–Serre filtration stability over $\mathbb{Z}/\ell^k\mathbb{Z}$** ($\ell \neq
p$) along an antitone normal filtration $S_n \trianglelefteq G$ of $p$-power index. -/
theorem tame_hochschildSerre_tower_stabilization {G : Type} [Group G] {ℓ p k : ℕ}
    (hℓ : ℓ.Prime) (hp : p.Prime) (hℓp : ℓ ≠ p) (A : Rep (ZMod (ℓ ^ k)) G)
    {S : ℕ → Subgroup G} [∀ t, (S t).Normal] (hS : Antitone S)
    [∀ t, Fintype (G ⧸ S t)] (hcardG : ∀ t, Fintype.card (G ⧸ S t) = p ^ t)
    [∀ m n, Fintype (S m ⧸ (S n).subgroupOf (S m))]
    (hcardSub : ∀ {m n}, m ≤ n → Fintype.card (S m ⧸ (S n).subgroupOf (S m)) = p ^ (n - m)) :
    (∀ n : ℕ, padicValNat ℓ (Nat.card (groupCohomology A 1)) =
        padicValNat ℓ (Nat.card (h1QuotientRep A (S n)).ρ.invariants)) ∧
      (∀ {m n : ℕ} (hmn : m ≤ n) (q : ℕ), CategoryTheory.IsIso (chainInflation A hS hmn (q + 1)) ∧
        Nat.card (groupCohomology (A.quotientToInvariants (S n)) (q + 1)) = 1) ∧
      (∀ (n : ℕ), IsZero (groupCohomology (Rep.res (S n).subtype A) 1) →
        Injective (groupCohomology.map (S n).subtype (𝟙 (Rep.res (S n).subtype A)) 2).hom) := by
  refine ⟨fun n ↦ ?_, fun {m n} hmn q ↦ ?_, fun n h1 ↦
    (mono_restriction_two_zmod_prime_pow hp hℓ hℓp.symm A (S n) (hcardG n) h1).2⟩
  · let eqv := tameRestrictionH1EquivZModPrimePow hp hℓ hℓp.symm A (S n) (hcardG n)
    rw [Nat.card_congr eqv.toEquiv]
  · have hinv_sub : Invertible (Fintype.card (S m ⧸ (S n).subgroupOf (S m)) : ZMod (ℓ ^ k)) :=
      invertibleCardQuotientZModPrimePow hp hℓ hℓp.symm k (hcardSub hmn)
    have hsub : Subsingleton (groupCohomology (A.quotientToInvariants (S n)) (q + 1)) :=
      ModuleCat.subsingleton_of_isZero
        (isZero_quotientToInvariants_succ_zmod_prime_pow hp hℓ hℓp.symm A (S n) (hcardG n) q)
    exact ⟨isIso_chainInflation_succ_of_invertible A hS hmn q, Nat.card_unique⟩

/-- **Fixed-rank $O(1)$ stabilization versus induced Shapiro $O(p^n)$ ceiling ($\ell \neq p$)**
for noncentral $i \neq 0$ and principal unit $u \in \mathbb{Z}_\ell^\times$. -/
theorem tame_fixed_vs_induced_noncentral_twist_bounds {ℓ p r n : ℕ} [Fact ℓ.Prime] [Fact p.Prime]
    (hℓp : ℓ ≠ p) {u : ℤ_[ℓ]ˣ} (hu₁ : (ℓ : ℤ_[ℓ]) ∣ (u : ℤ_[ℓ]) - 1)
    (hu₂ : ℓ = 2 → (4 : ℤ_[ℓ]) ∣ (u : ℤ_[ℓ]) - 1) (hu_ne : u ≠ 1) {i : ℤ} (hi : i ≠ 0)
    (χ ψ : ZMod (p ^ n) → Multiplicative (ZMod (p ^ n)) →* ℤ_[ℓ]ˣ)
    (γ : Multiplicative (ZMod (p ^ n))) :
    Finite (QuotSMulTop (((u ^ (i * (p : ℤ) ^ n) : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) - 1) (Fin r → ℤ_[ℓ])) ∧
      padicValNat ℓ (Nat.card (QuotSMulTop (((u ^ (i * (p : ℤ) ^ n) : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) - 1)
        (Fin r → ℤ_[ℓ]))) = tameInducedCeiling r u i ∧
      padicValNat ℓ (Nat.card (∀ s : ZMod (p ^ n),
        QuotSMulTop (twistDiffScalar (χ s) (ψ s) γ u i) (Fin r → ℤ_[ℓ]))) ≤
        tameInducedCeiling r u i * p ^ n ∧
      Nat.card (inducedLevelRep ℤ_[ℓ] p n (Fin r → ℤ_[ℓ])).Coinvariants =
        Nat.card (Fin r → ℤ_[ℓ]) ∧
      padicValNat ℓ (Nat.card (QuotSMulTop (1 - ((u ^ (i * (p : ℤ) ^ n) : ℤ_[ℓ]ˣ) : ℤ_[ℓ]))
        (ZMod (p ^ n) → Fin r → ℤ_[ℓ]))) = tameInducedCeiling r u i * p ^ n := by
  set d : ℤ_[ℓ] := ((u ^ (i * (p : ℤ) ^ n) : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) - 1
  have hd_ne : d ≠ 0 := padicInt_zpow_mul_prime_pow_sub_one_ne_zero hu₁ hu₂ hu_ne hi n
  have hd_val : d.valuation = tameTwistValuation u i := by
    rw [tameTwistValuation_def]
    exact padicInt_valuation_zpow_mul_prime_pow_sub_one hℓp hu₁ hu₂ hu_ne hi n
  have hcard_fixed : Nat.card (QuotSMulTop d (Fin r → ℤ_[ℓ])) = ℓ ^ tameInducedCeiling r u i := by
    rw [QuotSMulTop.natCard_eq_pow_finrank, PadicInt.natCard_quotient_span hd_ne,
      Module.finrank_fin_fun, hd_val, ← pow_mul, mul_comm, ← tameInducedCeiling]
  have hfin_fixed : Finite (QuotSMulTop d (Fin r → ℤ_[ℓ])) :=
    Nat.finite_of_card_ne_zero (hcard_fixed ▸ pow_ne_zero _ (Fact.out : ℓ.Prime).ne_zero)
  have hval_fixed : padicValNat ℓ (Nat.card (QuotSMulTop d (Fin r → ℤ_[ℓ]))) =
      tameInducedCeiling r u i := by
    rw [hcard_fixed, Nat.padicValNat_def, Nat.multiplicity_prime_pow]
  have hpi_le : padicValNat ℓ (Nat.card (∀ s : ZMod (p ^ n),
      QuotSMulTop (twistDiffScalar (χ s) (ψ s) γ u i) (Fin r → ℤ_[ℓ]))) ≤
      tameInducedCeiling r u i * p ^ n := by
    rw [tameInducedCeiling_def]
    exact padicValNat_natCard_pi_twistDiffScalar_le_mul_pow hℓp χ ψ γ hu₁ hu₂ hu_ne hi
  have hind_eq : padicValNat ℓ
      (Nat.card (QuotSMulTop (1 - ((u ^ (i * (p : ℤ) ^ n) : ℤ_[ℓ]ˣ) : ℤ_[ℓ]))
        (ZMod (p ^ n) → Fin r → ℤ_[ℓ]))) = tameInducedCeiling r u i * p ^ n := by
    rw [tameInducedCeiling_def]
    exact padicValNat_natCard_level_free_pow_twist_eq_mul_pow hℓp hu₁ hu₂ hu_ne hi
  exact ⟨hfin_fixed, hval_fixed, hpi_le,
    Nat.card_congr (inducedLevelCoinvariantsEquiv ℤ_[ℓ] p n (Fin r → ℤ_[ℓ])).toEquiv, hind_eq⟩

end TameRegime

/-! ### 3. Wild ($\ell = p$) Soulé Twist Avoidance and Four-Term Cohomological Descent -/

section WildRegime

/-- **Automatic finiteness of $\omega_{p, n}$-torsion from coinvariant finiteness.** -/
theorem finite_omegaTorsion_of_forall_finite_quotSMulTop {p : ℕ} [Fact p.Prime] {O : Type*}
    [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O]
    [IsAdicComplete (maximalIdeal O) O] [Finite (ResidueField O)] [CharP (ResidueField O) p]
    {N : Type*} [AddCommGroup N] [Module O⟦X⟧ N] [Module.Finite O⟦X⟧ N]
    (hfin : ∀ n : ℕ, Finite (QuotSMulTop (Iwasawa.omegaSeries p O n) N)) :
    Module.IsTorsion O⟦X⟧ N ∧
      (∀ n : ℕ, Finite (omegaTorsion p O N n)) ∧ Finite (omegaTorsionSup p O N) := by
  have hN_tors := Iwasawa.isTorsion_of_forall_finite_quotSMulTop_omegaSeries hfin
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  obtain ⟨r, a, b, m, F, k, _, hFk, f, hf⟩ :=
    TauCeti.Iwasawa.exists_isPseudoIsomorphism_elementary (M := N) hϖ
  have hfin_tors : ∀ n : ℕ, Finite (omegaTorsion p O N n) := fun n ↦ by
    have hθ_ne : Iwasawa.omegaSeries p O n ≠ 0 := fun h0 ↦ by
      have hc := congrArg (PowerSeries.coeff (p ^ n)) h0
      rw [Iwasawa.omegaSeries_def, Polynomial.coeff_coe, map_zero] at hc
      have hlead := (Iwasawa.monic_omegaPoly p O n).coeff_natDegree
      rw [Iwasawa.natDegree_omegaPoly] at hlead
      exact one_ne_zero (hlead.symm.trans hc)
    set θ := Iwasawa.omegaSeries p O n
    obtain ⟨hker_fin, _, hfin_iff, _, _⟩ := isPseudoIsomorphism_quotSMulTop_uniform_bounds hf θ
    have hfinE : Finite (QuotSMulTop θ (TauCeti.Iwasawa.Elementary O ϖ r m F k)) :=
      hfin_iff.mp (hfin n)
    have hV_bot : ∀ i : Fin a,
        Submodule.torsionBy O⟦X⟧ (O⟦X⟧ ⧸ Ideal.span {PowerSeries.C (ϖ ^ m i)}) θ = ⊥ := fun i ↦ by
      have h1 := torsionBy_twistedOmegaSeries_quotient_span_C_pow_eq_bot p hϖ (m i) n (1 : Oˣ)
      rwa [Units.val_one, twistedOmegaSeries_one] at h1
    have hH_bot : ∀ j : Fin b, Submodule.torsionBy O⟦X⟧
        (O⟦X⟧ ⧸ Ideal.span {((F j ^ k j : O[X]) : O⟦X⟧)}) θ = ⊥ := fun j ↦ by
      let projH : TauCeti.Iwasawa.Elementary O ϖ r m F k →ₗ[O⟦X⟧]
          (O⟦X⟧ ⧸ Ideal.span {((F j ^ k j : O[X]) : O⟦X⟧)}) :=
        (LinearMap.proj (R := O⟦X⟧) j).comp ((LinearMap.snd O⟦X⟧ _ _).comp (LinearMap.snd O⟦X⟧ _ _))
      have hsurj : Surjective projH :=
        (Function.surjective_eval j).comp (Prod.snd_surjective.comp Prod.snd_surjective)
      have hfinHj : Finite (QuotSMulTop θ (O⟦X⟧ ⧸ Ideal.span {((F j ^ k j : O[X]) : O⟦X⟧)})) :=
        Finite.of_surjective (QuotSMulTop.map θ projH) (QuotSMulTop.map_surjective θ hsurj)
      exact (finite_quotSMulTop_weierstrass_iff_torsionBy_eq_bot ((hFk j).1.pow (k j)) θ).mp hfinHj
    have hle_ker : omegaTorsion p O N n ≤ LinearMap.ker f := fun x hx ↦ by
      rw [mem_omegaTorsion_iff] at hx
      rw [LinearMap.mem_ker]
      have hfx : θ • f x = 0 := by rw [← map_smul, hx, map_zero]
      refine Prod.ext (funext fun s ↦ ?_) (Prod.ext (funext fun i ↦ ?_) (funext fun j ↦ ?_))
      · exact (mul_eq_zero.mp (congrFun (congrArg Prod.fst hfx) s)).resolve_left hθ_ne
      · have hmi : (f x).2.1 i ∈
            Submodule.torsionBy O⟦X⟧ (O⟦X⟧ ⧸ Ideal.span {PowerSeries.C (ϖ ^ m i)}) θ := by
          rw [Submodule.mem_torsionBy_iff]
          exact congrFun (congrArg (fun p ↦ p.2.1) hfx) i
        rwa [hV_bot i, Submodule.mem_bot] at hmi
      · have hmj : (f x).2.2 j ∈ Submodule.torsionBy O⟦X⟧
            (O⟦X⟧ ⧸ Ideal.span {((F j ^ k j : O[X]) : O⟦X⟧)}) θ := by
          rw [Submodule.mem_torsionBy_iff]
          exact congrFun (congrArg (fun p ↦ p.2.2) hfx) j
        rwa [hH_bot j, Submodule.mem_bot] at hmj
    exact Finite.of_injective _ (Submodule.inclusion_injective hle_ker)
  obtain ⟨_, hfin_sup, _, _, _, _⟩ :=
    exists_natCard_omegaTorsion_stabilizes (p := p) (O := O) (N := N) hfin_tors
  exact ⟨hN_tors, hfin_tors, hfin_sup⟩

private lemma exists_uniform_int_error_of_eventual {a b : ℕ → ℤ} {N₀ : ℕ} {ν B : ℤ}
    (hB : 0 ≤ B) (hev : ∀ n ≥ N₀, |a n - (b n + ν)| ≤ B) :
    ∃ C : ℤ, 0 ≤ C ∧ ∀ n : ℕ, |a n - b n| ≤ C := by
  let initSup : ℕ := (Finset.range N₀).sup fun k ↦ (a k - b k).natAbs
  let C : ℤ := max (B + |ν|) (initSup : ℤ)
  refine ⟨C, le_trans (add_nonneg hB (abs_nonneg ν)) (le_max_left _ _), fun n ↦ ?_⟩
  rcases le_or_gt N₀ n with hn | hlt
  · have htri : |a n - b n| ≤ |a n - (b n + ν)| + |ν| := by
      have hid : a n - b n = (a n - (b n + ν)) + ν := by ring
      rw [hid]
      exact abs_add_le _ _
    exact (htri.trans (add_le_add (hev n hn) le_rfl)).trans (le_max_left _ _)
  · have hle_nat : (a n - b n).natAbs ≤ initSup :=
      Finset.le_sup (f := fun k ↦ (a k - b k).natAbs) (Finset.mem_range.mpr hlt)
    rw [← Int.natCast_natAbs]
    exact (Int.ofNat_le.mpr hle_nat).trans (le_max_right _ _)

section MixedCharDVRWild

universe u v

variable {p : ℕ} [Fact p.Prime] {O : Type v} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [CharZero O] [IsAdicComplete (maximalIdeal O) O] [Finite (ResidueField O)]
  [CharP (ResidueField O) p]

/-- **Four-term twisted cohomological descent with uniform $O(1)$ Iwasawa error.** -/
theorem twisted_fourTerm_descent_iwasawa_growth {E M N : Type*} [AddCommGroup E] [Module O⟦X⟧ E]
    [Finite E] [AddCommGroup M] [Module O⟦X⟧ M] [Module.Finite O⟦X⟧ M] [AddCommGroup N]
    [Module O⟦X⟧ N] [IsNoetherian O⟦X⟧ N] {H : ℕ → Type*} [∀ n, AddCommGroup (H n)]
    [∀ n, Module O⟦X⟧ (H n)] (u : principalUnits O) (i : ℤ)
    (hfinM : ∀ n : ℕ, Finite (QuotSMulTop (Iwasawa.omegaSeries p O n) (TateTwistModule u i M)))
    (hfinN : ∀ n : ℕ, Finite (omegaTorsion p O N n))
    {α : ∀ n, omegaTorsion p O E n →ₗ[O⟦X⟧]
      QuotSMulTop (Iwasawa.omegaSeries p O n) (TateTwistModule u i M)}
    {f : ∀ n, QuotSMulTop (Iwasawa.omegaSeries p O n) (TateTwistModule u i M) →ₗ[O⟦X⟧] H n}
    {g : ∀ n, H n →ₗ[O⟦X⟧] omegaTorsion p O N n}
    (hαf : ∀ n, Exact (α n) (f n)) (hfg : ∀ n, Exact (f n) (g n)) (hg : ∀ n, Surjective (g n)) :
    Module.IsTorsion O⟦X⟧ M ∧ (∀ n : ℕ, Finite (H n) ∧ 0 < Nat.card (H n)) ∧
      ∃ C : ℤ, 0 ≤ C ∧ ∀ n : ℕ,
        |(padicValNat p (Nat.card (H n)) : ℤ) - wildIwasawaMainTerm p O M n| ≤ C := by
  obtain ⟨htors, N₀, ν, hgrowth⟩ := exists_padicValNat_tateTwist_omegaSeries (p := p) u i hfinM
  obtain ⟨B, hB, hdesc⟩ :=
    exists_uniform_padicValNat_bound_of_descent (p := p) hfinN hfinM hαf hfg hg
  have hH_fin_pos : ∀ n : ℕ, Finite (H n) ∧ 0 < Nat.card (H n) := fun n ↦ by
    have hf_n : Finite (H n) := (hdesc n).1
    exact ⟨hf_n, Nat.card_pos⟩
  have hev : ∀ n ≥ N₀,
      |(padicValNat p (Nat.card (H n)) : ℤ) - (wildIwasawaMainTerm p O M n + ν)| ≤ B := by
    intro n hn
    have hval_M : (padicValNat p
        (Nat.card (QuotSMulTop (Iwasawa.omegaSeries p O n) (TateTwistModule u i M))) : ℤ) =
        wildIwasawaMainTerm p O M n + ν := by
      rw [wildIwasawaMainTerm_def]
      exact (hgrowth n hn).2
    rw [← hval_M]
    exact (hdesc n).2
  exact ⟨htors, hH_fin_pos, exists_uniform_int_error_of_eventual hB hev⟩

/-- **Short-exact twisted Jannsen/Tate descent with exact eventual $(\mu, \lambda, \nu_i)$
valuation formula.** -/
theorem twisted_shortExact_descent_exact_growth {M N : Type*} [AddCommGroup M] [Module O⟦X⟧ M]
    [Module.Finite O⟦X⟧ M] [AddCommGroup N] [Module O⟦X⟧ N] [IsNoetherian O⟦X⟧ N]
    {H : ℕ → Type*} [∀ n, AddCommGroup (H n)] [∀ n, Module O⟦X⟧ (H n)]
    (u : principalUnits O) (i : ℤ)
    (hfinM : ∀ n : ℕ, Finite (QuotSMulTop (Iwasawa.omegaSeries p O n) (TateTwistModule u i M)))
    (hfinN : ∀ n : ℕ, Finite (omegaTorsion p O N n))
    {f : ∀ n, QuotSMulTop (Iwasawa.omegaSeries p O n) (TateTwistModule u i M) →ₗ[O⟦X⟧] H n}
    {g : ∀ n, H n →ₗ[O⟦X⟧] omegaTorsion p O N n}
    (hf : ∀ n, Injective (f n)) (hfg : ∀ n, Exact (f n) (g n)) (hg : ∀ n, Surjective (g n)) :
    (∀ n : ℕ, Finite (H n)) ∧ ∃ (N₁ : ℕ) (ν_H : ℤ), ∀ n ≥ N₁,
      0 < Nat.card (H n) ∧
        (padicValNat p (Nat.card (H n)) : ℤ) = wildIwasawaMainTerm p O M n + ν_H := by
  have hαf : ∀ n, Exact (0 : omegaTorsion p O Unit n →ₗ[O⟦X⟧]
      QuotSMulTop (Iwasawa.omegaSeries p O n) (TateTwistModule u i M)) (f n) := fun n y ↦ by
    change (f n) y = 0 ↔ ∃ x : omegaTorsion p O Unit n, (0 : _ →ₗ[O⟦X⟧] _) x = y
    simp only [LinearMap.zero_apply]
    exact ⟨fun hy ↦ ⟨0, ((hf n) (hy.trans (map_zero (f n)).symm)).symm⟩,
      fun ⟨_, hy⟩ ↦ hy ▸ map_zero (f n)⟩
  have hfinH : ∀ n : ℕ, Finite (H n) := fun n ↦ by
    have hN_n : Finite (omegaTorsion p O N n) := hfinN n
    exact (finite_iff_of_exact₄ (hαf n) (hfg n)).mpr (hfinM n)
  have hfg_tw : Module.Finite O⟦X⟧ (TateTwistModule u i M) :=
    (moduleFinite_cyclotomicTwist_iff (u ^ i) M).mpr inferInstance
  obtain ⟨_, N₁, ν_H, hgrowth⟩ :=
    exists_padicValNat_growth_of_shortExact_descent (p := p) (M := TateTwistModule u i M)
      hfinN hfinH hf hfg hg
  refine ⟨hfinH, N₁, ν_H, fun n hn ↦ ?_⟩
  obtain ⟨hpos, hval⟩ := hgrowth n hn
  rw [muInvariant_tateTwistModule M u i, lambdaInvariant_tateTwistModule M u i,
    ← wildIwasawaMainTerm_def] at hval
  exact ⟨hpos, hval⟩

/-- **Soulé's twist-avoidance cohomological descent theorem over complete mixed-characteristic
DVRs.** -/
theorem soule_wild_cohomological_descent {M : Type u} [AddCommGroup M] [Module O⟦X⟧ M]
    [Module.Finite O⟦X⟧ M] (hM : Module.IsTorsion O⟦X⟧ M) {u : principalUnits O}
    (hinj : Injective (fun i : ℤ ↦ (u ^ i).1)) :
    ∃ (E_exc : Finset ℤ) (B : ℕ),
      E_exc.card ≤ TauCeti.Iwasawa.lambdaInvariant O M *
        p ^ (TauCeti.Iwasawa.lambdaInvariant O M * Iwasawa.ramificationIndex p O + 1) ∧
      (∀ i : ℤ, B < i.natAbs → i ≠ 0 ∧ i ∉ E_exc) ∧
      ∀ i : ℤ, i ∉ E_exc →
        (∀ n : ℕ, Finite (QuotSMulTop (Iwasawa.omegaSeries p O n) (TateTwistModule u i M)) ∧
          Finite (omegaTorsion p O (TateTwistModule u i M) n)) ∧
        ∀ {E N : Type u} [AddCommGroup E] [Module O⟦X⟧ E] [Finite E] [AddCommGroup N]
          [Module O⟦X⟧ N] [IsNoetherian O⟦X⟧ N] {H : ℕ → Type u} [∀ n, AddCommGroup (H n)]
          [∀ n, Module O⟦X⟧ (H n)] (_hfinN : ∀ n : ℕ, Finite (omegaTorsion p O N n))
          {α : ∀ n, omegaTorsion p O E n →ₗ[O⟦X⟧]
            QuotSMulTop (Iwasawa.omegaSeries p O n) (TateTwistModule u i M)}
          {f : ∀ n, QuotSMulTop (Iwasawa.omegaSeries p O n) (TateTwistModule u i M) →ₗ[O⟦X⟧] H n}
          {g : ∀ n, H n →ₗ[O⟦X⟧] omegaTorsion p O N n},
          (∀ n, Exact (α n) (f n)) → (∀ n, Exact (f n) (g n)) → (∀ n, Surjective (g n)) →
            (∀ n : ℕ, Finite (H n)) ∧ ∃ C : ℤ, 0 ≤ C ∧ ∀ n : ℕ,
              |(padicValNat p (Nat.card (H n)) : ℤ) - wildIwasawaMainTerm p O M n| ≤ C := by
  obtain ⟨E_exc, B, hcard, hB, hfin_tw⟩ := soule_twist_avoidance_torsion_module (p := p) hM hinj
  refine ⟨E_exc, B, hcard, fun i hi ↦ ⟨Int.natAbs_ne_zero.mp (by omega), hB i hi⟩, fun i hi ↦ ?_⟩
  have hfg_tw : Module.Finite O⟦X⟧ (TateTwistModule u i M) :=
    (moduleFinite_cyclotomicTwist_iff (u ^ i) M).mpr inferInstance
  obtain ⟨_, hfin_tors, _⟩ := finite_omegaTorsion_of_forall_finite_quotSMulTop (hfin_tw i hi)
  refine ⟨fun n ↦ ⟨hfin_tw i hi n, hfin_tors n⟩, ?_⟩
  intro E N _ _ _ _ _ _ H _ _ hfinN α f g hαf hfg hg
  obtain ⟨_, hH_fin, hexC⟩ :=
    twisted_fourTerm_descent_iwasawa_growth (p := p) u i (hfin_tw i hi) hfinN hαf hfg hg
  exact ⟨fun n ↦ (hH_fin n).1, hexC⟩

/-- **Linear $O(n)$ wild descent bound under $\mu_{\mathcal{O}}(M) = 0$ (`Module.Finite O M`).** -/
theorem twisted_linear_descent_of_moduleFinite {E M N : Type*} [AddCommGroup E] [Module O⟦X⟧ E]
    [Finite E] [AddCommGroup M] [Module O M] [Module O⟦X⟧ M] [IsScalarTower O O⟦X⟧ M]
    [Module.Finite O M] [AddCommGroup N] [Module O⟦X⟧ N] [IsNoetherian O⟦X⟧ N]
    {H : ℕ → Type*} [∀ n, AddCommGroup (H n)] [∀ n, Module O⟦X⟧ (H n)]
    (u : principalUnits O) (i : ℤ)
    (hfinM : ∀ n : ℕ, Finite (QuotSMulTop (Iwasawa.omegaSeries p O n) (TateTwistModule u i M)))
    (hfinN : ∀ n : ℕ, Finite (omegaTorsion p O N n))
    {α : ∀ n, omegaTorsion p O E n →ₗ[O⟦X⟧]
      QuotSMulTop (Iwasawa.omegaSeries p O n) (TateTwistModule u i M)}
    {f : ∀ n, QuotSMulTop (Iwasawa.omegaSeries p O n) (TateTwistModule u i M) →ₗ[O⟦X⟧] H n}
    {g : ∀ n, H n →ₗ[O⟦X⟧] omegaTorsion p O N n}
    (hαf : ∀ n, Exact (α n) (f n)) (hfg : ∀ n, Exact (f n) (g n)) (hg : ∀ n, Surjective (g n)) :
    TauCeti.Iwasawa.muInvariant O M = 0 ∧ (∀ n : ℕ, Finite (H n)) ∧
      ∃ C : ℤ, 0 ≤ C ∧ ∀ n : ℕ,
        |(padicValNat p (Nat.card (H n)) : ℤ) -
          (Iwasawa.residueDegree p O : ℤ) * (Iwasawa.ramificationIndex p O : ℤ) *
            (TauCeti.Iwasawa.lambdaInvariant O M : ℤ) * (n : ℤ)| ≤ C ∧
        (padicValNat p (Nat.card (H n)) : ℤ) ≤
          (Iwasawa.residueDegree p O : ℤ) * (Iwasawa.ramificationIndex p O : ℤ) *
            (TauCeti.Iwasawa.lambdaInvariant O M : ℤ) * (n : ℤ) + C := by
  have hfg_Λ : Module.Finite O⟦X⟧ M := Module.Finite.of_restrictScalars_finite O O⟦X⟧ M
  obtain ⟨hmu, _⟩ := linear_growth_tateTwist_of_moduleFinite (p := p) u i hfinM
  obtain ⟨_, hH_fin, C, hC_nonneg, hC_bound⟩ :=
    twisted_fourTerm_descent_iwasawa_growth (p := p) u i hfinM hfinN hαf hfg hg
  refine ⟨hmu, fun n ↦ (hH_fin n).1, C, hC_nonneg, fun n ↦ ?_⟩
  have hb := hC_bound n
  rw [wildIwasawaMainTerm_def, hmu, Nat.cast_zero, mul_zero, zero_mul, zero_add] at hb
  exact ⟨hb, by linarith [(abs_le.mp hb).2]⟩

end MixedCharDVRWild

section PadicIntWild

universe u

variable {p : ℕ} [Fact p.Prime]

private lemma zpow_injective_ofPadicUnitsPrincipal {f₀ : ℕ} (hf₀ : 1 ≤ f₀) (hf₂ : p = 2 → 2 ≤ f₀)
    {u₀ : ℤ_[p]ˣ} (hu₀ : u₀ ∈ TauCeti.unitsPrincipal p f₀) (hu1 : u₀ ≠ 1) :
    Injective (fun i : ℤ ↦ ((ofPadicUnitsPrincipal hf₀ u₀ hu₀) ^ i).1) := by
  have h0 := zpow_injective_of_mem_unitsPrincipal hf₀ hf₂ hu₀ hu1
  intro i j hij
  dsimp only at hij
  rw [Subgroup.coe_zpow, Subgroup.coe_zpow] at hij
  exact h0 hij

/-- **Soulé's generic wild cohomological descent over $\mathbb{Z}_p\llbracket X \rrbracket$.** -/
theorem soule_wild_cohomological_descent_padicInt {f₀ : ℕ} (hf₀ : 1 ≤ f₀) (hf₂ : p = 2 → 2 ≤ f₀)
    {u₀ : ℤ_[p]ˣ} (hu₀ : u₀ ∈ TauCeti.unitsPrincipal p f₀) (hu1 : u₀ ≠ 1) {M : Type u}
    [AddCommGroup M] [Module ℤ_[p]⟦X⟧ M] [Module.Finite ℤ_[p]⟦X⟧ M]
    (hM : Module.IsTorsion ℤ_[p]⟦X⟧ M) :
    ∃ (E_exc : Finset ℤ) (B : ℕ),
      E_exc.card ≤ TauCeti.Iwasawa.lambdaInvariant ℤ_[p] M *
        p ^ (TauCeti.Iwasawa.lambdaInvariant ℤ_[p] M + 1) ∧
      (∀ i : ℤ, B < i.natAbs → i ≠ 0 ∧ i ∉ E_exc) ∧
      ∀ i : ℤ, i ∉ E_exc →
        (∀ n : ℕ, Finite (QuotSMulTop (Iwasawa.omegaSeries p ℤ_[p] n)
            (TateTwistModule (ofPadicUnitsPrincipal hf₀ u₀ hu₀) i M)) ∧
          Finite (omegaTorsion p ℤ_[p]
            (TateTwistModule (ofPadicUnitsPrincipal hf₀ u₀ hu₀) i M) n)) ∧
        ∀ {E N : Type u} [AddCommGroup E] [Module ℤ_[p]⟦X⟧ E] [Finite E] [AddCommGroup N]
          [Module ℤ_[p]⟦X⟧ N] [IsNoetherian ℤ_[p]⟦X⟧ N] {H : ℕ → Type u} [∀ n, AddCommGroup (H n)]
          [∀ n, Module ℤ_[p]⟦X⟧ (H n)] (_hfinN : ∀ n : ℕ, Finite (omegaTorsion p ℤ_[p] N n))
          {α : ∀ n, omegaTorsion p ℤ_[p] E n →ₗ[ℤ_[p]⟦X⟧]
            QuotSMulTop (Iwasawa.omegaSeries p ℤ_[p] n)
              (TateTwistModule (ofPadicUnitsPrincipal hf₀ u₀ hu₀) i M)}
          {f : ∀ n, QuotSMulTop (Iwasawa.omegaSeries p ℤ_[p] n)
            (TateTwistModule (ofPadicUnitsPrincipal hf₀ u₀ hu₀) i M) →ₗ[ℤ_[p]⟦X⟧] H n}
          {g : ∀ n, H n →ₗ[ℤ_[p]⟦X⟧] omegaTorsion p ℤ_[p] N n},
          (∀ n, Exact (α n) (f n)) → (∀ n, Exact (f n) (g n)) → (∀ n, Surjective (g n)) →
            (∀ n : ℕ, Finite (H n)) ∧ ∃ C : ℤ, 0 ≤ C ∧ ∀ n : ℕ,
              |(padicValNat p (Nat.card (H n)) : ℤ) - padicWildMainTerm p M n| ≤ C := by
  have hinj := zpow_injective_ofPadicUnitsPrincipal hf₀ hf₂ hu₀ hu1
  obtain ⟨E_exc, B, hcard, hB, hmain⟩ := soule_wild_cohomological_descent (p := p) hM hinj
  rw [Iwasawa.ramificationIndex_padicInt p, mul_one] at hcard
  refine ⟨E_exc, B, hcard, hB, fun i hi ↦ ⟨(hmain i hi).1, ?_⟩⟩
  intro E N _ _ _ _ _ _ H _ _ hfinN α f g hαf hfg hg
  obtain ⟨hH_fin, C, hC_nonneg, hC⟩ := (hmain i hi).2 hfinN hαf hfg hg
  exact ⟨hH_fin, C, hC_nonneg, fun n ↦ by simpa only [wildIwasawaMainTerm_padicInt] using hC n⟩

/-- **Simultaneous Soulé twist avoidance for consecutive torsion Iwasawa modules $(M, N)$.** -/
theorem soule_simultaneous_pair_twist_descent_padicInt {f₀ : ℕ} (hf₀ : 1 ≤ f₀)
    (hf₂ : p = 2 → 2 ≤ f₀) {u₀ : ℤ_[p]ˣ} (hu₀ : u₀ ∈ TauCeti.unitsPrincipal p f₀) (hu1 : u₀ ≠ 1)
    {M N : Type u} [AddCommGroup M] [Module ℤ_[p]⟦X⟧ M] [Module.Finite ℤ_[p]⟦X⟧ M]
    [AddCommGroup N] [Module ℤ_[p]⟦X⟧ N] [Module.Finite ℤ_[p]⟦X⟧ N]
    (hM : Module.IsTorsion ℤ_[p]⟦X⟧ M) (hN : Module.IsTorsion ℤ_[p]⟦X⟧ N) :
    ∃ (E_pair : Finset ℤ) (B : ℕ),
      E_pair.card ≤ TauCeti.Iwasawa.lambdaInvariant ℤ_[p] M *
          p ^ (TauCeti.Iwasawa.lambdaInvariant ℤ_[p] M + 1) +
        TauCeti.Iwasawa.lambdaInvariant ℤ_[p] N *
          p ^ (TauCeti.Iwasawa.lambdaInvariant ℤ_[p] N + 1) ∧
      (∀ i : ℤ, B < i.natAbs → i ≠ 0 ∧ i ∉ E_pair) ∧
      ∀ i : ℤ, i ∉ E_pair →
        ∀ {E : Type u} [AddCommGroup E] [Module ℤ_[p]⟦X⟧ E] [Finite E] {H : ℕ → Type u}
          [∀ n, AddCommGroup (H n)] [∀ n, Module ℤ_[p]⟦X⟧ (H n)]
          {α : ∀ n, omegaTorsion p ℤ_[p] E n →ₗ[ℤ_[p]⟦X⟧]
            QuotSMulTop (Iwasawa.omegaSeries p ℤ_[p] n)
              (TateTwistModule (ofPadicUnitsPrincipal hf₀ u₀ hu₀) i M)}
          {f : ∀ n, QuotSMulTop (Iwasawa.omegaSeries p ℤ_[p] n)
            (TateTwistModule (ofPadicUnitsPrincipal hf₀ u₀ hu₀) i M) →ₗ[ℤ_[p]⟦X⟧] H n}
          {g : ∀ n, H n →ₗ[ℤ_[p]⟦X⟧] omegaTorsion p ℤ_[p]
            (TateTwistModule (ofPadicUnitsPrincipal hf₀ u₀ hu₀) i N) n},
          (∀ n, Exact (α n) (f n)) → (∀ n, Exact (f n) (g n)) → (∀ n, Surjective (g n)) →
            (∀ n : ℕ, Finite (H n)) ∧ ∃ C : ℤ, 0 ≤ C ∧ ∀ n : ℕ,
              |(padicValNat p (Nat.card (H n)) : ℤ) - padicWildMainTerm p M n| ≤ C := by
  classical
  obtain ⟨E_M, B_M, hcardM, hBM, hdescM⟩ :=
    soule_wild_cohomological_descent_padicInt hf₀ hf₂ hu₀ hu1 hM
  obtain ⟨E_N, B_N, hcardN, hBN, hdescN⟩ :=
    soule_wild_cohomological_descent_padicInt hf₀ hf₂ hu₀ hu1 hN
  refine ⟨E_M ∪ E_N, max B_M B_N,
    (Finset.card_union_le E_M E_N).trans (Nat.add_le_add hcardM hcardN), fun i hi ↦ ?_,
    fun i hi ↦ ?_⟩
  · have hiM : B_M < i.natAbs := (le_max_left B_M B_N).trans_lt hi
    have hiN : B_N < i.natAbs := (le_max_right B_M B_N).trans_lt hi
    refine ⟨(hBM i hiM).1, ?_⟩
    rw [Finset.mem_union, not_or]
    exact ⟨(hBM i hiM).2, (hBN i hiN).2⟩
  · rw [Finset.mem_union, not_or] at hi
    intro E _ _ _ H _ _ α f g hαf hfg hg
    set u := ofPadicUnitsPrincipal hf₀ u₀ hu₀
    have hfg_twN : Module.Finite ℤ_[p]⟦X⟧ (TateTwistModule u i N) :=
      (moduleFinite_cyclotomicTwist_iff (u ^ i) N).mpr inferInstance
    have hnoeth_twN : IsNoetherian ℤ_[p]⟦X⟧ (TateTwistModule u i N) := inferInstance
    exact (hdescM i hi.1).2 (fun n ↦ ((hdescN i hi.2).1 n).2) hαf hfg hg

/-- **Linear $O(n)$ Soulé wild descent over $\mathbb{Z}_p\llbracket X \rrbracket$ when
`Module.Finite ℤ_[p] M` ($\mu = 0$).** -/
theorem soule_linear_wild_descent_of_moduleFinite_padicInt {f₀ : ℕ} (hf₀ : 1 ≤ f₀)
    (hf₂ : p = 2 → 2 ≤ f₀) {u₀ : ℤ_[p]ˣ} (hu₀ : u₀ ∈ TauCeti.unitsPrincipal p f₀) (hu1 : u₀ ≠ 1)
    {M : Type u} [AddCommGroup M] [Module ℤ_[p] M] [Module ℤ_[p]⟦X⟧ M]
    [IsScalarTower ℤ_[p] ℤ_[p]⟦X⟧ M] [Module.Finite ℤ_[p] M] :
    TauCeti.Iwasawa.muInvariant ℤ_[p] M = 0 ∧
      ∃ (E_exc : Finset ℤ) (B : ℕ),
        E_exc.card ≤ TauCeti.Iwasawa.lambdaInvariant ℤ_[p] M *
          p ^ (TauCeti.Iwasawa.lambdaInvariant ℤ_[p] M + 1) ∧
        (∀ i : ℤ, B < i.natAbs → i ≠ 0 ∧ i ∉ E_exc) ∧
        ∀ i : ℤ, i ∉ E_exc →
          ∀ {E N : Type u} [AddCommGroup E] [Module ℤ_[p]⟦X⟧ E] [Finite E] [AddCommGroup N]
            [Module ℤ_[p]⟦X⟧ N] [IsNoetherian ℤ_[p]⟦X⟧ N] {H : ℕ → Type u}
            [∀ n, AddCommGroup (H n)] [∀ n, Module ℤ_[p]⟦X⟧ (H n)]
            (_hfinN : ∀ n : ℕ, Finite (omegaTorsion p ℤ_[p] N n))
            {α : ∀ n, omegaTorsion p ℤ_[p] E n →ₗ[ℤ_[p]⟦X⟧]
              QuotSMulTop (Iwasawa.omegaSeries p ℤ_[p] n)
                (TateTwistModule (ofPadicUnitsPrincipal hf₀ u₀ hu₀) i M)}
            {f : ∀ n, QuotSMulTop (Iwasawa.omegaSeries p ℤ_[p] n)
              (TateTwistModule (ofPadicUnitsPrincipal hf₀ u₀ hu₀) i M) →ₗ[ℤ_[p]⟦X⟧] H n}
            {g : ∀ n, H n →ₗ[ℤ_[p]⟦X⟧] omegaTorsion p ℤ_[p] N n},
            (∀ n, Exact (α n) (f n)) → (∀ n, Exact (f n) (g n)) → (∀ n, Surjective (g n)) →
              (∀ n : ℕ, Finite (H n)) ∧ ∃ C : ℤ, 0 ≤ C ∧ ∀ n : ℕ,
                |(padicValNat p (Nat.card (H n)) : ℤ) -
                  (TauCeti.Iwasawa.lambdaInvariant ℤ_[p] M : ℤ) * (n : ℤ)| ≤ C ∧
                (padicValNat p (Nat.card (H n)) : ℤ) ≤
                  (TauCeti.Iwasawa.lambdaInvariant ℤ_[p] M : ℤ) * (n : ℤ) + C := by
  have hfg_Λ : Module.Finite ℤ_[p]⟦X⟧ M := Module.Finite.of_restrictScalars_finite ℤ_[p] ℤ_[p]⟦X⟧ M
  obtain ⟨hM_tors, hmu⟩ := (Iwasawa.module_finite_iff_isTorsion_and_muInvariant_eq_zero
    (O := ℤ_[p]) (M := M)).mp inferInstance
  obtain ⟨E_exc, B, hcard, hB, hmain⟩ :=
    soule_wild_cohomological_descent_padicInt hf₀ hf₂ hu₀ hu1 hM_tors
  refine ⟨hmu, E_exc, B, hcard, hB, fun i hi ↦ ?_⟩
  intro E N _ _ _ _ _ _ H _ _ hfinN α f g hαf hfg hg
  obtain ⟨_, hH_fin, C, hC_nonneg, hC_all⟩ := twisted_linear_descent_of_moduleFinite (p := p)
    (O := ℤ_[p]) (ofPadicUnitsPrincipal hf₀ u₀ hu₀) i (fun n ↦ ((hmain i hi).1 n).1) hfinN
    hαf hfg hg
  refine ⟨hH_fin, C, hC_nonneg, fun n ↦ ?_⟩
  simpa only [Iwasawa.residueDegree_padicInt p, Iwasawa.ramificationIndex_padicInt p,
    Nat.cast_one, one_mul] using hC_all n

/-- **Soulé's support-avoidance synthesis with `CoinvariantDescent`:** along the rational
cyclotomic $\mathbb{Z}_p$-tower and over $\mathbb{Z}_p\llbracket X \rrbracket$, every twist
$i \notin E_{\mathrm{exc}}$ satisfies `AvoidsTwistedSupport` with finite `tateOmegaTorsion`. -/
theorem soule_padicInt_avoidsTwistedSupport {f₀ : ℕ} (hf₀ : 1 ≤ f₀) (hf₂ : p = 2 → 2 ≤ f₀)
    {u₀ : ℤ_[p]ˣ} (hu₀ : u₀ ∈ TauCeti.unitsPrincipal p f₀) (hu1 : u₀ ≠ 1) {M : Type u}
    [AddCommGroup M] [Module ℤ_[p] M] [Module ℤ_[p]⟦X⟧ M] [IsScalarTower ℤ_[p] ℤ_[p]⟦X⟧ M]
    [Module.Finite ℤ_[p]⟦X⟧ M] (hM : Module.IsTorsion ℤ_[p]⟦X⟧ M) :
    Iwasawa.IsZpExtension p ℚ (Iwasawa.ratCyclotomicZpExtension p) ∧
      ∃ (E_exc : Finset ℤ) (B : ℕ),
        E_exc.card ≤ TauCeti.Iwasawa.lambdaInvariant ℤ_[p] M *
          p ^ (TauCeti.Iwasawa.lambdaInvariant ℤ_[p] M + 1) ∧
        (∀ i : ℤ, B < i.natAbs → i ≠ 0 ∧ i ∉ E_exc) ∧
        ∀ i : ℤ, i ∉ E_exc →
          EtaleCohomology.CoinvariantDescent.AvoidsTwistedSupport p u₀ i M ∧
          ∀ n : ℕ, Finite (EtaleCohomology.CoinvariantDescent.tateOmegaTorsion p u₀ i M n) := by
  obtain ⟨E_exc, B, hcard, hB, hmain⟩ :=
    soule_wild_cohomological_descent_padicInt hf₀ hf₂ hu₀ hu1 hM
  have hu_max : (u₀ : ℤ_[p]) - 1 ∈ maximalIdeal ℤ_[p] :=
    mem_principalUnits_iff.mp (ofPadicUnitsPrincipal hf₀ u₀ hu₀).2
  refine ⟨Iwasawa.instIsZpExtensionRatCyclotomic p, E_exc, B, hcard, hB, fun i hi ↦ ?_⟩
  have hfin_tate : ∀ n : ℕ,
      Finite (QuotSMulTop (EtaleCohomology.CoinvariantDescent.tateOmegaSeries p u₀ i n) M) := by
    intro n
    have hfin_tw := ((hmain i hi).1 n).1
    let e := quotSMulTopTateTwistOmegaEquiv M p (ofPadicUnitsPrincipal hf₀ u₀ hu₀) i n
    have hθ : PowerSeries.C ((((ofPadicUnitsPrincipal hf₀ u₀ hu₀ ^ i).1 : ℤ_[p])) ^ p ^ n) *
        (1 + PowerSeries.X) ^ p ^ n - 1 =
          EtaleCohomology.CoinvariantDescent.tateOmegaSeries p u₀ i n := by
      rw [EtaleCohomology.CoinvariantDescent.tateOmegaSeries_def, Subgroup.coe_zpow,
        coe_ofPadicUnitsPrincipal, PowerSeries.C_eq_algebraMap, ← Algebra.smul_def,
        ← twistedOmegaSeries_eq]
    rw [← hθ]
    exact Finite.of_equiv _ e.toEquiv
  have havoid : EtaleCohomology.CoinvariantDescent.AvoidsTwistedSupport p u₀ i M :=
    (EtaleCohomology.CoinvariantDescent.finite_quotSMulTop_tateOmega_iff_avoidsTwistedSupport p
      hu_max i M).1.mp hfin_tate
  exact ⟨havoid,
    (EtaleCohomology.CoinvariantDescent.finite_tateOmegaTorsion_of_avoidsTwistedSupport havoid).1⟩
end PadicIntWild
end WildRegime

/-! ### 4. Cross-Prime Orthogonality and Unified Multi-Prime Product Dichotomy -/

section MultiPrimeDichotomy
universe u

private lemma padicValNat_mul_of_pos {q a b : ℕ} [Fact q.Prime] (ha : 0 < a) (hb : 0 < b) :
    padicValNat q (a * b) = padicValNat q a + padicValNat q b := by
  rw [Nat.padicValNat_def, Nat.padicValNat_def, Nat.padicValNat_def]
  exact Nat.multiplicity_mul ha.ne' hb.ne'

/-- **Cross-prime $q$-adic valuation orthogonality on finite $\mathbb{Z}_\ell$-modules.** -/
theorem padicValNat_natCard_eq_zero_of_ne_padicInt_module {q ℓ : ℕ} [Fact q.Prime] [Fact ℓ.Prime]
    (hqℓ : q ≠ ℓ) (A : Type*) [AddCommGroup A] [Module ℤ_[ℓ] A] [Finite A] :
    ¬ q ∣ Nat.card A ∧ padicValNat q (Nat.card A) = 0 := by
  have hnot_dvd : ¬ q ∣ Nat.card A := fun hdvd ↦ by
    let hfinG : Fintype (Multiplicative A) := Fintype.ofFinite (Multiplicative A)
    have hdvdG : q ∣ Fintype.card (Multiplicative A) := by
      rwa [← Nat.card_eq_fintype_card, Nat.card_congr Multiplicative.toAdd.symm]
    obtain ⟨g, hg_ord⟩ := exists_prime_orderOf_dvd_card q hdvdG
    set a : A := Multiplicative.toAdd g
    have ha_ne : a ≠ 0 := fun ha0 ↦ (Fact.out : q.Prime).ne_one (by
      rw [Multiplicative.toAdd.injective (ha0.trans toAdd_one.symm), orderOf_one] at hg_ord
      exact hg_ord.symm)
    have hcast_smul : (q : ℤ_[ℓ]) • a = 0 := by
      rw [Nat.cast_smul_eq_nsmul]
      have hadd := congrArg Multiplicative.toAdd (hg_ord ▸ pow_orderOf_eq_one g)
      rwa [toAdd_pow, toAdd_one] at hadd
    have hu_q : IsUnit (q : ℤ_[ℓ]) := padicInt_isUnit_prime hqℓ.symm
    have hinv_mul : ((hu_q.unit⁻¹ : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) * (q : ℤ_[ℓ]) = 1 := by
      simpa only [IsUnit.unit_spec] using Units.inv_mul hu_q.unit
    exact ha_ne (by
      calc a = (((hu_q.unit⁻¹ : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) * (q : ℤ_[ℓ])) • a := by rw [hinv_mul, one_smul]
        _ = ((hu_q.unit⁻¹ : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) • ((q : ℤ_[ℓ]) • a) := mul_smul _ _ _
        _ = 0 := by rw [hcast_smul, smul_zero])
  refine ⟨hnot_dvd, ?_⟩
  rw [Nat.padicValNat_def]
  exact multiplicity_eq_zero_of_not_dvd hnot_dvd

private lemma padicValNat_eq_zero_of_ne_powerSeries_module {q p : ℕ} [Fact q.Prime] [Fact p.Prime]
    (hqp : q ≠ p) (H : Type*) [AddCommGroup H] [Module ℤ_[p]⟦X⟧ H] [Finite H] :
    padicValNat q (Nat.card H) = 0 := by
  let hmod : Module ℤ_[p] H := Module.compHom H (PowerSeries.C : ℤ_[p] →+* ℤ_[p]⟦X⟧)
  exact (padicValNat_natCard_eq_zero_of_ne_padicInt_module hqp H).2

private lemma padicValNat_pi_padicInt_modules {q : ℕ} [Fact q.Prime] {ι : Type*} [Fintype ι]
    (ℓ : ι → ℕ) [∀ a, Fact (ℓ a).Prime] (T : ι → Type*) [∀ a, AddCommGroup (T a)]
    [∀ a, Module ℤ_[ℓ a] (T a)] [∀ a, Finite (T a)] :
    padicValNat q (Nat.card (∀ a : ι, T a)) =
      ∑ a : ι, if q = ℓ a then padicValNat q (Nat.card (T a)) else 0 := by
  classical
  rw [Nat.card_pi]
  have hval_prod : ∀ s : Finset ι, padicValNat q (∏ a ∈ s, Nat.card (T a)) =
      ∑ a ∈ s, padicValNat q (Nat.card (T a)) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.prod_empty, Finset.sum_empty, Nat.padicValNat_def]
      exact multiplicity_eq_zero_of_not_dvd (Fact.out : q.Prime).not_dvd_one
    | insert a s ha ih =>
      have hp1 : 0 < Nat.card (T a) := Nat.card_pos
      have hp2 : 0 < ∏ b ∈ s, Nat.card (T b) := Finset.prod_pos fun _ _ ↦ Nat.card_pos
      rw [Finset.prod_insert ha, Finset.sum_insert ha, padicValNat_mul_of_pos hp1 hp2, ih]
  rw [hval_prod Finset.univ]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  split_ifs with hqa
  · rfl
  · exact (padicValNat_natCard_eq_zero_of_ne_padicInt_module hqa (T a)).2

private lemma sum_ite_eq_zero {ι : Type*} [Fintype ι] {q : ℕ} {ℓ : ι → ℕ}
    (f : ι → ℕ) (h : ∀ a, q ≠ ℓ a) : (∑ a : ι, if q = ℓ a then f a else 0) = 0 := by
  refine Finset.sum_eq_zero fun a _ ↦ ?_
  split_ifs with hq
  · exact absurd hq (h a)
  · rfl

private lemma sum_ite_eq_of_injective {ι : Type*} [Fintype ι] {ℓ : ι → ℕ}
    (hinj : Function.Injective ℓ) (f : ι → ℕ) (a : ι) :
    (∑ b : ι, if ℓ a = ℓ b then f b else 0) = f a := by
  rw [Finset.sum_eq_single a]
  · simp only [↓reduceIte]
  · intro b _ hba
    split_ifs with h
    · exact absurd (hinj h.symm) hba
    · rfl
  · exact fun ha ↦ absurd (Finset.mem_univ a) ha

/-- **Unified single-anchor prime dichotomy ($\ell \neq p$ vs. $\ell = p$).** -/
theorem noncentral_twist_anchor_prime_dichotomy (p ℓ r : ℕ) [Fact p.Prime] [Fact ℓ.Prime] {s : ℕ}
    (hs : 1 ≤ s) (hs2 : ℓ = 2 → 2 ≤ s) {u w : ℤ_[ℓ]ˣ}
    (hu : (u : ℤ_[ℓ]) - 1 = (ℓ : ℤ_[ℓ]) ^ s * (w : ℤ_[ℓ])) {i : ℤ} (hi : i ≠ 0) (n : ℕ) :
    let δ := (twistPoly u i (Iwasawa.omegaPoly p ℤ_[ℓ] n)).eval 0
    Finite (QuotSMulTop δ (Fin r → ℤ_[ℓ])) ∧
      (∀ (q : ℕ) [Fact q.Prime], q ≠ ℓ →
        padicValNat q (Nat.card (QuotSMulTop δ (Fin r → ℤ_[ℓ]))) = 0) ∧
      (ℓ ≠ p → padicValNat ℓ (Nat.card (QuotSMulTop δ (Fin r → ℤ_[ℓ]))) =
        r * (s + padicValNat ℓ i.natAbs)) ∧
      (ℓ = p → padicValNat ℓ (Nat.card (QuotSMulTop δ (Fin r → ℤ_[ℓ]))) =
        r * (s + padicValNat ℓ i.natAbs + n)) := by
  intro δ
  have hδ_eq : δ = ((u ^ (i * (p : ℤ) ^ n) : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) - 1 := by
    rw [show δ = (twistPoly u i (Iwasawa.omegaPoly p ℤ_[ℓ] n)).eval 0 from rfl,
      eval_zero_twistPoly_omegaPoly, ← zpow_natCast (u ^ i) (p ^ n), ← zpow_mul, Nat.cast_pow]
  have hu₁ : (ℓ : ℤ_[ℓ]) ∣ (u : ℤ_[ℓ]) - 1 := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hs
    refine ⟨(ℓ : ℤ_[ℓ]) ^ m * (w : ℤ_[ℓ]), ?_⟩
    rw [hu, add_comm 1 m, pow_succ']
    ring
  obtain ⟨hu_in, hu_out⟩ := (exists_unit_sub_one_eq_pow_mul_iff_unitsPrincipal s).mp ⟨w, hu⟩
  obtain ⟨hu_sub_ne, hu_val_s, _⟩ := ne_zero_and_valuation_of_exact_unitsPrincipal hu_in hu_out
  have hu₂ : ℓ = 2 → (4 : ℤ_[ℓ]) ∣ (u : ℤ_[ℓ]) - 1 := fun h2 ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (hs2 h2)
    refine ⟨(ℓ : ℤ_[ℓ]) ^ m * (w : ℤ_[ℓ]), ?_⟩
    have h4 : ((4 : ℤ_[ℓ])) = (ℓ : ℤ_[ℓ]) ^ 2 := by
      subst h2
      norm_num
    rw [hu, h4, pow_add]
    ring
  have hu_ne : u ≠ 1 := fun h1 ↦ hu_sub_ne (by rw [h1, Units.val_one, sub_self])
  have hδ_ne : δ ≠ 0 := hδ_eq ▸ padicInt_zpow_mul_prime_pow_sub_one_ne_zero hu₁ hu₂ hu_ne hi n
  have hcard : Nat.card (QuotSMulTop δ (Fin r → ℤ_[ℓ])) = ℓ ^ (r * δ.valuation) := by
    rw [QuotSMulTop.natCard_eq_pow_finrank, PadicInt.natCard_quotient_span hδ_ne,
      Module.finrank_fin_fun, ← pow_mul, mul_comm]
  have hfin : Finite (QuotSMulTop δ (Fin r → ℤ_[ℓ])) :=
    Nat.finite_of_card_ne_zero (hcard ▸ pow_ne_zero _ (Fact.out : ℓ.Prime).ne_zero)
  refine ⟨hfin, fun q _ hqℓ ↦ (padicValNat_natCard_eq_zero_of_ne_padicInt_module hqℓ
      (QuotSMulTop δ (Fin r → ℤ_[ℓ]))).2, fun hℓp ↦ ?_, fun hℓp ↦ ?_⟩
  · have hv1 : δ.valuation = (((u ^ i : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) - 1).valuation :=
      hδ_eq ▸ padicInt_valuation_zpow_mul_prime_pow_sub_one hℓp hu₁ hu₂ hu_ne hi n
    rw [hcard, Nat.padicValNat_def, Nat.multiplicity_prime_pow, hv1,
      padicInt_valuation_zpow_sub_one hu₁ hu₂ hu_ne hi, hu_val_s]
  · subst hℓp
    obtain ⟨_, hv_wild⟩ := valuation_eval_zero_twistPoly_omegaPoly hs hs2 hu hi n
    rw [hcard, Nat.padicValNat_def, Nat.multiplicity_prime_pow, hv_wild]

/-- **Unified multi-prime cohomology product growth dichotomy** pairing wild
$\mathbb{Z}_p\llbracket X \rrbracket$-descent towers with finite families of tame
$\mathbb{Z}_{\ell_a}$-modules across distinct primes $\ell_a \neq p$. -/
theorem multiPrime_noncentral_twist_product_dichotomy {p f₀ : ℕ} [Fact p.Prime] (hf₀ : 1 ≤ f₀)
    (hf₂ : p = 2 → 2 ≤ f₀) {u₀ : ℤ_[p]ˣ} (hu₀ : u₀ ∈ TauCeti.unitsPrincipal p f₀) (hu1 : u₀ ≠ 1)
    {M : Type u} [AddCommGroup M] [Module ℤ_[p]⟦X⟧ M] [Module.Finite ℤ_[p]⟦X⟧ M]
    (hM : Module.IsTorsion ℤ_[p]⟦X⟧ M) {ι : Type*} [Finite ι] (tamePrime : ι → ℕ)
    [∀ a, Fact (tamePrime a).Prime] (hinj_prime : Function.Injective tamePrime)
    (hne_p : ∀ a : ι, tamePrime a ≠ p) :
    ∃ (E_exc : Finset ℤ) (B : ℕ),
      E_exc.card ≤ TauCeti.Iwasawa.lambdaInvariant ℤ_[p] M *
        p ^ (TauCeti.Iwasawa.lambdaInvariant ℤ_[p] M + 1) ∧
      (∀ i : ℤ, B < i.natAbs → i ≠ 0 ∧ i ∉ E_exc) ∧
      ∀ i : ℤ, i ∉ E_exc →
        ∀ {E N : Type u} [AddCommGroup E] [Module ℤ_[p]⟦X⟧ E] [Finite E] [AddCommGroup N]
          [Module ℤ_[p]⟦X⟧ N] [IsNoetherian ℤ_[p]⟦X⟧ N] {H_wild : ℕ → Type u}
          [∀ n, AddCommGroup (H_wild n)] [∀ n, Module ℤ_[p]⟦X⟧ (H_wild n)]
          (H_tame : ι → ℕ → Type u) [∀ a n, AddCommGroup (H_tame a n)]
          [∀ a n, Module ℤ_[tamePrime a] (H_tame a n)] [∀ a n, Finite (H_tame a n)]
          (_hfinN : ∀ n : ℕ, Finite (omegaTorsion p ℤ_[p] N n))
          {α : ∀ n, omegaTorsion p ℤ_[p] E n →ₗ[ℤ_[p]⟦X⟧]
            QuotSMulTop (Iwasawa.omegaSeries p ℤ_[p] n)
              (TateTwistModule (ofPadicUnitsPrincipal hf₀ u₀ hu₀) i M)}
          {f : ∀ n, QuotSMulTop (Iwasawa.omegaSeries p ℤ_[p] n)
            (TateTwistModule (ofPadicUnitsPrincipal hf₀ u₀ hu₀) i M) →ₗ[ℤ_[p]⟦X⟧] H_wild n}
          {g : ∀ n, H_wild n →ₗ[ℤ_[p]⟦X⟧] omegaTorsion p ℤ_[p] N n},
          (∀ n, Exact (α n) (f n)) → (∀ n, Exact (f n) (g n)) → (∀ n, Surjective (g n)) →
            (∀ n : ℕ, Finite (H_wild n × (∀ a : ι, H_tame a n))) ∧
            (∀ (q : ℕ) [Fact q.Prime], q ≠ p → (∀ a : ι, q ≠ tamePrime a) → ∀ n : ℕ,
              padicValNat q (Nat.card (H_wild n × (∀ a : ι, H_tame a n))) = 0) ∧
            (∀ (a : ι) (n : ℕ),
              padicValNat (tamePrime a) (Nat.card (H_wild n × (∀ b : ι, H_tame b n))) =
                padicValNat (tamePrime a) (Nat.card (H_tame a n))) ∧
            ∃ C : ℤ, 0 ≤ C ∧ ∀ n : ℕ,
              |(padicValNat p (Nat.card (H_wild n × (∀ a : ι, H_tame a n))) : ℤ) -
                padicWildMainTerm p M n| ≤ C := by
  classical
  cases nonempty_fintype ι
  obtain ⟨E_exc, B, hcard, hB, hwild⟩ :=
    soule_wild_cohomological_descent_padicInt hf₀ hf₂ hu₀ hu1 hM
  refine ⟨E_exc, B, hcard, hB, fun i hi ↦ ?_⟩
  intro E N _ _ _ _ _ _ H_wild _ _ H_tame _ _ _ hfinN α f g hαf hfg hg
  obtain ⟨hfin_wild, C, hC_nonneg, hC_wild⟩ := (hwild i hi).2 hfinN hαf hfg hg
  have hfin_tot : ∀ n : ℕ, Finite (H_wild n × (∀ a : ι, H_tame a n)) := fun n ↦ by
    have hw : Finite (H_wild n) := hfin_wild n
    exact inferInstance
  have hval_split : ∀ (q : ℕ) [Fact q.Prime] (n : ℕ),
      padicValNat q (Nat.card (H_wild n × (∀ a : ι, H_tame a n))) =
        padicValNat q (Nat.card (H_wild n)) +
          ∑ a : ι, if q = tamePrime a then padicValNat q (Nat.card (H_tame a n)) else 0 := by
    intro q _ n
    have hw : Finite (H_wild n) := hfin_wild n
    rw [Nat.card_prod, padicValNat_mul_of_pos Nat.card_pos Nat.card_pos,
      padicValNat_pi_padicInt_modules tamePrime (fun a ↦ H_tame a n)]
  refine ⟨hfin_tot, fun q _ hqp hqt n ↦ ?_, fun a n ↦ ?_, C, hC_nonneg, fun n ↦ ?_⟩
  · have hw : Finite (H_wild n) := hfin_wild n
    rw [hval_split q n, padicValNat_eq_zero_of_ne_powerSeries_module hqp (H_wild n), zero_add,
      sum_ite_eq_zero _ hqt]
  · have hw : Finite (H_wild n) := hfin_wild n
    rw [hval_split (tamePrime a) n,
      padicValNat_eq_zero_of_ne_powerSeries_module (hne_p a) (H_wild n), zero_add,
      sum_ite_eq_of_injective hinj_prime (fun b ↦ padicValNat (tamePrime a) (Nat.card (H_tame b n)))
        a]
  · have hw : Finite (H_wild n) := hfin_wild n
    rw [hval_split p n, sum_ite_eq_zero _ (fun a ↦ (hne_p a).symm), add_zero]
    exact hC_wild n

/-- **Explicit stabilized and Shapiro-ceiling specializations of multi-prime products.** -/
theorem multiPrime_stabilized_and_induced_product_bounds {p n₀ n : ℕ} [Fact p.Prime] (hn : n₀ ≤ n)
    {H_p : Type*} [AddCommGroup H_p] [Module ℤ_[p]⟦X⟧ H_p] [Finite H_p]
    {ι_stab ι_ind : Type*} [Finite ι_stab] [Finite ι_ind]
    (ℓ_stab : ι_stab → ℕ) (ℓ_ind : ι_ind → ℕ) [∀ a, Fact (ℓ_stab a).Prime]
    [∀ b, Fact (ℓ_ind b).Prime] (hinj_stab : Function.Injective ℓ_stab)
    (hinj_ind : Function.Injective ℓ_ind) (hdisj : ∀ a b, ℓ_stab a ≠ ℓ_ind b)
    (hne_stab : ∀ a, ℓ_stab a ≠ p) (hne_ind : ∀ b, ℓ_ind b ≠ p)
    {N_stab : ι_stab → Type*} [∀ a, AddCommGroup (N_stab a)] [∀ a, Module ℤ_[ℓ_stab a] (N_stab a)]
    (ρ₀ : ∀ a, Representation ℤ_[ℓ_stab a] (Multiplicative (ZMod (p ^ n₀))) (N_stab a))
    [∀ a, Finite (ρ₀ a).Coinvariants] (r : ι_ind → ℕ) (u : ∀ b, ℤ_[ℓ_ind b]ˣ)
    (hu₁ : ∀ b, (ℓ_ind b : ℤ_[ℓ_ind b]) ∣ (u b : ℤ_[ℓ_ind b]) - 1)
    (hu₂ : ∀ b, ℓ_ind b = 2 → (4 : ℤ_[ℓ_ind b]) ∣ (u b : ℤ_[ℓ_ind b]) - 1)
    (hu_ne : ∀ b, u b ≠ 1) {i : ℤ} (hi : i ≠ 0)
    (χ ψ : ∀ b, ZMod (p ^ n) → Multiplicative (ZMod (p ^ n)) →* ℤ_[ℓ_ind b]ˣ)
    (γ : Multiplicative (ZMod (p ^ n))) :
    let Stab_n := ∀ a : ι_stab, Representation.Coinvariants ((ρ₀ a).comp (towerCastHom p hn))
    let Ind_n := ∀ b : ι_ind, ∀ s : ZMod (p ^ n),
      QuotSMulTop (twistDiffScalar (χ b s) (ψ b s) γ (u b) i) (Fin (r b) → ℤ_[ℓ_ind b])
    Finite (H_p × Stab_n × Ind_n) ∧
      padicValNat p (Nat.card (H_p × Stab_n × Ind_n)) = padicValNat p (Nat.card H_p) ∧
      (∀ a : ι_stab, padicValNat (ℓ_stab a) (Nat.card (H_p × Stab_n × Ind_n)) =
          padicValNat (ℓ_stab a) (Nat.card (ρ₀ a).Coinvariants)) ∧
      (∀ b : ι_ind, padicValNat (ℓ_ind b) (Nat.card (H_p × Stab_n × Ind_n)) ≤
          tameInducedCeiling (r b) (u b) i * p ^ n) := by
  classical
  cases nonempty_fintype ι_stab
  cases nonempty_fintype ι_ind
  intro Stab_n Ind_n
  have hfin_stab : ∀ a : ι_stab,
      Finite (Representation.Coinvariants ((ρ₀ a).comp (towerCastHom p hn))) := fun a ↦
    Finite.of_equiv _ (coinvariantsEquivOfSurjective (towerCastHom_surj p hn) (ρ₀ a)).symm.toEquiv
  have hfin_ind : ∀ b : ι_ind, Finite (∀ s : ZMod (p ^ n),
      QuotSMulTop (twistDiffScalar (χ b s) (ψ b s) γ (u b) i) (Fin (r b) → ℤ_[ℓ_ind b])) :=
    fun b ↦ finite_pi_twistDiffScalar (χ b) (ψ b) γ (hu₁ b) (hu₂ b) (hu_ne b) hi
  have hfin_S : Finite Stab_n := Pi.finite
  have hfin_I : Finite Ind_n := Pi.finite
  have hval_tot : ∀ (q : ℕ) [Fact q.Prime],
      padicValNat q (Nat.card (H_p × Stab_n × Ind_n)) =
        padicValNat q (Nat.card H_p) +
          (∑ a : ι_stab, if q = ℓ_stab a then padicValNat q
              (Nat.card (Representation.Coinvariants ((ρ₀ a).comp (towerCastHom p hn)))) else 0) +
          (∑ b : ι_ind, if q = ℓ_ind b then padicValNat q (Nat.card (∀ s : ZMod (p ^ n),
              QuotSMulTop (twistDiffScalar (χ b s) (ψ b s) γ (u b) i)
                (Fin (r b) → ℤ_[ℓ_ind b]))) else 0) := fun q _ ↦ by
    rw [Nat.card_prod, padicValNat_mul_of_pos Nat.card_pos Nat.card_pos, Nat.card_prod,
      padicValNat_mul_of_pos Nat.card_pos Nat.card_pos,
      padicValNat_pi_padicInt_modules ℓ_stab
        (fun a ↦ Representation.Coinvariants ((ρ₀ a).comp (towerCastHom p hn))),
      padicValNat_pi_padicInt_modules ℓ_ind
        (fun b ↦ ∀ s : ZMod (p ^ n),
          QuotSMulTop (twistDiffScalar (χ b s) (ψ b s) γ (u b) i) (Fin (r b) → ℤ_[ℓ_ind b])),
      add_assoc]
  refine ⟨inferInstance, ?_, fun a ↦ ?_, fun b ↦ ?_⟩
  · rw [hval_tot p, sum_ite_eq_zero _ (fun a ↦ (hne_stab a).symm),
      sum_ite_eq_zero _ (fun b ↦ (hne_ind b).symm), add_zero, add_zero]
  · rw [hval_tot (ℓ_stab a), padicValNat_eq_zero_of_ne_powerSeries_module (hne_stab a) H_p,
      zero_add, sum_ite_eq_zero _ (fun b ↦ hdisj a b), add_zero,
      sum_ite_eq_of_injective hinj_stab (fun a' ↦ padicValNat (ℓ_stab a)
        (Nat.card (Representation.Coinvariants ((ρ₀ a').comp (towerCastHom p hn))))) a,
      padicValNat_natCard_coinvariants_comp_towerCastHom_eq (ℓ_stab a) p hn (ρ₀ a)]
  · rw [hval_tot (ℓ_ind b), padicValNat_eq_zero_of_ne_powerSeries_module (hne_ind b) H_p,
      zero_add, sum_ite_eq_zero _ (fun a ↦ (hdisj a b).symm), zero_add,
      sum_ite_eq_of_injective hinj_ind
        (fun b' ↦ padicValNat (ℓ_ind b) (Nat.card (∀ s : ZMod (p ^ n),
          QuotSMulTop (twistDiffScalar (χ b' s) (ψ b' s) γ (u b') i)
            (Fin (r b') → ℤ_[ℓ_ind b'])))) b,
      tameInducedCeiling_def]
    exact padicValNat_natCard_pi_twistDiffScalar_le_mul_pow (hne_ind b) (χ b) (ψ b) γ
      (hu₁ b) (hu₂ b) (hu_ne b) hi

end MultiPrimeDichotomy

/-! ### 5. Concrete Dual-Prime Realizations and Sharpness Counterexamples -/

section ConcreteRealizationsAndSharpness

private lemma padicInt_one_sub_val_and_ne_zero {ℓ : ℕ} [Fact ℓ.Prime] {x : ℤ_[ℓ]} {v : ℕ}
    (hv : 0 < v) (hval : (x - 1).valuation = v) : (1 - x).valuation = v ∧ 1 - x ≠ 0 := by
  have hassoc : Associated (1 - x) (x - 1) := by
    refine ⟨-1, ?_⟩
    rw [Units.val_neg, Units.val_one]
    ring
  have hv' : (1 - x).valuation = v := (padicInt_valuation_eq_of_associated hassoc).trans hval
  refine ⟨hv', fun h0 ↦ hv.ne ?_⟩
  have hv0 : ((0 : ℤ_[ℓ])).valuation = v := h0 ▸ hv'
  rwa [PadicInt.valuation_zero] at hv0

private lemma padicValNat_three_sixteen_pow_sub_one_eq (n : ℕ) :
    padicValNat 3 (16 ^ (3 ^ n) - 1) = n + 1 := by
  have hodd3 : Odd 3 := by decide
  have h := Nat.multiplicity_pow_sub_pow hodd3 (x := 16) (y := 1) (by decide) (by decide)
    (by decide) (pow_ne_zero n (by decide : (3 : ℕ) ≠ 0))
  have hmult15 : multiplicity 3 (16 - 1) = 1 := by
    have h15 : 16 - 1 = 3 * 5 := rfl
    rw [h15, Nat.multiplicity_mul (by decide) (by decide), Nat.Prime.multiplicity_self,
      multiplicity_eq_zero_of_not_dvd (by decide), add_zero]
  rw [one_pow, hmult15, Nat.multiplicity_prime_pow] at h
  rw [Nat.padicValNat_def, h, add_comm]

/-- **Concrete Realization 1: Dual-prime $(\ell = 5 \neq p = 3 \text{ vs. } \ell = p = 3)$
cohomology product at noncentral twist $i = 2$ with strictly nonzero descent error.** -/
theorem dualPrime_three_five_noncentral_twist_realization :
    have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    let F₃ : ℤ_[3][X] := Polynomial.X ^ 2 + Polynomial.C (3 : ℤ_[3]) * Polynomial.X +
      Polynomial.C (3 : ℤ_[3])
    let M₃ := ℤ_[3]⟦X⟧ ⧸ Ideal.span {(F₃ : ℤ_[3]⟦X⟧)}
    let u₃ := padicPrincipalUnitOneAddPow 3 le_rfl
    let Q₃ := fun n : ℕ ↦ QuotSMulTop (Iwasawa.omegaSeries 3 ℤ_[3] n) (TateTwistModule u₃ 2 M₃)
    let N_def := ℤ_[3]⟦X⟧ ⧸ maximalIdeal ℤ_[3]⟦X⟧
    let H₃ := fun n : ℕ ↦ Q₃ n × N_def
    let T₅ := fun n : ℕ ↦ QuotSMulTop (1 - (6 : ℤ_[5]) ^ (2 * 3 ^ n)) (Fin 1 → ℤ_[5])
    (TauCeti.Iwasawa.muInvariant ℤ_[3] M₃ = 0 ∧ TauCeti.Iwasawa.lambdaInvariant ℤ_[3] M₃ = 2) ∧
      (∀ n : ℕ, ∃ (f_n : Q₃ n →ₗ[ℤ_[3]⟦X⟧] H₃ n)
          (g_n : H₃ n →ₗ[ℤ_[3]⟦X⟧] omegaTorsion 3 ℤ_[3] N_def n),
        Injective f_n ∧ Exact f_n g_n ∧ Surjective g_n ∧
          padicValNat 3 (Nat.card (H₃ n)) - padicValNat 3 (Nat.card (Q₃ n)) = 1) ∧
      (∀ n : ℕ, Finite (H₃ n × T₅ n) ∧ padicValNat 5 (Nat.card (H₃ n × T₅ n)) = 1) ∧
      (∀ n ≥ 1, padicValNat 3 (Nat.card (H₃ n × T₅ n)) = 2 * n + 3) ∧
      (∀ n : ℕ, |(padicValNat 3 (Nat.card (H₃ n × T₅ n)) : ℤ) - 2 * (n : ℤ)| ≤ 3) := by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  intro _ F₃ M₃ u₃ Q₃ N_def H₃ T₅
  obtain ⟨hmu, hlam, _, hfin_nz, _, _⟩ := padicInt3_eisenstein_twist_linear_growth_witness
  have hfinQ : ∀ n : ℕ, Finite (Q₃ n) := hfin_nz 2 (by decide)
  have hF3_eq : F₃ = Polynomial.X ^ 2 + 3 * Polynomial.X + 3 := by
    dsimp only [F₃]
    simp only [map_ofNat]
  obtain ⟨hEis2, _, hdeg2, _, _, _, _⟩ := padicInt_three_eisenstein_quadratic_twisted_coinvariant
  have hdeg : F₃.natDegree = 2 := hF3_eq ▸ hdeg2
  have hmon : F₃.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg]
    simp [F₃]
  have HW := (⟨(hF3_eq ▸ hEis2).isWeaklyEisensteinAt, hmon⟩ :
    F₃.IsDistinguishedAt (maximalIdeal ℤ_[3])).isWeierstrassFactorizationAt
  have hfreeM : Module.Free ℤ_[3] M₃ := HW.free_quotient
  have hfinM : Module.Finite ℤ_[3] M₃ := HW.finite_quotient
  have hrankM : Module.finrank ℤ_[3] M₃ = 2 := HW.finrank_quotient.trans hdeg
  have hu3_val : (u₃.1 : ℤ_[3]) = 4 := by
    change (((padicPrincipalUnitOneAddPow 3 le_rfl).1 : ℤ_[3]ˣ) : ℤ_[3]) = 4
    rw [val_padicPrincipalUnitOneAddPow]
    norm_num
  have hu3_sq : (((u₃ ^ (2 : ℤ)).1 : ℤ_[3])) = 16 := by
    rw [Subgroup.coe_zpow, zpow_ofNat, Units.val_pow_eq_pow_val, hu3_val]
    norm_num
  have hQ0_card : Nat.card (Q₃ 0) = 3 := by
    rw [Nat.card_congr (quotSMulTopTateTwistOmegaEquiv M₃ 3 u₃ 2 0).toEquiv, hu3_sq, pow_zero,
      pow_one, pow_one]
    set w16 : ℤ_[3]ˣ := u₃.1 ^ 2
    have hw16_val : (w16 : ℤ_[3]) = 16 := by
      dsimp only [w16]
      rw [Units.val_pow_eq_pow_val, hu3_val]
      norm_num
    set r : ℤ_[3] := -15 * ((w16⁻¹ : ℤ_[3]ˣ) : ℤ_[3])
    have hw_r : (w16 : ℤ_[3]) * r = -15 := by
      dsimp only [r]
      rw [mul_comm (-15 : ℤ_[3]), ← mul_assoc, Units.mul_inv, one_mul]
    have hpoly_eq : PowerSeries.C (16 : ℤ_[3]) * (1 + PowerSeries.X) - 1 =
        ((Polynomial.C (w16 : ℤ_[3]) * (Polynomial.X - Polynomial.C r) : ℤ_[3][X]) : ℤ_[3]⟦X⟧) := by
      rw [Polynomial.coe_mul, Polynomial.coe_sub, Polynomial.coe_C, Polynomial.coe_X,
        Polynomial.coe_C, mul_sub, ← map_mul, hw_r, hw16_val]
      simp only [map_neg, map_ofNat]
      ring
    have hdeg_lin : (Polynomial.C (w16 : ℤ_[3]) * (Polynomial.X - Polynomial.C r)).natDegree = 1 :=
      le_antisymm ((Polynomial.natDegree_C_mul_le _ _).trans_eq (Polynomial.natDegree_X_sub_C r))
        (Polynomial.le_natDegree_of_ne_zero (by
          rw [Polynomial.coeff_C_mul, Polynomial.coeff_sub, Polynomial.coeff_X_one,
            Polynomial.coeff_C_succ, sub_zero, mul_one, hw16_val]
          norm_num))
    have hres273 : Algebra.norm ℤ_[3] (Ideal.Quotient.mk (Ideal.span {(F₃ : ℤ_[3]⟦X⟧)})
        ((Polynomial.C (w16 : ℤ_[3]) * (Polynomial.X - Polynomial.C r) : ℤ_[3][X]) : ℤ_[3]⟦X⟧)) =
        ((273 : ℕ) : ℤ_[3]) := by
      rw [HW.norm_mk_coe_eq_resultant, hdeg_lin, hdeg, Polynomial.resultant_C_mul_right,
        Polynomial.resultant_comm, Polynomial.resultant_X_sub_C_left _ _ _ (by rw [hdeg]),
        Nat.cast_ofNat]
      dsimp only [F₃]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
        Polynomial.eval_X]
      calc (w16 : ℤ_[3]) ^ 2 * ((-1) ^ (1 * 2) * (r ^ 2 + 3 * r + 3))
          = ((w16 : ℤ_[3]) * r) ^ 2 + 3 * (w16 : ℤ_[3]) * ((w16 : ℤ_[3]) * r) +
              3 * (w16 : ℤ_[3]) ^ 2 := by ring
        _ = 273 := by
            rw [hw_r, hw16_val]
            norm_num
    have h273_ne : ((273 : ℕ) : ℤ_[3]) ≠ 0 := Nat.cast_ne_zero.mpr (by decide)
    have hv273 : padicValNat 3 273 = 1 := by
      rw [show (273 : ℕ) = 3 * 91 from rfl, Nat.padicValNat_def,
        Nat.multiplicity_mul (by decide) (by decide), Nat.Prime.multiplicity_self,
        multiplicity_eq_zero_of_not_dvd (by decide), add_zero]
    rw [hpoly_eq, HW.natCard_quotSMulTop (hres273 ▸ h273_ne), hres273,
      PadicInt.natCard_quotient_span h273_ne, PadicInt.valuation_natCast, hv273, pow_one]
  have hQn_card : ∀ n ≥ 1, Nat.card (Q₃ n) = 3 ^ (2 * n + 2) := fun n hn ↦ by
    rw [Nat.card_congr (quotSMulTopTateTwistOmegaEquiv M₃ 3 u₃ 2 n).toEquiv, hu3_sq]
    set J := Ideal.span {(F₃ : ℤ_[3]⟦X⟧)}
    have ht_cube : (1 + Ideal.Quotient.mk J PowerSeries.X) ^ 3 = 1 := by
      have hpoly_P : ((1 + Polynomial.X : ℤ_[3][X]) ^ 3 - 1) = Polynomial.X * F₃ := by
        dsimp only [F₃]
        simp only [map_ofNat]
        ring
      have hpoly : ((1 + PowerSeries.X : ℤ_[3]⟦X⟧) ^ 3 - 1) = PowerSeries.X * (F₃ : ℤ_[3]⟦X⟧) := by
        simpa only [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_sub,
          Polynomial.coe_pow, Polynomial.coe_add, Polynomial.coe_one, Polynomial.coe_X,
          Polynomial.coe_mul] using
          congrArg (Polynomial.coeToPowerSeries.ringHom (R := ℤ_[3])) hpoly_P
      have hzero : Ideal.Quotient.mk J ((1 + PowerSeries.X : ℤ_[3]⟦X⟧) ^ 3 - 1) = 0 := by
        rw [hpoly, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
        exact ⟨PowerSeries.X, mul_comm _ _⟩
      rw [map_sub, map_pow, map_add, map_one] at hzero
      exact sub_eq_zero.mp hzero
    have ht_pow : (1 + Ideal.Quotient.mk J PowerSeries.X) ^ (3 ^ n) = 1 := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
      rw [add_comm 1 m, pow_succ', pow_mul, ht_cube, one_pow]
    have hpos16 : 0 < 16 ^ (3 ^ n) - 1 :=
      Nat.sub_pos_of_lt (Nat.one_lt_pow (pow_ne_zero n (by decide : (3 : ℕ) ≠ 0)) (by decide))
    have hmk_n : Ideal.Quotient.mk J
        (PowerSeries.C ((16 : ℤ_[3]) ^ 3 ^ n) * (1 + PowerSeries.X) ^ 3 ^ n - 1) =
        algebraMap ℤ_[3] M₃ (((16 ^ (3 ^ n) - 1 : ℕ) : ℤ_[3])) := by
      simp only [map_sub, map_mul, map_pow, map_add, map_one, ht_pow, mul_one,
        PowerSeries.C_eq_algebraMap, Ideal.Quotient.mk_algebraMap]
      rw [Nat.cast_sub (Nat.one_le_pow _ _ (by decide)), Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one,
        map_sub, map_pow, map_ofNat, map_one]
    have hne_sq : ((((16 ^ (3 ^ n) - 1) ^ 2 : ℕ) : ℤ_[3])) ≠ 0 :=
      Nat.cast_ne_zero.mpr (sq_pos_of_pos hpos16).ne'
    have hnorm_n : Algebra.norm ℤ_[3] (Ideal.Quotient.mk J
        (PowerSeries.C ((16 : ℤ_[3]) ^ 3 ^ n) * (1 + PowerSeries.X) ^ 3 ^ n - 1)) =
        ((((16 ^ (3 ^ n) - 1) ^ 2 : ℕ) : ℤ_[3])) := by
      rw [hmk_n, Algebra.norm_algebraMap, hrankM, Nat.cast_pow]
    have hval_sq : padicValNat 3 ((16 ^ (3 ^ n) - 1) ^ 2) = 2 * n + 2 := by
      have hm := padicValNat_three_sixteen_pow_sub_one_eq n
      rw [Nat.padicValNat_def] at hm ⊢
      rw [Nat.multiplicity_pow, hm]
      ring
    rw [HW.natCard_quotSMulTop (hnorm_n ▸ hne_sq), hnorm_n, PadicInt.natCard_quotient_span hne_sq,
      PadicInt.valuation_natCast, hval_sq]
  have hcard_Ndef : Nat.card N_def = 3 := by
    change Nat.card (ResidueField ℤ_[3]⟦X⟧) = 3
    rw [Nat.card_congr TauCeti.PowerSeries.residueFieldEquiv.toEquiv, PadicInt.card_residueField 3]
  have hfin_Ndef : Finite N_def := Nat.finite_of_card_ne_zero (hcard_Ndef.symm ▸ by decide)
  have htors_Ndef : ∀ n : ℕ, omegaTorsion 3 ℤ_[3] N_def n = ⊤ := fun n ↦ by
    rw [omegaTorsion_eq_top_iff]
    intro y
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
    change Ideal.Quotient.mk (maximalIdeal ℤ_[3]⟦X⟧) (Iwasawa.omegaSeries 3 ℤ_[3] n * r) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem]
    exact (maximalIdeal ℤ_[3]⟦X⟧).mul_mem_right r
      (Iwasawa.mem_maximalIdeal_of_constantCoeff_eq_zero
        (Iwasawa.constantCoeff_omegaSeries 3 ℤ_[3] n))
  have hT5_card : ∀ n : ℕ, Nat.card (T₅ n) = 5 ∧ Finite (T₅ n) := fun n ↦ by
    have hv5 := witness_five_three_valuation_eq_one n
    dsimp only at hv5
    obtain ⟨hd_val, hd_ne⟩ := padicInt_one_sub_val_and_ne_zero Nat.one_pos hv5
    have hc5 : Nat.card (T₅ n) = 5 := by
      rw [QuotSMulTop.natCard_eq_pow_finrank, PadicInt.natCard_quotient_span hd_ne,
        Module.finrank_fin_fun, hd_val, pow_one, pow_one]
    exact ⟨hc5, Nat.finite_of_card_ne_zero (hc5 ▸ by decide)⟩
  have h33 : padicValNat 3 3 = 1 := by rw [Nat.padicValNat_def, Nat.Prime.multiplicity_self]
  have hH3_val_err : ∀ n : ℕ,
      padicValNat 3 (Nat.card (H₃ n)) = padicValNat 3 (Nat.card (Q₃ n)) + 1 := fun n ↦ by
    have hQ_fin_n : Finite (Q₃ n) := hfinQ n
    rw [Nat.card_prod, padicValNat_mul_of_pos Nat.card_pos Nat.card_pos, hcard_Ndef, h33]
  have hD3 : ∀ n, padicValNat 3 (Nat.card (H₃ n × T₅ n)) = padicValNat 3 (Nat.card (Q₃ n)) + 1 :=
    fun n ↦ by
      obtain ⟨_, hf5⟩ := hT5_card n
      have hQ_fin_n : Finite (Q₃ n) := hfinQ n
      have hH_fin_n : Finite (H₃ n) := inferInstance
      rw [Nat.card_prod, padicValNat_mul_of_pos Nat.card_pos Nat.card_pos,
        (padicValNat_natCard_eq_zero_of_ne_padicInt_module (by decide : 3 ≠ 5) (T₅ n)).2, add_zero,
        hH3_val_err n]
  have hD3_0 : padicValNat 3 (Nat.card (H₃ 0 × T₅ 0)) = 2 := by rw [hD3 0, hQ0_card, h33]
  have hD3_ge1 : ∀ n ≥ 1, padicValNat 3 (Nat.card (H₃ n × T₅ n)) = 2 * n + 3 := fun n hn ↦ by
    rw [hD3 n, hQn_card n hn, Nat.padicValNat_def, multiplicity_base_pow (by decide : 1 < 3)]
  refine ⟨⟨hmu, hlam⟩, fun n ↦ ?_, fun n ↦ ?_, hD3_ge1, fun n ↦ ?_⟩
  · let eTop := Submodule.topEquiv.symm.trans (LinearEquiv.ofEq _ _ (htors_Ndef n).symm)
    let g_n : H₃ n →ₗ[ℤ_[3]⟦X⟧] omegaTorsion 3 ℤ_[3] N_def n :=
      eTop.toLinearMap.comp (LinearMap.snd ℤ_[3]⟦X⟧ (Q₃ n) N_def)
    have hex_fg : Exact (LinearMap.inl ℤ_[3]⟦X⟧ (Q₃ n) N_def) g_n := fun ⟨q, y⟩ ↦ by
      change eTop y = 0 ↔ ∃ q' : Q₃ n, (q', (0 : N_def)) = (q, y)
      rw [← map_zero eTop, eTop.injective.eq_iff]
      exact ⟨fun hy ↦ ⟨q, Prod.ext rfl hy.symm⟩, fun ⟨_, hEq⟩ ↦ (Prod.mk.inj hEq).2.symm⟩
    refine ⟨LinearMap.inl ℤ_[3]⟦X⟧ (Q₃ n) N_def, g_n, fun x₁ x₂ h ↦ (Prod.mk.inj h).1, hex_fg,
      eTop.surjective.comp Prod.snd_surjective, ?_⟩
    rw [hH3_val_err n]
    omega
  · obtain ⟨hc5, hf5⟩ := hT5_card n
    have hQ_fin_n : Finite (Q₃ n) := hfinQ n
    have hH_fin_n : Finite (H₃ n) := inferInstance
    refine ⟨inferInstance, ?_⟩
    rw [Nat.card_prod, padicValNat_mul_of_pos Nat.card_pos Nat.card_pos,
      padicValNat_eq_zero_of_ne_powerSeries_module (by decide : 5 ≠ 3) (H₃ n), zero_add, hc5,
      Nat.padicValNat_def, Nat.Prime.multiplicity_self]
  · rcases Nat.eq_zero_or_pos n with rfl | hpos
    · rw [hD3_0]
      norm_num
    · rw [hD3_ge1 n hpos]
      push_cast
      rw [add_sub_cancel_left]
      norm_num

/-- **Concrete Realization 2: Mixed $(\mu = 1, \lambda = 2)$ wild growth at $p = 5$ paired with
dyadic $(\ell = 2, p = 3, u_2 = 5, i = 2)$ tame twist bounds.** -/
theorem mixed_padicFive_and_dyadic_noncentral_realization :
    have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    let V₅ := ℤ_[5]⟦X⟧ ⧸ Ideal.span {PowerSeries.C (5 : ℤ_[5])}
    let F₅ : ℤ_[5][X] := Polynomial.X ^ 2 + Polynomial.C (5 : ℤ_[5])
    let H₅ := ℤ_[5]⟦X⟧ ⧸ Ideal.span {(F₅ : ℤ_[5]⟦X⟧)}
    let M₅ := V₅ × H₅
    let u₅ := padicPrincipalUnitOneAddPow 5 le_rfl
    (∀ i : ℤ, TauCeti.Iwasawa.muInvariant ℤ_[5] (TateTwistModule u₅ i M₅) = 1 ∧
      TauCeti.Iwasawa.lambdaInvariant ℤ_[5] (TateTwistModule u₅ i M₅) = 2) ∧
      (∀ n : ℕ, Finite (QuotSMulTop (Iwasawa.omegaSeries 5 ℤ_[5] n) M₅) ∧
        padicValNat 5 (Nat.card (QuotSMulTop (Iwasawa.omegaSeries 5 ℤ_[5] n) M₅)) =
          5 ^ n + 2 * n + 1) ∧
      (∀ n : ℕ,
        padicValNat 2 (Nat.card (QuotSMulTop (1 - (5 : ℤ_[2]) ^ (2 * 3 ^ n)) (Fin 1 → ℤ_[2]))) = 3 ∧
        padicValNat 2 (Nat.card (QuotSMulTop (1 - (5 : ℤ_[2]) ^ (2 * 3 ^ n))
          (ZMod (3 ^ n) → Fin 2 → ℤ_[2]))) = 6 * 3 ^ n) := by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  intro _ V₅ F₅ H₅ M₅ u₅
  obtain ⟨hmu5, hlam5, hgrowth5⟩ := padicInt_mixed_vertical_horizontal_growth_witness 5 (by decide)
  refine ⟨fun i ↦ ⟨(muInvariant_tateTwistModule M₅ u₅ i).trans hmu5,
    (lambdaInvariant_tateTwistModule M₅ u₅ i).trans hlam5⟩,
    fun n ↦ ⟨(hgrowth5 n).1, (hgrowth5 n).2.2⟩, fun n ↦ ?_⟩
  obtain ⟨hd2_val, hd2_ne⟩ := padicInt_one_sub_val_and_ne_zero (by decide : 0 < 3)
    (witness_two_three_dyadic_twist_two_valuation_eq_three n)
  set d2 : ℤ_[2] := 1 - (5 : ℤ_[2]) ^ (2 * 3 ^ n)
  have hfixed2 : padicValNat 2 (Nat.card (QuotSMulTop d2 (Fin 1 → ℤ_[2]))) = 3 := by
    rw [QuotSMulTop.natCard_eq_pow_finrank, PadicInt.natCard_quotient_span hd2_ne,
      Module.finrank_fin_fun, hd2_val, pow_one, Nat.padicValNat_def, Nat.multiplicity_prime_pow]
  have hrank_ind : Module.finrank ℤ_[2] (ZMod (3 ^ n) → Fin 2 → ℤ_[2]) = 2 * 3 ^ n := by
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, ZMod.card,
      Module.finrank_fin_fun, smul_eq_mul, mul_comm]
  have hind2 : padicValNat 2
      (Nat.card (QuotSMulTop d2 (ZMod (3 ^ n) → Fin 2 → ℤ_[2]))) = 6 * 3 ^ n := by
    have h6 : 3 * (2 * 3 ^ n) = 6 * 3 ^ n := by ring
    rw [QuotSMulTop.natCard_eq_pow_finrank, PadicInt.natCard_quotient_span hd2_ne, hrank_ind,
      hd2_val, ← pow_mul, h6, Nat.padicValNat_def, Nat.multiplicity_prime_pow]
  exact ⟨hfixed2, hind2⟩

/-- **Sharpness Counterexample 1: Central critical twist $i = 0$ failure.** -/
theorem central_twist_zero_infinite_counterexample {ℓ p r : ℕ} [Fact ℓ.Prime] (hr : 0 < r)
    (u : ℤ_[ℓ]ˣ) :
    let L₀ := ℤ_[3]⟦X⟧ ⧸ Ideal.span {((Polynomial.X : ℤ_[3][X]) : ℤ_[3]⟦X⟧)}
    let u₃ := padicPrincipalUnitOneAddPow 3 le_rfl
    (∀ n : ℕ, Infinite (QuotSMulTop (((u ^ ((0 : ℤ) * (p : ℤ) ^ n) : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) - 1)
          (Fin r → ℤ_[ℓ])) ∧
        ¬ Finite (QuotSMulTop (((u ^ ((0 : ℤ) * (p : ℤ) ^ n) : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) - 1)
          (Fin r → ℤ_[ℓ]))) ∧
      (∀ n : ℕ, Infinite (QuotSMulTop (Iwasawa.omegaSeries 3 ℤ_[3] n) (TateTwistModule u₃ 0 L₀)) ∧
        ¬ Finite (QuotSMulTop (Iwasawa.omegaSeries 3 ℤ_[3] n) (TateTwistModule u₃ 0 L₀))) ∧
      (∀ i : ℤ, i ≠ 0 → ∀ n : ℕ,
        Finite (QuotSMulTop (Iwasawa.omegaSeries 3 ℤ_[3] n) (TateTwistModule u₃ i L₀))) := by
  intro L₀ u₃
  refine ⟨fun n ↦ ?_, fun n ↦ ?_, fun i hi n ↦ ?_⟩
  · have hzero_s : (((u ^ ((0 : ℤ) * (p : ℤ) ^ n) : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) - 1) = 0 := by
      rw [zero_mul, zpow_zero, Units.val_one, sub_self]
    rw [hzero_s]
    let idx₀ : Fin r := ⟨0, hr⟩
    have hinf : Infinite (QuotSMulTop (0 : ℤ_[ℓ]) (Fin r → ℤ_[ℓ])) := by
      refine Infinite.of_injective
        (fun a : ℤ_[ℓ] ↦
          (Submodule.Quotient.mk (Pi.single idx₀ a) : QuotSMulTop (0 : ℤ_[ℓ]) (Fin r → ℤ_[ℓ])))
        fun a₁ a₂ hEq ↦ ?_
      rw [Submodule.Quotient.eq, zero_smul, Submodule.zero_eq_bot, Submodule.mem_bot,
        sub_eq_zero] at hEq
      have h0 := congrFun hEq idx₀
      rwa [Pi.single_eq_same, Pi.single_eq_same] at h0
    exact ⟨hinf, not_finite_iff_infinite.mpr hinf⟩
  · let e0 := QuotSMulTop.congr (Iwasawa.omegaSeries 3 ℤ_[3] n)
      (cyclotomicTwistCongr L₀ (zpow_zero u₃) ≪≫ₗ cyclotomicTwistOneEquiv L₀)
    obtain ⟨_, _, _, _, haug, _⟩ := Iwasawa.padicInt_augmentation_nu_growth_witness 3
    have hinf_untw : Infinite (QuotSMulTop (Iwasawa.omegaSeries 3 ℤ_[3] n) L₀) := (haug n).1
    have hinf : Infinite (QuotSMulTop (Iwasawa.omegaSeries 3 ℤ_[3] n) (TateTwistModule u₃ 0 L₀)) :=
      Infinite.of_injective e0.symm e0.symm.injective
    exact ⟨hinf, not_finite_iff_infinite.mpr hinf⟩
  · let ei := quotSMulTopTateTwistOmegaEquiv L₀ 3 u₃ i n
    have hinj_u3 : Injective (fun k : ℤ ↦ u₃.1 ^ k) :=
      zpow_injective_of_odd_mem_unitsPrincipal_one (by decide)
        (padicPrincipalUnitOneAddPow_mem_unitsPrincipal 3 le_rfl)
        (padicPrincipalUnitOneAddPow_ne_one 3 le_rfl)
    have hc_ne : ((((u₃ ^ i).1 : ℤ_[3])) ^ 3 ^ n) ≠ 1 := fun hc1 ↦ by
      have hu_eq : u₃.1 ^ (i * ((3 ^ n : ℕ) : ℤ)) = u₃.1 ^ (0 : ℤ) := by
        rw [zpow_zero, zpow_mul, zpow_natCast, Units.ext_iff, Units.val_pow_eq_pow_val,
          ← Subgroup.coe_zpow, Units.val_one]
        exact hc1
      exact mul_ne_zero hi (Nat.cast_ne_zero.mpr (pow_ne_zero n (by decide))) (hinj_u3 hu_eq)
    have hfin_X : Finite (QuotSMulTop (twistedOmegaSeries 3 n ((((u₃ ^ i).1 : ℤ_[3])) ^ 3 ^ n))
        (ℤ_[3]⟦X⟧ ⧸ Ideal.span {(PowerSeries.X : ℤ_[3]⟦X⟧)})) :=
      (finite_quotSMulTop_twistedOmegaSeries_augmentation_iff 3 n _).mpr hc_ne
    let eL := QuotSMulTop.congr (twistedOmegaSeries 3 n ((((u₃ ^ i).1 : ℤ_[3])) ^ 3 ^ n))
      (Submodule.quotEquivOfEq (Ideal.span {((Polynomial.X : ℤ_[3][X]) : ℤ_[3]⟦X⟧)})
        (Ideal.span {(PowerSeries.X : ℤ_[3]⟦X⟧)}) (by rw [Polynomial.coe_X]))
    have hfin_tw : Finite (QuotSMulTop
        (PowerSeries.C ((((u₃ ^ i).1 : ℤ_[3])) ^ 3 ^ n) * (1 + PowerSeries.X) ^ 3 ^ n - 1) L₀) := by
      rw [PowerSeries.C_eq_algebraMap, ← Algebra.smul_def, ← twistedOmegaSeries_eq]
      exact Finite.of_equiv _ eL.symm.toEquiv
    exact Finite.of_equiv _ ei.symm.toEquiv

/-- **Sharpness Counterexample 2: Exceptional noncentral twist $i = -1 \neq 0$** on
$F(X) = (1 + X) - 4 \in \mathbb{Z}_3[X]$ with $u_3 = 4 \in 1 + 3\mathbb{Z}_3$. -/
theorem exceptional_noncentral_twist_infinite_counterexample :
    let F : ℤ_[3][X] := (1 + Polynomial.X) - Polynomial.C (4 : ℤ_[3])
    let M := ℤ_[3]⟦X⟧ ⧸ Ideal.span {(F : ℤ_[3]⟦X⟧)}
    let u₃ := padicPrincipalUnitOneAddPow 3 le_rfl
    (-1 : ℤ) ≠ 0 ∧ (∀ n : ℕ, Finite (QuotSMulTop (Iwasawa.omegaSeries 3 ℤ_[3] n) M) ∧
        Nat.card (QuotSMulTop (Iwasawa.omegaSeries 3 ℤ_[3] n) M) = 3 ^ (n + 1)) ∧
      twistDistinguishedPoly u₃.1 F = Polynomial.X ∧
      (∀ n : ℕ,
        Infinite (QuotSMulTop (Iwasawa.omegaSeries 3 ℤ_[3] n) (TateTwistModule u₃ (-1) M)) ∧
        ¬ Finite (QuotSMulTop (Iwasawa.omegaSeries 3 ℤ_[3] n) (TateTwistModule u₃ (-1) M))) ∧
      (∀ {H : ℕ → Type} [∀ n, AddCommGroup (H n)] [∀ n, Module ℤ_[3]⟦X⟧ (H n)]
        (f : ∀ n, QuotSMulTop (Iwasawa.omegaSeries 3 ℤ_[3] n)
          (TateTwistModule u₃ (-1) M) →ₗ[ℤ_[3]⟦X⟧] H n),
        (∀ n, Injective (f n)) → ∀ n : ℕ, Infinite (H n) ∧ ¬ Finite (H n)) := by
  intro F M u₃
  obtain ⟨huntw, hshift, _, hinf_all⟩ := padicInt3_exceptional_twist_infinite_counterexample
  refine ⟨by decide, huntw, hshift, hinf_all, fun {H} _ _ f hf n ↦ ?_⟩
  have hinfQ := (hinf_all n).1
  have hinfH : Infinite (H n) := Infinite.of_injective (f n) (hf n)
  exact ⟨hinfH, not_finite_iff_infinite.mpr hinfH⟩
end ConcreteRealizationsAndSharpness
end EtaleCohomology.NoncentralTwist
