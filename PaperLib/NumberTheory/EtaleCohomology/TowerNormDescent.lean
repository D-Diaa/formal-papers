module

public import PaperLib.NumberTheory.EtaleCohomology.IwasawaDescent.CyclicHochschildSerre
public import PaperLib.NumberTheory.EtaleCohomology.IwasawaDescent.LimitKernelControl
public import PaperLib.NumberTheory.EtaleCohomology.IwasawaDescent.TateTwistAlgebra
public import PaperLib.NumberTheory.EtaleCohomology.IwasawaDescent.TwistedCoinvariantQuotient
public import PaperLib.NumberTheory.GaloisRepresentation.TateTwist
public import PaperLib.NumberTheory.Iwasawa.ZpExtension

import Mathlib.RingTheory.Ideal.Height
import Mathlib.RingTheory.Support
import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Cyclotomic.Rational
import TauCeti.GroupTheory.Index.Exact
import TauCeti.RingTheory.QuotSMulTop

/-!
# Galois $\mathbb{Z}_p$-Tower Filtrations and Character-Twist Module Transport

Along a profinite $\mathbb{Z}_p$-extension $L / K$ with Galois group $\Gamma = \mathrm{Gal}(L / K)
\cong \mathbb{Z}_p$ and canonical open normal subgroups $\Gamma_n$ of index $p^n$, Soulé's and
Jannsen's Iwasawa descent bridges Galois-theoretic Hochschild–Serre norm coinvariants along finite
cyclic quotients $\Gamma / \Gamma_n$ and $\Lambda$-algebraic character-twisted modules over
$\Lambda = \mathcal{O}\llbracket X \rrbracket$.

Following C. Soulé, *Perfect forms and the Vandiver conjecture* (*J. Reine Angew. Math.* **517**,
1999, 209–221) and J. Neukirch, A. Schmidt, and K. Wingberg, *Cohomology of Number Fields* (2nd
ed., Springer, 2008, Chapters VIII–XI), this module establishes:

1. **Galois $\mathbb{Z}_p$-tower filtrations and Hochschild–Serre Tate-twist descent**: canonical
   open normal subgroup chains `zpLevelSubgroup` and absolute-Galois pullbacks
   `absZpLevelSubgroup`, exact $p^n$ and $p^{n - m}$ cyclic subquotient cardinalities, vanishing
   of rational integral Tate-line invariants $(\mathbb{Z}_p(i))^{G_{\mathbb{Q}}} = 0$ for $i \neq
   0$, multi-step inflation and $p^{n - m}$-norm kernel laws, degree-$2$ Tate-norm coinvariant
   isomorphisms and Herbrand injectivity criteria, and prime-to-$p$ ($\ell \neq p$) tame $H^1$
   invariant descent.
2. **$\Lambda$-algebra character-twist module transport**: twisted cyclotomic series
   `tateOmegaSeries` and `tateNuSeries`, twisted torsion filtrations `tateOmegaTorsion`, the
   character-twisted module carrier `TwistedIwasawaModule`, canonical $\mathcal{O}$-linear
   coinvariant and torsion bridges, $\Lambda$-linear Weierstrass principal-quotient transport, and
   prime-support invariance under `twistSeriesEquiv`.
3. **Ground realizations and Galois sharpness counterexamples**: concrete `0`-axiom ground
   producers over $\mathbb{Z}_3\llbracket X \rrbracket$ ($u = 4$) and
   $\mathbb{Z}_2\llbracket X \rrbracket$ ($u = 5$) for `TwistedIwasawaModule`, together with
   explicit sharpness counterexamples for $H^2$ restriction and inflation non-injectivity when
   $H^1$ hypotheses are omitted.

## Main declarations

* `EtaleCohomology.CoinvariantDescent.zpLevelSubgroup`,
  `EtaleCohomology.CoinvariantDescent.absZpLevelSubgroup`,
  `EtaleCohomology.CoinvariantDescent.tateTwistRep`,
  `EtaleCohomology.CoinvariantDescent.zpTowerChainInflation`,
  `EtaleCohomology.CoinvariantDescent.invariants_tateLine_rat_padicInt_eq_bot`,
  `EtaleCohomology.CoinvariantDescent.zpTowerKerResH2Equiv`,
  `EtaleCohomology.CoinvariantDescent.zpTower_res_h2_injective_iff_subsingleton_h1`,
  `EtaleCohomology.CoinvariantDescent.absZpTateTwistKerResH2Equiv`,
  `EtaleCohomology.CoinvariantDescent.zpTowerTameRestrictionH1Equiv`.
* `EtaleCohomology.CoinvariantDescent.tateOmegaSeries`,
  `EtaleCohomology.CoinvariantDescent.tateNuSeries`,
  `EtaleCohomology.CoinvariantDescent.tateOmegaTorsion`,
  `EtaleCohomology.CoinvariantDescent.AvoidsTwistedSupport`,
  `EtaleCohomology.CoinvariantDescent.TwistedIwasawaModule`,
  `EtaleCohomology.CoinvariantDescent.twistedCoinvariantLinearEquiv`,
  `EtaleCohomology.CoinvariantDescent.twistedTorsionLinearEquiv`,
  `EtaleCohomology.CoinvariantDescent.twistedQuotientSpanLinearEquiv`,
  `EtaleCohomology.CoinvariantDescent.avoidsCyclotomicSupport_twistedIwasawaModule_iff`.
* `EtaleCohomology.CoinvariantDescent.padicThreeTwistedLinearGenerator`,
  `EtaleCohomology.CoinvariantDescent.padicTwoTwistedEisensteinGenerator`,
  `EtaleCohomology.CoinvariantDescent.twistedIwasawaModule_ground_witnesses`,
  `EtaleCohomology.CoinvariantDescent.h2_restriction_inflation_noninjective_counterexample`.
-/

@[expose] public section

open CategoryTheory Limits Function IsLocalRing Polynomial PowerSeries Rep Submodule
open EtaleCohomology.TowerDescent
open scoped Pointwise Polynomial PowerSeries

namespace EtaleCohomology.CoinvariantDescent

universe u

/-! ### 1. Galois $\mathbb{Z}_p$-Tower Filtrations and Hochschild–Serre Norm Descent -/

section GaloisZpTowerDescent

section LevelSubgroupFiltration

variable (p : ℕ) [hp : Fact p.Prime] (K L : Type*) [Field K] [Field L] [Algebra K L]
  [Iwasawa.IsZpExtension p K L]

/-- The canonical level-$n$ open normal subgroup $\Gamma_n \trianglelefteq \mathrm{Gal}(L / K)$ of
a $\mathbb{Z}_p$-extension $L / K$, viewed as a `Subgroup Gal(L/K)`. -/
noncomputable abbrev zpLevelSubgroup (n : ℕ) : Subgroup Gal(L/K) :=
  (Iwasawa.zpGaloisLevel p K L n).toSubgroup

/-- Definitional expansion of `zpLevelSubgroup`. -/
theorem zpLevelSubgroup_def (n : ℕ) :
    zpLevelSubgroup p K L n = (Iwasawa.zpGaloisLevel p K L n).toSubgroup :=
  rfl

/-- At level $0$, `zpLevelSubgroup p K L 0` is the full Galois group `⊤`. -/
@[scoped simp]
theorem zpLevelSubgroup_zero : zpLevelSubgroup p K L 0 = ⊤ := by
  rw [zpLevelSubgroup_def, Iwasawa.zpGaloisLevel_zero]
  rfl

/-- Order-reversal law `zpLevelSubgroup p K L n ≤ zpLevelSubgroup p K L m ↔ m ≤ n`. -/
@[scoped simp]
theorem zpLevelSubgroup_le_iff {m n : ℕ} :
    zpLevelSubgroup p K L n ≤ zpLevelSubgroup p K L m ↔ m ≤ n :=
  Iwasawa.zpGaloisLevel_le_zpGaloisLevel_iff p K L

/-- The canonical level filtration `n ↦ zpLevelSubgroup p K L n` is antitone. -/
theorem antitone_zpLevelSubgroup : Antitone (zpLevelSubgroup p K L) :=
  fun _ _ hmn ↦ (zpLevelSubgroup_le_iff p K L).mpr hmn

/-- The intersection $\bigcap_{n \in \mathbb{N}} \Gamma_n$ in `Gal(L/K)` is trivial. -/
theorem iInf_zpLevelSubgroup : (⨅ n : ℕ, zpLevelSubgroup p K L n) = ⊥ :=
  Iwasawa.iInf_zpGaloisLevel p K L

/-- The quotient `Gal(L/K) ⧸ zpLevelSubgroup p K L n` has exact cardinality `p ^ n`. -/
theorem natCard_quotient_zpLevelSubgroup (n : ℕ) :
    Nat.card (Gal(L/K) ⧸ zpLevelSubgroup p K L n) = p ^ n := by
  rw [zpLevelSubgroup_def, ← Subgroup.index_eq_card, Iwasawa.index_zpGaloisLevel]

/-- The quotient `Gal(L/K) ⧸ zpLevelSubgroup p K L n` is cyclic. -/
theorem isCyclic_quotient_zpLevelSubgroup (n : ℕ) :
    IsCyclic (Gal(L/K) ⧸ zpLevelSubgroup p K L n) := by
  obtain ⟨e⟩ := Iwasawa.nonempty_quotientZpGaloisLevelMulEquiv p K L n
  have hne : NeZero (p ^ n) := ⟨pow_ne_zero n hp.out.ne_zero⟩
  exact isCyclic_of_surjective e.symm e.symm.surjective

/-- For $m \le n$, the intermediate step subquotient $\Gamma_m / \Gamma_n$ has exact cardinality
$p^{n - m}$. -/
theorem natCard_subquotient_zpLevelSubgroup {m n : ℕ} (hmn : m ≤ n) :
    Nat.card (zpLevelSubgroup p K L m ⧸
      (zpLevelSubgroup p K L n).subgroupOf (zpLevelSubgroup p K L m)) = p ^ (n - m) := by
  have hle : zpLevelSubgroup p K L n ≤ zpLevelSubgroup p K L m :=
    antitone_zpLevelSubgroup p K L hmn
  have hrel := Subgroup.relIndex_mul_index hle
  rw [Subgroup.relIndex, zpLevelSubgroup_def, zpLevelSubgroup_def,
    Iwasawa.index_zpGaloisLevel, Iwasawa.index_zpGaloisLevel] at hrel
  have hpow : p ^ n = p ^ (n - m) * p ^ m := by
    rw [← pow_add, Nat.sub_add_cancel hmn]
  have hpm : 0 < p ^ m := pow_pos hp.out.pos m
  rw [← Subgroup.index_eq_card]
  exact Nat.mul_right_cancel hpm (hrel.trans hpow)

end LevelSubgroupFiltration

section AbsoluteGaloisPullbackAndTateTwist

/-- Normal restriction homomorphism from `Field.absoluteGaloisGroup K` onto `Gal(M/K)` for an
intermediate field $M / K$ inside `AlgebraicClosure K` that is normal over $K$. -/
noncomputable def absRestrictNormalHom (K : Type*) [Field K]
    (M : IntermediateField K (AlgebraicClosure K)) [Normal K M] :
    Field.absoluteGaloisGroup K →* Gal(M/K) :=
  AlgEquiv.restrictNormalHom M

/-- Pullback normal subgroup $\widetilde{\Gamma}_n \trianglelefteq G_K$ of
`zpLevelSubgroup p K M n` in `Field.absoluteGaloisGroup K` along normal restriction to an
intermediate $\mathbb{Z}_p$-extension $M / K$ inside `AlgebraicClosure K`. -/
noncomputable abbrev absZpLevelSubgroup (p : ℕ) [Fact p.Prime] (K : Type*) [Field K]
    (M : IntermediateField K (AlgebraicClosure K)) [Iwasawa.IsZpExtension p K M] (n : ℕ) :
    Subgroup (Field.absoluteGaloisGroup K) :=
  ((QuotientGroup.mk' (zpLevelSubgroup p K M n)).comp (absRestrictNormalHom K M)).ker

/-- Definitional expansion of `absZpLevelSubgroup`. -/
theorem absZpLevelSubgroup_def (p : ℕ) [Fact p.Prime] (K : Type*) [Field K]
    (M : IntermediateField K (AlgebraicClosure K)) [Iwasawa.IsZpExtension p K M] (n : ℕ) :
    absZpLevelSubgroup p K M n =
      ((QuotientGroup.mk' (zpLevelSubgroup p K M n)).comp (absRestrictNormalHom K M)).ker :=
  rfl

/-- `absZpLevelSubgroup p K M n` coincides with `(zpLevelSubgroup p K M n).comap` along
`absRestrictNormalHom K M`. -/
theorem absZpLevelSubgroup_eq_comap (p : ℕ) [Fact p.Prime] (K : Type*) [Field K]
    (M : IntermediateField K (AlgebraicClosure K)) [Iwasawa.IsZpExtension p K M] (n : ℕ) :
    absZpLevelSubgroup p K M n =
      (zpLevelSubgroup p K M n).comap (absRestrictNormalHom K M) := by
  ext σ
  rw [absZpLevelSubgroup_def, MonoidHom.mem_ker, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
    QuotientGroup.eq_one_iff, Subgroup.mem_comap]

/-- The absolute Galois level filtration `n ↦ absZpLevelSubgroup p K M n` is antitone. -/
theorem antitone_absZpLevelSubgroup (p : ℕ) [Fact p.Prime] (K : Type*) [Field K]
    (M : IntermediateField K (AlgebraicClosure K)) [Iwasawa.IsZpExtension p K M] :
    Antitone (absZpLevelSubgroup p K M) := by
  intro m n hmn
  rw [absZpLevelSubgroup_eq_comap, absZpLevelSubgroup_eq_comap]
  exact Subgroup.comap_mono (antitone_zpLevelSubgroup p K M hmn)

/-- Canonical multiplicative isomorphism
`Field.absoluteGaloisGroup K ⧸ absZpLevelSubgroup p K M n ≃* Gal(M/K) ⧸ zpLevelSubgroup p K M n`
induced by surjectivity of `absRestrictNormalHom K M`. -/
noncomputable def absZpQuotientMulEquiv (p : ℕ) [Fact p.Prime] (K : Type*) [Field K]
    (M : IntermediateField K (AlgebraicClosure K)) [Iwasawa.IsZpExtension p K M] (n : ℕ) :
    (Field.absoluteGaloisGroup K ⧸ absZpLevelSubgroup p K M n) ≃*
      (Gal(M/K) ⧸ zpLevelSubgroup p K M n) :=
  QuotientGroup.quotientKerEquivOfSurjective
    ((QuotientGroup.mk' (zpLevelSubgroup p K M n)).comp (absRestrictNormalHom K M))
    ((QuotientGroup.mk'_surjective (zpLevelSubgroup p K M n)).comp
      (AlgEquiv.restrictNormalHom_surjective (AlgebraicClosure K)))

/-- The absolute Galois quotient `Field.absoluteGaloisGroup K ⧸ absZpLevelSubgroup p K M n` is
cyclic of exact cardinality `p ^ n`. -/
theorem natCard_quotient_absZpLevelSubgroup (p : ℕ) [Fact p.Prime] (K : Type*) [Field K]
    (M : IntermediateField K (AlgebraicClosure K)) [Iwasawa.IsZpExtension p K M] (n : ℕ) :
    IsCyclic (Field.absoluteGaloisGroup K ⧸ absZpLevelSubgroup p K M n) ∧
      Nat.card (Field.absoluteGaloisGroup K ⧸ absZpLevelSubgroup p K M n) = p ^ n := by
  let e := absZpQuotientMulEquiv p K M n
  have hcycM : IsCyclic (Gal(M/K) ⧸ zpLevelSubgroup p K M n) :=
    isCyclic_quotient_zpLevelSubgroup p K M n
  refine ⟨isCyclic_of_surjective e.symm e.symm.surjective, ?_⟩
  rw [Nat.card_congr e.toEquiv, natCard_quotient_zpLevelSubgroup]

/-- Categorical `Rep A (Field.absoluteGaloisGroup K)` object attached to the $i$-th cyclotomic
Tate twist `ρ.tateTwist p i` of an $A$-linear Galois representation `ρ`. -/
noncomputable def tateTwistRep (p : ℕ) [Fact p.Prime] {K A V : Type u} [Field K] [CommRing A]
    [Algebra ℤ_[p] A] [AddCommGroup V] [Module A V] (i : ℤ)
    (ρ : Representation A (Field.absoluteGaloisGroup K) V) :
    Rep A (Field.absoluteGaloisGroup K) :=
  Rep.of (ρ.tateTwist p i)

/-- Underlying `Representation` of `tateTwistRep p i ρ`. -/
@[scoped simp]
theorem tateTwistRep_ρ (p : ℕ) [Fact p.Prime] {K A V : Type u} [Field K] [CommRing A]
    [Algebra ℤ_[p] A] [AddCommGroup V] [Module A V] (i : ℤ)
    (ρ : Representation A (Field.absoluteGaloisGroup K) V) :
    (tateTwistRep p i ρ).ρ = ρ.tateTwist p i :=
  rfl

/-- **Vanishing of noncentral rational Tate-line invariants:** over $K = \mathbb{Q}$, for every
prime $p$ and every nonzero integer twist $i \neq 0$, the $G_{\mathbb{Q}}$-invariants of the
integral $p$-adic Tate line $\mathbb{Z}_p(i)$ are trivial. -/
theorem invariants_tateLine_rat_padicInt_eq_bot (p : ℕ) [Fact p.Prime] {i : ℤ} (hi : i ≠ 0) :
    (Representation.tateLine p ℚ ℤ_[p] i).invariants = ⊥ := by
  rw [eq_bot_iff]
  intro a ha
  rw [Submodule.mem_bot]
  by_cases hp2 : p = 2
  · subst hp2
    obtain ⟨σ₀, hσ₀⟩ := TauCeti.surjective_localCyclotomicCharacter_rat 2 unitFivePadicTwo
    obtain ⟨hne, _⟩ := valuation_zpow_mul_two_pow_sub_one le_rfl unitFivePadicTwo_sub_one hi 0
    rw [pow_zero, mul_one] at hne
    have hfix := ha σ₀
    rw [Representation.tateLine_apply, TauCeti.coe_cyclotomicCharacterPow_apply, hσ₀,
      Algebra.algebraMap_self, RingHom.id_apply] at hfix
    have hmul : (((unitFivePadicTwo ^ i : ℤ_[2]ˣ) : ℤ_[2]) - 1) * a = 0 := by
      rw [sub_mul, one_mul, hfix, sub_self]
    exact (mul_eq_zero.mp hmul).resolve_left hne
  · let u : ℤ_[p]ˣ :=
      (TauCeti.unitsPrincipalMk (p := p) (f := 1) one_ne_zero
        (v := 1 + (p : ℤ_[p])) ⟨1, by ring⟩).1
    have hu_coe : (u : ℤ_[p]) = 1 + (p : ℤ_[p]) :=
      TauCeti.coe_unitsPrincipalMk (p := p) (f := 1) one_ne_zero
        (v := 1 + (p : ℤ_[p])) ⟨1, by ring⟩
    have hu_sub : (u : ℤ_[p]) - 1 = (p : ℤ_[p]) ^ 1 * ((1 : ℤ_[p]ˣ) : ℤ_[p]) := by
      rw [hu_coe, Units.val_one, pow_one, mul_one, add_sub_cancel_left]
    obtain ⟨σ₀, hσ₀⟩ := TauCeti.surjective_localCyclotomicCharacter_rat p u
    obtain ⟨hne, _⟩ := valuation_zpow_mul_prime_pow_sub_one_odd hp2 le_rfl hu_sub hi 0
    rw [pow_zero, mul_one] at hne
    have hfix := ha σ₀
    rw [Representation.tateLine_apply, TauCeti.coe_cyclotomicCharacterPow_apply, hσ₀,
      Algebra.algebraMap_self, RingHom.id_apply] at hfix
    have hmul : (((u ^ i : ℤ_[p]ˣ) : ℤ_[p]) - 1) * a = 0 := by
      rw [sub_mul, one_mul, hfix, sub_self]
    exact (mul_eq_zero.mp hmul).resolve_left hne

end AbsoluteGaloisPullbackAndTateTwist

section ZpHochschildSerreFiltration

variable {k K L : Type u} [CommRing k] [Field K] [Field L] [Algebra K L]
variable (p : ℕ) [Fact p.Prime] [Iwasawa.IsZpExtension p K L]

/-- Multi-step Hochschild–Serre inflation morphism from level $m$ to level $n$ ($m \le n$) in
degree $q$ along the canonical open subgroup chain `zpLevelSubgroup p K L` of a
$\mathbb{Z}_p$-extension $L / K$. -/
noncomputable def zpTowerChainInflation (A : Rep.{u} k Gal(L/K)) {m n : ℕ} (hmn : m ≤ n)
    (q : ℕ) :
    groupCohomology (A.quotientToInvariants (zpLevelSubgroup p K L m)) q ⟶
      groupCohomology (A.quotientToInvariants (zpLevelSubgroup p K L n)) q :=
  chainInflation A (antitone_zpLevelSubgroup p K L) hmn q

/-- Conditional degree-`2` injectivity and subquotient restriction exactness for
`zpTowerChainInflation` along $m \le n$ when $H^1(\Gamma_m / \Gamma_n, A^{\Gamma_n}) = 0$. -/
theorem zpTowerChainInflation_two_injective_and_exact (A : Rep.{u} k Gal(L/K)) {m n : ℕ}
    (hmn : m ≤ n)
    (h1 : IsZero (groupCohomology
      ((Rep.res (zpLevelSubgroup p K L m).subtype A).quotientToInvariants
        ((zpLevelSubgroup p K L n).subgroupOf (zpLevelSubgroup p K L m))) 1)) :
    Injective (zpTowerChainInflation p A hmn 2).hom ∧
      LinearMap.range (zpTowerChainInflation p A hmn 2).hom =
        LinearMap.ker
          (towerSubquotientRes A (zpLevelSubgroup p K L n) (zpLevelSubgroup p K L m) 2).hom :=
  chainInflation_two_injective_and_exact A (antitone_zpLevelSubgroup p K L) hmn h1

/-- Exact $p^{n - m}$-norm kernel characterization for `zpTowerChainInflation` in degree `2` along
any $\mathbb{Z}_p$-extension $L / K$. -/
theorem mem_ker_zpTowerChainInflation_two_iff (A : Rep.{u} k Gal(L/K)) {m n : ℕ} (hmn : m ≤ n)
    [Fintype (Gal(L/K) ⧸ zpLevelSubgroup p K L m)]
    [Fintype (Gal(L/K) ⧸ zpLevelSubgroup p K L n)]
    (g_m : Gal(L/K) ⧸ zpLevelSubgroup p K L m)
    (hg_m : ∀ x : Gal(L/K) ⧸ zpLevelSubgroup p K L m, x ∈ Subgroup.zpowers g_m)
    (g_n : Gal(L/K) ⧸ zpLevelSubgroup p K L n)
    (hg_n : ∀ x : Gal(L/K) ⧸ zpLevelSubgroup p K L n, x ∈ Subgroup.zpowers g_n)
    (hgen : quotientFactorHom (antitone_zpLevelSubgroup p K L hmn) g_n = g_m)
    (a : A.ρ.invariants) :
    cyclicQuotientH2Equiv A (zpLevelSubgroup p K L m) g_m hg_m (Submodule.Quotient.mk a) ∈
        LinearMap.ker (zpTowerChainInflation p A hmn 2).hom ↔
      (p ^ (n - m)) • a.1 ∈ quotientNormSubmodule A (zpLevelSubgroup p K L n) :=
  mem_ker_chainInflation_two_prime_pow_iff A (antitone_zpLevelSubgroup p K L) hmn
    g_m hg_m g_n hg_n hgen
    (natCard_quotient_zpLevelSubgroup p K L m)
    (natCard_quotient_zpLevelSubgroup p K L n) a

/-- Canonical $k$-linear isomorphism between the level-$n$ Tate norm coinvariants
$A^{\mathrm{Gal}(L/K)} / N_{\mathrm{Gal}(L/K)/\Gamma_n}(A^{\Gamma_n})$ and
$\ker(\mathrm{res} : H^2(\mathrm{Gal}(L/K), A) \to H^2(\Gamma_n, A))$ when
$H^1(\Gamma_n, A) = 0$. -/
noncomputable def zpTowerKerResH2Equiv (A : Rep.{u} k Gal(L/K)) (n : ℕ)
    [Fintype (Gal(L/K) ⧸ zpLevelSubgroup p K L n)]
    (g_n : Gal(L/K) ⧸ zpLevelSubgroup p K L n)
    (hg_n : ∀ x : Gal(L/K) ⧸ zpLevelSubgroup p K L n, x ∈ Subgroup.zpowers g_n)
    (h1 : IsZero (groupCohomology (Rep.res (zpLevelSubgroup p K L n).subtype A) 1)) :
    (A.ρ.invariants ⧸ (quotientNormSubmodule A (zpLevelSubgroup p K L n)).submoduleOf
      A.ρ.invariants) ≃ₗ[k]
      LinearMap.ker
        (groupCohomology.map (zpLevelSubgroup p K L n).subtype
          (𝟙 (Rep.res (zpLevelSubgroup p K L n).subtype A)) 2).hom :=
  cyclicQuotientKerResH2Equiv A (zpLevelSubgroup p K L n) g_n hg_n h1

/-- Exact cardinality equality induced by `zpTowerKerResH2Equiv`. -/
theorem natCard_ker_res_h2_zpTower (A : Rep.{u} k Gal(L/K)) (n : ℕ)
    [Fintype (Gal(L/K) ⧸ zpLevelSubgroup p K L n)]
    (h1 : IsZero (groupCohomology (Rep.res (zpLevelSubgroup p K L n).subtype A) 1)) :
    Nat.card (LinearMap.ker
        (groupCohomology.map (zpLevelSubgroup p K L n).subtype
          (𝟙 (Rep.res (zpLevelSubgroup p K L n).subtype A)) 2).hom) =
      Nat.card (A.ρ.invariants ⧸
        (quotientNormSubmodule A (zpLevelSubgroup p K L n)).submoduleOf A.ρ.invariants) := by
  have hcyc : IsCyclic (Gal(L/K) ⧸ zpLevelSubgroup p K L n) :=
    isCyclic_quotient_zpLevelSubgroup p K L n
  obtain ⟨g_n, hg_n⟩ := IsCyclic.exists_generator (α := Gal(L/K) ⧸ zpLevelSubgroup p K L n)
  have hg_n' : ∀ x, x ∈ Subgroup.zpowers g_n := fun x ↦ Subgroup.mem_zpowers_iff.2 (hg_n x)
  exact (Nat.card_congr (zpTowerKerResH2Equiv p A n g_n hg_n' h1).toEquiv).symm

/-- Explicit two-sided cardinality bounds on `Nat.card (groupCohomology A 2)` at level $n$ of a
$\mathbb{Z}_p$-extension $L / K$ when $H^1(\Gamma_n, A) = 0$, paired with the Hilbert-90 Herbrand
quotient identity when $H^1(\mathrm{Gal}(L/K), A) = 0$. -/
theorem zpTower_natCard_h2_two_sided_bounds (A : Rep.{u} k Gal(L/K)) (n : ℕ)
    [Fintype (Gal(L/K) ⧸ zpLevelSubgroup p K L n)]
    (h1 : IsZero (groupCohomology (Rep.res (zpLevelSubgroup p K L n).subtype A) 1))
    [Finite (A.ρ.invariants ⧸
      (quotientNormSubmodule A (zpLevelSubgroup p K L n)).submoduleOf A.ρ.invariants)]
    [Finite (groupCohomology (Rep.res (zpLevelSubgroup p K L n).subtype A) 2)] :
    Finite (groupCohomology A 2) ∧
      Nat.card (A.ρ.invariants ⧸
        (quotientNormSubmodule A (zpLevelSubgroup p K L n)).submoduleOf A.ρ.invariants) ≤
        Nat.card (groupCohomology A 2) ∧
      Nat.card (groupCohomology A 2) ≤
        Nat.card (A.ρ.invariants ⧸
          (quotientNormSubmodule A (zpLevelSubgroup p K L n)).submoduleOf A.ρ.invariants) *
          Nat.card (groupCohomology (Rep.res (zpLevelSubgroup p K L n).subtype A) 2) ∧
      (IsZero (groupCohomology A 1) →
        TauCeti.TateCohomology.herbrandQuotient
          (A.quotientToInvariants (zpLevelSubgroup p K L n)) =
          Nat.card (A.ρ.invariants ⧸
            (quotientNormSubmodule A (zpLevelSubgroup p K L n)).submoduleOf A.ρ.invariants)) := by
  have hcyc : IsCyclic (Gal(L/K) ⧸ zpLevelSubgroup p K L n) :=
    isCyclic_quotient_zpLevelSubgroup p K L n
  obtain ⟨hfin2, hlo, hhi⟩ := natCard_h2_two_sided_bounds A (zpLevelSubgroup p K L n) h1
  exact ⟨hfin2, hlo, hhi, fun hG1 ↦
    herbrandQuotient_quotientToInvariants_eq_normCoinvariants_of_isZero_h1
      A (zpLevelSubgroup p K L n) hG1⟩

/-- **Herbrand injectivity criterion for $H^2$ restriction:** for any normal subgroup $S$ with
finite cyclic quotient $G / S$, finite $A^S$, and $H^1(S, A) = 0$, degree-$2$ restriction
$\mathrm{res} : H^2(G, A) \to H^2(S, A)$ is injective if and only if $H^1(G / S, A^S)$ is a
subsingleton. -/
theorem zpTower_res_h2_injective_iff_subsingleton_h1 {G : Type u} [Group G] (A : Rep.{u} k G)
    (S : Subgroup G) [S.Normal] [Finite (G ⧸ S)] [IsCyclic (G ⧸ S)]
    [Finite (A.quotientToInvariants S)]
    (h1 : IsZero (groupCohomology (Rep.res S.subtype A) 1)) :
    Injective (groupCohomology.map S.subtype (𝟙 (Rep.res S.subtype A)) 2).hom ↔
      Subsingleton (groupCohomology (A.quotientToInvariants S) 1) := by
  have hft : Fintype (G ⧸ S) := Fintype.ofFinite (G ⧸ S)
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := G ⧸ S)
  have hg' : ∀ x : G ⧸ S, x ∈ Subgroup.zpowers g := fun x ↦ Subgroup.mem_zpowers_iff.2 (hg x)
  let eKer := cyclicQuotientKerResH2Equiv A S g hg' h1
  have hfin_ker_norm : Finite (LinearMap.ker (A.quotientToInvariants S).ρ.norm) := Subtype.finite
  have hfin_q1 : Finite (LinearMap.ker (A.quotientToInvariants S).ρ.norm ⧸
      (LinearMap.range ((A.quotientToInvariants S).ρ g - LinearMap.id)).submoduleOf
        (LinearMap.ker (A.quotientToInvariants S).ρ.norm)) :=
    Finite.of_surjective _ (Submodule.Quotient.mk_surjective _)
  have hfin_h1 : Finite (groupCohomology (A.quotientToInvariants S) 1) :=
    Finite.of_equiv _ (cyclicQuotientH1Equiv A S g hg').toEquiv
  have hcard_eq :
      Nat.card (LinearMap.ker (groupCohomology.map S.subtype (𝟙 (Rep.res S.subtype A)) 2).hom) =
        Nat.card (groupCohomology (A.quotientToInvariants S) 1) := by
    rw [← Nat.card_congr eKer.toEquiv, ← natCard_h2_quotient_eq_normCoinvariants A S,
      natCard_h2_quotient_eq_h1_quotient_of_finite A S]
  rw [← LinearMap.ker_eq_bot, ← Submodule.subsingleton_iff_eq_bot]
  constructor
  · intro hsub
    have hc1 : Nat.card (groupCohomology (A.quotientToInvariants S) 1) = 1 := by
      rw [← hcard_eq]
      exact Nat.card_unique
    exact (Nat.card_eq_one_iff_unique.mp hc1).1
  · intro hsub
    have hc1 : Nat.card
        (LinearMap.ker (groupCohomology.map S.subtype (𝟙 (Rep.res S.subtype A)) 2).hom) = 1 := by
      rw [hcard_eq]
      exact Nat.card_unique
    exact (Nat.card_eq_one_iff_unique.mp hc1).1

end ZpHochschildSerreFiltration

section AbsoluteTateTwistAndTameDescent

/-- Degree-`2` Hochschild–Serre Tate-norm coinvariant isomorphism for the $i$-th Tate twist
`tateTwistRep p i ρ` along an intermediate $\mathbb{Z}_p$-extension $M / K$ inside
`AlgebraicClosure K`. -/
noncomputable def absZpTateTwistKerResH2Equiv (p : ℕ) [Fact p.Prime] {K A V : Type u}
    [Field K] [CommRing A] [Algebra ℤ_[p] A] [AddCommGroup V] [Module A V]
    (M : IntermediateField K (AlgebraicClosure K)) [Iwasawa.IsZpExtension p K M]
    (i : ℤ) (ρ : Representation A (Field.absoluteGaloisGroup K) V) (n : ℕ)
    [Fintype (Field.absoluteGaloisGroup K ⧸ absZpLevelSubgroup p K M n)]
    (g_n : Field.absoluteGaloisGroup K ⧸ absZpLevelSubgroup p K M n)
    (hg_n : ∀ x : Field.absoluteGaloisGroup K ⧸ absZpLevelSubgroup p K M n,
      x ∈ Subgroup.zpowers g_n)
    (h1 : IsZero (groupCohomology
      (Rep.res (absZpLevelSubgroup p K M n).subtype (tateTwistRep p i ρ)) 1)) :
    ((tateTwistRep p i ρ).ρ.invariants ⧸
      (quotientNormSubmodule (tateTwistRep p i ρ) (absZpLevelSubgroup p K M n)).submoduleOf
        (tateTwistRep p i ρ).ρ.invariants) ≃ₗ[A]
      LinearMap.ker
        (groupCohomology.map (absZpLevelSubgroup p K M n).subtype
          (𝟙 (Rep.res (absZpLevelSubgroup p K M n).subtype (tateTwistRep p i ρ))) 2).hom :=
  cyclicQuotientKerResH2Equiv (tateTwistRep p i ρ) (absZpLevelSubgroup p K M n) g_n hg_n h1

/-- Exact cardinality equality induced by `absZpTateTwistKerResH2Equiv`. -/
theorem natCard_ker_res_h2_absZpTateTwist (p : ℕ) [Fact p.Prime] {K A V : Type u}
    [Field K] [CommRing A] [Algebra ℤ_[p] A] [AddCommGroup V] [Module A V]
    (M : IntermediateField K (AlgebraicClosure K)) [Iwasawa.IsZpExtension p K M]
    (i : ℤ) (ρ : Representation A (Field.absoluteGaloisGroup K) V) (n : ℕ)
    [Fintype (Field.absoluteGaloisGroup K ⧸ absZpLevelSubgroup p K M n)]
    (h1 : IsZero (groupCohomology
      (Rep.res (absZpLevelSubgroup p K M n).subtype (tateTwistRep p i ρ)) 1)) :
    Nat.card (LinearMap.ker
        (groupCohomology.map (absZpLevelSubgroup p K M n).subtype
          (𝟙 (Rep.res (absZpLevelSubgroup p K M n).subtype (tateTwistRep p i ρ))) 2).hom) =
      Nat.card ((tateTwistRep p i ρ).ρ.invariants ⧸
        (quotientNormSubmodule (tateTwistRep p i ρ) (absZpLevelSubgroup p K M n)).submoduleOf
          (tateTwistRep p i ρ).ρ.invariants) := by
  have hcyc := (natCard_quotient_absZpLevelSubgroup p K M n).1
  obtain ⟨g_n, hg_n⟩ := IsCyclic.exists_generator
    (α := Field.absoluteGaloisGroup K ⧸ absZpLevelSubgroup p K M n)
  have hg_n' : ∀ x, x ∈ Subgroup.zpowers g_n := fun x ↦ Subgroup.mem_zpowers_iff.2 (hg_n x)
  exact (Nat.card_congr (absZpTateTwistKerResH2Equiv p M i ρ n g_n hg_n' h1).toEquiv).symm

/-- Prime-to-$p$ (`ℓ ≠ p`) tame $H^1$ invariant descent along level $n$ of a small
$\mathbb{Z}_p$-extension $L_0 / K_0$: for `A : Rep (ZMod (ℓ ^ r)) Gal(L₀/K₀)`,
`H¹(Gal(L₀/K₀), A) ≃ₗ[ZMod (ℓ ^ r)] H¹(Γ_n, A)^{Gal(L₀/K₀)/Γ_n}`. -/
noncomputable def zpTowerTameRestrictionH1Equiv {K₀ L₀ : Type} [Field K₀] [Field L₀]
    [Algebra K₀ L₀] {p ℓ : ℕ} [hp : Fact p.Prime] (hℓ : ℓ.Prime) (hpℓ : p ≠ ℓ)
    [Iwasawa.IsZpExtension p K₀ L₀] (r n : ℕ)
    (A : Rep (ZMod (ℓ ^ r)) Gal(L₀/K₀))
    [Fintype (Gal(L₀/K₀) ⧸ zpLevelSubgroup p K₀ L₀ n)] :
    groupCohomology A 1 ≃ₗ[ZMod (ℓ ^ r)]
      (h1QuotientRep A (zpLevelSubgroup p K₀ L₀ n)).ρ.invariants := by
  have hcard : Fintype.card (Gal(L₀/K₀) ⧸ zpLevelSubgroup p K₀ L₀ n) = p ^ n := by
    rw [← Nat.card_eq_fintype_card]
    exact natCard_quotient_zpLevelSubgroup p K₀ L₀ n
  exact tameRestrictionH1EquivZModPrimePow hp.out hℓ hpℓ A (zpLevelSubgroup p K₀ L₀ n) hcard

/-- Exact cardinality equality induced by `zpTowerTameRestrictionH1Equiv`. -/
theorem natCard_h1_zpTower_tame {K₀ L₀ : Type} [Field K₀] [Field L₀] [Algebra K₀ L₀]
    {p ℓ : ℕ} [Fact p.Prime] (hℓ : ℓ.Prime) (hpℓ : p ≠ ℓ) [Iwasawa.IsZpExtension p K₀ L₀]
    (r n : ℕ) (A : Rep (ZMod (ℓ ^ r)) Gal(L₀/K₀))
    [Finite (Gal(L₀/K₀) ⧸ zpLevelSubgroup p K₀ L₀ n)] :
    Nat.card (groupCohomology A 1) =
      Nat.card (h1QuotientRep A (zpLevelSubgroup p K₀ L₀ n)).ρ.invariants := by
  have hft : Fintype (Gal(L₀/K₀) ⧸ zpLevelSubgroup p K₀ L₀ n) := Fintype.ofFinite _
  exact Nat.card_congr (zpTowerTameRestrictionH1Equiv hℓ hpℓ r n A).toEquiv

end AbsoluteTateTwistAndTameDescent

end GaloisZpTowerDescent

/-! ### 2. Character-Twist Module Transport and Twisted Cyclotomic Divisors -/

section CharacterTwistModuleTransport

section TwistedSeriesAndTorsionDefs

/-- The level-$n$ Tate-twisted cyclotomic power series
$\theta_{p, n, u, i}(X) = (u^i)^{p^n} (1 + X)^{p^n} - 1 \in \mathcal{O}\llbracket X \rrbracket$. -/
noncomputable def tateOmegaSeries (p : ℕ) {O : Type*} [CommRing O] (u : Oˣ) (i : ℤ) (n : ℕ) :
    O⟦X⟧ :=
  twistedOmegaSeries p n (((u ^ i : Oˣ) : O) ^ (p ^ n))

/-- Definitional expansion of `tateOmegaSeries`. -/
theorem tateOmegaSeries_def (p : ℕ) {O : Type*} [CommRing O] (u : Oˣ) (i : ℤ) (n : ℕ) :
    tateOmegaSeries p u i n = twistedOmegaSeries p n (((u ^ i : Oˣ) : O) ^ (p ^ n)) :=
  rfl

/-- The Tate-twisted relative norm transition power series
$\tilde{\nu}_{p, m, n, u, i}(X) \in \mathcal{O}\llbracket X \rrbracket$ from level $m$ to $n$. -/
noncomputable def tateNuSeries (p : ℕ) {O : Type*} [CommRing O] (u : Oˣ) (i : ℤ) (m n : ℕ) :
    O⟦X⟧ :=
  twistedNuSeries p m n ((u ^ i : Oˣ) : O)

/-- Definitional expansion of `tateNuSeries`. -/
theorem tateNuSeries_def (p : ℕ) {O : Type*} [CommRing O] (u : Oˣ) (i : ℤ) (m n : ℕ) :
    tateNuSeries p u i m n = twistedNuSeries p m n ((u ^ i : Oˣ) : O) :=
  rfl

/-- At the central untwisted index $i = 0$, `tateOmegaSeries` recovers `Iwasawa.omegaSeries`. -/
@[scoped simp]
theorem tateOmegaSeries_zero_twist (p : ℕ) {O : Type*} [CommRing O] (u : Oˣ) (n : ℕ) :
    tateOmegaSeries p u 0 n = Iwasawa.omegaSeries p O n := by
  rw [tateOmegaSeries_def, zpow_zero, Units.val_one, one_pow, twistedOmegaSeries_one]

/-- At the central untwisted index $i = 0$, `tateNuSeries` recovers `Iwasawa.nuSeries`. -/
@[scoped simp]
theorem tateNuSeries_zero_twist (p : ℕ) {O : Type*} [CommRing O] (u : Oˣ) (m n : ℕ) :
    tateNuSeries p u 0 m n = Iwasawa.nuSeries p O m n := by
  rw [tateNuSeries_def, zpow_zero, Units.val_one, twistedNuSeries_one]

/-- Exact transition factorization
`tateNuSeries p u i m n * tateOmegaSeries p u i m = tateOmegaSeries p u i n` for $m \le n$. -/
theorem tateNuSeries_mul_tateOmegaSeries (p : ℕ) [Fact p.Prime] {O : Type*} [CommRing O]
    (u : Oˣ) (i : ℤ) {m n : ℕ} (hmn : m ≤ n) :
    tateNuSeries p u i m n * tateOmegaSeries p u i m = tateOmegaSeries p u i n := by
  rw [tateNuSeries_def, tateOmegaSeries_def, tateOmegaSeries_def]
  exact twistedNuSeries_mul_twistedOmegaSeries p hmn ((u ^ i : Oˣ) : O)

/-- Level-$n$ twisted cyclotomic torsion submodule $N[\theta_{p, n, u, i}]$ of an
$\mathcal{O}\llbracket X \rrbracket$-module $N$. -/
noncomputable def tateOmegaTorsion (p : ℕ) {O : Type*} [CommRing O] (u : Oˣ) (i : ℤ)
    (N : Type*) [AddCommGroup N] [Module O⟦X⟧ N] (n : ℕ) : Submodule O⟦X⟧ N :=
  Submodule.torsionBy O⟦X⟧ N (tateOmegaSeries p u i n)

/-- Definitional expansion of `tateOmegaTorsion`. -/
theorem tateOmegaTorsion_def (p : ℕ) {O : Type*} [CommRing O] (u : Oˣ) (i : ℤ)
    (N : Type*) [AddCommGroup N] [Module O⟦X⟧ N] (n : ℕ) :
    tateOmegaTorsion p u i N n = Submodule.torsionBy O⟦X⟧ N (tateOmegaSeries p u i n) :=
  rfl

/-- Membership in `tateOmegaTorsion p u i N n` means annihilation by `tateOmegaSeries p u i n`. -/
@[scoped simp]
theorem mem_tateOmegaTorsion_iff {p : ℕ} {O : Type*} [CommRing O] {u : Oˣ} {i : ℤ}
    {N : Type*} [AddCommGroup N] [Module O⟦X⟧ N] {n : ℕ} {x : N} :
    x ∈ tateOmegaTorsion p u i N n ↔ tateOmegaSeries p u i n • x = 0 :=
  Submodule.mem_torsionBy_iff _ _

/-- At $i = 0$, `tateOmegaTorsion` coincides with `omegaTorsion`. -/
@[scoped simp]
theorem tateOmegaTorsion_zero_twist (p : ℕ) {O : Type*} [CommRing O] (u : Oˣ)
    (N : Type*) [AddCommGroup N] [Module O⟦X⟧ N] (n : ℕ) :
    tateOmegaTorsion p u 0 N n = omegaTorsion p O N n := by
  rw [tateOmegaTorsion_def, tateOmegaSeries_zero_twist, omegaTorsion_def]

/-- Tower supremum $\bigsqcup_{n \in \mathbb{N}} N[\theta_{p, n, u, i}]$ of twisted cyclotomic
torsion submodules. -/
noncomputable def tateOmegaTorsionSup (p : ℕ) {O : Type*} [CommRing O] (u : Oˣ) (i : ℤ)
    (N : Type*) [AddCommGroup N] [Module O⟦X⟧ N] : Submodule O⟦X⟧ N :=
  ⨆ n : ℕ, tateOmegaTorsion p u i N n

/-- Definitional expansion of `tateOmegaTorsionSup`. -/
theorem tateOmegaTorsionSup_def (p : ℕ) {O : Type*} [CommRing O] (u : Oˣ) (i : ℤ)
    (N : Type*) [AddCommGroup N] [Module O⟦X⟧ N] :
    tateOmegaTorsionSup p u i N = ⨆ n : ℕ, tateOmegaTorsion p u i N n :=
  rfl

/-- An $\mathcal{O}\llbracket X \rrbracket$-module $N$ *avoids $(u, i)$-twisted cyclotomic
height-one support* at $p$ if `tateOmegaSeries p u i n ∉ 𝔭.asIdeal` for all $n \in \mathbb{N}$
and all primes $\mathfrak{p} \in \mathrm{Supp}_{\mathcal{O}\llbracket X \rrbracket}(N)$ of height
at most $1$. -/
def AvoidsTwistedSupport (p : ℕ) {O : Type*} [CommRing O] (u : Oˣ) (i : ℤ)
    (N : Type*) [AddCommGroup N] [Module O⟦X⟧ N] : Prop :=
  ∀ (n : ℕ), ∀ 𝔭 ∈ Module.support O⟦X⟧ N,
    𝔭.asIdeal.height ≤ 1 → tateOmegaSeries p u i n ∉ 𝔭.asIdeal

/-- Definitional expansion of `AvoidsTwistedSupport`. -/
theorem avoidsTwistedSupport_iff (p : ℕ) {O : Type*} [CommRing O] (u : Oˣ) (i : ℤ)
    (N : Type*) [AddCommGroup N] [Module O⟦X⟧ N] :
    AvoidsTwistedSupport p u i N ↔
      ∀ (n : ℕ), ∀ 𝔭 ∈ Module.support O⟦X⟧ N,
        𝔭.asIdeal.height ≤ 1 → tateOmegaSeries p u i n ∉ 𝔭.asIdeal :=
  Iff.rfl

/-- At $i = 0$, `AvoidsTwistedSupport` coincides with `AvoidsCyclotomicSupport`. -/
@[scoped simp]
theorem avoidsTwistedSupport_zero_twist (p : ℕ) {O : Type*} [CommRing O] (u : Oˣ)
    (N : Type*) [AddCommGroup N] [Module O⟦X⟧ N] :
    AvoidsTwistedSupport p u 0 N ↔ AvoidsCyclotomicSupport p O N := by
  rw [avoidsTwistedSupport_iff, avoidsCyclotomicSupport_iff]
  simp_rw [tateOmegaSeries_zero_twist]

end TwistedSeriesAndTorsionDefs

section TwistSeriesBridge

/-- Polynomial bridge `twistPoly u i (omegaPoly p R n) = twistedOmegaPoly p n ((u ^ i) ^ p ^ n)`. -/
theorem twistPoly_omegaPoly_eq_twistedOmegaPoly (p : ℕ) {R : Type*} [CommRing R] (u : Rˣ)
    (i : ℤ) (n : ℕ) :
    twistPoly u i (Iwasawa.omegaPoly p R n) =
      twistedOmegaPoly p n (((u ^ i : Rˣ) : R) ^ (p ^ n)) := by
  rw [twistPoly_def, twistPolyParam_def, twistedOmegaPoly_pow_eq_comp_omegaPoly]

/-- Polynomial bridge `twistPoly u i (nuPoly p R m n) = twistedNuPoly p m n (u ^ i)`. -/
theorem twistPoly_nuPoly_eq_twistedNuPoly (p : ℕ) {R : Type*} [CommRing R] (u : Rˣ)
    (i : ℤ) (m n : ℕ) :
    twistPoly u i (Iwasawa.nuPoly p R m n) = twistedNuPoly p m n ((u ^ i : Rˣ) : R) := by
  rw [twistPoly_def, twistPolyParam_def, twistedNuPoly_eq_comp_nuPoly]

/-- **Power-series character-twist bridge for $\omega_{p, n}$:** over an $I$-adically complete
commutative ring $\mathcal{O}$ with $(u : \mathcal{O}) - 1 \in I$, `twistSeriesEquiv hu i` maps
`Iwasawa.omegaSeries p O n` to `tateOmegaSeries p u i n`. -/
theorem twistSeriesEquiv_omegaSeries_eq_tateOmegaSeries (p : ℕ) {O : Type*} [CommRing O]
    {I : Ideal O} [IsAdicComplete I O] {u : Oˣ} (hu : (u : O) - 1 ∈ I) (i : ℤ) (n : ℕ) :
    twistSeriesEquiv hu i (Iwasawa.omegaSeries p O n) = tateOmegaSeries p u i n := by
  rw [← Iwasawa.coe_omegaPoly, twistSeriesEquiv_coe_poly,
    twistPoly_omegaPoly_eq_twistedOmegaPoly, tateOmegaSeries_def, twistedOmegaSeries_def]

/-- **Power-series character-twist bridge for $\nu_{p, m, n}$:** `twistSeriesEquiv hu i` maps
`Iwasawa.nuSeries p O m n` to `tateNuSeries p u i m n`. -/
theorem twistSeriesEquiv_nuSeries_eq_tateNuSeries (p : ℕ) {O : Type*} [CommRing O]
    {I : Ideal O} [IsAdicComplete I O] {u : Oˣ} (hu : (u : O) - 1 ∈ I) (i : ℤ) (m n : ℕ) :
    twistSeriesEquiv hu i (Iwasawa.nuSeries p O m n) = tateNuSeries p u i m n := by
  rw [← Iwasawa.coe_nuPoly, twistSeriesEquiv_coe_poly,
    twistPoly_nuPoly_eq_twistedNuPoly, tateNuSeries_def, twistedNuSeries_def]

/-- Specialization of `twistSeriesEquiv_omegaSeries_eq_tateOmegaSeries` to `padicTwistSeriesEquiv`
over `ℤ_[p]⟦X⟧`. -/
theorem padicTwistSeriesEquiv_omegaSeries_eq_tateOmegaSeries {p : ℕ} [Fact p.Prime] {u : ℤ_[p]ˣ}
    (hu : u ∈ TauCeti.unitsPrincipal p 1) (i : ℤ) (n : ℕ) :
    padicTwistSeriesEquiv hu i (Iwasawa.omegaSeries p ℤ_[p] n) = tateOmegaSeries p u i n := by
  rw [padicTwistSeriesEquiv_def]
  exact twistSeriesEquiv_omegaSeries_eq_tateOmegaSeries p
    (sub_one_mem_maximalIdeal_of_mem_unitsPrincipal hu) i n

end TwistSeriesBridge

section TwistedModuleCarrier

/-- The $i$-th character-twisted $\mathcal{O}\llbracket X \rrbracket$-module
$M^{\langle u, i \rangle}$ obtained from an $\mathcal{O}\llbracket X \rrbracket$-module $M$ by
pulling back scalar multiplication along `twistSeriesEquiv hu i : O⟦X⟧ ≃+* O⟦X⟧`. -/
@[ext]
structure TwistedIwasawaModule {O : Type*} [CommRing O] (I : Ideal O) [IsAdicComplete I O]
    (u : Oˣ) (hu : (u : O) - 1 ∈ I) (i : ℤ) (M : Type*) where
  /-- Construct an element of the character-twisted module from `M`. -/
  ofUntwisted ::
  /-- Underlying vector in the untwisted carrier `M`. -/
  untwisted : M

section TwistedInstances

variable {O : Type*} [CommRing O] {I : Ideal O} [IsAdicComplete I O] {u : Oˣ}
  {hu : (u : O) - 1 ∈ I} {i : ℤ} {M : Type*}

@[scoped simp]
theorem untwisted_ofUntwisted (m : M) :
    (TwistedIwasawaModule.ofUntwisted m : TwistedIwasawaModule I u hu i M).untwisted = m :=
  rfl

@[scoped simp]
theorem ofUntwisted_untwisted (x : TwistedIwasawaModule I u hu i M) :
    TwistedIwasawaModule.ofUntwisted x.untwisted = x :=
  rfl

instance [AddCommGroup M] : AddCommGroup (TwistedIwasawaModule I u hu i M) where
  zero := ⟨0⟩
  add x y := ⟨x.untwisted + y.untwisted⟩
  neg x := ⟨-x.untwisted⟩
  sub x y := ⟨x.untwisted - y.untwisted⟩
  nsmul n x := ⟨n • x.untwisted⟩
  zsmul z x := ⟨z • x.untwisted⟩
  add_assoc _ _ _ := TwistedIwasawaModule.ext (add_assoc _ _ _)
  zero_add _ := TwistedIwasawaModule.ext (zero_add _)
  add_zero _ := TwistedIwasawaModule.ext (add_zero _)
  nsmul_zero _ := TwistedIwasawaModule.ext (zero_smul ℕ _)
  nsmul_succ n x := TwistedIwasawaModule.ext (succ_nsmul x.untwisted n)
  zsmul_zero' _ := TwistedIwasawaModule.ext (zero_smul ℤ _)
  zsmul_succ' n x := TwistedIwasawaModule.ext (SubNegMonoid.zsmul_succ' n x.untwisted)
  zsmul_neg' n x := TwistedIwasawaModule.ext (SubNegMonoid.zsmul_neg' n x.untwisted)
  sub_eq_add_neg _ _ := TwistedIwasawaModule.ext (sub_eq_add_neg _ _)
  neg_add_cancel _ := TwistedIwasawaModule.ext (neg_add_cancel _)
  add_comm _ _ := TwistedIwasawaModule.ext (add_comm _ _)

@[scoped simp]
theorem untwisted_zero [AddCommGroup M] :
    (0 : TwistedIwasawaModule I u hu i M).untwisted = 0 :=
  rfl

@[scoped simp]
theorem untwisted_add [AddCommGroup M] (x y : TwistedIwasawaModule I u hu i M) :
    (x + y).untwisted = x.untwisted + y.untwisted :=
  rfl

@[scoped simp]
theorem untwisted_sub [AddCommGroup M] (x y : TwistedIwasawaModule I u hu i M) :
    (x - y).untwisted = x.untwisted - y.untwisted :=
  rfl

@[scoped simp]
theorem untwisted_neg [AddCommGroup M] (x : TwistedIwasawaModule I u hu i M) :
    (-x).untwisted = -x.untwisted :=
  rfl

noncomputable instance [AddCommGroup M] [Module O⟦X⟧ M] :
    Module O⟦X⟧ (TwistedIwasawaModule I u hu i M) where
  smul F x := ⟨twistSeriesEquiv hu i F • x.untwisted⟩
  one_smul x := TwistedIwasawaModule.ext (by
    change twistSeriesEquiv hu i 1 • x.untwisted = x.untwisted
    rw [map_one, one_smul])
  mul_smul F G x := TwistedIwasawaModule.ext (by
    change twistSeriesEquiv hu i (F * G) • x.untwisted =
      twistSeriesEquiv hu i F • (twistSeriesEquiv hu i G • x.untwisted)
    rw [map_mul, mul_smul])
  smul_zero F := TwistedIwasawaModule.ext (smul_zero (twistSeriesEquiv hu i F))
  smul_add F x y := TwistedIwasawaModule.ext (smul_add (twistSeriesEquiv hu i F) _ _)
  add_smul F G x := TwistedIwasawaModule.ext (by
    change twistSeriesEquiv hu i (F + G) • x.untwisted =
      twistSeriesEquiv hu i F • x.untwisted + twistSeriesEquiv hu i G • x.untwisted
    rw [map_add, add_smul])
  zero_smul x := TwistedIwasawaModule.ext (by
    change twistSeriesEquiv hu i 0 • x.untwisted = 0
    rw [map_zero, zero_smul])

@[scoped simp]
theorem untwisted_smul [AddCommGroup M] [Module O⟦X⟧ M] (F : O⟦X⟧)
    (x : TwistedIwasawaModule I u hu i M) :
    (F • x).untwisted = twistSeriesEquiv hu i F • x.untwisted :=
  rfl

noncomputable instance [AddCommGroup M] [Module O⟦X⟧ M] :
    Module O (TwistedIwasawaModule I u hu i M) :=
  Module.compHom (TwistedIwasawaModule I u hu i M) (algebraMap O O⟦X⟧)

instance [AddCommGroup M] [Module O⟦X⟧ M] :
    IsScalarTower O O⟦X⟧ (TwistedIwasawaModule I u hu i M) :=
  IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl

@[scoped simp]
theorem untwisted_base_smul [AddCommGroup M] [Module O⟦X⟧ M] [Module O M]
    [IsScalarTower O O⟦X⟧ M] (c : O) (x : TwistedIwasawaModule I u hu i M) :
    (c • x).untwisted = c • x.untwisted := by
  rw [← IsScalarTower.algebraMap_smul O⟦X⟧ c x, untwisted_smul, twistSeriesEquiv_apply,
    ← twistSeriesAlgEquiv_apply, (twistSeriesAlgEquiv hu i).commutes,
    IsScalarTower.algebraMap_smul]

/-- Underlying `O`-linear equivalence `TwistedIwasawaModule I u hu i M ≃ₗ[O] M`. -/
noncomputable def twistedCarrierLinearEquiv (u : Oˣ)
    (hu : (u : O) - 1 ∈ I) (i : ℤ) (M : Type*) [AddCommGroup M] [Module O⟦X⟧ M] [Module O M]
    [IsScalarTower O O⟦X⟧ M] :
    TwistedIwasawaModule I u hu i M ≃ₗ[O] M where
  toFun x := x.untwisted
  invFun m := ⟨m⟩
  map_add' _ _ := rfl
  map_smul' c x := untwisted_base_smul c x
  left_inv _ := rfl
  right_inv _ := rfl

instance [Finite M] : Finite (TwistedIwasawaModule I u hu i M) :=
  Finite.of_equiv M
    { toFun := TwistedIwasawaModule.ofUntwisted
      invFun := TwistedIwasawaModule.untwisted
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

instance [Subsingleton M] : Subsingleton (TwistedIwasawaModule I u hu i M) :=
  ⟨fun x y ↦ TwistedIwasawaModule.ext (Subsingleton.elim x.untwisted y.untwisted)⟩

/-- Order isomorphism between `O⟦X⟧`-submodules of `TwistedIwasawaModule I u hu i M` and
`O⟦X⟧`-submodules of `M`. -/
noncomputable def submoduleTwistedOrderIso (u : Oˣ)
    (hu : (u : O) - 1 ∈ I) (i : ℤ) (M : Type*) [AddCommGroup M] [Module O⟦X⟧ M] :
    Submodule O⟦X⟧ (TwistedIwasawaModule I u hu i M) ≃o Submodule O⟦X⟧ M where
  toFun S :=
    { carrier := { m : M | (⟨m⟩ : TwistedIwasawaModule I u hu i M) ∈ S }
      zero_mem' := S.zero_mem
      add_mem' := fun hx hy ↦ S.add_mem hx hy
      smul_mem' := fun F m hm ↦ by
        have hsm := S.smul_mem (twistSeriesEquiv hu (-i) F) hm
        change (⟨twistSeriesEquiv hu i (twistSeriesEquiv hu (-i) F) • m⟩ :
          TwistedIwasawaModule I u hu i M) ∈ S at hsm
        rwa [twistSeriesEquiv_neg_cancel] at hsm }
  invFun T :=
    { carrier := { x : TwistedIwasawaModule I u hu i M | x.untwisted ∈ T }
      zero_mem' := T.zero_mem
      add_mem' := fun hx hy ↦ T.add_mem hx hy
      smul_mem' := fun F x hx ↦ T.smul_mem (twistSeriesEquiv hu i F) hx }
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := ⟨fun h x hx ↦ h hx, fun h m hm ↦ h hm⟩

@[scoped simp]
theorem submoduleTwistedOrderIso_top [AddCommGroup M] [Module O⟦X⟧ M] :
    submoduleTwistedOrderIso (I := I) u hu i M ⊤ = ⊤ :=
  (submoduleTwistedOrderIso (I := I) u hu i M).map_top

instance [AddCommGroup M] [Module O⟦X⟧ M] [IsNoetherian O⟦X⟧ M] :
    IsNoetherian O⟦X⟧ (TwistedIwasawaModule I u hu i M) := by
  rw [isNoetherian_iff]
  have hwf : WellFounded ((· > ·) : Submodule O⟦X⟧ M → Submodule O⟦X⟧ M → Prop) :=
    isNoetherian_iff.mp inferInstance
  exact Subrelation.wf
    (fun {S₁ S₂} (h : S₂ < S₁) ↦ (submoduleTwistedOrderIso (I := I) u hu i M).lt_iff_lt.mpr h)
    (InvImage.wf (submoduleTwistedOrderIso (I := I) u hu i M) hwf)

instance [AddCommGroup M] [Module O⟦X⟧ M] [Module.Finite O⟦X⟧ M] :
    Module.Finite O⟦X⟧ (TwistedIwasawaModule I u hu i M) := by
  classical
  obtain ⟨s, hs⟩ := (inferInstance : Module.Finite O⟦X⟧ M)
  let wrap : M → TwistedIwasawaModule I u hu i M := TwistedIwasawaModule.ofUntwisted
  refine ⟨s.image wrap, ?_⟩
  apply (submoduleTwistedOrderIso (I := I) u hu i M).injective
  rw [submoduleTwistedOrderIso_top, eq_top_iff, ← hs, Submodule.span_le]
  intro m hm
  change wrap m ∈ Submodule.span O⟦X⟧ ((s.image wrap : Finset _) : Set _)
  exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem wrap hm))

end TwistedInstances

section TwistedBridges

variable {O : Type*} [CommRing O] {I : Ideal O} [IsAdicComplete I O] {u : Oˣ}
  (hu : (u : O) - 1 ∈ I) (i : ℤ)

/-- **Canonical $\mathcal{O}$-linear coinvariant bridge:** untwisted $\omega_{p, n}$-coinvariants
of `TwistedIwasawaModule I u hu i M` identify with `QuotSMulTop (tateOmegaSeries p u i n) M`. -/
noncomputable def twistedCoinvariantLinearEquiv (p : ℕ) (n : ℕ) (M : Type*) [AddCommGroup M]
    [Module O⟦X⟧ M] [Module O M] [IsScalarTower O O⟦X⟧ M] :
    QuotSMulTop (Iwasawa.omegaSeries p O n) (TwistedIwasawaModule I u hu i M) ≃ₗ[O]
      QuotSMulTop (tateOmegaSeries p u i n) M := by
  let e₀ := twistedCarrierLinearEquiv (I := I) u hu i M
  let S₁ : Submodule O (TwistedIwasawaModule I u hu i M) :=
    (Iwasawa.omegaSeries p O n •
      (⊤ : Submodule O⟦X⟧ (TwistedIwasawaModule I u hu i M))).restrictScalars O
  let S₂ : Submodule O M :=
    (tateOmegaSeries p u i n • (⊤ : Submodule O⟦X⟧ M)).restrictScalars O
  have hmap : Submodule.map (e₀ : TwistedIwasawaModule I u hu i M →ₗ[O] M) S₁ = S₂ := by
    ext m
    simp only [S₁, S₂, Submodule.mem_map, Submodule.restrictScalars_mem,
      Submodule.mem_smul_pointwise_iff_exists, Submodule.mem_top, true_and]
    constructor
    · rintro ⟨x, ⟨y, rfl⟩, rfl⟩
      refine ⟨y.untwisted, ?_⟩
      rw [← twistSeriesEquiv_omegaSeries_eq_tateOmegaSeries p hu i n]
      rfl
    · rintro ⟨y, rfl⟩
      refine ⟨Iwasawa.omegaSeries p O n • ⟨y⟩, ⟨⟨y⟩, rfl⟩, ?_⟩
      change twistSeriesEquiv hu i (Iwasawa.omegaSeries p O n) • y = _
      rw [twistSeriesEquiv_omegaSeries_eq_tateOmegaSeries p hu i n]
  exact (Submodule.Quotient.restrictScalarsEquiv O
      (Iwasawa.omegaSeries p O n •
        (⊤ : Submodule O⟦X⟧ (TwistedIwasawaModule I u hu i M)))).symm ≪≫ₗ
    Submodule.Quotient.equiv S₁ S₂ e₀ hmap ≪≫ₗ
    Submodule.Quotient.restrictScalarsEquiv O
      (tateOmegaSeries p u i n • (⊤ : Submodule O⟦X⟧ M))

/-- Exact coinvariant cardinality identity induced by `twistedCoinvariantLinearEquiv`. -/
theorem natCard_quotSMulTop_twistedIwasawaModule (p : ℕ) (n : ℕ) (M : Type*) [AddCommGroup M]
    [Module O⟦X⟧ M] [Module O M] [IsScalarTower O O⟦X⟧ M] :
    Nat.card (QuotSMulTop (Iwasawa.omegaSeries p O n) (TwistedIwasawaModule I u hu i M)) =
      Nat.card (QuotSMulTop (tateOmegaSeries p u i n) M) :=
  Nat.card_congr (twistedCoinvariantLinearEquiv hu i p n M).toEquiv

/-- **Canonical $\mathcal{O}$-linear torsion bridge:** untwisted $\omega_{p, n}$-torsion of
`TwistedIwasawaModule I u hu i N` identifies with `tateOmegaTorsion p u i N n`. -/
noncomputable def twistedTorsionLinearEquiv (p : ℕ) (n : ℕ) (N : Type*) [AddCommGroup N]
    [Module O⟦X⟧ N] [Module O N] [IsScalarTower O O⟦X⟧ N] :
    omegaTorsion p O (TwistedIwasawaModule I u hu i N) n ≃ₗ[O]
      (tateOmegaTorsion p u i N n).restrictScalars O where
  toFun x := ⟨x.1.untwisted, by
    have hx := mem_omegaTorsion_iff.mp x.2
    have hunt := congrArg TwistedIwasawaModule.untwisted hx
    rw [untwisted_smul, untwisted_zero,
      twistSeriesEquiv_omegaSeries_eq_tateOmegaSeries p hu i n] at hunt
    exact mem_tateOmegaTorsion_iff.mpr hunt⟩
  invFun y := ⟨⟨y.1⟩, by
    rw [mem_omegaTorsion_iff]
    apply TwistedIwasawaModule.ext
    rw [untwisted_smul, untwisted_zero,
      twistSeriesEquiv_omegaSeries_eq_tateOmegaSeries p hu i n]
    exact mem_tateOmegaTorsion_iff.mp y.2⟩
  map_add' _ _ := rfl
  map_smul' c x := Subtype.ext (untwisted_base_smul c x.1)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Exact torsion cardinality identity induced by `twistedTorsionLinearEquiv`. -/
theorem natCard_omegaTorsion_twistedIwasawaModule (p : ℕ) (n : ℕ) (N : Type*) [AddCommGroup N]
    [Module O⟦X⟧ N] [Module O N] [IsScalarTower O O⟦X⟧ N] :
    Nat.card (omegaTorsion p O (TwistedIwasawaModule I u hu i N) n) =
      Nat.card (tateOmegaTorsion p u i N n) :=
  Nat.card_congr (twistedTorsionLinearEquiv hu i p n N).toEquiv

/-- **$\Lambda$-linear principal-quotient twist isomorphism:**
`O⟦X⟧ ⧸ (twistSeriesEquiv hu (-i) G) ≃ₗ[O⟦X⟧] TwistedIwasawaModule I u hu i (O⟦X⟧ ⧸ (G))`. -/
noncomputable def twistedQuotientSpanLinearEquiv (G : O⟦X⟧) :
    (O⟦X⟧ ⧸ Ideal.span {twistSeriesEquiv hu (-i) G}) ≃ₗ[O⟦X⟧]
      TwistedIwasawaModule I u hu i (O⟦X⟧ ⧸ Ideal.span {G}) := by
  let eRing := quotientSpanTwistSeriesEquiv hu i (twistSeriesEquiv hu (-i) G)
  have hspan : Ideal.span {twistSeriesEquiv hu i (twistSeriesEquiv hu (-i) G)} =
      Ideal.span {G} := by
    rw [twistSeriesEquiv_neg_cancel]
  let eEq : (O⟦X⟧ ⧸ Ideal.span {twistSeriesEquiv hu i (twistSeriesEquiv hu (-i) G)}) ≃+*
      (O⟦X⟧ ⧸ Ideal.span {G}) :=
    Ideal.quotEquivOfEq hspan
  let φ := eRing.trans eEq
  exact
    { toFun := fun q ↦ ⟨φ q⟩
      invFun := fun x ↦ φ.symm x.untwisted
      map_add' := fun q₁ q₂ ↦ TwistedIwasawaModule.ext (map_add φ q₁ q₂)
      map_smul' := fun R q ↦ by
        refine Submodule.Quotient.induction_on _ q fun F ↦ TwistedIwasawaModule.ext ?_
        change φ (Ideal.Quotient.mk _ (R * F)) =
          Ideal.Quotient.mk (Ideal.span {G}) (twistSeriesEquiv hu i R) *
            φ (Ideal.Quotient.mk _ F)
        have hmk (H : O⟦X⟧) :
            φ (Ideal.Quotient.mk (Ideal.span {twistSeriesEquiv hu (-i) G}) H) =
              Ideal.Quotient.mk (Ideal.span {G}) (twistSeriesEquiv hu i H) := rfl
        rw [hmk, hmk, ← map_mul (Ideal.Quotient.mk (Ideal.span {G})), map_mul]
      left_inv := fun q ↦ φ.symm_apply_apply q
      right_inv := fun x ↦ TwistedIwasawaModule.ext (φ.apply_symm_apply x.untwisted) }

/-- Exact coinvariant cardinality transport across `twistedQuotientSpanLinearEquiv`. -/
theorem natCard_quotSMulTop_twistedQuotientSpan (p : ℕ) (n : ℕ) (G : O⟦X⟧) :
    Nat.card (QuotSMulTop (Iwasawa.omegaSeries p O n)
        (O⟦X⟧ ⧸ Ideal.span {twistSeriesEquiv hu (-i) G})) =
      Nat.card (QuotSMulTop (tateOmegaSeries p u i n) (O⟦X⟧ ⧸ Ideal.span {G})) := by
  set θ := Iwasawa.omegaSeries p O n
  let eL := twistedQuotientSpanLinearEquiv hu i G
  let f₁ := QuotSMulTop.map θ eL.toLinearMap
  let f₂ := QuotSMulTop.map θ eL.symm.toLinearMap
  have h12 : f₁.comp f₂ = LinearMap.id := by
    refine LinearMap.ext fun q ↦ Submodule.Quotient.induction_on _ q fun x ↦ ?_
    change Submodule.Quotient.mk (eL (eL.symm x)) = Submodule.Quotient.mk x
    rw [eL.apply_symm_apply]
  have h21 : f₂.comp f₁ = LinearMap.id := by
    refine LinearMap.ext fun q ↦ Submodule.Quotient.induction_on _ q fun x ↦ ?_
    change Submodule.Quotient.mk (eL.symm (eL x)) = Submodule.Quotient.mk x
    rw [eL.symm_apply_apply]
  let e : QuotSMulTop θ (O⟦X⟧ ⧸ Ideal.span {twistSeriesEquiv hu (-i) G}) ≃
      QuotSMulTop θ (TwistedIwasawaModule I u hu i (O⟦X⟧ ⧸ Ideal.span {G})) :=
    ⟨f₁, f₂, fun q ↦ LinearMap.congr_fun h21 q, fun q ↦ LinearMap.congr_fun h12 q⟩
  rw [Nat.card_congr e, natCard_quotSMulTop_twistedIwasawaModule]

/-- **Support-avoidance equivalence under character twisting:** `TwistedIwasawaModule I u hu i N`
satisfies `AvoidsCyclotomicSupport p O` if and only if `N` satisfies
`AvoidsTwistedSupport p u i N`. -/
theorem avoidsCyclotomicSupport_twistedIwasawaModule_iff (p : ℕ) (N : Type*) [AddCommGroup N]
    [Module O⟦X⟧ N] :
    AvoidsCyclotomicSupport p O (TwistedIwasawaModule I u hu i N) ↔
      AvoidsTwistedSupport p u i N := by
  have hsupp_fwd : ∀ 𝔭 : PrimeSpectrum O⟦X⟧,
      𝔭 ∈ Module.support O⟦X⟧ (TwistedIwasawaModule I u hu i N) ↔
        PrimeSpectrum.comap (twistSeriesEquiv hu (-i)).toRingHom 𝔭 ∈
          Module.support O⟦X⟧ N := by
    intro 𝔭
    rw [Module.mem_support_iff', Module.mem_support_iff']
    constructor
    · rintro ⟨x, hx⟩
      refine ⟨x.untwisted, fun s hs h0 ↦ ?_⟩
      have hr_not : twistSeriesEquiv hu (-i) s ∉ 𝔭.asIdeal := hs
      refine hx (twistSeriesEquiv hu (-i) s) hr_not (TwistedIwasawaModule.ext ?_)
      rw [untwisted_smul, untwisted_zero, twistSeriesEquiv_neg_cancel]
      exact h0
    · rintro ⟨y, hy⟩
      refine ⟨⟨y⟩, fun r hr h0 ↦ ?_⟩
      have hs_not : twistSeriesEquiv hu i r ∉
          (PrimeSpectrum.comap (twistSeriesEquiv hu (-i)).toRingHom 𝔭).asIdeal := by
        change twistSeriesEquiv hu (-i) (twistSeriesEquiv hu i r) ∉ 𝔭.asIdeal
        rwa [twistSeriesEquiv_neg_cancel_left]
      exact hy (twistSeriesEquiv hu i r) hs_not (congrArg TwistedIwasawaModule.untwisted h0)
  rw [avoidsCyclotomicSupport_iff, avoidsTwistedSupport_iff]
  constructor
  · intro havoid n 𝔮 h𝔮 hht hmem
    let 𝔭 : PrimeSpectrum O⟦X⟧ := PrimeSpectrum.comap (twistSeriesEquiv hu i).toRingHom 𝔮
    have hcomap_eq : PrimeSpectrum.comap (twistSeriesEquiv hu (-i)).toRingHom 𝔭 = 𝔮 := by
      ext f
      change twistSeriesEquiv hu i (twistSeriesEquiv hu (-i) f) ∈ 𝔮.asIdeal ↔ f ∈ 𝔮.asIdeal
      rw [twistSeriesEquiv_neg_cancel]
    have h𝔭_supp : 𝔭 ∈ Module.support O⟦X⟧ (TwistedIwasawaModule I u hu i N) := by
      rw [hsupp_fwd, hcomap_eq]
      exact h𝔮
    have h𝔭_ht : 𝔭.asIdeal.height ≤ 1 := by
      change (Ideal.comap (twistSeriesEquiv hu i) 𝔮.asIdeal).height ≤ 1
      rw [RingEquiv.height_comap]
      exact hht
    have homega_mem : Iwasawa.omegaSeries p O n ∈ 𝔭.asIdeal := by
      change twistSeriesEquiv hu i (Iwasawa.omegaSeries p O n) ∈ 𝔮.asIdeal
      rwa [twistSeriesEquiv_omegaSeries_eq_tateOmegaSeries p hu i n]
    exact havoid n 𝔭 h𝔭_supp h𝔭_ht homega_mem
  · intro havoid n 𝔭 h𝔭 hht homega_mem
    let 𝔮 : PrimeSpectrum O⟦X⟧ := PrimeSpectrum.comap (twistSeriesEquiv hu (-i)).toRingHom 𝔭
    have h𝔮_supp : 𝔮 ∈ Module.support O⟦X⟧ N := (hsupp_fwd 𝔭).mp h𝔭
    have h𝔮_ht : 𝔮.asIdeal.height ≤ 1 := by
      change (Ideal.comap (twistSeriesEquiv hu (-i)) 𝔭.asIdeal).height ≤ 1
      rw [RingEquiv.height_comap]
      exact hht
    have htate_mem : tateOmegaSeries p u i n ∈ 𝔮.asIdeal := by
      change twistSeriesEquiv hu (-i) (tateOmegaSeries p u i n) ∈ 𝔭.asIdeal
      rw [← twistSeriesEquiv_omegaSeries_eq_tateOmegaSeries p hu i n,
        twistSeriesEquiv_neg_cancel_left]
      exact homega_mem
    exact havoid n 𝔮 h𝔮_supp h𝔮_ht htate_mem

end TwistedBridges

end TwistedModuleCarrier

end CharacterTwistModuleTransport

/-! ### 3. Ground Twist-Module Realizations and Galois Sharpness Counterexamples -/

section GroundWitnessesAndGaloisSharpness

/-- Concrete `0`-axiom ground producer #1 for `TwistedIwasawaModule`: the canonical generator of
$\mathbb{Z}_3\llbracket X \rrbracket / (X - 3)$ twisted by $u = 4 \in \mathbb{Z}_3^\times$ at
$i = 1$. -/
noncomputable def padicThreeTwistedLinearGenerator :
    TwistedIwasawaModule (maximalIdeal ℤ_[3]) unitFourPadicThree
      (sub_one_mem_maximalIdeal_of_mem_unitsPrincipal unitFourPadicThree_mem_unitsPrincipal) 1
      (ℤ_[3]⟦X⟧ ⧸ Ideal.span
        {((Polynomial.X - Polynomial.C (3 : ℤ_[3]) : ℤ_[3][X]) : ℤ_[3]⟦X⟧)}) :=
  ⟨Ideal.Quotient.mk _ 1⟩

/-- `(unitFivePadicTwo : ℤ_[2]) - 1` lies in `maximalIdeal ℤ_[2]`. -/
theorem unitFivePadicTwo_sub_one_mem_maximalIdeal :
    (unitFivePadicTwo : ℤ_[2]) - 1 ∈ maximalIdeal ℤ_[2] := by
  rw [unitFivePadicTwo_sub_one, Units.val_one, PadicInt.maximalIdeal_eq_span_p]
  exact Ideal.mem_span_singleton.mpr ⟨2, by ring⟩

/-- Concrete `0`-axiom ground producer #2 for `TwistedIwasawaModule`: the canonical generator of
$\mathbb{Z}_2\llbracket X \rrbracket / (X^2 + 2X + 2)$ twisted by $u = 5 \in \mathbb{Z}_2^\times$
at $i = 1$. -/
noncomputable def padicTwoTwistedEisensteinGenerator :
    TwistedIwasawaModule (maximalIdeal ℤ_[2]) unitFivePadicTwo
      unitFivePadicTwo_sub_one_mem_maximalIdeal 1
      (ℤ_[2]⟦X⟧ ⧸ Ideal.span
        {((Polynomial.X ^ 2 + Polynomial.C (2 : ℤ_[2]) * Polynomial.X +
          Polynomial.C (2 : ℤ_[2]) : ℤ_[2][X]) : ℤ_[2]⟦X⟧)}) :=
  ⟨Ideal.Quotient.mk _ 1⟩

/-- **Ground non-vacuity verification for `TwistedIwasawaModule`:** both ground producers over
$\mathbb{Z}_3\llbracket X \rrbracket$ ($u = 4, i = 1$) and $\mathbb{Z}_2\llbracket X \rrbracket$
($u = 5, i = 1$) are nonzero in finitely generated Noetherian twisted Iwasawa modules, with
untwisted $\omega_{3, n}$-coinvariant cardinality $3^{n + 1}$ at every level $n \in \mathbb{N}$ on
the $3$-adic linear block. -/
theorem twistedIwasawaModule_ground_witnesses :
    let Y₃ := TwistedIwasawaModule (maximalIdeal ℤ_[3]) unitFourPadicThree
      (sub_one_mem_maximalIdeal_of_mem_unitsPrincipal unitFourPadicThree_mem_unitsPrincipal) 1
      (ℤ_[3]⟦X⟧ ⧸ Ideal.span
        {((Polynomial.X - Polynomial.C (3 : ℤ_[3]) : ℤ_[3][X]) : ℤ_[3]⟦X⟧)})
    let Y₂ := TwistedIwasawaModule (maximalIdeal ℤ_[2]) unitFivePadicTwo
      unitFivePadicTwo_sub_one_mem_maximalIdeal 1
      (ℤ_[2]⟦X⟧ ⧸ Ideal.span
        {((Polynomial.X ^ 2 + Polynomial.C (2 : ℤ_[2]) * Polynomial.X +
          Polynomial.C (2 : ℤ_[2]) : ℤ_[2][X]) : ℤ_[2]⟦X⟧)})
    padicThreeTwistedLinearGenerator ≠ 0 ∧
      Module.Finite ℤ_[3]⟦X⟧ Y₃ ∧
      (∀ n : ℕ, Nat.card (QuotSMulTop (Iwasawa.omegaSeries 3 ℤ_[3] n) Y₃) = 3 ^ (n + 1)) ∧
      padicTwoTwistedEisensteinGenerator ≠ 0 ∧
      Module.Finite ℤ_[2]⟦X⟧ Y₂ := by
  intro Y₃ Y₂
  obtain ⟨hnontriv₃, _, _, _, hlin₃⟩ := padicInt_three_linear_twisted_coinvariant
  have hne₃ : padicThreeTwistedLinearGenerator ≠ 0 := fun h0 ↦ by
    have hmk0 := congrArg TwistedIwasawaModule.untwisted h0
    exact not_subsingleton _ (Ideal.Quotient.subsingleton_iff.mpr
      (Ideal.eq_top_of_isUnit_mem _ (Ideal.Quotient.eq_zero_iff_mem.mp hmk0) isUnit_one))
  have hne₂ : padicTwoTwistedEisensteinGenerator ≠ 0 := fun h0 ↦ by
    set Q₂ : ℤ_[2][X] := Polynomial.X ^ 2 + Polynomial.C (2 : ℤ_[2]) * Polynomial.X +
      Polynomial.C (2 : ℤ_[2])
    have hmk0 : Ideal.Quotient.mk (Ideal.span {(Q₂ : ℤ_[2]⟦X⟧)}) 1 = 0 :=
      congrArg TwistedIwasawaModule.untwisted h0
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hmk0)
    have hcc := congrArg (PowerSeries.constantCoeff (R := ℤ_[2])) hq
    rw [map_one, map_mul, Polynomial.constantCoeff_coe] at hcc
    have hQ₂_0 : Q₂.coeff 0 = 2 := by
      dsimp only [Q₂]
      simp [Polynomial.coeff_X_pow]
    rw [hQ₂_0] at hcc
    have h2_mem : (2 : ℤ_[2]) ∈ maximalIdeal ℤ_[2] := by
      rw [PadicInt.maximalIdeal_eq_span_p]
      exact Ideal.mem_span_singleton_self (2 : ℤ_[2])
    have h1_mem : (1 : ℤ_[2]) ∈ maximalIdeal ℤ_[2] :=
      hcc ▸ (maximalIdeal ℤ_[2]).mul_mem_right _ h2_mem
    exact (IsLocalRing.notMem_maximalIdeal.mpr isUnit_one) h1_mem
  refine ⟨hne₃, inferInstance, fun n ↦ ?_, hne₂, inferInstance⟩
  rw [natCard_quotSMulTop_twistedIwasawaModule, tateOmegaSeries_def, zpow_one,
    coe_unitFourPadicThree]
  exact (hlin₃ n).2.2

private noncomputable def trivialRepF3 (G : Type) [Group G] : Rep (ZMod 3) G :=
  Rep.trivial (ZMod 3) G (ZMod 3)

private lemma not_injective_res_h2_of_card_three {G : Type} [Group G] [IsCyclic G]
    (hcardG : Nat.card G = 3) :
    let S₀ : Subgroup G := ⊥
    Nat.card (groupCohomology ((trivialRepF3 G).quotientToInvariants S₀) 1) = 3 ∧
      ¬ Injective
        (groupCohomology.map S₀.subtype (𝟙 (Rep.res S₀.subtype (trivialRepF3 G))) 2).hom := by
  classical
  intro S₀
  have hcycQ : IsCyclic (G ⧸ S₀) :=
    isCyclic_of_surjective (QuotientGroup.mk' S₀) (QuotientGroup.mk'_surjective S₀)
  have hcardQ : Nat.card (G ⧸ S₀) = 3 := by
    rw [← Subgroup.index_eq_card, Subgroup.index_bot, hcardG]
  have hfinQ : Finite (G ⧸ S₀) :=
    Nat.finite_of_card_ne_zero (hcardQ.symm ▸ (by decide : (3 : ℕ) ≠ 0))
  have hftQ : Fintype (G ⧸ S₀) := Fintype.ofFinite (G ⧸ S₀)
  have hfinAinv : Finite ((trivialRepF3 G).quotientToInvariants S₀) := by
    change Finite (Representation.invariants ((trivialRepF3 G).ρ.comp S₀.subtype))
    have hA : Finite (trivialRepF3 G) := inferInstanceAs (Finite (ZMod 3))
    exact Subtype.finite
  have hunitS : IsUnit (Nat.card S₀ : ZMod 3) := by
    rw [Nat.card_unique, Nat.cast_one]
    exact isUnit_one
  have h1_S₀ : IsZero (groupCohomology (Rep.res S₀.subtype (trivialRepF3 G)) 1) := by
    have hsub := groupCohomology.subsingleton_of_isUnit_natCard
      (Rep.res S₀.subtype (trivialRepF3 G)) hunitS 0
    exact ModuleCat.isZero_of_subsingleton _
  have hnorm_zero : ((trivialRepF3 G).quotientToInvariants S₀).ρ.norm = 0 := by
    refine LinearMap.ext fun x ↦ Subtype.ext ?_
    rw [Representation.norm, LinearMap.sum_apply, LinearMap.zero_apply, Submodule.coe_sum,
      ZeroMemClass.coe_zero]
    have hterm (q : G ⧸ S₀) : (((trivialRepF3 G).quotientToInvariants S₀).ρ q x).1 = x.1 := by
      induction q using QuotientGroup.induction_on with
      | H _ => rfl
    rw [Finset.sum_congr rfl fun q _ ↦ hterm q, Finset.sum_const, Finset.card_univ,
      ← Nat.card_eq_fintype_card, hcardQ, ← Nat.cast_smul_eq_nsmul (ZMod 3) 3 x.1]
    have h3 : ((3 : ℕ) : ZMod 3) = 0 := by decide
    rw [h3, zero_smul]
  have hnorm_bot : quotientNormSubmodule (trivialRepF3 G) S₀ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro a ha
    obtain ⟨y, rfl⟩ := (mem_quotientNormSubmodule_iff (trivialRepF3 G) S₀ a).1 ha
    rw [hnorm_zero]
    rfl
  have hsub_bot :
      (quotientNormSubmodule (trivialRepF3 G) S₀).submoduleOf (trivialRepF3 G).ρ.invariants =
        ⊥ := by
    rw [hnorm_bot]
    ext z
    simp [Submodule.submoduleOf]
  have hinv_top : (trivialRepF3 G).ρ.invariants = ⊤ := by
    rw [eq_top_iff]
    intro x _ _
    rfl
  have hcard_h1 : Nat.card (groupCohomology ((trivialRepF3 G).quotientToInvariants S₀) 1) = 3 := by
    rw [← natCard_h2_quotient_eq_h1_quotient_of_finite (trivialRepF3 G) S₀,
      natCard_h2_quotient_eq_normCoinvariants (trivialRepF3 G) S₀, hsub_bot,
      Nat.card_congr (Submodule.quotEquivOfEqBot _ rfl).toEquiv, hinv_top,
      Nat.card_congr Submodule.topEquiv.toEquiv]
    exact (show Nat.card (trivialRepF3 G) = Nat.card (ZMod 3) from rfl).trans (Nat.card_zmod 3)
  have hnot_sub :
      ¬ Subsingleton (groupCohomology ((trivialRepF3 G).quotientToInvariants S₀) 1) := by
    intro hsub
    have hc1 : Nat.card (groupCohomology ((trivialRepF3 G).quotientToInvariants S₀) 1) = 1 :=
      Nat.card_unique
    omega
  exact ⟨hcard_h1,
    (zpTower_res_h2_injective_iff_subsingleton_h1 (trivialRepF3 G) S₀ h1_S₀).not.mpr hnot_sub⟩

/-- **Sharpness Counterexample: Failure of $H^2$ restriction and inflation injectivity.**
(a) On the level-$1$ cyclic Galois quotient
$Q_1 = \mathrm{Gal}(\mathbb{Q}_{\infty, 3} / \mathbb{Q}) / \Gamma_1$ of
`ratCyclotomicZpExtension 3` with trivial subgroup $S = \bot$ and coefficients in $\mathbb{F}_3$,
nontriviality of $H^1(Q_1 / S, \mathbb{F}_3^S)$ (`Nat.card = 3`) causes degree-$2$ restriction
$\mathrm{res} : H^2(Q_1, \mathbb{F}_3) \to H^2(S, \mathbb{F}_3)$ to fail injectivity.
(b) On `unipotentShearZMod9Rep` over `Multiplicative (ZMod 9)` with $S =
\mathrm{zmodNineOrderThreeSubgroup}$, nontriviality of $H^1(S, A)$ causes degree-$2$ inflation
$\mathrm{inf} : H^2(G / S, A^S) \to H^2(G, A)$ to fail injectivity. -/
theorem h2_restriction_inflation_noninjective_counterexample :
    let Q₁ := Gal(Iwasawa.ratCyclotomicZpExtension 3/ℚ) ⧸
      zpLevelSubgroup 3 ℚ (Iwasawa.ratCyclotomicZpExtension 3) 1
    let A₁ : Rep (ZMod 3) Q₁ := Rep.trivial (ZMod 3) Q₁ (ZMod 3)
    let S₀ : Subgroup Q₁ := ⊥
    Nat.card (groupCohomology (A₁.quotientToInvariants S₀) 1) = 3 ∧
      ¬ Injective (groupCohomology.map S₀.subtype (𝟙 (Rep.res S₀.subtype A₁)) 2).hom ∧
      ¬ IsZero (groupCohomology
        (Rep.res zmodNineOrderThreeSubgroup.subtype unipotentShearZMod9Rep) 1) ∧
      ¬ Injective
        (groupCohomology.HInfRes unipotentShearZMod9Rep zmodNineOrderThreeSubgroup 2).f.hom := by
  intro Q₁ A₁ S₀
  have hcycQ₁ : IsCyclic Q₁ :=
    isCyclic_quotient_zpLevelSubgroup 3 ℚ (Iwasawa.ratCyclotomicZpExtension 3) 1
  have hcardQ₁ : Nat.card Q₁ = 3 := by
    rw [natCard_quotient_zpLevelSubgroup 3 ℚ (Iwasawa.ratCyclotomicZpExtension 3) 1, pow_one]
  obtain ⟨hc1, hnot_res⟩ := not_injective_res_h2_of_card_three (G := Q₁) hcardQ₁
  exact ⟨hc1, hnot_res, not_isZero_res_h1_unipotentShearZMod9Rep,
    not_mono_HInfRes_two_unipotentShearZMod9Rep.2⟩

end GroundWitnessesAndGaloisSharpness

end EtaleCohomology.CoinvariantDescent
