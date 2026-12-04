module

public import PaperLib.NumberTheory.Iwasawa.GrowthFormula
public import TauCeti.RingTheory.Iwasawa.LevelCoordinate
public import TauCeti.RingTheory.Iwasawa.MuInvariant
public import TauCeti.RingTheory.PowerSeries.Weierstrass.DiscreteValuationRing

import PaperLib.NumberTheory.Iwasawa.Nakayama
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.NumberTheory.Multiplicity
import Mathlib.RingTheory.PowerSeries.Ideal
import Mathlib.RingTheory.PowerSeries.Trunc
import TauCeti.Data.ZMod.MonoidHomEquiv
import TauCeti.RingTheory.DiscreteValuationRing.Basic
import TauCeti.RingTheory.PowerSeries.Weierstrass.Norm
import TauCeti.RingTheory.QuotSMulTop
import TauCeti.RingTheory.RegularLocalRing.PowerSeries

/-!
# Finite-Level Group-Ring Criteria for $\mu(F) = 0$ and Module-Theoretic Growth Bridges

Let $\mathcal{O}$ be a discrete valuation ring with maximal ideal $\mathfrak{m}$, residue field
$k = \mathcal{O}/\mathfrak{m}$, and Iwasawa algebra $\Lambda = \mathcal{O}[\![ X ]\!]$.
When $\mathcal{O}$ is $\mathfrak{m}$-adically complete with $(p : \mathcal{O}) \in \mathfrak{m}$,
`TauCeti.Iwasawa.levelCoordinate hp n` projects $\mathcal{O}[\![ X ]\!]$ onto the
cyclic group algebra $\mathcal{O}[\mathbb{Z} / p^n \mathbb{Z}]$ via $X \mapsto [1] - 1$.

Grounded in L. C. Washington (*Introduction to Cyclotomic Fields*, 2nd ed., GTM 83, §§7.1, 7.3,
7.5, Lemma 7.11) and B. Ferrero and L. C. Washington (*Annals of Mathematics* 109, 1979, §2), this
module establishes characterizations, product laws, and Kubota--Leopoldt regularizer / Euler factor
laws for $\mu(F) = 0$, the reduced group-ring coordinate `resLevelCoordinate` with its truncation
formula, exact kernel $\mathfrak{m}\mathcal{O}[\![ X ]\!] + (X^{p^n})$, quantitative
$\lambda$-threshold, and Washington's Lemma 7.11, multi-level, cross-level, and same-level
difference criteria, exact bridges to `TauCeti.Iwasawa.muInvariant` and purely linear coinvariant
valuation growth, and concrete $p$-adic Eisenstein witnesses and sharpness counterexamples.

## Main declarations

* `Iwasawa.DigitMuVanishing.muInvariant_eq_zero_iff_exists_coeff_notMem`,
  `Iwasawa.DigitMuVanishing.muInvariant_eq_zero_iff_notMem_verticalPrime`,
  `Iwasawa.DigitMuVanishing.muInvariant_eq_zero_iff_map_residue_ne_zero`,
  `Iwasawa.DigitMuVanishing.muInvariant_mul_eq_zero_iff`,
  `Iwasawa.DigitMuVanishing.muInvariant_prod_eq_zero_iff`: characterizations and product laws.
* `Iwasawa.DigitMuVanishing.muInvariant_C_mul_one_add_X_pow_sub_C_iff`,
  `Iwasawa.DigitMuVanishing.muInvariant_C_sub_C_mul_inv_one_add_X_pow_iff`: regularizer / Euler
  laws.
* `Iwasawa.DigitMuVanishing.resLevelCoordinate`,
  `Iwasawa.DigitMuVanishing.resLevelCoordinate_eq_aeval_map_trunc`,
  `Iwasawa.DigitMuVanishing.ker_resLevelCoordinate`,
  `Iwasawa.DigitMuVanishing.muInvariant_eq_zero_iff_exists_levelCoordinate_notMem`: reduced
  group-ring coordinates and Washington's Lemma 7.11.
* `Iwasawa.DigitMuVanishing.muInvariant_eq_zero_of_crossLevel_sub_notMem`,
  `Iwasawa.DigitMuVanishing.muInvariant_eq_zero_of_sub_levelCoordinate_notMem`,
  `Iwasawa.DigitMuVanishing.muInvariant_eq_zero_iff_exists_sub_notMem`: difference criteria.
* `Iwasawa.DigitMuVanishing.iwasawaMuInvariant_quotient_span_eq_toNat`,
  `Iwasawa.DigitMuVanishing.iwasawaMuInvariant_pi_quotient_span_eq_zero`,
  `Iwasawa.DigitMuVanishing.muInvariant_eq_zero_iff_linear_val_omegaSeries`: module and growth
  bridges.
* `Iwasawa.DigitMuVanishing.padicInt_C_p_add_X_mu_zero_witness`,
  `Iwasawa.DigitMuVanishing.padicInt_C_p_add_X_odd_growth_witness`,
  `Iwasawa.DigitMuVanishing.padicInt_C_p_mul_one_add_X_counterexample`,
  `Iwasawa.DigitMuVanishing.padicInt_X_pow_prime_pow_threshold_witness`: $p$-adic witnesses.
-/

@[expose] public section

open IsLocalRing Polynomial PowerSeries
open scoped Polynomial PowerSeries

namespace Iwasawa.DigitMuVanishing

/-! ### 1. Coefficient, Residue, Multiplicative, and Regularizer Laws for `μ(F) = 0` -/

section CoeffAndRegularizer

variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]

/-- Over a DVR $\mathcal{O}$, $\mu(F) = 0$ iff `PowerSeries.map (residue O) F ≠ 0`. -/
theorem muInvariant_eq_zero_iff_map_residue_ne_zero (F : O⟦X⟧) :
    F.muInvariant = 0 ↔ PowerSeries.map (IsLocalRing.residue O) F ≠ 0 :=
  PowerSeries.muInvariant_eq_zero_iff

/-- Over a DVR $\mathcal{O}$, $\mu(F) = 0$ iff some Taylor coefficient lies outside
$\mathfrak{m}$. -/
theorem muInvariant_eq_zero_iff_exists_coeff_notMem (F : O⟦X⟧) :
    F.muInvariant = 0 ↔ ∃ k : ℕ, PowerSeries.coeff k F ∉ IsLocalRing.maximalIdeal O := by
  rw [muInvariant_eq_zero_iff_map_residue_ne_zero]
  constructor
  · intro hne
    by_contra! hall
    apply hne
    ext k
    rw [PowerSeries.coeff_map, map_zero, IsLocalRing.residue_eq_zero_iff]
    exact hall k
  · rintro ⟨k, hk⟩ hzero
    apply hk
    rw [← IsLocalRing.residue_eq_zero_iff, ← PowerSeries.coeff_map, hzero, map_zero]

/-- Over a DVR $\mathcal{O}$, $\mu(F) = 0$ iff $F \notin \mathfrak{m}\mathcal{O}[\![ X
]\!]$. -/
theorem muInvariant_eq_zero_iff_notMem_verticalPrime (F : O⟦X⟧) :
    F.muInvariant = 0 ↔ F ∉ (TauCeti.Iwasawa.verticalPrime O).asIdeal := by
  rw [muInvariant_eq_zero_iff_exists_coeff_notMem, TauCeti.Iwasawa.mem_verticalPrime_iff]
  push Not
  rfl

/-- Contrapositive: $\mu(F) \neq 0$ iff all Taylor coefficients lie in $\mathfrak{m}$. -/
theorem muInvariant_ne_zero_iff_forall_coeff_mem (F : O⟦X⟧) :
    F.muInvariant ≠ 0 ↔ ∀ k : ℕ, PowerSeries.coeff k F ∈ IsLocalRing.maximalIdeal O := by
  rw [ne_eq, muInvariant_eq_zero_iff_exists_coeff_notMem]
  push Not
  rfl

/-- Contrapositive: $\mu(F) \neq 0$ iff $F \in \mathfrak{m}\mathcal{O}[\![ X ]\!]$. -/
theorem muInvariant_ne_zero_iff_mem_verticalPrime (F : O⟦X⟧) :
    F.muInvariant ≠ 0 ↔ F ∈ (TauCeti.Iwasawa.verticalPrime O).asIdeal := by
  rw [ne_eq, muInvariant_eq_zero_iff_notMem_verticalPrime, not_not]

/-- When $\mu(F) = 0$, the $\lambda(F)$-th Taylor coefficient of $F$ lies outside $\mathfrak{m}$. -/
theorem coeff_lambdaInvariant_notMem_of_mu_eq_zero {F : O⟦X⟧} (hF : F.muInvariant = 0) :
    PowerSeries.coeff F.lambdaInvariant F ∉ IsLocalRing.maximalIdeal O := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not,
    ← IsDiscreteValuationRing.addVal_eq_zero_iff, F.addVal_coeff_lambdaInvariant]
  exact hF

/-- Every Taylor coefficient of $F$ of index $< \lambda(F)$ belongs to $\mathfrak{m}$. -/
theorem coeff_mem_of_lt_lambdaInvariant {F : O⟦X⟧} {i : ℕ} (hi : i < F.lambdaInvariant) :
    PowerSeries.coeff i F ∈ IsLocalRing.maximalIdeal O := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
    ← IsDiscreteValuationRing.addVal_eq_zero_iff]
  have hlt := PowerSeries.muInvariant_lt_addVal_coeff hi
  exact ne_of_gt (lt_of_le_of_lt (bot_le : (0 : ℕ∞) ≤ F.muInvariant) hlt)

/-- **Product law for $\mu = 0$.** In $\mathcal{O}[\![ X ]\!]$, $\mu(F G) = 0$ iff
$\mu(F) = 0$ and $\mu(G) = 0$. -/
theorem muInvariant_mul_eq_zero_iff {F G : O⟦X⟧} :
    (F * G).muInvariant = 0 ↔ F.muInvariant = 0 ∧ G.muInvariant = 0 := by
  rw [PowerSeries.muInvariant_mul, add_eq_zero]

/-- **Finite-product law for $\mu = 0$.** -/
theorem muInvariant_prod_eq_zero_iff {ι : Type*} (s : Finset ι) (F : ι → O⟦X⟧) :
    (∏ i ∈ s, F i).muInvariant = 0 ↔ ∀ i ∈ s, (F i).muInvariant = 0 := by
  refine Finset.cons_induction_on s ?_ fun i₀ t hi₀ ih ↦ ?_
  · rw [Finset.prod_empty, PowerSeries.muInvariant_eq_zero_of_isUnit isUnit_one]
    simp
  · rw [Finset.prod_cons, muInvariant_mul_eq_zero_iff, ih, Finset.forall_mem_cons]

/-- For every nonzero $m \in \mathbb{N}$, $\mu(F^m) = 0$ holds if and only if $\mu(F) = 0$. -/
theorem muInvariant_pow_eq_zero_iff {F : O⟦X⟧} {m : ℕ} (hm : m ≠ 0) :
    (F ^ m).muInvariant = 0 ↔ F.muInvariant = 0 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
  induction d with
  | zero => rw [pow_one]
  | succ d ih =>
    rw [pow_succ, muInvariant_mul_eq_zero_iff, ih (Nat.succ_ne_zero d), and_self]

/-- **Left regularizer cancellation.** When $\mu(H) = 0$, $\mu(H F) = 0$ iff $\mu(F) = 0$. -/
theorem muInvariant_mul_left_eq_zero_iff {H F : O⟦X⟧} (hH : H.muInvariant = 0) :
    (H * F).muInvariant = 0 ↔ F.muInvariant = 0 := by
  simp [hH]

/-- **Right regularizer cancellation.** When $\mu(H) = 0$, $\mu(F H) = 0$ iff $\mu(F) = 0$. -/
theorem muInvariant_mul_right_eq_zero_iff {F H : O⟦X⟧} (hH : H.muInvariant = 0) :
    (F * H).muInvariant = 0 ↔ F.muInvariant = 0 := by
  simp [hH]

/-- Associated series in $\mathcal{O}[\![ X ]\!]$ simultaneously satisfy $\mu = 0$. -/
theorem muInvariant_eq_zero_iff_of_associated {F G : O⟦X⟧} (h : Associated F G) :
    F.muInvariant = 0 ↔ G.muInvariant = 0 := by
  obtain ⟨u, rfl⟩ := h
  have hu : (u : O⟦X⟧).muInvariant = 0 := PowerSeries.muInvariant_eq_zero_of_isUnit u.isUnit
  exact (muInvariant_mul_right_eq_zero_iff hu).symm

/-- Every monic polynomial $P \in \mathcal{O}[X]$ satisfies $\mu(P) = 0$ in
$\mathcal{O}[\![ X ]\!]$. -/
theorem muInvariant_coe_eq_zero_of_monic {P : O[X]} (hP : P.Monic) :
    (P : O⟦X⟧).muInvariant = 0 := by
  rw [muInvariant_eq_zero_iff_notMem_verticalPrime]
  exact TauCeti.Iwasawa.coe_notMem_verticalPrime_of_monic hP

/-- For every prime $p$ and $n \in \mathbb{N}$, $\mu(\omega_{p, n}) = 0$. -/
theorem muInvariant_omegaSeries_eq_zero (p : ℕ) [Fact p.Prime] (n : ℕ) :
    (Iwasawa.omegaSeries p O n).muInvariant = 0 := by
  rw [Iwasawa.omegaSeries_def]
  exact muInvariant_coe_eq_zero_of_monic (Iwasawa.monic_omegaPoly p O n)

/-- For all $p, m, n \in \mathbb{N}$, $\mu(\nu_{p, m, n}) = 0$. -/
theorem muInvariant_nuSeries_eq_zero (p m n : ℕ) :
    (Iwasawa.nuSeries p O m n).muInvariant = 0 := by
  rw [Iwasawa.nuSeries_def]
  exact muInvariant_coe_eq_zero_of_monic (Iwasawa.monic_nuPoly p O m n)

omit [IsDomain O] [IsDiscreteValuationRing O] in
/-- Over any commutative ring, $1 + X$ is a unit in $O[\![ X ]\!]$. -/
theorem isUnit_one_add_X : IsUnit (1 + PowerSeries.X : O⟦X⟧) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, map_add, map_one, PowerSeries.constantCoeff_X, add_zero]
  exact isUnit_one

/-- **Group-like regularizer $\mu = 0$ law.** For all $a, b \in \mathcal{O}$ and nonzero
$k \in \mathbb{N}$, $\mu(a(1 + X)^k - b) = 0$ iff $a \notin \mathfrak{m}$ or
$b \notin \mathfrak{m}$. -/
theorem muInvariant_C_mul_one_add_X_pow_sub_C_iff {a b : O} {k : ℕ} (hk : k ≠ 0) :
    (PowerSeries.C a * (1 + PowerSeries.X) ^ k - PowerSeries.C b).muInvariant = 0 ↔
      a ∉ IsLocalRing.maximalIdeal O ∨ b ∉ IsLocalRing.maximalIdeal O := by
  have hmon1 : (1 + Polynomial.X : O[X]).Monic := by
    rw [add_comm, ← Polynomial.C_1]
    exact Polynomial.monic_X_add_C (1 : O)
  have hmon : ((1 + Polynomial.X : O[X]) ^ k).Monic := hmon1.pow k
  have hdeg : ((1 + Polynomial.X : O[X]) ^ k).natDegree = k := by
    rw [hmon1.natDegree_pow k, add_comm, ← Polynomial.C_1, Polynomial.natDegree_X_add_C, mul_one]
  have hck : PowerSeries.coeff k ((1 + PowerSeries.X : O⟦X⟧) ^ k) = 1 := by
    have hcoe : (((1 + Polynomial.X : O[X]) ^ k : O[X]) : O⟦X⟧) =
        (1 + PowerSeries.X : O⟦X⟧) ^ k := by
      simp
    have hpoly_k : ((1 + Polynomial.X : O[X]) ^ k).coeff k = 1 := by
      have hlead := hmon.coeff_natDegree
      rwa [hdeg] at hlead
    rw [← hcoe, Polynomial.coeff_coe, hpoly_k]
  have hc0 : PowerSeries.coeff 0 ((1 + PowerSeries.X : O⟦X⟧) ^ k) = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_pow, map_add, map_one,
      PowerSeries.constantCoeff_X, add_zero, one_pow]
  constructor
  · intro hmu
    by_contra! hab
    obtain ⟨ha, hb⟩ := hab
    have hmem : PowerSeries.C a * (1 + PowerSeries.X) ^ k - PowerSeries.C b ∈
        (TauCeti.Iwasawa.verticalPrime O).asIdeal := by
      refine Ideal.sub_mem _ (Ideal.mul_mem_right _ _ ?_) ?_
      · rw [TauCeti.Iwasawa.verticalPrime_asIdeal]
        exact Ideal.mem_map_of_mem PowerSeries.C ha
      · rw [TauCeti.Iwasawa.verticalPrime_asIdeal]
        exact Ideal.mem_map_of_mem PowerSeries.C hb
    exact (muInvariant_eq_zero_iff_notMem_verticalPrime _).mp hmu hmem
  · intro hab
    rw [muInvariant_eq_zero_iff_exists_coeff_notMem]
    by_cases ha : a ∉ IsLocalRing.maximalIdeal O
    · refine ⟨k, ?_⟩
      rw [map_sub, PowerSeries.coeff_C_mul, hck, mul_one, PowerSeries.coeff_C,
        ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hk, sub_zero]
      exact ha
    · push Not at ha
      have hb : b ∉ IsLocalRing.maximalIdeal O := hab.resolve_left (not_not.mpr ha)
      refine ⟨0, ?_⟩
      rw [map_sub, PowerSeries.coeff_C_mul, hc0, mul_one, PowerSeries.coeff_zero_C]
      intro hsub
      apply hb
      have hbeq : b = a - (a - b) := by ring
      rw [hbeq]
      exact Ideal.sub_mem _ ha hsub

/-- For every $c \in \mathcal{O}$ and nonzero $k \in \mathbb{N}$, $\mu((1 + X)^k - c) = 0$. -/
theorem muInvariant_one_add_X_pow_sub_C_eq_zero (c : O) {k : ℕ} (hk : k ≠ 0) :
    ((1 + PowerSeries.X : O⟦X⟧) ^ k - PowerSeries.C c).muInvariant = 0 := by
  have h1 : (1 : O) ∉ IsLocalRing.maximalIdeal O := by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not]
    exact isUnit_one
  have heq : (1 + PowerSeries.X : O⟦X⟧) ^ k - PowerSeries.C c =
      PowerSeries.C 1 * (1 + PowerSeries.X) ^ k - PowerSeries.C c := by
    rw [map_one, one_mul]
  rw [heq, muInvariant_C_mul_one_add_X_pow_sub_C_iff hk]
  exact Or.inl h1

/-- **Euler and pole-clearing factor $\mu = 0$ law.** For all $a, b \in \mathcal{O}$ and nonzero
$k \in \mathbb{N}$, $\mu(a - b((1 + X)^{-1})^k) = 0$ iff $a \notin \mathfrak{m}$ or
$b \notin \mathfrak{m}$. -/
theorem muInvariant_C_sub_C_mul_inv_one_add_X_pow_iff {a b : O} {k : ℕ} (hk : k ≠ 0) :
    (PowerSeries.C a - PowerSeries.C b * Ring.inverse (1 + PowerSeries.X) ^ k).muInvariant = 0 ↔
      a ∉ IsLocalRing.maximalIdeal O ∨ b ∉ IsLocalRing.maximalIdeal O := by
  have hu : IsUnit ((1 + PowerSeries.X : O⟦X⟧) ^ k) := (isUnit_one_add_X (O := O)).pow k
  have hmu_u : ((1 + PowerSeries.X : O⟦X⟧) ^ k).muInvariant = 0 :=
    PowerSeries.muInvariant_eq_zero_of_isUnit hu
  have hinv : (1 + PowerSeries.X : O⟦X⟧) * Ring.inverse (1 + PowerSeries.X) = 1 :=
    Ring.mul_inverse_cancel (1 + PowerSeries.X) isUnit_one_add_X
  have hmul : (1 + PowerSeries.X : O⟦X⟧) ^ k *
      (PowerSeries.C a - PowerSeries.C b * Ring.inverse (1 + PowerSeries.X) ^ k) =
      PowerSeries.C a * (1 + PowerSeries.X) ^ k - PowerSeries.C b := by
    calc
      (1 + PowerSeries.X : O⟦X⟧) ^ k *
          (PowerSeries.C a - PowerSeries.C b * Ring.inverse (1 + PowerSeries.X) ^ k)
        = PowerSeries.C a * (1 + PowerSeries.X) ^ k -
            PowerSeries.C b * ((1 + PowerSeries.X) * Ring.inverse (1 + PowerSeries.X)) ^ k := by
          rw [mul_pow]
          ring
      _ = PowerSeries.C a * (1 + PowerSeries.X) ^ k - PowerSeries.C b := by
          rw [hinv, one_pow, mul_one]
  rw [← muInvariant_mul_left_eq_zero_iff hmu_u, hmul]
  exact muInvariant_C_mul_one_add_X_pow_sub_C_iff hk

/-- Every Euler or pole-clearing factor $1 - c((1 + X)^{-1})^k$ ($k \neq 0$) satisfies $\mu = 0$. -/
theorem muInvariant_one_sub_C_mul_inv_one_add_X_pow (c : O) {k : ℕ} (hk : k ≠ 0) :
    (1 - PowerSeries.C c * Ring.inverse (1 + PowerSeries.X : O⟦X⟧) ^ k).muInvariant = 0 := by
  have h1 : (1 : O) ∉ IsLocalRing.maximalIdeal O := by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not]
    exact isUnit_one
  have heq : (1 - PowerSeries.C c * Ring.inverse (1 + PowerSeries.X : O⟦X⟧) ^ k) =
      PowerSeries.C 1 - PowerSeries.C c * Ring.inverse (1 + PowerSeries.X) ^ k := by
    rw [map_one]
  rw [heq, muInvariant_C_sub_C_mul_inv_one_add_X_pow_iff hk]
  exact Or.inl h1

end CoeffAndRegularizer

/-! ### 2. Mod-`𝔪` Group-Ring Reduction and Washington's Lemma 7.11 -/

section ResLevelCoordinate

variable {p : ℕ} [Fact p.Prime] {O : Type*} [CommRing O] [IsLocalRing O]
  [IsAdicComplete (IsLocalRing.maximalIdeal O) O]

/-- **Mod-$\mathfrak{m}$ finite-level group-ring coordinate**
$\overline{\pi}_n : \mathcal{O}[\![ X ]\!] \to (\mathcal{O} / \mathfrak{m})[\mathbb{Z} /
p^n \mathbb{Z}]$, obtained by composing `levelCoordinate hp n` with `residue O`. -/
noncomputable def resLevelCoordinate (hp : (p : O) ∈ IsLocalRing.maximalIdeal O) (n : ℕ) :
    O⟦X⟧ →+* MonoidAlgebra (IsLocalRing.ResidueField O) (Multiplicative (ZMod (p ^ n))) :=
  (MonoidAlgebra.mapRingHom (Multiplicative (ZMod (p ^ n))) (IsLocalRing.residue O)).comp
    (TauCeti.Iwasawa.levelCoordinate hp n).toRingHom

/-- Definitional expansion of `Iwasawa.DigitMuVanishing.resLevelCoordinate`. -/
theorem resLevelCoordinate_def (hp : (p : O) ∈ IsLocalRing.maximalIdeal O) (n : ℕ) :
    resLevelCoordinate hp n =
      (MonoidAlgebra.mapRingHom (Multiplicative (ZMod (p ^ n))) (IsLocalRing.residue O)).comp
        (TauCeti.Iwasawa.levelCoordinate hp n).toRingHom :=
  (rfl)

@[scoped simp]
theorem coeff_resLevelCoordinate (hp : (p : O) ∈ IsLocalRing.maximalIdeal O) (n : ℕ) (F : O⟦X⟧)
    (g : Multiplicative (ZMod (p ^ n))) :
    (resLevelCoordinate hp n F).coeff g =
      IsLocalRing.residue O ((TauCeti.Iwasawa.levelCoordinate hp n F).coeff g) := by
  simp [resLevelCoordinate]

/-- `resLevelCoordinate hp n F = 0` iff every coefficient of `levelCoordinate hp n F` lies in
$\mathfrak{m}$. -/
theorem resLevelCoordinate_eq_zero_iff (hp : (p : O) ∈ IsLocalRing.maximalIdeal O) (n : ℕ)
    (F : O⟦X⟧) :
    resLevelCoordinate hp n F = 0 ↔
      ∀ g : Multiplicative (ZMod (p ^ n)),
        (TauCeti.Iwasawa.levelCoordinate hp n F).coeff g ∈ IsLocalRing.maximalIdeal O := by
  constructor
  · intro h0 g
    rw [← IsLocalRing.residue_eq_zero_iff, ← coeff_resLevelCoordinate hp n F g, h0,
      MonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply]
  · intro hall
    ext g
    rw [coeff_resLevelCoordinate, MonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply,
      IsLocalRing.residue_eq_zero_iff]
    exact hall g

/-- `resLevelCoordinate hp n F ≠ 0` iff some coefficient of `levelCoordinate hp n F` lies outside
$\mathfrak{m}$. -/
theorem resLevelCoordinate_ne_zero_iff (hp : (p : O) ∈ IsLocalRing.maximalIdeal O) (n : ℕ)
    (F : O⟦X⟧) :
    resLevelCoordinate hp n F ≠ 0 ↔
      ∃ g : Multiplicative (ZMod (p ^ n)),
        (TauCeti.Iwasawa.levelCoordinate hp n F).coeff g ∉ IsLocalRing.maximalIdeal O := by
  rw [ne_eq, resLevelCoordinate_eq_zero_iff]
  push Not
  rfl

omit [IsAdicComplete (IsLocalRing.maximalIdeal O) O] in
/-- When $p$ is prime and $(p : \mathcal{O}) \in \mathfrak{m}$, the residue field
$\mathcal{O} / \mathfrak{m}$ has characteristic $p$. -/
theorem charP_residueField (hp : (p : O) ∈ IsLocalRing.maximalIdeal O) :
    CharP (IsLocalRing.ResidueField O) p := by
  have hp_zero : (p : IsLocalRing.ResidueField O) = 0 := by
    rw [← map_natCast (IsLocalRing.residue O), IsLocalRing.residue_eq_zero_iff]
    exact hp
  have hdvd : ringChar (IsLocalRing.ResidueField O) ∣ p := ringChar.dvd hp_zero
  have hne1 : ringChar (IsLocalRing.ResidueField O) ≠ 1 :=
    CharP.char_ne_one (IsLocalRing.ResidueField O) _
  have heq : ringChar (IsLocalRing.ResidueField O) = p :=
    ((Fact.out : p.Prime).eq_one_or_self_of_dvd _ hdvd).resolve_left hne1
  exact ringChar.of_eq heq

@[scoped simp]
theorem resLevelCoordinate_C (hp : (p : O) ∈ IsLocalRing.maximalIdeal O) (n : ℕ) (a : O) :
    resLevelCoordinate hp n (PowerSeries.C a) =
      MonoidAlgebra.single 1 (IsLocalRing.residue O a) := by
  simp [resLevelCoordinate]

@[scoped simp]
theorem resLevelCoordinate_X (hp : (p : O) ∈ IsLocalRing.maximalIdeal O) (n : ℕ) :
    resLevelCoordinate hp n PowerSeries.X =
      MonoidAlgebra.single (Multiplicative.ofAdd 1) 1 - 1 := by
  simp [resLevelCoordinate]

@[scoped simp]
theorem resLevelCoordinate_one_add_X_pow (hp : (p : O) ∈ IsLocalRing.maximalIdeal O) (n j : ℕ) :
    resLevelCoordinate hp n ((1 + PowerSeries.X) ^ j) =
      MonoidAlgebra.single (Multiplicative.ofAdd (j : ZMod (p ^ n))) 1 := by
  simp [resLevelCoordinate]

/-- **Characteristic-$p$ nilpotence.** Under `resLevelCoordinate hp n`, $X^{p^n}$ maps to $0$. -/
@[scoped simp]
theorem resLevelCoordinate_X_pow_prime_pow (hp : (p : O) ∈ IsLocalRing.maximalIdeal O) (n : ℕ) :
    resLevelCoordinate hp n (PowerSeries.X ^ p ^ n) = 0 := by
  have hchar_k : CharP (IsLocalRing.ResidueField O) p := charP_residueField hp
  let G := Multiplicative (ZMod (p ^ n))
  have hchar_alg : CharP (MonoidAlgebra (IsLocalRing.ResidueField O) G) p :=
    (RingHom.charP_iff_charP (algebraMap (IsLocalRing.ResidueField O)
      (MonoidAlgebra (IsLocalRing.ResidueField O) G)) p).mp hchar_k
  let u : MonoidAlgebra (IsLocalRing.ResidueField O) G :=
    MonoidAlgebra.single (Multiplicative.ofAdd (1 : ZMod (p ^ n))) 1
  have hu_pow : u ^ p ^ n = 1 := by
    rw [MonoidAlgebra.single_pow, one_pow, ← ofAdd_nsmul, nsmul_one, CharP.cast_eq_zero,
      ofAdd_zero, MonoidAlgebra.one_def]
  have hfrob : (u - 1 + 1) ^ p ^ n = (u - 1) ^ p ^ n + 1 ^ p ^ n :=
    add_pow_char_pow (u - 1) 1 p n
  rw [sub_add_cancel, hu_pow, one_pow] at hfrob
  have hsub_pow : (u - 1) ^ p ^ n = 0 := by
    linear_combination hfrob.symm
  rw [map_pow, resLevelCoordinate_X]
  exact hsub_pow

private lemma X_pow_dvd_sub_trunc {R : Type*} [CommRing R] (m : ℕ) (F : R⟦X⟧) :
    (PowerSeries.X : R⟦X⟧) ^ m ∣ F - (PowerSeries.trunc m F : R⟦X⟧) := by
  rw [PowerSeries.X_pow_dvd_iff]
  intro j hj
  rw [map_sub, Polynomial.coeff_coe, PowerSeries.coeff_trunc,
    ite_eq_left_iff.mpr fun h ↦ absurd hj h, sub_self]

/-- **Polynomial truncation identity.** `resLevelCoordinate hp n F` evaluates the reduced
degree-$< p^n$ truncation `(trunc (p ^ n) F).map (residue O)` at $[1] - 1$. -/
theorem resLevelCoordinate_eq_aeval_map_trunc (hp : (p : O) ∈ IsLocalRing.maximalIdeal O) (n : ℕ)
    (F : O⟦X⟧) :
    resLevelCoordinate hp n F =
      Polynomial.aeval
        (MonoidAlgebra.of (IsLocalRing.ResidueField O) (Multiplicative (ZMod (p ^ n)))
          (Multiplicative.ofAdd 1) - 1)
        ((PowerSeries.trunc (p ^ n) F).map (IsLocalRing.residue O)) := by
  obtain ⟨Q, hQ⟩ := X_pow_dvd_sub_trunc (p ^ n) F
  have hsplit : F = (PowerSeries.trunc (p ^ n) F : O⟦X⟧) + PowerSeries.X ^ p ^ n * Q :=
    eq_add_of_sub_eq' hQ
  conv_lhs => rw [hsplit]
  rw [map_add, map_mul, resLevelCoordinate_X_pow_prime_pow hp n, zero_mul, add_zero,
    resLevelCoordinate_def, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    TauCeti.Iwasawa.levelCoordinate_coe]
  generalize PowerSeries.trunc (p ^ n) F = P
  induction P using Polynomial.induction_on' with
  | add f g hf hg =>
    rw [map_add, map_add, Polynomial.map_add, map_add, hf, hg]
  | monomial d a =>
    rw [Polynomial.aeval_monomial, Polynomial.map_monomial, Polynomial.aeval_monomial,
      map_mul, map_pow, map_sub,
      map_one (MonoidAlgebra.mapRingHom _ (IsLocalRing.residue O)), MonoidAlgebra.of_apply]
    simp [Algebra.algebraMap_eq_smul_one, MonoidAlgebra.one_def]

/-- `resLevelCoordinate hp n` is surjective onto $(\mathcal{O} / \mathfrak{m})[\mathbb{Z} /
p^n \mathbb{Z}]$. -/
theorem surjective_resLevelCoordinate (hp : (p : O) ∈ IsLocalRing.maximalIdeal O) (n : ℕ) :
    Function.Surjective (resLevelCoordinate hp n) := by
  have hmap_surj : Function.Surjective
      (MonoidAlgebra.mapRingHom (Multiplicative (ZMod (p ^ n))) (IsLocalRing.residue O)) := by
    intro y
    induction y using MonoidAlgebra.induction_on with
    | of g =>
      exact ⟨MonoidAlgebra.of O _ g, by simp⟩
    | add x₁ x₂ hx₁ hx₂ =>
      obtain ⟨z₁, rfl⟩ := hx₁
      obtain ⟨z₂, rfl⟩ := hx₂
      exact ⟨z₁ + z₂, map_add _ z₁ z₂⟩
    | smul c x hx =>
      obtain ⟨z, rfl⟩ := hx
      obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective c
      refine ⟨a • z, ?_⟩
      rw [Algebra.smul_def, Algebra.smul_def, map_mul]
      simp [Algebra.algebraMap_eq_smul_one, MonoidAlgebra.one_def]
  exact hmap_surj.comp (TauCeti.Iwasawa.levelCoordinate_surjective hp n)

/-- **Tower compatibility of `resLevelCoordinate`.** Projecting `resLevelCoordinate hp n F` along
`TauCeti.Iwasawa.levelTransition` for $m \le n$ yields `resLevelCoordinate hp m F`. -/
theorem levelTransition_resLevelCoordinate (hp : (p : O) ∈ IsLocalRing.maximalIdeal O)
    {m n : ℕ} (h : m ≤ n) (F : O⟦X⟧) :
    TauCeti.Iwasawa.levelTransition p (IsLocalRing.ResidueField O) h (resLevelCoordinate hp n F) =
      resLevelCoordinate hp m F := by
  have hcomm : ∀ x : MonoidAlgebra O (Multiplicative (ZMod (p ^ n))),
      TauCeti.Iwasawa.levelTransition p (IsLocalRing.ResidueField O) h
        (MonoidAlgebra.mapRingHom _ (IsLocalRing.residue O) x) =
      MonoidAlgebra.mapRingHom _ (IsLocalRing.residue O)
        (TauCeti.Iwasawa.levelTransition p O h x) := by
    intro x
    induction x using MonoidAlgebra.induction_on with
    | of g =>
      simp [MonoidAlgebra.of_apply]
    | add x₁ x₂ hx₁ hx₂ =>
      rw [map_add, map_add, hx₁, hx₂, map_add, map_add]
    | smul a y hy =>
      rw [Algebra.smul_def, map_mul, map_mul, hy, map_mul, map_mul]
      simp [Algebra.algebraMap_eq_smul_one, MonoidAlgebra.one_def]
  rw [resLevelCoordinate_def, RingHom.comp_apply, hcomm, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    TauCeti.Iwasawa.levelTransition_levelCoordinate, resLevelCoordinate_def, RingHom.comp_apply,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe]

/-- **Truncation vanishing equivalence.** `resLevelCoordinate hp n F = 0` holds iff every Taylor
coefficient of $F$ of index $< p^n$ belongs to $\mathfrak{m}$. -/
theorem resLevelCoordinate_eq_zero_iff_lt_coeff_mem (hp : (p : O) ∈ IsLocalRing.maximalIdeal O)
    (n : ℕ) (F : O⟦X⟧) :
    resLevelCoordinate hp n F = 0 ↔
      ∀ j < p ^ n, PowerSeries.coeff j F ∈ IsLocalRing.maximalIdeal O := by
  let C := Multiplicative (ZMod (p ^ n))
  have hcard : Nat.card C = p ^ n := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  let P : (IsLocalRing.ResidueField O)[X] :=
    (PowerSeries.trunc (p ^ n) F).map (IsLocalRing.residue O)
  have hdeg : P.degree < (Nat.card C : WithBot ℕ) := by
    rw [hcard]
    exact lt_of_le_of_lt Polynomial.degree_map_le (PowerSeries.degree_trunc_lt F (p ^ n))
  rw [resLevelCoordinate_eq_aeval_map_trunc hp n F]
  constructor
  · intro haeval j hj
    have hP0 : P = 0 :=
      TauCeti.MonoidAlgebra.eq_zero_of_aeval_of_sub_one_eq_zero
        Multiplicative.mem_zpowers_ofAdd_one hdeg haeval
    have hcj : P.coeff j = 0 := by
      rw [hP0, Polynomial.coeff_zero]
    rw [Polynomial.coeff_map, PowerSeries.coeff_trunc, ite_eq_left_iff.mpr fun h ↦ absurd hj h,
      IsLocalRing.residue_eq_zero_iff] at hcj
    exact hcj
  · intro hall
    have hP0 : P = 0 := by
      ext j
      rw [Polynomial.coeff_zero, Polynomial.coeff_map, PowerSeries.coeff_trunc]
      split_ifs with hj
      · exact (IsLocalRing.residue_eq_zero_iff _).mpr (hall j hj)
      · exact map_zero _
    change Polynomial.aeval _ P = 0
    rw [hP0, map_zero]

/-- **Exact kernel of `resLevelCoordinate`.** Over a Noetherian complete local ring $\mathcal{O}$,
$\ker(\overline{\pi}_n) = \mathfrak{m}\mathcal{O}[\![ X ]\!] + (X^{p^n})$. -/
theorem ker_resLevelCoordinate [IsNoetherianRing O] (hp : (p : O) ∈ IsLocalRing.maximalIdeal O)
    (n : ℕ) :
    RingHom.ker (resLevelCoordinate hp n) =
      (IsLocalRing.maximalIdeal O).map PowerSeries.C ⊔
        Ideal.span {(PowerSeries.X : O⟦X⟧) ^ p ^ n} := by
  ext F
  rw [RingHom.mem_ker, resLevelCoordinate_eq_zero_iff_lt_coeff_mem hp n F]
  constructor
  · intro hall
    have htrunc_mem : (PowerSeries.trunc (p ^ n) F : O⟦X⟧) ∈
        (IsLocalRing.maximalIdeal O).map PowerSeries.C := by
      rw [PowerSeries.mem_map_C_iff_of_fg (IsNoetherian.noetherian _)]
      intro j
      rw [Polynomial.coeff_coe, PowerSeries.coeff_trunc]
      split_ifs with hj
      · exact hall j hj
      · exact Ideal.zero_mem _
    have hrem_mem : F - (PowerSeries.trunc (p ^ n) F : O⟦X⟧) ∈
        Ideal.span {(PowerSeries.X : O⟦X⟧) ^ p ^ n} :=
      Ideal.mem_span_singleton.mpr (X_pow_dvd_sub_trunc (p ^ n) F)
    have hsum : F = (PowerSeries.trunc (p ^ n) F : O⟦X⟧) +
        (F - (PowerSeries.trunc (p ^ n) F : O⟦X⟧)) := by ring
    rw [hsum]
    exact Ideal.add_mem _ (Ideal.mem_sup_left htrunc_mem) (Ideal.mem_sup_right hrem_mem)
  · intro hmem
    have hle : (IsLocalRing.maximalIdeal O).map PowerSeries.C ⊔
        Ideal.span {(PowerSeries.X : O⟦X⟧) ^ p ^ n} ≤ RingHom.ker (resLevelCoordinate hp n) := by
      refine sup_le ?_ ?_
      · rw [Ideal.map_le_iff_le_comap]
        intro a ha
        rw [Ideal.mem_comap, RingHom.mem_ker, resLevelCoordinate_C,
          (IsLocalRing.residue_eq_zero_iff a).mpr ha, MonoidAlgebra.single_zero]
      · rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
        exact resLevelCoordinate_X_pow_prime_pow hp n
    exact (resLevelCoordinate_eq_zero_iff_lt_coeff_mem hp n F).mp (hle hmem)

end ResLevelCoordinate

section WashingtonLemma

variable {p : ℕ} [Fact p.Prime] {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [IsAdicComplete (IsLocalRing.maximalIdeal O) O]

/-- **Single-level coefficient criterion.** At level $n$, some coefficient of
`levelCoordinate hp n F` lies outside $\mathfrak{m}$ iff some Taylor coefficient of $F$ of degree
$< p^n$ lies outside $\mathfrak{m}$. -/
theorem exists_levelCoordinate_notMem_iff_lt (hp : (p : O) ∈ IsLocalRing.maximalIdeal O) (n : ℕ)
    (F : O⟦X⟧) :
    (∃ g : Multiplicative (ZMod (p ^ n)),
      (TauCeti.Iwasawa.levelCoordinate hp n F).coeff g ∉ IsLocalRing.maximalIdeal O) ↔
      ∃ k < p ^ n, PowerSeries.coeff k F ∉ IsLocalRing.maximalIdeal O := by
  rw [← resLevelCoordinate_ne_zero_iff hp n F, ne_eq,
    resLevelCoordinate_eq_zero_iff_lt_coeff_mem hp n F]
  push Not
  rfl

/-- **Tower monotonicity.** Non-vanishing of `levelCoordinate` modulo $\mathfrak{m}$ at level $m$
persists at every level $n \ge m$. -/
theorem exists_levelCoordinate_notMem_of_le (hp : (p : O) ∈ IsLocalRing.maximalIdeal O)
    {m n : ℕ} (hmn : m ≤ n) {F : O⟦X⟧}
    (hm : ∃ g : Multiplicative (ZMod (p ^ m)),
      (TauCeti.Iwasawa.levelCoordinate hp m F).coeff g ∉ IsLocalRing.maximalIdeal O) :
    ∃ g : Multiplicative (ZMod (p ^ n)),
      (TauCeti.Iwasawa.levelCoordinate hp n F).coeff g ∉ IsLocalRing.maximalIdeal O := by
  rw [exists_levelCoordinate_notMem_iff_lt] at hm ⊢
  obtain ⟨k, hk, hcoeff⟩ := hm
  exact ⟨k, lt_of_lt_of_le hk (Nat.pow_le_pow_right (Fact.out : p.Prime).pos hmn), hcoeff⟩

/-- **Exact $\lambda$-threshold.** When $\mu(F) = 0$, `levelCoordinate hp n F` has a coefficient
outside $\mathfrak{m}$ if and only if $\lambda(F) < p^n$. -/
theorem exists_levelCoordinate_notMem_iff_lambda_lt (hp : (p : O) ∈ IsLocalRing.maximalIdeal O)
    (n : ℕ) {F : O⟦X⟧} (hF : F.muInvariant = 0) :
    (∃ g : Multiplicative (ZMod (p ^ n)),
      (TauCeti.Iwasawa.levelCoordinate hp n F).coeff g ∉ IsLocalRing.maximalIdeal O) ↔
      F.lambdaInvariant < p ^ n := by
  rw [exists_levelCoordinate_notMem_iff_lt]
  constructor
  · rintro ⟨k, hk, hnotMem⟩
    have hle : F.lambdaInvariant ≤ k := by
      by_contra! hlt
      exact hnotMem (coeff_mem_of_lt_lambdaInvariant hlt)
    exact lt_of_le_of_lt hle hk
  · intro hlt
    exact ⟨F.lambdaInvariant, hlt, coeff_lambdaInvariant_notMem_of_mu_eq_zero hF⟩

/-- **Washington's Lemma 7.11 (finite-level group-ring coefficient criterion for $\mu(F) = 0$).**
Over an $\mathfrak{m}$-adically complete discrete valuation ring $\mathcal{O}$ with
$(p : \mathcal{O}) \in \mathfrak{m}$, a power series $F \in \mathcal{O}[\![ X ]\!]$
satisfies $\mu(F) = 0$ if and only if there exist $n \in \mathbb{N}$ and
$g \in \mathbb{Z} / p^n \mathbb{Z}$ with `(levelCoordinate hp n F).coeff g ∉ maximalIdeal O`. -/
theorem muInvariant_eq_zero_iff_exists_levelCoordinate_notMem
    (hp : (p : O) ∈ IsLocalRing.maximalIdeal O) (F : O⟦X⟧) :
    F.muInvariant = 0 ↔
      ∃ (n : ℕ) (g : Multiplicative (ZMod (p ^ n))),
        (TauCeti.Iwasawa.levelCoordinate hp n F).coeff g ∉ IsLocalRing.maximalIdeal O := by
  rw [muInvariant_eq_zero_iff_exists_coeff_notMem]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    rw [exists_levelCoordinate_notMem_iff_lt]
    exact ⟨k, Nat.lt_pow_self (Fact.out : p.Prime).one_lt, hk⟩
  · rintro ⟨n, g, hg⟩
    have hex : ∃ k < p ^ n, PowerSeries.coeff k F ∉ IsLocalRing.maximalIdeal O :=
      (exists_levelCoordinate_notMem_iff_lt hp n F).mp ⟨g, hg⟩
    obtain ⟨k, _, hk⟩ := hex
    exact ⟨k, hk⟩

/-- Eventually-all-levels form of Washington's Lemma 7.11. -/
theorem muInvariant_eq_zero_iff_forall_ge_levelCoordinate
    (hp : (p : O) ∈ IsLocalRing.maximalIdeal O) (F : O⟦X⟧) :
    F.muInvariant = 0 ↔
      ∃ N : ℕ, ∀ n ≥ N, ∃ g : Multiplicative (ZMod (p ^ n)),
        (TauCeti.Iwasawa.levelCoordinate hp n F).coeff g ∉ IsLocalRing.maximalIdeal O := by
  rw [muInvariant_eq_zero_iff_exists_levelCoordinate_notMem hp F]
  constructor
  · rintro ⟨N, g, hg⟩
    exact ⟨N, fun n hn ↦ exists_levelCoordinate_notMem_of_le hp hn ⟨g, hg⟩⟩
  · rintro ⟨N, hN⟩
    obtain ⟨g, hg⟩ := hN N le_rfl
    exact ⟨N, g, hg⟩

/-- Contrapositive of Washington's Lemma 7.11: $\mu(F) \neq 0$ iff every finite-level group-ring
coefficient of $F$ belongs to $\mathfrak{m}$. -/
theorem muInvariant_ne_zero_iff_forall_levelCoordinate_mem
    (hp : (p : O) ∈ IsLocalRing.maximalIdeal O) (F : O⟦X⟧) :
    F.muInvariant ≠ 0 ↔
      ∀ (n : ℕ) (g : Multiplicative (ZMod (p ^ n))),
        (TauCeti.Iwasawa.levelCoordinate hp n F).coeff g ∈ IsLocalRing.maximalIdeal O := by
  rw [ne_eq, muInvariant_eq_zero_iff_exists_levelCoordinate_notMem hp F]
  push Not
  rfl

end WashingtonLemma

/-! ### 3. Same-Level and Cross-Level Unit-Weighted Difference Criteria -/

section DifferenceCriteria

variable {p : ℕ} [Fact p.Prime] {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [IsAdicComplete (IsLocalRing.maximalIdeal O) O] {hp : (p : O) ∈ IsLocalRing.maximalIdeal O}

/-- **Multi-level weighted linear-combination criterion for $\mu(F) = 0$.** -/
theorem muInvariant_eq_zero_of_sum_levelCoordinate_notMem {ι : Type*} {s : Finset ι} {F : O⟦X⟧}
    {n : ι → ℕ} {g : (i : ι) → Multiplicative (ZMod (p ^ n i))} {w : ι → O}
    (h : (∑ i ∈ s, w i * (TauCeti.Iwasawa.levelCoordinate hp (n i) F).coeff (g i)) ∉
      IsLocalRing.maximalIdeal O) :
    F.muInvariant = 0 := by
  by_contra hne
  have hall := (muInvariant_ne_zero_iff_forall_levelCoordinate_mem hp F).mp hne
  apply h
  refine Ideal.sum_mem _ fun i _ ↦ ?_
  exact Ideal.mul_mem_left _ (w i) (hall (n i) (g i))

/-- **Cross-level weighted difference criterion for $\mu(F) = 0$.** If
$u_1 c_{n_1, g_1}(F) - u_2 c_{n_2, g_2}(F) \notin \mathfrak{m}$ across two levels $n_1, n_2$, then
$\mu(F) = 0$. -/
theorem muInvariant_eq_zero_of_crossLevel_sub_notMem {F : O⟦X⟧} {n₁ n₂ : ℕ}
    {g₁ : Multiplicative (ZMod (p ^ n₁))} {g₂ : Multiplicative (ZMod (p ^ n₂))} {u₁ u₂ : O}
    (h : u₁ * (TauCeti.Iwasawa.levelCoordinate hp n₁ F).coeff g₁ -
      u₂ * (TauCeti.Iwasawa.levelCoordinate hp n₂ F).coeff g₂ ∉ IsLocalRing.maximalIdeal O) :
    F.muInvariant = 0 := by
  by_contra hne
  have hall := (muInvariant_ne_zero_iff_forall_levelCoordinate_mem hp F).mp hne
  apply h
  exact Ideal.sub_mem _
    (Ideal.mul_mem_left _ u₁ (hall n₁ g₁))
    (Ideal.mul_mem_left _ u₂ (hall n₂ g₂))

/-- **Same-level weighted difference criterion for $\mu(F) = 0$.** -/
theorem muInvariant_eq_zero_of_weighted_sub_notMem {F : O⟦X⟧} {n : ℕ}
    {g₁ g₂ : Multiplicative (ZMod (p ^ n))} {u₁ u₂ : O}
    (h : u₁ * (TauCeti.Iwasawa.levelCoordinate hp n F).coeff g₁ -
      u₂ * (TauCeti.Iwasawa.levelCoordinate hp n F).coeff g₂ ∉ IsLocalRing.maximalIdeal O) :
    F.muInvariant = 0 :=
  muInvariant_eq_zero_of_crossLevel_sub_notMem h

/-- **Same-level unweighted difference criterion for $\mu(F) = 0$.** -/
theorem muInvariant_eq_zero_of_sub_levelCoordinate_notMem {F : O⟦X⟧} {n : ℕ}
    {g₁ g₂ : Multiplicative (ZMod (p ^ n))}
    (h : (TauCeti.Iwasawa.levelCoordinate hp n F).coeff g₁ -
      (TauCeti.Iwasawa.levelCoordinate hp n F).coeff g₂ ∉ IsLocalRing.maximalIdeal O) :
    F.muInvariant = 0 := by
  apply muInvariant_eq_zero_of_weighted_sub_notMem (p := p) (hp := hp) (u₁ := 1) (u₂ := 1)
    (g₁ := g₁) (g₂ := g₂)
  simpa only [one_mul] using h

/-- Residue-field reformulation of `muInvariant_eq_zero_of_crossLevel_sub_notMem`. -/
theorem muInvariant_eq_zero_of_residue_mul_ne {F : O⟦X⟧} {n₁ n₂ : ℕ}
    {g₁ : Multiplicative (ZMod (p ^ n₁))} {g₂ : Multiplicative (ZMod (p ^ n₂))} {u₁ u₂ : O}
    (h : IsLocalRing.residue O (u₁ * (TauCeti.Iwasawa.levelCoordinate hp n₁ F).coeff g₁) ≠
      IsLocalRing.residue O (u₂ * (TauCeti.Iwasawa.levelCoordinate hp n₂ F).coeff g₂)) :
    F.muInvariant = 0 := by
  apply muInvariant_eq_zero_of_crossLevel_sub_notMem (p := p) (hp := hp) (u₁ := u₁) (u₂ := u₂)
    (g₁ := g₁) (g₂ := g₂)
  rw [← IsLocalRing.residue_eq_zero_iff, map_sub, sub_eq_zero]
  exact h

private lemma finsupp_sum_apply {ι α M : Type*} [AddCommMonoid M] (s : Finset ι)
    (f : ι → α →₀ M) (a : α) :
    (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  refine Finset.cons_induction_on s (by simp) fun i t hi ih ↦ ?_
  rw [Finset.sum_cons, Finsupp.add_apply, ih, Finset.sum_cons]

private lemma sub_one_mul_eq_zero_of_const_coeff {K G : Type*} [CommRing K] [Group G] [Finite G]
    (σ : G) {x : MonoidAlgebra K G} (hconst : ∀ g₁ g₂ : G, x.coeff g₁ = x.coeff g₂) :
    (MonoidAlgebra.single σ (1 : K) - 1) * x = 0 := by
  classical
  have : Fintype G := Fintype.ofFinite G
  rw [sub_mul, one_mul, sub_eq_zero]
  ext g
  have hx_sum : x = ∑ h : G, MonoidAlgebra.single h (x.coeff h) := by
    ext m
    rw [MonoidAlgebra.coeff_sum, finsupp_sum_apply,
      Finset.sum_eq_single m (fun k _ hkm ↦ by
        rw [MonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne hkm.symm])
        (fun hm ↦ absurd (Finset.mem_univ m) hm),
      MonoidAlgebra.coeff_single, Finsupp.single_eq_same]
  have hmul : (MonoidAlgebra.single σ (1 : K) * x).coeff g = x.coeff (σ⁻¹ * g) := by
    conv_lhs => rw [hx_sum]
    rw [Finset.mul_sum, MonoidAlgebra.coeff_sum, finsupp_sum_apply,
      Finset.sum_eq_single (σ⁻¹ * g) (fun h _ hne ↦ by
        rw [MonoidAlgebra.single_mul_single, one_mul, MonoidAlgebra.coeff_single]
        exact Finsupp.single_eq_of_ne fun heq ↦ hne (eq_inv_mul_iff_mul_eq.mpr heq.symm))
        (fun hmem ↦ absurd (Finset.mem_univ _) hmem),
      MonoidAlgebra.single_mul_single, one_mul, mul_inv_cancel_left,
      MonoidAlgebra.coeff_single, Finsupp.single_eq_same]
  rw [hmul]
  exact hconst (σ⁻¹ * g) g

include hp in
/-- **Same-level difference equivalence.** Over a complete discrete valuation ring $\mathcal{O}$
with $(p : \mathcal{O}) \in \mathfrak{m}$, $\mu(F) = 0$ holds if and only if at some level $n$ two
group-ring coefficients of `levelCoordinate hp n F` differ by a unit of $\mathcal{O}$. -/
theorem muInvariant_eq_zero_iff_exists_sub_notMem (F : O⟦X⟧) :
    F.muInvariant = 0 ↔
      ∃ (n : ℕ) (g₁ g₂ : Multiplicative (ZMod (p ^ n))),
        (TauCeti.Iwasawa.levelCoordinate hp n F).coeff g₁ -
          (TauCeti.Iwasawa.levelCoordinate hp n F).coeff g₂ ∉ IsLocalRing.maximalIdeal O := by
  constructor
  · intro hF
    let j := F.lambdaInvariant
    have hj_notMem : PowerSeries.coeff j F ∉ IsLocalRing.maximalIdeal O :=
      coeff_lambdaInvariant_notMem_of_mu_eq_zero hF
    let n := j + 2
    have hlt_pow : j + 1 < p ^ n := by
      have hlt2 : j + 2 < 2 ^ (j + 2) := Nat.lt_pow_self (by norm_num : 1 < 2)
      have h1 : j + 1 < 2 ^ (j + 2) := by omega
      exact lt_of_lt_of_le h1 (Nat.pow_le_pow_left (Fact.out : p.Prime).two_le (j + 2))
    by_contra! hall
    let C := Multiplicative (ZMod (p ^ n))
    let x := resLevelCoordinate hp n F
    have hconst : ∀ g₁ g₂ : C, x.coeff g₁ = x.coeff g₂ := by
      intro g₁ g₂
      rw [coeff_resLevelCoordinate, coeff_resLevelCoordinate, ← sub_eq_zero, ← map_sub,
        IsLocalRing.residue_eq_zero_iff]
      exact hall n g₁ g₂
    have hXF_zero : resLevelCoordinate hp n (PowerSeries.X * F) = 0 := by
      rw [map_mul, resLevelCoordinate_X]
      exact sub_one_mul_eq_zero_of_const_coeff (Multiplicative.ofAdd (1 : ZMod (p ^ n))) hconst
    have hcoeff_mem :=
      (resLevelCoordinate_eq_zero_iff_lt_coeff_mem hp n (PowerSeries.X * F)).mp hXF_zero
        (j + 1) hlt_pow
    rw [PowerSeries.coeff_succ_X_mul] at hcoeff_mem
    exact hj_notMem hcoeff_mem
  · rintro ⟨n, g₁, g₂, hsub⟩
    exact muInvariant_eq_zero_of_sub_levelCoordinate_notMem hsub

end DifferenceCriteria

/-! ### 4. Module-Theoretic `TauCeti.Iwasawa.muInvariant` and Linear Coinvariant Growth -/

section ModuleAndGrowthBridges

section DVRQuotient

variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]

/-- **Cyclic quotient $\mu = 0$ bridge.** When `F.muInvariant = 0`, the cyclic Iwasawa module
$\mathcal{O}[\![ X ]\!] / (F)$ satisfies `TauCeti.Iwasawa.muInvariant = 0`. -/
theorem iwasawaMuInvariant_quotient_span_eq_zero {F : O⟦X⟧} (hF : F.muInvariant = 0) :
    TauCeti.Iwasawa.muInvariant O (O⟦X⟧ ⧸ Ideal.span {F}) = 0 := by
  apply TauCeti.Iwasawa.muInvariant_quotient_eq_zero
  intro hle
  have hmem : F ∈ (TauCeti.Iwasawa.verticalPrime O).asIdeal :=
    hle (Ideal.mem_span_singleton_self F)
  exact (muInvariant_eq_zero_iff_notMem_verticalPrime F).mp hF hmem

private lemma exact_mul_quotient_span {R : Type*} [CommRing R] [IsDomain R] {a b : R}
    (ha : a ≠ 0) :
    ∃ (ι : (R ⧸ Ideal.span {b}) →ₗ[R] (R ⧸ Ideal.span {a * b}))
      (π : (R ⧸ Ideal.span {a * b}) →ₗ[R] (R ⧸ Ideal.span {a})),
      Function.Exact ι π ∧ Function.Injective ι ∧ Function.Surjective π := by
  have hle_mul : Ideal.span {b} ≤ Submodule.comap (LinearMap.mulLeft R a) (Ideal.span {a * b}) := by
    rw [Ideal.span_singleton_le_iff_mem, Submodule.mem_comap, LinearMap.mulLeft_apply,
      Ideal.mem_span_singleton]
  let ι : (R ⧸ Ideal.span {b}) →ₗ[R] (R ⧸ Ideal.span {a * b}) :=
    Submodule.mapQ (Ideal.span {b}) (Ideal.span {a * b}) (LinearMap.mulLeft R a) hle_mul
  have hle_dvd : Ideal.span {a * b} ≤ Ideal.span {a} :=
    Ideal.span_singleton_le_span_singleton.mpr (dvd_mul_right a b)
  let π : (R ⧸ Ideal.span {a * b}) →ₗ[R] (R ⧸ Ideal.span {a}) := Submodule.factor hle_dvd
  have hinj : Function.Injective ι := by
    rw [← LinearMap.ker_eq_bot, Submodule.ker_mapQ, eq_bot_iff]
    intro q hq
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    rw [Submodule.mem_map] at hq
    obtain ⟨y, hy, hyx⟩ := hq
    have hxy : y - x ∈ Ideal.span {b} := (Submodule.Quotient.eq _).mp hyx
    rw [Submodule.mem_comap, LinearMap.mulLeft_apply, Ideal.mem_span_singleton] at hy
    obtain ⟨z, hz⟩ := hy
    rw [mul_assoc] at hz
    have hy_mem : y ∈ Ideal.span {b} := Ideal.mem_span_singleton.mpr ⟨z, mul_left_cancel₀ ha hz⟩
    have hx_mem : x ∈ Ideal.span {b} := by
      have hxeq : x = y - (y - x) := by ring
      rw [hxeq]
      exact Ideal.sub_mem _ hy_mem hxy
    rw [Submodule.mem_bot, Submodule.Quotient.mk_eq_zero]
    exact hx_mem
  have hsurj : Function.Surjective π := Submodule.factor_surjective hle_dvd
  have hexact : Function.Exact ι π := by
    intro q
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    change Submodule.Quotient.mk x = (0 : R ⧸ Ideal.span {a}) ↔ ∃ w, ι w = Submodule.Quotient.mk x
    rw [Submodule.Quotient.mk_eq_zero, Ideal.mem_span_singleton]
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨Submodule.Quotient.mk y, rfl⟩
    · rintro ⟨w, hw⟩
      obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ w
      have hsub : a * y - x ∈ Ideal.span {a * b} := (Submodule.Quotient.eq _).mp hw
      have ha_mem : a * y - x ∈ Ideal.span {a} := hle_dvd hsub
      rw [Ideal.mem_span_singleton] at ha_mem
      obtain ⟨z, hz⟩ := ha_mem
      refine ⟨y - z, ?_⟩
      linear_combination -hz
  exact ⟨ι, π, hexact, hinj, hsurj⟩

/-- **Exact cyclic quotient bridge.** For every $F \in \mathcal{O}[\![ X ]\!]$,
`TauCeti.Iwasawa.muInvariant O (O⟦X⟧ ⧸ Ideal.span {F})` equals `F.muInvariant.toNat`. -/
theorem iwasawaMuInvariant_quotient_span_eq_toNat (F : O⟦X⟧) :
    TauCeti.Iwasawa.muInvariant O (O⟦X⟧ ⧸ Ideal.span {F}) = F.muInvariant.toNat := by
  by_cases hF0 : F = 0
  · subst hF0
    rw [PowerSeries.muInvariant_zero, ENat.toNat_top, Ideal.span_singleton_eq_bot.mpr rfl]
    let e : (O⟦X⟧ ⧸ (⊥ : Ideal O⟦X⟧)) ≃ₗ[O⟦X⟧] O⟦X⟧ := Submodule.quotEquivOfEqBot ⊥ rfl
    rw [e.muInvariant_eq]
    exact TauCeti.Iwasawa.muInvariant_eq_zero_of_isTorsionFree
  · obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
    obtain ⟨m, G, hm, hG0, rfl⟩ := PowerSeries.exists_eq_C_pow_mul hϖ hF0
    rw [hm, ENat.toNat_natCast]
    have ha0 : (PowerSeries.C (ϖ ^ m) : O⟦X⟧) ≠ 0 :=
      (map_ne_zero_iff PowerSeries.C PowerSeries.C_injective).mpr (pow_ne_zero m hϖ.ne_zero)
    have hb0 : G ≠ 0 := by
      intro hG
      rw [hG, PowerSeries.muInvariant_zero] at hG0
      exact ENat.top_ne_zero hG0
    have htors : Module.IsTorsion O⟦X⟧ (O⟦X⟧ ⧸ Ideal.span {PowerSeries.C (ϖ ^ m) * G}) :=
      Ideal.isTorsion_quotient_of_mem (Ideal.mem_span_singleton_self _)
        (mem_nonZeroDivisors_of_ne_zero (mul_ne_zero ha0 hb0))
    obtain ⟨ι, π, hexact, hinj, hsurj⟩ := exact_mul_quotient_span (b := G) ha0
    rw [TauCeti.Iwasawa.muInvariant_eq_add_of_exact htors hexact hinj hsurj,
      iwasawaMuInvariant_quotient_span_eq_zero hG0,
      TauCeti.Iwasawa.muInvariant_quotient_span_C_pow hϖ m, zero_add]

/-- For every nonzero $F \in \mathcal{O}[\![ X ]\!]$,
`(TauCeti.Iwasawa.muInvariant O (O⟦X⟧ ⧸ Ideal.span {F}) : ℕ∞) = F.muInvariant`. -/
theorem coe_iwasawaMuInvariant_quotient_span {F : O⟦X⟧} (hF : F ≠ 0) :
    (TauCeti.Iwasawa.muInvariant O (O⟦X⟧ ⧸ Ideal.span {F}) : ℕ∞) = F.muInvariant := by
  rw [iwasawaMuInvariant_quotient_span_eq_toNat F]
  exact ENat.natCast_toNat (PowerSeries.muInvariant_eq_top_iff.not.mpr hF)

/-- For every nonzero $F \in \mathcal{O}[\![ X ]\!]$, the module-theoretic
$\mu$-invariant of $\mathcal{O}[\![ X ]\!] / (F)$ vanishes iff `F.muInvariant = 0`. -/
theorem iwasawaMuInvariant_quotient_span_eq_zero_iff {F : O⟦X⟧} (hF : F ≠ 0) :
    TauCeti.Iwasawa.muInvariant O (O⟦X⟧ ⧸ Ideal.span {F}) = 0 ↔ F.muInvariant = 0 := by
  rw [← coe_iwasawaMuInvariant_quotient_span hF, Nat.cast_eq_zero]

/-- On a finite product of cyclic quotients, `TauCeti.Iwasawa.muInvariant` equals
$\sum_i \mathrm{toNat}(\mu(F_i))$. -/
theorem iwasawaMuInvariant_pi_quotient_span_eq_sum {ι : Type*} [Fintype ι] (F : ι → O⟦X⟧) :
    TauCeti.Iwasawa.muInvariant O (∀ i, O⟦X⟧ ⧸ Ideal.span {F i}) =
      ∑ i, (F i).muInvariant.toNat := by
  rw [TauCeti.Iwasawa.muInvariant_pi]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact iwasawaMuInvariant_quotient_span_eq_toNat (F i)

/-- **Finite-product cyclic quotient $\mu = 0$ bridge.** If `(F i).muInvariant = 0` for all $i$,
then $\prod_i \mathcal{O}[\![ X ]\!] / (F_i)$ has `TauCeti.Iwasawa.muInvariant = 0`. -/
theorem iwasawaMuInvariant_pi_quotient_span_eq_zero {ι : Type*} [Finite ι] (F : ι → O⟦X⟧)
    (hF : ∀ i, (F i).muInvariant = 0) :
    TauCeti.Iwasawa.muInvariant O (∀ i, O⟦X⟧ ⧸ Ideal.span {F i}) = 0 := by
  have : Fintype ι := Fintype.ofFinite ι
  rw [TauCeti.Iwasawa.muInvariant_pi]
  exact Finset.sum_eq_zero fun i _ ↦ iwasawaMuInvariant_quotient_span_eq_zero (hF i)

/-- For nonzero $F_i$ ($i \in \iota$), $\prod_i \mathcal{O}[\![ X ]\!] / (F_i)$ has
`TauCeti.Iwasawa.muInvariant = 0` iff `(F i).muInvariant = 0` for all $i$. -/
theorem iwasawaMuInvariant_pi_quotient_span_eq_zero_iff {ι : Type*} [Finite ι] {F : ι → O⟦X⟧}
    (hF : ∀ i, F i ≠ 0) :
    TauCeti.Iwasawa.muInvariant O (∀ i, O⟦X⟧ ⧸ Ideal.span {F i}) = 0 ↔
      ∀ i, (F i).muInvariant = 0 := by
  have : Fintype ι := Fintype.ofFinite ι
  rw [TauCeti.Iwasawa.muInvariant_pi, Finset.sum_eq_zero_iff]
  constructor
  · intro hall i
    exact (iwasawaMuInvariant_quotient_span_eq_zero_iff (hF i)).mp (hall i (Finset.mem_univ i))
  · intro hall i _
    exact iwasawaMuInvariant_quotient_span_eq_zero (hall i)

end DVRQuotient

section LinearCoinvariantGrowth

variable {p : ℕ} [Fact p.Prime] {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [CharZero O] [IsAdicComplete (IsLocalRing.maximalIdeal O) O] [Finite (IsLocalRing.ResidueField O)]
  [CharP (IsLocalRing.ResidueField O) p]

/-- **Unconditional relative linear growth for $\mu = 0$ torsion modules.** When
`TauCeti.Iwasawa.muInvariant O M = 0`, the relative layer valuations
$v_p(\lvert M / \nu_{p, n_0, N + k} M \rvert)$ grow purely linearly as $\mathrm{lam} \cdot k +
\nu_0$. -/
theorem exists_linear_val_nuSeries_of_mu_eq_zero {M : Type*} [AddCommGroup M] [Module O⟦X⟧ M]
    [Module.Finite O⟦X⟧ M] (hM : Module.IsTorsion O⟦X⟧ M)
    (hμ : TauCeti.Iwasawa.muInvariant O M = 0) :
    ∃ (lam nu₀ n₀ N : ℕ), n₀ ≤ N ∧ ∀ k : ℕ,
      Finite (QuotSMulTop (Iwasawa.nuSeries p O n₀ (N + k)) M) ∧
      padicValNat p (Nat.card (QuotSMulTop (Iwasawa.nuSeries p O n₀ (N + k)) M)) =
        lam * k + nu₀ := by
  obtain ⟨n₀, N, hn₀, hN⟩ := Iwasawa.exists_natCard_quotSMulTop_nuSeries (p := p) hM
  let C_N := Nat.card (QuotSMulTop (Iwasawa.nuSeries p O n₀ N) M)
  have hCN_fin : Finite (QuotSMulTop (Iwasawa.nuSeries p O n₀ N) M) := (hN N le_rfl).1
  have hCN_pos : 0 < C_N := Nat.card_pos
  let f := Iwasawa.residueDegree p O
  let e := Iwasawa.ramificationIndex p O
  let l := TauCeti.Iwasawa.lambdaInvariant O M
  refine ⟨f * e * l, padicValNat p C_N, n₀, N, hn₀, fun k ↦ ?_⟩
  obtain ⟨hfin_k, hcard_k⟩ := hN (N + k) (Nat.le_add_right N k)
  refine ⟨hfin_k, ?_⟩
  rw [hμ, zero_mul, zero_add, Nat.add_sub_cancel_left,
    Iwasawa.natCard_residueField_eq_pow_residueDegree p O, ← pow_mul, mul_comm C_N] at hcard_k
  rw [hcard_k, Nat.padicValNat_def,
    multiplicity_base_pow_mul (Fact.out : p.Prime).one_lt hCN_pos.ne', ← Nat.padicValNat_def]
  ring

/-- **Purely linear coinvariant $p$-adic valuation growth in $\mathbb{Z}$ for $\mu = 0$ modules.**
Under finite layer coinvariants and `TauCeti.Iwasawa.muInvariant O M = 0`,
$v_p(\lvert M / \omega_{p, n} M \rvert) = \mathrm{lam} \cdot n + \nu$ for $n \ge N$, with zero
$p^n$ exponential term. -/
theorem exists_linear_val_omegaSeries_of_mu_eq_zero {M : Type*} [AddCommGroup M] [Module O⟦X⟧ M]
    [Module.Finite O⟦X⟧ M] (hfin : ∀ n : ℕ, Finite (QuotSMulTop (Iwasawa.omegaSeries p O n) M))
    (hμ : TauCeti.Iwasawa.muInvariant O M = 0) :
    ∃ (lam N : ℕ) (ν : ℤ), ∀ n ≥ N,
      0 < Nat.card (QuotSMulTop (Iwasawa.omegaSeries p O n) M) ∧
      (padicValNat p (Nat.card (QuotSMulTop (Iwasawa.omegaSeries p O n) M)) : ℤ) =
        (lam : ℤ) * (n : ℤ) + ν := by
  obtain ⟨N, ν, hN⟩ := Iwasawa.exists_padicValNat_natCard_quotSMulTop_omegaSeries hfin
  let lam := Iwasawa.residueDegree p O * Iwasawa.ramificationIndex p O *
    TauCeti.Iwasawa.lambdaInvariant O M
  refine ⟨lam, N, ν, fun n hn ↦ ?_⟩
  obtain ⟨hpos, hval⟩ := hN n hn
  refine ⟨hpos, ?_⟩
  rw [hval, hμ, Nat.cast_zero, mul_zero, zero_mul, zero_add]
  push_cast [lam]
  ring

/-- **Purely linear shifted coinvariant valuation growth in $\mathbb{N}$ for $\mu = 0$ modules.** -/
theorem exists_shifted_linear_val_omegaSeries {M : Type*} [AddCommGroup M] [Module O⟦X⟧ M]
    [Module.Finite O⟦X⟧ M] (hfin : ∀ n : ℕ, Finite (QuotSMulTop (Iwasawa.omegaSeries p O n) M))
    (hμ : TauCeti.Iwasawa.muInvariant O M = 0) :
    ∃ (lam nu₀ N : ℕ), ∀ k : ℕ,
      padicValNat p (Nat.card (QuotSMulTop (Iwasawa.omegaSeries p O (N + k)) M)) =
        lam * k + nu₀ := by
  obtain ⟨_, N, hN⟩ := Iwasawa.exists_natCard_quotSMulTop_omegaSeries hfin
  let C_N := Nat.card (QuotSMulTop (Iwasawa.omegaSeries p O N) M)
  have hCN_fin : Finite (QuotSMulTop (Iwasawa.omegaSeries p O N) M) := hfin N
  have hCN_pos : 0 < C_N := Nat.card_pos
  let lam := Iwasawa.residueDegree p O * Iwasawa.ramificationIndex p O *
    TauCeti.Iwasawa.lambdaInvariant O M
  refine ⟨lam, padicValNat p C_N, N, fun k ↦ ?_⟩
  have hcard := hN (N + k) (Nat.le_add_right N k)
  rw [hμ, zero_mul, zero_add, Nat.add_sub_cancel_left,
    Iwasawa.natCard_residueField_eq_pow_residueDegree p O, ← pow_mul, mul_comm C_N] at hcard
  rw [hcard, Nat.padicValNat_def,
    multiplicity_base_pow_mul (Fact.out : p.Prime).one_lt hCN_pos.ne', ← Nat.padicValNat_def]
  dsimp only [lam]
  ring

/-- **Equivalence between $\mu_{\mathcal{O}}(M) = 0$ and purely linear coinvariant valuation
growth.** -/
theorem muInvariant_eq_zero_iff_linear_val_omegaSeries {M : Type*} [AddCommGroup M]
    [Module O⟦X⟧ M] [Module.Finite O⟦X⟧ M]
    (hfin : ∀ n : ℕ, Finite (QuotSMulTop (Iwasawa.omegaSeries p O n) M)) :
    TauCeti.Iwasawa.muInvariant O M = 0 ↔
      ∃ (lam N : ℕ) (ν : ℤ), ∀ n ≥ N,
        (padicValNat p (Nat.card (QuotSMulTop (Iwasawa.omegaSeries p O n) M)) : ℤ) =
          (lam : ℤ) * (n : ℤ) + ν := by
  constructor
  · intro hμ
    obtain ⟨lam, N, ν, hN⟩ := exists_linear_val_omegaSeries_of_mu_eq_zero hfin hμ
    exact ⟨lam, N, ν, fun n hn ↦ (hN n hn).2⟩
  · rintro ⟨lam, N₁, ν₁, hlin⟩
    obtain ⟨N₂, ν₂, hiw⟩ := Iwasawa.exists_padicValNat_natCard_quotSMulTop_omegaSeries hfin
    have heq_all : ∀ n ≥ max N₁ N₂,
        (0 : ℤ) * (p : ℤ) ^ n + (lam : ℤ) * (n : ℤ) + ν₁ =
          ((Iwasawa.residueDegree p O : ℤ) * (TauCeti.Iwasawa.muInvariant O M : ℤ)) *
              (p : ℤ) ^ n +
            ((Iwasawa.residueDegree p O : ℤ) * (Iwasawa.ramificationIndex p O : ℤ) *
                (TauCeti.Iwasawa.lambdaInvariant O M : ℤ)) * (n : ℤ) + ν₂ := by
      intro n hn
      rw [zero_mul, zero_add, ← hlin n (le_trans (le_max_left N₁ N₂) hn),
        (hiw n (le_trans (le_max_right N₁ N₂) hn)).2]
    have huniq :=
      (Iwasawa.eq_of_forall_ge_pow_mul_add_mul_add_eq (Fact.out : p.Prime).two_le heq_all).1
    have hf_pos : (0 : ℤ) < (Iwasawa.residueDegree p O : ℤ) :=
      Nat.cast_pos.mpr (Iwasawa.residueDegree_pos p O)
    have hμZ : (TauCeti.Iwasawa.muInvariant O M : ℤ) = 0 :=
      (mul_eq_zero.mp huniq.symm).resolve_left hf_pos.ne'
    exact Nat.cast_eq_zero.mp hμZ

/-- **Unconditional relative linear growth for finite products of $\mu = 0$ cyclic quotients.** If
`(F i).muInvariant = 0` for all $i \in \iota$, then $\prod_i \mathcal{O}[\![ X ]\!] /
(F_i)$ is torsion with $\mu = 0$ and purely linear relative layer valuations. -/
theorem exists_linear_val_nuSeries_pi_quotient_span {ι : Type*} [Finite ι] (F : ι → O⟦X⟧)
    (hF : ∀ i, (F i).muInvariant = 0) :
    Module.IsTorsion O⟦X⟧ (∀ i, O⟦X⟧ ⧸ Ideal.span {F i}) ∧
      TauCeti.Iwasawa.muInvariant O (∀ i, O⟦X⟧ ⧸ Ideal.span {F i}) = 0 ∧
      ∃ (lam nu₀ n₀ N : ℕ), n₀ ≤ N ∧ ∀ k : ℕ,
        Finite (QuotSMulTop (Iwasawa.nuSeries p O n₀ (N + k))
          (∀ i, O⟦X⟧ ⧸ Ideal.span {F i})) ∧
        padicValNat p (Nat.card (QuotSMulTop (Iwasawa.nuSeries p O n₀ (N + k))
          (∀ i, O⟦X⟧ ⧸ Ideal.span {F i}))) = lam * k + nu₀ := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  have hne : ∀ i, F i ≠ 0 := by
    intro i h0
    have htop : (F i).muInvariant = ⊤ := PowerSeries.muInvariant_eq_top_iff.mpr h0
    rw [hF i] at htop
    exact ENat.zero_ne_top htop
  have htors : Module.IsTorsion O⟦X⟧ (∀ i, O⟦X⟧ ⧸ Ideal.span {F i}) := by
    intro x
    refine ⟨⟨∏ i, F i, mem_nonZeroDivisors_of_ne_zero
      (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hne i)⟩, ?_⟩
    funext i
    change (∏ j, F j) • x i = 0
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), mul_smul]
    obtain ⟨y, hy⟩ := Submodule.Quotient.mk_surjective _ (x i)
    rw [← hy, ← Submodule.Quotient.mk_smul, smul_eq_mul]
    have hzero : (Submodule.Quotient.mk (F i * y) : O⟦X⟧ ⧸ Ideal.span {F i}) = 0 := by
      rw [Submodule.Quotient.mk_eq_zero, Ideal.mem_span_singleton]
      exact dvd_mul_right (F i) y
    rw [hzero, smul_zero]
  have hμ : TauCeti.Iwasawa.muInvariant O (∀ i, O⟦X⟧ ⧸ Ideal.span {F i}) = 0 :=
    iwasawaMuInvariant_pi_quotient_span_eq_zero F hF
  exact ⟨htors, hμ, exists_linear_val_nuSeries_of_mu_eq_zero htors hμ⟩

/-- **Purely linear full coinvariant valuation growth for finite products of $\mu = 0$ cyclic
quotients.** -/
theorem exists_linear_val_omegaSeries_pi_quotient_span {ι : Type*} [Finite ι] (F : ι → O⟦X⟧)
    (hF : ∀ i, (F i).muInvariant = 0)
    (hfin : ∀ n : ℕ, Finite (QuotSMulTop (Iwasawa.omegaSeries p O n)
      (∀ i, O⟦X⟧ ⧸ Ideal.span {F i}))) :
    (∃ (lam nu₀ N : ℕ), ∀ k : ℕ,
      padicValNat p (Nat.card (QuotSMulTop (Iwasawa.omegaSeries p O (N + k))
        (∀ i, O⟦X⟧ ⧸ Ideal.span {F i}))) = lam * k + nu₀) ∧
    (∃ (lam N : ℕ) (ν : ℤ), ∀ n ≥ N,
      0 < Nat.card (QuotSMulTop (Iwasawa.omegaSeries p O n) (∀ i, O⟦X⟧ ⧸ Ideal.span {F i})) ∧
      (padicValNat p (Nat.card (QuotSMulTop (Iwasawa.omegaSeries p O n)
        (∀ i, O⟦X⟧ ⧸ Ideal.span {F i}))) : ℤ) = (lam : ℤ) * (n : ℤ) + ν) := by
  have : Fintype ι := Fintype.ofFinite ι
  have hμ : TauCeti.Iwasawa.muInvariant O (∀ i, O⟦X⟧ ⧸ Ideal.span {F i}) = 0 :=
    iwasawaMuInvariant_pi_quotient_span_eq_zero F hF
  exact ⟨exists_shifted_linear_val_omegaSeries hfin hμ,
    exists_linear_val_omegaSeries_of_mu_eq_zero hfin hμ⟩

end LinearCoinvariantGrowth

end ModuleAndGrowthBridges

/-! ### 5. Concrete `p`-Adic Witnesses and Sharpness Counterexamples -/

section PadicWitnesses

private lemma isDistinguishedAt_X_add_C_p (p : ℕ) [Fact p.Prime] :
    (Polynomial.X + Polynomial.C (p : ℤ_[p])).IsDistinguishedAt
      (IsLocalRing.maximalIdeal ℤ_[p]) := by
  refine ⟨⟨fun {k} hk ↦ ?_⟩, Polynomial.monic_X_add_C (p : ℤ_[p])⟩
  rw [Polynomial.natDegree_X_add_C, Nat.lt_one_iff] at hk
  subst hk
  rw [Polynomial.coeff_add, Polynomial.coeff_X_zero, Polynomial.coeff_C_zero, zero_add]
  exact (IsLocalRing.mem_maximalIdeal _).mpr (PadicInt.p_nonunit (p := p))

private lemma levelCoordinate_C_p_add_X_diff {p m : ℕ} [Fact p.Prime]
    (hp : (p : ℤ_[p]) ∈ IsLocalRing.maximalIdeal ℤ_[p]) (hm : 3 ≤ p ^ m) :
    (TauCeti.Iwasawa.levelCoordinate hp m (PowerSeries.C (p : ℤ_[p]) + PowerSeries.X)).coeff
        (Multiplicative.ofAdd 1) -
      (TauCeti.Iwasawa.levelCoordinate hp m (PowerSeries.C (p : ℤ_[p]) + PowerSeries.X)).coeff
        (Multiplicative.ofAdd 2) = 1 := by
  have h01 : (1 : Multiplicative (ZMod (p ^ m))) ≠ Multiplicative.ofAdd (1 : ZMod (p ^ m)) := by
    intro heq
    have hz : ((1 : ℕ) : ZMod (p ^ m)) = 0 := by
      simpa using (Multiplicative.ofAdd.injective heq).symm
    have hle1 : p ^ m ≤ 1 := Nat.le_of_dvd Nat.one_pos ((ZMod.natCast_eq_zero_iff 1 (p ^ m)).mp hz)
    omega
  have h02 : (1 : Multiplicative (ZMod (p ^ m))) ≠ Multiplicative.ofAdd (2 : ZMod (p ^ m)) := by
    intro heq
    have hz : ((2 : ℕ) : ZMod (p ^ m)) = 0 := by
      simpa using (Multiplicative.ofAdd.injective heq).symm
    have hle2 : p ^ m ≤ 2 :=
      Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff 2 (p ^ m)).mp hz)
    omega
  have h12 : Multiplicative.ofAdd (1 : ZMod (p ^ m)) ≠
      Multiplicative.ofAdd (2 : ZMod (p ^ m)) := by
    intro heq
    have hz : ((1 : ℕ) : ZMod (p ^ m)) = 0 := by
      have h12z : (1 : ZMod (p ^ m)) = 2 := Multiplicative.ofAdd.injective heq
      have hsub : (2 : ZMod (p ^ m)) - 1 = 0 := sub_eq_zero.mpr h12z.symm
      have h21 : (2 : ZMod (p ^ m)) - 1 = ((1 : ℕ) : ZMod (p ^ m)) := by norm_num
      exact h21 ▸ hsub
    have hle1 : p ^ m ≤ 1 := Nat.le_of_dvd Nat.one_pos ((ZMod.natCast_eq_zero_iff 1 (p ^ m)).mp hz)
    omega
  rw [map_add, TauCeti.Iwasawa.levelCoordinate_C, TauCeti.Iwasawa.levelCoordinate_X,
    MonoidAlgebra.one_def]
  simp only [MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_sub, MonoidAlgebra.coeff_single,
    Finsupp.add_apply, Finsupp.sub_apply]
  rw [Finsupp.single_eq_of_ne h01.symm, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne h01.symm, Finsupp.single_eq_of_ne h02.symm,
    Finsupp.single_eq_of_ne h12.symm, Finsupp.single_eq_of_ne h02.symm]
  ring

/-- **Concrete $\mu = 0$ Eisenstein witness $F = C(p) + X \in \mathbb{Z}_p[\![ X ]\!]$
for every prime $p$.** -/
theorem padicInt_C_p_add_X_mu_zero_witness (p : ℕ) [Fact p.Prime] :
    let hp : (p : ℤ_[p]) ∈ IsLocalRing.maximalIdeal ℤ_[p] :=
      (IsLocalRing.mem_maximalIdeal _).mpr (PadicInt.p_nonunit (p := p))
    let F : ℤ_[p]⟦X⟧ := PowerSeries.C (p : ℤ_[p]) + PowerSeries.X
    F.muInvariant = 0 ∧
      F.lambdaInvariant = 1 ∧
      (TauCeti.Iwasawa.levelCoordinate hp 2 F).coeff (Multiplicative.ofAdd 1) -
          (TauCeti.Iwasawa.levelCoordinate hp 2 F).coeff (Multiplicative.ofAdd 2) ∉
        IsLocalRing.maximalIdeal ℤ_[p] ∧
      TauCeti.Iwasawa.muInvariant ℤ_[p] (ℤ_[p]⟦X⟧ ⧸ Ideal.span {F}) = 0 ∧
      TauCeti.Iwasawa.lambdaInvariant ℤ_[p] (ℤ_[p]⟦X⟧ ⧸ Ideal.span {F}) = 1 := by
  intro hp F
  have hc0 : PowerSeries.coeff 0 F = (p : ℤ_[p]) := by
    rw [map_add, PowerSeries.coeff_zero_C, PowerSeries.coeff_zero_X, add_zero]
  have hc1 : PowerSeries.coeff 1 F = 1 := by
    change PowerSeries.coeff 1 (PowerSeries.C (p : ℤ_[p]) + PowerSeries.X) = 1
    rw [map_add, PowerSeries.coeff_C, PowerSeries.coeff_X]
    simp
  have h1_notMem : (1 : ℤ_[p]) ∉ IsLocalRing.maximalIdeal ℤ_[p] := by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not]
    exact isUnit_one
  have hmu : F.muInvariant = 0 :=
    (muInvariant_eq_zero_iff_exists_coeff_notMem F).mpr ⟨1, hc1 ▸ h1_notMem⟩
  have hlam : F.lambdaInvariant = 1 := by
    refine PowerSeries.lambdaInvariant_eq_iff.mpr ⟨?_, fun i hi ↦ ?_⟩
    · rw [hc1, hmu, IsDiscreteValuationRing.addVal_one]
    · rw [Nat.lt_one_iff] at hi
      subst hi
      rw [hc0, hmu, TauCeti.IsDiscreteValuationRing.addVal_eq_one_iff_irreducible.mpr
        PadicInt.irreducible_p]
      exact zero_lt_one
  have hp2 : 3 ≤ p ^ 2 := by
    have hp_two : 2 ≤ p := (Fact.out : p.Prime).two_le
    nlinarith
  have hdiff2 := levelCoordinate_C_p_add_X_diff hp hp2
  have hG_dist := isDistinguishedAt_X_add_C_p p
  have hG_irr : Irreducible (Polynomial.X + Polynomial.C (p : ℤ_[p])) := by
    rw [show Polynomial.X + Polynomial.C (p : ℤ_[p]) =
      Polynomial.X - Polynomial.C (-(p : ℤ_[p])) by rw [map_neg, sub_neg_eq_add]]
    exact Polynomial.irreducible_X_sub_C (-(p : ℤ_[p]))
  have hF_coe : F = ((Polynomial.X + Polynomial.C (p : ℤ_[p]) : ℤ_[p][X]) : ℤ_[p]⟦X⟧) := by
    change PowerSeries.C (p : ℤ_[p]) + PowerSeries.X = _
    rw [Polynomial.coe_add, Polynomial.coe_X, Polynomial.coe_C, add_comm]
  have hlam_mod : TauCeti.Iwasawa.lambdaInvariant ℤ_[p] (ℤ_[p]⟦X⟧ ⧸ Ideal.span {F}) = 1 := by
    have h1 := TauCeti.Iwasawa.lambdaInvariant_quotient_span_pow hG_dist hG_irr 1
    rw [pow_one, one_mul, Polynomial.natDegree_X_add_C, ← hF_coe] at h1
    exact h1
  exact ⟨hmu, hlam, hdiff2 ▸ h1_notMem, iwasawaMuInvariant_quotient_span_eq_zero hmu, hlam_mod⟩

/-- **Concrete odd-prime $\mu = 0$ witness $F = C(p) + X \in \mathbb{Z}_p[\![ X ]\!]$
with level-$1$ unit difference and exact linear coinvariant growth $v_p(\lvert M / \omega_{p, n} M
\rvert) = n + 1$.** -/
theorem padicInt_C_p_add_X_odd_growth_witness (p : ℕ) [Fact p.Prime] (hp_odd : Odd p) :
    let hp : (p : ℤ_[p]) ∈ IsLocalRing.maximalIdeal ℤ_[p] :=
      (IsLocalRing.mem_maximalIdeal _).mpr (PadicInt.p_nonunit (p := p))
    let F : ℤ_[p]⟦X⟧ := PowerSeries.C (p : ℤ_[p]) + PowerSeries.X
    let M := ℤ_[p]⟦X⟧ ⧸ Ideal.span {F}
    (TauCeti.Iwasawa.levelCoordinate hp 1 F).coeff (Multiplicative.ofAdd 1) -
        (TauCeti.Iwasawa.levelCoordinate hp 1 F).coeff (Multiplicative.ofAdd 2) ∉
      IsLocalRing.maximalIdeal ℤ_[p] ∧
      ∀ n : ℕ,
        Finite (QuotSMulTop (Iwasawa.omegaSeries p ℤ_[p] n) M) ∧
        Nat.card (QuotSMulTop (Iwasawa.omegaSeries p ℤ_[p] n) M) = p ^ (n + 1) ∧
        padicValNat p (Nat.card (QuotSMulTop (Iwasawa.omegaSeries p ℤ_[p] n) M)) = n + 1 := by
  intro hp F M
  have hp3 : 3 ≤ p := by
    have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
    obtain ⟨m, rfl⟩ := hp_odd
    omega
  have hp1_3 : 3 ≤ p ^ 1 := by
    rw [pow_one]
    exact hp3
  have h1_notMem : (1 : ℤ_[p]) ∉ IsLocalRing.maximalIdeal ℤ_[p] := by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not]
    exact isUnit_one
  have hdiff1 := levelCoordinate_C_p_add_X_diff hp hp1_3
  refine ⟨hdiff1 ▸ h1_notMem, fun n ↦ ?_⟩
  have hG := isDistinguishedAt_X_add_C_p p
  have H := hG.isWeierstrassFactorizationAt
  have hF_coe : F = ((Polynomial.X + Polynomial.C (p : ℤ_[p]) : ℤ_[p][X]) : ℤ_[p]⟦X⟧) := by
    change PowerSeries.C (p : ℤ_[p]) + PowerSeries.X = _
    rw [Polynomial.coe_add, Polynomial.coe_X, Polynomial.coe_C, add_comm]
  have hX_sub : Polynomial.X + Polynomial.C (p : ℤ_[p]) =
      Polynomial.X - Polynomial.C (-(p : ℤ_[p])) := by
    rw [map_neg, sub_neg_eq_add]
  have hodd_pn : Odd (p ^ n) := hp_odd.pow
  let mNat : ℕ := (p - 1) ^ p ^ n + 1
  have hm_pos : 0 < mNat := Nat.succ_pos _
  have hnorm : Algebra.norm ℤ_[p]
      (Ideal.Quotient.mk (Ideal.span {((Polynomial.X + Polynomial.C (p : ℤ_[p]) : ℤ_[p][X]) :
        ℤ_[p]⟦X⟧)}) (Iwasawa.omegaSeries p ℤ_[p] n)) = -((mNat : ℕ) : ℤ_[p]) := by
    rw [Iwasawa.omegaSeries_def, H.norm_mk_coe_eq_resultant, Iwasawa.omegaPoly_def,
      Polynomial.natDegree_X_add_C, hX_sub, Polynomial.resultant_X_sub_C_left _ _ _ le_rfl]
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_add,
      Polynomial.eval_one, Polynomial.eval_X]
    have h1p : (1 : ℤ_[p]) + -(p : ℤ_[p]) = -(((p - 1 : ℕ) : ℤ_[p])) := by
      rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
      ring
    rw [h1p, hodd_pn.neg_pow]
    push_cast [mNat]
    ring
  have hval_m : padicValNat p mNat = n + 1 := by
    have hdvd_sum : p ∣ (p - 1) + 1 := by
      rw [Nat.sub_add_cancel (by omega : 1 ≤ p)]
    have hnot_dvd : ¬ p ∣ p - 1 := by
      intro hd
      have hd1 : p ∣ 1 := (Nat.dvd_add_right hd).mp hdvd_sum
      have hle1 : p ≤ 1 := Nat.le_of_dvd Nat.one_pos hd1
      omega
    have hem := Nat.emultiplicity_pow_add_pow (Fact.out : p.Prime) hp_odd hdvd_sum hnot_dvd hodd_pn
    rw [one_pow, Nat.sub_add_cancel (by omega : 1 ≤ p),
      (Fact.out : p.Prime).emultiplicity_self,
      emultiplicity_pow_self_of_prime (Nat.prime_iff.mp Fact.out)] at hem
    have hfin_m : FiniteMultiplicity p mNat :=
      Nat.finiteMultiplicity_iff.mpr ⟨(Fact.out : p.Prime).ne_one, hm_pos⟩
    have hmul_eq : (multiplicity p mNat : ℕ∞) = ((1 + n : ℕ) : ℕ∞) := by
      rw [← hfin_m.emultiplicity_eq_multiplicity]
      exact hem
    rw [Nat.padicValNat_def, ENat.natCast_inj.mp hmul_eq, add_comm]
  have hne : -((mNat : ℕ) : ℤ_[p]) ≠ 0 := neg_ne_zero.mpr (Nat.cast_ne_zero.mpr hm_pos.ne')
  have hspan_neg : Ideal.span {-((mNat : ℕ) : ℤ_[p])} = Ideal.span {((mNat : ℕ) : ℤ_[p])} :=
    Ideal.span_singleton_neg _
  have hcard : Nat.card (QuotSMulTop (Iwasawa.omegaSeries p ℤ_[p] n) M) = p ^ (n + 1) := by
    change Nat.card (QuotSMulTop (Iwasawa.omegaSeries p ℤ_[p] n)
      (ℤ_[p]⟦X⟧ ⧸ Ideal.span {F})) = p ^ (n + 1)
    rw [hF_coe, H.natCard_quotSMulTop (hnorm ▸ hne), hnorm, hspan_neg,
      PadicInt.natCard_quotient_span (Nat.cast_ne_zero.mpr hm_pos.ne'),
      PadicInt.valuation_natCast, hval_m]
  have hfin : Finite (QuotSMulTop (Iwasawa.omegaSeries p ℤ_[p] n) M) := by
    change Finite (QuotSMulTop (Iwasawa.omegaSeries p ℤ_[p] n) (ℤ_[p]⟦X⟧ ⧸ Ideal.span {F}))
    rw [hF_coe]
    exact (H.finite_quotSMulTop_iff (Iwasawa.omegaSeries p ℤ_[p] n)).mpr (hnorm ▸ hne)
  refine ⟨hfin, hcard, ?_⟩
  rw [hcard, Nat.padicValNat_def, multiplicity_base_pow (Fact.out : p.Prime).one_lt]

/-- **Sharpness counterexample: the $\mu = 1$ vertical-unit series $F = C(p)(1 + X) \in
\mathbb{Z}_p[\![ X ]\!]$.** -/
theorem padicInt_C_p_mul_one_add_X_counterexample (p : ℕ) [Fact p.Prime] :
    let hp : (p : ℤ_[p]) ∈ IsLocalRing.maximalIdeal ℤ_[p] :=
      (IsLocalRing.mem_maximalIdeal _).mpr (PadicInt.p_nonunit (p := p))
    let F : ℤ_[p]⟦X⟧ := PowerSeries.C (p : ℤ_[p]) * (1 + PowerSeries.X)
    let M := ℤ_[p]⟦X⟧ ⧸ Ideal.span {F}
    F ≠ 0 ∧
      F.muInvariant = 1 ∧
      (∀ (n : ℕ) (g : Multiplicative (ZMod (p ^ n))),
        (TauCeti.Iwasawa.levelCoordinate hp n F).coeff g ∈ IsLocalRing.maximalIdeal ℤ_[p]) ∧
      TauCeti.Iwasawa.muInvariant ℤ_[p] M = 1 ∧
      (∀ n : ℕ, padicValNat p (Nat.card (QuotSMulTop (Iwasawa.omegaSeries p ℤ_[p] n) M)) =
        p ^ n) ∧
      ¬ ∃ (lam N : ℕ) (ν : ℤ), ∀ n ≥ N,
        (padicValNat p (Nat.card (QuotSMulTop (Iwasawa.omegaSeries p ℤ_[p] n) M)) : ℤ) =
          (lam : ℤ) * (n : ℤ) + ν := by
  intro hp F M
  have hp_ne : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hF_ne : F ≠ 0 := by
    intro h0
    have hc := congrArg (PowerSeries.coeff 0) h0
    simp only [F, PowerSeries.coeff_C_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      map_add, map_one, PowerSeries.constantCoeff_X, add_zero, mul_one, map_zero] at hc
    exact hp_ne hc
  have hmu : F.muInvariant = 1 := by
    rw [PowerSeries.muInvariant_C_mul,
      PowerSeries.muInvariant_eq_zero_of_isUnit (isUnit_one_add_X (O := ℤ_[p])), add_zero,
      TauCeti.IsDiscreteValuationRing.addVal_eq_one_iff_irreducible.mpr PadicInt.irreducible_p]
  have hmu_ne : F.muInvariant ≠ 0 := by
    rw [hmu]
    exact one_ne_zero
  have hall := (muInvariant_ne_zero_iff_forall_levelCoordinate_mem hp F).mp hmu_ne
  have hspan : Ideal.span {F} = Ideal.span {PowerSeries.C (p : ℤ_[p])} :=
    Ideal.span_singleton_mul_right_unit (isUnit_one_add_X (O := ℤ_[p])) (PowerSeries.C (p : ℤ_[p]))
  let eM : M ≃ₗ[ℤ_[p]⟦X⟧] (ℤ_[p]⟦X⟧ ⧸ Ideal.span {PowerSeries.C (p : ℤ_[p])}) :=
    Submodule.quotEquivOfEq _ _ hspan
  obtain ⟨_, _, hmu_vert, _, hgrowth_vert⟩ := Iwasawa.padicInt_vertical_growth_witness p
  have hmu_M : TauCeti.Iwasawa.muInvariant ℤ_[p] M = 1 := eM.muInvariant_eq.trans hmu_vert
  have hfin_M : ∀ n : ℕ, Finite (QuotSMulTop (Iwasawa.omegaSeries p ℤ_[p] n) M) := by
    intro n
    have hfin_v := (hgrowth_vert n).1
    exact Finite.of_equiv _ (QuotSMulTop.congr (Iwasawa.omegaSeries p ℤ_[p] n) eM).symm.toEquiv
  have hval_M : ∀ n : ℕ,
      padicValNat p (Nat.card (QuotSMulTop (Iwasawa.omegaSeries p ℤ_[p] n) M)) = p ^ n := by
    intro n
    rw [Nat.card_congr (QuotSMulTop.congr (Iwasawa.omegaSeries p ℤ_[p] n) eM).toEquiv]
    exact (hgrowth_vert n).2.2
  have hnot_lin : ¬ ∃ (lam N : ℕ) (ν : ℤ), ∀ n ≥ N,
      (padicValNat p (Nat.card (QuotSMulTop (Iwasawa.omegaSeries p ℤ_[p] n) M)) : ℤ) =
        (lam : ℤ) * (n : ℤ) + ν := by
    intro hlin
    have h0 := (muInvariant_eq_zero_iff_linear_val_omegaSeries hfin_M).mpr hlin
    rw [hmu_M] at h0
    exact one_ne_zero h0
  exact ⟨hF_ne, hmu, hall, hmu_M, hval_M, hnot_lin⟩

/-- **Single-level threshold sharpness witness $F_n = X^{p^n} \in
\mathbb{Z}_p[\![ X ]\!]$.** -/
theorem padicInt_X_pow_prime_pow_threshold_witness (p : ℕ) [Fact p.Prime] (n : ℕ) :
    let hp : (p : ℤ_[p]) ∈ IsLocalRing.maximalIdeal ℤ_[p] :=
      (IsLocalRing.mem_maximalIdeal _).mpr (PadicInt.p_nonunit (p := p))
    let F : ℤ_[p]⟦X⟧ := (PowerSeries.X : ℤ_[p]⟦X⟧) ^ p ^ n
    F.muInvariant = 0 ∧
      F.lambdaInvariant = p ^ n ∧
      (∀ g : Multiplicative (ZMod (p ^ n)),
        (TauCeti.Iwasawa.levelCoordinate hp n F).coeff g ∈ IsLocalRing.maximalIdeal ℤ_[p]) ∧
      ∃ g : Multiplicative (ZMod (p ^ (n + 1))),
        (TauCeti.Iwasawa.levelCoordinate hp (n + 1) F).coeff g ∉
          IsLocalRing.maximalIdeal ℤ_[p] := by
  intro hp F
  have hF_coe : F = (((Polynomial.X : ℤ_[p][X]) ^ p ^ n : ℤ_[p][X]) : ℤ_[p]⟦X⟧) := by
    simp [F]
  have hmu : F.muInvariant = 0 := by
    rw [hF_coe]
    exact muInvariant_coe_eq_zero_of_monic (Polynomial.monic_X.pow (p ^ n))
  have hlam : F.lambdaInvariant = p ^ n := by
    refine PowerSeries.lambdaInvariant_eq_iff.mpr ⟨?_, fun i hi ↦ ?_⟩
    · rw [PowerSeries.coeff_X_pow_self, hmu, IsDiscreteValuationRing.addVal_one]
    · rw [PowerSeries.coeff_X_pow, ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hi.ne, hmu,
        IsDiscreteValuationRing.addVal_zero]
      exact ENat.natCast_lt_top 0
  have hall_n : ∀ g : Multiplicative (ZMod (p ^ n)),
      (TauCeti.Iwasawa.levelCoordinate hp n F).coeff g ∈ IsLocalRing.maximalIdeal ℤ_[p] :=
    (resLevelCoordinate_eq_zero_iff hp n F).mp (resLevelCoordinate_X_pow_prime_pow hp n)
  have hex_succ : ∃ g : Multiplicative (ZMod (p ^ (n + 1))),
      (TauCeti.Iwasawa.levelCoordinate hp (n + 1) F).coeff g ∉
        IsLocalRing.maximalIdeal ℤ_[p] := by
    rw [exists_levelCoordinate_notMem_iff_lambda_lt hp (n + 1) hmu, hlam]
    exact Nat.pow_lt_pow_right (Fact.out : p.Prime).one_lt (Nat.lt_succ_self n)
  exact ⟨hmu, hlam, hall_n, hex_succ⟩

end PadicWitnesses

end Iwasawa.DigitMuVanishing
