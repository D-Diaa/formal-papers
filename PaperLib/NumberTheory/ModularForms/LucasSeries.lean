/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.Substitution

import Mathlib.RingTheory.PowerSeries.Expand

/-!
# Formal Power-Series Engine for Lucas Congruences

This module develops the pure algebraic and formal power-series framework for Lucas congruences.
Given a ring homomorphism $\varphi : O \to K$, a base $p \in \mathbb{N}$, and a sequence
$T : \mathbb{N} \to O$, the predicate `PaperLib.PowerSeries.SatisfiesLucasCongruenceRingHom`
asserts that $\varphi(T(n)) = \prod_{i} \varphi(T(n_i))$ for the base-$p$ digits $(n_i)$ of every
$n \in \mathbb{N}$, with specializations `PaperLib.PowerSeries.SatisfiesLucasCongruenceMod` modulo
an ideal $I \triangleleft R$ and `PaperLib.PowerSeries.SatisfiesLucasCongruence` for integer
sequences modulo $p$.

All definitions and results are proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):
1. Canonical equivalence and recursive characterizations of Lucas congruences, transfer along ring
   homomorphisms and $p$-adic embeddings $O \to \mathbb{Z}_p$, the trivial-reduction criterion
   ($\varphi(T(0)) = 1$ and $\varphi(T(n)) = 0$ for $n \ge 1$), and the consequence
   $\varphi(T(pn)) = \varphi(T(n))$.
2. Unique formal power-series inversion `PaperLib.PowerSeries.seriesInversion` solving
   $S(t(X)) = Z(X)$ when $t(0) = 0$ and $t'(0) \in R^\times$, its naturality under ring
   homomorphisms, and a polynomial coefficient descent lemma along any injective ring homomorphism
   $\iota : R \hookrightarrow S$.
3. The master algebraic Lucas theorem over $\mathbb{Z}/p\mathbb{Z}$ and its combined descent and
   reduction theorem: if $S(t) = Z$ over $O$, $\iota : O \hookrightarrow E$ is injective,
   $\varphi : O \to \mathbb{Z}/p\mathbb{Z}$, and a polynomial $P \in E[X]$ of degree $< p^{r+1}$
   satisfies $P(\iota(t)) \cdot \iota(Z)^{(p-1)p^r} = \iota(H)$ with
   $\varphi(H) = c \in (\mathbb{Z}/p\mathbb{Z})^\times$, then the coefficient sequence of $S$
   satisfies the Lucas congruence modulo $p$ along $\varphi$.
4. Concrete positive and negative witnesses for geometric and linear sequences.

## Main definitions

* `PaperLib.PowerSeries.SatisfiesLucasCongruenceRingHom`,
  `PaperLib.PowerSeries.SatisfiesLucasCongruenceMod`,
  `PaperLib.PowerSeries.SatisfiesLucasCongruence`: Lucas congruence predicates along a ring
  homomorphism, modulo an ideal, and for integer sequences modulo $p$.
* `PaperLib.PowerSeries.seriesInversion`: unique formal power series $S = Z(t^{\langle -1 \rangle})$
  solving $S(t(X)) = Z(X)$ when $t(0) = 0$ and $t'(0) \in R^\times$.

## Main results

* `PaperLib.PowerSeries.satisfiesLucasCongruence_iff_ringHom`,
  `PaperLib.PowerSeries.satisfiesLucasCongruence_iff_mod`,
  `PaperLib.PowerSeries.satisfiesLucasCongruenceRingHom_iff_rec`,
  `PaperLib.PowerSeries.satisfiesLucasCongruence_iff_rec`,
  `PaperLib.PowerSeries.satisfiesLucasCongruence_iff_padicInt`,
  `PaperLib.PowerSeries.satisfiesLucasCongruenceRingHom_of_eq_zero_pos`,
  `PaperLib.PowerSeries.satisfiesLucasCongruenceRingHom_of_map_eq_one`,
  `PaperLib.PowerSeries.satisfiesLucasCongruenceRingHom_of_subst_map_eq_one`,
  `PaperLib.PowerSeries.SatisfiesLucasCongruenceRingHom.apply_mul_left`,
  `PaperLib.PowerSeries.SatisfiesLucasCongruence.mul_left_modEq`: equivalences, recursive
  characterizations, $p$-adic transfer, trivial-reduction criteria, and $T(pn) \equiv T(n)$.
* `PaperLib.PowerSeries.seriesInversion_subst`, `PaperLib.PowerSeries.seriesInversion_unique`,
  `PaperLib.PowerSeries.seriesInversion_constantCoeff`,
  `PaperLib.PowerSeries.seriesInversion_coeff_zero`, `PaperLib.PowerSeries.seriesInversion_map`,
  `PaperLib.PowerSeries.subst_injective_of_isUnit_coeff_one`,
  `PaperLib.PowerSeries.exists_poly_map_eq_of_subst_eq`: unique formal power-series inversion and
  polynomial coefficient descent along injective ring homomorphisms.
* `PaperLib.PowerSeries.satisfiesLucasCongruence_of_eq_poly_mul_subst_pow`,
  `PaperLib.PowerSeries.pow_prime_pow_eq_subst_X_pow`,
  `PaperLib.PowerSeries.pow_prime_eq_subst_X_pow`,
  `PaperLib.PowerSeries.coeff_prime_eq_coeff_one_pow_of_eq_poly_mul_pow`,
  `PaperLib.PowerSeries.coeff_prime_eq_coeff_one_pow_of_poly_mul_pow_eq_const`,
  `PaperLib.PowerSeries.coeff_eq_zero_of_subst_X_pow_eq_poly`,
  `PaperLib.PowerSeries.satisfiesLucasCongruence_of_poly_mul_pow_eq_const`,
  `PaperLib.PowerSeries.satisfiesLucasCongruenceRingHom_of_poly_mul_pow_eq`,
  `PaperLib.PowerSeries.satisfiesLucasCongruenceRingHom_seriesInversion_of_poly_mul_pow_eq`:
  truncation criterion, Frobenius expansion, characteristic-$p$ degree-$p$ Frobenius identity,
  sparsity degree-cutting, master algebraic Lucas theorem, and combined descent–reduction theorem.
* `PaperLib.PowerSeries.satisfiesLucasCongruence_const_one`,
  `PaperLib.PowerSeries.satisfiesLucasCongruence_geom_pow`,
  `PaperLib.PowerSeries.satisfiesLucasCongruence_inv_one_sub_mul_X`,
  `PaperLib.PowerSeries.not_satisfiesLucasCongruence_succ`: concrete positive and negative
  witnesses.

## References

* É. Lucas, *Théorie des fonctions numériques simplement périodiques*, Amer. J. Math. **1**
  (1878), 184–240.
* S. Ramanujan, *Congruence properties of partitions*, Math. Z. **9** (1921), 147–153,
  `doi:10.1007/bf01378341`.
* K. Ireland and M. Rosen, *A Classical Introduction to Modern Number Theory*, Springer, 1982,
  `doi:10.1007/978-1-4757-1779-2`.
* G. E. Andrews, *The Theory of Partitions*, Cambridge University Press, 1984,
  `doi:10.1017/cbo9780511608650`.
* K. Ono, *Distribution of the partition function modulo $m$*, Ann. of Math. **151** (2000),
  293–307, `doi:10.2307/121118`.
* G. H. Hardy and E. M. Wright, *An Introduction to the Theory of Numbers*, 6th ed., Oxford
  University Press, 2008, `doi:10.1093/oso/9780199219858.001.0001`.
-/

public section

open scoped Polynomial

section

open PowerSeries

namespace PaperLib.PowerSeries

private lemma map_subst_eq {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    {t : PowerSeries R} (ht : HasSubst t) (f : PowerSeries R) :
    map φ (f.subst t) = (map φ f).subst (map φ t) :=
  map_subst ht f

private lemma constantCoeff_map_eq {R S : Type*} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) (f : PowerSeries R) :
    constantCoeff (map φ f) = φ (constantCoeff f) := by
  rw [← coeff_zero_eq_constantCoeff, coeff_map, coeff_zero_eq_constantCoeff]

private lemma constantCoeff_subst_zero {R : Type*} [CommRing R] {t : PowerSeries R}
    (ht0 : t.constantCoeff = 0) (f : PowerSeries R) :
    constantCoeff (f.subst t) = constantCoeff f :=
  constantCoeff_subst_of_constantCoeff_zero ht0 f

/-! ### Lucas Congruence Predicates and Characterizations -/

section LucasPredicates

/-- A sequence `T : ℕ → O` satisfies the Lucas congruence in base `p` along a ring homomorphism
`φ : O →+* K` if `φ (T n)` equals the product of `φ (T d)` over the base-`p` digits `d` of `n`
for every `n : ℕ`. -/
def SatisfiesLucasCongruenceRingHom {O K : Type*} [CommSemiring O] [CommSemiring K]
    (φ : O →+* K) (p : ℕ) (T : ℕ → O) : Prop :=
  ∀ n : ℕ, φ (T n) = ((Nat.digits p n).map (fun d ↦ φ (T d))).prod

/-- Explicit defining equivalence for `PaperLib.PowerSeries.SatisfiesLucasCongruenceRingHom`. -/
theorem satisfiesLucasCongruenceRingHom_def {O K : Type*} [CommSemiring O] [CommSemiring K]
    (φ : O →+* K) (p : ℕ) (T : ℕ → O) :
    SatisfiesLucasCongruenceRingHom φ p T ↔
      ∀ n : ℕ, φ (T n) = ((Nat.digits p n).map (fun d ↦ φ (T d))).prod :=
  Iff.rfl

/-- A sequence `T : ℕ → R` satisfies the Lucas congruence in base `p` modulo an ideal `I` of `R`
if it satisfies `SatisfiesLucasCongruenceRingHom` along the quotient map `Ideal.Quotient.mk I`. -/
def SatisfiesLucasCongruenceMod {R : Type*} [CommRing R]
    (I : Ideal R) (p : ℕ) (T : ℕ → R) : Prop :=
  SatisfiesLucasCongruenceRingHom (Ideal.Quotient.mk I) p T

/-- Explicit defining equivalence for `PaperLib.PowerSeries.SatisfiesLucasCongruenceMod`. -/
theorem satisfiesLucasCongruenceMod_def {R : Type*} [CommRing R]
    (I : Ideal R) (p : ℕ) (T : ℕ → R) :
    SatisfiesLucasCongruenceMod I p T ↔
      SatisfiesLucasCongruenceRingHom (Ideal.Quotient.mk I) p T :=
  Iff.rfl

/-- An integer sequence `T : ℕ → ℤ` satisfies the Lucas congruence modulo `p` if for every `n : ℕ`,
`T n` is congruent modulo `p` to the product of `T d` over the base-`p` digits `d` of `n`. -/
def SatisfiesLucasCongruence (p : ℕ) (T : ℕ → ℤ) : Prop :=
  ∀ n : ℕ, T n ≡ ((Nat.digits p n).map T).prod [ZMOD p]

/-- Explicit defining equivalence for `PaperLib.PowerSeries.SatisfiesLucasCongruence`. -/
theorem satisfiesLucasCongruence_def (p : ℕ) (T : ℕ → ℤ) :
    SatisfiesLucasCongruence p T ↔
      ∀ n : ℕ, T n ≡ ((Nat.digits p n).map T).prod [ZMOD p] :=
  Iff.rfl

/-- Evaluation of `SatisfiesLucasCongruenceRingHom` at a given index `n`. -/
theorem SatisfiesLucasCongruenceRingHom.apply {O K : Type*} [CommSemiring O] [CommSemiring K]
    {φ : O →+* K} {p : ℕ} {T : ℕ → O} (h : SatisfiesLucasCongruenceRingHom φ p T) (n : ℕ) :
    φ (T n) = ((Nat.digits p n).map (fun d ↦ φ (T d))).prod :=
  h n

/-- Any sequence satisfying a Lucas congruence along `φ` has `φ (T 0) = 1`. -/
theorem SatisfiesLucasCongruenceRingHom.apply_zero {O K : Type*} [CommSemiring O] [CommSemiring K]
    {φ : O →+* K} {p : ℕ} {T : ℕ → O} (h : SatisfiesLucasCongruenceRingHom φ p T) :
    φ (T 0) = 1 := by
  simpa [Nat.digits_zero] using h 0

/-- Lucas congruences are preserved under post-composition by any ring homomorphism. -/
theorem SatisfiesLucasCongruenceRingHom.comp {O K L : Type*}
    [CommSemiring O] [CommSemiring K] [CommSemiring L]
    {φ : O →+* K} {p : ℕ} {T : ℕ → O} (h : SatisfiesLucasCongruenceRingHom φ p T)
    (ψ : K →+* L) :
    SatisfiesLucasCongruenceRingHom (ψ.comp φ) p T := by
  intro n
  have hn := congrArg ψ (h n)
  simpa [RingHom.comp_apply, map_list_prod, List.map_map, Function.comp_def] using hn

/-- The Lucas congruence for `T : ℕ → ℤ` modulo `p` is equivalent to the ring-homomorphism Lucas
congruence along `Int.castRingHom (ZMod p)`. -/
theorem satisfiesLucasCongruence_iff_ringHom (p : ℕ) (T : ℕ → ℤ) :
    SatisfiesLucasCongruence p T ↔
      SatisfiesLucasCongruenceRingHom (Int.castRingHom (ZMod p)) p T := by
  simp only [SatisfiesLucasCongruence, SatisfiesLucasCongruenceRingHom,
    ← ZMod.intCast_eq_intCast_iff]
  refine forall_congr' fun n ↦ ?_
  have hprod :
      ((Nat.digits p n).map (fun d ↦ Int.castRingHom (ZMod p) (T d))).prod =
        (((Nat.digits p n).map T).prod : ZMod p) := by
    rw [← eq_intCast (Int.castRingHom (ZMod p)), map_list_prod, List.map_map]
    rfl
  rw [hprod, eq_intCast]

/-- The Lucas congruence for `T : ℕ → ℤ` modulo `p` is equivalent to the ideal-quotient Lucas
congruence modulo `Ideal.span {(p : ℤ)}`. -/
theorem satisfiesLucasCongruence_iff_mod (p : ℕ) (T : ℕ → ℤ) :
    SatisfiesLucasCongruence p T ↔
      SatisfiesLucasCongruenceMod (Ideal.span {(p : ℤ)}) p T := by
  simp only [SatisfiesLucasCongruence, SatisfiesLucasCongruenceMod,
    SatisfiesLucasCongruenceRingHom]
  refine forall_congr' fun n ↦ ?_
  have hprod :
      ((Nat.digits p n).map (fun d ↦ Ideal.Quotient.mk (Ideal.span {(p : ℤ)}) (T d))).prod =
        Ideal.Quotient.mk (Ideal.span {(p : ℤ)}) ((Nat.digits p n).map T).prod := by
    rw [map_list_prod, List.map_map]
    rfl
  rw [hprod, Ideal.Quotient.eq, Ideal.mem_span_singleton, Int.modEq_iff_dvd, dvd_sub_comm]

/-- A Lucas congruence for the coefficients of `S : PowerSeries O` along `φ : O →+* K` is
equivalent to the identity-homomorphism Lucas congruence for the coefficients of `S.map φ`. -/
theorem satisfiesLucasCongruenceRingHom_coeff_iff_map {O K : Type*}
    [CommSemiring O] [CommSemiring K] (φ : O →+* K) (p : ℕ) (S : PowerSeries O) :
    SatisfiesLucasCongruenceRingHom φ p (fun n ↦ coeff n S) ↔
      SatisfiesLucasCongruenceRingHom (RingHom.id K) p (fun n ↦ coeff n (S.map φ)) := by
  simp [SatisfiesLucasCongruenceRingHom, coeff_map]

/-- Recursive characterization of Lucas congruences in base `p ≥ 2`: a sequence satisfies the Lucas
congruence along `φ` if and only if `φ (T 0) = 1` and `φ (T (p * q + r)) = φ (T q) * φ (T r)`
for all `q, r : ℕ` with `r < p`. -/
theorem satisfiesLucasCongruenceRingHom_iff_rec {O K : Type*} [CommSemiring O] [CommSemiring K]
    (φ : O →+* K) {p : ℕ} (hp : 2 ≤ p) (T : ℕ → O) :
    SatisfiesLucasCongruenceRingHom φ p T ↔
      φ (T 0) = 1 ∧ ∀ q r : ℕ, r < p → φ (T (p * q + r)) = φ (T q) * φ (T r) := by
  have hp1 : 1 < p := by omega
  have hp0 : 0 < p := by omega
  constructor
  · intro h
    refine ⟨h.apply_zero, fun q r hr ↦ ?_⟩
    by_cases hq : q = 0
    · subst hq
      simp [h.apply_zero]
    · have hdig : Nat.digits p (r + p * q) = r :: Nat.digits p q :=
        Nat.digits_add p hp1 r q hr (Or.inr hq)
      rw [add_comm (p * q) r, h (r + p * q), hdig, List.map_cons, List.prod_cons, ← h q, mul_comm]
  · rintro ⟨h0, hrec⟩ n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      by_cases hn : n = 0
      · subst hn
        simpa [Nat.digits_zero] using h0
      · have hmod : n % p < p := Nat.mod_lt n hp0
        have hdiv : n / p < n := Nat.div_lt_self (Nat.pos_of_ne_zero hn) hp1
        have hdig : Nat.digits p n = (n % p) :: Nat.digits p (n / p) :=
          Nat.digits_eq_cons_digits_div hp1 hn
        rw [hdig, List.map_cons, List.prod_cons, ← ih (n / p) hdiv, mul_comm]
        simpa [Nat.div_add_mod n p] using hrec (n / p) (n % p) hmod

/-- Recursive characterization of integer Lucas congruences in base `p ≥ 2`. -/
theorem satisfiesLucasCongruence_iff_rec {p : ℕ} (hp : 2 ≤ p) (T : ℕ → ℤ) :
    SatisfiesLucasCongruence p T ↔
      T 0 ≡ 1 [ZMOD p] ∧ ∀ q r : ℕ, r < p → T (p * q + r) ≡ T q * T r [ZMOD p] := by
  rw [satisfiesLucasCongruence_iff_ringHom, satisfiesLucasCongruenceRingHom_iff_rec _ hp]
  constructor
  · rintro ⟨h0, hrec⟩
    refine ⟨?_, fun q r hr ↦ ?_⟩
    · rw [← ZMod.intCast_eq_intCast_iff]
      simpa using h0
    · rw [← ZMod.intCast_eq_intCast_iff, Int.cast_mul]
      simpa using hrec q r hr
  · rintro ⟨h0, hrec⟩
    refine ⟨?_, fun q r hr ↦ ?_⟩
    · rw [← ZMod.intCast_eq_intCast_iff] at h0
      simpa using h0
    · have h := hrec q r hr
      rw [← ZMod.intCast_eq_intCast_iff, Int.cast_mul] at h
      simpa using h

/-- Trivial-reduction criterion: if `φ (T 0) = 1` and `φ (T n) = 0` for all `n ≥ 1`, then `T`
satisfies the Lucas congruence along `φ` in every base `p ≥ 2`. -/
theorem satisfiesLucasCongruenceRingHom_of_eq_zero_pos {O K : Type*}
    [CommSemiring O] [CommSemiring K] (φ : O →+* K) {p : ℕ} (hp : 2 ≤ p) (T : ℕ → O)
    (h0 : φ (T 0) = 1) (hpos : ∀ n : ℕ, 1 ≤ n → φ (T n) = 0) :
    SatisfiesLucasCongruenceRingHom φ p T := by
  rw [satisfiesLucasCongruenceRingHom_iff_rec φ hp]
  refine ⟨h0, fun q r _ ↦ ?_⟩
  rcases eq_or_ne q 0 with rfl | hq
  · simp [h0]
  · have hq1 : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr hq
    have hqr : 1 ≤ p * q + r := by nlinarith
    rw [hpos (p * q + r) hqr, hpos q hq1, zero_mul]

/-- If `T` satisfies the Lucas congruence along `φ` in base `p ≥ 2`, then
`φ (T (p * n)) = φ (T n)` for every `n : ℕ`. -/
theorem SatisfiesLucasCongruenceRingHom.apply_mul_left {O K : Type*}
    [CommSemiring O] [CommSemiring K] {φ : O →+* K} {p : ℕ} (hp : 2 ≤ p) {T : ℕ → O}
    (h : SatisfiesLucasCongruenceRingHom φ p T) (n : ℕ) :
    φ (T (p * n)) = φ (T n) := by
  obtain ⟨h0, hrec⟩ := (satisfiesLucasCongruenceRingHom_iff_rec φ hp T).mp h
  simpa [h0] using hrec n 0 (by omega)

/-- If an integer sequence `T` satisfies the Lucas congruence modulo `p ≥ 2`, then
`T (p * n) ≡ T n [ZMOD p]` for every `n : ℕ`. -/
theorem SatisfiesLucasCongruence.mul_left_modEq {p : ℕ} (hp : 2 ≤ p) {T : ℕ → ℤ}
    (h : SatisfiesLucasCongruence p T) (n : ℕ) :
    T (p * n) ≡ T n [ZMOD p] := by
  have h' := (satisfiesLucasCongruence_iff_ringHom p T).mp h
  have hn := h'.apply_mul_left hp n
  simpa [eq_intCast, ZMod.intCast_eq_intCast_iff] using hn

/-- Composing any ring homomorphism `ℤ →+* ℤ_[p]` with `PadicInt.toZMod` recovers the canonical
projection `Int.castRingHom (ZMod p)`. -/
theorem padicInt_toZMod_comp_int (p : ℕ) [Fact p.Prime] (ι : ℤ →+* ℤ_[p]) :
    PadicInt.toZMod.comp ι = Int.castRingHom (ZMod p) :=
  RingHom.ext_int _ _

/-- For any ring homomorphism `ι : ℤ →+* ℤ_[p]`, the integer Lucas congruence modulo a prime `p`
is equivalent to the ring-homomorphism Lucas congruence along `PadicInt.toZMod.comp ι`. -/
theorem satisfiesLucasCongruence_iff_padicInt (p : ℕ) [Fact p.Prime]
    (ι : ℤ →+* ℤ_[p]) (T : ℕ → ℤ) :
    SatisfiesLucasCongruence p T ↔
      SatisfiesLucasCongruenceRingHom (PadicInt.toZMod.comp ι) p T := by
  rw [padicInt_toZMod_comp_int, satisfiesLucasCongruence_iff_ringHom]

end LucasPredicates

/-! ### Formal Power-Series Inversion and Polynomial Coefficient Descent -/

section SeriesInversion

variable {R : Type*} [CommRing R]

/-- Given power series `t, Z ∈ R⟦X⟧` with `IsUnit (t.coeff 1)`, `seriesInversion t Z ht1` is the
formal power series `S = Z(t⁻¹(X))` obtained by substituting the compositional inverse
`t.substInvOfIsUnit ht1` into `Z`. When `t.constantCoeff = 0`, it is the unique solution to
`S.subst t = Z`. -/
noncomputable def seriesInversion (t Z : PowerSeries R) (ht1 : IsUnit (t.coeff 1)) :
    PowerSeries R :=
  Z.subst (t.substInvOfIsUnit ht1)

/-- Explicit defining formula for `PaperLib.PowerSeries.seriesInversion`. -/
theorem seriesInversion_def (t Z : PowerSeries R) (ht1 : IsUnit (t.coeff 1)) :
    seriesInversion t Z ht1 = Z.subst (t.substInvOfIsUnit ht1) := by
  rw [seriesInversion]

/-- Substitution by `t ∈ R⟦X⟧` with `t.constantCoeff = 0` and `IsUnit (t.coeff 1)` is
injective on `R⟦X⟧`. -/
theorem subst_injective_of_isUnit_coeff_one {t : PowerSeries R}
    (ht0 : t.constantCoeff = 0) (ht1 : IsUnit (t.coeff 1)) :
    Function.Injective (fun S : PowerSeries R ↦ S.subst t) := by
  intro S₁ S₂ h
  have ht : HasSubst t := HasSubst.of_constantCoeff_zero' ht0
  have hinv : HasSubst (t.substInvOfIsUnit ht1) := HasSubst.substInvOfIsUnit t ht1
  have h1 : subst (t.substInvOfIsUnit ht1) (S₁.subst t) = S₁ := by
    rw [subst_comp_subst_apply ht hinv S₁, t.subst_substInvOfIsUnit_right ht0 ht1, X_subst]
  have h2 : subst (t.substInvOfIsUnit ht1) (S₂.subst t) = S₂ := by
    rw [subst_comp_subst_apply ht hinv S₂, t.subst_substInvOfIsUnit_right ht0 ht1, X_subst]
  dsimp only at h
  rw [← h1, h, h2]

/-- Substituting `t` into `seriesInversion t Z ht1` recovers `Z` whenever `t.constantCoeff = 0`. -/
@[simp, grind =]
theorem seriesInversion_subst (t Z : PowerSeries R)
    (ht0 : t.constantCoeff = 0) (ht1 : IsUnit (t.coeff 1)) :
    (seriesInversion t Z ht1).subst t = Z := by
  have ht : HasSubst t := HasSubst.of_constantCoeff_zero' ht0
  have hinv : HasSubst (t.substInvOfIsUnit ht1) := HasSubst.substInvOfIsUnit t ht1
  rw [seriesInversion_def, subst_comp_subst_apply hinv ht Z,
    t.subst_substInvOfIsUnit_left ht0 ht1, X_subst]

/-- Uniqueness of formal power-series inversion: if `S.subst t = Z` with `t.constantCoeff = 0`
and `IsUnit (t.coeff 1)`, then `S = seriesInversion t Z ht1`. -/
theorem seriesInversion_unique {t Z S : PowerSeries R}
    (ht0 : t.constantCoeff = 0) (ht1 : IsUnit (t.coeff 1)) (hS : S.subst t = Z) :
    S = seriesInversion t Z ht1 :=
  subst_injective_of_isUnit_coeff_one ht0 ht1
    (by dsimp only; rw [hS, seriesInversion_subst t Z ht0 ht1])

/-- The constant coefficient of `seriesInversion t Z ht1` equals `Z.constantCoeff`. -/
@[simp, grind =]
theorem seriesInversion_constantCoeff (t Z : PowerSeries R) (ht1 : IsUnit (t.coeff 1)) :
    (seriesInversion t Z ht1).constantCoeff = Z.constantCoeff := by
  rw [seriesInversion_def]
  exact constantCoeff_subst_zero (t.constantCoeff_substInvOfIsUnit ht1) Z

/-- The degree-0 coefficient of `seriesInversion t Z ht1` equals `Z.coeff 0`. -/
theorem seriesInversion_coeff_zero (t Z : PowerSeries R) (ht1 : IsUnit (t.coeff 1)) :
    (seriesInversion t Z ht1).coeff 0 = Z.coeff 0 := by
  simp [coeff_zero_eq_constantCoeff]

/-- Naturality of `seriesInversion` under any ring homomorphism `φ : R →+* S`. -/
theorem seriesInversion_map {S : Type*} [CommRing S] (φ : R →+* S) (t Z : PowerSeries R)
    (ht0 : t.constantCoeff = 0) (ht1 : IsUnit (t.coeff 1)) :
    (seriesInversion t Z ht1).map φ =
      seriesInversion (t.map φ) (Z.map φ) (by simpa [coeff_map] using ht1.map φ) := by
  have ht0' : (t.map φ).constantCoeff = 0 := by rw [constantCoeff_map_eq, ht0, map_zero]
  have ht1' : IsUnit ((t.map φ).coeff 1) := by simpa [coeff_map] using ht1.map φ
  refine seriesInversion_unique ht0' ht1' ?_
  rw [← map_subst_eq φ (HasSubst.of_constantCoeff_zero' ht0), seriesInversion_subst t Z ht0 ht1]

/-- **Polynomial coefficient descent lemma**: let `ι : R →+* S` be an injective ring homomorphism,
and let `t, G ∈ R⟦X⟧` satisfy `t.constantCoeff = 0` and `IsUnit (t.coeff 1)`. If a polynomial
`P ∈ S[X]` satisfies `P(ι(t)) = ι(G)` in `S⟦X⟧`, then there exists a unique polynomial
`P₀ ∈ R[X]` such that `P₀.map ι = P`, every zero coefficient of `P` is a zero coefficient of `P₀`,
and `P₀(t) = G` in `R⟦X⟧`. -/
theorem exists_poly_map_eq_of_subst_eq {S : Type*} [CommRing S] {ι : R →+* S}
    (hι : Function.Injective ι) {t G : PowerSeries R}
    (ht0 : t.constantCoeff = 0) (ht1 : IsUnit (t.coeff 1)) {P : Polynomial S}
    (hP : (P : PowerSeries S).subst (t.map ι) = G.map ι) :
    ∃! P₀ : Polynomial R,
      P₀.map ι = P ∧ (∀ j : ℕ, P.coeff j = 0 → P₀.coeff j = 0) ∧
        (P₀ : PowerSeries R).subst t = G := by
  have ht0' : (t.map ι).constantCoeff = 0 := by rw [constantCoeff_map_eq, ht0, map_zero]
  have ht1' : IsUnit ((t.map ι).coeff 1) := by simpa [coeff_map] using ht1.map ι
  let S₀ : PowerSeries R := seriesInversion t G ht1
  have hS₀_map : S₀.map ι = (P : PowerSeries S) := by
    rw [seriesInversion_map ι t G ht0 ht1]
    exact (seriesInversion_unique ht0' ht1' hP).symm
  have hcoeff : ∀ j : ℕ, ι (S₀.coeff j) = P.coeff j := fun j ↦ by
    have := congrArg (coeff j) hS₀_map
    simpa [coeff_map, Polynomial.coeff_coe] using this
  let P₀ : Polynomial R := S₀.trunc (P.natDegree + 1)
  have hP₀_coe : (P₀ : PowerSeries R) = S₀ := by
    ext j
    rw [Polynomial.coeff_coe, coeff_trunc]
    split_ifs with hj
    · rfl
    · apply hι
      rw [map_zero, hcoeff j, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
  have hP₀_map : P₀.map ι = P := by
    ext j
    rw [Polynomial.coeff_map, ← Polynomial.coeff_coe P₀, hP₀_coe, hcoeff j]
  refine ⟨P₀, ⟨hP₀_map, ?_, ?_⟩, ?_⟩
  · intro j hj
    apply hι
    rw [map_zero, ← Polynomial.coeff_map, hP₀_map, hj]
  · rw [hP₀_coe]
    exact seriesInversion_subst t G ht0 ht1
  · rintro Q ⟨hQ_map, _, _⟩
    exact Polynomial.map_injective ι hι (hQ_map.trans hP₀_map.symm)

end SeriesInversion

/-! ### Master Algebraic Lucas Theorem and Descent–Reduction Criterion -/

section MasterLucas

/-- **Truncation criterion for Lucas congruences**: over any commutative ring `K` and base
`p ≥ 2`, if `S ∈ K⟦X⟧` has `S.constantCoeff = 1` and `P ∈ K[X]` has `P.coeff j = 0` for all
`j ≥ p` such that `S = P * S(X ^ p)`, then `P = S.trunc p` and the coefficient sequence of `S`
satisfies the Lucas congruence in base `p`. -/
theorem satisfiesLucasCongruence_of_eq_poly_mul_subst_pow {K : Type*} [CommRing K]
    {p : ℕ} (hp : 2 ≤ p) {S : PowerSeries K} (hS0 : S.constantCoeff = 1)
    {P : Polynomial K} (hP : ∀ j : ℕ, p ≤ j → P.coeff j = 0)
    (hEq : S = (P : PowerSeries K) * S.subst (X ^ p)) :
    P = S.trunc p ∧ SatisfiesLucasCongruenceRingHom (RingHom.id K) p (fun n ↦ coeff n S) := by
  have hp0 : p ≠ 0 := by omega
  have hp_pos : 0 < p := by omega
  -- Step 1: Extract the Euclidean-division coefficient recurrence `S_{p q + r} = P_r * S_q`.
  have hcoeff_rec : ∀ q r : ℕ, r < p → S.coeff (p * q + r) = P.coeff r * S.coeff q := by
    intro q r hr
    have hmul := congrArg (coeff (p * q + r)) hEq
    rw [coeff_mul] at hmul
    rw [hmul, Finset.sum_eq_single (r, p * q)]
    · simp [Polynomial.coeff_coe, coeff_subst_X_pow hp0, Nat.mul_div_cancel_left q hp_pos]
    · rintro ⟨a, b⟩ hab hne
      rw [Finset.mem_antidiagonal] at hab
      simp only [Polynomial.coeff_coe, coeff_subst_X_pow hp0, Algebra.algebraMap_self,
        RingHom.id_apply]
      by_cases ha : p ≤ a
      · simp [hP a ha]
      · split_ifs with hb
        · exfalso
          obtain ⟨k, rfl⟩ := hb
          have ha' : a < p := by omega
          have hak : a = r ∧ k = q := by
            have h1 : (a + p * k) % p = (p * q + r) % p := by rw [hab]
            have h2 : (a + p * k) / p = (p * q + r) / p := by rw [hab]
            rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha',
              Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hr] at h1
            rw [Nat.add_mul_div_left _ _ hp_pos, Nat.div_eq_of_lt ha', zero_add,
              Nat.mul_add_div hp_pos, Nat.div_eq_of_lt hr, add_zero] at h2
            exact ⟨h1, h2⟩
          apply hne
          rw [hak.1, hak.2]
        · simp
    · intro hmem
      exfalso
      apply hmem
      rw [Finset.mem_antidiagonal, add_comm]
  -- Step 2: Identify `P = S.trunc p` by setting `q = 0`, then apply the recursive criterion.
  have hS0' : S.coeff 0 = 1 := by simpa [coeff_zero_eq_constantCoeff] using hS0
  have hP_eq : P = S.trunc p := by
    ext j
    rw [coeff_trunc]
    split_ifs with hj
    · simpa [hS0'] using (hcoeff_rec 0 j hj).symm
    · exact hP j (by omega)
  refine ⟨hP_eq, ?_⟩
  rw [satisfiesLucasCongruenceRingHom_iff_rec (RingHom.id K) hp]
  refine ⟨hS0', fun q r hr ↦ ?_⟩
  have hPr : P.coeff r = S.coeff r := by
    rw [hP_eq, coeff_trunc, ite_eq_left hr]
  simpa [hPr, mul_comm] using hcoeff_rec q r hr

/-- Frobenius expansion over `ZMod p`: for a prime `p` and any `r : ℕ`,
`S ^ (p ^ r) = S.subst (X ^ (p ^ r))` in `(ZMod p)⟦X⟧`. -/
theorem pow_prime_pow_eq_subst_X_pow {p : ℕ} [Fact p.Prime]
    (S : PowerSeries (ZMod p)) (r : ℕ) :
    S ^ (p ^ r) = S.subst (X ^ (p ^ r)) := by
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hfrob : iterateFrobenius (ZMod p) p r = RingHom.id (ZMod p) := by
    ext a
    simp only [iterateFrobenius_def, RingHom.id_apply]
    induction r with
    | zero => simp
    | succ r ih => rw [pow_succ, pow_mul, ih, ZMod.pow_card]
  have h := map_iterateFrobenius_expand (R := ZMod p) p hp0 S r
  rw [hfrob, map_id, expand_apply] at h
  exact h.symm

/-- Frobenius expansion at exponent `p` over `ZMod p`: for a prime `p`,
`S ^ p = S.subst (X ^ p)` in `(ZMod p)⟦X⟧`. -/
theorem pow_prime_eq_subst_X_pow {p : ℕ} [Fact p.Prime] (S : PowerSeries (ZMod p)) :
    S ^ p = S.subst (X ^ p) := by
  simpa using pow_prime_pow_eq_subst_X_pow S 1

/-- In characteristic `p` (`p` prime), if `S ∈ R⟦X⟧` has `S.constantCoeff = 1` and `P ∈ R[X]`
has `P.coeff j = 0` for all `j ≥ p` with `S = P * S ^ p`, then `S.coeff p = (S.coeff 1) ^ p`. -/
theorem coeff_prime_eq_coeff_one_pow_of_eq_poly_mul_pow {R : Type*} [CommRing R]
    {p : ℕ} [Fact p.Prime] [CharP R p] {S : PowerSeries R} (hS0 : S.constantCoeff = 1)
    {P : Polynomial R} (hP : ∀ j : ℕ, p ≤ j → P.coeff j = 0)
    (hEq : S = (P : PowerSeries R) * S ^ p) :
    S.coeff p = (S.coeff 1) ^ p := by
  have hp : p.Prime := Fact.out
  have hp0 : p ≠ 0 := hp.ne_zero
  have hfrob_pow : (S.expand p hp0).map (frobenius R p) = S ^ p :=
    map_frobenius_expand p hp0 (f := S)
  have hP0 : P.coeff 0 = 1 := by
    have h0 := congrArg constantCoeff hEq
    rw [hS0, map_mul, map_pow, hS0, one_pow, mul_one, ← coeff_zero_eq_constantCoeff,
      Polynomial.coeff_coe] at h0
    exact h0.symm
  have hmul := congrArg (coeff p) hEq
  rw [coeff_mul] at hmul
  rw [hmul, Finset.sum_eq_single (0, p)]
  · rw [Polynomial.coeff_coe, hP0, one_mul, ← hfrob_pow, coeff_map, coeff_expand p hp0 S,
      ite_eq_left (dvd_refl p), Nat.div_self hp.pos, frobenius_def]
  · rintro ⟨a, b⟩ hab hne
    rw [Finset.mem_antidiagonal] at hab
    dsimp only at hab ⊢
    rw [Polynomial.coeff_coe]
    rcases eq_or_ne b 0 with rfl | hb0
    · rw [add_zero] at hab
      rw [hab, hP p le_rfl, zero_mul]
    · have ha0 : a ≠ 0 := by
        rintro rfl
        rw [zero_add] at hab
        exact hne (Prod.ext rfl hab)
      have hb_lt : b < p := by omega
      have hndvd : ¬ p ∣ b := Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hb0) hb_lt
      rw [← hfrob_pow, coeff_map, coeff_expand_of_not_dvd p hp0 S hndvd, map_zero, mul_zero]
  · intro hmem
    exact absurd (Finset.mem_antidiagonal.mpr (zero_add p)) hmem

/-- In characteristic `p` (`p` prime), if `S ∈ R⟦X⟧` has `S.constantCoeff = 1`, `c : R` is a unit,
and `P ∈ R[X]` has `P.coeff j = 0` for all `j ≥ p` with `P * S ^ (p - 1) = C c`, then
`S.coeff p = (S.coeff 1) ^ p`. -/
theorem coeff_prime_eq_coeff_one_pow_of_poly_mul_pow_eq_const {R : Type*} [CommRing R]
    {p : ℕ} [Fact p.Prime] [CharP R p] {S : PowerSeries R} (hS0 : S.constantCoeff = 1)
    {c : R} (hc : IsUnit c) {P : Polynomial R} (hP : ∀ j : ℕ, p ≤ j → P.coeff j = 0)
    (hEq : (P : PowerSeries R) * S ^ (p - 1) = C c) :
    S.coeff p = (S.coeff 1) ^ p := by
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_le
  let u : Rˣ := hc.unit
  let Q : Polynomial R := Polynomial.C ((u⁻¹ : Rˣ) : R) * P
  have hQ : ∀ j : ℕ, p ≤ j → Q.coeff j = 0 := fun j hj ↦ by
    rw [Polynomial.coeff_C_mul, hP j hj, mul_zero]
  have hS_eq : S = (Q : PowerSeries R) * S ^ p := by
    have hpow : S ^ (p - 1) * S = S ^ p := by
      rw [← pow_succ, Nat.sub_add_cancel hp1]
    have hinv : ((u⁻¹ : Rˣ) : R) * c = 1 := by
      change ((u⁻¹ : Rˣ) : R) * (u : R) = 1
      exact_mod_cast u.inv_mul
    calc
      S = C (1 : R) * S := by simp
      _ = C (((u⁻¹ : Rˣ) : R) * c) * S := by rw [hinv]
      _ = C ((u⁻¹ : Rˣ) : R) * C c * S := by rw [map_mul]
      _ = C ((u⁻¹ : Rˣ) : R) * ((P : PowerSeries R) * S ^ (p - 1)) * S := by rw [hEq]
      _ = (C ((u⁻¹ : Rˣ) : R) * (P : PowerSeries R)) * (S ^ (p - 1) * S) := by ring
      _ = (Q : PowerSeries R) * S ^ p := by
        rw [hpow, Polynomial.coe_mul, Polynomial.coe_C]
  exact coeff_prime_eq_coeff_one_pow_of_eq_poly_mul_pow hS0 hQ hS_eq

/-- **Sparsity / degree-cutting lemma**: over any commutative ring `K` and `M ≠ 0`, if
`F(X ^ M) = P(X)` for a polynomial `P ∈ K[X]` whose coefficients vanish in degrees `≥ p * M`,
then the coefficients of `F` vanish in degrees `≥ p`. -/
theorem coeff_eq_zero_of_subst_X_pow_eq_poly {K : Type*} [CommRing K]
    {M p : ℕ} (hM : M ≠ 0) {F : PowerSeries K} {P : Polynomial K}
    (hP : ∀ j : ℕ, p * M ≤ j → P.coeff j = 0)
    (hEq : F.subst (X ^ M) = (P : PowerSeries K)) :
    ∀ k : ℕ, p ≤ k → F.coeff k = 0 := by
  intro k hk
  have hcoeff := congrArg (coeff (k * M)) hEq
  rw [coeff_subst_X_pow hM, ite_eq_left (dvd_mul_left M k),
    Nat.mul_div_cancel k (Nat.pos_of_ne_zero hM), Algebra.algebraMap_self, RingHom.id_apply,
    Polynomial.coeff_coe] at hcoeff
  rw [hcoeff]
  exact hP (k * M) (Nat.mul_le_mul_right M hk)

/-- **Master Algebraic Lucas Theorem**: let `p` be prime, `r : ℕ`, `S ∈ (ZMod p)⟦X⟧` with
`S.constantCoeff = 1`, `c : (ZMod p)ˣ`, and `P ∈ (ZMod p)[X]` with `P.coeff j = 0` for all
`j ≥ p ^ (r + 1)`. If `P * S ^ ((p - 1) * p ^ r) = C c`, then the coefficient sequence of `S`
satisfies the Lucas congruence modulo `p`. -/
theorem satisfiesLucasCongruence_of_poly_mul_pow_eq_const {p : ℕ} [Fact p.Prime] {r : ℕ}
    {S : PowerSeries (ZMod p)} (hS0 : S.constantCoeff = 1)
    {c : (ZMod p)ˣ} {P : Polynomial (ZMod p)} (hP : ∀ j : ℕ, p ^ (r + 1) ≤ j → P.coeff j = 0)
    (hEq : (P : PowerSeries (ZMod p)) * S ^ ((p - 1) * p ^ r) = C (c : ZMod p)) :
    SatisfiesLucasCongruenceRingHom (RingHom.id (ZMod p)) p (fun n ↦ coeff n S) := by
  have hp_prime : p.Prime := Fact.out
  have hp2 : 2 ≤ p := hp_prime.two_le
  have hp1 : 1 ≤ p := hp_prime.one_le
  have hpr0 : p ^ r ≠ 0 := pow_ne_zero r hp_prime.ne_zero
  have hSp0 : (S ^ p).constantCoeff ≠ 0 := by
    rw [map_pow, hS0, one_pow]
    exact one_ne_zero
  -- Step 1: Form `F = S / S ^ p` so that `F * S ^ (p - 1) = 1` and `F ^ (p ^ r) = c⁻¹ * P`.
  let F : PowerSeries (ZMod p) := S * (S ^ p)⁻¹
  have hF_mul : F * S ^ (p - 1) = 1 := by
    have hpow : S * S ^ (p - 1) = S ^ p := by
      rw [← pow_succ', Nat.sub_add_cancel hp1]
    calc
      F * S ^ (p - 1) = (S * S ^ (p - 1)) * (S ^ p)⁻¹ := by ring
      _ = S ^ p * (S ^ p)⁻¹ := by rw [hpow]
      _ = 1 := (S ^ p).mul_inv_cancel hSp0
  have hF_pow_mul : F ^ (p ^ r) * S ^ ((p - 1) * p ^ r) = 1 := by
    rw [pow_mul, ← mul_pow, hF_mul, one_pow]
  let Q : Polynomial (ZMod p) := Polynomial.C ((c⁻¹ : (ZMod p)ˣ) : ZMod p) * P
  have hF_subst : F.subst (X ^ (p ^ r)) = (Q : PowerSeries (ZMod p)) := by
    rw [← pow_prime_pow_eq_subst_X_pow F r]
    calc
      F ^ (p ^ r) = C (1 : ZMod p) * F ^ (p ^ r) := by simp
      _ = C ((c⁻¹ : (ZMod p)ˣ) : ZMod p) * C (c : ZMod p) * F ^ (p ^ r) := by
        rw [← map_mul, Units.inv_mul]
      _ = C ((c⁻¹ : (ZMod p)ˣ) : ZMod p) *
            ((P : PowerSeries (ZMod p)) * S ^ ((p - 1) * p ^ r)) * F ^ (p ^ r) := by
        rw [hEq]
      _ = (C ((c⁻¹ : (ZMod p)ˣ) : ZMod p) * (P : PowerSeries (ZMod p))) *
            (F ^ (p ^ r) * S ^ ((p - 1) * p ^ r)) := by ring
      _ = (Q : PowerSeries (ZMod p)) := by
        rw [hF_pow_mul, mul_one, Polynomial.coe_mul, Polynomial.coe_C]
  -- Step 2: Cut the degree bound from `p * p ^ r` to `p`, express `F` as `F.trunc p`,
  -- and apply the truncation criterion to `S = (F.trunc p) * S(X ^ p)`.
  have hQ : ∀ j : ℕ, p * p ^ r ≤ j → Q.coeff j = 0 := by
    intro j hj
    have hj' : p ^ (r + 1) ≤ j := by simpa [pow_succ'] using hj
    rw [Polynomial.coeff_C_mul, hP j hj', mul_zero]
  have hF_vanish : ∀ k : ℕ, p ≤ k → F.coeff k = 0 :=
    coeff_eq_zero_of_subst_X_pow_eq_poly hpr0 hQ hF_subst
  have hF_eq_trunc : ((F.trunc p : Polynomial (ZMod p)) : PowerSeries (ZMod p)) = F := by
    ext k
    rw [Polynomial.coeff_coe, coeff_trunc]
    split_ifs with hk
    · rfl
    · exact (hF_vanish k (by omega)).symm
  have hS_eq : S = (F.trunc p : PowerSeries (ZMod p)) * S.subst (X ^ p) := by
    rw [hF_eq_trunc, ← pow_prime_eq_subst_X_pow S]
    calc
      S = S * ((S ^ p)⁻¹ * S ^ p) := by rw [(S ^ p).inv_mul_cancel hSp0, mul_one]
      _ = F * S ^ p := by ring
  have htrunc_vanish : ∀ j : ℕ, p ≤ j → (F.trunc p).coeff j = 0 := by
    intro j hj
    rw [coeff_trunc, ite_eq_right (by omega)]
  exact (satisfiesLucasCongruence_of_eq_poly_mul_subst_pow hp2 hS0 htrunc_vanish hS_eq).2

/-- **Combined Descent and Reduction Theorem for Lucas Congruences**:
let `ι : O →+* E` be an injective ring homomorphism, `φ : O →+* ZMod p` (`p` prime), `r : ℕ`,
and `t, Z, S, H ∈ O⟦X⟧` with `t.constantCoeff = 0`, `IsUnit (t.coeff 1)`, `Z.constantCoeff = 1`,
and `S.subst t = Z`. If there exist `c : (ZMod p)ˣ` and `P ∈ E[X]` with `P.coeff j = 0` for all
`j ≥ p ^ (r + 1)` such that
`P(ι(t)) * ι(Z) ^ ((p - 1) * p ^ r) = ι(H)` in `E⟦X⟧` and `H.map φ = C c` in `(ZMod p)⟦X⟧`,
then the coefficient sequence of `S` satisfies the Lucas congruence modulo `p` along `φ`. -/
theorem satisfiesLucasCongruenceRingHom_of_poly_mul_pow_eq {O E : Type*}
    [CommRing O] [CommRing E] {ι : O →+* E} (hι : Function.Injective ι)
    {p : ℕ} [Fact p.Prime] (φ : O →+* ZMod p) {r : ℕ}
    {t Z S H : PowerSeries O} (ht0 : t.constantCoeff = 0) (ht1 : IsUnit (t.coeff 1))
    (hZ0 : Z.constantCoeff = 1) (hSZ : S.subst t = Z)
    {c : (ZMod p)ˣ} {P : Polynomial E} (hP : ∀ j : ℕ, p ^ (r + 1) ≤ j → P.coeff j = 0)
    (hEq : (P : PowerSeries E).subst (t.map ι) * (Z.map ι) ^ ((p - 1) * p ^ r) = H.map ι)
    (hH : H.map φ = C (c : ZMod p)) :
    SatisfiesLucasCongruenceRingHom φ p (fun n ↦ coeff n S) := by
  -- Step 1: Invert `Z ^ ((p - 1) * p ^ r)` in `O⟦X⟧` and descend `P` from `E[X]` to `P₀ ∈ O[X]`.
  let m : ℕ := (p - 1) * p ^ r
  have hZm0 : (Z ^ m).constantCoeff = ((1 : Oˣ) : O) := by
    simp [map_pow, hZ0]
  let U : PowerSeries O := (Z ^ m).invOfUnit 1
  have hZm_mul_U : Z ^ m * U = 1 := mul_invOfUnit (Z ^ m) 1 hZm0
  have hU_mul_Zm : U * Z ^ m = 1 := invOfUnit_mul (Z ^ m) 1 hZm0
  let G : PowerSeries O := H * U
  have hZmU_map : (Z.map ι) ^ m * U.map ι = 1 := by
    have h := congrArg (map ι) hZm_mul_U
    simpa [map_mul, map_pow, map_one] using h
  have hP_subst : (P : PowerSeries E).subst (t.map ι) = G.map ι := by
    calc
      (P : PowerSeries E).subst (t.map ι) =
          (P : PowerSeries E).subst (t.map ι) * ((Z.map ι) ^ m * U.map ι) := by
        rw [hZmU_map, mul_one]
      _ = ((P : PowerSeries E).subst (t.map ι) * (Z.map ι) ^ m) * U.map ι := by ring
      _ = H.map ι * U.map ι := by rw [hEq]
      _ = G.map ι := by simp [G]
  obtain ⟨P₀, ⟨_, hP₀_zero, hP₀_subst⟩, _⟩ :=
    exists_poly_map_eq_of_subst_eq hι ht0 ht1 hP_subst
  -- Step 2: Reassemble `P₀(t) * S(t) ^ m = H` in `O⟦X⟧` and reduce modulo `φ`.
  have ht : HasSubst t := HasSubst.of_constantCoeff_zero' ht0
  have hprod_subst : ((P₀ : PowerSeries O) * S ^ m).subst t = H := by
    rw [subst_mul ht, subst_pow ht, hSZ, hP₀_subst]
    calc
      G * Z ^ m = H * (U * Z ^ m) := by ring
      _ = H := by rw [hU_mul_Zm, mul_one]
  have hprod_map_subst :
      (((P₀ : PowerSeries O) * S ^ m).map φ).subst (t.map φ) =
        (C (c : ZMod p)).subst (t.map φ) := by
    rw [← map_subst_eq φ ht, hprod_subst, hH, subst_C]
    rfl
  -- Step 3: Cancel substitution by `t.map φ` and apply the master Lucas theorem over `ZMod p`.
  have ht0_φ : (t.map φ).constantCoeff = 0 := by rw [constantCoeff_map_eq, ht0, map_zero]
  have ht1_φ : IsUnit ((t.map φ).coeff 1) := by simpa [coeff_map] using ht1.map φ
  have hprod_eq :
      ((P₀.map φ : Polynomial (ZMod p)) : PowerSeries (ZMod p)) * (S.map φ) ^ m =
        C (c : ZMod p) := by
    have h := subst_injective_of_isUnit_coeff_one ht0_φ ht1_φ hprod_map_subst
    have hcoe : ((P₀ : PowerSeries O).map φ) =
        ((P₀.map φ : Polynomial (ZMod p)) : PowerSeries (ZMod p)) := by
      ext j
      simp [coeff_map, Polynomial.coeff_coe]
    rw [map_mul, map_pow, hcoe] at h
    exact h
  have hS0 : S.constantCoeff = 1 := by
    have h := congrArg constantCoeff hSZ
    rw [constantCoeff_subst_zero ht0 S, hZ0] at h
    exact h
  have hS_map_0 : (S.map φ).constantCoeff = 1 := by rw [constantCoeff_map_eq, hS0, map_one]
  have hP₀_map_zero : ∀ j : ℕ, p ^ (r + 1) ≤ j → (P₀.map φ).coeff j = 0 := by
    intro j hj
    rw [Polynomial.coeff_map, hP₀_zero j (hP j hj), map_zero]
  rw [satisfiesLucasCongruenceRingHom_coeff_iff_map]
  exact satisfiesLucasCongruence_of_poly_mul_pow_eq_const hS_map_0 hP₀_map_zero hprod_eq

/-- Specialization of `satisfiesLucasCongruenceRingHom_of_poly_mul_pow_eq` to the canonical
formal power-series inversion `seriesInversion t Z ht1`. -/
theorem satisfiesLucasCongruenceRingHom_seriesInversion_of_poly_mul_pow_eq {O E : Type*}
    [CommRing O] [CommRing E] {ι : O →+* E} (hι : Function.Injective ι)
    {p : ℕ} [Fact p.Prime] (φ : O →+* ZMod p) {r : ℕ}
    {t Z H : PowerSeries O} (ht0 : t.constantCoeff = 0) (ht1 : IsUnit (t.coeff 1))
    (hZ0 : Z.constantCoeff = 1)
    {c : (ZMod p)ˣ} {P : Polynomial E} (hP : ∀ j : ℕ, p ^ (r + 1) ≤ j → P.coeff j = 0)
    (hEq : (P : PowerSeries E).subst (t.map ι) * (Z.map ι) ^ ((p - 1) * p ^ r) = H.map ι)
    (hH : H.map φ = C (c : ZMod p)) :
    SatisfiesLucasCongruenceRingHom φ p (fun n ↦ coeff n (seriesInversion t Z ht1)) :=
  satisfiesLucasCongruenceRingHom_of_poly_mul_pow_eq hι φ ht0 ht1 hZ0
    (seriesInversion_subst t Z ht0 ht1) hP hEq hH

/-- Trivial-reduction criterion for power series: if `S.map φ = 1`, then the coefficient sequence
of `S` satisfies the Lucas congruence along `φ` in every base `p ≥ 2`. -/
theorem satisfiesLucasCongruenceRingHom_of_map_eq_one {O K : Type*}
    [CommSemiring O] [CommSemiring K] (φ : O →+* K) {p : ℕ} (hp : 2 ≤ p)
    {S : PowerSeries O} (hS : S.map φ = 1) :
    SatisfiesLucasCongruenceRingHom φ p (fun n ↦ coeff n S) := by
  refine satisfiesLucasCongruenceRingHom_of_eq_zero_pos φ hp (fun n ↦ coeff n S) ?_ ?_
  · have h0 := congrArg (coeff 0) hS
    simpa [coeff_map] using h0
  · intro n hn
    have hne : n ≠ 0 := by omega
    have hn' := congrArg (coeff n) hS
    simpa [coeff_map, coeff_one, ite_eq_right hne] using hn'

/-- Trivial-reduction criterion under formal substitution: if `S.subst t = Z` with
`t.constantCoeff = 0` and `IsUnit (t.coeff 1)`, and `Z.map φ = 1`, then the coefficient sequence
of `S` satisfies the Lucas congruence along `φ` in every base `p ≥ 2`. -/
theorem satisfiesLucasCongruenceRingHom_of_subst_map_eq_one {O K : Type*}
    [CommRing O] [CommRing K] (φ : O →+* K) {p : ℕ} (hp : 2 ≤ p)
    {t Z S : PowerSeries O} (ht0 : t.constantCoeff = 0) (ht1 : IsUnit (t.coeff 1))
    (hSZ : S.subst t = Z) (hZ : Z.map φ = 1) :
    SatisfiesLucasCongruenceRingHom φ p (fun n ↦ coeff n S) := by
  have ht : HasSubst t := HasSubst.of_constantCoeff_zero' ht0
  have ht0_φ : (t.map φ).constantCoeff = 0 := by rw [constantCoeff_map_eq, ht0, map_zero]
  have ht1_φ : IsUnit ((t.map φ).coeff 1) := by simpa [coeff_map] using ht1.map φ
  have hS_map : S.map φ = 1 := by
    refine subst_injective_of_isUnit_coeff_one ht0_φ ht1_φ ?_
    dsimp only
    rw [← map_subst_eq φ ht, hSZ, hZ]
    have h1 : (1 : PowerSeries K) = C (1 : K) := (map_one C).symm
    rw [h1, subst_C]
    rfl
  exact satisfiesLucasCongruenceRingHom_of_map_eq_one φ hp hS_map

end MasterLucas

/-! ### Concrete Positive and Negative Witnesses -/

section Witnesses

/-- Positive witness: the constant sequence `n ↦ 1` satisfies the Lucas congruence modulo every
natural number `p`. -/
theorem satisfiesLucasCongruence_const_one (p : ℕ) :
    SatisfiesLucasCongruence p (fun _ ↦ 1) := by
  intro n
  have hprod : ((Nat.digits p n).map (fun _ ↦ (1 : ℤ))).prod = 1 := by simp
  rw [hprod]

/-- Positive witness: for every integer `a` and every prime `p`, the geometric sequence
`n ↦ a ^ n` satisfies the Lucas congruence modulo `p`. -/
theorem satisfiesLucasCongruence_geom_pow (a : ℤ) (p : ℕ) [Fact p.Prime] :
    SatisfiesLucasCongruence p (fun n ↦ a ^ n) := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  rw [satisfiesLucasCongruence_iff_ringHom, satisfiesLucasCongruenceRingHom_iff_rec _ hp2]
  refine ⟨by simp, fun q r _ ↦ ?_⟩
  simp only [eq_intCast, pow_add, pow_mul, Int.cast_mul, Int.cast_pow, ZMod.pow_card]

/-- Positive witness exercising `satisfiesLucasCongruence_of_poly_mul_pow_eq_const`:
for every prime `p` and `a : ZMod p`, the geometric power series `(1 - C a * X)⁻¹ ∈ (ZMod p)⟦X⟧`
satisfies the Lucas congruence modulo `p`. -/
theorem satisfiesLucasCongruence_inv_one_sub_mul_X {p : ℕ} [Fact p.Prime] (a : ZMod p) :
    SatisfiesLucasCongruenceRingHom (RingHom.id (ZMod p)) p
      (fun n ↦ coeff n ((1 - C a * X : PowerSeries (ZMod p))⁻¹)) := by
  let D : PowerSeries (ZMod p) := 1 - C a * X
  have hD0 : D.constantCoeff = 1 := by simp [D]
  have hD0_ne : D.constantCoeff ≠ 0 := by rw [hD0]; exact one_ne_zero
  have hS0 : D⁻¹.constantCoeff = 1 := by rw [constantCoeff_inv, hD0, inv_one]
  let P : Polynomial (ZMod p) := (1 - Polynomial.C a * Polynomial.X) ^ (p - 1)
  have hP_deg : P.natDegree ≤ p - 1 := by
    calc
      P.natDegree ≤ (p - 1) * (1 - Polynomial.C a * Polynomial.X).natDegree :=
        Polynomial.natDegree_pow_le
      _ ≤ (p - 1) * 1 := by
        refine Nat.mul_le_mul_left _ ?_
        have h1 : (1 - Polynomial.C a * Polynomial.X).natDegree ≤
            max (1 : Polynomial (ZMod p)).natDegree
              (Polynomial.C a * Polynomial.X).natDegree :=
          Polynomial.natDegree_sub_le _ _
        have h2 : (Polynomial.C a * Polynomial.X).natDegree ≤ 1 :=
          (Polynomial.natDegree_C_mul_le a Polynomial.X).trans (by simp)
        simpa using h1.trans (max_le (by simp) h2)
      _ = p - 1 := mul_one _
  have hP : ∀ j : ℕ, p ^ (0 + 1) ≤ j → P.coeff j = 0 := by
    intro j hj
    apply Polynomial.coeff_eq_zero_of_natDegree_lt
    simp only [zero_add, pow_one] at hj
    have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_le
    omega
  have hEq : (P : PowerSeries (ZMod p)) * (D⁻¹) ^ ((p - 1) * p ^ 0) =
      C ((1 : (ZMod p)ˣ) : ZMod p) := by
    have hP_coe : (P : PowerSeries (ZMod p)) = D ^ (p - 1) := by
      simp [P, D]
    rw [hP_coe, pow_zero, mul_one, ← mul_pow, D.mul_inv_cancel hD0_ne, one_pow]
    simp
  exact satisfiesLucasCongruence_of_poly_mul_pow_eq_const (r := 0) hS0 hP hEq

/-- Negative witness: the linear sequence `n ↦ (n : ℤ) + 1` fails the Lucas congruence modulo
every base `p ≥ 2` (at `n = p`, `p + 1 ≢ 2 * 1 [ZMOD p]`). -/
theorem not_satisfiesLucasCongruence_succ (p : ℕ) (hp : 2 ≤ p) :
    ¬ SatisfiesLucasCongruence p (fun n ↦ (n : ℤ) + 1) := by
  intro h
  have hrec := ((satisfiesLucasCongruence_iff_rec hp _).mp h).2 1 0 (by omega)
  have hdvd : (p : ℤ) ∣ (((1 : ℕ) : ℤ) + 1) * (((0 : ℕ) : ℤ) + 1) -
      (((p * 1 + 0 : ℕ) : ℤ) + 1) :=
    Int.modEq_iff_dvd.mp hrec
  have hsimp : (((1 : ℕ) : ℤ) + 1) * (((0 : ℕ) : ℤ) + 1) - (((p * 1 + 0 : ℕ) : ℤ) + 1) =
      1 - (p : ℤ) := by
    push_cast
    ring
  rw [hsimp] at hdvd
  have hdvd1 : (p : ℤ) ∣ 1 := by
    have hsum := dvd_add hdvd (dvd_refl (p : ℤ))
    simpa using hsum
  have hle : p ≤ 1 := by exact_mod_cast Int.le_of_dvd zero_lt_one hdvd1
  omega

end Witnesses

end PaperLib.PowerSeries

end
