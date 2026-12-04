module

public import PaperLib.NumberTheory.FunctionField.TwistedCarlitz
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.OrderOfElement

import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.FieldTheory.Normal.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity

/-!
# Gekeler's Defect Criterion for Twisted Carlitz Modules

Over a finite field $F$ of cardinality $q = \lvert F \rvert \ge 2$, let $A = F[T]$ and
$K = F(T)$ with algebraic closure $\overline{K}$. For a nonzero polynomial $\Delta \in A$, we
formalize Gekeler's defect invariants and prove Gekeler's Theorem 3.13 and Corollary 3.14
unconditionally under standard Lean axioms:

1. **Gekeler's defect invariants**: generator-free definitions `Carlitz.twistedMaxKummerDivisor`,
   `Carlitz.twistedDefect`, and `Carlitz.twistedAdelicDefect`, divisibility characterization
   `Carlitz.dvd_twistedMaxKummerDivisor_iff`, primitive-root formulas
   (`Carlitz.twistedDefect_eq_gcd_generator`, `Carlitz.twistedAdelicDefect_eq_gcd_generator`), and
   radical/divisibility invariance.
2. **Gekeler's Theorem 3.13 and Corollary 3.14**: `Carlitz.index_twistedGalToUnitsQuot_range` proves
   $[(F[T]/(N))^\times : \mathrm{im}(\rho_{\Delta, N})] = \mathrm{def}(\Delta, N)$, and
   `Carlitz.forall_twistedGalToUnitsQuot_surjective_iff` characterizes adelic surjectivity by
   $\mathrm{def}(\Delta) = 1$.
3. **Concrete witnesses** over $\mathbb{F}_3[T]$: $\Delta = T(T^2 + T + 2)$ (adelic defect $1$,
   globally surjective) and $\Delta = 2T + 1$ (adelic defect $2$, mod-$T$ defect $1$, mod-$(2T+1)$
   defect $2$).

## References

* E.-U. Gekeler, *On the arithmetic of Carlitz cyclotomic extensions*, J. Number Theory 163 (2016),
  40--61.
* D. R. Hayes, *Explicit class field theory for rational function fields*, Trans. Amer. Math. Soc.
  189 (1974), 77--91.
* M. Rosen, *Number Theory in Function Fields*, GTM 210, Springer, 2002, Chapter 12.
-/

public section

open Polynomial

namespace Carlitz

private theorem natCard_cast_eq_zero_ratFunc {F : Type*} [Field F] [Finite F] :
    ((Nat.card F : ℕ) : RatFunc F) = 0 := by
  let _ := Fintype.ofFinite F
  have h0 : ((Nat.card F : ℕ) : F) = 0 := by
    rw [Nat.card_eq_fintype_card]; exact FiniteField.cast_card_eq_zero F
  have h1 := congrArg (algebraMap F (RatFunc F)) h0
  rw [map_natCast, map_zero] at h1
  exact h1

private theorem isScalarTower_F_ratFunc_intermediateField {F : Type*} [Field F]
    (E : IntermediateField (RatFunc F) (AlgebraicClosure (RatFunc F))) :
    IsScalarTower F (RatFunc F) E :=
  IsScalarTower.of_algebraMap_smul fun r x ↦
    Subtype.ext (IsScalarTower.algebraMap_smul (RatFunc F) r x.1)

private theorem isScalarTower_poly_ratFunc_algClosure {F : Type*} [Field F] :
    IsScalarTower F[X] (RatFunc F) (AlgebraicClosure (RatFunc F)) :=
  IsScalarTower.of_algebraMap_eq fun _ ↦ rfl

private theorem isScalarTower_F_poly_algClosure {F : Type*} [Field F] :
    IsScalarTower F F[X] (AlgebraicClosure (RatFunc F)) :=
  IsScalarTower.of_algebraMap_eq fun _ ↦ rfl

private theorem isScalarTower_F_ratFunc_algClosure {F : Type*} [Field F] :
    IsScalarTower F (RatFunc F) (AlgebraicClosure (RatFunc F)) :=
  IsScalarTower.of_algebraMap_eq fun _ ↦ rfl

private theorem algEquiv_eq_one_of_adjoin {K Kbar : Type*} [Field K] [Field Kbar] [Algebra K Kbar]
    {S : Set Kbar} {E : IntermediateField K Kbar} (hE : E = IntermediateField.adjoin K S)
    {σ : E ≃ₐ[K] E}
    (hfix : ∀ z (hz : z ∈ S), (σ ⟨z, hE ▸ IntermediateField.subset_adjoin K S hz⟩ : Kbar) = z) :
    σ = 1 := by
  ext x
  have hind : ∀ y (hy : y ∈ IntermediateField.adjoin K S), (σ ⟨y, hE ▸ hy⟩ : Kbar) = y := by
    intro y hy
    induction hy using IntermediateField.adjoin_induction with
    | mem z hz => exact hfix z hz
    | algebraMap r =>
      change (σ (algebraMap K E r) : Kbar) = algebraMap K Kbar r; rw [σ.commutes]; rfl
    | add u v hu hv ihu ihv =>
      change (σ (⟨u, hE ▸ hu⟩ + ⟨v, hE ▸ hv⟩) : Kbar) = u + v
      rw [map_add]; exact congrArg₂ (· + ·) ihu ihv
    | mul u v hu hv ihu ihv =>
      change (σ (⟨u, hE ▸ hu⟩ * ⟨v, hE ▸ hv⟩) : Kbar) = u * v
      rw [map_mul]; exact congrArg₂ (· * ·) ihu ihv
    | inv u hu ihu =>
      change (σ (⟨u, hE ▸ hu⟩⁻¹) : Kbar) = u⁻¹
      rw [map_inv₀]; exact congrArg Inv.inv ihu
  exact hind x.1 (hE ▸ x.2)

/-! ### 3. Gekeler's Defect Invariants and Primitive-Root Formulas -/

section DefectInvariants

variable {F : Type*} [Field F]

variable (F) in
/-- The maximal divisor $m \mid (q - 1)$ such that $\Delta \in F[T]$ is an $m$-th power in
$K(C[N])$, defined intrinsically without choosing a primitive root of $F^\times$. -/
noncomputable def twistedMaxKummerDivisor (Δ N : F[X]) : ℕ := by
  classical
  exact Nat.gcd ((Nat.card F - 1) / orderOf (signedLeadingCoeff Δ))
    (((UniqueFactorizationMonoid.normalizedFactors Δ).toFinset.filter (fun Q ↦ ¬ Q ∣ N)).gcd
      (fun Q ↦ multiplicity Q Δ))

variable (F) in
/-- Explicit definitional unfolding of `Carlitz.twistedMaxKummerDivisor`. -/
theorem twistedMaxKummerDivisor_def [DecidableEq F] (Δ N : F[X])
    [DecidablePred (fun Q : F[X] ↦ ¬ Q ∣ N)] :
    twistedMaxKummerDivisor F Δ N =
      Nat.gcd ((Nat.card F - 1) / orderOf (signedLeadingCoeff Δ))
        (((UniqueFactorizationMonoid.normalizedFactors Δ).toFinset.filter (fun Q ↦ ¬ Q ∣ N)).gcd
          (fun Q ↦ multiplicity Q Δ)) := by
  unfold twistedMaxKummerDivisor
  congr!

variable (F) in
/-- **Gekeler's mod-$N$ defect** $\mathrm{def}(\Delta, N)$ of the twisted Carlitz module
$\rho^\Delta$ at modulus $N \in F[T]$. -/
noncomputable def twistedDefect (Δ N : F[X]) : ℕ :=
  Nat.gcd (Int.natAbs ((Δ.natDegree : ℤ) - 1)) (twistedMaxKummerDivisor F Δ N)

variable (F) in
/-- Explicit definitional unfolding of `Carlitz.twistedDefect`. -/
theorem twistedDefect_def (Δ N : F[X]) :
    twistedDefect F Δ N =
      Nat.gcd (Int.natAbs ((Δ.natDegree : ℤ) - 1)) (twistedMaxKummerDivisor F Δ N) := by
  unfold twistedDefect; rfl

variable (F) in
/-- **Gekeler's adelic defect** $\mathrm{def}(\rho^\Delta)$ of the twisted Carlitz module
$\rho^\Delta$. -/
noncomputable def twistedAdelicDefect (Δ : F[X]) : ℕ :=
  Nat.gcd (Int.natAbs ((Δ.natDegree : ℤ) - 1))
    ((Nat.card F - 1) / orderOf (signedLeadingCoeff Δ))

variable (F) in
/-- Explicit definitional unfolding of `Carlitz.twistedAdelicDefect`. -/
theorem twistedAdelicDefect_def (Δ : F[X]) :
    twistedAdelicDefect F Δ =
      Nat.gcd (Int.natAbs ((Δ.natDegree : ℤ) - 1))
        ((Nat.card F - 1) / orderOf (signedLeadingCoeff Δ)) := by
  unfold twistedAdelicDefect; rfl

/-- For every modulus $N \in F[T]$, `Carlitz.twistedDefect F Δ N` divides
`Carlitz.twistedAdelicDefect F Δ`. -/
theorem twistedDefect_dvd_twistedAdelicDefect (Δ N : F[X]) :
    twistedDefect F Δ N ∣ twistedAdelicDefect F Δ := by
  classical
  rw [twistedDefect_def, twistedAdelicDefect_def, twistedMaxKummerDivisor_def]
  exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
    (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _))

/-- Whenever $\Delta \mid N$, `Carlitz.twistedDefect F Δ N` equals the adelic defect
`Carlitz.twistedAdelicDefect F Δ`. -/
theorem twistedDefect_eq_twistedAdelicDefect_of_dvd {Δ N : F[X]} (hΔN : Δ ∣ N) :
    twistedDefect F Δ N = twistedAdelicDefect F Δ := by
  classical
  rw [twistedDefect_def, twistedAdelicDefect_def, twistedMaxKummerDivisor_def]
  have hempty : ((UniqueFactorizationMonoid.normalizedFactors Δ).toFinset.filter
      (fun Q ↦ ¬ Q ∣ N)) = ∅ :=
    Finset.filter_eq_empty_iff.mpr fun Q hQ hndvd ↦
      hndvd (dvd_trans (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors
        (Multiset.mem_toFinset.mp hQ)) hΔN)
  rw [hempty, Finset.gcd_empty, Nat.gcd_zero_right]

/-- At modulus $\Delta$ itself, `Carlitz.twistedDefect F Δ Δ` equals the adelic defect. -/
@[simp] theorem twistedDefect_self (Δ : F[X]) :
    twistedDefect F Δ Δ = twistedAdelicDefect F Δ :=
  twistedDefect_eq_twistedAdelicDefect_of_dvd dvd_rfl

/-- For the constant polynomial $1$, `Carlitz.twistedMaxKummerDivisor F 1 N = |F| - 1`. -/
@[simp] theorem twistedMaxKummerDivisor_one (N : F[X]) :
    twistedMaxKummerDivisor F 1 N = Nat.card F - 1 := by
  classical
  rw [twistedMaxKummerDivisor_def]
  simp [signedLeadingCoeff_one, orderOf_one]

/-- For the constant polynomial $1$, `Carlitz.twistedDefect F 1 N = 1`. -/
@[simp] theorem twistedDefect_one_left (N : F[X]) : twistedDefect F 1 N = 1 := by
  rw [twistedDefect_def, natDegree_one]
  simp

/-- For the constant polynomial $1$, `Carlitz.twistedAdelicDefect F 1 = 1`. -/
@[simp] theorem twistedAdelicDefect_one : twistedAdelicDefect F 1 = 1 := by
  rw [twistedAdelicDefect_def, natDegree_one]
  simp

/-- `Carlitz.twistedDefect F Δ N` depends on $N$ only through its set of irreducible divisors. -/
theorem twistedDefect_of_radical_eq (Δ : F[X]) {N₁ N₂ : F[X]}
    (h : ∀ Q : F[X], Irreducible Q → (Q ∣ N₁ ↔ Q ∣ N₂)) :
    twistedDefect F Δ N₁ = twistedDefect F Δ N₂ := by
  classical
  rw [twistedDefect_def, twistedDefect_def, twistedMaxKummerDivisor_def,
    twistedMaxKummerDivisor_def]
  congr 2
  refine congrArg (fun s : Finset F[X] ↦ s.gcd (fun Q ↦ multiplicity Q Δ)) ?_
  ext Q; simp only [Finset.mem_filter, Multiset.mem_toFinset]
  exact and_congr_right fun hQ ↦
    not_congr (h Q (UniqueFactorizationMonoid.irreducible_of_normalized_factor Q hQ))

/-- For every $P \in F[T]$ and $m \ge 1$,
$\mathrm{def}(\Delta, P^m) = \mathrm{def}(\Delta, P)$. -/
theorem twistedDefect_pow (Δ P : F[X]) {m : ℕ} (hm : 1 ≤ m) :
    twistedDefect F Δ (P ^ m) = twistedDefect F Δ P :=
  twistedDefect_of_radical_eq Δ fun Q hQi ↦
    ⟨fun hQ ↦ hQi.prime.dvd_of_dvd_pow hQ, fun hQ ↦ dvd_trans hQ (dvd_pow_self P (by omega))⟩

variable [Finite F]

private theorem orderOf_signedLeadingCoeff_dvd {Δ : F[X]} (hΔ : Δ ≠ 0) :
    orderOf (signedLeadingCoeff Δ) ∣ Nat.card F - 1 := by
  classical
  let _ := Fintype.ofFinite F
  let u : Fˣ := Units.mk0 (signedLeadingCoeff Δ) (signedLeadingCoeff_ne_zero hΔ)
  rw [show signedLeadingCoeff Δ = (u : F) from rfl, orderOf_units, Nat.card_eq_fintype_card,
    ← Fintype.card_units]
  exact orderOf_dvd_card

/-- `Carlitz.twistedMaxKummerDivisor F Δ N` divides $\lvert F \rvert - 1$. -/
theorem twistedMaxKummerDivisor_dvd_card_sub_one {Δ : F[X]} (hΔ : Δ ≠ 0) (N : F[X]) :
    twistedMaxKummerDivisor F Δ N ∣ Nat.card F - 1 := by
  classical
  rw [twistedMaxKummerDivisor_def]
  exact dvd_trans (Nat.gcd_dvd_left _ _) (Nat.div_dvd_of_dvd (orderOf_signedLeadingCoeff_dvd hΔ))

private theorem twistedMaxKummerDivisor_pos {Δ : F[X]} (hΔ : Δ ≠ 0) (N : F[X]) :
    0 < twistedMaxKummerDivisor F Δ N :=
  Nat.pos_of_dvd_of_pos (twistedMaxKummerDivisor_dvd_card_sub_one hΔ N)
    (Nat.sub_pos_of_lt Finite.one_lt_card)

private theorem dvd_orderDiv_iff_exists_pow {a : F} (ha : a ≠ 0) {m : ℕ}
    (hm : m ∣ Nat.card F - 1) :
    m ∣ (Nat.card F - 1) / orderOf a ↔ ∃ z : F, z ^ m = a := by
  classical
  let _ := Fintype.ofFinite F
  let u : Fˣ := Units.mk0 a ha
  have hu_dvd : orderOf u ∣ Nat.card F - 1 := by
    rw [Nat.card_eq_fintype_card, ← Fintype.card_units]; exact orderOf_dvd_card
  have hq1 : 0 < Nat.card F - 1 := Nat.sub_pos_of_lt Finite.one_lt_card
  have hm_pos : 0 < m := Nat.pos_of_dvd_of_pos hm hq1
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
  have hg_ord : orderOf g = Nat.card F - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card,
      Nat.card_eq_fintype_card, Fintype.card_units]
  obtain ⟨k, hk⟩ : ∃ k : ℕ, g ^ k = u := mem_powers_iff_mem_zpowers.mpr (hg u)
  conv_lhs => rw [show a = (u : F) from rfl, orderOf_units]
  constructor
  · rintro ⟨t, ht⟩
    have hord_dvd : orderOf u ∣ (Nat.card F - 1) / m := ⟨t, Nat.eq_of_mul_eq_mul_right hm_pos <| by
      rw [Nat.div_mul_cancel hm, ← Nat.mul_div_cancel' hu_dvd, ht]; ring⟩
    have hgdvd : orderOf g ∣ k * ((Nat.card F - 1) / m) :=
      orderOf_dvd_iff_pow_eq_one.mpr
        (by rw [pow_mul, hk]; exact orderOf_dvd_iff_pow_eq_one.mp hord_dvd)
    rw [hg_ord] at hgdvd
    obtain ⟨r, hr⟩ := hgdvd
    have hdiv_pos : 0 < (Nat.card F - 1) / m := Nat.pos_of_dvd_of_pos (Nat.div_dvd_of_dvd hm) hq1
    have hmdvd : m ∣ k := ⟨r, Nat.eq_of_mul_eq_mul_right hdiv_pos <| by
      calc k * ((Nat.card F - 1) / m) = (Nat.card F - 1) * r := hr
        _ = m * ((Nat.card F - 1) / m) * r := by rw [Nat.mul_div_cancel' hm]
        _ = m * r * ((Nat.card F - 1) / m) := by ring⟩
    obtain ⟨j, rfl⟩ := hmdvd
    exact ⟨((g ^ j : Fˣ) : F), by
      rw [← Units.val_pow_eq_pow_val, ← pow_mul, mul_comm j m, hk]; rfl⟩
  · rintro ⟨z, hz⟩
    have hz0 : z ≠ 0 := fun h0 ↦ ha (by rw [← hz, h0, zero_pow hm_pos.ne'])
    have hpow1 : u ^ ((Nat.card F - 1) / m) = 1 := by
      have hzu : (Units.mk0 z hz0) ^ m = u := Units.ext (by simpa [u] using hz)
      rw [← hzu, ← pow_mul, Nat.mul_div_cancel' hm, Nat.card_eq_fintype_card, ← Fintype.card_units]
      exact pow_card_eq_one
    obtain ⟨t, ht⟩ := orderOf_dvd_iff_pow_eq_one.mpr hpow1
    exact ⟨t, Nat.eq_of_mul_eq_mul_left (orderOf_pos u) <| by
      rw [Nat.mul_div_cancel' hu_dvd, ← Nat.div_mul_cancel hm, ht]; ring⟩

/-- Divisibility criterion for `Carlitz.twistedMaxKummerDivisor`: for $m \mid (q - 1)$, $m$ divides
`Carlitz.twistedMaxKummerDivisor F Δ N` iff $m \mid v_Q(\Delta)$ for every irreducible $Q \nmid N$
and `Carlitz.signedLeadingCoeff Δ` is an $m$-th power in $F$. -/
theorem dvd_twistedMaxKummerDivisor_iff {Δ N : F[X]} (hΔ : Δ ≠ 0) {m : ℕ}
    (hm : m ∣ Nat.card F - 1) :
    m ∣ twistedMaxKummerDivisor F Δ N ↔
      (∀ Q : F[X], Irreducible Q → ¬ Q ∣ N → m ∣ multiplicity Q Δ) ∧
      ∃ z : F, z ^ m = signedLeadingCoeff Δ := by
  classical
  rw [twistedMaxKummerDivisor_def, Nat.dvd_gcd_iff,
    dvd_orderDiv_iff_exists_pow (signedLeadingCoeff_ne_zero hΔ) hm, Finset.dvd_gcd_iff, and_comm]
  refine and_congr ⟨fun h Q hQi hQN ↦ ?_, fun h Q hQ ↦ ?_⟩ Iff.rfl
  · rw [UniqueFactorizationMonoid.multiplicity_eq_count_normalizedFactors hQi]
    by_cases hmem_nf : normalize Q ∈ UniqueFactorizationMonoid.normalizedFactors Δ
    · have hmem : normalize Q ∈
          (UniqueFactorizationMonoid.normalizedFactors Δ).toFinset.filter (fun P ↦ ¬ P ∣ N) :=
        Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hmem_nf,
          fun h' ↦ hQN ((normalize_associated Q).symm.dvd.trans h')⟩
      have h1 := h (normalize Q) hmem
      have hQni : Irreducible (normalize Q) :=
        UniqueFactorizationMonoid.irreducible_of_normalized_factor _ hmem_nf
      rwa [UniqueFactorizationMonoid.multiplicity_eq_count_normalizedFactors hQni,
        normalize_idem] at h1
    · rw [Multiset.count_eq_zero.mpr hmem_nf]; exact dvd_zero m
  · exact h Q (UniqueFactorizationMonoid.irreducible_of_normalized_factor Q
      (Multiset.mem_toFinset.mp (Finset.mem_filter.mp hQ).1)) (Finset.mem_filter.mp hQ).2

private theorem neg_one_eq_one_of_even_natCard (heven : Even (Nat.card F)) : (-1 : F) = 1 := by
  let _ := Fintype.ofFinite F
  obtain ⟨n, hprime, hcard⟩ := FiniteField.card F (ringChar F)
  have h2dvd : 2 ∣ ringChar F ^ (n : ℕ) := by
    have h2 : 2 ∣ Nat.card F := even_iff_two_dvd.mp heven
    rwa [Nat.card_eq_fintype_card, hcard] at h2
  have hp2 : ringChar F = 2 :=
    ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hprime).mp
      (Nat.Prime.dvd_of_dvd_pow Nat.prime_two h2dvd)).symm
  have h2zero : ((2 : ℕ) : F) = 0 := by rw [← hp2]; exact CharP.cast_eq_zero F (ringChar F)
  rw [Nat.cast_two, ← one_add_one_eq_two] at h2zero
  exact neg_eq_iff_add_eq_zero.mpr h2zero

private theorem orderDiv_eq_gcd_generator {Δ : F[X]} (hΔ : Δ ≠ 0)
    {g : Fˣ} (hg : orderOf g = Nat.card F - 1) {k₀ : ℕ}
    (hk₀ : (g : F) ^ k₀ = Δ.leadingCoeff) :
    let k₀_star :=
      if Even (Nat.card F) ∨ Even Δ.natDegree then k₀
      else (k₀ + (Nat.card F - 1) / 2) % (Nat.card F - 1)
    (Nat.card F - 1) / orderOf (signedLeadingCoeff Δ) = Nat.gcd (Nat.card F - 1) k₀_star := by
  intro k₀_star
  have hpow : (g : F) ^ k₀_star = signedLeadingCoeff Δ := by
    rw [signedLeadingCoeff_def]; dsimp only [k₀_star]
    split_ifs with hcase
    · rcases hcase with hevF | hevD
      · rw [neg_one_eq_one_of_even_natCard hevF, one_pow, one_mul, hk₀]
      · rw [hevD.neg_one_pow, one_mul, hk₀]
    · push Not at hcase
      obtain ⟨hoddF, hoddD⟩ := hcase
      rw [hoddD.neg_one_pow, ← Units.val_pow_eq_pow_val, ← hg, pow_mod_orderOf, hg,
        Units.val_pow_eq_pow_val, pow_add, hk₀, mul_comm]
      congr 1
      have h2 : 2 * ((Nat.card F - 1) / 2) = Nat.card F - 1 := by obtain ⟨t, ht⟩ := hoddF; omega
      have hsq : ((g : F) ^ ((Nat.card F - 1) / 2)) ^ 2 = 1 := by
        rw [← pow_mul, mul_comm _ 2, h2, ← Units.val_pow_eq_pow_val, ← hg, pow_orderOf_eq_one,
          Units.val_one]
      have hne1 : (g : F) ^ ((Nat.card F - 1) / 2) ≠ 1 := fun h1 ↦ by
        have hdvd : orderOf g ∣ (Nat.card F - 1) / 2 :=
          orderOf_dvd_iff_pow_eq_one.mpr (Units.ext (by simpa using h1))
        rw [hg] at hdvd; obtain ⟨t, ht⟩ := hoddF
        have hq : 2 ≤ Nat.card F := Finite.one_lt_card
        have hle := Nat.le_of_dvd (by omega) hdvd; omega
      exact (sq_eq_one_iff.mp hsq).resolve_left hne1
  let u : Fˣ := Units.mk0 (signedLeadingCoeff Δ) (signedLeadingCoeff_ne_zero hΔ)
  have hu : g ^ k₀_star = u := Units.ext (by simpa [u] using hpow)
  have hord : orderOf (signedLeadingCoeff Δ) =
      (Nat.card F - 1) / Nat.gcd (Nat.card F - 1) k₀_star := by
    rw [show signedLeadingCoeff Δ = (u : F) from rfl, orderOf_units, ← hu, orderOf_pow, hg]
  rw [hord]
  have hd_dvd : Nat.gcd (Nat.card F - 1) k₀_star ∣ Nat.card F - 1 := Nat.gcd_dvd_left _ _
  apply Nat.eq_of_mul_eq_mul_left
    (Nat.pos_of_dvd_of_pos (Nat.div_dvd_of_dvd hd_dvd) (Nat.sub_pos_of_lt Finite.one_lt_card))
  rw [Nat.mul_div_cancel' (Nat.div_dvd_of_dvd hd_dvd), Nat.div_mul_cancel hd_dvd]

/-- **Primitive-root formula for `Carlitz.twistedDefect`** (Gekeler 2016, Theorem 3.13):
for any primitive root $g \in F^\times$ and $k_0 \in \mathbb{N}$ with
$g^{k_0} = \mathrm{lc}(\Delta)$,
$\mathrm{def}(\Delta, N) = \gcd(\lvert \deg \Delta - 1 \rvert, q - 1, k_0^*,
\{v_Q(\Delta) : Q \nmid N\})$. -/
theorem twistedDefect_eq_gcd_generator [DecidableEq F] {Δ : F[X]} (hΔ : Δ ≠ 0) (N : F[X])
    [DecidablePred (fun Q : F[X] ↦ ¬ Q ∣ N)]
    {g : Fˣ} (hg : orderOf g = Nat.card F - 1) {k₀ : ℕ}
    (hk₀ : (g : F) ^ k₀ = Δ.leadingCoeff) :
    let k₀_star :=
      if Even (Nat.card F) ∨ Even Δ.natDegree then k₀
      else (k₀ + (Nat.card F - 1) / 2) % (Nat.card F - 1)
    twistedDefect F Δ N =
      Nat.gcd (Int.natAbs ((Δ.natDegree : ℤ) - 1))
        (Nat.gcd (Nat.card F - 1)
          (Nat.gcd k₀_star
            (((UniqueFactorizationMonoid.normalizedFactors Δ).toFinset.filter
              (fun Q ↦ ¬ Q ∣ N)).gcd (fun Q ↦ multiplicity Q Δ)))) := by
  intro k₀_star
  rw [twistedDefect_def, twistedMaxKummerDivisor_def,
    orderDiv_eq_gcd_generator hΔ hg hk₀, Nat.gcd_assoc]

/-- **Primitive-root formula for `Carlitz.twistedAdelicDefect`** (Gekeler 2016, Corollary 3.14):
for any primitive root $g \in F^\times$ and $k_0 \in \mathbb{N}$ with
$g^{k_0} = \mathrm{lc}(\Delta)$,
$\mathrm{def}(\rho^\Delta) = \gcd(\lvert \deg \Delta - 1 \rvert, q - 1, k_0^*)$. -/
theorem twistedAdelicDefect_eq_gcd_generator {Δ : F[X]} (hΔ : Δ ≠ 0)
    {g : Fˣ} (hg : orderOf g = Nat.card F - 1) {k₀ : ℕ}
    (hk₀ : (g : F) ^ k₀ = Δ.leadingCoeff) :
    let k₀_star :=
      if Even (Nat.card F) ∨ Even Δ.natDegree then k₀
      else (k₀ + (Nat.card F - 1) / 2) % (Nat.card F - 1)
    twistedAdelicDefect F Δ =
      Nat.gcd (Int.natAbs ((Δ.natDegree : ℤ) - 1)) (Nat.gcd (Nat.card F - 1) k₀_star) := by
  intro k₀_star
  rw [twistedAdelicDefect_def, orderDiv_eq_gcd_generator hΔ hg hk₀]

end DefectInvariants

/-! ### 4. Gekeler's Theorem 3.13 and Corollary 3.14 -/

section GekelerTheorem

variable {F : Type*} [Field F] [Finite F]

private theorem mem_image_of_pow_eq_one {α E : Type*} [Finite α] [Field E] (f : α → E)
    (hf_inj : Function.Injective f) (hf_pow : ∀ a : α, (f a) ^ Nat.card α = 1)
    {x : E} (hx : x ^ Nat.card α = 1) (hpos : 0 < Nat.card α) :
    ∃ a : α, f a = x := by
  classical
  let _ := Fintype.ofFinite α
  let p : E[X] := X ^ Nat.card α - C 1
  have hp_ne : p ≠ 0 := (Polynomial.monic_X_pow_sub_C (1 : E) hpos.ne').ne_zero
  have hp_deg : p.natDegree = Nat.card α := Polynomial.natDegree_X_pow_sub_C (1 : E)
  let img : Finset E := Finset.univ.image f
  have hsub : img ⊆ p.roots.toFinset := fun y hy ↦ by
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hy
    rw [Multiset.mem_toFinset, mem_roots hp_ne, IsRoot.def, eval_sub, eval_pow, eval_X, eval_C,
      hf_pow a, sub_self]
  have himg_card : img.card = Nat.card α := by
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Nat.card_eq_fintype_card]
  have heq : img = p.roots.toFinset := Finset.eq_of_subset_of_card_le hsub (by
    have hle := (Multiset.toFinset_card_le p.roots).trans
      ((Polynomial.card_roots' p).trans hp_deg.le)
    omega)
  have hx_mem : x ∈ img := by
    rw [heq, Multiset.mem_toFinset, mem_roots hp_ne, IsRoot.def, eval_sub, eval_pow, eval_X,
      eval_C, hx, sub_self]
  obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hx_mem
  exact ⟨a, ha⟩

private theorem exists_algebraMap_units_of_pow_eq_one
    {E : Type*} [Field E] [Algebra F E] {x : E} (hx : x ^ (Nat.card F - 1) = 1) :
    ∃ a : Fˣ, algebraMap F E (a : F) = x := by
  classical
  let _ := Fintype.ofFinite F
  have hcard : Nat.card Fˣ = Nat.card F - 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_units, Nat.card_eq_fintype_card]
  refine mem_image_of_pow_eq_one (fun a : Fˣ ↦ algebraMap F E (a : F))
    (fun _ _ h ↦ Units.ext (RingHom.injective (algebraMap F E) h))
    (fun a ↦ by
      rw [hcard, ← map_pow, Nat.card_eq_fintype_card,
        FiniteField.pow_card_sub_one_eq_one (a : F) a.ne_zero, map_one])
    (hcard ▸ hx) (hcard ▸ Nat.sub_pos_of_lt Finite.one_lt_card)

private theorem subgroup_units_mem_iff_pow_card_eq_one (H : Subgroup Fˣ) (c : Fˣ) :
    c ∈ H ↔ c ^ Nat.card H = 1 := by
  let _ := Fintype.ofFinite F; let _ := Fintype.ofFinite H
  constructor
  · intro hc
    have h := pow_card_eq_one (x := (⟨c, hc⟩ : H))
    rw [← Nat.card_eq_fintype_card] at h; exact congrArg Subtype.val h
  · intro hpow
    obtain ⟨x, hx⟩ := mem_image_of_pow_eq_one (fun x : H ↦ ((x : Fˣ) : F))
      (fun _ _ h ↦ Subtype.ext (Units.ext h))
      (fun x ↦ by
        have h := pow_card_eq_one (x := x); rw [← Nat.card_eq_fintype_card] at h
        rw [← Units.val_pow_eq_pow_val, ← Subgroup.coe_pow, h, OneMemClass.coe_one, Units.val_one])
      (by rw [← Units.val_pow_eq_pow_val, hpow, Units.val_one]) Finite.card_pos
    exact (Units.ext hx : (x : Fˣ) = c) ▸ x.2

private theorem index_powMonoidHom_range_of_isCyclic {G : Type*} [CommGroup G] [Finite G]
    [IsCyclic G] (k : ℕ) :
    (powMonoidHom (α := G) k).range.index = Nat.gcd (Nat.card G) k := by
  let _ := Fintype.ofFinite G
  let φ : G →* G := powMonoidHom k
  have hker : Nat.card φ.ker * Nat.card φ.range = Nat.card G := by
    have h1 := Nat.card_congr (QuotientGroup.quotientKerEquivRange φ).toEquiv
    rw [← Subgroup.index_eq_card] at h1; rw [← h1, Subgroup.card_mul_index]
  have hidx_eq : φ.range.index = Nat.card φ.ker :=
    Nat.eq_of_mul_eq_mul_right (Finite.card_pos (α := φ.range))
      (by rw [mul_comm, Subgroup.card_mul_index, hker])
  rw [hidx_eq]
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := G)
  have hg_ord : orderOf g = Nat.card G := orderOf_eq_card_of_forall_mem_zpowers hg
  let d : ℕ := Nat.gcd (Nat.card G) k
  have hd_dvd : d ∣ Nat.card G := Nat.gcd_dvd_left _ _
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd Finite.card_pos
  let m : ℕ := Nat.card G / d
  have hm_pos : 0 < m := Nat.pos_of_dvd_of_pos (Nat.div_dvd_of_dvd hd_dvd) Finite.card_pos
  have hmd : m * d = Nat.card G := Nat.div_mul_cancel hd_dvd
  have hgm_ord : orderOf (g ^ m) = d := by
    rw [orderOf_pow, hg_ord, Nat.gcd_eq_right (Nat.div_dvd_of_dvd hd_dvd)]
    exact Nat.eq_of_mul_eq_mul_left hm_pos
      (by rw [Nat.mul_div_cancel' (Nat.div_dvd_of_dvd hd_dvd), hmd])
  have hker_eq : φ.ker = Subgroup.zpowers (g ^ m) := by
    ext x; obtain ⟨z, rfl⟩ := hg x
    rw [MonoidHom.mem_ker, Subgroup.mem_zpowers_iff]
    change (g ^ z) ^ k = 1 ↔ ∃ t : ℤ, (g ^ m) ^ t = g ^ z
    rw [← zpow_natCast, ← zpow_mul, ← orderOf_dvd_iff_zpow_eq_one, hg_ord]
    constructor
    · intro hdvd
      have hdvd' : (m : ℤ) * (d : ℤ) ∣ z * (k : ℤ) := by
        have : (m : ℤ) * (d : ℤ) = (Nat.card G : ℤ) := by exact_mod_cast hmd
        rwa [this]
      have hk_eq : (k : ℤ) = (d : ℤ) * ((k / d : ℕ) : ℤ) := by
        exact_mod_cast (Nat.mul_div_cancel' (Nat.gcd_dvd_right (Nat.card G) k)).symm
      have hm_dvd : (m : ℤ) ∣ z * ((k / d : ℕ) : ℤ) := by
        obtain ⟨r, hr⟩ := hdvd'
        refine ⟨r, mul_left_cancel₀ (Int.natCast_ne_zero.mpr hd_pos.ne') ?_⟩
        calc (d : ℤ) * (z * ((k / d : ℕ) : ℤ)) = z * ((d : ℤ) * ((k / d : ℕ) : ℤ)) := by ring
          _ = z * (k : ℤ) := by rw [← hk_eq]
          _ = (d : ℤ) * ((m : ℤ) * r) := by rw [hr]; ring
      obtain ⟨t, rfl⟩ := (Nat.coprime_div_gcd_div_gcd hd_pos).isCoprime.dvd_of_dvd_mul_right hm_dvd
      exact ⟨t, by rw [← zpow_natCast, ← zpow_mul]⟩
    · rintro ⟨t, ht⟩
      have hdvd_diff : (Nat.card G : ℤ) ∣ (m : ℤ) * t - z := by
        rw [← hg_ord, orderOf_dvd_iff_zpow_eq_one, zpow_sub, zpow_mul, zpow_natCast, ht,
          mul_inv_cancel]
      have hmk : (Nat.card G : ℤ) ∣ (m : ℤ) * (k : ℤ) := by
        have : m * d ∣ m * k := mul_dvd_mul_left m (Nat.gcd_dvd_right _ _)
        rw [hmd] at this; exact Int.ofNat_dvd.mpr this
      rw [show z * (k : ℤ) = (m : ℤ) * (k : ℤ) * t - ((m : ℤ) * t - z) * (k : ℤ) by ring]
      exact dvd_sub (dvd_mul_of_dvd_left hmk t) (dvd_mul_of_dvd_left hdvd_diff _)
  rw [hker_eq, Nat.card_zpowers, hgm_ord]

omit [Finite F] in
private theorem dvd_natDegree_of_pow_eq_in_ratFunc {Δ : F[X]} (hΔ : Δ ≠ 0)
    {m : ℕ} {x : RatFunc F} (hx : x ^ m = algebraMap F[X] (RatFunc F) Δ) :
    m ∣ Δ.natDegree := by
  obtain ⟨⟨p, q, hq_mem⟩, hxq⟩ := IsLocalization.surj (nonZeroDivisors F[X]) x
  have hq0 : (q : F[X]) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hq_mem
  have hpoly : Δ * (q : F[X]) ^ m = p ^ m := IsFractionRing.injective F[X] (RatFunc F) <| by
    rw [map_mul, map_pow, map_pow, ← hx, ← mul_pow, hxq]
  have hdeg := congrArg Polynomial.natDegree hpoly
  rw [Polynomial.natDegree_mul hΔ (pow_ne_zero m hq0), Polynomial.natDegree_pow,
    Polynomial.natDegree_pow] at hdeg
  exact ⟨p.natDegree - (q : F[X]).natDegree, by rw [Nat.mul_sub_left_distrib]; omega⟩

private theorem separable_X_pow_card_sub_one_sub_C {d : RatFunc F} (hd : d ≠ 0) :
    (X ^ (Nat.card F - 1) - C d : Polynomial (RatFunc F)).Separable := by
  have hq1 : 1 ≤ Nat.card F - 1 := Nat.sub_pos_of_lt Finite.one_lt_card
  rw [Polynomial.Separable, derivative_sub, derivative_X_pow, derivative_C, sub_zero]
  have hcast : ((Nat.card F - 1 : ℕ) : RatFunc F) = -1 := by
    have h1 : ((Nat.card F - 1 : ℕ) : RatFunc F) + ((1 : ℕ) : RatFunc F) =
        ((Nat.card F : ℕ) : RatFunc F) := by
      rw [← Nat.cast_add, Nat.sub_add_cancel Finite.card_pos]
    rw [Nat.cast_one, natCard_cast_eq_zero_ratFunc] at h1
    exact eq_neg_of_add_eq_zero_left h1
  rw [hcast]
  refine ⟨-C d⁻¹, -C d⁻¹ * X, ?_⟩
  have hX : (X : (RatFunc F)[X]) * X ^ (Nat.card F - 1 - 1) = X ^ (Nat.card F - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hq1]
  calc -C d⁻¹ * (X ^ (Nat.card F - 1) - C d) +
        -C d⁻¹ * X * (C (-1 : RatFunc F) * X ^ (Nat.card F - 1 - 1))
      = -C d⁻¹ * X ^ (Nat.card F - 1) + C d⁻¹ * C d +
          C d⁻¹ * (X * X ^ (Nat.card F - 1 - 1)) := by rw [map_neg, map_one]; ring
    _ = 1 := by rw [hX, ← C_mul, inv_mul_cancel₀ hd, map_one]; ring

private theorem exists_kummer_ratio
    (M : IntermediateField (RatFunc F) (AlgebraicClosure (RatFunc F)))
    {γ : M} (hγ0 : γ ≠ 0) {m : ℕ} (hm : m ∣ Nat.card F - 1)
    {d : RatFunc F} (hγ : γ ^ m = algebraMap (RatFunc F) M d) (σ : M ≃ₐ[RatFunc F] M) :
    have := isScalarTower_F_ratFunc_intermediateField (F := F) M
    ∃ a : Fˣ, algebraMap F M (a : F) = σ γ / γ := by
  let _ := isScalarTower_F_ratFunc_intermediateField (F := F) M
  apply exists_algebraMap_units_of_pow_eq_one
  obtain ⟨t, ht⟩ := hm
  have h1 : (σ γ / γ) ^ m = 1 := by
    rw [div_pow, ← map_pow, hγ, AlgEquiv.commutes, div_self (hγ ▸ pow_ne_zero m hγ0)]
  rw [ht, pow_mul, h1, one_pow]

private noncomputable def kummerRootChar
    (M : IntermediateField (RatFunc F) (AlgebraicClosure (RatFunc F)))
    {γ : M} (hγ0 : γ ≠ 0) {m : ℕ} (hm : m ∣ Nat.card F - 1)
    {d : RatFunc F} (hγ : γ ^ m = algebraMap (RatFunc F) M d) :
    (M ≃ₐ[RatFunc F] M) →* Fˣ := by
  let _ := isScalarTower_F_ratFunc_intermediateField (F := F) M
  exact
    { toFun := fun σ ↦ (exists_kummer_ratio M hγ0 hm hγ σ).choose
      map_one' := Units.ext <| RingHom.injective (algebraMap F M) <| by
        rw [Units.val_one, map_one, (exists_kummer_ratio M hγ0 hm hγ 1).choose_spec]
        simp [div_self hγ0]
      map_mul' := fun σ τ ↦ Units.ext <| RingHom.injective (algebraMap F M) <| by
        rw [Units.val_mul, map_mul, (exists_kummer_ratio M hγ0 hm hγ (σ * τ)).choose_spec,
          (exists_kummer_ratio M hγ0 hm hγ σ).choose_spec,
          (exists_kummer_ratio M hγ0 hm hγ τ).choose_spec]
        have hτ : τ γ = algebraMap F M ((exists_kummer_ratio M hγ0 hm hγ τ).choose : F) * γ := by
          rw [(exists_kummer_ratio M hγ0 hm hγ τ).choose_spec, div_mul_cancel₀ _ hγ0]
        have hσ_fix : σ (algebraMap F M ((exists_kummer_ratio M hγ0 hm hγ τ).choose : F)) =
            algebraMap F M ((exists_kummer_ratio M hγ0 hm hγ τ).choose : F) := by
          change σ (algebraMap (RatFunc F) M (algebraMap F (RatFunc F) _)) = _
          exact σ.commutes _
        change σ (τ γ) / γ = (σ γ / γ) * (τ γ / γ)
        rw [hτ, map_mul, hσ_fix, (exists_kummer_ratio M hγ0 hm hγ τ).choose_spec]
        field_simp [hγ0] }

private theorem kummerRootChar_spec
    (M : IntermediateField (RatFunc F) (AlgebraicClosure (RatFunc F)))
    {γ : M} (hγ0 : γ ≠ 0) {m : ℕ} (hm : m ∣ Nat.card F - 1)
    {d : RatFunc F} (hγ : γ ^ m = algebraMap (RatFunc F) M d) (σ : M ≃ₐ[RatFunc F] M) :
    have := isScalarTower_F_ratFunc_intermediateField (F := F) M
    σ γ = algebraMap F M (kummerRootChar M hγ0 hm hγ σ : F) * γ := by
  let _ := isScalarTower_F_ratFunc_intermediateField (F := F) M
  have hspec : algebraMap F M (kummerRootChar M hγ0 hm hγ σ : F) = σ γ / γ :=
    (exists_kummer_ratio M hγ0 hm hγ σ).choose_spec
  rw [hspec, div_mul_cancel₀ _ hγ0]

private theorem kummerExtension_isGalois_and_sup {c : RatFunc F} (hc : c ≠ 0)
    {β : AlgebraicClosure (RatFunc F)} (hβ0 : β ≠ 0)
    (hβ : β ^ (Nat.card F - 1) = algebraMap (RatFunc F) (AlgebraicClosure (RatFunc F)) c)
    {N : F[X]} (hN : N ≠ 0) :
    let E := IntermediateField.adjoin (RatFunc F) ({β} : Set (AlgebraicClosure (RatFunc F)))
    let L := cyclotomicSubfield F N ⊔ E
    FiniteDimensional (RatFunc F) E ∧ IsGalois (RatFunc F) E ∧
      FiniteDimensional (RatFunc F) L ∧ IsGalois (RatFunc F) L := by
  let K := RatFunc F; let Kbar := AlgebraicClosure K
  have hq1 : 1 ≤ Nat.card F - 1 := Nat.sub_pos_of_lt Finite.one_lt_card
  let E : IntermediateField K Kbar := IntermediateField.adjoin K ({β} : Set Kbar)
  let L : IntermediateField K Kbar := cyclotomicSubfield F N ⊔ E
  let g_poly : K[X] := X ^ (Nat.card F - 1) - C c
  have hg_ne : g_poly ≠ 0 := (Polynomial.monic_X_pow_sub_C c (by omega)).ne_zero
  have hg_sep : g_poly.Separable := separable_X_pow_card_sub_one_sub_C hc
  have hrootSet_g :
      g_poly.rootSet Kbar = {x : Kbar | ∃ a : Fˣ, x = algebraMap F Kbar (a : F) * β} := by
    ext x
    rw [mem_rootSet_of_ne hg_ne, aeval_def, eval₂_sub, eval₂_X_pow, eval₂_C, sub_eq_zero]
    constructor
    · intro hx
      have hdiv : (x / β) ^ (Nat.card F - 1) = 1 := by
        rw [div_pow, hx, hβ]
        exact div_self ((map_ne_zero_iff (algebraMap K Kbar) (RingHom.injective _)).mpr hc)
      obtain ⟨a, ha⟩ := exists_algebraMap_units_of_pow_eq_one (F := F) hdiv
      exact ⟨a, by rw [ha, div_mul_cancel₀ _ hβ0]⟩
    · rintro ⟨a, rfl⟩
      let _ := Fintype.ofFinite F
      have ha1 : (a : F) ^ (Nat.card F - 1) = 1 := by
        rw [Nat.card_eq_fintype_card]; exact FiniteField.pow_card_sub_one_eq_one (a : F) a.ne_zero
      rw [mul_pow, ← map_pow, ha1, map_one, one_mul, hβ]
  have hE_eq : E = IntermediateField.adjoin K (g_poly.rootSet Kbar) := by
    refine le_antisymm (IntermediateField.adjoin_le_iff.mpr fun x hx ↦ ?_)
      (IntermediateField.adjoin_le_iff.mpr fun x hx ↦ ?_)
    · rw [Set.mem_singleton_iff] at hx; subst hx
      exact IntermediateField.subset_adjoin _ _ (by rw [hrootSet_g]; exact ⟨1, by simp⟩)
    · rw [hrootSet_g] at hx; obtain ⟨a, rfl⟩ := hx
      exact mul_mem
        (by rw [IsScalarTower.algebraMap_apply F K Kbar]
            exact IntermediateField.algebraMap_mem E _)
        (IntermediateField.subset_adjoin K {β} (Set.mem_singleton β))
  have hE_sf : g_poly.IsSplittingField K E := by
    rw [hE_eq]; exact IntermediateField.adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)
  have hE_fd : FiniteDimensional K E := Polynomial.IsSplittingField.finiteDimensional E g_poly
  have hE_gal : IsGalois K E := by
    have : Normal K E := Normal.of_isSplittingField g_poly
    have : Algebra.IsSeparable K E := by
      rw [hE_eq, IntermediateField.isSeparable_adjoin_iff_isSeparable]
      exact fun x hx ↦ hg_sep.of_dvd (minpoly.dvd K x (mem_rootSet.mp hx).2)
    exact ⟨⟩
  let f_poly : K[X] := carlitzPolyMap F K N
  have hf_ne : f_poly ≠ 0 := carlitzPolyMap_ne_zero (IsFractionRing.injective F[X] K) hN
  have hf_sep : f_poly.Separable := separable_carlitzPolyMap (IsFractionRing.injective F[X] K) hN
  have hL_eq : L = IntermediateField.adjoin K ((f_poly * g_poly).rootSet Kbar) := by
    have hroots : (f_poly * g_poly).rootSet Kbar = f_poly.rootSet Kbar ∪ g_poly.rootSet Kbar := by
      ext x
      simp only [mem_rootSet_of_ne (mul_ne_zero hf_ne hg_ne), mem_rootSet_of_ne hf_ne,
        mem_rootSet_of_ne hg_ne, Set.mem_union, map_mul, mul_eq_zero]
    rw [hroots, IntermediateField.adjoin_union]
    exact congrArg₂ (· ⊔ ·) (cyclotomicSubfield_def F N) hE_eq
  have hL_sf : (f_poly * g_poly).IsSplittingField K L := by
    rw [hL_eq]; exact IntermediateField.adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)
  have hL_fd : FiniteDimensional K L :=
    Polynomial.IsSplittingField.finiteDimensional L (f_poly * g_poly)
  have hL_gal : IsGalois K L := by
    have : Normal K L := Normal.of_isSplittingField (f_poly * g_poly)
    have : Algebra.IsSeparable K L := by
      rw [hL_eq, IntermediateField.isSeparable_adjoin_iff_isSeparable]
      intro x hx
      have hfg : aeval x f_poly = 0 ∨ aeval x g_poly = 0 := by
        simpa [map_mul] using (mem_rootSet_of_ne (mul_ne_zero hf_ne hg_ne)).mp hx
      rcases hfg with hfx | hgx
      · exact hf_sep.of_dvd (minpoly.dvd K x hfx)
      · exact hg_sep.of_dvd (minpoly.dvd K x hgx)
    exact ⟨⟩
  exact ⟨hE_fd, hE_gal, hL_fd, hL_gal⟩

private theorem twistedGal_restrict_compat {c : RatFunc F} (hc : c ≠ 0) {N : F[X]} (hN : N ≠ 0)
    {β : AlgebraicClosure (RatFunc F)} (hβ0 : β ≠ 0)
    (hβ : β ^ (Nat.card F - 1) = algebraMap (RatFunc F) (AlgebraicClosure (RatFunc F)) c)
    (hT_le_L : twistedTorsionSubfield F c N ≤
      cyclotomicSubfield F N ⊔
        IntermediateField.adjoin (RatFunc F) ({β} : Set (AlgebraicClosure (RatFunc F))))
    (σ : ↥(cyclotomicSubfield F N ⊔
        IntermediateField.adjoin (RatFunc F) ({β} : Set (AlgebraicClosure (RatFunc F))))
      ≃ₐ[RatFunc F]
      ↥(cyclotomicSubfield F N ⊔
        IntermediateField.adjoin (RatFunc F) ({β} : Set (AlgebraicClosure (RatFunc F))))) :
    let K := RatFunc F
    let KN := cyclotomicSubfield F N
    let E := IntermediateField.adjoin K ({β} : Set (AlgebraicClosure K))
    let L := KN ⊔ E
    let T := twistedTorsionSubfield F c N
    let _ : Algebra KN L := (IntermediateField.inclusion (le_sup_left : KN ≤ L)).toRingHom.toAlgebra
    have _ : IsScalarTower K KN L := IsScalarTower.of_algebraMap_eq fun _ ↦ Subtype.ext rfl
    let _ : Algebra E L := (IntermediateField.inclusion (le_sup_right : E ≤ L)).toRingHom.toAlgebra
    have _ : IsScalarTower K E L := IsScalarTower.of_algebraMap_eq fun _ ↦ Subtype.ext rfl
    let _ : Algebra T L := (IntermediateField.inclusion hT_le_L).toRingHom.toAlgebra
    have _ : IsScalarTower K T L := IsScalarTower.of_algebraMap_eq fun _ ↦ Subtype.ext rfl
    have _ : Normal K KN := (cyclotomicSubfield_isGalois hN).to_normal
    have _ : Normal K E := (kummerExtension_isGalois_and_sup hc hβ0 hβ hN).2.1.to_normal
    have _ : Normal K T := (twistedTorsionSubfield_isGalois c hN).to_normal
    let βE : E := ⟨β, IntermediateField.subset_adjoin K {β} (Set.mem_singleton β)⟩
    have hβE0 : βE ≠ 0 := fun h0 ↦ hβ0 (congrArg Subtype.val h0)
    have hβE_pow : βE ^ (Nat.card F - 1) = algebraMap K E c := Subtype.ext (by simpa [βE] using hβ)
    let χE := kummerRootChar E hβE0 dvd_rfl hβE_pow
    let ι : Fˣ →* (F[X] ⧸ Ideal.span {N})ˣ :=
      Units.map ((Ideal.Quotient.mk (Ideal.span {N})).comp C).toMonoidHom
    twistedGalToUnitsQuot F hc hN (AlgEquiv.restrictNormalHom T σ) =
      (ι (χE (AlgEquiv.restrictNormalHom E σ)))⁻¹ *
        galEquivUnitsQuot F hN (AlgEquiv.restrictNormalHom KN σ) := by
  intro K KN E L T _ _ _ _ _ _ _ _ _ βE hβE0 hβE_pow χE ι
  let Kbar := AlgebraicClosure K
  have := isScalarTower_poly_ratFunc_algClosure (F := F)
  have := isScalarTower_F_poly_algClosure (F := F)
  have := isScalarTower_F_ratFunc_algClosure (F := F)
  let _ := isScalarTower_F_ratFunc_intermediateField (F := F) T
  let _ := isScalarTower_F_ratFunc_intermediateField (F := F) KN
  let _ := isScalarTower_F_ratFunc_intermediateField (F := F) E
  have hα0 : β⁻¹ ≠ 0 := inv_ne_zero hβ0
  have hα : algebraMap K Kbar c * β⁻¹ ^ (Nat.card F - 1) = 1 := by
    rw [inv_pow, hβ, mul_inv_cancel₀ ((map_ne_zero_iff _ (RingHom.injective _)).mpr hc)]
  let σKN := AlgEquiv.restrictNormalHom KN σ
  let σE := AlgEquiv.restrictNormalHom E σ
  let σT := AlgEquiv.restrictNormalHom T σ
  obtain ⟨m, hm⟩ := Ideal.Quotient.mk_surjective
    (galEquivUnitsQuot F hN σKN : F[X] ⧸ Ideal.span {N})
  let a : Fˣ := (χE σE)⁻¹
  let m' : F[X] := C (a : F) * m
  have hm' : (((ι (χE σE))⁻¹ * galEquivUnitsQuot F hN σKN :
      (F[X] ⧸ Ideal.span {N})ˣ) : F[X] ⧸ Ideal.span {N}) =
      Ideal.Quotient.mk (Ideal.span {N}) m' := by
    rw [Units.val_mul, ← map_inv, ← hm]; simp [ι, m', a, map_mul]
  refine twistedGalToUnitsQuot_eq_of_act hc hN σT hm' fun x hx ↦ Subtype.ext ?_
  rw [aeval_twistedPoly] at hx ⊢
  have hT_tor : twistedHom F c Kbar N x.1 = 0 :=
    (algHom_twistedHom (F := F) T.val c N x).symm.trans (by rw [hx, map_zero])
  let y : Kbar := β * x.1
  have hx_eq : x.1 = β⁻¹ * y := by dsimp only [y]; rw [inv_mul_cancel_left₀ hβ0]
  have hy_tor : carlitzHom F Kbar N y = 0 := by
    have hconj := twistedHom_mul_eq_mul_carlitzHom (F := F) (B := Kbar) hα N y
    rw [← hx_eq, hT_tor] at hconj; exact (mul_eq_zero.mp hconj.symm).resolve_left hα0
  have hy_mem : y ∈ KN := by
    change y ∈ cyclotomicSubfield F N
    rw [cyclotomicSubfield_def]; apply IntermediateField.subset_adjoin
    rw [mem_rootSet_of_ne (carlitzPolyMap_ne_zero (IsFractionRing.injective F[X] K) hN),
      carlitzPolyMap_def, aeval_map_algebraMap, aeval_carlitzPoly]
    exact hy_tor
  have : IsScalarTower F F[X] KN :=
    IsScalarTower.of_algebraMap_smul fun r z ↦
      Subtype.ext (IsScalarTower.algebraMap_smul F[X] r z.1)
  have hσy : (σ ⟨y, (le_sup_left : KN ≤ L) hy_mem⟩ : Kbar) = carlitzHom F Kbar m y := by
    have h1 : ((σKN ⟨y, hy_mem⟩ : KN) : Kbar) = (σ ⟨y, (le_sup_left : KN ≤ L) hy_mem⟩ : Kbar) :=
      congrArg Subtype.val (AlgEquiv.restrictNormal_commutes σ KN ⟨y, hy_mem⟩)
    have hKN_tor : carlitzHom F KN N ⟨y, hy_mem⟩ = 0 := Subtype.ext <| by
      simpa using
        (algHom_carlitzHom (F := F) (KN.val.restrictScalars F[X]) N ⟨y, hy_mem⟩).trans hy_tor
    have h2 := galToUnitsQuot_mk_apply hN σKN (by rw [← galEquivUnitsQuot_apply, hm])
      ⟨toCarlitz ⟨y, hy_mem⟩, mem_torsion_iff.mpr hKN_tor⟩
    rw [← h1, h2]
    simpa using algHom_carlitzHom (F := F) (KN.val.restrictScalars F[X]) m ⟨y, hy_mem⟩
  have hσα : (σ ⟨β⁻¹, (le_sup_right : E ≤ L) (inv_mem βE.2)⟩ : Kbar) =
      algebraMap F Kbar (a : F) * β⁻¹ := by
    have hσβ : (σ ⟨β, (le_sup_right : E ≤ L) βE.2⟩ : Kbar) =
        algebraMap F Kbar (χE σE : F) * β := by
      have h1 : ((σE βE : E) : Kbar) = (σ ⟨β, (le_sup_right : E ≤ L) βE.2⟩ : Kbar) :=
        congrArg Subtype.val (AlgEquiv.restrictNormal_commutes σ E βE)
      have h2 := congrArg Subtype.val (kummerRootChar_spec E hβE0 dvd_rfl hβE_pow σE)
      rw [← h1, h2, MulMemClass.coe_mul]
      exact congrArg (· * β) (IsScalarTower.algebraMap_apply F K Kbar (χE σE : F)).symm
    have hα_L : (⟨β⁻¹, (le_sup_right : E ≤ L) (inv_mem βE.2)⟩ : L) =
        (⟨β, (le_sup_right : E ≤ L) βE.2⟩ : L)⁻¹ := Subtype.ext rfl
    have hcoe_inv : (((σ ⟨β, (le_sup_right : E ≤ L) βE.2⟩)⁻¹ : L) : Kbar) =
        (σ ⟨β, (le_sup_right : E ≤ L) βE.2⟩ : Kbar)⁻¹ := rfl
    rw [hα_L, map_inv₀, hcoe_inv, hσβ, mul_inv, ← map_inv₀]; simp [a]
  have hprod_L : (⟨x.1, hT_le_L x.2⟩ : L) =
      (⟨β⁻¹, (le_sup_right : E ≤ L) (inv_mem βE.2)⟩ : L) * ⟨y, (le_sup_left : KN ≤ L) hy_mem⟩ :=
    Subtype.ext hx_eq
  have hσTx : ((σT x : T) : Kbar) = (σ ⟨x.1, hT_le_L x.2⟩ : Kbar) :=
    congrArg Subtype.val (AlgEquiv.restrictNormal_commutes σ T x)
  have hTm' : ((twistedHom F c T m' x : T) : Kbar) = twistedHom F c Kbar m' x.1 :=
    algHom_twistedHom (F := F) T.val c m' x
  rw [hσTx, hprod_L, map_mul, MulMemClass.coe_mul, hσα, hσy, hTm', hx_eq,
    twistedHom_mul_eq_mul_carlitzHom hα, carlitzHom_mul_apply, carlitzHom_C_apply, Algebra.smul_def]
  ring

private theorem fiberProduct_range_eq {G U : Type*} [Group G] [Group U] [Finite G] [Finite U]
    {H_E : Subgroup Fˣ} (d_L : ℕ) (resU : G →* U) (hresU_surj : Function.Surjective resU)
    (χ : G →* H_E) (ψ : U →* Fˣ) (hΦ_inj : Function.Injective (MonoidHom.prod resU χ))
    (hcompat : ∀ σ : G, (χ σ : Fˣ) ^ d_L = ψ (resU σ))
    (hker_card : Nat.card resU.ker = d_L)
    (hf_ker_card : Nat.card ((powMonoidHom d_L).comp H_E.subtype).ker = d_L)
    (hψ_range : ψ.range = ((powMonoidHom d_L).comp H_E.subtype).range) :
    (MonoidHom.prod resU χ).range =
      { carrier := {p : U × H_E | (p.2 : Fˣ) ^ d_L = ψ p.1}
        one_mem' := by simp
        mul_mem' := fun {p q} hp hq ↦ by
          change ((p.2 : Fˣ) * (q.2 : Fˣ)) ^ d_L = ψ (p.1 * q.1); rw [mul_pow, map_mul, hp, hq]
        inv_mem' := fun {p} hp ↦ by
          change ((p.2 : Fˣ)⁻¹) ^ d_L = ψ p.1⁻¹; rw [inv_pow, map_inv, hp] } := by
  classical
  let _ := Fintype.ofFinite G; let _ := Fintype.ofFinite U; let _ := Fintype.ofFinite F
  let Φ := MonoidHom.prod resU χ
  let f_pow : H_E →* Fˣ := (powMonoidHom d_L).comp H_E.subtype
  let P : Subgroup (U × H_E) :=
    { carrier := {p | (p.2 : Fˣ) ^ d_L = ψ p.1}
      one_mem' := by simp
      mul_mem' := fun {p q} hp hq ↦ by
        change ((p.2 : Fˣ) * (q.2 : Fˣ)) ^ d_L = ψ (p.1 * q.1); rw [mul_pow, map_mul, hp, hq]
      inv_mem' := fun {p} hp ↦ by
        change ((p.2 : Fˣ)⁻¹) ^ d_L = ψ p.1⁻¹; rw [inv_pow, map_inv, hp] }
  have hΦ_le_P : Φ.range ≤ P := by rintro _ ⟨σ, rfl⟩; exact hcompat σ
  have hcard_G : Nat.card G = Nat.card U * d_L := by
    have h1 := Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective resU hresU_surj).toEquiv
    rw [← Subgroup.index_eq_card] at h1
    rw [← Subgroup.card_mul_index resU.ker, h1, hker_card, mul_comm]
  have hcard_P : Nat.card P = Nat.card U * d_L := by
    let π₁ : P →* U := (MonoidHom.fst _ _).comp P.subtype
    have hπ₁_surj : Function.Surjective π₁ := fun u ↦ by
      obtain ⟨cE, hcE⟩ : ψ u ∈ f_pow.range := by rw [← hψ_range]; exact ⟨u, rfl⟩
      exact ⟨⟨(u, cE), hcE⟩, rfl⟩
    have h1 := Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective π₁ hπ₁_surj).toEquiv
    rw [← Subgroup.index_eq_card] at h1
    have hker_P : Nat.card π₁.ker = d_L := by
      let eP : π₁.ker ≃ f_pow.ker :=
        { toFun := fun x ↦ ⟨x.1.1.2, by
            have hmem : (x.1.1.2 : Fˣ) ^ d_L = ψ x.1.1.1 := x.1.2
            have hfst : x.1.1.1 = 1 := x.2
            rw [hfst, map_one] at hmem; exact hmem⟩
          invFun := fun y ↦
            ⟨⟨(1, y.1), by change (y.1 : Fˣ) ^ d_L = ψ 1; rw [map_one]; exact y.2⟩, rfl⟩
          left_inv := fun x ↦ Subtype.ext (Subtype.ext (Prod.ext x.2.symm rfl))
          right_inv := fun _ ↦ rfl }
      rw [Nat.card_congr eP, hf_ker_card]
    rw [← Subgroup.card_mul_index π₁.ker, h1, hker_P, mul_comm]
  have hcard_Φ : Nat.card Φ.range = Nat.card P := by
    rw [hcard_P, ← hcard_G]
    exact (Nat.card_congr (Equiv.ofBijective Φ.rangeRestrict
      ⟨fun _ _ h ↦ hΦ_inj (congrArg Subtype.val h), Φ.rangeRestrict_surjective⟩)).symm
  have hfin_eq : (Φ.range : Set (U × H_E)).toFinset = (P : Set (U × H_E)).toFinset := by
    refine Finset.eq_of_subset_of_card_le (Set.toFinset_subset_toFinset.mpr hΦ_le_P) ?_
    have h1 : (Φ.range : Set (U × H_E)).toFinset.card = Nat.card Φ.range := by
      rw [Set.toFinset_card, Nat.card_eq_fintype_card]
      exact Fintype.card_congr (Equiv.refl _)
    have h2 : (P : Set (U × H_E)).toFinset.card = Nat.card P := by
      rw [Set.toFinset_card, Nat.card_eq_fintype_card]
      exact Fintype.card_congr (Equiv.refl _)
    omega
  ext p
  have hmem : p ∈ (Φ.range : Set (U × H_E)).toFinset ↔ p ∈ (P : Set (U × H_E)).toFinset := by
    rw [hfin_eq]
  rw [Set.mem_toFinset, Set.mem_toFinset] at hmem
  exact hmem

/-- **Gekeler's Theorem 3.13** (J. Number Theory 163, 2016, Theorem 3.13): for every nonzero
$\Delta \in F[T]$ and nonzero modulus $N \in F[T]$, the image of the mod-$N$ twisted Carlitz Galois
representation $\mathrm{Gal}(K(\rho^\Delta[N])/K) \hookrightarrow (F[T]/(N))^\times$ has index
equal to `Carlitz.twistedDefect F Δ N`. -/
theorem index_twistedGalToUnitsQuot_range {Δ N : F[X]} (hΔ : Δ ≠ 0) (hN : N ≠ 0) :
    (twistedGalToUnitsQuot F
      ((map_ne_zero_iff (algebraMap F[X] (RatFunc F))
        (IsFractionRing.injective F[X] (RatFunc F))).mpr hΔ) hN).range.index =
      twistedDefect F Δ N := by
  classical
  let K := RatFunc F; let Kbar := AlgebraicClosure K
  let c : K := algebraMap F[X] K Δ
  have hc : c ≠ 0 := (map_ne_zero_iff (algebraMap F[X] K) (IsFractionRing.injective F[X] K)).mpr hΔ
  have hq1 : 1 ≤ Nat.card F - 1 := Nat.sub_pos_of_lt Finite.one_lt_card
  have := isScalarTower_poly_ratFunc_algClosure (F := F)
  have := isScalarTower_F_poly_algClosure (F := F)
  have := isScalarTower_F_ratFunc_algClosure (F := F)
  obtain ⟨α, hα0, hα⟩ := exists_twisted_conjugator (F := F) hc
  let β : Kbar := α⁻¹
  have hβ0 : β ≠ 0 := inv_ne_zero hα0
  have hβ_pow : β ^ (Nat.card F - 1) = algebraMap K Kbar c := by
    dsimp only [β]; rw [inv_pow, eq_inv_of_mul_eq_one_right hα, inv_inv]
  let KN : IntermediateField K Kbar := cyclotomicSubfield F N
  let E : IntermediateField K Kbar := IntermediateField.adjoin K ({β} : Set Kbar)
  let L : IntermediateField K Kbar := KN ⊔ E
  let T : IntermediateField K Kbar := twistedTorsionSubfield F c N
  obtain ⟨hE_fd, hE_gal, hL_fd, hL_gal⟩ := kummerExtension_isGalois_and_sup hc hβ0 hβ_pow hN
  have hKN_fd : FiniteDimensional K KN := cyclotomicSubfield_finiteDimensional N
  have hKN_gal : IsGalois K KN := cyclotomicSubfield_isGalois hN
  have hT_gal : IsGalois K T := twistedTorsionSubfield_isGalois c hN
  have hβ_mem_E : β ∈ E := IntermediateField.subset_adjoin K {β} (Set.mem_singleton β)
  have hT_le_L : T ≤ L := by
    have hle1 : IntermediateField.adjoin K ({α} : Set Kbar) ≤ E :=
      IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr
        (by rw [show α = β⁻¹ from (inv_inv α).symm]; exact inv_mem hβ_mem_E))
    exact (twistedTorsionSubfield_le_sup_adjoin hα0 hα hN).trans (sup_le_sup_left hle1 KN)
  let _ := isScalarTower_F_ratFunc_intermediateField (F := F) KN
  let _ := isScalarTower_F_ratFunc_intermediateField (F := F) E
  let _ := isScalarTower_F_ratFunc_intermediateField (F := F) L
  let _ : Algebra KN L := (IntermediateField.inclusion (le_sup_left : KN ≤ L)).toRingHom.toAlgebra
  have : IsScalarTower K KN L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let _ : Algebra E L := (IntermediateField.inclusion (le_sup_right : E ≤ L)).toRingHom.toAlgebra
  have : IsScalarTower K E L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let _ : Algebra T L := (IntermediateField.inclusion hT_le_L).toRingHom.toAlgebra
  have : IsScalarTower K T L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let resLKN : (L ≃ₐ[K] L) →* (KN ≃ₐ[K] KN) := AlgEquiv.restrictNormalHom KN
  let resLE : (L ≃ₐ[K] L) →* (E ≃ₐ[K] E) := AlgEquiv.restrictNormalHom E
  let resLT : (L ≃ₐ[K] L) →* (T ≃ₐ[K] T) := AlgEquiv.restrictNormalHom T
  have hresLKN_surj : Function.Surjective resLKN := AlgEquiv.restrictNormalHom_surjective L
  have hresLE_surj : Function.Surjective resLE := AlgEquiv.restrictNormalHom_surjective L
  have hresLT_surj : Function.Surjective resLT := AlgEquiv.restrictNormalHom_surjective L
  have hresLKN_apply : ∀ (σ : L ≃ₐ[K] L) (x : KN),
      (resLKN σ x : Kbar) = (σ ⟨x.1, (le_sup_left : KN ≤ L) x.2⟩ : Kbar) := fun σ x ↦
    congrArg Subtype.val (AlgEquiv.restrictNormal_commutes σ KN x)
  have hresLE_apply : ∀ (σ : L ≃ₐ[K] L) (x : E),
      (resLE σ x : Kbar) = (σ ⟨x.1, (le_sup_right : E ≤ L) x.2⟩ : Kbar) := fun σ x ↦
    congrArg Subtype.val (AlgEquiv.restrictNormal_commutes σ E x)
  let βE : E := ⟨β, hβ_mem_E⟩
  have hβE0 : βE ≠ 0 := fun h0 ↦ hβ0 (congrArg Subtype.val h0)
  have hβE_pow : βE ^ (Nat.card F - 1) = algebraMap K E c :=
    Subtype.ext (by simpa [βE] using hβ_pow)
  let χE : (E ≃ₐ[K] E) →* Fˣ := kummerRootChar E hβE0 dvd_rfl hβE_pow
  have hχE_spec : ∀ σ : E ≃ₐ[K] E, σ βE = algebraMap F E (χE σ : F) * βE :=
    kummerRootChar_spec E hβE0 dvd_rfl hβE_pow
  have hσβ_val : ∀ σ : L ≃ₐ[K] L,
      (σ ⟨β, (le_sup_right : E ≤ L) hβ_mem_E⟩ : Kbar) =
        algebraMap F Kbar (χE (resLE σ) : F) * β := by
    intro σ
    have hE_alg : ∀ r : F, ((algebraMap F E r : E) : Kbar) = algebraMap F Kbar r := fun _ ↦ rfl
    simpa [βE, hE_alg] using
      (hresLE_apply σ βE).symm.trans (congrArg Subtype.val (hχE_spec (resLE σ)))
  have hχE_inj : Function.Injective χE := (injective_iff_map_eq_one χE).mpr fun σ hσ ↦
    algEquiv_eq_one_of_adjoin rfl fun z hz ↦ by
      rw [Set.mem_singleton_iff] at hz; subst hz
      simpa [hσ, βE] using congrArg Subtype.val (hχE_spec σ)
  let H_E : Subgroup Fˣ := χE.range
  let H_L : Subgroup Fˣ := resLKN.ker.map (χE.comp resLE)
  have hHL_le_HE : H_L ≤ H_E := by rintro x ⟨σ, _, rfl⟩; exact ⟨resLE σ, rfl⟩
  let _ := Fintype.ofFinite F
  let d_E : ℕ := Nat.card H_E; let d_L : ℕ := Nat.card H_L
  have hdE_dvd : d_E ∣ Nat.card F - 1 := by
    have h1 : d_E ∣ Nat.card Fˣ := Subgroup.card_subgroup_dvd_card H_E
    rwa [Nat.card_eq_fintype_card (α := Fˣ), Fintype.card_units, ← Nat.card_eq_fintype_card] at h1
  have hdL_dvd_dE : d_L ∣ d_E := Subgroup.card_dvd_of_le hHL_le_HE
  have hdL_dvd : d_L ∣ Nat.card F - 1 := dvd_trans hdL_dvd_dE hdE_dvd
  have hdL_pos : 0 < d_L := Finite.card_pos
  let m₀ : ℕ := (Nat.card F - 1) / d_E; let m_max : ℕ := (Nat.card F - 1) / d_L
  have hm₀_pos : 1 ≤ m₀ := Nat.pos_of_dvd_of_pos (Nat.div_dvd_of_dvd hdE_dvd) hq1
  have hm_max_pos : 1 ≤ m_max := Nat.pos_of_dvd_of_pos (Nat.div_dvd_of_dvd hdL_dvd) hq1
  have hm₀_mul : d_E * m₀ = Nat.card F - 1 := Nat.mul_div_cancel' hdE_dvd
  have hm_max_mul : d_L * m_max = Nat.card F - 1 := Nat.mul_div_cancel' hdL_dvd
  have hm₀_dvd_m_max : m₀ ∣ m_max := by
    obtain ⟨t, ht⟩ := hdL_dvd_dE
    exact ⟨t, Nat.eq_of_mul_eq_mul_left hdL_pos (by rw [hm_max_mul, ← hm₀_mul, ht]; ring)⟩
  have hm₀_dvd_deg : m₀ ∣ Δ.natDegree := by
    have hmem_fix : βE ^ d_E ∈ IntermediateField.fixedField (⊤ : Subgroup (E ≃ₐ[K] E)) := by
      intro ⟨σ, _⟩
      change σ (βE ^ d_E) = βE ^ d_E
      rw [map_pow, hχE_spec, mul_pow, ← map_pow, ← Units.val_pow_eq_pow_val,
        (subgroup_units_mem_iff_pow_card_eq_one H_E (χE σ)).mp ⟨σ, rfl⟩,
        Units.val_one, map_one, one_mul]
    rw [IsGalois.fixedField_top, IntermediateField.mem_bot] at hmem_fix
    obtain ⟨xK, hxK⟩ := hmem_fix
    apply dvd_natDegree_of_pow_eq_in_ratFunc hΔ (x := xK)
    apply RingHom.injective (algebraMap K Kbar)
    have hxK' : algebraMap K Kbar xK = β ^ d_E := by simpa [βE] using congrArg Subtype.val hxK
    rw [map_pow, hxK', ← pow_mul, hm₀_mul, hβ_pow]
  have hβ_dL_mem_KN : β ^ d_L ∈ KN := by
    have : IsGalois KN L := IsGalois.tower_top_of_isGalois K KN L
    have : FiniteDimensional KN L := FiniteDimensional.right K KN L
    let βL : L := ⟨β, (le_sup_right : E ≤ L) hβ_mem_E⟩
    have hmem_fix : βL ^ d_L ∈ IntermediateField.fixedField (⊤ : Subgroup (L ≃ₐ[KN] L)) := by
      intro ⟨τ, _⟩
      let σ : L ≃ₐ[K] L := τ.restrictScalars K
      have hσ_ker : σ ∈ resLKN.ker := by
        rw [MonoidHom.mem_ker]; ext y
        change (resLKN σ y : Kbar) = y.1; rw [hresLKN_apply]
        exact congrArg Subtype.val (τ.commutes y)
      have hpow1 : (χE (resLE σ)) ^ d_L = 1 :=
        (subgroup_units_mem_iff_pow_card_eq_one H_L _).mp ⟨σ, hσ_ker, rfl⟩
      apply Subtype.ext
      change (σ (βL ^ d_L) : Kbar) = β ^ d_L
      rw [map_pow, SubmonoidClass.coe_pow, hσβ_val σ, mul_pow, ← map_pow,
        ← Units.val_pow_eq_pow_val, hpow1, Units.val_one, map_one, one_mul]
    rw [IsGalois.fixedField_top, IntermediateField.mem_bot] at hmem_fix
    obtain ⟨y, hy⟩ := hmem_fix
    have hval : (y : Kbar) = β ^ d_L := by
      have h1 := congrArg Subtype.val hy
      simpa only [RingHom.algebraMap_toAlgebra, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        IntermediateField.coe_inclusion, SubmonoidClass.coe_pow, βL] using h1
    exact hval ▸ y.2
  let β₀ : KN := ⟨β ^ d_L, hβ_dL_mem_KN⟩
  have hβ₀_ne : β₀ ≠ 0 := fun h0 ↦ pow_ne_zero d_L hβ0 (congrArg Subtype.val h0)
  have hβ₀_pow : β₀ ^ m_max = algebraMap F[X] KN Δ := Subtype.ext <| by
    change (β ^ d_L) ^ m_max = algebraMap F[X] Kbar Δ
    rw [← pow_mul, hm_max_mul, hβ_pow]; exact (IsScalarTower.algebraMap_apply F[X] K Kbar Δ).symm
  have hm_max_eq : m_max = twistedMaxKummerDivisor F Δ N := by
    apply Nat.dvd_antisymm
    · rw [dvd_twistedMaxKummerDivisor_iff hΔ (Nat.div_dvd_of_dvd hdL_dvd)]
      have hcond := (exists_pow_eq_in_cyclotomicSubfield_iff hN hΔ hm_max_pos
        (Nat.div_dvd_of_dvd hdL_dvd)).mp ⟨β₀, hβ₀_pow⟩
      simpa only [signedLeadingCoeff_def] using hcond
    · let m' := twistedMaxKummerDivisor F Δ N
      have hm'_dvd : m' ∣ Nat.card F - 1 := twistedMaxKummerDivisor_dvd_card_sub_one hΔ N
      have hm'_pos : 1 ≤ m' := twistedMaxKummerDivisor_pos hΔ N
      have hcond' : (∀ Q : F[X], Irreducible Q → ¬ Q ∣ N → m' ∣ multiplicity Q Δ) ∧
          ∃ z : F, z ^ m' = (-1 : F) ^ Δ.natDegree * Δ.leadingCoeff := by
        simpa only [signedLeadingCoeff_def] using
          (dvd_twistedMaxKummerDivisor_iff hΔ hm'_dvd).mp dvd_rfl
      obtain ⟨γ, hγ⟩ := (exists_pow_eq_in_cyclotomicSubfield_iff hN hΔ hm'_pos hm'_dvd).mpr hcond'
      have hγ_pow : (γ : Kbar) ^ m' = algebraMap K Kbar c := by
        have h := congrArg Subtype.val hγ
        simpa only [SubmonoidClass.coe_pow] using
          h.trans (IsScalarTower.algebraMap_apply F[X] K Kbar Δ)
      have hγ_ne : (γ : Kbar) ≠ 0 := fun h0 ↦ by
        rw [h0, zero_pow (by omega)] at hγ_pow
        exact ((map_ne_zero_iff (algebraMap K Kbar) (RingHom.injective _)).mpr hc) hγ_pow.symm
      let r' : ℕ := (Nat.card F - 1) / m'
      have hr'_mul : r' * m' = Nat.card F - 1 := Nat.div_mul_cancel hm'_dvd
      obtain ⟨ζ, hζ⟩ :=
          exists_algebraMap_units_of_pow_eq_one (F := F) (x := β ^ r' / (γ : Kbar)) <| by
        have h1 : (β ^ r' / (γ : Kbar)) ^ m' = 1 := by
          rw [div_pow, ← pow_mul, hr'_mul, hβ_pow, hγ_pow, div_self (hβ_pow ▸ pow_ne_zero _ hβ0)]
        rw [← hr'_mul, mul_comm, pow_mul, h1, one_pow]
      have hβr'_mem : β ^ r' ∈ KN := by
        rw [show β ^ r' = algebraMap F Kbar (ζ : F) * (γ : Kbar) from by
          rw [hζ, div_mul_cancel₀ _ hγ_ne]]
        exact mul_mem
          (by rw [IsScalarTower.algebraMap_apply F K Kbar]
              exact IntermediateField.algebraMap_mem KN _)
          γ.2
      have hpow_r' : ∀ u ∈ H_L, u ^ r' = 1 := by
        rintro u ⟨σ, hσ_ker, rfl⟩
        have hfix_r' : (σ ⟨β ^ r', (le_sup_left : KN ≤ L) hβr'_mem⟩ : Kbar) = β ^ r' := by
          have h1 := hresLKN_apply σ ⟨β ^ r', hβr'_mem⟩
          rw [MonoidHom.mem_ker.mp hσ_ker] at h1; exact h1.symm
        have hpow_eq : (⟨β ^ r', (le_sup_left : KN ≤ L) hβr'_mem⟩ : L) =
            (⟨β, (le_sup_right : E ≤ L) hβ_mem_E⟩ : L) ^ r' := Subtype.ext (by simp)
        have h1 : algebraMap F Kbar ((χE (resLE σ) : F) ^ r') * β ^ r' = 1 * β ^ r' := by
          calc algebraMap F Kbar ((χE (resLE σ) : F) ^ r') * β ^ r'
              = (σ ((⟨β, (le_sup_right : E ≤ L) hβ_mem_E⟩ : L) ^ r') : Kbar) := by
                  rw [map_pow, map_pow, SubmonoidClass.coe_pow, hσβ_val σ, mul_pow]
            _ = (σ ⟨β ^ r', (le_sup_left : KN ≤ L) hβr'_mem⟩ : Kbar) := by rw [← hpow_eq]
            _ = 1 * β ^ r' := by rw [hfix_r', one_mul]
        exact Units.ext <| RingHom.injective (algebraMap F Kbar) <| by
          simpa [Units.val_pow_eq_pow_val] using mul_right_cancel₀ (pow_ne_zero r' hβ0) h1
      obtain ⟨gL, hgL⟩ := IsCyclic.exists_generator (α := H_L)
      have hdL_dvd_r' : d_L ∣ r' := by
        dsimp only [d_L]; rw [← orderOf_eq_card_of_forall_mem_zpowers hgL]
        exact orderOf_dvd_iff_pow_eq_one.mpr (Subtype.ext (hpow_r' gL.1 gL.2))
      obtain ⟨t, ht⟩ := hdL_dvd_r'
      exact ⟨t, Nat.eq_of_mul_eq_mul_left hdL_pos <| by
        calc d_L * m_max = Nat.card F - 1 := hm_max_mul
          _ = r' * m' := hr'_mul.symm
          _ = (d_L * t) * m' := by rw [ht]
          _ = d_L * (m' * t) := by ring⟩
  let ψKN := kummerRootChar KN hβ₀_ne (Nat.div_dvd_of_dvd hdL_dvd) (hβ₀_pow.trans rfl)
  let ψ : (F[X] ⧸ Ideal.span {N})ˣ →* Fˣ := ψKN.comp (galEquivUnitsQuot F hN).symm.toMonoidHom
  have hψ_spec : ∀ u : (F[X] ⧸ Ideal.span {N})ˣ,
      (galEquivUnitsQuot F hN).symm u β₀ = algebraMap F KN (ψ u : F) * β₀ := fun _ ↦
    kummerRootChar_spec KN hβ₀_ne (Nat.div_dvd_of_dvd hdL_dvd) (hβ₀_pow.trans rfl) _
  have hcompat_ψ : ∀ σ : L ≃ₐ[K] L,
      (χE (resLE σ)) ^ d_L = ψ (galEquivUnitsQuot F hN (resLKN σ)) := fun σ ↦ by
    apply Units.ext; apply RingHom.injective (algebraMap F Kbar)
    apply mul_right_cancel₀ (pow_ne_zero d_L hβ0)
    have hpow_eq : (⟨β ^ d_L, (le_sup_left : KN ≤ L) hβ_dL_mem_KN⟩ : L) =
        (⟨β, (le_sup_right : E ≤ L) hβ_mem_E⟩ : L) ^ d_L := Subtype.ext (by simp)
    have hL1 : (σ ⟨β ^ d_L, (le_sup_left : KN ≤ L) hβ_dL_mem_KN⟩ : Kbar) =
        algebraMap F Kbar ((χE (resLE σ) : F) ^ d_L) * β ^ d_L := by
      rw [hpow_eq, map_pow, SubmonoidClass.coe_pow, hσβ_val σ, mul_pow, map_pow]
    have hL2 : (σ ⟨β ^ d_L, (le_sup_left : KN ≤ L) hβ_dL_mem_KN⟩ : Kbar) =
        algebraMap F Kbar (ψ (galEquivUnitsQuot F hN (resLKN σ)) : F) * β ^ d_L := by
      have h2 := hψ_spec (galEquivUnitsQuot F hN (resLKN σ))
      rw [MulEquiv.symm_apply_apply] at h2
      have hKN_alg : ∀ r : F, ((algebraMap F KN r : KN) : Kbar) = algebraMap F Kbar r := fun _ ↦ rfl
      simpa [β₀, hKN_alg] using (hresLKN_apply σ β₀).symm.trans (congrArg Subtype.val h2)
    rw [Units.val_pow_eq_pow_val, ← hL1, hL2]
  let f_pow : H_E →* Fˣ := (powMonoidHom d_L).comp H_E.subtype
  have hf_pow_ker : Nat.card f_pow.ker = d_L := Nat.card_congr
    { toFun := fun x ↦ ⟨x.1.1, (subgroup_units_mem_iff_pow_card_eq_one H_L x.1.1).mpr x.2⟩
      invFun := fun y ↦
        ⟨⟨y.1, hHL_le_HE y.2⟩, (subgroup_units_mem_iff_pow_card_eq_one H_L y.1).mp y.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  have hψ_range : ψ.range = f_pow.range := by
    ext y; constructor
    · rintro ⟨u, rfl⟩
      obtain ⟨σ, hσ⟩ := hresLKN_surj ((galEquivUnitsQuot F hN).symm u)
      refine ⟨⟨χE (resLE σ), ⟨resLE σ, rfl⟩⟩, ?_⟩
      change (χE (resLE σ)) ^ d_L = ψ u; rw [hcompat_ψ σ, hσ, MulEquiv.apply_symm_apply]
    · rintro ⟨⟨a, σE, rfl⟩, rfl⟩
      obtain ⟨σ, hσ⟩ := hresLE_surj σE
      exact ⟨galEquivUnitsQuot F hN (resLKN σ), by rw [← hcompat_ψ σ, hσ]; rfl⟩
  have hG_card : Nat.card ψ.range = m_max / m₀ := by
    rw [hψ_range]
    have h1 := Nat.card_congr (QuotientGroup.quotientKerEquivRange f_pow).toEquiv
    rw [← Subgroup.index_eq_card] at h1
    have h2 : d_L * Nat.card f_pow.range = d_E := by
      rw [← hf_pow_ker, ← h1, Subgroup.card_mul_index]
    have hmul : d_L * (m_max / m₀) = d_E := Nat.eq_of_mul_eq_mul_right hm₀_pos <| by
      calc d_L * (m_max / m₀) * m₀ = d_L * (m_max / m₀ * m₀) := by ring
        _ = d_E * m₀ := by rw [Nat.div_mul_cancel hm₀_dvd_m_max, hm_max_mul, hm₀_mul]
    exact Nat.eq_of_mul_eq_mul_left hdL_pos (h2.trans hmul.symm)
  let resU := (galEquivUnitsQuot F hN).toMonoidHom.comp resLKN
  let χL : (L ≃ₐ[K] L) →* H_E := (χE.comp resLE).codRestrict H_E fun σ ↦ ⟨resLE σ, rfl⟩
  have hΦ_inj : Function.Injective (MonoidHom.prod resU χL) :=
    (injective_iff_map_eq_one _).mpr fun σ hσ ↦ by
      have h1 : resLKN σ = 1 :=
        (galEquivUnitsQuot F hN).injective (by simpa [resU] using congrArg Prod.fst hσ)
      have h2 : resLE σ = 1 := hχE_inj (by
        have h2' := congrArg (fun p : (F[X] ⧸ Ideal.span {N})ˣ × H_E ↦ (p.2 : Fˣ)) hσ
        change χE (resLE σ) = 1 at h2'
        rw [map_one]; exact h2')
      have hsup : L = IntermediateField.adjoin K ((KN : Set Kbar) ∪ (E : Set Kbar)) := by
        rw [IntermediateField.adjoin_union, IntermediateField.adjoin_self,
          IntermediateField.adjoin_self]
      refine algEquiv_eq_one_of_adjoin hsup fun z hz ↦ ?_
      rcases hz with hzKN | hzE
      · simpa [h1] using (hresLKN_apply σ ⟨z, hzKN⟩).symm
      · simpa [h2] using (hresLE_apply σ ⟨z, hzE⟩).symm
  have hker_card : Nat.card resU.ker = d_L := by
    have hker_eq : resU.ker = resLKN.ker := by ext σ; simp [resU, MonoidHom.mem_ker]
    rw [hker_eq]
    let φker : resLKN.ker →* H_L :=
      { toFun := fun σ ↦ ⟨χE (resLE σ.1), ⟨σ.1, σ.2, rfl⟩⟩
        map_one' := Subtype.ext (by simp), map_mul' := fun _ _ ↦ Subtype.ext (by simp) }
    refine Nat.card_congr (Equiv.ofBijective φker ⟨fun σ₁ σ₂ h ↦ Subtype.ext <| hΦ_inj <|
      Prod.ext ?_ (Subtype.ext (congrArg (fun x : H_L ↦ (x : Fˣ)) h)),
      fun ⟨_, σ, hσ, rfl⟩ ↦ ⟨⟨σ, hσ⟩, rfl⟩⟩)
    change galEquivUnitsQuot F hN (resLKN σ₁.1) = galEquivUnitsQuot F hN (resLKN σ₂.1)
    rw [MonoidHom.mem_ker.mp σ₁.2, MonoidHom.mem_ker.mp σ₂.2]
  have : Finite (F[X] ⧸ Ideal.span {N})ˣ := Finite.of_equiv _ (galEquivUnitsQuot F hN).toEquiv
  have hΦ_range_eq_P := fiberProduct_range_eq d_L resU
    ((galEquivUnitsQuot F hN).surjective.comp hresLKN_surj) χL ψ hΦ_inj hcompat_ψ
    hker_card hf_pow_ker hψ_range
  let ι : Fˣ →* (F[X] ⧸ Ideal.span {N})ˣ :=
    Units.map ((Ideal.Quotient.mk (Ideal.span {N})).comp C).toMonoidHom
  have hrep_compat : ∀ σ : L ≃ₐ[K] L,
      twistedGalToUnitsQuot F hc hN (resLT σ) =
        (ι (χE (resLE σ)))⁻¹ * galEquivUnitsQuot F hN (resLKN σ) := fun σ ↦
    twistedGal_restrict_compat hc hN hβ0 hβ_pow hT_le_L σ
  have hψ_scalar : ∀ a : Fˣ, ψ (ι a) = a ^ (Δ.natDegree * d_L) := fun a ↦ by
    have hσ : (galEquivUnitsQuot F hN ((galEquivUnitsQuot F hN).symm (ι a)) :
        F[X] ⧸ Ideal.span {N}) = Ideal.Quotient.mk (Ideal.span {N}) (C (a : F)) := by
      rw [MulEquiv.apply_symm_apply]; rfl
    have h1 := gal_apply_of_pow_eq_in_cyclotomicSubfield hN hΔ hm_max_pos
      (Nat.div_dvd_of_dvd hdL_dvd) hβ₀_pow ((galEquivUnitsQuot F hN).symm (ι a)) a hσ
    have hdiv_eq : (Nat.card F - 1) / m_max = d_L := Nat.eq_of_mul_eq_mul_right hm_max_pos <| by
      rw [Nat.div_mul_cancel (Nat.div_dvd_of_dvd hdL_dvd), hm_max_mul]
    rw [hdiv_eq, hψ_spec (ι a)] at h1
    exact Units.ext <| RingHom.injective (algebraMap F KN) <| by
      simpa [Units.val_pow_eq_pow_val] using mul_right_cancel₀ hβ₀_ne h1
  let k : ℕ := Int.natAbs ((Δ.natDegree : ℤ) - 1)
  have hrange_eq : (twistedGalToUnitsQuot F hc hN).range =
      (powMonoidHom (α := ψ.range) k).range.comap ψ.rangeRestrict := by
    ext w; rw [Subgroup.mem_comap, MonoidHom.mem_range]; constructor
    · rintro ⟨τ, rfl⟩
      obtain ⟨σ, rfl⟩ := hresLT_surj τ
      rw [hrep_compat σ]
      have hrel := hcompat_ψ σ
      have hψw : ψ ((ι (χE (resLE σ)))⁻¹ * galEquivUnitsQuot F hN (resLKN σ)) =
          ((χE (resLE σ)) ^ d_L) ^ (1 - (Δ.natDegree : ℤ)) := by
        rw [map_mul, map_inv, hψ_scalar, ← hrel, mul_comm Δ.natDegree d_L, pow_mul,
          ← zpow_natCast, ← zpow_neg]
        conv_lhs => rhs; rw [← zpow_one ((χE (resLE σ)) ^ d_L)]
        rw [← zpow_add, neg_add_eq_sub]
      let y0 : ψ.range := ⟨(χE (resLE σ)) ^ d_L, by rw [hrel]; exact ⟨_, rfl⟩⟩
      by_cases hD0 : Δ.natDegree = 0
      · refine ⟨y0, Subtype.ext ?_⟩
        change ((χE (resLE σ)) ^ d_L) ^ k =
          ψ ((ι (χE (resLE σ)))⁻¹ * galEquivUnitsQuot F hN (resLKN σ))
        have hk1 : k = 1 := by simp [k, hD0]
        rw [hk1, pow_one, hψw, hD0]; simp
      · refine ⟨y0⁻¹, Subtype.ext ?_⟩
        change (((χE (resLE σ)) ^ d_L)⁻¹) ^ k =
          ψ ((ι (χE (resLE σ)))⁻¹ * galEquivUnitsQuot F hN (resLKN σ))
        have hk_eq : (k : ℤ) = (Δ.natDegree : ℤ) - 1 := by dsimp only [k]; omega
        rw [hψw, inv_pow, ← zpow_natCast, hk_eq, ← zpow_neg, neg_sub]
    · rintro ⟨⟨y, hy_mem⟩, hy_eq⟩
      have hy_pow : y ^ k = ψ w := congrArg Subtype.val hy_eq
      obtain ⟨cE, hcE⟩ : y ∈ f_pow.range := by rwa [← hψ_range]
      let c_use : H_E := if Δ.natDegree = 0 then cE else cE⁻¹
      have hmemΦ : (ι (c_use : Fˣ) * w, c_use) ∈ (MonoidHom.prod resU χL).range := by
        rw [hΦ_range_eq_P]
        change (c_use : Fˣ) ^ d_L = ψ (ι (c_use : Fˣ) * w)
        rw [map_mul, hψ_scalar, ← hy_pow]
        have hcE_eq : (cE : Fˣ) ^ d_L = y := hcE
        by_cases hD0 : Δ.natDegree = 0
        · have hk1 : k = 1 := by simp [k, hD0]
          simp [c_use, hD0, hk1, hcE_eq]
        · have hk_eq : k + 1 = Δ.natDegree := by dsimp only [k]; omega
          have hcu : (c_use : Fˣ) = (cE : Fˣ)⁻¹ := by simp [c_use, hD0]
          rw [hcu, inv_pow, inv_pow, hcE_eq, mul_comm Δ.natDegree d_L, pow_mul, hcE_eq,
            ← hk_eq, pow_succ, mul_inv]
          group
      obtain ⟨σ, hσ⟩ := hmemΦ
      refine ⟨resLT σ, ?_⟩
      rw [hrep_compat σ, show galEquivUnitsQuot F hN (resLKN σ) = ι (c_use : Fˣ) * w from
        congrArg Prod.fst hσ, show χE (resLE σ) = (c_use : Fˣ) from
        congrArg (fun p ↦ (p.2 : Fˣ)) hσ, inv_mul_cancel_left]
  rw [hrange_eq, Subgroup.index_comap_of_surjective _ ψ.rangeRestrict_surjective,
    index_powMonoidHom_range_of_isCyclic, hG_card]
  have hcop : Nat.Coprime m₀ k := by
    rw [Nat.coprime_iff_gcd_eq_one]
    have h1z : ((Nat.gcd m₀ k : ℕ) : ℤ) ∣ (Δ.natDegree : ℤ) :=
      Int.ofNat_dvd.mpr (dvd_trans (Nat.gcd_dvd_left _ _) hm₀_dvd_deg)
    have h2z : ((Nat.gcd m₀ k : ℕ) : ℤ) ∣ (Δ.natDegree : ℤ) - 1 :=
      Int.natCast_dvd.mpr (Nat.gcd_dvd_right m₀ k)
    have h1sub : ((Nat.gcd m₀ k : ℕ) : ℤ) ∣ 1 := by
      rw [show (1 : ℤ) = (Δ.natDegree : ℤ) - ((Δ.natDegree : ℤ) - 1) by ring]
      exact dvd_sub h1z h2z
    exact Nat.dvd_one.mp (Int.ofNat_dvd.mp h1sub)
  rw [twistedDefect_def, ← hm_max_eq]
  conv_rhs => rw [← Nat.mul_div_cancel' hm₀_dvd_m_max]
  rw [Nat.gcd_comm (Int.natAbs ((Δ.natDegree : ℤ) - 1)) (m₀ * (m_max / m₀))]
  exact (hcop.gcd_mul_left_cancel (m_max / m₀)).symm

/-- **Gekeler's Corollary 3.14 (divisible modulus)**: whenever $\Delta \mid N$ and $N \neq 0$,
the mod-$N$ twisted Carlitz Galois image has index equal to `Carlitz.twistedAdelicDefect F Δ`. -/
theorem index_twistedGalToUnitsQuot_range_of_dvd {Δ N : F[X]} (hΔ : Δ ≠ 0) (hN : N ≠ 0)
    (hΔN : Δ ∣ N) :
    (twistedGalToUnitsQuot F
      ((map_ne_zero_iff (algebraMap F[X] (RatFunc F))
        (IsFractionRing.injective F[X] (RatFunc F))).mpr hΔ) hN).range.index =
      twistedAdelicDefect F Δ := by
  rw [index_twistedGalToUnitsQuot_range hΔ hN, twistedDefect_eq_twistedAdelicDefect_of_dvd hΔN]

/-- **Gekeler's Corollary 3.14 (adelic surjectivity criterion)**: for a nonzero polynomial
$\Delta \in F[T]$, the mod-$N$ twisted Carlitz Galois representation is surjective for every
nonzero modulus $N \in F[T]$ if and only if `Carlitz.twistedAdelicDefect F Δ = 1`. -/
theorem forall_twistedGalToUnitsQuot_surjective_iff {Δ : F[X]} (hΔ : Δ ≠ 0) :
    (∀ (N : F[X]) (hN : N ≠ 0),
      Function.Surjective (twistedGalToUnitsQuot F
        ((map_ne_zero_iff (algebraMap F[X] (RatFunc F))
          (IsFractionRing.injective F[X] (RatFunc F))).mpr hΔ) hN)) ↔
      twistedAdelicDefect F Δ = 1 := by
  have hc : algebraMap F[X] (RatFunc F) Δ ≠ 0 :=
    (map_ne_zero_iff (algebraMap F[X] (RatFunc F))
      (IsFractionRing.injective F[X] (RatFunc F))).mpr hΔ
  constructor
  · intro hsurj
    have hidx : (twistedGalToUnitsQuot F hc hΔ).range.index = 1 :=
      Subgroup.index_eq_one.mpr (MonoidHom.range_eq_top.mpr (hsurj Δ hΔ))
    rwa [index_twistedGalToUnitsQuot_range_of_dvd hΔ hΔ dvd_rfl] at hidx
  · intro hdef N hN
    have hidx : (twistedGalToUnitsQuot F hc hN).range.index = 1 := by
      rw [index_twistedGalToUnitsQuot_range hΔ hN]
      exact Nat.dvd_one.mp (hdef ▸ twistedDefect_dvd_twistedAdelicDefect Δ N)
    exact MonoidHom.range_eq_top.mp (Subgroup.index_eq_one.mp hidx)

end GekelerTheorem

/-! ### 5. Concrete Witnesses over $\mathbb{F}_3[T]$ -/

section ConcreteWitnesses

/-- Concrete adelic-surjectivity witness over $\mathbb{F}_3[T]$: for
$\Delta = T(T^2 + T + 2) \in \mathbb{F}_3[T]$, $\deg \Delta = 3$, $\mathrm{slc}(\Delta) = -1$ has
order $2$, and `Carlitz.twistedAdelicDefect (ZMod 3) Δ = 1`. -/
theorem twistedAdelicDefect_zmodThree_witness :
    twistedAdelicDefect (ZMod 3) (X * (X ^ 2 + X + C (2 : ZMod 3))) = 1 := by
  let Δ : (ZMod 3)[X] := X * (X ^ 2 + X + C (2 : ZMod 3))
  have hq : Nat.card (ZMod 3) = 3 := Nat.card_zmod 3
  have hq_monic : (X ^ 2 + X + C (2 : ZMod 3) : (ZMod 3)[X]).Monic := by
    rw [add_assoc]; exact (monic_X_pow 2).add_of_left (by compute_degree!)
  have hΔ_monic : Δ.Monic := monic_X.mul hq_monic
  have hΔ_deg : Δ.natDegree = 3 := by
    dsimp only [Δ]; rw [natDegree_mul X_ne_zero hq_monic.ne_zero, natDegree_X]
    have : (X ^ 2 + X + C (2 : ZMod 3) : (ZMod 3)[X]).natDegree = 2 := by compute_degree!
    omega
  have hslc : signedLeadingCoeff Δ = (-1 : ZMod 3) := by
    rw [signedLeadingCoeff_def, hΔ_deg, hΔ_monic.leadingCoeff, mul_one]; decide
  have hord : orderOf (-1 : ZMod 3) = 2 := by
    rw [orderOf_eq_iff (by omega)]
    exact ⟨by decide, fun m hm0 hm2 ↦ by interval_cases m; decide⟩
  rw [twistedAdelicDefect_def, hq, hΔ_deg, hslc, hord]; decide

/-- Concrete global surjectivity witness over $\mathbb{F}_3[T]$: the mod-$N$ twisted Carlitz Galois
representation attached to $\Delta = T(T^2 + T + 2)$ is surjective for every nonzero
$N \in \mathbb{F}_3[T]$. -/
theorem surjective_twistedGalToUnitsQuot_zmodThree_witness
    (N : (ZMod 3)[X]) (hN : N ≠ 0) :
    Function.Surjective (twistedGalToUnitsQuot (ZMod 3)
      ((map_ne_zero_iff (algebraMap (ZMod 3)[X] (RatFunc (ZMod 3)))
        (IsFractionRing.injective (ZMod 3)[X] (RatFunc (ZMod 3)))).mpr
        (by
          have hq_monic : (X ^ 2 + X + C (2 : ZMod 3) : (ZMod 3)[X]).Monic := by
            rw [add_assoc]; exact (monic_X_pow 2).add_of_left (by compute_degree!)
          exact (monic_X.mul hq_monic).ne_zero :
            (X * (X ^ 2 + X + C (2 : ZMod 3)) : (ZMod 3)[X]) ≠ 0)) hN) := by
  have hΔ0 : (X * (X ^ 2 + X + C (2 : ZMod 3)) : (ZMod 3)[X]) ≠ 0 := by
    have hq_monic : (X ^ 2 + X + C (2 : ZMod 3) : (ZMod 3)[X]).Monic := by
      rw [add_assoc]; exact (monic_X_pow 2).add_of_left (by compute_degree!)
    exact (monic_X.mul hq_monic).ne_zero
  exact (forall_twistedGalToUnitsQuot_surjective_iff hΔ0).mpr
    twistedAdelicDefect_zmodThree_witness N hN

/-- Concrete nontrivial adelic defect witness over $\mathbb{F}_3[T]$: for $\Delta = 2T + 1$,
$\deg \Delta = 1$ and $\mathrm{slc}(\Delta) = (-1)^1 \cdot 2 = 1$, so
`Carlitz.twistedAdelicDefect (ZMod 3) (C 2 * X + 1) = 2`. -/
theorem twistedAdelicDefect_zmodThree_nontrivial_witness :
    twistedAdelicDefect (ZMod 3) (C (2 : ZMod 3) * X + 1) = 2 := by
  have hq : Nat.card (ZMod 3) = 3 := Nat.card_zmod 3
  have hdeg : (C (2 : ZMod 3) * X + 1 : (ZMod 3)[X]).natDegree = 1 := by compute_degree!
  have hlc : (C (2 : ZMod 3) * X + 1 : (ZMod 3)[X]).leadingCoeff = 2 := by
    rw [leadingCoeff, hdeg]; simp [coeff_one]
  have hslc : signedLeadingCoeff (C (2 : ZMod 3) * X + 1 : (ZMod 3)[X]) = (1 : ZMod 3) := by
    rw [signedLeadingCoeff_def, hdeg, hlc]; decide
  rw [twistedAdelicDefect_def, hq, hdeg, hslc, orderOf_one]; decide

/-- Concrete mod-$T$ defect witness over $\mathbb{F}_3[T]$: for $\Delta = 2T + 1$ and $N = T$,
$2T + 1$ is irreducible and does not divide $T$ with $v_{2T + 1}(2T + 1) = 1$, so
`Carlitz.twistedDefect (ZMod 3) (C 2 * X + 1) X = 1`. -/
theorem twistedDefect_zmodThree_X_witness :
    twistedDefect (ZMod 3) (C (2 : ZMod 3) * X + 1) (X : (ZMod 3)[X]) = 1 := by
  let Δ : (ZMod 3)[X] := C (2 : ZMod 3) * X + 1
  have hΔ_irred : Irreducible Δ :=
    Polynomial.irreducible_of_degree_eq_one (by dsimp only [Δ]; compute_degree!)
  have hΔ0 : Δ ≠ 0 := hΔ_irred.ne_zero
  have hndvd : ¬ Δ ∣ X := fun hdvd ↦ by
    have hev := congrArg (eval (1 : ZMod 3)) hdvd.choose_spec
    simp only [Δ, eval_X, eval_mul, eval_add, eval_C, eval_one, mul_one] at hev
    have h21 : (2 + 1 : ZMod 3) = 0 := by decide
    rw [h21, zero_mul] at hev; exact one_ne_zero hev
  have hm_dvd := (dvd_twistedMaxKummerDivisor_iff (F := ZMod 3) (N := X) hΔ0
    (twistedMaxKummerDivisor_dvd_card_sub_one hΔ0 X)).mp dvd_rfl
  have h1 : twistedMaxKummerDivisor (ZMod 3) Δ X ∣ multiplicity Δ Δ := hm_dvd.1 Δ hΔ_irred hndvd
  have hmult : multiplicity Δ Δ = 1 := by
    rw [UniqueFactorizationMonoid.multiplicity_eq_count_normalizedFactors hΔ_irred,
      UniqueFactorizationMonoid.normalizedFactors_irreducible hΔ_irred,
      Multiset.count_singleton_self]
  rw [hmult] at h1
  rw [twistedDefect_def, Nat.dvd_one.mp h1, Nat.gcd_one_right]

/-- Concrete mod-$(2T + 1)$ defect witness over $\mathbb{F}_3[T]$: for $\Delta = 2T + 1$ and
$N = 2T + 1$, `Carlitz.twistedDefect (ZMod 3) (C 2 * X + 1) (C 2 * X + 1) = 2`. -/
theorem twistedDefect_zmodThree_self_witness :
    twistedDefect (ZMod 3) (C (2 : ZMod 3) * X + 1) (C (2 : ZMod 3) * X + 1) = 2 := by
  rw [twistedDefect_eq_twistedAdelicDefect_of_dvd dvd_rfl,
    twistedAdelicDefect_zmodThree_nontrivial_witness]

end ConcreteWitnesses

end Carlitz
