module

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.FieldTheory.SplittingField.Construction
public import TauCeti.Algebra.Polynomial.AdditivePolynomial
public import TauCeti.FieldTheory.FunctionField.Basic
public import TauCeti.FieldTheory.FunctionField.Place.Basic

import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Separable
import TauCeti.FieldTheory.ArtinSchreier.Additive
import TauCeti.FieldTheory.FunctionField.ArtinSchreier.Additive.Basic
import TauCeti.FieldTheory.FunctionField.Place.Degree
import TauCeti.FieldTheory.FunctionField.Place.Extension.ArtinSchreier.Additive
import TauCeti.FieldTheory.FunctionField.Place.Extension.Degree
import TauCeti.FieldTheory.FunctionField.Place.Extension.Existence
import TauCeti.FieldTheory.FunctionField.Place.Map
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Order
import TauCeti.FieldTheory.RatFunc.Transcendental

/-!
# The Second Garcia–Stichtenoth Tower: Definitions, Structure, and Splitting Places

This module develops the foundational algebra and place structure of the second recursive
asymptotically optimal tower of Garcia and Stichtenoth (1996) over a quadratic finite field `E` of
cardinality `Q ^ 2` (`1 < Q`):

`x_{i + 1} ^ Q + x_{i + 1} = x_i ^ Q / (x_i ^ (Q - 1) + 1)` for `0 ≤ i < m`.

We establish:
* the additive trace-zero subgroup `gsSubgroup E Q` (`c ^ Q + c = 0`, additive polynomial
  `X ^ Q + X`), the splitting locus `gsOmega E Q` of size `Q * (Q - 1)`, the exact `Q`-element
  splitting fibers `gsFiber E Q α ⊆ gsOmega E Q`, and the canonical degree-`8` constant extension
  `GSConstField F` of cardinality `(Fintype.card F ^ 4) ^ 2`;
* the coordinate predicate `IsGSTower E Q m x`, existence in every universe (`exists_isGSTower`),
  prefix/suffix sub-towers, and self-duality (`IsGSTower.reverse` via `y_i = x_{m - i}⁻¹`);
* degree `[K : E(x_0)] = Q ^ m`, separability, exact constant field `IsIntegrallyClosedIn E K`,
  `IsFunctionField E K`, and the unique infinite place `inftyPlace` with
  `ord_{P_∞}(x_i) = -Q ^ (m - i)`;
* the explicit set `gsPoints E Q m` of `(Q - 1) * Q ^ (m + 1)` rational tuples and the injective
  assignment `gsPlace` of degree-`1` splitting places above `gsOmega E Q` with residue evaluation
  homomorphisms `gsEval`.

## Main definitions

* `PaperLib.FieldTheory.gsSubgroup`: the additive subgroup `{c : E | c ^ Q + c = 0}`.
* `PaperLib.FieldTheory.gsOmega`: the splitting locus `{α : E | α ^ Q + α ≠ 0}`.
* `PaperLib.FieldTheory.gsStepRHS`: the rational step function `α ^ Q / (α ^ (Q - 1) + 1)`.
* `PaperLib.FieldTheory.gsFiber`: the fiber `{β : E | β ^ Q + β = gsStepRHS Q α}`.
* `PaperLib.FieldTheory.GSConstField`: the splitting field of `X ^ (Q ^ 2) - X` over `F` for
  `Q = Fintype.card F ^ 4`.
* `PaperLib.FieldTheory.IsGSTower`: coordinate characterization of the `m`-th level of the second
  Garcia–Stichtenoth tower.
* `PaperLib.FieldTheory.IsGSTower.inftyPlace`: the unique infinite place above `x_0 = ∞`.
* `PaperLib.FieldTheory.gsPoints`: the finite set of `(Q - 1) * Q ^ (m + 1)` rational tuples.
* `PaperLib.FieldTheory.IsGSTower.gsPlace`: the unique degree-`1` place attached to a rational
  tuple in `gsPoints E Q m`.
* `PaperLib.FieldTheory.IsGSTower.gsEval`: residue evaluation at `gsPlace h α`.

## Main results

* `PaperLib.FieldTheory.pow_sq_eq_self_of_card_eq_sq`: Frobenius identity `c ^ (Q ^ 2) = c`
  over a quadratic finite field `|E| = Q ^ 2`.
* `PaperLib.FieldTheory.card_gsSubgroup` and `PaperLib.FieldTheory.additivePolynomial_gsSubgroup`:
  `|gsSubgroup E Q| = Q` and its additive polynomial is `X ^ Q + X`.
* `PaperLib.FieldTheory.card_gsOmega` and `PaperLib.FieldTheory.card_gsFiber`:
  `|gsOmega E Q| = Q * (Q - 1)` and `|gsFiber E Q α| = Q` inside `gsOmega E Q`.
* `PaperLib.FieldTheory.exists_isGSTower`: existence of a level-`m` tower over any field `E`.
* `PaperLib.FieldTheory.IsGSTower.reverse`: self-duality `y_i = x_{m - i}⁻¹`.
* `PaperLib.FieldTheory.IsGSTower.finrank_adjoin_zero`: `[K : E(x_0)] = Q ^ m`.
* `PaperLib.FieldTheory.IsGSTower.ord_inftyPlace`: `ord_{P_∞}(x_i) = -Q ^ (m - i)`.
* `PaperLib.FieldTheory.card_gsPoints`: `|gsPoints E Q m| = (Q - 1) * Q ^ (m + 1)`.
* `PaperLib.FieldTheory.IsGSTower.gsPlace_injective`: distinct tuples yield distinct degree-`1`
  places disjoint from `inftyPlace`.

## References

* Arnaldo Garcia and Henning Stichtenoth, *On the asymptotic behaviour of some towers of function
  fields over finite fields*, J. Number Theory 61 (1996), no. 2, 248–273,
  `doi:10.1006/jnth.1996.0147`.
* Henning Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM 254, Springer, 2009,
  Section 7.4.
-/

public section

open Polynomial TauCeti
open scoped IntermediateField BigOperators

namespace PaperLib.FieldTheory

/-! ### 1. Quadratic Finite Field Setup (`|E| = Q ^ 2`) -/

section FiniteFieldSetup

/-- A finite field of cardinality `Q ^ 2` with `1 < Q` has characteristic `p` with `Q` a positive
power of `p`, and therefore Frobenius additivity `(a + b) ^ Q = a ^ Q + b ^ Q`. -/
theorem exists_prime_pow_of_card_eq_sq {E : Type*} [Field E] [Fintype E] {Q : ℕ}
    (hQ : 1 < Q) (hcard : Fintype.card E = Q ^ 2) :
    ∃ (p k : ℕ), p.Prime ∧ 0 < k ∧ CharP E p ∧ Q = p ^ k := by
  obtain ⟨p, hchar, n, hp, hcard_pn⟩ := FiniteField.card' E
  have hsq : Q ^ 2 = p ^ (n : ℕ) := hcard.symm.trans hcard_pn
  have hdvd : Q ∣ p ^ (n : ℕ) := ⟨Q, by rw [← sq, hsq]⟩
  obtain ⟨k, _, hQk⟩ := (Nat.dvd_prime_pow hp).mp hdvd
  have hk0 : 0 < k := by
    by_contra hk
    have : k = 0 := by omega
    subst this
    simp at hQk
    omega
  exact ⟨p, k, hp, hk0, hchar, hQk⟩

/-- Frobenius additivity `(a + b) ^ Q = a ^ Q + b ^ Q` in any algebra over a finite field `E` of
cardinality `Q ^ 2`. -/
theorem add_pow_of_card_eq_sq {E A : Type*} [Field E] [Fintype E] [CommRing A] [Algebra E A]
    {Q : ℕ} (hQ : 1 < Q) (hcard : Fintype.card E = Q ^ 2) (a b : A) :
    (a + b) ^ Q = a ^ Q + b ^ Q := by
  nontriviality A
  obtain ⟨p, k, hp, _, hchar, rfl⟩ := exists_prime_pow_of_card_eq_sq hQ hcard
  have : Fact p.Prime := ⟨hp⟩
  have : CharP E p := hchar
  have : CharP A p := charP_of_injective_algebraMap (algebraMap E A).injective p
  exact add_pow_char_pow (R := A) a b p k

/-- Every element of `E` satisfies `c ^ (Q ^ 2) = c` when `|E| = Q ^ 2`. -/
theorem pow_sq_eq_self_of_card_eq_sq {E : Type*} [Field E] [Fintype E] {Q : ℕ}
    (hcard : Fintype.card E = Q ^ 2) (c : E) : c ^ (Q ^ 2) = c := by
  simpa [hcard] using FiniteField.pow_card c

/-- For any `c : E`, `(-c) ^ Q = -(c ^ Q)` when `|E| = Q ^ 2` (`1 < Q`). -/
theorem neg_pow_of_card_eq_sq {E A : Type*} [Field E] [Fintype E] [CommRing A] [Algebra E A]
    {Q : ℕ} (hQ : 1 < Q) (hcard : Fintype.card E = Q ^ 2) (a : A) :
    (-a) ^ Q = -(a ^ Q) := by
  have h := add_pow_of_card_eq_sq hQ hcard a (-a)
  rw [add_neg_cancel, zero_pow (by omega : Q ≠ 0)] at h
  exact eq_neg_of_add_eq_zero_right h.symm

/-- Subtraction distributes over the `Q`-th power in any `E`-algebra. -/
theorem sub_pow_of_card_eq_sq {E A : Type*} [Field E] [Fintype E] [CommRing A] [Algebra E A]
    {Q : ℕ} (hQ : 1 < Q) (hcard : Fintype.card E = Q ^ 2) (a b : A) :
    (a - b) ^ Q = a ^ Q - b ^ Q := by
  rw [sub_eq_add_neg, add_pow_of_card_eq_sq hQ hcard, neg_pow_of_card_eq_sq hQ hcard,
    ← sub_eq_add_neg]

/-- The additive subgroup `V = {c : E | c ^ Q + c = 0}` of trace-zero elements in a quadratic
finite field `E` (`|E| = Q ^ 2`). -/
def gsSubgroup (E : Type*) [Field E] [Fintype E] (Q : ℕ)
    (hQ : 1 < Q) (hcard : Fintype.card E = Q ^ 2) : AddSubgroup E where
  carrier := {c : E | c ^ Q + c = 0}
  zero_mem' := by simp [zero_pow (by omega : Q ≠ 0)]
  add_mem' := fun {a b} ha hb => by
    change (a + b) ^ Q + (a + b) = 0
    rw [add_pow_of_card_eq_sq hQ hcard]
    change a ^ Q + a = 0 at ha
    change b ^ Q + b = 0 at hb
    linear_combination ha + hb
  neg_mem' := fun {a} ha => by
    change (-a) ^ Q + -a = 0
    rw [neg_pow_of_card_eq_sq hQ hcard]
    change a ^ Q + a = 0 at ha
    linear_combination -ha

@[simp]
theorem mem_gsSubgroup_iff {E : Type*} [Field E] [Fintype E] {Q : ℕ}
    (hQ : 1 < Q) (hcard : Fintype.card E = Q ^ 2) {c : E} :
    c ∈ gsSubgroup E Q hQ hcard ↔ c ^ Q + c = 0 := Iff.rfl

/-- The `Q`-th power map `x ↦ x ^ Q + x` maps `E` into the fixed subfield `{u : E | u ^ Q = u}`. -/
theorem pow_add_self_pow_eq_self {E : Type*} [Field E] [Fintype E] {Q : ℕ}
    (hQ : 1 < Q) (hcard : Fintype.card E = Q ^ 2) (x : E) :
    (x ^ Q + x) ^ Q = x ^ Q + x := by
  rw [add_pow_of_card_eq_sq hQ hcard, ← pow_mul, ← sq, pow_sq_eq_self_of_card_eq_sq hcard,
    add_comm]

/-- In a quadratic finite field `E` (`|E| = Q ^ 2`), the fixed subfield `{u : E | u ^ Q = u}` has
cardinality `Q`, the trace map `x ↦ x ^ Q + x` has kernel `gsSubgroup E Q` of size `Q`, and its
image is exactly `{u : E | u ^ Q = u}`. -/
private theorem card_gsSubgroup_and_fixed {E : Type*} [Field E] [Fintype E] [DecidableEq E]
    {Q : ℕ} (hQ : 1 < Q) (hcard : Fintype.card E = Q ^ 2) :
    (Finset.univ.filter fun c : E => c ^ Q + c = 0).card = Q ∧
      (Finset.univ.filter fun u : E => u ^ Q = u).card = Q ∧
      ∀ u : E, u ^ Q = u → (Finset.univ.filter fun y : E => y ^ Q + y = u).card = Q := by
  let S_ker : Finset E := Finset.univ.filter fun c : E => c ^ Q + c = 0
  let S_fix : Finset E := Finset.univ.filter fun u : E => u ^ Q = u
  have hker_le : S_ker.card ≤ Q := by
    let p : E[X] := X ^ Q + X
    have hp0 : p ≠ 0 := by
      intro h0
      have hdeg := congrArg Polynomial.natDegree h0
      rw [natDegree_add_eq_left_of_degree_lt (by simpa [degree_X_pow] using hQ),
        natDegree_X_pow, natDegree_zero] at hdeg
      omega
    have hpdeg : p.natDegree = Q := by
      rw [natDegree_add_eq_left_of_degree_lt (by simpa [degree_X_pow] using hQ), natDegree_X_pow]
    have hsub : S_ker ⊆ p.roots.toFinset := by
      intro c hc
      rw [Multiset.mem_toFinset, mem_roots hp0]
      simpa [p, S_ker] using hc
    exact (Finset.card_le_card hsub).trans ((Multiset.toFinset_card_le _).trans
      ((card_roots' p).trans_eq hpdeg))
  have hfix_le : S_fix.card ≤ Q := by
    let p : E[X] := X ^ Q - X
    have hp0 : p ≠ 0 := by
      intro h0
      have hdeg := congrArg Polynomial.natDegree h0
      rw [natDegree_sub_eq_left_of_natDegree_lt (by simpa using hQ),
        natDegree_X_pow, natDegree_zero] at hdeg
      omega
    have hpdeg : p.natDegree = Q := by
      rw [natDegree_sub_eq_left_of_natDegree_lt (by simpa using hQ), natDegree_X_pow]
    have hsub : S_fix ⊆ p.roots.toFinset := by
      intro u hu
      rw [Multiset.mem_toFinset, mem_roots hp0]
      simp only [S_fix, Finset.mem_filter, Finset.mem_univ, true_and] at hu
      simp [p, hu]
    exact (Finset.card_le_card hsub).trans ((Multiset.toFinset_card_le _).trans
      ((card_roots' p).trans_eq hpdeg))
  -- Every fiber `{y | y ^ Q + y = u}` has size at most `S_ker.card`.
  have hfib_le : ∀ u : E, (Finset.univ.filter fun y : E => y ^ Q + y = u).card ≤ S_ker.card := by
    intro u
    by_cases hne : (Finset.univ.filter fun y : E => y ^ Q + y = u).Nonempty
    · obtain ⟨y₀, hy₀⟩ := hne
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy₀
      have heq : (Finset.univ.filter fun y : E => y ^ Q + y = u) =
          S_ker.image fun c => y₀ + c := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, S_ker]
        constructor
        · intro hy
          refine ⟨y - y₀, ?_, add_sub_cancel y₀ y⟩
          rw [sub_pow_of_card_eq_sq hQ hcard]
          linear_combination hy - hy₀
        · rintro ⟨c, hc, rfl⟩
          rw [add_pow_of_card_eq_sq hQ hcard]
          linear_combination hy₀ + hc
      rw [heq, Finset.card_image_of_injective _ (add_right_injective y₀)]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
      exact Nat.zero_le _
  -- Partition `E` by `y ↦ y ^ Q + y ∈ S_fix`.
  have hsum : Q ^ 2 = ∑ u ∈ S_fix, (Finset.univ.filter fun y : E => y ^ Q + y = u).card := by
    rw [← hcard, ← Finset.card_univ]
    exact Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset E))
      (f := fun y : E => y ^ Q + y) (t := S_fix) fun y _ =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, pow_add_self_pow_eq_self hQ hcard y⟩
  have hsum_le : ∑ u ∈ S_fix, (Finset.univ.filter fun y : E => y ^ Q + y = u).card ≤
      S_fix.card * S_ker.card := by
    calc ∑ u ∈ S_fix, (Finset.univ.filter fun y : E => y ^ Q + y = u).card
        ≤ ∑ _u ∈ S_fix, S_ker.card := Finset.sum_le_sum fun u _ => hfib_le u
      _ = S_fix.card * S_ker.card := by simp
  have hprod_le : S_fix.card * S_ker.card ≤ Q ^ 2 := by
    rw [sq]
    exact Nat.mul_le_mul hfix_le hker_le
  have hprod_eq : S_fix.card * S_ker.card = Q * Q := by
    have : Q ^ 2 ≤ S_fix.card * S_ker.card := hsum ▸ hsum_le
    nlinarith [sq Q]
  have hker_eq : S_ker.card = Q := by nlinarith
  have hfix_eq : S_fix.card = Q := by nlinarith
  refine ⟨hker_eq, hfix_eq, fun u hu => ?_⟩
  have hu_mem : u ∈ S_fix := Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩
  have hsum_eq : ∑ v ∈ S_fix, (Finset.univ.filter fun y : E => y ^ Q + y = v).card =
      ∑ _v ∈ S_fix, S_ker.card := by
    rw [← hsum, Finset.sum_const, smul_eq_mul, hfix_eq, hker_eq, sq]
  have hall := (Finset.sum_eq_sum_iff_of_le fun v _ => hfib_le v).mp hsum_eq
  rw [hall u hu_mem, hker_eq]

/-- The trace-zero subgroup `gsSubgroup E Q` has cardinality `Q`. -/
theorem card_gsSubgroup {E : Type*} [Field E] [Fintype E] {Q : ℕ}
    (hQ : 1 < Q) (hcard : Fintype.card E = Q ^ 2)
    [Fintype (gsSubgroup E Q hQ hcard)] :
    Fintype.card (gsSubgroup E Q hQ hcard) = Q := by
  classical
  calc Fintype.card (gsSubgroup E Q hQ hcard)
      = (Finset.univ.filter fun c : E => c ^ Q + c = 0).card :=
        Fintype.card_of_subtype (Finset.univ.filter fun c : E => c ^ Q + c = 0) fun c => by
          simp [mem_gsSubgroup_iff]
    _ = Q := (card_gsSubgroup_and_fixed hQ hcard).1

/-- The additive polynomial of `gsSubgroup E Q` is `X ^ Q + X`. -/
theorem additivePolynomial_gsSubgroup {E : Type*} [Field E] [Fintype E] {Q : ℕ}
    (hQ : 1 < Q) (hcard : Fintype.card E = Q ^ 2)
    [Fintype (gsSubgroup E Q hQ hcard)] :
    (gsSubgroup E Q hQ hcard).additivePolynomial = X ^ Q + X := by
  have hmon1 : (gsSubgroup E Q hQ hcard).additivePolynomial.Monic :=
    (gsSubgroup E Q hQ hcard).monic_additivePolynomial
  have hmon2 : (X ^ Q + X : E[X]).Monic :=
    monic_X_pow_add (by simpa [degree_X_pow] using hQ)
  have hdeg1 : (gsSubgroup E Q hQ hcard).additivePolynomial.natDegree = Q := by
    rw [(gsSubgroup E Q hQ hcard).natDegree_additivePolynomial, card_gsSubgroup hQ hcard]
  have hdeg2 : (X ^ Q + X : E[X]).natDegree = Q := by
    rw [natDegree_add_eq_left_of_degree_lt (by simpa [degree_X_pow] using hQ), natDegree_X_pow]
  have hdvd : (gsSubgroup E Q hQ hcard).additivePolynomial ∣ (X ^ Q + X : E[X]) := by
    rw [(gsSubgroup E Q hQ hcard).additivePolynomial_eq_prod]
    refine Finset.prod_dvd_of_coprime (fun a _ b _ hab => ?_) (fun a _ => ?_)
    · exact Polynomial.pairwise_coprime_X_sub_C Subtype.val_injective hab
    · rw [dvd_iff_isRoot]
      have ha : (a : E) ^ Q + (a : E) = 0 := a.2
      simp [ha]
  obtain ⟨r, hr⟩ := hdvd
  have hr_mon : r.Monic := by
    have hlc : ((gsSubgroup E Q hQ hcard).additivePolynomial * r).leadingCoeff = 1 :=
      hr ▸ hmon2.leadingCoeff
    rw [leadingCoeff_mul, hmon1.leadingCoeff, one_mul] at hlc
    exact hlc
  have hr_deg : r.natDegree = 0 := by
    have h0 : (gsSubgroup E Q hQ hcard).additivePolynomial ≠ 0 := hmon1.ne_zero
    have hr0 : r ≠ 0 := hr_mon.ne_zero
    have hd := congrArg Polynomial.natDegree hr
    rw [natDegree_mul h0 hr0, hdeg1, hdeg2] at hd
    omega
  have hr_one : r = 1 := by
    rw [Polynomial.eq_C_of_natDegree_eq_zero hr_deg]
    have hlc := hr_mon.leadingCoeff
    rw [Polynomial.eq_C_of_natDegree_eq_zero hr_deg, leadingCoeff_C] at hlc
    simp [hlc]
  rw [hr, hr_one, mul_one]

/-- The splitting locus `Ω₀ = {α : E | α ^ Q + α ≠ 0}` of the second Garcia–Stichtenoth tower. -/
def gsOmega (E : Type*) [Field E] [Fintype E] [DecidableEq E] (Q : ℕ) : Finset E :=
  Finset.univ.filter fun α : E => α ^ Q + α ≠ 0

@[simp]
theorem mem_gsOmega_iff {E : Type*} [Field E] [Fintype E] [DecidableEq E] {Q : ℕ} {α : E} :
    α ∈ gsOmega E Q ↔ α ^ Q + α ≠ 0 := by
  simp [gsOmega]

theorem ne_zero_of_mem_gsOmega {E : Type*} [Field E] [Fintype E] [DecidableEq E]
    {Q : ℕ} (hQ : 1 < Q) {α : E} (hα : α ∈ gsOmega E Q) : α ≠ 0 := by
  intro h0
  rw [mem_gsOmega_iff, h0, zero_pow (by omega : Q ≠ 0), add_zero] at hα
  exact hα rfl

theorem denom_ne_zero_of_mem_gsOmega {E : Type*} [Field E] [Fintype E] [DecidableEq E]
    {Q : ℕ} (hQ : 1 < Q) {α : E} (hα : α ∈ gsOmega E Q) : α ^ (Q - 1) + 1 ≠ 0 := by
  intro h0
  rw [mem_gsOmega_iff] at hα
  apply hα
  have : α ^ Q + α = α * (α ^ (Q - 1) + 1) := by
    rw [mul_add, mul_one, ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ Q)]
  rw [this, h0, mul_zero]

/-- The splitting locus `gsOmega E Q` has cardinality `Q * (Q - 1)`. -/
theorem card_gsOmega {E : Type*} [Field E] [Fintype E] [DecidableEq E] {Q : ℕ}
    (hQ : 1 < Q) (hcard : Fintype.card E = Q ^ 2) :
    (gsOmega E Q).card = Q * (Q - 1) := by
  have hker := (card_gsSubgroup_and_fixed hQ hcard).1
  have hadd : (Finset.univ.filter fun c : E => c ^ Q + c = 0).card + (gsOmega E Q).card =
      (Finset.univ : Finset E).card := by
    unfold gsOmega
    have hdisj : Disjoint (Finset.univ.filter fun c : E => c ^ Q + c = 0)
        (Finset.univ.filter fun c : E => c ^ Q + c ≠ 0) :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
    rw [← Finset.card_union_of_disjoint hdisj]
    congr 1
    ext c
    simp [em]
  rw [Finset.card_univ, hcard, hker] at hadd
  have hmul : Q * (Q - 1) + Q = Q ^ 2 := by
    have : 1 ≤ Q := by omega
    zify [this]
    ring
  omega

/-- The rational step function `α ↦ α ^ Q / (α ^ (Q - 1) + 1)` of the second GS tower. -/
@[expose]
def gsStepRHS {E : Type*} [Field E] (Q : ℕ) (α : E) : E :=
  α ^ Q / (α ^ (Q - 1) + 1)

/-- Clearing the denominator of `gsStepRHS Q α`. -/
theorem gsStepRHS_mul_denom {E : Type*} [Field E] {Q : ℕ} {α : E}
    (hden : α ^ (Q - 1) + 1 ≠ 0) :
    gsStepRHS Q α * (α ^ (Q - 1) + 1) = α ^ Q :=
  div_mul_cancel₀ _ hden

/-- For `α ∈ gsOmega E Q`, `gsStepRHS Q α` is a nonzero element of the fixed subfield `𝔽_Q`. -/
theorem gsStepRHS_pow_eq_self {E : Type*} [Field E] [Fintype E] [DecidableEq E] {Q : ℕ}
    (hQ : 1 < Q) (hcard : Fintype.card E = Q ^ 2) {α : E} (hα : α ∈ gsOmega E Q) :
    (gsStepRHS Q α) ^ Q = gsStepRHS Q α ∧ gsStepRHS Q α ≠ 0 := by
  have hα0 : α ≠ 0 := ne_zero_of_mem_gsOmega hQ hα
  have hden0 : α ^ (Q - 1) + 1 ≠ 0 := denom_ne_zero_of_mem_gsOmega hQ hα
  have hpow : α ^ (Q * Q) = α := by simpa [sq] using pow_sq_eq_self_of_card_eq_sq hcard α
  have hnum_pow : (α ^ Q) ^ Q = α := by rwa [← pow_mul]
  have hden_pow : (α ^ (Q - 1) + 1) ^ Q = (α ^ (Q - 1) + 1) / α ^ (Q - 1) := by
    rw [add_pow_of_card_eq_sq hQ hcard, one_pow, ← pow_mul]
    have hmul : (Q - 1) * Q + (Q - 1) = Q * Q - 1 := by
      have h1 : 1 ≤ Q := by omega
      zify [h1, show 1 ≤ Q * Q by nlinarith]
      ring
    have hexp : α ^ ((Q - 1) * Q) * α ^ (Q - 1) = 1 := by
      rw [← pow_add, hmul]
      have hq2 : α ^ (Q * Q - 1) * α = α := by
        rw [← pow_succ, Nat.sub_add_cancel (by nlinarith), hpow]
      exact mul_right_cancel₀ hα0 (by simpa using hq2)
    rw [eq_div_iff (pow_ne_zero _ hα0)]
    linear_combination hexp
  constructor
  · rw [gsStepRHS, div_pow, hnum_pow, hden_pow, div_div_eq_mul_div, ← pow_succ',
      Nat.sub_add_cancel (by omega : 1 ≤ Q)]
  · exact div_ne_zero (pow_ne_zero Q hα0) hden0

/-- The fiber `{β : E | β ^ Q + β = gsStepRHS Q α}` above `α`. -/
def gsFiber (E : Type*) [Field E] [Fintype E] [DecidableEq E] (Q : ℕ) (α : E) : Finset E :=
  Finset.univ.filter fun β : E => β ^ Q + β = gsStepRHS Q α

@[simp]
theorem mem_gsFiber_iff {E : Type*} [Field E] [Fintype E] [DecidableEq E] {Q : ℕ} {α β : E} :
    β ∈ gsFiber E Q α ↔ β ^ Q + β = gsStepRHS Q α := by
  simp [gsFiber]

/-- Every fiber above `α ∈ gsOmega E Q` has exact cardinality `Q` and lies inside `gsOmega E Q`. -/
theorem card_gsFiber {E : Type*} [Field E] [Fintype E] [DecidableEq E] {Q : ℕ}
    (hQ : 1 < Q) (hcard : Fintype.card E = Q ^ 2) {α : E} (hα : α ∈ gsOmega E Q) :
    (gsFiber E Q α).card = Q :=
  (card_gsSubgroup_and_fixed hQ hcard).2.2 (gsStepRHS Q α) (gsStepRHS_pow_eq_self hQ hcard hα).1

theorem gsFiber_subset_gsOmega {E : Type*} [Field E] [Fintype E] [DecidableEq E] {Q : ℕ}
    (hQ : 1 < Q) (hcard : Fintype.card E = Q ^ 2) {α : E} (hα : α ∈ gsOmega E Q) :
    gsFiber E Q α ⊆ gsOmega E Q := by
  intro β hβ
  rw [mem_gsFiber_iff] at hβ
  rw [mem_gsOmega_iff, hβ]
  exact (gsStepRHS_pow_eq_self hQ hcard hα).2

/-- Over `E`, `X ^ Q + X - C (gsStepRHS Q α)` splits as the product of `X - C β` over `gsFiber`. -/
theorem prod_X_sub_C_gsFiber {E : Type*} [Field E] [Fintype E] [DecidableEq E] {Q : ℕ}
    (hQ : 1 < Q) (hcard : Fintype.card E = Q ^ 2) {α : E} (hα : α ∈ gsOmega E Q) :
    ∏ β ∈ gsFiber E Q α, (X - C β) = X ^ Q + X - C (gsStepRHS Q α) := by
  set p : E[X] := X ^ Q + X - C (gsStepRHS Q α)
  set f : E[X] := ∏ β ∈ gsFiber E Q α, (X - C β)
  have hf_mon : f.Monic := monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _
  have hp_mon : p.Monic := by
    rw [show p = X ^ Q + (X - C (gsStepRHS Q α)) by ring]
    exact monic_X_pow_add ((degree_X_sub_C_le _).trans_lt (by simpa [degree_X_pow] using hQ))
  have hf_deg : f.natDegree = Q := by
    rw [natDegree_prod_of_monic _ _ fun _ _ => monic_X_sub_C _]
    simp [card_gsFiber hQ hcard hα]
  have hp_deg : p.natDegree = Q := by
    rw [show p = X ^ Q + (X - C (gsStepRHS Q α)) by ring,
      natDegree_add_eq_left_of_degree_lt
        ((degree_X_sub_C_le _).trans_lt (by simpa [degree_X_pow] using hQ)),
      natDegree_X_pow]
  have hdvd : f ∣ p := by
    refine Finset.prod_dvd_of_coprime (fun a _ b _ hab => ?_) (fun a ha => ?_)
    · exact Polynomial.pairwise_coprime_X_sub_C Function.injective_id hab
    · rw [dvd_iff_isRoot]
      rw [mem_gsFiber_iff] at ha
      simp [p, ha]
  obtain ⟨r, hr⟩ := hdvd
  have hr_mon : r.Monic := by
    have hlc : (f * r).leadingCoeff = 1 := hr ▸ hp_mon.leadingCoeff
    rw [leadingCoeff_mul, hf_mon.leadingCoeff, one_mul] at hlc
    exact hlc
  have hr_deg : r.natDegree = 0 := by
    have hd := congrArg Polynomial.natDegree hr
    rw [natDegree_mul hf_mon.ne_zero hr_mon.ne_zero, hf_deg, hp_deg] at hd
    omega
  have hr_one : r = 1 := by
    rw [Polynomial.eq_C_of_natDegree_eq_zero hr_deg]
    have hlc := hr_mon.leadingCoeff
    rw [Polynomial.eq_C_of_natDegree_eq_zero hr_deg, leadingCoeff_C] at hlc
    simp [hlc]
  rw [hr, hr_one, mul_one]

/-- Canonical degree-`8` constant field extension `E` of a finite field `F`, with
`Nat.card E = (Fintype.card F ^ 4) ^ 2`. -/
abbrev GSConstField (F : Type*) [Field F] [Fintype F] : Type _ :=
  (X ^ ((Fintype.card F ^ 4) ^ 2) - X : F[X]).SplittingField

theorem finite_gsConstField (F : Type*) [Field F] [Fintype F] :
    Finite (GSConstField F) :=
  Module.finite_of_finite F

theorem card_gsConstField (F : Type*) [Field F] [Fintype F] [Fintype (GSConstField F)] :
    Fintype.card (GSConstField F) = (Fintype.card F ^ 4) ^ 2 := by
  classical
  obtain ⟨p, hchar, r, hp, hcardF⟩ := FiniteField.card' F
  have : Fact p.Prime := ⟨hp⟩
  have : CharP F p := hchar
  have : Algebra (ZMod p) F := ZMod.algebra F p
  have hfinF : Module.finrank (ZMod p) F = r := by
    have h := FiniteField.pow_finrank_eq_card p F
    rw [hcardF] at h
    exact Nat.pow_right_injective hp.two_le h
  let L := GaloisField p (8 * (r : ℕ))
  have hrpos : 0 < (r : ℕ) := r.pos
  have h8r : 8 * (r : ℕ) ≠ 0 := by omega
  have hfinL : Module.finrank (ZMod p) L = 8 * r := GaloisField.finrank p h8r
  have hdvd : Module.finrank (ZMod p) F ∣ Module.finrank (ZMod p) L := by
    rw [hfinF, hfinL]
    exact ⟨8, by ring⟩
  obtain ⟨ι⟩ := FiniteField.nonempty_algHom_of_finrank_dvd (F := ZMod p) (K := F) (L := L) hdvd
  let _ : Algebra F L := ι.toRingHom.toAlgebra
  have : Finite L := Module.finite_of_finite (ZMod p)
  let _ : Fintype L := Fintype.ofFinite L
  have hcardL : Fintype.card L = (Fintype.card F ^ 4) ^ 2 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p (8 * (r : ℕ)) h8r, hcardF]
    ring
  have : IsSplittingField F L (X ^ ((Fintype.card F ^ 4) ^ 2) - X) := by
    rw [← hcardL]
    exact FiniteField.isSplittingField_sub L F
  let e : GSConstField F ≃ₐ[F] L :=
    (Polynomial.IsSplittingField.algEquiv L (X ^ ((Fintype.card F ^ 4) ^ 2) - X : F[X])).symm
  rw [Fintype.card_congr e.toEquiv, hcardL]

theorem finrank_gsConstField (F : Type*) [Field F] [Fintype F] :
    Module.finrank F (GSConstField F) = 8 := by
  have : Finite (GSConstField F) := finite_gsConstField F
  let _ : Fintype (GSConstField F) := Fintype.ofFinite (GSConstField F)
  have hcard := card_gsConstField F
  have hpow : Fintype.card (GSConstField F) = Fintype.card F ^ Module.finrank F (GSConstField F) :=
    Module.card_eq_pow_finrank (K := F) (V := GSConstField F)
  have hEq : Fintype.card F ^ Module.finrank F (GSConstField F) = Fintype.card F ^ 8 := by
    rw [← hpow, hcard, ← pow_mul]
  exact Nat.pow_right_injective Fintype.one_lt_card hEq

end FiniteFieldSetup

/-! ### 2. The Second Garcia–Stichtenoth Tower Coordinate Predicate -/

/-- **Second Garcia–Stichtenoth Tower Coordinates (`m`-th level):** a tuple `x : Fin (m + 1) → K`
of elements of a field extension `K / E` with `x 0` transcendental over `E`, generating `K` over
`E`, and satisfying `x_{i + 1} ^ Q + x_{i + 1} = x_i ^ Q / (x_i ^ (Q - 1) + 1)` for `0 ≤ i < m`. -/
structure IsGSTower (E : Type*) {K : Type*} [Field E] [Field K] [Algebra E K]
    (Q m : ℕ) (x : Fin (m + 1) → K) : Prop where
  /-- The base coordinate `x 0` is transcendental over `E`. -/
  transcendental_zero : Transcendental E (x 0)
  /-- The coordinates `x 0, ..., x m` generate `K` over `E`. -/
  adjoin_eq_top : IntermediateField.adjoin E (Set.range x) = ⊤
  /-- The recursive Garcia–Stichtenoth equations. -/
  equation : ∀ i : Fin m,
    x i.succ ^ Q + x i.succ = x i.castSucc ^ Q / (x i.castSucc ^ (Q - 1) + 1)

namespace IsGSTower

/-- Every coordinate `x i` in a Garcia–Stichtenoth tower (`1 < Q`) is transcendental over `E`. -/
theorem transcendental {E K : Type*} [Field E] [Field K] [Algebra E K]
    {Q m : ℕ} (hQ : 1 < Q) {x : Fin (m + 1) → K} (h : IsGSTower E Q m x) :
    ∀ i : Fin (m + 1), Transcendental E (x i) := by
  intro ⟨k, hk⟩
  induction k with
  | zero => exact h.transcendental_zero
  | succ k ih =>
    have hprev : Transcendental E (x ⟨k, by omega⟩) := ih (by omega)
    intro halg
    have heq := h.equation ⟨k, by omega⟩
    have hs0 : x ⟨k, by omega⟩ ^ (Q - 1) + 1 ≠ 0 := by
      intro hz
      apply hprev
      refine ⟨X ^ (Q - 1) + 1, ?_, by simpa using hz⟩
      intro h0
      have hd := congrArg Polynomial.natDegree h0
      rw [natDegree_add_eq_left_of_natDegree_lt (by simpa using hQ),
        natDegree_X_pow, natDegree_zero] at hd
      omega
    have hrhs : IsAlgebraic E (x ⟨k + 1, hk⟩ ^ Q + x ⟨k + 1, hk⟩) := (halg.pow Q).add halg
    set c : K := x ⟨k + 1, hk⟩ ^ Q + x ⟨k + 1, hk⟩
    have heq' : c = x ⟨k, by omega⟩ ^ Q / (x ⟨k, by omega⟩ ^ (Q - 1) + 1) := by
      simpa [c, Fin.succ, Fin.castSucc] using heq
    have hc_eq : x ⟨k, by omega⟩ ^ Q = c * (x ⟨k, by omega⟩ ^ (Q - 1) + 1) := by
      rw [heq', div_mul_cancel₀ _ hs0]
    -- `x k` is a root of the monic degree-`Q` polynomial `X ^ Q - c * X ^ (Q - 1) - c` over `E(c)`.
    have hcx_int : IsIntegral (E⟮c⟯) (x ⟨k, by omega⟩) := by
      let cg : E⟮c⟯ := IntermediateField.AdjoinSimple.gen E c
      let f : (E⟮c⟯)[X] := X ^ Q - (Polynomial.C cg * X ^ (Q - 1) + Polynomial.C cg)
      refine ⟨f, ?_, ?_⟩
      · have hdeg1 : (Polynomial.C cg * X ^ (Q - 1) + Polynomial.C cg).degree <
            (Q : WithBot ℕ) := by
          refine (degree_add_le _ _).trans_lt (max_lt ?_ ?_)
          · exact (degree_C_mul_X_pow_le (Q - 1) cg).trans_lt
              (by exact_mod_cast (by omega : Q - 1 < Q))
          · exact degree_C_le.trans_lt (by exact_mod_cast (by omega : 0 < Q))
        exact monic_X_pow_sub hdeg1
      · rw [← aeval_def]
        have hcg : algebraMap (E⟮c⟯) K cg = c := IntermediateField.AdjoinSimple.algebraMap_gen E c
        simp only [f, map_sub, map_add, map_pow, map_mul, aeval_X, aeval_C, hcg]
        linear_combination hc_eq
    have : Algebra.IsIntegral E E⟮c⟯ :=
      IntermediateField.isAlgebraic_adjoin_simple hrhs.isIntegral |>.isIntegral
    have hx_alg : IsAlgebraic E (x ⟨k, by omega⟩) :=
      (isIntegral_trans (R := E) (A := E⟮c⟯) (B := K) (x := x ⟨k, by omega⟩) hcx_int).isAlgebraic
    exact hprev hx_alg

theorem coord_ne_zero {E K : Type*} [Field E] [Field K] [Algebra E K]
    {Q m : ℕ} (hQ : 1 < Q) {x : Fin (m + 1) → K} (h : IsGSTower E Q m x) (i : Fin (m + 1)) :
    x i ≠ 0 :=
  (h.transcendental hQ i).ne_zero

theorem s_ne_zero {E K : Type*} [Field E] [Field K] [Algebra E K]
    {Q m : ℕ} (hQ : 1 < Q) {x : Fin (m + 1) → K} (h : IsGSTower E Q m x) (i : Fin (m + 1)) :
    x i ^ (Q - 1) + 1 ≠ 0 := by
  intro hz
  apply h.transcendental hQ i
  refine ⟨X ^ (Q - 1) + 1, ?_, by simpa using hz⟩
  intro h0
  have hd := congrArg Polynomial.natDegree h0
  rw [natDegree_add_eq_left_of_natDegree_lt (by simpa using hQ),
    natDegree_X_pow, natDegree_zero] at hd
  omega

/-- **Self-duality:** reversing and inverting coordinates (`y_i = x_{m - i}⁻¹`) gives another
level-`m` Garcia–Stichtenoth tower generating the same field `K`. -/
theorem reverse {E K : Type*} [Field E] [Field K] [Algebra E K]
    {Q m : ℕ} (hQ : 1 < Q) {x : Fin (m + 1) → K} (h : IsGSTower E Q m x) :
    IsGSTower E Q m (fun i => (x i.rev)⁻¹) := by
  refine ⟨?_, ?_, ?_⟩
  · intro halg
    apply h.transcendental hQ (Fin.last m)
    have : x (Fin.last m) = ((x (0 : Fin (m + 1)).rev)⁻¹)⁻¹ := by simp
    rw [this]
    exact halg.inv
  · rw [eq_top_iff, ← h.adjoin_eq_top, IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    have hmem : (x i)⁻¹ ∈
        IntermediateField.adjoin E (Set.range fun j : Fin (m + 1) => (x j.rev)⁻¹) :=
      IntermediateField.subset_adjoin E _ ⟨i.rev, by simp⟩
    simpa using inv_mem hmem
  · intro i
    set j : Fin m := ⟨m - 1 - i.val, by omega⟩
    have hrev_succ : i.succ.rev = j.castSucc := by ext; simp [j]; omega
    have hrev_cast : i.castSucc.rev = j.succ := by ext; simp [j]; omega
    rw [hrev_succ, hrev_cast]
    have heq := h.equation j
    have ha0 : x j.castSucc ≠ 0 := h.coord_ne_zero hQ j.castSucc
    have hb0 : x j.succ ≠ 0 := h.coord_ne_zero hQ j.succ
    have hsa0 : x j.castSucc ^ (Q - 1) + 1 ≠ 0 := h.s_ne_zero hQ j.castSucc
    have hsb0 : (x j.succ)⁻¹ ^ (Q - 1) + 1 ≠ 0 := by
      intro hz
      have h1 : x j.succ ^ (Q - 1) + 1 = 0 := by
        have := congrArg (fun t => t * x j.succ ^ (Q - 1)) hz
        simp only [add_mul, inv_pow, inv_mul_cancel₀ (pow_ne_zero (Q - 1) hb0), one_mul,
          zero_mul] at this
        linear_combination this
      exact h.s_ne_zero hQ j.succ h1
    have hq1 : x j.castSucc ^ Q = x j.castSucc * x j.castSucc ^ (Q - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ Q)]
    have hq2 : x j.succ ^ Q = x j.succ * x j.succ ^ (Q - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ Q)]
    have heq' : (x j.succ ^ Q + x j.succ) * (x j.castSucc ^ (Q - 1) + 1) = x j.castSucc ^ Q := by
      rw [heq, div_mul_cancel₀ _ hsa0]
    rw [eq_div_iff hsb0]
    have haq : x j.castSucc ^ Q ≠ 0 := pow_ne_zero Q ha0
    have hbq : x j.succ ^ Q ≠ 0 := pow_ne_zero Q hb0
    have hbq1 : x j.succ ^ (Q - 1) ≠ 0 := pow_ne_zero (Q - 1) hb0
    have htarget : ((x j.castSucc)⁻¹ ^ Q + (x j.castSucc)⁻¹) * ((x j.succ)⁻¹ ^ (Q - 1) + 1) *
        (x j.castSucc ^ Q * x j.succ ^ Q) =
        (x j.succ)⁻¹ ^ Q * (x j.castSucc ^ Q * x j.succ ^ Q) := by
      have h1 : ((x j.castSucc)⁻¹ ^ Q + (x j.castSucc)⁻¹) * x j.castSucc ^ Q =
          1 + x j.castSucc ^ (Q - 1) := by
        rw [add_mul, inv_pow, inv_mul_cancel₀ haq, hq1, ← mul_assoc, inv_mul_cancel₀ ha0, one_mul]
      have h2 : ((x j.succ)⁻¹ ^ (Q - 1) + 1) * x j.succ ^ Q = x j.succ + x j.succ ^ Q := by
        rw [add_mul, one_mul, inv_pow, hq2, mul_comm (x j.succ), ← mul_assoc,
          inv_mul_cancel₀ hbq1, one_mul]
      have h3 : (x j.succ)⁻¹ ^ Q * (x j.castSucc ^ Q * x j.succ ^ Q) = x j.castSucc ^ Q := by
        rw [inv_pow, mul_left_comm, inv_mul_cancel₀ hbq, mul_one]
      calc ((x j.castSucc)⁻¹ ^ Q + (x j.castSucc)⁻¹) * ((x j.succ)⁻¹ ^ (Q - 1) + 1) *
            (x j.castSucc ^ Q * x j.succ ^ Q)
          = (((x j.castSucc)⁻¹ ^ Q + (x j.castSucc)⁻¹) * x j.castSucc ^ Q) *
              (((x j.succ)⁻¹ ^ (Q - 1) + 1) * x j.succ ^ Q) := by ring
        _ = (1 + x j.castSucc ^ (Q - 1)) * (x j.succ + x j.succ ^ Q) := by rw [h1, h2]
        _ = (x j.succ ^ Q + x j.succ) * (x j.castSucc ^ (Q - 1) + 1) := by ring
        _ = x j.castSucc ^ Q := heq'
        _ = _ := h3.symm
    exact mul_right_cancel₀ (mul_ne_zero haq hbq) htarget

/-- The `k`-th intermediate field `E(x 0, ..., x k)` of the tower (`k ≤ m`). -/
@[expose]
def level {E K : Type*} [Field E] [Field K] [Algebra E K]
    {Q m : ℕ} {x : Fin (m + 1) → K} (_h : IsGSTower E Q m x) (k : Fin (m + 1)) :
    IntermediateField E K :=
  IntermediateField.adjoin E (Set.range fun j : Fin (k.val + 1) => x ⟨j.val, by omega⟩)

/-- The coordinates `x 0, ..., x k` viewed inside `h.level k`. -/
@[expose]
def prefixCoord {E K : Type*} [Field E] [Field K] [Algebra E K]
    {Q m : ℕ} {x : Fin (m + 1) → K} (h : IsGSTower E Q m x) (k : Fin (m + 1)) :
    Fin (k.val + 1) → h.level k :=
  fun j => ⟨x ⟨j.val, by omega⟩, IntermediateField.subset_adjoin E _ ⟨j, rfl⟩⟩

/-- The final recursive tower equation expressed via `h.prefixCoord`. -/
theorem equation_last_prefixCoord {E K : Type*} [Field E] [Field K] [Algebra E K]
    {Q m : ℕ} {x : Fin (m + 2) → K} (h : IsGSTower E Q (m + 1) x) :
    x (Fin.last (m + 1)) ^ Q + x (Fin.last (m + 1)) =
      algebraMap (h.level ⟨m, by omega⟩) K
        (h.prefixCoord ⟨m, by omega⟩ (Fin.last m) ^ Q /
          (h.prefixCoord ⟨m, by omega⟩ (Fin.last m) ^ (Q - 1) + 1)) := by
  simpa [prefixCoord, Fin.last] using h.equation (Fin.last m)

theorem isGSTower_prefix {E K : Type*} [Field E] [Field K] [Algebra E K]
    {Q m : ℕ} {x : Fin (m + 1) → K} (h : IsGSTower E Q m x) (k : Fin (m + 1)) :
    IsGSTower E Q k.val (h.prefixCoord k) := by
  refine ⟨?_, ?_, ?_⟩
  · intro halg
    have h0 := (isAlgebraic_algHom_iff (h.level k).val (h.level k).val.injective).mpr halg
    exact h.transcendental_zero (by simpa [prefixCoord] using h0)
  · apply IntermediateField.map_injective (h.level k).val
    rw [IntermediateField.adjoin_map, ← Set.range_comp, ← AlgHom.fieldRange_eq_map,
      IntermediateField.fieldRange_val]
    rfl
  · intro i
    apply Subtype.ext
    have heq := h.equation ⟨i.val, by omega⟩
    simpa [prefixCoord, Fin.succ, Fin.castSucc] using heq

/-- The `r`-th suffix intermediate field `E(x r, ..., x m)` of the tower. -/
@[expose]
def suffixLevel {E K : Type*} [Field E] [Field K] [Algebra E K]
    {Q m : ℕ} {x : Fin (m + 1) → K} (_h : IsGSTower E Q m x) (r : Fin (m + 1)) :
    IntermediateField E K :=
  IntermediateField.adjoin E (Set.range fun j : Fin (m - r.val + 1) => x ⟨r.val + j.val, by omega⟩)

/-- The coordinates `x r, ..., x m` viewed inside `h.suffixLevel r`. -/
@[expose]
def suffixCoord {E K : Type*} [Field E] [Field K] [Algebra E K]
    {Q m : ℕ} {x : Fin (m + 1) → K} (h : IsGSTower E Q m x) (r : Fin (m + 1)) :
    Fin (m - r.val + 1) → h.suffixLevel r :=
  fun j => ⟨x ⟨r.val + j.val, by omega⟩, IntermediateField.subset_adjoin E _ ⟨j, rfl⟩⟩

theorem isGSTower_suffix {E K : Type*} [Field E] [Field K] [Algebra E K]
    {Q m : ℕ} (hQ : 1 < Q) {x : Fin (m + 1) → K} (h : IsGSTower E Q m x) (r : Fin (m + 1)) :
    IsGSTower E Q (m - r.val) (h.suffixCoord r) := by
  refine ⟨?_, ?_, ?_⟩
  · intro halg
    have hr :=
      (isAlgebraic_algHom_iff (h.suffixLevel r).val (h.suffixLevel r).val.injective).mpr halg
    exact h.transcendental hQ r (by simpa [suffixCoord] using hr)
  · apply IntermediateField.map_injective (h.suffixLevel r).val
    rw [IntermediateField.adjoin_map, ← Set.range_comp, ← AlgHom.fieldRange_eq_map,
      IntermediateField.fieldRange_val]
    rfl
  · intro i
    apply Subtype.ext
    have heq := h.equation ⟨r.val + i.val, by omega⟩
    simpa [suffixCoord, Fin.succ, Fin.castSucc, Nat.add_assoc] using heq

/-- For a level-`(m + 1)` tower, the top field is generated over `h.level m` by `x (Fin.last _)`. -/
theorem adjoin_last_over_prev {E K : Type*} [Field E] [Field K] [Algebra E K]
    {Q m : ℕ} {x : Fin (m + 2) → K} (h : IsGSTower E Q (m + 1) x) :
    (h.level ⟨m, by omega⟩)⟮x (Fin.last (m + 1))⟯ = ⊤ := by
  apply IntermediateField.restrictScalars_injective E
  rw [IntermediateField.restrictScalars_top, eq_top_iff, ← h.adjoin_eq_top,
    IntermediateField.adjoin_le_iff]
  rintro _ ⟨i, rfl⟩
  by_cases hi : i.val ≤ m
  · have hi' : i.val < (⟨m, by omega⟩ : Fin (m + 2)).val + 1 := by simp; omega
    let xi : h.level ⟨m, by omega⟩ :=
      ⟨x i, IntermediateField.subset_adjoin E _ ⟨⟨i.val, hi'⟩, rfl⟩⟩
    exact IntermediateField.algebraMap_mem ((h.level ⟨m, by omega⟩)⟮x (Fin.last (m + 1))⟯) xi
  · have hlast : i = Fin.last (m + 1) := by ext; simp; omega
    rw [hlast]
    exact IntermediateField.mem_adjoin_simple_self _ _

end IsGSTower

universe u

/-- **Existence of the Second Garcia–Stichtenoth Tower:** for every field `E`, every `Q > 1`, and
every level `m : ℕ`, there exists a field extension `K / E` in the same universe with coordinates
`x : Fin (m + 1) → K` satisfying `IsGSTower E Q m x`. -/
theorem exists_isGSTower (E : Type u) [Field E] {Q : ℕ} (hQ : 1 < Q) (m : ℕ) :
    ∃ (K : Type u) (_ : Field K) (_ : Algebra E K) (x : Fin (m + 1) → K),
      IsGSTower E Q m x := by
  classical
  let L := AlgebraicClosure (RatFunc E)
  -- Construct `a : Fin (m + 1) → L` inductively inside `L = AlgebraicClosure (RatFunc E)`.
  have hex : ∀ n : ℕ, ∃ a : Fin (n + 1) → L,
      Transcendental E (a 0) ∧
      (∀ i : Fin (n + 1), a i ^ (Q - 1) + 1 ≠ 0) ∧
      (∀ i : Fin n, a i.succ ^ Q + a i.succ = a i.castSucc ^ Q / (a i.castSucc ^ (Q - 1) + 1)) := by
    intro n
    induction n with
    | zero =>
      refine ⟨fun _ => algebraMap (RatFunc E) L RatFunc.X, ?_, ?_, fun i => Fin.elim0 i⟩
      · exact (transcendental_algebraMap_iff (algebraMap (RatFunc E) L).injective).mpr
          RatFunc.transcendental_X
      · intro i hz
        have htr : Transcendental E (algebraMap (RatFunc E) L RatFunc.X) :=
          (transcendental_algebraMap_iff (algebraMap (RatFunc E) L).injective).mpr
            RatFunc.transcendental_X
        apply htr
        refine ⟨X ^ (Q - 1) + 1, ?_, by simpa using hz⟩
        intro h0
        have hd := congrArg Polynomial.natDegree h0
        rw [natDegree_add_eq_left_of_natDegree_lt (by simpa using hQ),
          natDegree_X_pow, natDegree_zero] at hd
        omega
    | succ n ih =>
      obtain ⟨a, ha0, has, haeq⟩ := ih
      let rhs : L := a (Fin.last n) ^ Q / (a (Fin.last n) ^ (Q - 1) + 1)
      let f : L[X] := X ^ Q + X - C rhs
      have hdeg : f.degree = Q := by
        dsimp [f]
        rw [add_sub_assoc, degree_add_eq_left_of_degree_lt, degree_X_pow]
        rw [degree_X_pow]
        exact (degree_X_sub_C_le _).trans_lt (by exact_mod_cast hQ)
      obtain ⟨b, hb⟩ := IsAlgClosed.exists_aeval_eq_zero L f
        (by rw [hdeg]; exact_mod_cast (by omega : Q ≠ 0))
      have hb_eq : b ^ Q + b = rhs := sub_eq_zero.mp (by simpa [f] using hb)
      let a' : Fin (n + 2) → L := Fin.snoc a b
      have hsub : IsGSTower E Q (n + 1)
          (fun i : Fin (n + 2) =>
            (⟨a' i, IntermediateField.subset_adjoin E _ ⟨i, rfl⟩⟩ :
              IntermediateField.adjoin E (Set.range a'))) := by
        refine ⟨?_, ?_, ?_⟩
        · intro halg
          have h0 : a' 0 = a 0 := by simp [a']
          rw [← h0] at ha0
          exact ha0 ((isAlgebraic_algHom_iff (IntermediateField.adjoin E (Set.range a')).val
            (IntermediateField.adjoin E (Set.range a')).val.injective).mpr halg)
        · apply IntermediateField.map_injective (IntermediateField.adjoin E (Set.range a')).val
          rw [IntermediateField.adjoin_map, ← Set.range_comp, ← AlgHom.fieldRange_eq_map,
            IntermediateField.fieldRange_val]
          rfl
        · intro i
          apply Subtype.ext
          change a' i.succ ^ Q + a' i.succ = a' i.castSucc ^ Q / (a' i.castSucc ^ (Q - 1) + 1)
          by_cases hi : i.val < n
          · have h1 : a' i.castSucc = a ⟨i.val, by omega⟩ := by
              simp [a']
            have h2 : a' i.succ = a ⟨i.val + 1, by omega⟩ := by
              simp only [a', Fin.snoc, Fin.val_succ, show i.val + 1 < n + 1 by omega, ↓reduceDIte,
                cast_eq]
              rfl
            rw [h1, h2]
            exact haeq ⟨i.val, hi⟩
          · have heq_n : i.val = n := by omega
            have h1 : a' i.castSucc = a (Fin.last n) := by
              simp only [a', Fin.snoc, Fin.val_castSucc, heq_n, Nat.lt_succ_self, ↓reduceDIte,
                cast_eq]
              congr 1; ext; simp [heq_n]
            have h2 : a' i.succ = b := by
              have : i.succ = Fin.last (n + 1) := by ext; simp [heq_n]
              rw [this]
              simp [a']
            rw [h1, h2]
            exact hb_eq
      refine ⟨a', by simpa [a', Fin.snoc] using ha0, fun i => ?_, fun i => ?_⟩
      · have hs := hsub.s_ne_zero hQ i
        intro hz
        exact hs (Subtype.ext (by simpa using hz))
      · exact congrArg Subtype.val (hsub.equation i)
  obtain ⟨a, ha0, _, haeq⟩ := hex m
  let K := IntermediateField.adjoin E (Set.range a)
  let x : Fin (m + 1) → K := fun i => ⟨a i, IntermediateField.subset_adjoin E _ ⟨i, rfl⟩⟩
  refine ⟨K, inferInstance, inferInstance, x, ?_, ?_, ?_⟩
  · intro halg
    exact ha0 ((isAlgebraic_algHom_iff K.val K.val.injective).mpr halg)
  · apply IntermediateField.map_injective K.val
    rw [IntermediateField.adjoin_map, ← Set.range_comp, ← AlgHom.fieldRange_eq_map,
      IntermediateField.fieldRange_val]
    rfl
  · intro i
    apply Subtype.ext
    exact haeq i

/-! ### 3. Degree, Separability, Exact Constants, and the Unique Infinite Place -/

section StructureTheorems

/-- Bundle of inductive structural properties for a level-`m` Garcia–Stichtenoth tower over a
quadratic finite field `E` (`|E| = Q ^ 2`, `1 < Q`). -/
private structure GSTowerCore (E K : Type*) [Field E] [Fintype E] [Field K] [Algebra E K]
    (Q m : ℕ) (x : Fin (m + 1) → K) : Prop where
  isFunctionField : IsFunctionField E K
  isIntegrallyClosedIn : IsIntegrallyClosedIn E K
  finiteDimensional : FiniteDimensional E⟮x 0⟯ K
  finrank_eq : Module.finrank E⟮x 0⟯ K = Q ^ m
  isSeparable : Algebra.IsSeparable E⟮x 0⟯ K
  exists_infty : ∃ P : Place E K,
    P.degree = 1 ∧
    (∀ i : Fin (m + 1), P.ord (x i) = -(Q ^ (m - i.val) : ℤ)) ∧
    (∀ P' : Place E K, P'.ord (x 0) < 0 → P' = P)

/-- Pushforward of `gsSubgroup E Q` into a field `F` over `E` preserves cardinality and has
additive polynomial `X ^ Q + X`. -/
theorem map_gsSubgroup_props {E F : Type*} [Field E] [Fintype E] [Field F] [Algebra E F]
    {Q : ℕ} (hQ : 1 < Q) (hcard : Fintype.card E = Q ^ 2) :
    let V : AddSubgroup F := (gsSubgroup E Q hQ hcard).map (algebraMap E F).toAddMonoidHom
    ∃ (_ : Fintype V),
      Fintype.card V = Q ∧
      (∀ c ∈ V, IsAlgebraic E c) ∧
      V.additivePolynomial = X ^ Q + X := by
  classical
  let V : AddSubgroup F := (gsSubgroup E Q hQ hcard).map (algebraMap E F).toAddMonoidHom
  have hinj : Function.Injective (algebraMap E F) := (algebraMap E F).injective
  let e : gsSubgroup E Q hQ hcard ≃ V :=
    { toFun := fun c => ⟨algebraMap E F c.1, ⟨c.1, c.2, rfl⟩⟩
      invFun := fun v => ⟨v.2.choose, v.2.choose_spec.1⟩
      left_inv := fun c => Subtype.ext (hinj (by exact (Exists.choose_spec (⟨c.1, c.2, rfl⟩ :
        ∃ a ∈ gsSubgroup E Q hQ hcard, algebraMap E F a = algebraMap E F c.1)).2))
      right_inv := fun v => Subtype.ext v.2.choose_spec.2 }
  let _ : Fintype V := Fintype.ofEquiv (gsSubgroup E Q hQ hcard) e
  refine ⟨inferInstance, ?_, ?_, ?_⟩
  · rw [Fintype.card_congr e.symm, card_gsSubgroup hQ hcard]
  · rintro _ ⟨a, _, rfl⟩
    exact isAlgebraic_algebraMap a
  · rw [V.additivePolynomial_eq_prod]
    have hmap : (gsSubgroup E Q hQ hcard).additivePolynomial.map (algebraMap E F) =
        ∏ c : V, (X - C (c : F)) := by
      rw [AddSubgroup.additivePolynomial_eq_prod, Polynomial.map_prod]
      refine Fintype.prod_equiv e _ _ fun c => ?_
      simp [e]
    rw [← hmap, additivePolynomial_gsSubgroup hQ hcard]
    simp

/-- The core structural properties hold for every `m` by induction on `m`. -/
private theorem gsTowerCore_of_isGSTower {E : Type*} [Field E] [Fintype E]
    {Q : ℕ} (hQ : 1 < Q) (hcard : Fintype.card E = Q ^ 2) :
    ∀ {m : ℕ} {K : Type*} [Field K] [Algebra E K] {x : Fin (m + 1) → K},
      IsGSTower E Q m x → GSTowerCore E K Q m x
  | 0, K, _, _, x, h => by
    have htop : E⟮x 0⟯ = ⊤ := by
      have hrange : Set.range x = {x 0} := by
        ext y
        simp only [Set.mem_range, Set.mem_singleton_iff]
        exact ⟨fun ⟨i, hi⟩ => by rw [Fin.eq_zero i] at hi; exact hi.symm, fun hy => ⟨0, hy.symm⟩⟩
      simpa [hrange] using h.adjoin_eq_top
    let eRat : RatFunc E ≃ₐ[E] K :=
      (RatFunc.algEquivOfTranscendental (x 0) h.transcendental_zero).trans
        ((IntermediateField.equivOfEq htop).trans IntermediateField.topEquiv)
    have heRat_X : eRat RatFunc.X = x 0 := by
      change ((RatFunc.algEquivOfTranscendental (x 0) h.transcendental_zero RatFunc.X :
        E⟮x 0⟯) : K) = x 0
      rw [RatFunc.algEquivOfTranscendental_X]
    let eTop : E⟮x 0⟯ ≃ₗ[E⟮x 0⟯] K :=
      { toFun := Subtype.val
        invFun := fun a => ⟨a, htop ▸ trivial⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have : FiniteDimensional E⟮x 0⟯ K := Module.Finite.equiv eTop
    have hFF : IsFunctionField E K :=
      IsFunctionField.of_finiteDimensional_adjoin h.transcendental_zero
    have hIC : IsIntegrallyClosedIn E K :=
      eRat.isIntegrallyClosedIn.mp (TauCeti.isIntegrallyClosedIn_ratFunc (k := E))
    have hfin : Module.finrank E⟮x 0⟯ K = 1 := by
      rw [← LinearEquiv.finrank_eq eTop, Module.finrank_self]
    have hsep : Algebra.IsSeparable E⟮x 0⟯ K := by
      refine ⟨fun a => ?_⟩
      have ha : a ∈ E⟮x 0⟯ := htop ▸ trivial
      exact isSeparable_algebraMap (F := E⟮x 0⟯) (⟨a, ha⟩ : E⟮x 0⟯)
    let P_inf : Place E K := (Place.infty E).map eRat
    refine ⟨hFF, hIC, inferInstance, by simpa using hfin, hsep, P_inf, ?_, ?_, ?_⟩
    · rw [Place.degree_map, Place.degree_infty]
    · intro i
      have hi : i = 0 := Fin.eq_zero i
      subst hi
      simp only [Fin.val_zero, Nat.sub_zero, pow_zero]
      rw [show x 0 = eRat RatFunc.X from heRat_X.symm, Place.ord_map_apply, Place.ord_infty]
      simp [RatFunc.intDegree_X]
    · intro P' hP'
      have hneg : (P'.map eRat.symm).ord RatFunc.X < 0 := by
        rw [Place.ord_map, AlgEquiv.symm_symm, heRat_X]
        exact hP'
      have hnotmem : (RatFunc.X : RatFunc E) ∉ (P'.map eRat.symm).integers := by
        rw [Place.mem_integers_iff_ord_nonneg]
        omega
      have heq : P'.map eRat.symm = Place.infty E :=
        Place.X_notMem_integers_iff_eq_infty.mp hnotmem
      rw [← Place.map_map_symm eRat P', heq]
  | m + 1, K, _, _, x, h => by
    let K₀ := h.level ⟨m, by omega⟩
    let x₀ := h.prefixCoord ⟨m, by omega⟩
    have h₀ : IsGSTower E Q m x₀ := h.isGSTower_prefix ⟨m, by omega⟩
    have ih := gsTowerCore_of_isGSTower hQ hcard h₀
    have hgen : K₀⟮x (Fin.last (m + 1))⟯ = ⊤ := h.adjoin_last_over_prev
    obtain ⟨V_fintype, hV_card, hV_alg, hV_poly⟩ := map_gsSubgroup_props (F := K₀) hQ hcard
    let V : AddSubgroup K₀ := (gsSubgroup E Q hQ hcard).map (algebraMap E K₀).toAddMonoidHom
    let _ : Fintype V := V_fintype
    let u : K₀ := x₀ (Fin.last m) ^ Q / (x₀ (Fin.last m) ^ (Q - 1) + 1)
    let y : K := x (Fin.last (m + 1))
    have hy : aeval y V.additivePolynomial = algebraMap K₀ K u := by
      rw [hV_poly, map_add, map_pow, aeval_X]
      simpa [u, y, x₀, IsGSTower.prefixCoord, Fin.last] using h.equation (Fin.last m)
    obtain ⟨P₀, hP₀_deg, hP₀_ord, hP₀_uniq⟩ := ih.exists_infty
    -- At `P₀`, `x₀ (Fin.last m)` has order `-1`, so `u` has order `-1`!
    have hxm_ord : P₀.ord (x₀ (Fin.last m)) = -1 := by
      simpa [Fin.last] using hP₀_ord (Fin.last m)
    have hxm_ne : x₀ (Fin.last m) ≠ 0 := h₀.coord_ne_zero hQ (Fin.last m)
    have hs_ne : x₀ (Fin.last m) ^ (Q - 1) + 1 ≠ 0 := h₀.s_ne_zero hQ (Fin.last m)
    have hs_ord : P₀.ord (x₀ (Fin.last m) ^ (Q - 1) + 1) = -((Q - 1 : ℕ) : ℤ) := by
      have h1 : P₀.ord (x₀ (Fin.last m) ^ (Q - 1)) = -((Q - 1 : ℕ) : ℤ) := by
        rw [P₀.ord_pow, hxm_ord]; ring
      have hne : P₀.ord (x₀ (Fin.last m) ^ (Q - 1)) ≠ P₀.ord (1 : K₀) := by
        rw [h1, P₀.ord_one]; omega
      rw [P₀.ord_add_eq_min_of_ord_ne (pow_ne_zero _ hxm_ne) one_ne_zero hne, h1, P₀.ord_one]
      omega
    have hu_ord : P₀.ord u = -1 := by
      rw [P₀.ord_div (pow_ne_zero Q hxm_ne) hs_ne, P₀.ord_pow, hxm_ord, hs_ord]
      have : 1 ≤ Q := by omega
      zify [this]
      ring
    have hpole : ∃ w : K₀, P₀.ord (u - aeval w V.additivePolynomial) < 0 ∧
        Int.gcd (Fintype.card V) (P₀.ord (u - aeval w V.additivePolynomial)) = 1 :=
      ⟨0, by
        rw [hV_poly, map_add, map_pow, aeval_X, zero_pow (by omega : Q ≠ 0), add_zero, sub_zero,
          hu_ord]
        omega, by
        rw [hV_poly, map_add, map_pow, aeval_X, zero_pow (by omega : Q ≠ 0), add_zero, sub_zero,
          hu_ord]
        simp⟩
    have : FiniteDimensional K₀ K := V.finiteDimensional_of_aeval_additivePolynomial_eq hy hgen
    have : IsGalois K₀ K := V.isGalois_of_aeval_additivePolynomial_eq hy hgen
    have hfin_step : Module.finrank K₀ K = Q := by
      rw [← hV_card]
      exact TauCeti.finrank_eq_card_of_exists_reduced_additivePolynomial_pole V
        ih.isFunctionField hV_alg hgen hy P₀ hpole
    have hIC : IsIntegrallyClosedIn E K :=
      TauCeti.isIntegrallyClosedIn_of_exists_reduced_additivePolynomial_pole V
        ih.isFunctionField ih.isIntegrallyClosedIn hV_alg hgen hy P₀ hpole
    have hFF : IsFunctionField E K := ih.isFunctionField.finite_extension
    -- Scalar tower `E⟮x 0⟯ ⊆ K₀ ⊆ K`
    have hx0_mem : x 0 ∈ K₀ := IntermediateField.subset_adjoin E _ ⟨0, rfl⟩
    have hle : E⟮x 0⟯ ≤ K₀ :=
      IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hx0_mem)
    let _ : Algebra E⟮x 0⟯ K₀ := (IntermediateField.inclusion hle).toRingHom.toAlgebra
    have : IsScalarTower E⟮x 0⟯ K₀ K := IsScalarTower.of_algebraMap_eq fun _ => rfl
    let hEquivBase : E⟮x₀ 0⟯ ≃ₐ[E] E⟮x 0⟯ :=
      { toFun := fun a => ⟨a.1.1, by
          have hsub : E⟮x₀ 0⟯ ≤ (E⟮x 0⟯).comap K₀.val :=
            IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr
              (IntermediateField.mem_adjoin_simple_self E (x 0)))
          exact hsub a.2⟩
        invFun := fun b => ⟨⟨b.1, hle b.2⟩, by
          have hsub : E⟮x 0⟯ ≤ (E⟮x₀ 0⟯).map K₀.val :=
            IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr
              ⟨x₀ 0, IntermediateField.mem_adjoin_simple_self E (x₀ 0), rfl⟩)
          obtain ⟨c, hc, hce⟩ := hsub b.2
          exact (Subtype.ext hce : c = ⟨b.1, hle b.2⟩) ▸ hc⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_mul' := fun _ _ => rfl
        map_add' := fun _ _ => rfl
        commutes' := fun _ => rfl }
    have hsmul_eq : ∀ (c : E⟮x₀ 0⟯) (a : K₀), hEquivBase c • a = c • a := fun _ _ => rfl
    have hfin_K₀_inst : FiniteDimensional E⟮x 0⟯ K₀ ∧ Module.finrank E⟮x 0⟯ K₀ = Q ^ m := by
      have := ih.finiteDimensional
      let b0 := Module.finBasis E⟮x₀ 0⟯ K₀
      have hli : LinearIndependent E⟮x 0⟯ b0 := by
        refine Fintype.linearIndependent_iff.mpr fun g hg i => ?_
        have hg' : ∑ j, hEquivBase.symm (g j) • b0 j = 0 := by
          simpa [← hsmul_eq] using hg
        have h0 := Fintype.linearIndependent_iff.mp b0.linearIndependent _ hg' i
        exact hEquivBase.symm.injective (h0.trans (map_zero _).symm)
      have hsp : ⊤ ≤ Submodule.span E⟮x 0⟯ (Set.range b0) := by
        intro a _
        have ha : a ∈ Submodule.span E⟮x₀ 0⟯ (Set.range b0) := b0.span_eq.symm ▸ trivial
        refine Submodule.span_induction (p := fun z _ => z ∈ Submodule.span E⟮x 0⟯ (Set.range b0))
          (fun z hz => Submodule.subset_span hz) (zero_mem _)
          (fun _ _ _ _ h1 h2 => add_mem h1 h2)
          (fun c z _ hz => Submodule.smul_mem _ (hEquivBase c) hz) ha
      let b1 : Module.Basis (Fin (Module.finrank E⟮x₀ 0⟯ K₀)) E⟮x 0⟯ K₀ :=
        Module.Basis.mk hli hsp
      exact ⟨Module.Finite.of_basis b1, by
        rw [Module.finrank_eq_card_basis b1, Fintype.card_fin, ih.finrank_eq]⟩
    have : FiniteDimensional E⟮x 0⟯ K₀ := hfin_K₀_inst.1
    have hfin_K₀ : Module.finrank E⟮x 0⟯ K₀ = Q ^ m := hfin_K₀_inst.2
    have : FiniteDimensional E⟮x 0⟯ K := Module.Finite.trans K₀ K
    have hfin_K : Module.finrank E⟮x 0⟯ K = Q ^ (m + 1) := by
      rw [← Module.finrank_mul_finrank E⟮x 0⟯ K₀ K, hfin_K₀, hfin_step, pow_succ]
    have : Algebra.IsSeparable E⟮x 0⟯ K₀ := by
      have := ih.isSeparable
      refine ⟨fun a => ?_⟩
      have hsep_a := Algebra.IsSeparable.isSeparable E⟮x₀ 0⟯ a
      have hp_root : aeval a ((minpoly E⟮x₀ 0⟯ a).map hEquivBase.toRingHom) = 0 := by
        rw [Polynomial.aeval_def, Polynomial.eval₂_map]
        exact minpoly.aeval E⟮x₀ 0⟯ a
      exact (Polynomial.Separable.map hsep_a).of_dvd (minpoly.dvd E⟮x 0⟯ a hp_root)
    have : Algebra.IsSeparable E⟮x 0⟯ K := Algebra.IsSeparable.trans E⟮x 0⟯ K₀ K
    -- Unique infinite place `P_inf` of `K` above `P₀`.
    obtain ⟨P_inf, hP_inf_res⟩ :=
      Place.restrict_surjective_of_finiteDimensional (k := E) (k' := E) (F := K₀) (F' := K)
        ih.isFunctionField hFF P₀
    dsimp only at hP_inf_res
    have hram : Place.ramificationIdx K₀ P_inf = Q := by
      rw [← hV_card]
      exact Place.ramificationIdx_eq_card_of_aeval_additivePolynomial_eq_of_gcd_ord_eq_one E K₀ V
        hV_alg hgen hy (by rw [hP_inf_res, hu_ord]; omega) (by rw [hP_inf_res, hu_ord]; simp)
    have hrel_deg : Place.relativeDegree E K₀ P_inf = 1 := by
      have hle_sum := Place.sum_ramificationIdx_mul_relativeDegree_le_finrank
        (k' := E) (F' := K) E K₀ P₀ {P_inf} (by simp [hP_inf_res])
      simp only [Finset.sum_singleton, hram, hfin_step] at hle_sum
      have hpos := Place.one_le_relativeDegree E K₀ P_inf
      nlinarith
    have hP_inf_deg : P_inf.degree = 1 := by
      rw [Place.degree_eq_degree_restrict_mul_relativeDegree (k := E) (F := K₀),
        hP_inf_res, hP₀_deg, hrel_deg, mul_one]
    have hy_ord : P_inf.ord y = -1 := by
      have h := Place.ord_eq_of_aeval_additivePolynomial_eq_of_gcd_ord_eq_one
        (P' := P_inf) E K₀ V hV_alg hgen hy
        (by rw [hP_inf_res, hu_ord]; omega) (by rw [hP_inf_res, hu_ord]; simp)
      rwa [hP_inf_res, hu_ord] at h
    refine ⟨hFF, hIC, inferInstance, hfin_K, inferInstance, P_inf, hP_inf_deg, ?_, ?_⟩
    · intro i
      by_cases hi : i.val ≤ m
      · have hilt : i.val < m + 1 := by omega
        have hcast : x i = algebraMap K₀ K (x₀ ⟨i.val, hilt⟩) := congrArg x (Fin.ext rfl)
        rw [hcast, Place.ord_algebraMap_restrict (k := E) (F := K₀), hram, hP_inf_res,
          hP₀_ord ⟨i.val, hilt⟩]
        have hsub : m + 1 - i.val = (m - i.val) + 1 := by omega
        rw [hsub, pow_succ']
        push_cast
        ring
      · have hlast : i = Fin.last (m + 1) := by ext; simp; omega
        rw [hlast]
        simpa [Fin.last, y] using hy_ord
    · intro P' hP'
      classical
      have hres_neg : (P'.restrict E K₀).ord (x₀ 0) < 0 := by
        have h := Place.ord_algebraMap_restrict (k := E) (F := K₀) (P' := P') (x₀ 0)
        change P'.ord (x 0) = _ at h
        by_contra hge
        have hnonneg : 0 ≤ (Place.ramificationIdx K₀ P' : ℤ) * (P'.restrict E K₀).ord (x₀ 0) :=
          mul_nonneg (Int.natCast_nonneg _) (not_lt.mp hge)
        omega
      have hres_eq : P'.restrict E K₀ = P₀ := hP₀_uniq _ hres_neg
      by_contra hne
      have hle_sum := Place.sum_ramificationIdx_mul_relativeDegree_le_finrank
        (k' := E) (F' := K) E K₀ P₀ {P_inf, P'} (by
          intro Q' hQ'
          rcases Finset.mem_insert.mp hQ' with rfl | hQ'
          · exact hP_inf_res
          · rw [Finset.mem_singleton.mp hQ']; exact hres_eq)
      rw [Finset.sum_pair (Ne.symm hne), hram, hrel_deg, hfin_step, mul_one] at hle_sum
      have h1 := Place.ramificationIdx_pos K₀ P'
      have h2 := Place.one_le_relativeDegree E K₀ P'
      have h3 : 1 ≤ Place.ramificationIdx K₀ P' * Place.relativeDegree E K₀ P' :=
        Nat.mul_le_mul h1 h2
      omega

namespace IsGSTower

variable {E K : Type*} [Field E] [Fintype E] [Field K] [Algebra E K]
variable {Q m : ℕ} {x : Fin (m + 1) → K}

theorem isFunctionField (hQ : 1 < Q) (hcard : Fintype.card E = Q ^ 2) (h : IsGSTower E Q m x) :
    IsFunctionField E K :=
  (gsTowerCore_of_isGSTower hQ hcard h).isFunctionField

theorem isIntegrallyClosedIn (hQ : 1 < Q) (hcard : Fintype.card E = Q ^ 2)
    (h : IsGSTower E Q m x) : IsIntegrallyClosedIn E K :=
  (gsTowerCore_of_isGSTower hQ hcard h).isIntegrallyClosedIn

theorem finiteDimensional_adjoin_zero (hQ : 1 < Q) (hcard : Fintype.card E = Q ^ 2)
    (h : IsGSTower E Q m x) : FiniteDimensional E⟮x 0⟯ K :=
  (gsTowerCore_of_isGSTower hQ hcard h).finiteDimensional

theorem finrank_adjoin_zero (hQ : 1 < Q) (hcard : Fintype.card E = Q ^ 2)
    (h : IsGSTower E Q m x) : Module.finrank E⟮x 0⟯ K = Q ^ m :=
  (gsTowerCore_of_isGSTower hQ hcard h).finrank_eq

theorem isSeparable_adjoin_zero (hQ : 1 < Q) (hcard : Fintype.card E = Q ^ 2)
    (h : IsGSTower E Q m x) : Algebra.IsSeparable E⟮x 0⟯ K :=
  (gsTowerCore_of_isGSTower hQ hcard h).isSeparable

/-- The unique infinite place `P_∞` of the level-`m` Garcia–Stichtenoth tower above `x 0 = ∞`. -/
noncomputable def inftyPlace (hQ : 1 < Q) (hcard : Fintype.card E = Q ^ 2)
    (h : IsGSTower E Q m x) : Place E K :=
  (gsTowerCore_of_isGSTower hQ hcard h).exists_infty.choose

theorem degree_inftyPlace (hQ : 1 < Q) (hcard : Fintype.card E = Q ^ 2)
    (h : IsGSTower E Q m x) : (h.inftyPlace hQ hcard).degree = 1 :=
  (gsTowerCore_of_isGSTower hQ hcard h).exists_infty.choose_spec.1

theorem ord_inftyPlace (hQ : 1 < Q) (hcard : Fintype.card E = Q ^ 2)
    (h : IsGSTower E Q m x) (i : Fin (m + 1)) :
    (h.inftyPlace hQ hcard).ord (x i) = -(Q ^ (m - i.val) : ℤ) :=
  (gsTowerCore_of_isGSTower hQ hcard h).exists_infty.choose_spec.2.1 i

theorem eq_inftyPlace_of_ord_zero_neg (hQ : 1 < Q) (hcard : Fintype.card E = Q ^ 2)
    (h : IsGSTower E Q m x) {P : Place E K} (hP : P.ord (x 0) < 0) :
    P = h.inftyPlace hQ hcard :=
  (gsTowerCore_of_isGSTower hQ hcard h).exists_infty.choose_spec.2.2 P hP

end IsGSTower

end StructureTheorems

end PaperLib.FieldTheory
