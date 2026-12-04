/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RingTheory.LocalRing.Semilocal.Basic
public import Mathlib.RingTheory.GradedAlgebra.Basic
public import Mathlib.RingTheory.Jacobson.Ring

import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal
import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
import Mathlib.RingTheory.Ideal.NatInt
import Mathlib.RingTheory.Nakayama
import TauCeti.RingTheory.Jacobson.Basic

/-!
# Jacobson Radical, Prime Avoidance, Semilocal CRT, and Residue-Field Finiteness

This module develops a textbook foundation around maximal ideals, the Jacobson radical, prime
avoidance, semilocal Chinese Remainder splittings, local-ring equivalences, and residue-field
finiteness for algebras over Jacobson rings, reusing `Mathlib`, `TauCeti`, and
`PaperLib.RingTheory.LocalRing.Semilocal.Basic` under standard Lean axioms.

## Main definitions

* `PaperLib.RingTheory.Maximal.bezoutInverseHom`: explicit ring homomorphism
  `(∀ i, R ⧸ f i) →+* R ⧸ ⨅ k, f k` built from Bézout orthogonal idempotent lifts for a finite
  family of pairwise coprime ideals.
* `PaperLib.RingTheory.Maximal.semilocalQuotientJacobsonFinsetEquiv`: explicit `Finset`-indexed
  Chinese Remainder isomorphism `(R ⧸ Ring.jacobson R) ≃+* ∀ M : s, R ⧸ (M : Ideal R)` when
  `s : Finset (Ideal R)` is the set of all maximal ideals of `R`.

## Main results

* **Jacobson radical and Nakayama's lemma**: left-ideal unit characterization of
  `Ring.jacobson R` (`le_jacobsonRadical_iff_forall_isUnit_one_sub`), surjection functoriality
  (`map_jacobsonRadical_le`, `map_jacobsonRadical_of_surjective`), reducedness of
  `R ⧸ Ring.jacobson R` (`nilradical_quotient_jacobsonRadical`), and finite generating set
  lifting (`nakayama_lift_finset_generators`).
* **Prime avoidance**: all-prime avoidance (`primeAvoidance_allPrime`), Davis–Kaplansky coset
  prime avoidance (`coset_primeAvoidance`, `exists_add_notMem_of_not_span_sup_le`),
  positive-degree `ℕ`-graded prime avoidance (`graded_primeAvoidance_of_isHomogeneous`,
  `graded_primeAvoidance`, `exists_homogeneous_pos_notMem_primeUnion`), and Noetherian McCoy
  annihilator theorems via associated primes
  (`mccoy_exists_ne_zero_smul_eq_zero_of_isNoetherianRing`,
  `mccoy_exists_ne_zero_mul_eq_zero_of_isNoetherianRing`).
* **Semilocal Chinese Remainder Theorem and Bézout idempotents**: Bézout idempotent lifts and
  complete orthogonal idempotents (`exists_bezout_idempotent_lifts`,
  `bezout_quotient_idempotents`, `bezout_chineseRemainder_symm_mk`, `bezoutInverseHom_mk`,
  `bezoutInverseHom_eq_symm`), and semilocal field-product splittings
  (`semilocalQuotientJacobsonFinsetEquiv_mk`, `semilocalQuotientJacobsonFinsetEquiv_symm_mk`,
  `jacobsonRadical_eq_prod_maximalIdeals`, `semilocal_exists_field_pi_ringEquiv`).
* **Local ring equivalences**: equality of a maximal ideal with `nonunits R`
  (`isLocalRing_iff_exists_isMaximal_eq_nonunits`) and the five-way `List.TFAE` chain
  characterizing `IsLocalRing R` (`isLocalRing_tfae`).
* **Zariski–Hilbert residue-field extension**: residue-field finiteness over the contracted
  maximal ideal for finitely generated algebras over Jacobson rings
  (`zariski_finite_quotient_of_isJacobsonRing`).

## References

* [M. F. Atiyah and I. G. Macdonald, *Introduction to Commutative Algebra*][atiyah-macdonald]
  (1969), Addison-Wesley Publishing Co, Ch. 1, Ch. 2, Ch. 5, MR242802.
* [H. Matsumura, *Commutative Ring Theory*][matsumura1987] (1987), Cambridge University Press,
  §§1-5, doi:10.1017/cbo9781139171762, ISBN 9781139171762.
* [D. Eisenbud, *Commutative Algebra with a View Toward Algebraic Geometry*][Eisenbud1995] (1995),
  Springer, Ch. 3 & Ch. 4, doi:10.1007/978-1-4612-5350-1, ISBN 978-0-387-94268-1.
* [T. Y. Lam, *Lectures on Modules and Rings*][lam_1999] (1999), Springer, Ch. 1 & Ch. 7,
  doi:10.1007/978-1-4612-0525-8.

## Tags

Jacobson radical, Nakayama's lemma, prime avoidance, coset avoidance, graded ring, McCoy's theorem,
semilocal ring, Chinese Remainder Theorem, local ring, Zariski's lemma
-/

namespace PaperLib.RingTheory.Maximal

public section

universe u v

/-! ### 1. Jacobson Radical Characterization and Nakayama's Lemma -/

/-- A left ideal `I` is contained in `Ring.jacobson R` if and only if `1 - x` is a unit for
every `x ∈ I`. -/
theorem le_jacobsonRadical_iff_forall_isUnit_one_sub {R : Type u} [Ring R] {I : Ideal R} :
    I ≤ Ring.jacobson R ↔ ∀ x ∈ I, IsUnit (1 - x) := by
  constructor
  · intro hI x hx
    simpa [sub_eq_add_neg] using
      (TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp (hI hx) (-1))
  · intro h x hx
    rw [TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left]
    intro y
    simpa [sub_neg_eq_add] using h ((-y) * x) (I.mul_mem_left (-y) hx)

/-- Forward inclusion of `Ring.jacobson` under a surjective ring homomorphism. -/
theorem map_jacobsonRadical_le {R : Type u} {S : Type v} [Ring R] [Ring S] (f : R →+* S)
    (hf : Function.Surjective f) :
    Ideal.map f (Ring.jacobson R) ≤ Ring.jacobson S := by
  have : RingHomSurjective f := ⟨hf⟩
  exact Ideal.map_le_iff_le_comap.mpr (Ring.le_comap_jacobson f)

/-- Surjections whose kernel lies in `Ring.jacobson R` preserve the Jacobson radical exactly. -/
theorem map_jacobsonRadical_of_surjective {R : Type u} {S : Type v} [Ring R] [Ring S]
    {f : R →+* S} (hf : Function.Surjective f) (hker : RingHom.ker f ≤ Ring.jacobson R) :
    Ideal.map f (Ring.jacobson R) = Ring.jacobson S := by
  have : RingHomSurjective f := ⟨hf⟩
  have hsub := Ring.map_jacobson_of_ker_le (f := f) hker
  refine le_antisymm (map_jacobsonRadical_le f hf) fun y hy ↦ ?_
  rw [← hsub] at hy
  obtain ⟨x, hx, rfl⟩ := hy
  exact Ideal.mem_map_of_mem f hx

/-- In a commutative ring `R`, the nilradical of `R ⧸ Ring.jacobson R` is zero because
`Ring.jacobson R` is a radical ideal. -/
theorem nilradical_quotient_jacobsonRadical (R : Type u) [CommRing R] :
    Ideal.radical (⊥ : Ideal (R ⧸ Ring.jacobson R)) = ⊥ := by
  have hrad : Ideal.radical (Ring.jacobson R) = Ring.jacobson R := by
    rw [← Ideal.jacobson_bot]
    exact (Ideal.isRadical_jacobson (⊥ : Ideal R)).radical
  ext x
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
  simp only [Ideal.mem_radical_iff, Ideal.mem_bot, ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
  constructor
  · rintro ⟨n, hn⟩
    rw [← hrad]
    exact Ideal.mem_radical_iff.mpr ⟨n, hn⟩
  · intro hx
    exact ⟨1, by simpa using hx⟩

/-- Finite generating family lifting modulo `I ≤ Ring.jacobson R` for a finitely generated
`R`-module `M`: every finite spanning set `s` of `M / (I • M)` lifts to a finite generating set `t`
of `M` of the same cardinality whose image under `(I • ⊤).mkQ` equals `s`. -/
theorem nakayama_lift_finset_generators {R : Type u} {M : Type v} [CommRing R]
    [AddCommGroup M] [Module R M] [Module.Finite R M] {I : Ideal R}
    (hI : I ≤ Ring.jacobson R) (s : Finset (M ⧸ (I • (⊤ : Submodule R M))))
    (hs : Submodule.span R (s : Set (M ⧸ (I • (⊤ : Submodule R M)))) = ⊤) :
    ∃ t : Finset M, t.card = s.card ∧
      (I • (⊤ : Submodule R M)).mkQ '' (t : Set M) =
        (s : Set (M ⧸ (I • (⊤ : Submodule R M)))) ∧
      Submodule.span R (t : Set M) = ⊤ := by
  classical
  have hs' : Submodule.span R (s : Set (M ⧸ (I • (⊤ : Submodule R M)))) =
      Submodule.map (I • (⊤ : Submodule R M)).mkQ (⊤ : Submodule R M) := by
    rw [hs]
    symm
    rw [Submodule.map_mkQ_eq_top]
    simp
  obtain ⟨u, hinj, himg, hspan⟩ :=
    Submodule.exists_injOn_mkQ_image_span_eq_of_span_eq_map_mkQ_of_le_jacobson
      (s : Set (M ⧸ (I • (⊤ : Submodule R M)))) Module.Finite.fg_top hI hs'
  have hu_im : ((I • (⊤ : Submodule R M)).mkQ '' u).Finite := by
    rw [himg]
    exact s.finite_toSet
  have hu_fin : u.Finite := hu_im.of_finite_image hinj
  refine ⟨hu_fin.toFinset, ?_, by rw [hu_fin.coe_toFinset, himg], ?_⟩
  · refine Finset.card_bij (fun a _ ↦ (I • (⊤ : Submodule R M)).mkQ a) ?_ ?_ ?_
    · intro a ha
      rw [← Finset.mem_coe, ← himg]
      exact Set.mem_image_of_mem _ (hu_fin.mem_toFinset.mp ha)
    · intro a ha b hb hab
      exact hinj (hu_fin.mem_toFinset.mp ha) (hu_fin.mem_toFinset.mp hb) hab
    · intro b hb
      have hb' : b ∈ (I • (⊤ : Submodule R M)).mkQ '' u := by simpa [himg] using hb
      obtain ⟨a, ha, rfl⟩ := hb'
      exact ⟨a, hu_fin.mem_toFinset.mpr ha, rfl⟩
  · simpa [hu_fin.coe_toFinset] using hspan

/-! ### 2. Prime Avoidance (All-Prime, Coset, Graded, and McCoy) -/

/-- Standard prime avoidance when every ideal in the finite family `s` is prime. -/
theorem primeAvoidance_allPrime {R : Type u} {ι : Type v} [CommRing R]
    {s : Finset ι} {f : ι → Ideal R} (hp : ∀ i ∈ s, (f i).IsPrime) {I : Ideal R}
    (hI : (I : Set R) ⊆ ⋃ i ∈ (s : Set ι), (f i : Set R)) :
    ∃ i ∈ s, I ≤ f i := by
  by_cases hs : s.Nonempty
  · obtain ⟨a, _⟩ := hs
    exact (Ideal.subset_union_prime a a (fun i hi _ _ ↦ hp i hi)).mp hI
  · rw [Finset.not_nonempty_iff_eq_empty] at hs
    subst hs
    exfalso
    simpa using hI I.zero_mem

private theorem exists_coset_avoiding_others {R : Type u} {ι : Type v} [CommRing R] [DecidableEq ι]
    {t : Finset ι} {P : ι → Ideal R} {x : R} {I : Ideal R}
    (htcov : (fun a ↦ x + a) '' (I : Set R) ⊆ ⋃ i ∈ (t : Set ι), (P i : Set R))
    (hmin : ∀ j ∈ t,
      ¬ (fun a ↦ x + a) '' (I : Set R) ⊆ ⋃ i ∈ (t.erase j : Set ι), (P i : Set R))
    {j : ι} (hj : j ∈ t) :
    ∃ a ∈ I, x + a ∈ P j ∧ ∀ i ∈ t, i ≠ j → x + a ∉ P i := by
  obtain ⟨_, ⟨a, haI, rfl⟩, hynot⟩ := Set.not_subset.mp (hmin j hj)
  have hmem := htcov ⟨a, haI, rfl⟩
  simp only [Set.mem_iUnion, SetLike.mem_coe, exists_prop] at hmem
  obtain ⟨k, hk, hxk⟩ := hmem
  have hkj : k = j := by
    by_contra hne
    exact hynot (Set.mem_biUnion (Finset.mem_erase.mpr ⟨hne, hk⟩) hxk)
  subst hkj
  exact ⟨a, haI, hxk, fun i hi hij hxi ↦
    hynot (Set.mem_biUnion (Finset.mem_erase.mpr ⟨hij, hi⟩) hxi)⟩

/-- Davis–Kaplansky coset prime avoidance (inclusion form): if a coset `x + I` is covered by
a finite union of prime ideals `P i` (`i ∈ s`), then `Ideal.span {x} ⊔ I ≤ P i` for some `i ∈ s`.
Proved directly by strong induction on `s.card`. -/
theorem coset_primeAvoidance {R : Type u} {ι : Type v} [CommRing R]
    {s : Finset ι} {P : ι → Ideal R} (hP : ∀ i ∈ s, (P i).IsPrime)
    (x : R) (I : Ideal R)
    (hcov : (fun a ↦ x + a) '' (I : Set R) ⊆ ⋃ i ∈ (s : Set ι), (P i : Set R)) :
    ∃ i ∈ s, Ideal.span {x} ⊔ I ≤ P i := by
  classical
  have aux : ∀ n : ℕ, ∀ (t : Finset ι), t.card = n →
      (∀ i ∈ t, (P i).IsPrime) →
      ((fun a ↦ x + a) '' (I : Set R) ⊆ ⋃ i ∈ (t : Set ι), (P i : Set R)) →
      ∃ i ∈ t, Ideal.span {x} ⊔ I ≤ P i := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro t hcard ht htcov
      -- Step 1: Reject the empty cover and peel off any redundant prime ideal.
      by_cases hempty : t = ∅
      · subst hempty
        exfalso
        exact Set.notMem_empty (x + 0) (by simpa using htcov ⟨0, I.zero_mem, rfl⟩)
      by_cases hred : ∃ j ∈ t,
          (fun a ↦ x + a) '' (I : Set R) ⊆ ⋃ i ∈ (t.erase j : Set ι), (P i : Set R)
      · obtain ⟨j, hj, hsub⟩ := hred
        have hlt : (t.erase j).card < n := by
          rw [← hcard]
          exact Finset.card_erase_lt_of_mem hj
        obtain ⟨i, hi, hle⟩ := ih _ hlt (t.erase j) rfl
          (fun k hk ↦ ht k (Finset.erase_subset _ _ hk)) hsub
        exact ⟨i, Finset.erase_subset _ _ hi, hle⟩
      -- Step 2: By minimality, each `P j` uniquely captures a coset point `x + a_j`.
      push Not at hred
      have hmin : ∀ j ∈ t, ∃ a ∈ I, x + a ∈ P j ∧ ∀ i ∈ t, i ≠ j → x + a ∉ P i :=
        fun j hj ↦ exists_coset_avoiding_others htcov hred hj
      obtain ⟨j₀, hj₀⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
      obtain ⟨a₀, ha₀I, hxa₀, ha₀not⟩ := hmin j₀ hj₀
      by_cases hIJ : I ≤ P j₀
      · refine ⟨j₀, hj₀, sup_le ((Ideal.span_singleton_le_iff_mem (P j₀)).mpr ?_) hIJ⟩
        rw [show x = (x + a₀) - a₀ by ring]
        exact (P j₀).sub_mem hxa₀ (hIJ ha₀I)
      -- Step 3: Perturb `x + a₀` by `b ∈ (I ⊓ ⋂_{i ≠ j₀} P i) \ P j₀` to escape all `P i`.
      have hinf_not : ¬ I ⊓ (t.erase j₀).inf P ≤ P j₀ := by
        intro hle
        have hP₀ := ht j₀ hj₀
        rw [hP₀.inf_le, hP₀.inf_le'] at hle
        rcases hle with hI_le | ⟨i, hi, hi_le⟩
        · exact hIJ hI_le
        · obtain ⟨hi_ne, hi_t⟩ := Finset.mem_erase.mp hi
          obtain ⟨aᵢ, _, hxaᵢ, haᵢnot⟩ := hmin i hi_t
          exact haᵢnot j₀ hj₀ hi_ne.symm (hi_le hxaᵢ)
      obtain ⟨b, hb, hb_not⟩ := IsConcreteLE.not_le_iff_exists.mp hinf_not
      obtain ⟨hbI, hberase⟩ := Submodule.mem_inf.mp hb
      have hmem_cov := htcov ⟨a₀ + b, I.add_mem ha₀I hbI, rfl⟩
      simp only [Set.mem_iUnion, SetLike.mem_coe, exists_prop] at hmem_cov
      obtain ⟨k, hk, hxk⟩ := hmem_cov
      exfalso
      have hsum : (x + a₀) + b ∈ P k := by rwa [show (x + a₀) + b = x + (a₀ + b) by ring]
      by_cases hkj : k = j₀
      · subst hkj
        exact hb_not (((P k).add_mem_iff_right hxa₀).mp hsum)
      · have hbk : b ∈ P k :=
          (Submodule.mem_finsetInf.mp hberase) k (Finset.mem_erase.mpr ⟨hkj, hk⟩)
        exact ha₀not k hk hkj (((P k).add_mem_iff_left hbk).mp hsum)
  exact aux s.card s rfl hP hcov

/-- Contrapositive form of coset prime avoidance: if no `P i` (`i ∈ s`) contains both `x` and `I`,
then some translate `x + a` (`a ∈ I`) avoids all `P i`. -/
theorem exists_add_notMem_of_not_span_sup_le {R : Type u} {ι : Type v} [CommRing R]
    {s : Finset ι} {P : ι → Ideal R} (hP : ∀ i ∈ s, (P i).IsPrime)
    (x : R) (I : Ideal R) (hnot : ∀ i ∈ s, ¬ Ideal.span {x} ⊔ I ≤ P i) :
    ∃ a ∈ I, ∀ i ∈ s, x + a ∉ P i := by
  by_contra hnone
  push Not at hnone
  have hcov : (fun a ↦ x + a) '' (I : Set R) ⊆ ⋃ i ∈ (s : Set ι), (P i : Set R) := by
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨i, hi, hxi⟩ := hnone a ha
    exact Set.mem_biUnion hi hxi
  obtain ⟨i, hi, hle⟩ := coset_primeAvoidance hP x I hcov
  exact hnot i hi hle

private theorem graded_le_of_pos_homogeneous_subset {R : Type u} [CommRing R]
    {𝒜 : ℕ → AddSubmonoid R} [GradedRing 𝒜] {I P : Ideal R}
    (hIhom : ∀ x ∈ I, ∀ d : ℕ, (DirectSum.decompose 𝒜 x d : R) ∈ I)
    (hIzero : ∀ x ∈ I, (DirectSum.decompose 𝒜 x 0 : R) = 0)
    (hsub : ∀ d : ℕ, 0 < d → ∀ x ∈ 𝒜 d, x ∈ I → x ∈ P) :
    I ≤ P := by
  classical
  intro y hy
  rw [← DirectSum.sum_support_decompose 𝒜 y]
  refine Ideal.sum_mem P fun d _ ↦ ?_
  by_cases hd : d = 0
  · subst hd
    rw [hIzero y hy]
    exact P.zero_mem
  · exact hsub d (Nat.pos_of_ne_zero hd) _ (SetLike.coe_mem _) (hIhom y hy d)

private theorem prod_mem_graded_const {R : Type u} {ι : Type v} [CommSemiring R]
    {𝒜 : ℕ → AddSubmonoid R} [GradedRing 𝒜] {s : Finset ι} {f : ι → R} {m : ℕ}
    (hf : ∀ i ∈ s, f i ∈ 𝒜 m) :
    (∏ i ∈ s, f i) ∈ 𝒜 (s.card * m) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using SetLike.one_mem_graded 𝒜
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, Nat.succ_mul, Nat.add_comm]
    exact SetLike.mul_mem_graded (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem exists_mem_of_prod_mem_prime {R : Type u} {ι : Type v} [CommSemiring R]
    {P : Ideal R} (hP : P.IsPrime) {s : Finset ι} {f : ι → R}
    (hprod : (∏ i ∈ s, f i) ∈ P) :
    ∃ i ∈ s, f i ∈ P := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exfalso
    rw [Finset.prod_empty] at hprod
    exact hP.one_notMem hprod
  | insert a s ha ih =>
    rw [Finset.prod_insert ha] at hprod
    rcases hP.mem_or_mem hprod with hfa | hrest
    · exact ⟨a, Finset.mem_insert_self a s, hfa⟩
    · obtain ⟨i, hi, hfi⟩ := ih hrest
      exact ⟨i, Finset.mem_insert_of_mem hi, hfi⟩

private theorem finset_prod_nat_pos {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    (hf : ∀ i ∈ s, 0 < f i) : 0 < ∏ i ∈ s, f i :=
  Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun i hi ↦ (hf i hi).ne')

private theorem exists_graded_avoiding_others {R : Type u} {ι : Type v} [CommRing R] [DecidableEq ι]
    {𝒜 : ℕ → AddSubmonoid R} {t : Finset ι} {P : ι → Ideal R} {I : Ideal R}
    (htcov : ∀ d : ℕ, 0 < d → ∀ x ∈ 𝒜 d, x ∈ I → ∃ i ∈ t, x ∈ P i)
    (hmin : ∀ j ∈ t,
      ∃ d : ℕ, 0 < d ∧ ∃ x ∈ 𝒜 d, x ∈ I ∧ ∀ i ∈ t.erase j, x ∉ P i)
    (j : ι) :
    ∃ (d : ℕ) (x : R),
      j ∈ t → 0 < d ∧ x ∈ 𝒜 d ∧ x ∈ I ∧ x ∈ P j ∧ ∀ i ∈ t, i ≠ j → x ∉ P i := by
  by_cases hj : j ∈ t
  · obtain ⟨d, hd, x, hxdeg, hxI, hnot⟩ := hmin j hj
    obtain ⟨k, hk, hxk⟩ := htcov d hd x hxdeg hxI
    have hkj : k = j := by
      by_contra hne
      exact hnot k (Finset.mem_erase.mpr ⟨hne, hk⟩) hxk
    subst hkj
    exact ⟨d, x, fun _ ↦ ⟨hd, hxdeg, hxI, hxk, fun i hi hij hxi ↦
      hnot i (Finset.mem_erase.mpr ⟨hij, hi⟩) hxi⟩⟩
  · exact ⟨1, 0, fun h ↦ (hj h).elim⟩

/-- Graded (homogeneous) prime avoidance for an `ℕ`-graded commutative ring: if `I` is a
homogeneous ideal with trivial degree-0 component and every positive-degree homogeneous element
of `I` lies in `⋃ i ∈ s, P i` (with each `P i` prime), then `I ≤ P i` for some `i ∈ s`. -/
theorem graded_primeAvoidance_of_isHomogeneous {R : Type u} {ι : Type v} [CommRing R]
    (𝒜 : ℕ → AddSubmonoid R) [GradedRing 𝒜] {s : Finset ι} {P : ι → Ideal R}
    (hP : ∀ i ∈ s, (P i).IsPrime) {I : Ideal R}
    (hIhom : ∀ x ∈ I, ∀ d : ℕ, (DirectSum.decompose 𝒜 x d : R) ∈ I)
    (hIzero : ∀ x ∈ I, (DirectSum.decompose 𝒜 x 0 : R) = 0)
    (hcov : ∀ d : ℕ, 0 < d → ∀ x ∈ 𝒜 d, x ∈ I → ∃ i ∈ s, x ∈ P i) :
    ∃ i ∈ s, I ≤ P i := by
  classical
  have aux : ∀ n : ℕ, ∀ (t : Finset ι), t.card = n →
      (∀ i ∈ t, (P i).IsPrime) →
      (∀ d : ℕ, 0 < d → ∀ x ∈ 𝒜 d, x ∈ I → ∃ i ∈ t, x ∈ P i) →
      ∃ i ∈ t, I ≤ P i := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro t hcard ht htcov
      -- Step 1: Rule out `t = ∅` and peel off any redundant prime `P j`.
      by_cases hempty : t = ∅
      · subst hempty
        exfalso
        obtain ⟨i, hi, _⟩ := htcov 1 Nat.one_pos 0 (𝒜 1).zero_mem I.zero_mem
        simp at hi
      by_cases hred : ∃ j ∈ t,
          ∀ d : ℕ, 0 < d → ∀ x ∈ 𝒜 d, x ∈ I → ∃ i ∈ t.erase j, x ∈ P i
      · obtain ⟨j, hj, hsub⟩ := hred
        have hlt : (t.erase j).card < n := by
          rw [← hcard]
          exact Finset.card_erase_lt_of_mem hj
        obtain ⟨i, hi, hle⟩ := ih _ hlt (t.erase j) rfl
          (fun k hk ↦ ht k (Finset.erase_subset _ _ hk)) hsub
        exact ⟨i, Finset.erase_subset _ _ hi, hle⟩
      -- Step 2: Handle the singleton case, or select minimal homogeneous elements `elem j`.
      push Not at hred
      obtain ⟨j₀, hj₀⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
      let u := t.erase j₀
      by_cases hu : u = ∅
      · refine ⟨j₀, hj₀, graded_le_of_pos_homogeneous_subset hIhom hIzero ?_⟩
        intro d hd x hxdeg hxI
        obtain ⟨k, hk, hxk⟩ := htcov d hd x hxdeg hxI
        have hkj : k = j₀ := by
          by_contra hne
          have hmem : k ∈ u := Finset.mem_erase.mpr ⟨hne, hk⟩
          rw [hu] at hmem
          simp at hmem
        rwa [← hkj]
      have hu_ne : u.Nonempty := Finset.nonempty_iff_ne_empty.mpr hu
      choose deg elem hminSpec using
        fun j ↦ exists_graded_avoiding_others htcov hred j
      -- Step 3: Form the equi-degree homogeneous combination `xPow + yProd ∈ I ∩ 𝒜 D`.
      let Q : ℕ := ∏ i ∈ u, deg i
      have hQ_pos : 0 < Q :=
        finset_prod_nat_pos u deg fun i hi ↦ (hminSpec i (Finset.erase_subset _ _ hi)).1
      let d₀ : ℕ := deg j₀
      have hd₀_pos : 0 < d₀ := (hminSpec j₀ hj₀).1
      let x₀ : R := elem j₀
      let xPow : R := x₀ ^ (u.card * Q)
      let fac : ι → R := fun i ↦ (elem i) ^ (d₀ * ∏ k ∈ u.erase i, deg k)
      let yProd : R := ∏ i ∈ u, fac i
      let D : ℕ := u.card * (d₀ * Q)
      have hD_pos : 0 < D := Nat.mul_pos hu_ne.card_pos (Nat.mul_pos hd₀_pos hQ_pos)
      have hdeg_xPow : xPow ∈ 𝒜 D := by
        have hmem := SetLike.pow_mem_graded (u.card * Q) (hminSpec j₀ hj₀).2.1
        have hdeg_eq : (u.card * Q) • d₀ = D := by
          change (u.card * Q) * d₀ = u.card * (d₀ * Q)
          ring
        rwa [hdeg_eq] at hmem
      have hdeg_yProd : yProd ∈ 𝒜 D := by
        refine prod_mem_graded_const (s := u) (f := fac) (m := d₀ * Q) fun i hi ↦ ?_
        have hmem := SetLike.pow_mem_graded (d₀ * ∏ k ∈ u.erase i, deg k)
          (hminSpec i (Finset.erase_subset _ _ hi)).2.1
        have hmul : (d₀ * ∏ k ∈ u.erase i, deg k) • deg i = d₀ * Q := by
          change (d₀ * ∏ k ∈ u.erase i, deg k) * deg i = d₀ * Q
          rw [mul_assoc, mul_comm (∏ k ∈ u.erase i, deg k) (deg i)]
          congr 1
          exact Finset.mul_prod_erase u deg hi
        rwa [hmul] at hmem
      have hfac_exp_pos : ∀ i ∈ u, 0 < d₀ * ∏ m ∈ u.erase i, deg m := fun i _ ↦
        Nat.mul_pos hd₀_pos (finset_prod_nat_pos (u.erase i) deg fun m hm ↦
          (hminSpec m (Finset.erase_subset _ _ (Finset.erase_subset _ _ hm))).1)
      have hxPow_mem : xPow ∈ I :=
        Ideal.pow_mem_of_mem I (hminSpec j₀ hj₀).2.2.1 _ (Nat.mul_pos hu_ne.card_pos hQ_pos)
      have hyProd_mem : yProd ∈ I := by
        obtain ⟨i₁, hi₁⟩ := hu_ne
        have hfac : fac i₁ ∈ I := Ideal.pow_mem_of_mem I
          (hminSpec i₁ (Finset.erase_subset _ _ hi₁)).2.2.1 _ (hfac_exp_pos i₁ hi₁)
        dsimp only [yProd]
        rw [← Finset.mul_prod_erase u fac hi₁]
        exact I.mul_mem_right _ hfac
      -- Step 4: Any prime `P k` containing `xPow + yProd` contradicts unique avoidance.
      obtain ⟨k, hk, hzk⟩ :=
        htcov D hD_pos (xPow + yProd) (AddSubmonoid.add_mem (𝒜 D) hdeg_xPow hdeg_yProd)
          (I.add_mem hxPow_mem hyProd_mem)
      exfalso
      by_cases hkj : k = j₀
      · subst hkj
        have hxPow_P : xPow ∈ P k :=
          Ideal.pow_mem_of_mem (P k) (hminSpec k hk).2.2.2.1 _
            (Nat.mul_pos hu_ne.card_pos hQ_pos)
        have hyProd_P : yProd ∈ P k := ((P k).add_mem_iff_right hxPow_P).mp hzk
        obtain ⟨i, hi, hfi⟩ := exists_mem_of_prod_mem_prime (ht k hk) hyProd_P
        have hei : elem i ∈ P k :=
          (ht k hk).mem_of_pow_mem (d₀ * ∏ m ∈ u.erase i, deg m) hfi
        exact (hminSpec i (Finset.erase_subset _ _ hi)).2.2.2.2 k hk
          (Finset.mem_erase.mp hi).1.symm hei
      · have hku : k ∈ u := Finset.mem_erase.mpr ⟨hkj, hk⟩
        have hfac_P : fac k ∈ P k :=
          Ideal.pow_mem_of_mem (P k) (hminSpec k hk).2.2.2.1 _ (hfac_exp_pos k hku)
        have hyProd_P : yProd ∈ P k := by
          dsimp only [yProd]
          rw [← Finset.mul_prod_erase u fac hku]
          exact (P k).mul_mem_right _ hfac_P
        have hxPow_P : xPow ∈ P k := ((P k).add_mem_iff_left hyProd_P).mp hzk
        have hx₀_P : x₀ ∈ P k := (ht k hk).mem_of_pow_mem (u.card * Q) hxPow_P
        exact (hminSpec j₀ hj₀).2.2.2.2 k hk hkj hx₀_P
  exact aux s.card s rfl hP hcov

/-- Graded prime avoidance for an ideal generated by homogeneous elements of strictly positive
degree: if every positive-degree homogeneous element of `I` lies in `⋃ i ∈ s, P i` (with each
`P i` prime), then `I ≤ P i` for some `i ∈ s`. -/
theorem graded_primeAvoidance {R : Type u} {ι : Type v} [CommRing R]
    (𝒜 : ℕ → AddSubmonoid R) [GradedRing 𝒜] {s : Finset ι} {P : ι → Ideal R}
    (hP : ∀ i ∈ s, (P i).IsPrime) {I : Ideal R}
    (hgen : ∃ S : Set R, (∀ x ∈ S, ∃ d : ℕ, 0 < d ∧ x ∈ 𝒜 d) ∧ I = Ideal.span S)
    (hcov : ∀ d : ℕ, 0 < d → ∀ x ∈ 𝒜 d, x ∈ I → ∃ i ∈ s, x ∈ P i) :
    ∃ i ∈ s, I ≤ P i := by
  obtain ⟨S, hSpos, rfl⟩ := hgen
  have hIhom : (Ideal.span S).IsHomogeneous 𝒜 :=
    Ideal.homogeneous_span 𝒜 S fun x hx ↦ let ⟨d, _, hd⟩ := hSpos x hx; ⟨d, hd⟩
  have hIrr : Ideal.span S ≤ (HomogeneousIdeal.irrelevant 𝒜).toIdeal := by
    rw [Ideal.span_le]
    intro x hx
    obtain ⟨d, hdpos, hxd⟩ := hSpos x hx
    exact HomogeneousIdeal.mem_irrelevant_of_mem 𝒜 hdpos hxd
  exact graded_primeAvoidance_of_isHomogeneous 𝒜 hP (fun x hx d ↦ hIhom d hx)
    (fun x hx ↦ (HomogeneousIdeal.mem_irrelevant_iff 𝒜 x).mp (hIrr hx)) hcov

/-- Contrapositive form of graded prime avoidance: if no `P i` (`i ∈ s`) contains `I`, then
some positive-degree homogeneous element of `I` lies outside `⋃ i ∈ s, P i`. -/
theorem exists_homogeneous_pos_notMem_primeUnion {R : Type u} {ι : Type v} [CommRing R]
    (𝒜 : ℕ → AddSubmonoid R) [GradedRing 𝒜] {s : Finset ι} {P : ι → Ideal R}
    (hP : ∀ i ∈ s, (P i).IsPrime) {I : Ideal R}
    (hgen : ∃ S : Set R, (∀ x ∈ S, ∃ d : ℕ, 0 < d ∧ x ∈ 𝒜 d) ∧ I = Ideal.span S)
    (hnot : ∀ i ∈ s, ¬ I ≤ P i) :
    ∃ (d : ℕ) (x : R), 0 < d ∧ x ∈ 𝒜 d ∧ x ∈ I ∧ ∀ i ∈ s, x ∉ P i := by
  by_contra hnone
  push Not at hnone
  obtain ⟨i, hi, hle⟩ :=
    graded_primeAvoidance 𝒜 hP hgen fun d hd x hxdeg hxI ↦ hnone d x hd hxdeg hxI
  exact hnot i hi hle

/-- McCoy's theorem (Noetherian module form via prime avoidance on associated primes): if every
element of an ideal `I` in a Noetherian ring `R` annihilates a nonzero element of a finitely
generated `R`-module `M`, then a single nonzero element of `M` annihilates all of `I`. -/
theorem mccoy_exists_ne_zero_smul_eq_zero_of_isNoetherianRing {R : Type u} {M : Type v}
    [CommRing R] [IsNoetherianRing R] [AddCommGroup M] [Module R M] [Module.Finite R M]
    (I : Ideal R) (hzd : ∀ a ∈ I, ∃ m : M, m ≠ 0 ∧ a • m = 0) :
    ∃ m : M, m ≠ 0 ∧ ∀ a ∈ I, a • m = 0 := by
  have hcov : (I : Set R) ⊆ ⋃ p ∈ associatedPrimes R M, (p : Set R) := by
    rw [biUnion_associatedPrimes_eq_zero_divisors]
    exact hzd
  have hfin : (associatedPrimes R M).Finite := associatedPrimes.finite R M
  have hp : ∀ p ∈ associatedPrimes R M, p ≠ (⊥ : Ideal R) → p ≠ (⊥ : Ideal R) → p.IsPrime :=
    fun _ hp _ _ ↦ hp.isPrime
  obtain ⟨P, hPmem, hIP⟩ :=
    (Ideal.subset_union_prime_finite hfin (⊥ : Ideal R) (⊥ : Ideal R) hp).mp hcov
  rw [AssociatedPrimes.mem_iff, isAssociatedPrime_iff] at hPmem
  obtain ⟨hPprime, m, rfl⟩ := hPmem
  refine ⟨m, ?_, fun a ha ↦ by simpa [Submodule.mem_colon_singleton] using hIP ha⟩
  intro hm
  apply hPprime.ne_top
  subst hm
  ext r
  simp [Submodule.mem_colon_singleton]

/-- McCoy's theorem (Noetherian ring form via prime avoidance): if every element of an ideal `I`
in a commutative Noetherian ring `R` is a zero-divisor, then `I` is annihilated by a single
nonzero element of `R`. -/
theorem mccoy_exists_ne_zero_mul_eq_zero_of_isNoetherianRing {R : Type u} [CommRing R]
    [IsNoetherianRing R] (I : Ideal R) (hzd : ∀ a ∈ I, ∃ c : R, c ≠ 0 ∧ a * c = 0) :
    ∃ c : R, c ≠ 0 ∧ ∀ a ∈ I, a * c = 0 :=
  mccoy_exists_ne_zero_smul_eq_zero_of_isNoetherianRing I (M := R) hzd

/-! ### 3. Explicit Bézout Orthogonal Idempotents & Semilocal CRT mod Jacobson -/

/-- Existence of Bézout idempotent lifts for a finite family of pairwise coprime ideals. -/
theorem exists_bezout_idempotent_lifts {R : Type u} {ι : Type v} [CommRing R] [Finite ι]
    (f : ι → Ideal R) (hf : Pairwise (Function.onFun IsCoprime f)) :
    ∃ e : ι → R, (∀ i, 1 - e i ∈ f i) ∧ (∀ i j, i ≠ j → e i ∈ f j) := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  have key : ∀ i : ι, ∃ eᵢ : R, 1 - eᵢ ∈ f i ∧ ∀ j, i ≠ j → eᵢ ∈ f j := by
    intro i
    have hcop : ∀ j ∈ Finset.univ.erase i, IsCoprime (f i) (f j) := fun j hj ↦
      hf (Finset.mem_erase.mp hj).1.symm
    obtain ⟨u, hu, eᵢ, heᵢ, hue⟩ := Ideal.isCoprime_iff_exists.mp (Ideal.isCoprime_biInf hcop)
    refine ⟨eᵢ, ?_, fun j hij ↦ ?_⟩
    · rw [← eq_sub_of_add_eq hue]
      exact hu
    · exact (Ideal.mem_iInf.mp ((Ideal.mem_iInf.mp heᵢ) j))
        (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)
  choose e he1 he2 using key
  exact ⟨e, he1, he2⟩

/-- Images of Bézout idempotent lifts modulo `⨅ k, f k` form a complete orthogonal family
of idempotents summing to `1`. -/
theorem bezout_quotient_idempotents {R : Type u} {ι : Type v} [CommRing R] [Fintype ι]
    (f : ι → Ideal R) (e : ι → R)
    (he1 : ∀ i, 1 - e i ∈ f i) (he2 : ∀ i j, i ≠ j → e i ∈ f j) :
    let ε : ι → R ⧸ ⨅ k, f k := fun i ↦ Ideal.Quotient.mk (⨅ k, f k) (e i)
    (∀ i, IsIdempotentElem (ε i)) ∧
    (∀ i j, i ≠ j → ε i * ε j = 0) ∧
    (∑ i : ι, ε i = 1) := by
  classical
  intro ε
  refine ⟨?_, ?_, ?_⟩
  · intro i
    rw [IsIdempotentElem]
    change Ideal.Quotient.mk (⨅ k, f k) (e i) * Ideal.Quotient.mk (⨅ k, f k) (e i) =
      Ideal.Quotient.mk (⨅ k, f k) (e i)
    rw [← map_mul, Ideal.Quotient.eq, Ideal.mem_iInf]
    intro k
    by_cases hki : k = i
    · subst hki
      rw [show e k * e k - e k = -(e k * (1 - e k)) by ring]
      exact (f k).neg_mem ((f k).mul_mem_left (e k) (he1 k))
    · rw [show e i * e i - e i = e i * (e i - 1) by ring]
      exact (f k).mul_mem_right _ (he2 i k (Ne.symm hki))
  · intro i j hij
    change Ideal.Quotient.mk (⨅ k, f k) (e i) * Ideal.Quotient.mk (⨅ k, f k) (e j) = 0
    rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_iInf]
    intro k
    by_cases hki : k = i
    · subst hki
      exact (f k).mul_mem_left (e k) (he2 j k hij.symm)
    · exact (f k).mul_mem_right (e j) (he2 i k (Ne.symm hki))
  · change (∑ i : ι, Ideal.Quotient.mk (⨅ k, f k) (e i)) = Ideal.Quotient.mk (⨅ k, f k) 1
    rw [← map_sum, Ideal.Quotient.eq, Ideal.mem_iInf]
    intro k
    rw [show (∑ i : ι, e i) - 1 = (∑ i ∈ Finset.univ.erase k, e i) - (1 - e k) by
      rw [← Finset.add_sum_erase Finset.univ e (Finset.mem_univ k)]
      ring]
    exact (f k).sub_mem (Ideal.sum_mem _ fun i hi ↦ he2 i k (Finset.mem_erase.mp hi).1) (he1 k)

/-- Explicit inverse formula for `Ideal.quotientInfRingEquivPiQuotient` in terms of Bézout
orthogonal idempotent lifts. -/
theorem bezout_chineseRemainder_symm_mk {R : Type u} {ι : Type v} [CommRing R] [Fintype ι]
    (f : ι → Ideal R) (hf : Pairwise (Function.onFun IsCoprime f))
    (e : ι → R) (he1 : ∀ i, 1 - e i ∈ f i) (he2 : ∀ i j, i ≠ j → e i ∈ f j)
    (r : ι → R) :
    (Ideal.quotientInfRingEquivPiQuotient f hf).symm (fun i ↦ Ideal.Quotient.mk (f i) (r i)) =
      Ideal.Quotient.mk (⨅ k, f k) (∑ i : ι, r i * e i) := by
  classical
  apply (Ideal.quotientInfRingEquivPiQuotient f hf).injective
  rw [RingEquiv.apply_symm_apply]
  ext k
  rw [Ideal.quotientInfRingEquivPiQuotient_mk_apply, map_sum, Finset.sum_eq_single k]
  · rw [map_mul]
    have hek : Ideal.Quotient.mk (f k) (e k) = 1 := by
      rw [← map_one (Ideal.Quotient.mk (f k)), eq_comm, Ideal.Quotient.eq]
      exact he1 k
    rw [hek, mul_one]
  · intro i _ hik
    rw [map_mul, Ideal.Quotient.eq_zero_iff_mem.mpr (he2 i k hik), mul_zero]
  · intro hk
    exact (hk (Finset.mem_univ k)).elim

private noncomputable def bezoutCoordAddHom {R : Type u} {ι : Type v} [CommRing R]
    (f : ι → Ideal R) (e : ι → R) (he2 : ∀ i j, i ≠ j → e i ∈ f j) (i : ι) :
    (R ⧸ f i) →+ (R ⧸ ⨅ k, f k) :=
  QuotientAddGroup.lift (f i).toAddSubgroup
    ((Ideal.Quotient.mk (⨅ k, f k)).toAddMonoidHom.comp (AddMonoidHom.mulRight (e i)))
    (by
      intro r hr
      change Ideal.Quotient.mk (⨅ k, f k) (r * e i) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_iInf]
      intro k
      by_cases hki : k = i
      · subst hki
        exact (f k).mul_mem_right _ hr
      · exact (f k).mul_mem_left _ (he2 i k (Ne.symm hki)))

/-- Explicit ring homomorphism `(∀ i, R ⧸ f i) →+* R ⧸ ⨅ k, f k` constructed directly from
Bézout orthogonal idempotent lifts `e`. -/
noncomputable def bezoutInverseHom {R : Type u} {ι : Type v} [CommRing R] [Fintype ι]
    (f : ι → Ideal R) (e : ι → R)
    (he1 : ∀ i, 1 - e i ∈ f i) (he2 : ∀ i j, i ≠ j → e i ∈ f j) :
    (∀ i, R ⧸ f i) →+* R ⧸ ⨅ k, f k where
  toFun x := ∑ i : ι, bezoutCoordAddHom f e he2 i (x i)
  map_zero' := by simp
  map_add' x y := by simp [Finset.sum_add_distrib]
  map_one' := by
    have hsum := (bezout_quotient_idempotents f e he1 he2).2.2
    change (∑ i : ι, Ideal.Quotient.mk (⨅ k, f k) (1 * e i)) = 1
    simpa [one_mul] using hsum
  map_mul' x y := by
    classical
    choose a ha using fun i ↦ Ideal.Quotient.mk_surjective (x i)
    choose b hb using fun i ↦ Ideal.Quotient.mk_surjective (y i)
    have hx : x = fun i ↦ Ideal.Quotient.mk (f i) (a i) := funext fun i ↦ (ha i).symm
    have hy : y = fun i ↦ Ideal.Quotient.mk (f i) (b i) := funext fun i ↦ (hb i).symm
    subst hx
    subst hy
    have hbez := bezout_quotient_idempotents f e he1 he2
    change (∑ i : ι, Ideal.Quotient.mk (⨅ k, f k) (a i * b i * e i)) =
      (∑ i : ι, Ideal.Quotient.mk (⨅ k, f k) (a i * e i)) *
        ∑ j : ι, Ideal.Quotient.mk (⨅ k, f k) (b j * e j)
    rw [Finset.sum_mul_sum]
    have hcross : ∀ i j : ι,
        Ideal.Quotient.mk (⨅ k, f k) (a i * e i) * Ideal.Quotient.mk (⨅ k, f k) (b j * e j) =
        if i = j then Ideal.Quotient.mk (⨅ k, f k) (a i * b i * e i) else 0 := by
      intro i j
      split_ifs with hij
      · subst hij
        have hid := hbez.1 i
        rw [IsIdempotentElem] at hid
        calc
          Ideal.Quotient.mk (⨅ k, f k) (a i * e i) * Ideal.Quotient.mk (⨅ k, f k) (b i * e i)
              = Ideal.Quotient.mk (⨅ k, f k) (a i * b i) *
                (Ideal.Quotient.mk (⨅ k, f k) (e i) * Ideal.Quotient.mk (⨅ k, f k) (e i)) := by
                  simp only [← map_mul]
                  congr 1
                  ring
          _ = Ideal.Quotient.mk (⨅ k, f k) (a i * b i) * Ideal.Quotient.mk (⨅ k, f k) (e i) := by
                  rw [hid]
          _ = Ideal.Quotient.mk (⨅ k, f k) (a i * b i * e i) := by simp [← map_mul]
      · have horth := hbez.2.1 i j hij
        calc
          Ideal.Quotient.mk (⨅ k, f k) (a i * e i) * Ideal.Quotient.mk (⨅ k, f k) (b j * e j)
              = Ideal.Quotient.mk (⨅ k, f k) (a i * b j) *
                (Ideal.Quotient.mk (⨅ k, f k) (e i) * Ideal.Quotient.mk (⨅ k, f k) (e j)) := by
                  simp only [← map_mul]
                  congr 1
                  ring
          _ = 0 := by rw [horth, mul_zero]
    simp_rw [hcross]
    simp

/-- Evaluation of `PaperLib.RingTheory.Maximal.bezoutInverseHom` on residue classes. -/
@[simp]
theorem bezoutInverseHom_mk {R : Type u} {ι : Type v} [CommRing R] [Fintype ι]
    (f : ι → Ideal R) (e : ι → R)
    (he1 : ∀ i, 1 - e i ∈ f i) (he2 : ∀ i j, i ≠ j → e i ∈ f j) (r : ι → R) :
    bezoutInverseHom f e he1 he2 (fun i ↦ Ideal.Quotient.mk (f i) (r i)) =
      Ideal.Quotient.mk (⨅ k, f k) (∑ i : ι, r i * e i) := by
  change (∑ i : ι, Ideal.Quotient.mk (⨅ k, f k) (r i * e i)) =
    Ideal.Quotient.mk (⨅ k, f k) (∑ i : ι, r i * e i)
  rw [← map_sum]

/-- The explicit Bézout homomorphism `bezoutInverseHom` coincides with the inverse of
`Ideal.quotientInfRingEquivPiQuotient`. -/
theorem bezoutInverseHom_eq_symm {R : Type u} {ι : Type v} [CommRing R] [Fintype ι]
    (f : ι → Ideal R) (hf : Pairwise (Function.onFun IsCoprime f))
    (e : ι → R) (he1 : ∀ i, 1 - e i ∈ f i) (he2 : ∀ i j, i ≠ j → e i ∈ f j) :
    bezoutInverseHom f e he1 he2 =
      (Ideal.quotientInfRingEquivPiQuotient f hf).symm.toRingHom := by
  ext x
  choose r hr using fun i ↦ Ideal.Quotient.mk_surjective (x i)
  have hx : x = fun i ↦ Ideal.Quotient.mk (f i) (r i) := funext fun i ↦ (hr i).symm
  subst hx
  rw [bezoutInverseHom_mk]
  exact (bezout_chineseRemainder_symm_mk f hf e he1 he2 r).symm

private theorem jacobson_eq_iInf_finset {R : Type u} [CommRing R]
    (s : Finset (Ideal R)) (hs_max : ∀ M ∈ s, M.IsMaximal)
    (hs_all : ∀ M : Ideal R, M.IsMaximal → M ∈ s) :
    Ring.jacobson R = ⨅ M : s, (M : Ideal R) := by
  rw [Ring.jacobson_eq_sInf_isMaximal]
  apply le_antisymm (le_iInf fun M ↦ sInf_le (hs_max M.1 M.2))
  exact le_sInf fun M hM ↦ iInf_le (fun N : s ↦ (N : Ideal R)) ⟨M, hs_all M hM⟩

private theorem pairwise_isCoprime_finset {R : Type u} [CommRing R]
    (s : Finset (Ideal R)) (hs_max : ∀ M ∈ s, M.IsMaximal) :
    Pairwise (Function.onFun IsCoprime fun M : s ↦ (M : Ideal R)) :=
  fun M₁ M₂ hne ↦ Ideal.isCoprime_iff_sup_eq.mpr
    ((hs_max M₁.1 M₁.2).coprime_of_ne (hs_max M₂.1 M₂.2) (fun h ↦ hne (Subtype.ext h)))

/-- Explicit `Finset`-indexed Chinese Remainder isomorphism for a semilocal commutative ring:
given the finite set `s : Finset (Ideal R)` of all maximal ideals of `R`, `R ⧸ Ring.jacobson R`
splits as the finite product of residue fields `∀ M : s, R ⧸ (M : Ideal R)`. -/
noncomputable def semilocalQuotientJacobsonFinsetEquiv {R : Type u} [CommRing R]
    (s : Finset (Ideal R)) (hs_max : ∀ M ∈ s, M.IsMaximal)
    (hs_all : ∀ M : Ideal R, M.IsMaximal → M ∈ s) :
    (R ⧸ Ring.jacobson R) ≃+* ∀ M : s, R ⧸ (M : Ideal R) :=
  (Ideal.quotEquivOfEq (jacobson_eq_iInf_finset s hs_max hs_all)).trans
    (Ideal.quotientInfRingEquivPiQuotient (fun M : s ↦ (M : Ideal R))
      (pairwise_isCoprime_finset s hs_max))

/-- Coordinatewise evaluation of `PaperLib.RingTheory.Maximal.semilocalQuotientJacobsonFinsetEquiv`
on residue classes modulo `Ring.jacobson R`. -/
@[simp]
theorem semilocalQuotientJacobsonFinsetEquiv_mk {R : Type u} [CommRing R]
    (s : Finset (Ideal R)) (hs_max : ∀ M ∈ s, M.IsMaximal)
    (hs_all : ∀ M : Ideal R, M.IsMaximal → M ∈ s) (r : R) (M : s) :
    semilocalQuotientJacobsonFinsetEquiv s hs_max hs_all
        (Ideal.Quotient.mk (Ring.jacobson R) r) M =
      Ideal.Quotient.mk (M : Ideal R) r := by
  simp [semilocalQuotientJacobsonFinsetEquiv]

/-- Explicit inverse formula for `PaperLib.RingTheory.Maximal.semilocalQuotientJacobsonFinsetEquiv`
in terms of Bézout orthogonal idempotent lifts. -/
theorem semilocalQuotientJacobsonFinsetEquiv_symm_mk {R : Type u} [CommRing R]
    (s : Finset (Ideal R)) (hs_max : ∀ M ∈ s, M.IsMaximal)
    (hs_all : ∀ M : Ideal R, M.IsMaximal → M ∈ s)
    (e : s → R) (he1 : ∀ M : s, 1 - e M ∈ (M : Ideal R))
    (he2 : ∀ M₁ M₂ : s, M₁ ≠ M₂ → e M₁ ∈ (M₂ : Ideal R)) (r : s → R) :
    (semilocalQuotientJacobsonFinsetEquiv s hs_max hs_all).symm
        (fun M : s ↦ Ideal.Quotient.mk (M : Ideal R) (r M)) =
      Ideal.Quotient.mk (Ring.jacobson R) (∑ M : s, r M * e M) := by
  classical
  apply (semilocalQuotientJacobsonFinsetEquiv s hs_max hs_all).injective
  rw [RingEquiv.apply_symm_apply]
  ext M
  rw [semilocalQuotientJacobsonFinsetEquiv_mk, map_sum, Finset.sum_eq_single M]
  · rw [map_mul]
    have heM : Ideal.Quotient.mk (M : Ideal R) (e M) = 1 := by
      rw [← map_one (Ideal.Quotient.mk (M : Ideal R)), eq_comm, Ideal.Quotient.eq]
      exact he1 M
    rw [heM, mul_one]
  · intro N _ hNM
    rw [map_mul, Ideal.Quotient.eq_zero_iff_mem.mpr (he2 N M hNM), mul_zero]
  · intro hM
    exact (hM (Finset.mem_univ M)).elim

/-- In a semilocal ring whose maximal ideals form `s : Finset (Ideal R)`, the Jacobson radical
equals the finite product `∏ M ∈ s, M`. -/
theorem jacobsonRadical_eq_prod_maximalIdeals {R : Type u} [CommRing R]
    (s : Finset (Ideal R)) (hs_max : ∀ M ∈ s, M.IsMaximal)
    (hs_all : ∀ M : Ideal R, M.IsMaximal → M ∈ s) :
    Ring.jacobson R = ∏ M ∈ s, M := by
  rw [jacobson_eq_iInf_finset s hs_max hs_all]
  have hp : (s : Set (Ideal R)).Pairwise (Function.onFun IsCoprime id) :=
    fun M₁ hM₁ M₂ hM₂ hne ↦
      Ideal.isCoprime_iff_sup_eq.mpr ((hs_max M₁ hM₁).coprime_of_ne (hs_max M₂ hM₂) hne)
  simpa [iInf_subtype'] using (Ideal.prod_eq_iInf_of_pairwise_isCoprime hp).symm

/-- Any semilocal commutative ring has `R ⧸ Ring.jacobson R` isomorphic to a finite product of
fields (and has zero Jacobson radical). -/
theorem semilocal_exists_field_pi_ringEquiv {R : Type u} [CommRing R] [IsSemilocalRing R] :
    ∃ (n : ℕ) (K : Fin n → Type u) (_ : ∀ i, Field (K i)),
      Nonempty ((R ⧸ Ring.jacobson R) ≃+* ∀ i, K i) ∧
        Ring.jacobson (R ⧸ Ring.jacobson R) = ⊥ := by
  classical
  have : Finite (MaximalSpectrum R) := CommRing.finite_maximalSpectrum_of_isSemilocalRing R
  let : Fintype (MaximalSpectrum R) := Fintype.ofFinite (MaximalSpectrum R)
  let n : ℕ := Fintype.card (MaximalSpectrum R)
  let eFin : Fin n ≃ MaximalSpectrum R := (Fintype.equivFin (MaximalSpectrum R)).symm
  refine ⟨n, fun i ↦ R ⧸ (eFin i).asIdeal,
    fun i ↦ let := (eFin i).isMaximal; Ideal.Quotient.field (eFin i).asIdeal,
    ⟨(CommRing.quotientJacobsonEquivPiQuotient R).trans
      (RingEquiv.piCongrLeft' (fun m : MaximalSpectrum R ↦ R ⧸ m.asIdeal) eFin.symm)⟩,
    Ring.jacobson_quotient_jacobson R⟩

/-! ### 4. Local Ring Characterizations via Non-Units -/

/-- A nontrivial commutative ring `R` is local if and only if some maximal ideal of `R` coincides
with `nonunits R`. -/
theorem isLocalRing_iff_exists_isMaximal_eq_nonunits {R : Type u} [CommRing R] [Nontrivial R] :
    IsLocalRing R ↔ ∃ M : Ideal R, M.IsMaximal ∧ (M : Set R) = nonunits R := by
  constructor
  · intro _
    exact ⟨IsLocalRing.maximalIdeal R, IsLocalRing.maximalIdeal.isMaximal (R := R),
      Set.ext IsLocalRing.mem_maximalIdeal⟩
  · rintro ⟨M, _, hM⟩
    refine IsLocalRing.of_nonunits_add fun a b ha hb ↦ ?_
    rw [← hM] at ha hb ⊢
    exact M.add_mem ha hb

/-- Five-way equivalence chain characterizing `IsLocalRing R` for a nontrivial commutative
ring `R`. -/
theorem isLocalRing_tfae (R : Type u) [CommRing R] [Nontrivial R] :
    List.TFAE
      [IsLocalRing R,
       ∀ a b : R, a ∈ nonunits R → b ∈ nonunits R → a + b ∈ nonunits R,
       ∃! M : Ideal R, M.IsMaximal,
       ∀ a : R, IsUnit a ∨ IsUnit (1 - a),
       ∃ M : Ideal R, M.IsMaximal ∧ (M : Set R) = nonunits R] := by
  tfae_have 1 ↔ 2 :=
    ⟨fun _ _ _ ha hb ↦ IsLocalRing.nonunits_add ha hb, IsLocalRing.of_nonunits_add⟩
  tfae_have 1 ↔ 3 :=
    ⟨fun _ ↦ IsLocalRing.maximal_ideal_unique R, IsLocalRing.of_unique_max_ideal⟩
  tfae_have 1 ↔ 4 :=
    ⟨fun _ ↦ IsLocalRing.isUnit_or_isUnit_one_sub_self,
     IsLocalRing.of_isUnit_or_isUnit_one_sub_self⟩
  tfae_have 1 ↔ 5 := isLocalRing_iff_exists_isMaximal_eq_nonunits
  tfae_finish

/-! ### 5. Zariski–Hilbert Residue-Field Extension -/

/-- General Zariski lemma (finite residue-field extension): if `R` is a Jacobson ring and `S`
is a finitely generated `R`-algebra, then for any maximal ideal `M` of `S`, the residue field
`S ⧸ M` is finite over `R ⧸ M.comap (algebraMap R S)`. -/
theorem zariski_finite_quotient_of_isJacobsonRing {R : Type u} {S : Type v} [CommRing R]
    [CommRing S] [Algebra R S] [IsJacobsonRing R] [Algebra.FiniteType R S] (M : Ideal S)
    [M.IsMaximal] :
    Module.Finite (R ⧸ M.comap (algebraMap R S)) (S ⧸ M) := by
  let : Field (S ⧸ M) := Ideal.Quotient.field M
  have : Module.Finite R (S ⧸ M) := finite_of_finite_type_of_isJacobsonRing R (S ⧸ M)
  exact Module.Finite.of_restrictScalars_finite R (R ⧸ M.comap (algebraMap R S)) (S ⧸ M)

/-! ### 6. Concrete Non-Vacuity Examples -/

private theorem isMaximal_span_two_zmod_six :
    (Ideal.span ({(2 : ZMod 6)} : Set (ZMod 6))).IsMaximal := by
  rw [Ideal.isMaximal_iff]
  refine ⟨?_, ?_⟩
  · intro h1
    rw [Ideal.mem_span_singleton] at h1
    obtain ⟨r, hr⟩ := h1
    fin_cases r <;> cases hr
  · intro J x hle hxnot hxJ
    rw [Ideal.mem_span_singleton] at hxnot
    have h2 : (2 : ZMod 6) ∈ J := hle (Ideal.subset_span rfl)
    have h4 : (4 : ZMod 6) ∈ J := by
      rw [show (4 : ZMod 6) = 2 * 2 by decide]
      exact J.mul_mem_left 2 h2
    fin_cases x
    · exact (hxnot ⟨0, by rfl⟩).elim
    · exact hxJ
    · exact (hxnot ⟨1, by rfl⟩).elim
    · rw [show (1 : ZMod 6) = 3 - 2 by decide]
      exact J.sub_mem hxJ h2
    · exact (hxnot ⟨2, by rfl⟩).elim
    · rw [show (1 : ZMod 6) = 5 - 4 by decide]
      exact J.sub_mem hxJ h4

private theorem isMaximal_span_three_zmod_six :
    (Ideal.span ({(3 : ZMod 6)} : Set (ZMod 6))).IsMaximal := by
  rw [Ideal.isMaximal_iff]
  refine ⟨?_, ?_⟩
  · intro h1
    rw [Ideal.mem_span_singleton] at h1
    obtain ⟨r, hr⟩ := h1
    fin_cases r <;> cases hr
  · intro J x hle hxnot hxJ
    rw [Ideal.mem_span_singleton] at hxnot
    have h3 : (3 : ZMod 6) ∈ J := hle (Ideal.subset_span rfl)
    fin_cases x
    · exact (hxnot ⟨0, by rfl⟩).elim
    · exact hxJ
    · rw [show (1 : ZMod 6) = 3 - 2 by decide]
      exact J.sub_mem h3 hxJ
    · exact (hxnot ⟨1, by rfl⟩).elim
    · rw [show (1 : ZMod 6) = 4 - 3 by decide]
      exact J.sub_mem hxJ h3
    · rw [show (1 : ZMod 6) = 3 + 3 - 5 by decide]
      exact J.sub_mem (J.add_mem h3 h3) hxJ

example :
    {M : Ideal (ZMod 6) | M.IsMaximal} =
      {Ideal.span ({(2 : ZMod 6)} : Set (ZMod 6)),
       Ideal.span ({(3 : ZMod 6)} : Set (ZMod 6))} := by
  ext M
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hM
    have hmul : (2 : ZMod 6) * 3 ∈ M := by
      rw [show (2 : ZMod 6) * 3 = 0 by decide]
      exact M.zero_mem
    rcases hM.isPrime.mem_or_mem hmul with h2 | h3
    · exact Or.inl (isMaximal_span_two_zmod_six.eq_of_le hM.ne_top
        ((Ideal.span_singleton_le_iff_mem M).mpr h2)).symm
    · exact Or.inr (isMaximal_span_three_zmod_six.eq_of_le hM.ne_top
        ((Ideal.span_singleton_le_iff_mem M).mpr h3)).symm
  · rintro (rfl | rfl)
    · exact isMaximal_span_two_zmod_six
    · exact isMaximal_span_three_zmod_six

example :
    (1 - (3 : ZMod 6)) ∈ Ideal.span ({(2 : ZMod 6)} : Set (ZMod 6)) ∧
    (3 : ZMod 6) ∈ Ideal.span ({(3 : ZMod 6)} : Set (ZMod 6)) ∧
    (1 - (4 : ZMod 6)) ∈ Ideal.span ({(3 : ZMod 6)} : Set (ZMod 6)) ∧
    (4 : ZMod 6) ∈ Ideal.span ({(2 : ZMod 6)} : Set (ZMod 6)) ∧
    IsIdempotentElem (3 : ZMod 6) ∧
    IsIdempotentElem (4 : ZMod 6) ∧
    (3 : ZMod 6) * 4 = 0 ∧
    (3 : ZMod 6) + 4 = 1 := by
  refine ⟨?_, Ideal.subset_span rfl, ?_, ?_, ?_, ?_, by decide, by decide⟩
  · rw [Ideal.mem_span_singleton]; exact ⟨2, by decide⟩
  · rw [Ideal.mem_span_singleton]; exact ⟨1, by decide⟩
  · rw [Ideal.mem_span_singleton]; exact ⟨2, by decide⟩
  · rw [IsIdempotentElem]; decide
  · rw [IsIdempotentElem]; decide

example (I : Ideal ℤ)
    (hI : (I : Set ℤ) ⊆
      (Ideal.span ({(2 : ℤ)} : Set ℤ) : Set ℤ) ∪ Ideal.span ({(3 : ℤ)} : Set ℤ)) :
    I ≤ Ideal.span ({(2 : ℤ)} : Set ℤ) ∨ I ≤ Ideal.span ({(3 : ℤ)} : Set ℤ) := by
  let f : Fin 2 → Ideal ℤ := ![Ideal.span {2}, Ideal.span {3}]
  have hp : ∀ i ∈ (Finset.univ : Finset (Fin 2)), (f i).IsPrime := by
    intro i _
    fin_cases i
    · exact Ideal.isPrime_int_iff.mpr (Or.inr ⟨2, Nat.prime_two, rfl⟩)
    · exact Ideal.isPrime_int_iff.mpr (Or.inr ⟨3, Nat.prime_three, rfl⟩)
  have hsub : (I : Set ℤ) ⊆ ⋃ i ∈ (Finset.univ : Finset (Fin 2)), (f i : Set ℤ) := by
    intro x hx
    rcases hI hx with h2 | h3
    · exact Set.mem_biUnion (Finset.mem_univ (0 : Fin 2)) h2
    · exact Set.mem_biUnion (Finset.mem_univ (1 : Fin 2)) h3
  obtain ⟨i, _, hi⟩ := primeAvoidance_allPrime hp hsub
  fin_cases i
  · exact Or.inl hi
  · exact Or.inr hi

example :
    ∃ a ∈ Ideal.span ({(3 : ℤ)} : Set ℤ),
      (2 + a) ∉ Ideal.span ({(2 : ℤ)} : Set ℤ) ∧
      (2 + a) ∉ Ideal.span ({(3 : ℤ)} : Set ℤ) := by
  let P : Fin 2 → Ideal ℤ := ![Ideal.span {2}, Ideal.span {3}]
  have hP : ∀ i ∈ (Finset.univ : Finset (Fin 2)), (P i).IsPrime := by
    intro i _
    fin_cases i
    · exact Ideal.isPrime_int_iff.mpr (Or.inr ⟨2, Nat.prime_two, rfl⟩)
    · exact Ideal.isPrime_int_iff.mpr (Or.inr ⟨3, Nat.prime_three, rfl⟩)
  have hnot : ∀ i ∈ (Finset.univ : Finset (Fin 2)),
      ¬ Ideal.span ({(2 : ℤ)} : Set ℤ) ⊔ Ideal.span ({(3 : ℤ)} : Set ℤ) ≤ P i := by
    intro i _ hle
    fin_cases i
    · have h3 : (3 : ℤ) ∈ Ideal.span ({(2 : ℤ)} : Set ℤ) :=
        hle (Ideal.mem_sup_right (Ideal.subset_span rfl))
      rw [Ideal.mem_span_singleton] at h3
      omega
    · have h2 : (2 : ℤ) ∈ Ideal.span ({(3 : ℤ)} : Set ℤ) :=
        hle (Ideal.mem_sup_left (Ideal.subset_span rfl))
      rw [Ideal.mem_span_singleton] at h2
      omega
  obtain ⟨a, ha, havoid⟩ :=
    exists_add_notMem_of_not_span_sup_le hP (2 : ℤ) (Ideal.span {3}) hnot
  exact ⟨a, ha, havoid 0 (Finset.mem_univ 0), havoid 1 (Finset.mem_univ 1)⟩

end

end PaperLib.RingTheory.Maximal
