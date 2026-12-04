/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Field.IsField
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.RingTheory.Ideal.Maximal
public import Mathlib.RingTheory.Jacobson.Ring
public import Mathlib.RingTheory.Noetherian.Defs
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.RingTheory.Finiteness.Nakayama
import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
import Mathlib.RingTheory.IntegralDomain
import Mathlib.RingTheory.Polynomial.Eisenstein.Criterion

/-!
# Additive Irreducibility in Polynomial and Multivariate Polynomial Rings

Every polynomial over a commutative Noetherian integral domain with infinitely many maximal
ideals, and every multivariate polynomial in at least two variables over an arbitrary commutative
integral domain, decomposes as a sum of two irreducible polynomials.

## Main results

* `Ideal.infinite_isMaximal_of_isJacobsonRing_of_not_isField`: a non-field commutative Jacobson
  integral domain has infinitely many maximal ideals.
* `Ideal.exists_mem_sdiff_sq_of_isNoetherianRing_of_isDomain_of_not_isField`: in a non-field
  Noetherian commutative integral domain, every maximal ideal strictly contains its square.
* `Ideal.finite_isMaximal_quotient_eq_fintwo`: a Noetherian commutative ring has only finitely many
  maximal ideals of residue cardinality `2`.
* `Polynomial.exists_add_irreducible_natDegree_eq_of_infinite_maximals`,
  `Polynomial.exists_add_irreducible_of_infinite_maximals`: every univariate polynomial over a
  Noetherian integral domain with infinitely many maximal ideals is a sum of two irreducible
  polynomials (preserving positive degree).
* `MvPolynomial.exists_add_irreducible`: every multivariate polynomial in at least two variables
  over an arbitrary commutative integral domain is a sum of two irreducible polynomials.

## References

* P. Pollack, *On Polynomial Rings with a Goldbach Property*, Amer. Math. Monthly **118** (2011),
  71–77, doi:10.4169/amer.math.monthly.118.01.071.
* D. R. Hayes, *A Goldbach Theorem for Polynomials with Integral Coefficients*, Amer. Math. Monthly
  **72** (1965), 45–46, doi:10.2307/2312999.
* H. Matsumura, *Commutative Ring Theory*, Cambridge University Press, 1987,
  doi:10.1017/cbo9781139171762.
* D. Eisenbud, *Commutative Algebra*, Graduate Texts in Mathematics **150**, Springer, 1995,
  doi:10.1007/978-1-4612-5350-1.
-/

public section

universe u v

/-! ### 1. Jacobson and Noetherian maximal-ideal helpers -/

namespace Ideal

/-- A commutative Jacobson integral domain that is not a field has infinitely many maximal
ideals. -/
theorem infinite_isMaximal_of_isJacobsonRing_of_not_isField
    {A : Type u} [CommRing A] [IsDomain A] [IsJacobsonRing A] (hnot : ¬ IsField A) :
    { I : Ideal A | I.IsMaximal }.Infinite := by
  classical
  intro hfin
  have hbotp : (⊥ : Ideal A).IsPrime := ⟨bot_ne_top, fun {a b} h ↦ mul_eq_zero.mp h⟩
  have hjac : (⊥ : Ideal A).jacobson = ⊥ :=
    isJacobsonRing_iff_prime_eq.mp ‹IsJacobsonRing A› ⊥ hbotp
  have hne : ∀ I : Ideal A, I.IsMaximal → ∃ a ∈ I, a ≠ 0 := by
    intro I hI; by_contra! hzero
    exact hnot (Ring.isField_iff_maximal_bot.mpr (((Submodule.eq_bot_iff I).mpr hzero) ▸ hI))
  choose f hf_mem hf_ne using fun I : hfin.toFinset ↦ hne I.1 (hfin.mem_toFinset.mp I.2)
  let p : A := ∏ I : hfin.toFinset, f I
  have hp_ne : p ≠ 0 := Finset.prod_ne_zero_iff.mpr fun I _ ↦ hf_ne I
  have hp_mem : p ∈ (⊥ : Ideal A).jacobson := Ideal.mem_sInf.mpr fun M ⟨_, hM⟩ ↦ by
    let M' : hfin.toFinset := ⟨M, hfin.mem_toFinset.mpr hM⟩
    obtain ⟨q, hq⟩ := Finset.dvd_prod_of_mem f (Finset.mem_univ M')
    change (∏ I : hfin.toFinset, f I) ∈ M; rw [hq]; exact M.mul_mem_right q (hf_mem M')
  rw [hjac] at hp_mem; exact hp_ne hp_mem

/-- In a Noetherian commutative integral domain that is not a field, every maximal ideal
strictly contains its square. -/
theorem exists_mem_sdiff_sq_of_isNoetherianRing_of_isDomain_of_not_isField
    {A : Type u} [CommRing A] [IsDomain A] [IsNoetherianRing A]
    (hnot : ¬ IsField A) {M : Ideal A} (hM : M.IsMaximal) :
    ((M : Set A) \ ((M ^ 2 : Ideal A) : Set A)).Nonempty := by
  by_contra h_empty
  rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at h_empty
  have hle : M ≤ M • M := fun x hx ↦ by change x ∈ M * M; rw [← sq]; exact h_empty hx
  obtain ⟨r, hr_sub, hr_ann⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul
    M M (Ideal.fg_of_isNoetherianRing M) hle
  have hM_ne_bot : M ≠ ⊥ := fun h ↦ hnot (Ring.isField_iff_maximal_bot.mpr (h ▸ hM))
  obtain ⟨x, hxM, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hM_ne_bot
  have hr0 : r = 0 := (mul_eq_zero.mp (hr_ann x hxM)).resolve_right hx0
  rw [hr0, zero_sub] at hr_sub
  exact hM.ne_top (Ideal.eq_top_of_isUnit_mem M hr_sub isUnit_one.neg)

private lemma quotient_eq_zero_or_one_of_natCard_eq_two
    {A : Type*} [CommRing A] {P : Ideal A} (hP : P ≠ ⊤)
    (hcard : Nat.card (A ⧸ P) = 2) (z : A ⧸ P) : z = 0 ∨ z = 1 := by
  classical
  have hfin : Finite (A ⧸ P) := Nat.finite_of_card_ne_zero (by omega)
  let _ : Fintype (A ⧸ P) := Fintype.ofFinite (A ⧸ P)
  have hft : Fintype.card (A ⧸ P) = 2 := by rwa [← Nat.card_eq_fintype_card]
  have hnt : Nontrivial (A ⧸ P) := Ideal.Quotient.nontrivial_iff.mpr hP
  by_contra! hz
  have hle : ({0, 1, z} : Finset (A ⧸ P)).card ≤ Fintype.card (A ⧸ P) := Finset.card_le_univ _
  rw [Finset.card_insert_of_notMem (by simp [hz.1.symm]), Finset.card_pair hz.2.symm] at hle
  omega

/-- A Noetherian commutative ring has only finitely many maximal ideals whose residue field has
cardinality two. -/
theorem finite_isMaximal_quotient_eq_fintwo (A : Type u) [CommRing A] [IsNoetherianRing A] :
    { M : Ideal A | M.IsMaximal ∧ Nat.card (A ⧸ M) = 2 }.Finite := by
  classical
  let I : Ideal A := Ideal.span (Set.range fun a : A ↦ a ^ 2 - a)
  let π : A →+* A ⧸ I := Ideal.Quotient.mk I
  let _ : IsNoetherianRing (A ⧸ I) := isNoetherianRing_of_surjective A _ π
    Ideal.Quotient.mk_surjective
  have hI_le : ∀ M : Ideal A, M.IsMaximal → Nat.card (A ⧸ M) = 2 → I ≤ M := fun M hM hc ↦ by
    rw [Ideal.span_le]; rintro _ ⟨a, rfl⟩
    have hz := quotient_eq_zero_or_one_of_natCard_eq_two hM.ne_top hc (Ideal.Quotient.mk M a)
    refine Ideal.Quotient.eq_zero_iff_mem.mp ?_
    rw [map_sub, map_pow]; rcases hz with h | h <;> rw [h] <;> ring
  have hbool : ∀ b : A ⧸ I, b ^ 2 = b := fun b ↦ by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
    exact sub_eq_zero.mp <| by
      rw [← map_pow, ← map_sub]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨a, rfl⟩)
  have hprime_max : ∀ Q : Ideal (A ⧸ I), Q.IsPrime → Q.IsMaximal := fun Q hQ ↦ by
    let _ := Ideal.Quotient.isDomain Q
    refine Ideal.Quotient.maximal_of_isField Q ⟨exists_pair_ne _, mul_comm, fun {x} hx ↦ ?_⟩
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
    have hsq : (Ideal.Quotient.mk Q b) ^ 2 = Ideal.Quotient.mk Q b := by rw [← map_pow, hbool b]
    have hfac : Ideal.Quotient.mk Q b * (Ideal.Quotient.mk Q b - 1) = 0 := by
      rw [mul_sub, mul_one, ← sq, hsq, sub_self]
    exact ⟨1, by rw [sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hx), mul_one]⟩
  have hmin_fin : (⊥ : Ideal (A ⧸ I)).minimalPrimes.Finite :=
    Ideal.finite_minimalPrimes_of_isNoetherianRing (I := (⊥ : Ideal (A ⧸ I)))
  have hcomap : ∀ M : Ideal A, M.IsMaximal → Nat.card (A ⧸ M) = 2 → (M.map π).comap π = M :=
    fun M hM hc ↦ by
      rw [Ideal.comap_map_of_surjective π Ideal.Quotient.mk_surjective,
        ← RingHom.ker_eq_comap_bot, Ideal.mk_ker, sup_eq_left.mpr (hI_le M hM hc)]
  refine Set.Finite.of_finite_image (f := fun M ↦ M.map π) (hmin_fin.subset ?_) ?_
  · rintro _ ⟨M, ⟨hM, hcard⟩, rfl⟩
    have heq_comap := hcomap M hM hcard
    have hne_top : M.map π ≠ ⊤ := fun htop ↦
      hM.ne_top (by rw [← heq_comap, htop, Ideal.comap_top])
    have hm_prime : (M.map π).IsPrime := by
      rw [Ideal.isPrime_iff]; refine ⟨hne_top, fun {x y} hxy ↦ ?_⟩
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
      rw [← map_mul, ← Ideal.mem_comap, heq_comap] at hxy
      exact (hM.isPrime.mem_or_mem hxy).imp (Ideal.mem_map_of_mem π) (Ideal.mem_map_of_mem π)
    exact ⟨⟨hm_prime, bot_le⟩,
      fun Q ⟨hQ, _⟩ hle ↦ le_of_eq ((hprime_max Q hQ).eq_of_le hne_top hle).symm⟩
  · intro M₁ ⟨hM₁, hcard₁⟩ M₂ ⟨hM₂, hcard₂⟩ heq
    dsimp only at heq
    rw [← hcomap M₁ hM₁ hcard₁, ← hcomap M₂ hM₂ hcard₂, heq]

end Ideal

/-! ### 2. Univariate additive irreducibility over domains with infinitely many maximals -/

namespace Polynomial

private lemma exists_ne_zero_ne_one_of_natCard_ne_two
    {R : Type*} [CommRing R] [Nontrivial R] (hcard : Nat.card R ≠ 2) :
    ∃ c : R, c ≠ 0 ∧ c ≠ 1 := by
  by_contra! hall; apply hcard; rw [Nat.card_eq_two_iff]
  refine ⟨0, 1, zero_ne_one, ?_⟩
  ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_univ, iff_true]
  exact (eq_or_ne x 0).imp_right (hall x)

private lemma exists_notMem_notMem_sub_one_of_natCard_ne_two
    {A : Type*} [CommRing A] {P : Ideal A} (hP : P ≠ ⊤)
    (hcard : Nat.card (A ⧸ P) ≠ 2) :
    ∃ r : A, r ∉ P ∧ r - 1 ∉ P := by
  have hnt : Nontrivial (A ⧸ P) := Ideal.Quotient.nontrivial_iff.mpr hP
  obtain ⟨q, hq0, hq1⟩ := exists_ne_zero_ne_one_of_natCard_ne_two (R := A ⧸ P) hcard
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
  refine ⟨r, fun h ↦ hq0 (Ideal.Quotient.eq_zero_iff_mem.mpr h), fun h ↦ hq1 (sub_eq_zero.mp (by
    rw [← map_one (Ideal.Quotient.mk P), ← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr h))⟩

private lemma choose_coeff_both
    {A : Type*} [CommRing A] {P₀ : Ideal A} (hP₀ : P₀.IsPrime)
    (hcard : Nat.card (A ⧸ P₀) ≠ 2) (u v y : A) (hy : y ∉ P₀) :
    ∃ c : A, u + c * y ∉ P₀ ∧ v - c * y ∉ P₀ := by
  obtain ⟨r, hr0, hr1⟩ := exists_notMem_notMem_sub_one_of_natCard_ne_two hP₀.ne_top hcard
  have hd₁ : ∀ c₁ c₂, u + c₁ * y ∈ P₀ → u + c₂ * y ∈ P₀ → c₁ - c₂ ∈ P₀ := fun c₁ c₂ h₁ h₂ ↦
    (hP₀.mem_or_mem (by have := P₀.sub_mem h₁ h₂; convert this using 1; ring)).resolve_right hy
  have hd₂ : ∀ c₁ c₂, v - c₁ * y ∈ P₀ → v - c₂ * y ∈ P₀ → c₁ - c₂ ∈ P₀ := fun c₁ c₂ h₁ h₂ ↦
    (hP₀.mem_or_mem (by have := P₀.sub_mem h₂ h₁; convert this using 1; ring)).resolve_right hy
  by_cases h0 : u + 0 * y ∉ P₀ ∧ v - 0 * y ∉ P₀
  · exact ⟨0, h0⟩
  · by_cases h1 : u + 1 * y ∉ P₀ ∧ v - 1 * y ∉ P₀
    · exact ⟨1, h1⟩
    · refine ⟨r, fun hPr ↦ ?_, fun hQr ↦ ?_⟩
      · by_cases hu : u + 0 * y ∈ P₀
        · exact hr0 (by simpa using hd₁ r 0 hPr hu)
        · have hvy : v - 1 * y ∉ P₀ := fun h ↦ hy (by
            have hv : v - 0 * y ∈ P₀ := by by_contra hv; exact h0 ⟨hu, hv⟩
            have := P₀.sub_mem hv h; convert this using 1; ring)
          exact hr1 (hd₁ r 1 hPr (by by_contra hu1; exact h1 ⟨hu1, hvy⟩))
      · by_cases hv : v - 0 * y ∈ P₀
        · exact hr0 (by simpa using hd₂ r 0 hQr hv)
        · have huy : u + 1 * y ∉ P₀ := fun h ↦ hy (by
            have hu : u + 0 * y ∈ P₀ := by by_contra hu; exact h0 ⟨hu, hv⟩
            have := P₀.sub_mem h hu; convert this using 1; ring)
          exact hr1 (hd₂ r 1 hQr (by by_contra hv1; exact h1 ⟨huy, hv1⟩))

private lemma exists_mem_add_notMem_primes
    {A : Type*} [CommRing A] (I : Ideal A) (S₁ S₂ : Finset (Ideal A))
    (hprime : ∀ P ∈ S₁ ∪ S₂, P.IsPrime) (hnle : ∀ P ∈ S₁ ∪ S₂, ¬ I ≤ P)
    (hcard : ∀ P ∈ S₁ ∩ S₂, Nat.card (A ⧸ P) ≠ 2) (z₀ a₀ : A) :
    ∃ w ∈ I, (∀ P ∈ S₁, z₀ + w ∉ P) ∧ (∀ Q ∈ S₂, a₀ - (z₀ + w) ∉ Q) := by
  classical
  suffices haux : ∀ n : ℕ, ∀ (S₁ S₂ : Finset (Ideal A)), (S₁ ∪ S₂).card = n →
      (∀ P ∈ S₁ ∪ S₂, P.IsPrime) → (∀ P ∈ S₁ ∪ S₂, ¬ I ≤ P) →
      (∀ P ∈ S₁ ∩ S₂, Nat.card (A ⧸ P) ≠ 2) →
      ∃ w ∈ I, (∀ P ∈ S₁, z₀ + w ∉ P) ∧ (∀ Q ∈ S₂, a₀ - (z₀ + w) ∉ Q) from
    haux (S₁ ∪ S₂).card S₁ S₂ rfl hprime hnle hcard
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro S₁ S₂ hn hpr hnl hcd
    by_cases hT : (S₁ ∪ S₂).Nonempty
    · -- Step 1: Pick a minimal prime `P₀ ∈ S₁ ∪ S₂` and apply the IH to the remaining primes
      obtain ⟨P₀, hP₀T, hP₀min⟩ :=
        Finset.exists_min_image (S₁ ∪ S₂) (fun P ↦ ((S₁ ∪ S₂).filter (· ≤ P)).card) hT
      have hmin : ∀ P ∈ (S₁ ∪ S₂).erase P₀, ¬ P ≤ P₀ := fun P hP hle ↦ by
        have hsub : (S₁ ∪ S₂).filter (· ≤ P) ⊂ (S₁ ∪ S₂).filter (· ≤ P₀) :=
          (Finset.ssubset_iff_of_subset fun Q hQ ↦ Finset.mem_filter.mpr
            ⟨(Finset.mem_filter.mp hQ).1, (Finset.mem_filter.mp hQ).2.trans hle⟩).mpr
            ⟨P₀, Finset.mem_filter.mpr ⟨hP₀T, le_rfl⟩, fun h ↦ Finset.ne_of_mem_erase hP
              (le_antisymm hle (Finset.mem_filter.mp h).2)⟩
        have := Finset.card_lt_card hsub; have := hP₀min P (Finset.mem_of_mem_erase hP); omega
      let S₁' := S₁.erase P₀; let S₂' := S₂.erase P₀
      have hU' : S₁' ∪ S₂' = (S₁ ∪ S₂).erase P₀ := by
        ext P; simp only [S₁', S₂', Finset.mem_union, Finset.mem_erase]; tauto
      have hlt_n : (S₁' ∪ S₂').card < n := by
        rw [hU', Finset.card_erase_of_mem hP₀T, ← hn]
        exact Nat.pred_lt (Finset.card_ne_zero.mpr hT)
      obtain ⟨w₀, hw₀I, hw₀₁, hw₀₂⟩ := ih (S₁' ∪ S₂').card hlt_n S₁' S₂' rfl
        (fun P hP ↦ hpr P (by rw [hU'] at hP; exact Finset.mem_of_mem_erase hP))
        (fun P hP ↦ hnl P (by rw [hU'] at hP; exact Finset.mem_of_mem_erase hP))
        (fun P hP ↦ hcd P (Finset.mem_inter.mpr
          ⟨Finset.mem_of_mem_erase (Finset.mem_inter.mp hP).1,
            Finset.mem_of_mem_erase (Finset.mem_inter.mp hP).2⟩))
      -- Step 2: Find `y ∈ I * ∏_{P ≠ P₀} P` outside `P₀`
      let J : Ideal A := I * ∏ P ∈ (S₁ ∪ S₂).erase P₀, P
      have hP₀_prime : P₀.IsPrime := hpr P₀ hP₀T
      have hJ_nle : ¬ J ≤ P₀ := fun hle ↦
        (hP₀_prime.mul_le.mp hle).elim (hnl P₀ hP₀T) fun hprod ↦ by
          obtain ⟨P, hP, hleP⟩ := hP₀_prime.prod_le.mp hprod; exact hmin P hP hleP
      obtain ⟨y, hyJ, hyP₀⟩ := IsConcreteLE.not_le_iff_exists.mp hJ_nle
      have hy_rest : ∀ P ∈ (S₁ ∪ S₂).erase P₀, y ∈ P := fun P hP ↦ by
        have hprod_le : ∏ Q ∈ (S₁ ∪ S₂).erase P₀, Q ≤ P := by
          rw [← Finset.mul_prod_erase _ _ hP]; exact Ideal.mul_le_left
        exact hprod_le (Ideal.mul_le_right hyJ)
      -- Step 3: Choose `c : A` so `w₀ + c * y` clears `P₀` while preserving avoidance elsewhere
      have hc_ex : ∃ c : A, (P₀ ∈ S₁ → (z₀ + w₀) + c * y ∉ P₀) ∧
          (P₀ ∈ S₂ → (a₀ - (z₀ + w₀)) - c * y ∉ P₀) := by
        by_cases h1 : P₀ ∈ S₁ <;> by_cases h2 : P₀ ∈ S₂
        · obtain ⟨c, hc1, hc2⟩ := choose_coeff_both hP₀_prime
            (hcd P₀ (Finset.mem_inter.mpr ⟨h1, h2⟩)) (z₀ + w₀) (a₀ - (z₀ + w₀)) y hyP₀
          exact ⟨c, fun _ ↦ hc1, fun _ ↦ hc2⟩
        · by_cases hm : z₀ + w₀ ∈ P₀
          · exact ⟨1, fun _ h ↦ hyP₀ (by have := P₀.sub_mem h hm; convert this using 1; ring),
              fun h ↦ (h2 h).elim⟩
          · exact ⟨0, fun _ h ↦ hm (by simpa using h), fun h ↦ (h2 h).elim⟩
        · by_cases hm : a₀ - (z₀ + w₀) ∈ P₀
          · exact ⟨1, fun h ↦ (h1 h).elim,
              fun _ h ↦ hyP₀ (by have := P₀.sub_mem hm h; convert this using 1; ring)⟩
          · exact ⟨0, fun h ↦ (h1 h).elim, fun _ h ↦ hm (by simpa using h)⟩
        · exact ⟨0, fun h ↦ (h1 h).elim, fun h ↦ (h2 h).elim⟩
      obtain ⟨c, hc₁, hc₂⟩ := hc_ex
      refine ⟨w₀ + c * y, I.add_mem hw₀I (I.mul_mem_left c (Ideal.mul_le_left hyJ)), ?_, ?_⟩
      · intro P hP; by_cases hPP₀ : P = P₀
        · subst hPP₀; rw [← add_assoc]; exact hc₁ hP
        · have hP' : P ∈ S₁' := Finset.mem_erase.mpr ⟨hPP₀, hP⟩
          have hyP : c * y ∈ P := P.mul_mem_left c
            (hy_rest P (by rw [← hU']; exact Finset.mem_union_left _ hP'))
          exact fun hm ↦ hw₀₁ P hP' (by have := P.sub_mem hm hyP; convert this using 1; ring)
      · intro Q hQ; by_cases hQP₀ : Q = P₀
        · subst hQP₀
          rw [show a₀ - (z₀ + (w₀ + c * y)) = (a₀ - (z₀ + w₀)) - c * y by ring]; exact hc₂ hQ
        · have hQ' : Q ∈ S₂' := Finset.mem_erase.mpr ⟨hQP₀, hQ⟩
          have hyQ : c * y ∈ Q := Q.mul_mem_left c
            (hy_rest Q (by rw [← hU']; exact Finset.mem_union_right _ hQ'))
          exact fun hm ↦ hw₀₂ Q hQ' (by have := Q.add_mem hm hyQ; convert this using 1; ring)
    · rw [Finset.not_nonempty_iff_eq_empty] at hT
      exact ⟨0, I.zero_mem,
        fun P hP ↦ absurd (hT ▸ Finset.mem_union_left S₂ hP) (Finset.notMem_empty P),
        fun Q hQ ↦ absurd (hT ▸ Finset.mem_union_right S₁ hQ) (Finset.notMem_empty Q)⟩

private lemma isPrimitive_of_coeff_notMem_associatedPrimes
    {A : Type*} [CommRing A] [IsDomain A] [IsNoetherianRing A]
    {bₘ b₀ : A} (hbₘ_ne : bₘ ≠ 0)
    (havoid : ∀ P ∈ associatedPrimes A (A ⧸ Ideal.span {bₘ}), b₀ ∉ P) :
    ∀ r : A, r ∣ bₘ → r ∣ b₀ → IsUnit r := by
  intro r hr_lead hr0; by_contra hnu
  obtain ⟨s, hs⟩ := hr_lead
  let x : A ⧸ Ideal.span {bₘ} := Ideal.Quotient.mk _ s
  have hx0 : x ≠ 0 := fun h0 ↦ by
    obtain ⟨t, ht⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h0)
    have hs_ne : s ≠ 0 := fun h ↦ hbₘ_ne (by rw [hs, h, mul_zero])
    have h1 : 1 = r * t := mul_left_cancel₀ hs_ne (by
      calc s * 1 = bₘ * t := (mul_one s).trans ht
        _ = s * (r * t) := by rw [hs]; ring)
    exact hnu (isUnit_iff_exists_inv.mpr ⟨t, h1.symm⟩)
  obtain ⟨P, hP_ass, hP_le⟩ := exists_le_isAssociatedPrime_of_isNoetherianRing A x hx0
  have hrx : r • x = 0 := by
    change Ideal.Quotient.mk (Ideal.span {bₘ}) (r * s) = 0
    exact hs ▸ Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  obtain ⟨u, hu⟩ := hr0
  exact havoid P (AssociatedPrimes.mem_iff.mpr hP_ass)
    (hu ▸ P.mul_mem_right u (hP_le (Submodule.mem_colon_singleton.mpr hrx)))

private lemma irreducible_eisenstein_of_aux
    {A : Type*} [CommRing A] [IsDomain A] {P : Ideal A} (hP : P.IsPrime)
    {f : A[X]} (hf_deg : 0 < f.natDegree) {bₘ b₀ e : A}
    (hbₘ : bₘ ∉ P) (hb₀ : b₀ ∈ P) (hb₀_sq : b₀ ∉ P ^ 2) (he : e ∈ P)
    (hno_com : ∀ r : A, r ∣ bₘ → r ∣ b₀ → IsUnit r) :
    let m := f.natDegree
    let g := C bₘ * X ^ m + C e * (f - C f.leadingCoeff * X ^ m - C (f.coeff 0)) + C b₀
    Irreducible g ∧ g.natDegree = m := by
  dsimp only
  let m := f.natDegree
  let f_mid := f - C f.leadingCoeff * X ^ m - C (f.coeff 0)
  let g := C bₘ * X ^ m + C e * f_mid + C b₀
  have hbₘ_ne : bₘ ≠ 0 := fun h ↦ hbₘ (h ▸ P.zero_mem)
  have hfm : f_mid.coeff m = 0 := by
    rw [coeff_sub, coeff_sub, coeff_C_mul_X_pow, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim,
      coeff_C, ite_eq_right_iff.mpr (by omega), coeff_natDegree, sub_self, sub_zero]
  have hf0 : f_mid.coeff 0 = 0 := by
    rw [coeff_sub, coeff_sub, coeff_C_mul_X_pow, ite_eq_right_iff.mpr (by omega),
      coeff_C_zero, sub_zero, sub_self]
  have hfgt : ∀ k, m < k → f_mid.coeff k = 0 := fun k hk ↦ by
    rw [coeff_sub, coeff_sub, coeff_eq_zero_of_natDegree_lt hk, coeff_C_mul_X_pow,
      ite_eq_right_iff.mpr (by omega), coeff_C, ite_eq_right_iff.mpr (by omega),
      sub_zero, sub_zero]
  have hg_m : g.coeff m = bₘ := by
    rw [coeff_add, coeff_add, coeff_C_mul_X_pow, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim,
      coeff_C_mul, hfm, mul_zero, coeff_C, ite_eq_right_iff.mpr (by omega), add_zero, add_zero]
  have hg_0 : g.coeff 0 = b₀ := by
    rw [coeff_add, coeff_add, coeff_C_mul_X_pow, ite_eq_right_iff.mpr (by omega),
      coeff_C_mul, hf0, mul_zero, coeff_C_zero, add_zero, zero_add]
  have hg_gt : ∀ k, m < k → g.coeff k = 0 := fun k hk ↦ by
    rw [coeff_add, coeff_add, coeff_C_mul_X_pow, ite_eq_right_iff.mpr (by omega),
      coeff_C_mul, hfgt k hk, mul_zero, coeff_C, ite_eq_right_iff.mpr (by omega),
      add_zero, add_zero]
  have hg_deg : g.natDegree = m := le_antisymm (natDegree_le_iff_coeff_eq_zero.mpr hg_gt)
    (le_natDegree_of_ne_zero (by rw [hg_m]; exact hbₘ_ne))
  have hg_lead : g.leadingCoeff = bₘ := by rw [leadingCoeff, hg_deg, hg_m]
  have hg_ne : g ≠ 0 := fun h ↦ hbₘ_ne (by rw [← hg_m, h, coeff_zero])
  have hg_prim : g.IsPrimitive := isPrimitive_iff_isUnit_of_C_dvd.mpr fun r ⟨t, ht⟩ ↦ hno_com r
    ⟨t.coeff m, by have := congrArg (·.coeff m) ht; rwa [hg_m, coeff_C_mul] at this⟩
    ⟨t.coeff 0, by have := congrArg (·.coeff 0) ht; rwa [hg_0, coeff_C_mul] at this⟩
  refine ⟨Polynomial.irreducible_of_eisenstein_criterion hP (by rw [hg_lead]; exact hbₘ) ?_ ?_
    (by rw [hg_0]; exact hb₀_sq) hg_prim, hg_deg⟩
  · intro n hn; rw [degree_eq_natDegree hg_ne, hg_deg, Nat.cast_lt] at hn
    rcases Nat.eq_zero_or_pos n with rfl | hn0
    · rwa [hg_0]
    · rw [coeff_add, coeff_add, coeff_C_mul_X_pow, ite_eq_right_iff.mpr (by omega),
        zero_add, coeff_C, ite_eq_right_iff.mpr (by omega), add_zero, coeff_C_mul]
      exact P.mul_mem_right _ he
  · rw [degree_eq_natDegree hg_ne, hg_deg]; exact WithBot.coe_lt_coe.mpr hf_deg

private lemma exists_notMem_sub_notMem_of_isMaximal
    {A : Type*} [CommRing A] {M : Ideal A} (hM : M.IsMaximal)
    (hcard : Nat.card (A ⧸ M) ≠ 2) (a : A) :
    ∃ u : A, u ∉ M ∧ a - u ∉ M := by
  by_cases ha : a ∈ M
  · refine ⟨1, fun h1 ↦ hM.ne_top ((Ideal.eq_top_iff_one M).mpr h1), fun hsub ↦ hM.ne_top
      ((Ideal.eq_top_iff_one M).mpr (sub_sub_cancel a 1 ▸ M.sub_mem ha hsub))⟩
  · obtain ⟨c, hc0, hc1'⟩ := exists_notMem_notMem_sub_one_of_natCard_ne_two hM.ne_top hcard
    have hc1 : 1 - c ∉ M := fun h ↦ hc1' (by convert M.neg_mem h using 1; ring)
    refine ⟨c * a, fun hca ↦ (hM.isPrime.mem_or_mem hca).elim hc0 ha, fun hsub ↦ ?_⟩
    rw [show a - c * a = (1 - c) * a by ring] at hsub
    exact (hM.isPrime.mem_or_mem hsub).elim hc1 ha

private lemma mem_of_mem_associatedPrimes_quotient_span
    {A : Type*} [CommRing A] [IsNoetherianRing A] {a : A} {P : Ideal A}
    (hP : P ∈ associatedPrimes A (A ⧸ Ideal.span {a})) : a ∈ P := by
  obtain ⟨_, x, hx⟩ := isAssociatedPrime_iff.mp (AssociatedPrimes.mem_iff.mp hP)
  rw [hx]; refine Submodule.mem_colon_singleton.mpr ?_
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
  change Ideal.Quotient.mk (Ideal.span {a}) (a * r) = 0
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mul_mem_right r _ (Ideal.subset_span rfl))

private lemma isMaximal_of_isPrime_of_natCard_eq_two
    {A : Type*} [CommRing A] {P : Ideal A} (hP : P.IsPrime)
    (hcard : Nat.card (A ⧸ P) = 2) : P.IsMaximal := by
  refine Ideal.Quotient.maximal_of_isField P
    ⟨(Ideal.Quotient.nontrivial_iff.mpr hP.ne_top).exists_pair_ne, mul_comm, fun {x} hx ↦ ?_⟩
  rcases Ideal.quotient_eq_zero_or_one_of_natCard_eq_two hP.ne_top hcard x with rfl | rfl
  · exact (hx rfl).elim
  · exact ⟨1, mul_one 1⟩

/-- Every positive-degree univariate polynomial over a Noetherian integral domain with infinitely
many maximal ideals is a sum of two irreducible polynomials of the same degree. -/
theorem exists_add_irreducible_natDegree_eq_of_infinite_maximals
    {A : Type u} [CommRing A] [IsDomain A] [IsNoetherianRing A]
    (hinf : { I : Ideal A | I.IsMaximal }.Infinite)
    (f : A[X]) (hf : 0 < f.natDegree) :
    ∃ g h : A[X],
      Irreducible g ∧ Irreducible h ∧
      g.natDegree = f.natDegree ∧ h.natDegree = f.natDegree ∧ f = g + h := by
  classical
  -- Step 1: Select two distinct maximal ideals `M₁ ≠ M₂` whose residue fields have cardinality ≠ 2
  let F₂ : Set (Ideal A) := { M : Ideal A | M.IsMaximal ∧ Nat.card (A ⧸ M) = 2 }
  have hF₂ : F₂.Finite := Ideal.finite_isMaximal_quotient_eq_fintwo A
  have hinf' : ({ I : Ideal A | I.IsMaximal } \ F₂).Infinite := hinf.sdiff hF₂
  obtain ⟨M₁, hM₁_mem⟩ := hinf'.nonempty
  obtain ⟨M₂, hM₂_mem⟩ := (hinf'.sdiff (Set.finite_singleton M₁)).nonempty
  have hM₁ : M₁.IsMaximal := hM₁_mem.1; have hM₂ : M₂.IsMaximal := hM₂_mem.1.1
  have hM₁₂ : M₂ ≠ M₁ := hM₂_mem.2
  have hnot : ¬ IsField A := fun hfld ↦ hM₁₂ (by
    have hbot : (⊥ : Ideal A).IsMaximal := Ring.isField_iff_maximal_bot.mp hfld
    exact (hbot.eq_of_le hM₂.ne_top bot_le).symm.trans (hbot.eq_of_le hM₁.ne_top bot_le))
  -- Step 2: Construct `bₘ` via CRT avoiding `M₁`, `M₂`, and all ideals in `F₂`
  obtain ⟨u₁, hu₁, hu₁_sub⟩ := exists_notMem_sub_notMem_of_isMaximal hM₁
    (fun h ↦ hM₁_mem.2 ⟨hM₁, h⟩) f.leadingCoeff
  obtain ⟨u₂, hu₂, hu₂_sub⟩ := exists_notMem_sub_notMem_of_isMaximal hM₂
    (fun h ↦ hM₂_mem.1.2 ⟨hM₂, h⟩) f.leadingCoeff
  let S_crt : Finset (Ideal A) := insert M₁ (insert M₂ hF₂.toFinset)
  have hS_max : ∀ P : S_crt, P.1.IsMaximal := by
    rintro ⟨P, hP⟩; simp only [S_crt, Finset.mem_insert, Set.Finite.mem_toFinset] at hP
    rcases hP with rfl | rfl | hPF₂ <;> [exact hM₁; exact hM₂; exact hPF₂.1]
  have h_pw : Pairwise (Function.onFun IsCoprime fun P : S_crt ↦ P.1) := fun P₁ P₂ hne ↦
    @Ideal.isCoprime_of_isMaximal _ _ _ _ (hS_max P₁) (hS_max P₂) (fun h ↦ hne (Subtype.ext h))
  let target : S_crt → A := fun P ↦ if P.1 = M₁ then u₁ else if P.1 = M₂ then u₂ else 1
  obtain ⟨bₘ, hbₘ_crt⟩ := Ideal.exists_forall_sub_mem_ideal h_pw target
  have hbₘ_u₁ : bₘ - u₁ ∈ M₁ := by simpa [target] using hbₘ_crt ⟨M₁, Finset.mem_insert_self M₁ _⟩
  have hbₘ_u₂ : bₘ - u₂ ∈ M₂ := by
    simpa [target, hM₁₂] using hbₘ_crt ⟨M₂, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩
  have hbₘ_M₁ : bₘ ∉ M₁ := fun h ↦ hu₁ (sub_sub_cancel bₘ u₁ ▸ M₁.sub_mem h hbₘ_u₁)
  have hsub_M₁ : f.leadingCoeff - bₘ ∉ M₁ :=
    fun h ↦ hu₁_sub (by convert M₁.add_mem h hbₘ_u₁ using 1; ring)
  have hbₘ_M₂ : bₘ ∉ M₂ := fun h ↦ hu₂ (sub_sub_cancel bₘ u₂ ▸ M₂.sub_mem h hbₘ_u₂)
  have hsub_M₂ : f.leadingCoeff - bₘ ∉ M₂ :=
    fun h ↦ hu₂_sub (by convert M₂.add_mem h hbₘ_u₂ using 1; ring)
  have hbₘ_F₂ : ∀ F ∈ F₂, bₘ ∉ F := fun F hF hbF ↦ by
    have hsub1 : bₘ - 1 ∈ F := by
      simpa [target, show F ≠ M₁ from fun h ↦ hM₁_mem.2 (h ▸ hF),
        show F ≠ M₂ from fun h ↦ hM₂_mem.1.2 (h ▸ hF)] using hbₘ_crt ⟨F,
          Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hF₂.mem_toFinset.mpr hF))⟩
    exact hF.1.ne_top ((Ideal.eq_top_iff_one F).mpr (sub_sub_cancel bₘ 1 ▸ F.sub_mem hbF hsub1))
  -- Step 3: Build `e₁ + e₂ = 1` and base constant term `z₀` for the Eisenstein conditions
  have hcop : IsCoprime M₁ M₂ := Ideal.isCoprime_of_isMaximal hM₁₂.symm
  obtain ⟨e₁, he₁, e₂, he₂, he₁₂⟩ :=
    Submodule.mem_sup.mp (show (1 : A) ∈ M₁ ⊔ M₂ by rw [hcop.sup_eq]; trivial)
  obtain ⟨u_sq, hu_sq, v_sq, hv_sq, huv_sq⟩ :=
    Submodule.mem_sup.mp (show (1 : A) ∈ M₁ ^ 2 ⊔ M₂ ^ 2 by rw [hcop.pow.sup_eq]; trivial)
  obtain ⟨x₀, hx₀M₁, hx₀sq⟩ :=
    Ideal.exists_mem_sdiff_sq_of_isNoetherianRing_of_isDomain_of_not_isField hnot hM₁
  obtain ⟨y₀, hy₀M₂, hy₀sq⟩ :=
    Ideal.exists_mem_sdiff_sq_of_isNoetherianRing_of_isDomain_of_not_isField hnot hM₂
  let z₀ : A := v_sq * x₀ + u_sq * (f.coeff 0 - y₀)
  have hz₀_M₁ : z₀ - x₀ ∈ M₁ ^ 2 := by
    rw [show z₀ - x₀ = u_sq * (f.coeff 0 - y₀ - x₀) by
      dsimp [z₀]; linear_combination x₀ * huv_sq]
    exact (M₁ ^ 2).mul_mem_right _ hu_sq
  have hz₀_M₂ : z₀ - (f.coeff 0 - y₀) ∈ M₂ ^ 2 := by
    rw [show z₀ - (f.coeff 0 - y₀) = v_sq * (x₀ - (f.coeff 0 - y₀)) by
      dsimp [z₀]; linear_combination (f.coeff 0 - y₀) * huv_sq]
    exact (M₂ ^ 2).mul_mem_right _ hv_sq
  -- Step 4: Shift `z₀` by `w ∈ M₁^2 ⊓ M₂^2` to avoid associated primes of `bₘ` and `aₘ - bₘ`
  have hS₁_fin : (associatedPrimes A (A ⧸ Ideal.span {bₘ})).Finite := associatedPrimes.finite A _
  have hS₂_fin : (associatedPrimes A (A ⧸ Ideal.span {f.leadingCoeff - bₘ})).Finite :=
    associatedPrimes.finite A _
  let S₁ := hS₁_fin.toFinset; let S₂ := hS₂_fin.toFinset
  have hprime_S : ∀ P ∈ S₁ ∪ S₂, P.IsPrime := fun P hP ↦ (Finset.mem_union.mp hP).elim
    (fun h ↦ (AssociatedPrimes.mem_iff.mp (hS₁_fin.mem_toFinset.mp h)).isPrime)
    (fun h ↦ (AssociatedPrimes.mem_iff.mp (hS₂_fin.mem_toFinset.mp h)).isPrime)
  have hnle_S : ∀ P ∈ S₁ ∪ S₂, ¬ M₁ ^ 2 ⊓ M₂ ^ 2 ≤ P := fun P hP hle ↦ by
    have hP_prime : P.IsPrime := hprime_S P hP
    have hmeq : ∀ M : Ideal A, M.IsMaximal → M ^ 2 ≤ P → P = M := fun M hM hMle ↦
      (hM.eq_of_le hP_prime.ne_top fun x hx ↦
        hP_prime.mem_of_pow_mem 2 (hMle (Ideal.pow_mem_pow hx 2))).symm
    have hP_eq : P = M₁ ∨ P = M₂ :=
      (hP_prime.mul_le.mp (Ideal.mul_le_inf.trans hle)).imp (hmeq M₁ hM₁) (hmeq M₂ hM₂)
    rcases Finset.mem_union.mp hP with h | h
    · have hbP := mem_of_mem_associatedPrimes_quotient_span (hS₁_fin.mem_toFinset.mp h)
      rcases hP_eq with rfl | rfl <;> [exact hbₘ_M₁ hbP; exact hbₘ_M₂ hbP]
    · have hsubP := mem_of_mem_associatedPrimes_quotient_span (hS₂_fin.mem_toFinset.mp h)
      rcases hP_eq with rfl | rfl <;> [exact hsub_M₁ hsubP; exact hsub_M₂ hsubP]
  have hcard_S : ∀ P ∈ S₁ ∩ S₂, Nat.card (A ⧸ P) ≠ 2 := fun P hP hc ↦ by
    have h1 := (Finset.mem_inter.mp hP).1
    exact hbₘ_F₂ P ⟨isMaximal_of_isPrime_of_natCard_eq_two
      (hprime_S P (Finset.mem_union_left S₂ h1)) hc, hc⟩
      (mem_of_mem_associatedPrimes_quotient_span (hS₁_fin.mem_toFinset.mp h1))
  obtain ⟨w, hwI, hw₁, hw₂⟩ := exists_mem_add_notMem_primes
    (M₁ ^ 2 ⊓ M₂ ^ 2) S₁ S₂ hprime_S hnle_S hcard_S z₀ (f.coeff 0)
  let b₀ := z₀ + w
  have hm₁ := (M₁ ^ 2).add_mem hz₀_M₁ hwI.1
  have hm₂ := (M₂ ^ 2).add_mem hz₀_M₂ hwI.2
  have hb₀_M₁sq : b₀ ∉ (M₁ ^ 2 : Ideal A) := fun h ↦ hx₀sq (by
    have hm := (M₁ ^ 2).sub_mem h hm₁
    rwa [show b₀ - (z₀ - x₀ + w) = x₀ by dsimp [b₀]; ring] at hm)
  have hb₀_M₁ : b₀ ∈ M₁ := by
    have hm := M₁.add_mem (Ideal.pow_le_self (by norm_num) hm₁) hx₀M₁
    rwa [show z₀ - x₀ + w + x₀ = b₀ by dsimp [b₀]; ring] at hm
  have hsub₀_M₂sq : f.coeff 0 - b₀ ∉ (M₂ ^ 2 : Ideal A) := fun h ↦ hy₀sq (by
    have hm := (M₂ ^ 2).add_mem h hm₂
    rwa [show f.coeff 0 - b₀ + (z₀ - (f.coeff 0 - y₀) + w) = y₀ by dsimp [b₀]; ring] at hm)
  have hsub₀_M₂ : f.coeff 0 - b₀ ∈ M₂ := by
    have hm := M₂.add_mem (Ideal.pow_le_self (by norm_num) ((M₂ ^ 2).neg_mem hm₂)) hy₀M₂
    rwa [show -(z₀ - (f.coeff 0 - y₀) + w) + y₀ = f.coeff 0 - b₀ by dsimp [b₀]; ring] at hm
  -- Step 5: Assemble Eisenstein polynomials `g` and `h` at `M₁` and `M₂` summing to `f`
  let m := f.natDegree; let f_mid := f - C f.leadingCoeff * X ^ m - C (f.coeff 0)
  let g := C bₘ * X ^ m + C e₁ * f_mid + C b₀
  let h := C (f.leadingCoeff - bₘ) * X ^ m + C e₂ * f_mid + C (f.coeff 0 - b₀)
  obtain ⟨hg_irr, hg_deg⟩ := irreducible_eisenstein_of_aux hM₁.isPrime hf hbₘ_M₁ hb₀_M₁ hb₀_M₁sq
    he₁ (isPrimitive_of_coeff_notMem_associatedPrimes (fun h0 ↦ hbₘ_M₁ (h0 ▸ M₁.zero_mem))
      fun P hP ↦ hw₁ P (hS₁_fin.mem_toFinset.mpr hP))
  obtain ⟨hh_irr, hh_deg⟩ := irreducible_eisenstein_of_aux hM₂.isPrime hf hsub_M₂ hsub₀_M₂
    hsub₀_M₂sq he₂ (isPrimitive_of_coeff_notMem_associatedPrimes
      (fun h0 ↦ hsub_M₂ (h0 ▸ M₂.zero_mem)) fun P hP ↦ hw₂ P (hS₂_fin.mem_toFinset.mpr hP))
  refine ⟨g, h, hg_irr, hh_irr, hg_deg, hh_deg, ?_⟩
  have hsum_e : C e₁ + C e₂ = (1 : A[X]) := by rw [← map_add, he₁₂, map_one]
  rw [show f = C f.leadingCoeff * X ^ m + (C e₁ + C e₂) * f_mid + C (f.coeff 0) by
    rw [hsum_e, one_mul]; simp only [f_mid]; ring]
  simp only [g, h, map_sub]; ring

private lemma exists_add_irreducible_of_natDegree_eq_zero
    {A : Type*} [CommRing A] [IsDomain A] {f : A[X]} (h0 : f.natDegree = 0) :
    ∃ g h : A[X], Irreducible g ∧ Irreducible h ∧ f = g + h := by
  refine ⟨X + f, -X, ?_, ?_, by ring⟩
  · rw [Polynomial.eq_C_of_natDegree_eq_zero h0, ← sub_neg_eq_add, ← map_neg]
    exact Polynomial.irreducible_X_sub_C (-f.coeff 0)
  · exact (Associated.irreducible_iff (⟨-1, by simp⟩ : Associated (X : A[X]) (-X))).mp
      Polynomial.irreducible_X

/-- Every univariate polynomial over a Noetherian commutative integral domain with infinitely
many maximal ideals is a sum of two irreducible polynomials. -/
theorem exists_add_irreducible_of_infinite_maximals
    {A : Type u} [CommRing A] [IsDomain A] [IsNoetherianRing A]
    (hinf : { I : Ideal A | I.IsMaximal }.Infinite) (f : A[X]) :
    ∃ g h : A[X], Irreducible g ∧ Irreducible h ∧ f = g + h := by
  rcases Nat.eq_zero_or_pos f.natDegree with h0 | hpos
  · exact exists_add_irreducible_of_natDegree_eq_zero h0
  · obtain ⟨g, h, hg, hh, _, _, hadd⟩ :=
      exists_add_irreducible_natDegree_eq_of_infinite_maximals hinf f hpos
    exact ⟨g, h, hg, hh, hadd⟩

end Polynomial

/-! ### 3. Multivariate additive irreducibility over arbitrary domains -/

namespace MvPolynomial

private lemma no_common_of_no_factor_fractionRing {S₀ : Type*} [CommRing S₀] [IsDomain S₀]
    {bₘ b₀ : Polynomial S₀} (hbₘ_unit : IsUnit bₘ.leadingCoeff)
    (hno_fac : ∀ q : Polynomial (FractionRing S₀), Irreducible q →
      q ∣ Polynomial.map (algebraMap S₀ (FractionRing S₀)) bₘ →
      ¬ q ∣ Polynomial.map (algebraMap S₀ (FractionRing S₀)) b₀) :
    ∀ r : Polynomial S₀, r ∣ bₘ → r ∣ b₀ → IsUnit r := by
  intro r hr_bₘ hr_b₀
  have hr_lc : IsUnit r.leadingCoeff := by
    obtain ⟨t, ht⟩ := hr_bₘ
    have hlc := congrArg Polynomial.leadingCoeff ht
    rw [Polynomial.leadingCoeff_mul] at hlc
    exact isUnit_of_dvd_unit ⟨t.leadingCoeff, hlc⟩ hbₘ_unit
  by_cases hr0 : r.natDegree = 0
  · rw [Polynomial.eq_C_of_natDegree_eq_zero hr0]
    exact (show r.coeff 0 = r.leadingCoeff by rw [Polynomial.leadingCoeff, hr0]) ▸
      hr_lc.map Polynomial.C
  · exfalso
    let K₀ := FractionRing S₀
    let ι₀ : Polynomial S₀ →+* Polynomial K₀ := Polynomial.mapRingHom (algebraMap S₀ K₀)
    have hinj : Function.Injective (algebraMap S₀ K₀) := IsFractionRing.injective S₀ K₀
    have hdeg_pos : 0 < (ι₀ r).natDegree := by
      change 0 < (r.map (algebraMap S₀ K₀)).natDegree
      rw [Polynomial.natDegree_map_eq_of_injective hinj]; exact Nat.pos_of_ne_zero hr0
    obtain ⟨q, hq_irr, hq_dvd⟩ := WfDvdMonoid.exists_irreducible_factor
      (fun hu ↦ hdeg_pos.ne' (Polynomial.natDegree_eq_zero_of_isUnit hu))
      (fun h0 ↦ hdeg_pos.ne' (by simp [h0]))
    exact hno_fac q hq_irr (hq_dvd.trans (map_dvd ι₀ hr_bₘ)) (hq_dvd.trans (map_dvd ι₀ hr_b₀))

private lemma exists_add_irreducible_polynomial_of_infinite
    {S₀ : Type*} [CommRing S₀] [IsDomain S₀] [Infinite S₀]
    (p : Polynomial (Polynomial S₀)) :
    ∃ g h : Polynomial (Polynomial S₀), Irreducible g ∧ Irreducible h ∧ p = g + h := by
  classical
  rcases Nat.eq_zero_or_pos p.natDegree with h0 | hp_deg
  · exact Polynomial.exists_add_irreducible_of_natDegree_eq_zero h0
  · -- Step 1: Choose `bₘ` monic with `-(aₘ - bₘ)` monic and both nonzero at `0` and `1`
    let m := p.natDegree; let aₘ := p.leadingCoeff; let a₀ := p.coeff 0
    obtain ⟨u₀, hu₀_mem⟩ := Infinite.exists_notMem_finset ({0, aₘ.eval 0} : Finset S₀)
    obtain ⟨u₁, hu₁_mem⟩ := Infinite.exists_notMem_finset ({0, aₘ.eval 1} : Finset S₀)
    obtain ⟨hu₀, hu₀_a⟩ : u₀ ≠ 0 ∧ u₀ ≠ aₘ.eval 0 := by simpa [not_or] using hu₀_mem
    obtain ⟨hu₁, hu₁_a⟩ : u₁ ≠ 0 ∧ u₁ ≠ aₘ.eval 1 := by simpa [not_or] using hu₁_mem
    let P₀ : Polynomial S₀ :=
      Polynomial.X ^ (aₘ.natDegree + 2) * (Polynomial.X - 1) * Polynomial.X
    let Q₀ : Polynomial S₀ :=
      Polynomial.C u₀ * (1 - Polynomial.X) + Polynomial.C u₁ * Polynomial.X
    let bₘ : Polynomial S₀ := P₀ + Q₀
    have hP₀_monic : P₀.Monic :=
      ((Polynomial.monic_X_pow _).mul (Polynomial.monic_X_sub_C 1)).mul Polynomial.monic_X
    have hP₀_deg : P₀.natDegree = aₘ.natDegree + 4 := by
      have hsub : (Polynomial.X - 1 : Polynomial S₀).Monic := by
        simpa using Polynomial.monic_X_sub_C (1 : S₀)
      rw [((Polynomial.monic_X_pow _).mul hsub).natDegree_mul Polynomial.monic_X,
        (Polynomial.monic_X_pow _).natDegree_mul hsub, Polynomial.natDegree_X_pow,
        show (Polynomial.X - 1 : Polynomial S₀).natDegree = 1 from by
          rw [← Polynomial.C_1, Polynomial.natDegree_X_sub_C], Polynomial.natDegree_X]
    have hQ₀_deg : Q₀.natDegree ≤ 1 := (Polynomial.natDegree_add_le _ _).trans (max_le
      ((Polynomial.natDegree_C_mul_le _ _).trans
        ((Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) (by simp))))
      ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)))
    have hadd_monic : ∀ R : Polynomial S₀, R.natDegree < P₀.natDegree → (P₀ + R).Monic :=
      fun R hR ↦ by
        rw [Polynomial.Monic, Polynomial.leadingCoeff,
          Polynomial.natDegree_add_eq_left_of_natDegree_lt hR, Polynomial.coeff_add,
          Polynomial.coeff_eq_zero_of_natDegree_lt hR, add_zero, ← Polynomial.leadingCoeff,
          hP₀_monic.leadingCoeff]
    have hbₘ_monic : bₘ.Monic := hadd_monic Q₀ (by omega)
    have hsubₘ_neg_monic : (-(aₘ - bₘ)).Monic := by
      rw [show -(aₘ - bₘ) = P₀ + (Q₀ - aₘ) by simp only [bₘ]; ring]
      have := Polynomial.natDegree_sub_le Q₀ aₘ; exact hadd_monic (Q₀ - aₘ) (by omega)
    have hsubₘ_unit : IsUnit (aₘ - bₘ).leadingCoeff := by
      have hlc := hsubₘ_neg_monic.leadingCoeff
      rw [Polynomial.leadingCoeff_neg] at hlc
      exact (neg_eq_iff_eq_neg.mp hlc).symm ▸ isUnit_one.neg
    have hbₘ_eval0 : bₘ.eval 0 = u₀ := by simp [bₘ, P₀, Q₀]
    have hbₘ_eval1 : bₘ.eval 1 = u₁ := by simp [bₘ, P₀, Q₀]
    have hsubₘ_eval0 : (aₘ - bₘ).eval 0 ≠ 0 := by
      simp only [Polynomial.eval_sub, hbₘ_eval0, sub_ne_zero]; exact hu₀_a.symm
    have hsubₘ_eval1 : (aₘ - bₘ).eval 1 ≠ 0 := by
      simp only [Polynomial.eval_sub, hbₘ_eval1, sub_ne_zero]; exact hu₁_a.symm
    -- Step 2: Avoid all prime factors of `bₘ` and `aₘ - bₘ` over `FractionRing S₀`
    let K₀ := FractionRing S₀
    let ι₀ : Polynomial S₀ →+* Polynomial K₀ := Polynomial.mapRingHom (algebraMap S₀ K₀)
    have hinj : Function.Injective (algebraMap S₀ K₀) := IsFractionRing.injective S₀ K₀
    have hι₀_inj : Function.Injective ι₀ := Polynomial.map_injective _ hinj
    have hbₘ_ne0 : ι₀ bₘ ≠ 0 := fun h ↦ hbₘ_monic.ne_zero (hι₀_inj (by simpa using h))
    have hsubₘ_ne0 : ι₀ (aₘ - bₘ) ≠ 0 := fun h ↦
      hsubₘ_neg_monic.ne_zero (neg_eq_zero.mp (hι₀_inj (by simpa using h)))
    let F₁ := (UniqueFactorizationMonoid.factors (ι₀ bₘ)).toFinset
    let F₂ := (UniqueFactorizationMonoid.factors (ι₀ (aₘ - bₘ))).toFinset
    have hno_X_1mX : ∀ (r : Polynomial S₀), r.eval 0 ≠ 0 → r.eval 1 ≠ 0 →
        ∀ q : Polynomial K₀, Prime q → q ∣ ι₀ r →
          ¬ (q ∣ ι₀ Polynomial.X) ∧ ¬ (q ∣ ι₀ (1 - Polynomial.X)) := fun r hr0 hr1 q hq hqr ↦ by
      refine ⟨fun hqX ↦ ?_, fun hq1mX ↦ ?_⟩
      · obtain ⟨t, ht⟩ := (hq.irreducible.dvd_symm Polynomial.irreducible_X
          (by simpa [ι₀] using hqX)).trans hqr
        have hev : (ι₀ r).eval 0 = 0 := by
          rw [ht, Polynomial.eval_mul, Polynomial.eval_X, zero_mul]
        have hr0' : r.coeff 0 ≠ 0 := fun h ↦ hr0 (by simp [Polynomial.eval, h])
        exact hr0' (hinj (by simpa [ι₀, Polynomial.eval_map] using hev))
      · have hirr1mX : Irreducible (1 - Polynomial.X : Polynomial K₀) :=
          (Associated.irreducible_iff (⟨-1, by simp [neg_sub]⟩ : Associated
            (Polynomial.X - Polynomial.C 1 : Polynomial K₀) (1 - Polynomial.X))).mp
            (Polynomial.irreducible_X_sub_C 1)
        obtain ⟨t, ht⟩ := (hq.irreducible.dvd_symm hirr1mX (by simpa [ι₀] using hq1mX)).trans hqr
        have hev : (ι₀ r).eval 1 = 0 := by
          rw [ht, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one,
            Polynomial.eval_X, sub_self, zero_mul]
        exact hr1 (hinj (by simpa [ι₀, Polynomial.eval_map] using hev))
    have huniq_div : ∀ (q t : Polynomial K₀) (f₀ : S₀ → Polynomial K₀), Prime q → ¬ q ∣ t →
        (∀ c₁ c₂ : S₀, f₀ c₁ - f₀ c₂ = t * Polynomial.C (algebraMap S₀ K₀ (c₁ - c₂))) →
        { c : S₀ | q ∣ f₀ c }.Subsingleton := fun q t f₀ hq hqt hdiff c₁ hc₁ c₂ hc₂ ↦ by
      have hqc : q ∣ Polynomial.C (algebraMap S₀ K₀ (c₁ - c₂)) :=
        (hq.dvd_or_dvd (hdiff c₁ c₂ ▸ dvd_sub hc₁ hc₂)).resolve_left hqt
      by_contra hne
      have hne0 : algebraMap S₀ K₀ (c₁ - c₂) ≠ 0 :=
        fun h ↦ hne (sub_eq_zero.mp (hinj (by simpa using h)))
      exact hq.not_isUnit (isUnit_of_dvd_unit hqc ((IsUnit.mk0 _ hne0).map Polynomial.C))
    let bad : Set S₀ := { -a₀.eval 0, a₀.eval 1 } ∪
      (⋃ q ∈ F₁,
        { c : S₀ | q ∣ ι₀ (Polynomial.X * (a₀ + (1 - Polynomial.X) * Polynomial.C c)) }) ∪
      (⋃ q ∈ F₂, { c : S₀ | q ∣ ι₀ ((1 - Polynomial.X) * (a₀ - Polynomial.X * Polynomial.C c)) })
    have hbad_fin : bad.Finite := by
      refine ((Set.finite_singleton _).union (Set.finite_singleton _)).union ?_ |>.union ?_
      · refine F₁.finite_toSet.biUnion fun q hq ↦ ?_
        have hqm := Multiset.mem_toFinset.mp hq
        have hqp := UniqueFactorizationMonoid.prime_of_factor q hqm
        have hq_no := hno_X_1mX bₘ (hbₘ_eval0 ▸ hu₀) (hbₘ_eval1 ▸ hu₁) q hqp
          (UniqueFactorizationMonoid.dvd_of_mem_factors hqm)
        refine Set.Subsingleton.finite fun c₁ hc₁ c₂ hc₂ ↦ huniq_div q (ι₀ (1 - Polynomial.X))
          (fun c ↦ ι₀ (a₀ + (1 - Polynomial.X) * Polynomial.C c)) hqp hq_no.2
          (fun x y ↦ by simp only [ι₀, Polynomial.coe_mapRingHom, map_add, map_mul, map_sub,
            map_one, Polynomial.map_X, Polynomial.map_C]; ring)
          ((hqp.dvd_or_dvd (by simpa [map_mul] using hc₁)).resolve_left hq_no.1)
          ((hqp.dvd_or_dvd (by simpa [map_mul] using hc₂)).resolve_left hq_no.1)
      · refine F₂.finite_toSet.biUnion fun q hq ↦ ?_
        have hqm := Multiset.mem_toFinset.mp hq
        have hqp := UniqueFactorizationMonoid.prime_of_factor q hqm
        have hq_no := hno_X_1mX (aₘ - bₘ) hsubₘ_eval0 hsubₘ_eval1 q hqp
          (UniqueFactorizationMonoid.dvd_of_mem_factors hqm)
        refine Set.Subsingleton.finite fun c₁ hc₁ c₂ hc₂ ↦ huniq_div q (-ι₀ Polynomial.X)
          (fun c ↦ ι₀ (a₀ - Polynomial.X * Polynomial.C c)) hqp (fun h ↦ hq_no.1 (dvd_neg.mp h))
          (fun x y ↦ by simp only [ι₀, Polynomial.coe_mapRingHom, map_mul, Polynomial.map_X,
            Polynomial.map_C, map_sub]; ring)
          ((hqp.dvd_or_dvd (by simpa [map_mul] using hc₁)).resolve_left hq_no.2)
          ((hqp.dvd_or_dvd (by simpa [map_mul] using hc₂)).resolve_left hq_no.2)
    obtain ⟨c, -, hc_bad⟩ := Set.infinite_univ.exists_notMem_finite hbad_fin
    have hc₀ : a₀.eval 0 + c ≠ 0 :=
      fun h ↦ hc_bad (Or.inl (Or.inl (Or.inl (eq_neg_of_add_eq_zero_right h))))
    have hc₁ : a₀.eval 1 - c ≠ 0 :=
      fun h ↦ hc_bad (Or.inl (Or.inl (Or.inr (sub_eq_zero.mp h).symm)))
    -- Step 3: Verify Eisenstein hypotheses at `(X)` and `(X - 1)` for `g` and `h`
    let b₀ := Polynomial.X * (a₀ + (1 - Polynomial.X) * Polynomial.C c)
    let p_mid := p - Polynomial.C aₘ * Polynomial.X ^ m - Polynomial.C a₀
    let g := Polynomial.C bₘ * Polynomial.X ^ m +
      Polynomial.C (Polynomial.X : Polynomial S₀) * p_mid + Polynomial.C b₀
    let h := Polynomial.C (aₘ - bₘ) * Polynomial.X ^ m +
      Polynomial.C (1 - Polynomial.X : Polynomial S₀) * p_mid + Polynomial.C (a₀ - b₀)
    have hP₁ : (Ideal.span ({Polynomial.X} : Set (Polynomial S₀))).IsPrime :=
      (Ideal.span_singleton_prime Polynomial.X_ne_zero).mpr Polynomial.prime_X
    have hP₂ : (Ideal.span ({Polynomial.X - 1} : Set (Polynomial S₀))).IsPrime :=
      (Ideal.span_singleton_prime (by simpa using Polynomial.X_sub_C_ne_zero (1 : S₀))).mpr
        (by simpa using Polynomial.prime_X_sub_C (1 : S₀))
    have hbₘ_nmem₁ : bₘ ∉ Ideal.span ({Polynomial.X} : Set (Polynomial S₀)) := fun hm ↦ by
      obtain ⟨t, ht⟩ := Ideal.mem_span_singleton.mp hm
      exact hu₀ (by rw [← hbₘ_eval0, ht, Polynomial.eval_mul, Polynomial.eval_X, zero_mul])
    have hb₀_nsq₁ : b₀ ∉ (Ideal.span ({Polynomial.X} : Set (Polynomial S₀))) ^ 2 := fun hm ↦ by
      rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton, sq] at hm
      obtain ⟨t, ht⟩ := (mul_dvd_mul_iff_left Polynomial.X_ne_zero).mp hm
      exact hc₀ (by simpa using congrArg (Polynomial.eval 0) ht)
    have hsubₘ_nmem₂ : aₘ - bₘ ∉ Ideal.span ({Polynomial.X - 1} : Set (Polynomial S₀)) :=
      fun hm ↦ by
        obtain ⟨t, ht⟩ := Ideal.mem_span_singleton.mp hm
        exact hsubₘ_eval1 (by rw [ht, Polynomial.eval_mul, Polynomial.eval_sub,
          Polynomial.eval_X, Polynomial.eval_one, sub_self, zero_mul])
    have ha₀_sub : a₀ - b₀ = (1 - Polynomial.X) * (a₀ - Polynomial.X * Polynomial.C c) := by
      simp only [b₀]; ring
    have hsub₀_nsq₂ :
        a₀ - b₀ ∉ (Ideal.span ({Polynomial.X - 1} : Set (Polynomial S₀))) ^ 2 := fun hm ↦ by
      rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton, sq, ha₀_sub,
        show (1 - Polynomial.X : Polynomial S₀) = -(Polynomial.X - 1) by ring, neg_mul] at hm
      obtain ⟨t, ht⟩ := (mul_dvd_mul_iff_left
        (by simpa using Polynomial.X_sub_C_ne_zero (1 : S₀))).mp (dvd_neg.mp hm)
      exact hc₁ (by simpa using congrArg (Polynomial.eval 1) ht)
    -- Step 4: Conclude irreducibility of `g` and `h` and `p = g + h`
    have hg_irr : Irreducible g := (Polynomial.irreducible_eisenstein_of_aux hP₁ hp_deg hbₘ_nmem₁
      (Ideal.mem_span_singleton.mpr (dvd_mul_right _ _)) hb₀_nsq₁ (Ideal.subset_span rfl)
      (no_common_of_no_factor_fractionRing (hbₘ_monic.leadingCoeff ▸ isUnit_one)
        fun q hq hqb hqb0 ↦ by
          obtain ⟨q', hq'm, hq'ass⟩ :=
            UniqueFactorizationMonoid.exists_mem_factors_of_dvd hbₘ_ne0 hq hqb
          exact hc_bad (Or.inl (Or.inr (Set.mem_biUnion (Multiset.mem_toFinset.mpr hq'm)
            (hq'ass.symm.dvd.trans hqb0)))))).1
    have hh_irr : Irreducible h :=
      (Polynomial.irreducible_eisenstein_of_aux hP₂ hp_deg hsubₘ_nmem₂
        (Ideal.mem_span_singleton.mpr ⟨-(a₀ - Polynomial.X * Polynomial.C c),
          by rw [ha₀_sub]; ring⟩)
        hsub₀_nsq₂ (Ideal.mem_span_singleton.mpr ⟨-1, by ring⟩)
        (no_common_of_no_factor_fractionRing hsubₘ_unit fun q hq hqb hqb0 ↦ by
          obtain ⟨q', hq'm, hq'ass⟩ :=
            UniqueFactorizationMonoid.exists_mem_factors_of_dvd hsubₘ_ne0 hq hqb
          rw [ha₀_sub] at hqb0
          exact hc_bad (Or.inr (Set.mem_biUnion (Multiset.mem_toFinset.mpr hq'm)
            (hq'ass.symm.dvd.trans hqb0))))).1
    refine ⟨g, h, hg_irr, hh_irr, ?_⟩
    have he1 : Polynomial.C (Polynomial.X : Polynomial S₀) +
        Polynomial.C (1 - Polynomial.X : Polynomial S₀) = 1 := by
      rw [← map_add, add_sub_cancel, map_one]
    rw [show p = Polynomial.C aₘ * Polynomial.X ^ m +
        (Polynomial.C (Polynomial.X : Polynomial S₀) +
          Polynomial.C (1 - Polynomial.X : Polynomial S₀)) * p_mid + Polynomial.C a₀ by
      rw [he1, one_mul]; simp only [p_mid, aₘ, a₀, m]; ring]
    simp only [g, h, map_sub]; ring

/-- Every multivariate polynomial in at least two variables over an arbitrary commutative
integral domain can be written as a sum of two irreducible polynomials. -/
theorem exists_add_irreducible {D : Type u} {ι : Type v}
    [CommRing D] [IsDomain D] [Nontrivial ι] (f : MvPolynomial ι D) :
    ∃ g h : MvPolynomial ι D, Irreducible g ∧ Irreducible h ∧ f = g + h := by
  classical
  obtain ⟨i, j, hij⟩ := exists_pair_ne ι
  let ι' := { k : ι // k ≠ j ∧ k ≠ i }
  let e_idx : Option (Option ι') ≃ ι :=
    { toFun := fun x ↦ match x with | none => j | some none => i | some (some k) => k.1
      invFun := fun k ↦ if hkj : k = j then none else
        if hki : k = i then some none else some (some ⟨k, hkj, hki⟩)
      left_inv := fun x ↦ match x with
        | none => by simp | some none => by simp [hij]
        | some (some ⟨k, hkj, hki⟩) => by simp [hkj, hki]
      right_inv := fun k ↦ by
        dsimp only; split_ifs <;> simp [*] }
  let S₀ := MvPolynomial ι' D
  let E : MvPolynomial ι D ≃+* Polynomial (Polynomial S₀) :=
    (MvPolynomial.renameEquiv D e_idx).symm.toRingEquiv.trans
      ((MvPolynomial.optionEquivLeft D (Option ι')).toRingEquiv.trans
        (Polynomial.mapEquiv (MvPolynomial.optionEquivLeft D ι').toRingEquiv))
  obtain ⟨g₁, h₁, hg₁, hh₁, hp⟩ : ∃ g h : Polynomial (Polynomial S₀),
      Irreducible g ∧ Irreducible h ∧ E f = g + h := by
    rcases finite_or_infinite S₀ with hfin | hinf
    · let _ : Fintype S₀ := Fintype.ofFinite S₀
      let _ : Field S₀ := Fintype.fieldOfDomain S₀
      have hjac : IsJacobsonRing S₀ := isJacobsonRing_iff_prime_eq.mpr fun P hP ↦ by
        have hbot := Ring.isField_iff_maximal_bot.mp (Field.toIsField S₀)
        rw [(hbot.eq_of_le hP.ne_top bot_le).symm]; exact Ideal.jacobson_eq_self_of_isMaximal
      exact Polynomial.exists_add_irreducible_of_infinite_maximals
        (Ideal.infinite_isMaximal_of_isJacobsonRing_of_not_isField fun hfld ↦ by
          obtain ⟨b, hb⟩ := hfld.mul_inv_cancel Polynomial.X_ne_zero
          exact Polynomial.not_isUnit_X_sub_C (0 : S₀)
            (by simpa using isUnit_iff_exists_inv.mpr ⟨b, hb⟩)) (E f)
    · exact exists_add_irreducible_polynomial_of_infinite (E f)
  refine ⟨E.symm g₁, E.symm h₁, (MulEquiv.irreducible_iff E.symm.toMulEquiv).mpr hg₁,
    (MulEquiv.irreducible_iff E.symm.toMulEquiv).mpr hh₁, ?_⟩
  rw [← map_add, ← hp, E.symm_apply_apply]

end MvPolynomial
