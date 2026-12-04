/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.RingTheory.Coprime.Basic

import Mathlib.Algebra.Polynomial.FieldDivision

/-!
# Monic Irreducible Power Factorizations over a Field

This module establishes pairwise coprimality of distinct monic irreducible polynomials over a field,
the structure of monic divisors of products of powers of monic irreducible polynomials, and the
exponent-wise divisibility and equality characterizations for finite products of powers of pairwise
coprime monic irreducible polynomials. All results are proved unconditionally under standard Lean
axioms.

## Main results

* `PaperLib.Polynomial.monic_prod_pow`, `PaperLib.Polynomial.natDegree_prod_pow`: monicity and
  natural degree of finite products of powers of monic polynomials over a commutative semiring.
* `PaperLib.Polynomial.isCoprime_pow_prod_erase`: coprimality of a power `f p ^ k` with the product
  of powers over the remaining indices of a pairwise coprime polynomial family.
* `PaperLib.Polynomial.isCoprime_of_monic_of_irreducible_of_ne`: distinct monic irreducible
  polynomials over a field are coprime.
* `PaperLib.Polynomial.pairwise_isCoprime_iff_injective`: pairwise coprimality of an indexed
  family of monic irreducible polynomials over a field is equivalent to injectivity.
* `PaperLib.Polynomial.exists_eq_pow_mul_of_monic_of_dvd_pow_mul`: any monic divisor of `f ^ m * B`
  for monic irreducible `f` factors as `f ^ r * q'` with `r ≤ m` and monic `q' ∣ B`.
* `PaperLib.Polynomial.exists_eq_prod_pow_of_monic_of_dvd_prod`,
  `PaperLib.Polynomial.exists_eq_univ_prod_pow_of_monic_of_dvd_prod`: any monic divisor of
  `∏ p ∈ s, f p ^ m p` factors as `∏ p ∈ s, f p ^ r p` with `r p ≤ m p`.
* `PaperLib.Polynomial.pow_dvd_pow_iff_le_of_monic_of_irreducible`: divisibility between powers of
  a monic irreducible polynomial reduces to exponent comparison.
* `PaperLib.Polynomial.prod_pow_dvd_prod_pow_iff`,
  `PaperLib.Polynomial.prod_pow_eq_prod_pow_iff`: divisibility and equality of finite products of
  powers of pairwise coprime monic irreducible polynomials reduce to exponent-wise order and
  equality.

## References

* [N. Jacobson, *Basic Algebra. I*][jacobson1974] (1974), W. H. Freeman and Co., San Francisco, CA,
  Ch. 2, Sections 2.13--2.15, MR356989.
* [N. Bourbaki, *Algebra. II. Chapters 4--7*][bourbaki1981] (1990), Elements of Mathematics, Ch. IV,
  §1, ISBN 3-540-19375-8, MR1080964.
* [S. Lang, *Algebra*][serge_lang_algebra] (2002), Graduate Texts in Mathematics, Ch. IV, Sections
  1--2, doi:10.1007/978-1-4613-0041-0, ISBN 978-0-387-95385-4.

## Tags

polynomial, monic, irreducible, coprime, unique factorization
-/

public section

open Polynomial

namespace PaperLib.Polynomial

section CommSemiring

variable {R : Type*} [CommSemiring R]

/-- A finite product of powers of monic polynomials over a commutative semiring is monic. -/
theorem monic_prod_pow {ι : Type*} {s : Finset ι} {f : ι → R[X]}
    (hf_monic : ∀ p ∈ s, (f p).Monic) (e : ι → ℕ) :
    (∏ p ∈ s, (f p) ^ (e p)).Monic :=
  monic_prod_of_monic s _ fun p hp ↦ (hf_monic p hp).pow (e p)

/-- The natural degree of a finite product `∏ p ∈ s, f p ^ e p` of powers of monic polynomials
equals `∑ p ∈ s, e p * (f p).natDegree`. -/
theorem natDegree_prod_pow {ι : Type*} (s : Finset ι) {f : ι → R[X]}
    (hf_monic : ∀ p ∈ s, (f p).Monic) (e : ι → ℕ) :
    (∏ p ∈ s, (f p) ^ (e p)).natDegree = ∑ p ∈ s, e p * (f p).natDegree := by
  rw [natDegree_prod_of_monic s _ fun p hp ↦ (hf_monic p hp).pow (e p)]
  exact Finset.sum_congr rfl fun p hp ↦ (hf_monic p hp).natDegree_pow (e p)

/-- If `f : ι → R[X]` is pairwise coprime over a commutative semiring, then any power `f p ^ k` is
coprime to the product `∏ i ∈ Finset.univ.erase p, f i ^ e i`. -/
theorem isCoprime_pow_prod_erase {ι : Type*} [Fintype ι] [DecidableEq ι] {f : ι → R[X]}
    (hcop : Pairwise fun i j ↦ IsCoprime (f i) (f j)) (p : ι) (k : ℕ) (e : ι → ℕ) :
    IsCoprime ((f p) ^ k) (∏ i ∈ Finset.univ.erase p, (f i) ^ (e i)) :=
  IsCoprime.prod_right fun _ hi ↦ (hcop (Finset.ne_of_mem_erase hi).symm).pow

end CommSemiring

section Field

variable {K : Type*} [Field K]

/-- Two distinct monic irreducible polynomials over a field `K` are coprime. -/
theorem isCoprime_of_monic_of_irreducible_of_ne {p q : K[X]} (hp_monic : p.Monic)
    (hq_monic : q.Monic) (hp_irr : Irreducible p) (hq_irr : Irreducible q) (hne : p ≠ q) :
    IsCoprime p q := by
  rw [hp_irr.coprime_iff_not_dvd]
  intro hdvd
  exact hne (eq_of_monic_of_associated hp_monic hq_monic (hp_irr.associated_of_dvd hq_irr hdvd))

/-- For an indexed family of monic irreducible polynomials over a field `K`, pairwise coprimality
is equivalent to injectivity of the family. -/
theorem pairwise_isCoprime_iff_injective {ι : Type*} {f : ι → K[X]}
    (hf_monic : ∀ i, (f i).Monic) (hf_irr : ∀ i, Irreducible (f i)) :
    Pairwise (fun i j ↦ IsCoprime (f i) (f j)) ↔ Function.Injective f := by
  refine ⟨fun hpair i j hij ↦ ?_, fun hinj i j hne ↦ ?_⟩
  · by_contra hne
    have hcop : IsCoprime (f i) (f j) := hpair hne
    rw [← hij] at hcop
    exact (hf_irr i).not_isUnit (isCoprime_self.mp hcop)
  · exact isCoprime_of_monic_of_irreducible_of_ne (hf_monic i) (hf_monic j)
      (hf_irr i) (hf_irr j) (hinj.ne hne)

/-- If `f : K[X]` is monic and irreducible and `q : K[X]` is a monic polynomial dividing
`f ^ m * B`, then `q = f ^ r * q'` for some `r ≤ m` and some monic divisor `q' ∣ B`. -/
theorem exists_eq_pow_mul_of_monic_of_dvd_pow_mul {f B q : K[X]} {m : ℕ}
    (hf_monic : f.Monic) (hf_irr : Irreducible f) (hq_monic : q.Monic) (hdvd : q ∣ f ^ m * B) :
    ∃ r ≤ m, ∃ q' : K[X], q'.Monic ∧ q' ∣ B ∧ q = f ^ r * q' := by
  induction m generalizing q with
  | zero =>
    rw [pow_zero, one_mul] at hdvd
    exact ⟨0, le_rfl, q, hq_monic, hdvd, (one_mul q).symm⟩
  | succ m ih =>
    rw [pow_succ', mul_assoc] at hdvd
    rcases hf_irr.isCoprime_or_dvd q with hcop | ⟨q₁, rfl⟩
    · obtain ⟨r, hr, q', hq'_monic, hq'_dvd, hq_eq⟩ :=
        ih hq_monic (hcop.symm.dvd_of_dvd_mul_left hdvd)
      exact ⟨r, Nat.le_succ_of_le hr, q', hq'_monic, hq'_dvd, hq_eq⟩
    · have hq₁_monic : q₁.Monic := Monic.of_mul_monic_left hf_monic hq_monic
      have hq₁_dvd : q₁ ∣ f ^ m * B := (mul_dvd_mul_iff_left hf_monic.ne_zero).mp hdvd
      obtain ⟨r, hr, q', hq'_monic, hq'_dvd, hq₁_eq⟩ := ih hq₁_monic hq₁_dvd
      refine ⟨r + 1, Nat.succ_le_succ hr, q', hq'_monic, hq'_dvd, ?_⟩
      rw [hq₁_eq, pow_succ', mul_assoc]

/-- Any monic divisor `Q` of a product `∏ p ∈ s, f p ^ m p` of powers of monic irreducible
polynomials over a field `K` factors as `∏ p ∈ s, f p ^ r p` with `r p ≤ m p` for all `p ∈ s`. -/
theorem exists_eq_prod_pow_of_monic_of_dvd_prod {ι : Type*} (s : Finset ι)
    {f : ι → K[X]} {m : ι → ℕ} (hf_monic : ∀ p ∈ s, (f p).Monic)
    (hf_irr : ∀ p ∈ s, Irreducible (f p)) {Q : K[X]} (hQ_monic : Q.Monic)
    (hdvd : Q ∣ ∏ p ∈ s, (f p) ^ (m p)) :
    ∃ r : ι → ℕ, (∀ p ∈ s, r p ≤ m p) ∧ Q = ∏ p ∈ s, (f p) ^ (r p) := by
  classical
  induction s using Finset.induction generalizing Q with
  | empty =>
    rw [Finset.prod_empty] at hdvd
    have hQ1 : Q = 1 := hQ_monic.eq_one_of_isUnit (isUnit_of_dvd_one hdvd)
    exact ⟨fun _ ↦ 0, fun _ h ↦ False.elim (Finset.notMem_empty _ h), by simp [hQ1]⟩
  | insert a s ha ih =>
    rw [Finset.prod_insert ha] at hdvd
    have ha_monic : (f a).Monic := hf_monic a (Finset.mem_insert_self a s)
    have ha_irr : Irreducible (f a) := hf_irr a (Finset.mem_insert_self a s)
    obtain ⟨ra, hra, Q', hQ'_monic, hQ'_dvd, rfl⟩ :=
      exists_eq_pow_mul_of_monic_of_dvd_pow_mul ha_monic ha_irr hQ_monic hdvd
    obtain ⟨r, hr, hQ'_eq⟩ := ih (fun p hp ↦ hf_monic p (Finset.mem_insert_of_mem hp))
      (fun p hp ↦ hf_irr p (Finset.mem_insert_of_mem hp)) hQ'_monic hQ'_dvd
    refine ⟨Function.update r a ra, ?_, ?_⟩
    · intro p hp
      rcases Finset.mem_insert.mp hp with rfl | hp
      · simpa only [Function.update_self] using hra
      · have hpa : p ≠ a := fun h ↦ ha (h ▸ hp)
        rw [Function.update_of_ne hpa]
        exact hr p hp
    · rw [Finset.prod_insert ha, Function.update_self, hQ'_eq]
      congr 1
      refine Finset.prod_congr rfl fun p hp ↦ ?_
      have hpa : p ≠ a := fun h ↦ ha (h ▸ hp)
      rw [Function.update_of_ne hpa]

/-- Any monic divisor `Q` of `∏ p : ι, f p ^ m p` over a finite index type `ι` factors as
`∏ p : ι, f p ^ r p` with `r p ≤ m p` for all `p`. -/
theorem exists_eq_univ_prod_pow_of_monic_of_dvd_prod {ι : Type*} [Fintype ι]
    {f : ι → K[X]} {m : ι → ℕ} (hf_monic : ∀ p, (f p).Monic) (hf_irr : ∀ p, Irreducible (f p))
    {Q : K[X]} (hQ_monic : Q.Monic) (hdvd : Q ∣ ∏ p : ι, (f p) ^ (m p)) :
    ∃ r : ι → ℕ, (∀ p, r p ≤ m p) ∧ Q = ∏ p : ι, (f p) ^ (r p) := by
  obtain ⟨r, hr, hQ⟩ := exists_eq_prod_pow_of_monic_of_dvd_prod Finset.univ
    (fun p _ ↦ hf_monic p) (fun p _ ↦ hf_irr p) hQ_monic hdvd
  exact ⟨r, fun p ↦ hr p (Finset.mem_univ p), hQ⟩

/-- For a monic irreducible polynomial `f : K[X]`, `f ^ r₁ ∣ f ^ r₂` if and only if `r₁ ≤ r₂`. -/
theorem pow_dvd_pow_iff_le_of_monic_of_irreducible {f : K[X]} (hf_monic : f.Monic)
    (hf_irr : Irreducible f) {r₁ r₂ : ℕ} :
    f ^ r₁ ∣ f ^ r₂ ↔ r₁ ≤ r₂ :=
  pow_dvd_pow_iff hf_monic.ne_zero hf_irr.not_isUnit

/-- For a family `f : ι → K[X]` of pairwise coprime monic irreducible polynomials, a product
`∏ p : ι, f p ^ r₁ p` divides `∏ p : ι, f p ^ r₂ p` if and only if `r₁ p ≤ r₂ p` for all `p`. -/
theorem prod_pow_dvd_prod_pow_iff {ι : Type*} [Fintype ι] {f : ι → K[X]}
    (hf_monic : ∀ p, (f p).Monic) (hf_irr : ∀ p, Irreducible (f p))
    (hcop : Pairwise fun i j ↦ IsCoprime (f i) (f j)) (r₁ r₂ : ι → ℕ) :
    (∏ p : ι, (f p) ^ (r₁ p)) ∣ (∏ p : ι, (f p) ^ (r₂ p)) ↔ ∀ p : ι, r₁ p ≤ r₂ p := by
  classical
  constructor
  · intro hdvd p
    have hdvd_p : (f p) ^ (r₁ p) ∣ ∏ i : ι, (f i) ^ (r₂ i) :=
      (Finset.dvd_prod_of_mem _ (Finset.mem_univ p)).trans hdvd
    rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ (f i) ^ (r₂ i))
      (Finset.mem_univ p)] at hdvd_p
    have hdvd_pow : (f p) ^ (r₁ p) ∣ (f p) ^ (r₂ p) :=
      (isCoprime_pow_prod_erase hcop p (r₁ p) r₂).dvd_of_dvd_mul_right hdvd_p
    exact (pow_dvd_pow_iff_le_of_monic_of_irreducible (hf_monic p) (hf_irr p)).mp hdvd_pow
  · intro hle
    exact Finset.prod_dvd_prod_of_dvd _ _ fun p _ ↦ pow_dvd_pow (f p) (hle p)

/-- For a family `f : ι → K[X]` of pairwise coprime monic irreducible polynomials, two products
`∏ p : ι, f p ^ r₁ p` and `∏ p : ι, f p ^ r₂ p` are equal if and only if `r₁ = r₂`. -/
theorem prod_pow_eq_prod_pow_iff {ι : Type*} [Fintype ι] {f : ι → K[X]}
    (hf_monic : ∀ p, (f p).Monic) (hf_irr : ∀ p, Irreducible (f p))
    (hcop : Pairwise fun i j ↦ IsCoprime (f i) (f j)) (r₁ r₂ : ι → ℕ) :
    (∏ p : ι, (f p) ^ (r₁ p)) = (∏ p : ι, (f p) ^ (r₂ p)) ↔ r₁ = r₂ := by
  constructor
  · intro heq
    have hle₁ : ∀ p, r₁ p ≤ r₂ p :=
      (prod_pow_dvd_prod_pow_iff hf_monic hf_irr hcop r₁ r₂).mp (heq ▸ dvd_rfl)
    have hle₂ : ∀ p, r₂ p ≤ r₁ p :=
      (prod_pow_dvd_prod_pow_iff hf_monic hf_irr hcop r₂ r₁).mp (heq ▸ dvd_rfl)
    ext p
    exact le_antisymm (hle₁ p) (hle₂ p)
  · rintro rfl
    rfl

-- Non-vacuity benchmark: `X` and `X - C 1` in `ℚ[X]` are distinct monic irreducible polynomials,
-- hence pairwise coprime, with exponent-wise divisibility and non-divisibility on power products.
example :
    let f : Bool → ℚ[X] := fun b ↦ if b then X else X - C 1
    Pairwise (fun i j ↦ IsCoprime (f i) (f j)) ∧
      ((∏ i : Bool, f i ^ (if i then 2 else 1)) ∣ (∏ i : Bool, f i ^ (if i then 3 else 1))) ∧
      ¬ ((∏ i : Bool, f i ^ (if i then 2 else 1)) ∣ (∏ i : Bool, f i ^ (if i then 1 else 2))) := by
  let f : Bool → ℚ[X] := fun b ↦ if b then X else X - C 1
  have hf_monic : ∀ b, (f b).Monic := fun b ↦ by
    cases b
    · exact monic_X_sub_C (1 : ℚ)
    · exact monic_X
  have hf_irr : ∀ b, Irreducible (f b) := fun b ↦ by
    cases b
    · exact irreducible_X_sub_C (1 : ℚ)
    · exact irreducible_X
  have hinj : Function.Injective f := fun a b hab ↦ by
    cases a <;> cases b
    · rfl
    · have h0 := congrArg (fun p : ℚ[X] ↦ p.eval 0) hab
      simp [f] at h0
    · have h0 := congrArg (fun p : ℚ[X] ↦ p.eval 0) hab
      simp [f] at h0
    · rfl
  have hcop : Pairwise (fun i j ↦ IsCoprime (f i) (f j)) :=
    (pairwise_isCoprime_iff_injective hf_monic hf_irr).mpr hinj
  refine ⟨hcop, ?_, ?_⟩
  · exact (prod_pow_dvd_prod_pow_iff hf_monic hf_irr hcop _ _).mpr fun b ↦ by
      cases b <;> decide
  · rw [prod_pow_dvd_prod_pow_iff hf_monic hf_irr hcop]
    intro h
    have htrue := h true
    simp at htrue

end Field

end PaperLib.Polynomial
