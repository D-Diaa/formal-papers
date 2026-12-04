module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.SpecificGroups.Cyclic

import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Powerset
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.GroupTheory.Exponent
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.LinearAlgebra.Vandermonde
import TauCeti.FieldTheory.Finite.RootsOfUnity

/-!
# Snevily's Sum-Distinct Matching Theorem in Odd-Order Abelian Groups

Given a finite abelian group `G` of odd order and subsets `A, B : Finset G` of equal cardinality
`#A = #B`, Snevily (1999) conjectured that there exists a bijection `f` from `A` onto `B` whose
pairwise sums `a ↦ a + f a` are injective on `A`. Alon (2000) established the prime-order cyclic
case via the Combinatorial Nullstellensatz; Feng, Sun, and Xiang (2002) and Harcos, Károlyi, and
Rónyai (2003) proved the general odd-order cyclic case via Vandermonde determinants in
characteristic two; and Arsovski (2011) resolved the conjecture for arbitrary finite abelian groups
of odd order.

This module provides (all under standard Lean axioms):

1. **Base cases and odd-cyclic theorems**:
   - `Finset.exists_bijOn_injOn_add_of_card_le_one`: empty and singleton subsets `#A ≤ 1` in any
     additive commutative group.
   - `Finset.exists_bijOn_injOn_add_univ_of_odd_card`: the full-group case `A = B = Finset.univ`
     in any odd-order finite abelian group via the doubling bijection `a ↦ a + a`.
   - `Finset.exists_bijOn_injOn_add_zmod_of_odd` and
     `Finset.exists_bijOn_injOn_add_of_isAddCyclic_of_odd_card`: Snevily's theorem for `ZMod n`
     (`Odd n`) and every finite additive cyclic group of odd order, proved by embedding into the
     multiplicative group of `GaloisField 2 (Nat.totient n)` and evaluating the
     permanent-determinant sum of Vandermonde matrices in characteristic `2`.
2. **Hypothesis-sharpness counterexample**:
   - `Finset.not_exists_bijOn_injOn_add_univ_zmod_two_mul`: refutation of sum-distinct matching on
     `A = B = Finset.univ` in every nontrivial even cyclic group `ZMod (2 * k)` (`1 ≤ k`).
3. **General odd-order abelian theorem and corollaries**:
   - `Finset.exists_bijOn_injOn_add_of_odd_card`: Snevily's conjecture / Arsovski's (2011) theorem
     for arbitrary finite abelian groups of odd order, proved unconditionally by polynomial-matrix
     nonvanishing and character-minor extraction over `GaloisField 2 (Nat.totient (card G))`.
   - `Finset.exists_equiv_inj_add_of_odd_card` and
     `Finset.exists_numbering_inj_add_of_odd_card`: bundled subtype equivalence `A ≃ B` and `Fin m`-
     indexed sum-distinct numbering forms.

## Main declarations

* `Finset.exists_bijOn_injOn_add_of_card_le_one`: base case for `#A ≤ 1`.
* `Finset.exists_bijOn_injOn_add_univ_of_odd_card`: full-group odd-order base case.
* `Finset.exists_bijOn_injOn_add_zmod_of_odd`: odd-modulus `ZMod n` theorem.
* `Finset.exists_bijOn_injOn_add_of_isAddCyclic_of_odd_card`: odd-order cyclic group theorem.
* `Finset.not_exists_bijOn_injOn_add_univ_zmod_two_mul`: even cyclic group obstruction.
* `Finset.exists_bijOn_injOn_add_of_odd_card`: general odd-abelian sum-distinct matching theorem.
* `Finset.exists_equiv_inj_add_of_odd_card`: subtype equivalence corollary.
* `Finset.exists_numbering_inj_add_of_odd_card`: `Fin m`-enumeration numbering corollary.
-/

public section

namespace Finset

section BaseCasesAndSharpness

/-- Extending a subtype equivalence `e : A ≃ B` with injective pairwise sums `a ↦ a + e a` by `0`
outside `A` produces a total map `f : G → G` bijective from `A` onto `B` with `a ↦ a + f a`
injective on `A`. -/
private lemma exists_bijOn_injOn_add_of_equiv {G : Type*} [AddCommGroup G]
    {A B : Finset G} (e : A ≃ B)
    (he : Function.Injective (fun a : A ↦ (a : G) + (e a : G))) :
    ∃ f : G → G, Set.BijOn f (A : Set G) (B : Set G) ∧
      Set.InjOn (fun a ↦ a + f a) (A : Set G) := by
  classical
  let f : G → G := fun g ↦ if hg : g ∈ A then (e ⟨g, hg⟩ : G) else 0
  have hf_apply : ∀ (g : G) (hg : g ∈ A), f g = (e ⟨g, hg⟩ : G) := fun g hg ↦ by
    simp [f, hg]
  refine ⟨f, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro g hg
    have hgA : g ∈ A := Finset.mem_coe.mp hg
    rw [hf_apply g hgA, Finset.mem_coe]
    exact (e ⟨g, hgA⟩).2
  · intro g₁ hg₁ g₂ hg₂ hfg
    have hg₁A : g₁ ∈ A := Finset.mem_coe.mp hg₁
    have hg₂A : g₂ ∈ A := Finset.mem_coe.mp hg₂
    rw [hf_apply g₁ hg₁A, hf_apply g₂ hg₂A] at hfg
    exact congrArg Subtype.val (e.injective (Subtype.ext hfg))
  · intro b hb
    have hbB : b ∈ B := Finset.mem_coe.mp hb
    let a : A := e.symm ⟨b, hbB⟩
    refine ⟨(a : G), Finset.mem_coe.mpr a.2, ?_⟩
    rw [hf_apply (a : G) a.2]
    simp [a]
  · intro g₁ hg₁ g₂ hg₂ hsum
    have hg₁A : g₁ ∈ A := Finset.mem_coe.mp hg₁
    have hg₂A : g₂ ∈ A := Finset.mem_coe.mp hg₂
    dsimp only at hsum
    rw [hf_apply g₁ hg₁A, hf_apply g₂ hg₂A] at hsum
    exact congrArg Subtype.val (@he ⟨g₁, hg₁A⟩ ⟨g₂, hg₂A⟩ hsum)

/-- **Small-subset base case**: for any additive commutative group `G` and finite subsets
`A, B : Finset G` with `#A = #B` and `#A ≤ 1`, there exists `f : G → G` mapping `A` bijectively
onto `B` such that `a ↦ a + f a` is injective on `A`. -/
theorem exists_bijOn_injOn_add_of_card_le_one {G : Type*} [AddCommGroup G]
    (A B : Finset G) (hAB : #A = #B) (hA : #A ≤ 1) :
    ∃ f : G → G, Set.BijOn f (A : Set G) (B : Set G) ∧
      Set.InjOn (fun a ↦ a + f a) (A : Set G) := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hA with h0 | h1
  · have hA0 : A = ∅ := Finset.card_eq_zero.mp h0
    have hB0 : B = ∅ := Finset.card_eq_zero.mp (hAB.symm.trans h0)
    subst hA0 hB0
    exact ⟨fun _ ↦ 0, by simp [Set.BijOn, Set.MapsTo, Set.InjOn, Set.SurjOn],
      by simp [Set.InjOn]⟩
  · obtain ⟨a₀, rfl⟩ := Finset.card_eq_one.mp h1
    obtain ⟨b₀, rfl⟩ := Finset.card_eq_one.mp (hAB.symm.trans h1)
    exact ⟨fun _ ↦ b₀, by simp [Set.BijOn, Set.MapsTo, Set.InjOn, Set.SurjOn],
      by simp [Set.InjOn]⟩

/-- **Full-group odd-order base case**: in any finite abelian group `G` of odd cardinality, the
identity map `f = id` bijects `Finset.univ` onto itself with `a ↦ a + f a` injective. -/
theorem exists_bijOn_injOn_add_univ_of_odd_card {G : Type*} [AddCommGroup G] [Fintype G]
    (hodd : Odd (Fintype.card G)) :
    ∃ f : G → G,
      Set.BijOn f (↑(Finset.univ : Finset G) : Set G) (↑(Finset.univ : Finset G) : Set G) ∧
      Set.InjOn (fun a ↦ a + f a) (↑(Finset.univ : Finset G) : Set G) := by
  refine ⟨id, ?_, ?_⟩
  · rw [Finset.coe_univ]
    exact Set.bijOn_id Set.univ
  · intro a _ b _ hab
    dsimp only [id] at hab
    obtain ⟨k, hk⟩ := hodd
    have htwo : (2 : ℕ) • (a - b) = 0 := by
      rw [two_nsmul, sub_add_sub_comm, hab, sub_self]
    have hcard : Fintype.card G • (a - b) = 0 := card_nsmul_eq_zero
    rw [hk, add_nsmul, one_nsmul, mul_nsmul, htwo, nsmul_zero, zero_add] at hcard
    exact sub_eq_zero.mp hcard

/-- **Even-order cyclic obstruction**: in every nontrivial even cyclic group `ZMod (2 * k)` with
`k ≠ 0`, there is no bijection `f` of `Finset.univ` onto itself for which `a ↦ a + f a` is
injective on `Finset.univ`. -/
theorem not_exists_bijOn_injOn_add_univ_zmod_two_mul {k : ℕ} [NeZero k] :
    ¬ ∃ f : ZMod (2 * k) → ZMod (2 * k),
      Set.BijOn f (↑(Finset.univ : Finset (ZMod (2 * k))) : Set (ZMod (2 * k)))
        (↑(Finset.univ : Finset (ZMod (2 * k))) : Set (ZMod (2 * k))) ∧
      Set.InjOn (fun a ↦ a + f a)
        (↑(Finset.univ : Finset (ZMod (2 * k))) : Set (ZMod (2 * k))) := by
  have hk : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr (NeZero.ne k)
  rintro ⟨f, hf_bij, hf_inj⟩
  rw [Finset.coe_univ] at hf_bij hf_inj
  have hf : Function.Bijective f := Set.bijOn_univ.mp hf_bij
  let g : ZMod (2 * k) → ZMod (2 * k) := fun a ↦ a + f a
  have hg : Function.Bijective g := Finite.injective_iff_bijective.mp (Set.injOn_univ.mp hf_inj)
  have hsum_g : ∑ a : ZMod (2 * k), g a = ∑ b : ZMod (2 * k), b :=
    Fintype.sum_bijective g hg _ _ (fun _ ↦ rfl)
  have hsum_f : ∑ a : ZMod (2 * k), f a = ∑ b : ZMod (2 * k), b :=
    Fintype.sum_bijective f hf _ _ (fun _ ↦ rfl)
  have hsum_zero : ∑ b : ZMod (2 * k), b = 0 := by
    have hsplit : ∑ a : ZMod (2 * k), g a =
        (∑ b : ZMod (2 * k), b) + ∑ b : ZMod (2 * k), b := by
      simp only [g, Finset.sum_add_distrib, hsum_f]
    rw [hsum_g] at hsplit
    simpa using hsplit
  let φ : Fin (2 * k) → ZMod (2 * k) := fun i ↦ (i.val : ZMod (2 * k))
  have hφ_inj : Function.Injective φ := by
    intro i j hij
    apply Fin.ext
    have hval := congrArg ZMod.val hij
    simpa only [φ, ZMod.val_natCast, Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] using hval
  have hφ_bij : Function.Bijective φ := by
    refine (Fintype.bijective_iff_injective_and_card φ).mpr ⟨hφ_inj, ?_⟩
    rw [Fintype.card_fin, ZMod.card]
  have hsum_range : ∑ b : ZMod (2 * k), b =
      ((∑ i ∈ Finset.range (2 * k), i : ℕ) : ZMod (2 * k)) := by
    rw [← Fintype.sum_bijective φ hφ_bij _ _ (fun _ ↦ rfl)]
    simp only [φ, Fin.sum_univ_eq_sum_range, Nat.cast_sum]
  have hgauss : ∑ i ∈ Finset.range (2 * k), i = k * (2 * k - 1) := by
    rw [Finset.sum_range_id]
    have heven : 2 * k * (2 * k - 1) = (k * (2 * k - 1)) * 2 := by ring
    rw [heven, Nat.mul_div_cancel _ (by omega)]
  have hk_cast : (k : ZMod (2 * k)) = 0 := by
    have hmul : k * (2 * k - 1) + k = (2 * k) * k := by
      cases k with
      | zero => omega
      | succ m =>
        have hsub : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
        rw [hsub]
        ring
    have hcast := congrArg (Nat.cast (R := ZMod (2 * k))) hmul
    rw [Nat.cast_add, ← hgauss, ← hsum_range, hsum_zero, zero_add, Nat.cast_mul,
      ZMod.natCast_self, zero_mul] at hcast
    exact hcast
  have hdvd : 2 * k ∣ k := (ZMod.natCast_eq_zero_iff k (2 * k)).mp hk_cast
  have hle : 2 * k ≤ k := Nat.le_of_dvd (by omega) hdvd
  omega

end BaseCasesAndSharpness

section OddCyclicCharacteristicTwo

/-- Over any commutative ring of characteristic `2`, all permutation signs equal `1`, so the
determinant of a Vandermonde matrix equals the unsigned sum over permutations. -/
private lemma det_vandermonde_eq_sum_perm_of_char_two {K : Type*} [CommRing K] [CharP K 2]
    {m : ℕ} (v : Fin m → K) :
    (Matrix.vandermonde v).det =
      ∑ τ : Equiv.Perm (Fin m), ∏ i : Fin m, v i ^ (τ i : ℕ) := by
  have h2 : (2 : K) = 0 := CharP.cast_eq_zero K 2
  have hneg : ∀ z : K, -z = z := fun z ↦ by
    rw [neg_eq_iff_add_eq_zero, ← two_mul, h2, zero_mul]
  rw [← Matrix.det_transpose, Matrix.det_apply]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  have hprod : (∏ i : Fin m, (Matrix.vandermonde v).transpose (τ i) i) =
      ∏ i : Fin m, v i ^ (τ i : ℕ) := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Matrix.transpose_apply, Matrix.vandermonde_apply]
  rw [hprod]
  rcases Int.units_eq_one_or τ.sign with hsign | hsign
  · rw [hsign, one_smul]
  · rw [hsign, Units.neg_smul, one_smul, hneg]

/-- Characteristic-`2` permanent-determinant identity for componentwise products of Vandermonde
nodes: summing `det (vandermonde (k ↦ x (σ k) * y k))` over all permutations `σ` factors as
`det (vandermonde x) * det (vandermonde y)`. -/
private lemma sum_perm_det_vandermonde_mul_of_char_two {K : Type*} [CommRing K] [CharP K 2]
    {m : ℕ} (x y : Fin m → K) :
    (∑ σ : Equiv.Perm (Fin m), (Matrix.vandermonde (fun k ↦ x (σ k) * y k)).det) =
      (Matrix.vandermonde x).det * (Matrix.vandermonde y).det := by
  simp_rw [det_vandermonde_eq_sum_perm_of_char_two, mul_pow, Finset.prod_mul_distrib]
  rw [Finset.sum_comm]
  have hinner : ∀ τ : Equiv.Perm (Fin m),
      (∑ σ : Equiv.Perm (Fin m), ∏ i : Fin m, x (σ i) ^ (τ i : ℕ)) =
        ∑ ν : Equiv.Perm (Fin m), ∏ s : Fin m, x s ^ (ν s : ℕ) := by
    intro τ
    let e : Equiv.Perm (Fin m) ≃ Equiv.Perm (Fin m) :=
      (Equiv.mulRight τ⁻¹).trans (Equiv.inv (Equiv.Perm (Fin m)))
    refine Fintype.sum_equiv e _ _ fun σ ↦ ?_
    have hstep1 : (∏ i : Fin m, x (σ i) ^ (τ i : ℕ)) =
        ∏ r : Fin m, x ((σ * τ⁻¹) r) ^ (r : ℕ) :=
      Fintype.prod_equiv τ _ _ fun i ↦ by simp
    have hstep2 : (∏ r : Fin m, x ((σ * τ⁻¹) r) ^ (r : ℕ)) =
        ∏ s : Fin m, x s ^ ((e σ) s : ℕ) :=
      Fintype.prod_equiv (σ * τ⁻¹) _ _ fun r ↦ by
        have happ : (e σ) ((σ * τ⁻¹) r) = r := (σ * τ⁻¹).symm_apply_apply r
        rw [happ]
    exact hstep1.trans hstep2
  calc
    (∑ τ : Equiv.Perm (Fin m), ∑ σ : Equiv.Perm (Fin m),
        (∏ i : Fin m, x (σ i) ^ (τ i : ℕ)) * ∏ i : Fin m, y i ^ (τ i : ℕ))
      = ∑ τ : Equiv.Perm (Fin m),
          (∑ σ : Equiv.Perm (Fin m), ∏ i : Fin m, x (σ i) ^ (τ i : ℕ)) *
            ∏ i : Fin m, y i ^ (τ i : ℕ) := by
        refine Finset.sum_congr rfl fun τ _ ↦ (Finset.sum_mul _ _ _).symm
    _ = ∑ τ : Equiv.Perm (Fin m),
          (∑ ν : Equiv.Perm (Fin m), ∏ s : Fin m, x s ^ (ν s : ℕ)) *
            ∏ i : Fin m, y i ^ (τ i : ℕ) := by
        refine Finset.sum_congr rfl fun τ _ ↦ by rw [hinner τ]
    _ = (∑ ν : Equiv.Perm (Fin m), ∏ s : Fin m, x s ^ (ν s : ℕ)) *
          ∑ τ : Equiv.Perm (Fin m), ∏ i : Fin m, y i ^ (τ i : ℕ) :=
        (Finset.mul_sum _ _ _).symm

/-- Over a field of characteristic `2`, any two injective `m`-tuples `x, y : Fin m → K` admit a
permutation `σ` making the pairwise products `k ↦ x (σ k) * y k` injective. -/
private lemma exists_perm_injective_mul_of_char_two {K : Type*} [Field K] [CharP K 2]
    {m : ℕ} {x y : Fin m → K} (hx : Function.Injective x) (hy : Function.Injective y) :
    ∃ σ : Equiv.Perm (Fin m), Function.Injective (fun k ↦ x (σ k) * y k) := by
  have hdetx : (Matrix.vandermonde x).det ≠ 0 := Matrix.det_vandermonde_ne_zero_iff.mpr hx
  have hdety : (Matrix.vandermonde y).det ≠ 0 := Matrix.det_vandermonde_ne_zero_iff.mpr hy
  have hsum : (∑ σ : Equiv.Perm (Fin m),
      (Matrix.vandermonde (fun k ↦ x (σ k) * y k)).det) ≠ 0 := by
    rw [sum_perm_det_vandermonde_mul_of_char_two]
    exact mul_ne_zero hdetx hdety
  obtain ⟨σ, _, hσ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum
  exact ⟨σ, Matrix.det_vandermonde_ne_zero_iff.mp hσ⟩

/-- Any additive group `G` admitting an injective homomorphism-like embedding `ψ : G → K` into a
characteristic-`2` field (`ψ (u + v) = ψ u * ψ v`) satisfies Snevily's sum-distinct matching
property for all equinumerous finite subsets `A, B : Finset G`. -/
private lemma exists_bijOn_injOn_add_of_char_two_embedding {G K : Type*} [AddCommGroup G]
    [Field K] [CharP K 2] {ψ : G → K} (hψ_inj : Function.Injective ψ)
    (hψ_add : ∀ u v : G, ψ (u + v) = ψ u * ψ v) (A B : Finset G) (hAB : #A = #B) :
    ∃ f : G → G, Set.BijOn f (A : Set G) (B : Set G) ∧
      Set.InjOn (fun a ↦ a + f a) (A : Set G) := by
  let eA : Fin #A ≃ A := A.equivFin.symm
  let eB : Fin #A ≃ B := (finCongr hAB).trans B.equivFin.symm
  let x : Fin #A → K := fun i ↦ ψ (eA i)
  let y : Fin #A → K := fun j ↦ ψ (eB j)
  have hx : Function.Injective x := hψ_inj.comp (Subtype.val_injective.comp eA.injective)
  have hy : Function.Injective y := hψ_inj.comp (Subtype.val_injective.comp eB.injective)
  obtain ⟨σ, hσ⟩ := exists_perm_injective_mul_of_char_two hx hy
  let e : A ≃ B := eA.symm.trans (σ.symm.trans eB)
  refine exists_bijOn_injOn_add_of_equiv e ?_
  intro a₁ a₂ hsum
  let k₁ : Fin #A := σ.symm (eA.symm a₁)
  let k₂ : Fin #A := σ.symm (eA.symm a₂)
  have ha₁ : eA (σ k₁) = a₁ := by simp [k₁]
  have ha₂ : eA (σ k₂) = a₂ := by simp [k₂]
  have he₁ : e a₁ = eB k₁ := by simp [e, k₁]
  have he₂ : e a₂ = eB k₂ := by simp [e, k₂]
  have hmul : x (σ k₁) * y k₁ = x (σ k₂) * y k₂ := by
    calc
      x (σ k₁) * y k₁ = ψ ((eA (σ k₁) : G) + (eB k₁ : G)) := (hψ_add _ _).symm
      _ = ψ ((a₁ : G) + (e a₁ : G)) := by rw [ha₁, he₁]
      _ = ψ ((a₂ : G) + (e a₂ : G)) := congrArg ψ hsum
      _ = ψ ((eA (σ k₂) : G) + (eB k₂ : G)) := by rw [ha₂, he₂]
      _ = x (σ k₂) * y k₂ := hψ_add _ _
  have hk : k₁ = k₂ := hσ hmul
  rw [← ha₁, ← ha₂, hk]

/-- Every odd-order cyclic group `ZMod n` embeds injectively into the multiplicative group of
`GaloisField 2 (Nat.totient n)`, converting addition in `ZMod n` into multiplication in a field of
characteristic `2`. -/
private lemma exists_char_two_embedding_zmod {n : ℕ} [NeZero n] (hodd : Odd n) :
    ∃ (K : Type) (_ : Field K) (_ : CharP K 2) (ψ : ZMod n → K),
      Function.Injective ψ ∧ ∀ u v : ZMod n, ψ (u + v) = ψ u * ψ v := by
  classical
  have hn_pos : 0 < n := hodd.pos
  let s : ℕ := Nat.totient n
  have hs_pos : 0 < s := Nat.totient_pos.mpr hn_pos
  have hs_ne : s ≠ 0 := hs_pos.ne'
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let K : Type := GaloisField 2 s
  have hchar : CharP K 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) K).injective 2
  have hcard_nat : Nat.card K = 2 ^ s := GaloisField.card 2 s hs_ne
  have hfin : Finite K := Nat.finite_of_card_ne_zero (by rw [hcard_nat]; positivity)
  let _ : Fintype K := Fintype.ofFinite K
  have hcardK : Fintype.card K = 2 ^ s := by
    rw [← Nat.card_eq_fintype_card, hcard_nat]
  have hcardU : Fintype.card Kˣ = 2 ^ s - 1 := by
    rw [Fintype.card_units, hcardK]
  obtain ⟨γ, hγ⟩ := IsCyclic.exists_generator (α := Kˣ)
  have hord_γ : orderOf γ = 2 ^ s - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hγ, Nat.card_eq_fintype_card, hcardU]
  have h2pow_ge : 2 ≤ 2 ^ s := by
    calc
      2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ s := Nat.pow_le_pow_right (by omega) hs_pos
  have hord_ne : orderOf γ ≠ 0 := by omega
  have hmod : 2 ^ s ≡ 1 [MOD n] := Nat.ModEq.pow_totient (Nat.coprime_two_left.mpr hodd)
  have hdvd : n ∣ orderOf γ := by
    rw [hord_γ]
    exact (Nat.modEq_iff_dvd' (by omega)).mp hmod.symm
  let ζ : Kˣ := γ ^ (orderOf γ / n)
  have hord_ζ : orderOf ζ = n := orderOf_pow_orderOf_div hord_ne hdvd
  let ψ : ZMod n → K := fun u ↦ ((ζ ^ u.val : Kˣ) : K)
  refine ⟨K, inferInstance, hchar, ψ, ?_, ?_⟩
  · intro u v huv
    have hu_lt : u.val ∈ Set.Iio (orderOf ζ) := by
      rw [Set.mem_Iio, hord_ζ]
      exact ZMod.val_lt u
    have hv_lt : v.val ∈ Set.Iio (orderOf ζ) := by
      rw [Set.mem_Iio, hord_ζ]
      exact ZMod.val_lt v
    have hpow : ζ ^ u.val = ζ ^ v.val := Units.ext huv
    exact ZMod.val_injective n (pow_injOn_Iio_orderOf hu_lt hv_lt hpow)
  · intro u v
    have hval : (u + v).val = (u.val + v.val) % orderOf ζ := by
      rw [hord_ζ, ZMod.val_add]
    dsimp only [ψ]
    rw [hval, pow_mod_orderOf, pow_add, Units.val_mul]

/-- **Snevily's theorem for odd-modulus residue rings** (Alon 2000; Feng–Sun–Xiang 2002;
Harcos–Károlyi–Rónyai 2003): for every odd integer `n` and finite subsets `A, B : Finset (ZMod n)`
with `#A = #B`, there exists `f : ZMod n → ZMod n` mapping `A` bijectively onto `B` such that
`a ↦ a + f a` is injective on `A`. -/
theorem exists_bijOn_injOn_add_zmod_of_odd {n : ℕ} [NeZero n] (hodd : Odd n)
    (A B : Finset (ZMod n)) (hAB : #A = #B) :
    ∃ f : ZMod n → ZMod n, Set.BijOn f (A : Set (ZMod n)) (B : Set (ZMod n)) ∧
      Set.InjOn (fun a ↦ a + f a) (A : Set (ZMod n)) := by
  obtain ⟨K, _, _, ψ, hψ_inj, hψ_add⟩ := exists_char_two_embedding_zmod hodd
  exact exists_bijOn_injOn_add_of_char_two_embedding hψ_inj hψ_add A B hAB

/-- **Snevily's theorem for odd-order cyclic groups** (Alon 2000; Feng–Sun–Xiang 2002;
Harcos–Károlyi–Rónyai 2003): for every finite additive cyclic group `G` of odd cardinality and
finite subsets `A, B : Finset G` with `#A = #B`, there exists `f : G → G` mapping `A` bijectively
onto `B` such that `a ↦ a + f a` is injective on `A`. -/
theorem exists_bijOn_injOn_add_of_isAddCyclic_of_odd_card {G : Type*} [AddCommGroup G]
    [Fintype G] [IsAddCyclic G] (hodd : Odd (Fintype.card G))
    (A B : Finset G) (hAB : #A = #B) :
    ∃ f : G → G, Set.BijOn f (A : Set G) (B : Set G) ∧
      Set.InjOn (fun a ↦ a + f a) (A : Set G) := by
  have hn_odd : Odd (Nat.card G) := by rwa [Nat.card_eq_fintype_card]
  let _ : NeZero (Nat.card G) := ⟨hn_odd.pos.ne'⟩
  let e : ZMod (Nat.card G) ≃+ G := zmodAddCyclicAddEquiv ‹IsAddCyclic G›
  obtain ⟨K, _, _, ψ, hψ_inj, hψ_add⟩ := exists_char_two_embedding_zmod hn_odd
  refine exists_bijOn_injOn_add_of_char_two_embedding (ψ := ψ ∘ e.symm)
    (hψ_inj.comp e.symm.injective) (fun u v ↦ ?_) A B hAB
  simp only [Function.comp_apply, map_add, hψ_add]

end OddCyclicCharacteristicTwo

section GeneralOddAbelian

/-- Over any commutative ring of characteristic `2`, all permutation signs equal `1`, so the
determinant of any square matrix equals its unsigned sum over permutations. -/
private lemma det_eq_sum_perm_of_char_two {R : Type*} [CommRing R] [CharP R 2]
    {m : ℕ} (M : Matrix (Fin m) (Fin m) R) :
    M.det = ∑ τ : Equiv.Perm (Fin m), ∏ i : Fin m, M (τ i) i := by
  have h2 : (2 : R) = 0 := CharP.cast_eq_zero R 2
  have hneg : ∀ z : R, -z = z := fun z ↦ by
    rw [neg_eq_iff_add_eq_zero, ← two_mul, h2, zero_mul]
  rw [Matrix.det_apply]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  rcases Int.units_eq_one_or τ.sign with hsign | hsign
  · rw [hsign, one_smul]
  · rw [hsign, Units.neg_smul, one_smul, hneg]

/-- Row-indexed unsigned expansion of the determinant over a commutative ring of characteristic
`2`. -/
private lemma det_eq_sum_perm_row_of_char_two {R : Type*} [CommRing R] [CharP R 2]
    {m : ℕ} (M : Matrix (Fin m) (Fin m) R) :
    M.det = ∑ τ : Equiv.Perm (Fin m), ∏ i : Fin m, M i (τ i) := by
  rw [← Matrix.det_transpose, det_eq_sum_perm_of_char_two]
  rfl

/-- Over any nontrivial commutative ring `R` of characteristic `2`, if a `k × k` matrix `M` with
entries in `α` has injective rows and injective columns, then the determinant of `(X (M i j))` in
`MvPolynomial α R` is nonzero. -/
private lemma det_mvPolynomial_X_ne_zero_of_char_two {R α : Type*} [CommRing R] [Nontrivial R]
    [CharP R 2] :
    ∀ (k : ℕ) (M : Fin k → Fin k → α),
      (∀ i, Function.Injective (M i)) →
      (∀ j, Function.Injective (fun i ↦ M i j)) →
      (Matrix.of (fun i j ↦ (MvPolynomial.X (M i j) : MvPolynomial α R))).det ≠ 0 := by
  classical
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro M hrow hcol
    cases k with
    | zero =>
      rw [Matrix.det_isEmpty]
      exact one_ne_zero
    | succ k' =>
      let x : α := M 0 0
      let S : Finset (Fin (k' + 1)) := Finset.univ.filter (fun i ↦ ∃ j, M i j = x)
      have h0S : (0 : Fin (k' + 1)) ∈ S := by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨0, rfl⟩
      let t : ℕ := #S
      have ht_pos : 0 < t := Finset.card_pos.mpr ⟨0, h0S⟩
      let jOf : Fin (k' + 1) → Fin (k' + 1) :=
        fun i ↦ if hi : ∃ j, M i j = x then Classical.choose hi else 0
      have hjOf_spec : ∀ {i}, i ∈ S → M i (jOf i) = x := by
        intro i hi
        have hex : ∃ j, M i j = x := (Finset.mem_filter.mp hi).2
        simp only [jOf, hex, ↓reduceDIte]
        exact Classical.choose_spec hex
      have hjOf_eq : ∀ {i j}, M i j = x → i ∈ S ∧ j = jOf i := by
        intro i j hij
        have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, ⟨j, hij⟩⟩
        exact ⟨hiS, hrow i (hij.trans (hjOf_spec hiS).symm)⟩
      have hjOf_inj : Set.InjOn jOf (S : Set (Fin (k' + 1))) := by
        intro i₁ hi₁ i₂ hi₂ hjj
        exact hcol (jOf i₁) ((hjOf_spec hi₁).trans (hjj ▸ (hjOf_spec hi₂).symm))
      let T : Finset (Fin (k' + 1)) := S.image jOf
      have hT_card : #T = t := Finset.card_image_of_injOn hjOf_inj
      let m : ℕ := (k' + 1) - t
      have hm_lt : m < k' + 1 := Nat.sub_lt (Nat.succ_pos k') ht_pos
      have hSc_card : #(Sᶜ) = m := by
        rw [Finset.card_compl, Fintype.card_fin]
      have hTc_card : #(Tᶜ) = m := by
        rw [Finset.card_compl, Fintype.card_fin, hT_card]
      let eS : Fin m ≃ {i // i ∈ Sᶜ} := (Finset.equivFinOfCardEq hSc_card).symm
      let eT : Fin m ≃ {j // j ∈ Tᶜ} := (Finset.equivFinOfCardEq hTc_card).symm
      let jSub : {i // i ∈ S} ≃ {j // j ∈ T} :=
        Equiv.ofBijective
          (fun i ↦ ⟨jOf i.1, Finset.mem_image_of_mem jOf i.2⟩)
          ⟨fun i₁ i₂ h ↦ Subtype.ext (hjOf_inj i₁.2 i₂.2 (congrArg Subtype.val h)),
           fun ⟨j, hj⟩ ↦ by
             obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
             exact ⟨⟨i, hi⟩, rfl⟩⟩
      let complS : {i // ¬ i ∈ S} ≃ {i // i ∈ Sᶜ} :=
        Equiv.subtypeEquivRight fun i ↦ Finset.mem_compl.symm
      let complT : {j // ¬ j ∈ T} ≃ {j // j ∈ Tᶜ} :=
        Equiv.subtypeEquivRight fun j ↦ Finset.mem_compl.symm
      let domEquiv : {i // i ∈ S} ⊕ Fin m ≃ Fin (k' + 1) :=
        (Equiv.sumCongr (Equiv.refl _) (eS.trans complS.symm)).trans
          (Equiv.sumCompl (· ∈ S))
      let codEquiv : {j // j ∈ T} ⊕ Fin m ≃ Fin (k' + 1) :=
        (Equiv.sumCongr (Equiv.refl _) (eT.trans complT.symm)).trans
          (Equiv.sumCompl (· ∈ T))
      let liftPerm : Equiv.Perm (Fin m) → Equiv.Perm (Fin (k' + 1)) :=
        fun τ ↦ domEquiv.symm.trans ((Equiv.sumCongr jSub τ).trans codEquiv)
      have hlift_mem : ∀ (τ : Equiv.Perm (Fin m)) (i : Fin (k' + 1)),
          i ∈ S → liftPerm τ i = jOf i := by
        intro τ i hi
        simp [liftPerm, domEquiv, codEquiv, jSub, hi]
        rfl
      have hlift_not_mem : ∀ (τ : Equiv.Perm (Fin m)) (r : Fin m),
          liftPerm τ (eS r).1 = (eT (τ r)).1 := by
        intro τ r
        have hnot : (eS r).1 ∉ S := Finset.mem_compl.mp (eS r).2
        have hinr : (Equiv.sumCompl (· ∈ S)).symm (eS r).1 =
            Sum.inr ⟨(eS r).1, hnot⟩ := Equiv.sumCompl_symm_apply_of_neg hnot
        have hcompl : complS ⟨(eS r).1, hnot⟩ = eS r := Subtype.ext rfl
        simp [liftPerm, domEquiv, codEquiv, hinr, hcompl]
        rfl
      have hlift_inj : Function.Injective liftPerm := by
        intro τ₁ τ₂ hτ
        ext r
        have hval := congrArg (fun σ ↦ σ (eS r).1) hτ
        rw [hlift_not_mem τ₁ r, hlift_not_mem τ₂ r] at hval
        exact congrArg Fin.val (eT.injective (Subtype.ext hval))
      let P := MvPolynomial α R
      let _ : CharP P 2 := charP_of_injective_algebraMap (MvPolynomial.C_injective α R) 2
      let _ : CharP (Polynomial P) 2 := charP_of_injective_algebraMap Polynomial.C_injective 2
      let Φ : P →+* Polynomial P :=
        MvPolynomial.eval₂Hom (Polynomial.C.comp MvPolynomial.C)
          (fun g ↦ if g = x then Polynomial.X else Polynomial.C (MvPolynomial.X g))
      let matP : Matrix (Fin (k' + 1)) (Fin (k' + 1)) P :=
        Matrix.of (fun i j ↦ MvPolynomial.X (M i j))
      intro hdet_zero
      have hcoeff_zero : (Φ matP.det).coeff t = 0 := by
        rw [hdet_zero, map_zero, Polynomial.coeff_zero]
      have hmap : Φ matP.det =
          (Matrix.of (fun i j ↦
            if M i j = x then (Polynomial.X : Polynomial P)
            else Polynomial.C (MvPolynomial.X (M i j)))).det := by
        rw [RingHom.map_det]
        congr 1
        refine Matrix.ext fun i j ↦ ?_
        have hentry : (Φ.mapMatrix matP) i j = Φ (matP i j) := rfl
        rw [hentry]
        exact MvPolynomial.eval₂Hom_X' _ _ (M i j)
      have hterm_coeff : ∀ σ : Equiv.Perm (Fin (k' + 1)),
          (∏ i : Fin (k' + 1),
            (if M i (σ i) = x then (Polynomial.X : Polynomial P)
             else Polynomial.C (MvPolynomial.X (M i (σ i))))).coeff t =
            if ∀ i ∈ S, σ i = jOf i then
              ∏ i ∈ Sᶜ, (MvPolynomial.X (M i (σ i)) : P)
            else 0 := by
        intro σ
        let Aσ : Finset (Fin (k' + 1)) := Finset.univ.filter (fun i ↦ M i (σ i) = x)
        have hprod_split :
            (∏ i : Fin (k' + 1),
              (if M i (σ i) = x then (Polynomial.X : Polynomial P)
               else Polynomial.C (MvPolynomial.X (M i (σ i))))) =
              Polynomial.C (∏ i ∈ Finset.univ.filter (fun i ↦ ¬ M i (σ i) = x),
                (MvPolynomial.X (M i (σ i)) : P)) * Polynomial.X ^ (#Aσ) := by
          rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i ↦ M i (σ i) = x)]
          have h1 : (∏ i ∈ Aσ,
              (if M i (σ i) = x then (Polynomial.X : Polynomial P)
               else Polynomial.C (MvPolynomial.X (M i (σ i))))) =
              Polynomial.X ^ (#Aσ) := by
            calc
              _ = ∏ _i ∈ Aσ, (Polynomial.X : Polynomial P) :=
                Finset.prod_congr rfl fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2]
              _ = Polynomial.X ^ (#Aσ) := Finset.prod_const _
          have h2 : (∏ i ∈ Finset.univ.filter (fun i ↦ ¬ M i (σ i) = x),
              (if M i (σ i) = x then (Polynomial.X : Polynomial P)
               else Polynomial.C (MvPolynomial.X (M i (σ i))))) =
              Polynomial.C (∏ i ∈ Finset.univ.filter (fun i ↦ ¬ M i (σ i) = x),
                (MvPolynomial.X (M i (σ i)) : P)) := by
            rw [map_prod Polynomial.C]
            exact Finset.prod_congr rfl fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2]
          rw [h1, h2, mul_comm]
        rw [hprod_split, Polynomial.coeff_C_mul_X_pow]
        have hAsub : Aσ ⊆ S := by
          intro i hi
          exact (hjOf_eq (Finset.mem_filter.mp hi).2).1
        by_cases hσ : ∀ i ∈ S, σ i = jOf i
        · have hAeq : Aσ = S := by
            refine Finset.eq_of_subset_of_card_le hAsub ?_
            refine Finset.card_le_card fun i hi ↦ ?_
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, by rw [hσ i hi, hjOf_spec hi]⟩
          have hcomp : Finset.univ.filter (fun i ↦ ¬ M i (σ i) = x) = Sᶜ := by
            ext i
            have hmem : M i (σ i) = x ↔ i ∈ S := by
              rw [← hAeq]
              simp [Aσ]
            simp [Finset.mem_compl, hmem]
          have hcard : t = #Aσ := by simp [t, hAeq]
          split_ifs
          rw [hcomp]
        · have hne_card : t ≠ #Aσ := by
            intro hcard
            have hAeq : Aσ = S := Finset.eq_of_subset_of_card_le hAsub (le_of_eq hcard)
            apply hσ
            intro i hi
            rw [← hAeq] at hi
            exact (hjOf_eq (Finset.mem_filter.mp hi).2).2
          split_ifs <;> first | rfl | contradiction
      have hcoeff_eq : (Φ matP.det).coeff t =
          (Matrix.of (fun r c : Fin m ↦
            (MvPolynomial.X (M (eS r).1 (eT c).1) : P))).det := by
        rw [hmap, det_eq_sum_perm_row_of_char_two, Polynomial.finsetSum_coeff]
        simp_rw [Matrix.of_apply, hterm_coeff, ← Finset.sum_filter]
        symm
        rw [det_eq_sum_perm_row_of_char_two]
        refine Finset.sum_bij (fun τ _ ↦ liftPerm τ) (fun τ _ ↦ ?_)
          (fun τ₁ _ τ₂ _ h ↦ hlift_inj h) (fun σ hσ ↦ ?_) (fun τ _ ↦ ?_)
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact fun i hi ↦ hlift_mem τ i hi
        · have hσS : ∀ i ∈ S, σ i = jOf i := (Finset.mem_filter.mp hσ).2
          have hmap_not : ∀ i ∈ Sᶜ, σ i ∈ Tᶜ := by
            intro i hi
            rw [Finset.mem_compl] at hi ⊢
            intro hTmem
            obtain ⟨i', hi', hi'eq⟩ := Finset.mem_image.mp hTmem
            have hEq : σ i = σ i' := by rw [← hi'eq, hσS i' hi']
            exact hi (σ.injective hEq ▸ hi')
          let f : Fin m → Fin m := fun r ↦
            eT.symm ⟨σ (eS r).1, hmap_not (eS r).1 (eS r).2⟩
          have hf_inj : Function.Injective f := fun r₁ r₂ hr ↦ by
            have hval := congrArg (fun z ↦ (eT z).1) hr
            simp only [f, Equiv.apply_symm_apply] at hval
            exact eS.injective (Subtype.ext (σ.injective hval))
          let τ : Equiv.Perm (Fin m) :=
            Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
          refine ⟨τ, Finset.mem_univ τ, ?_⟩
          refine Equiv.ext fun i ↦ ?_
          by_cases hi : i ∈ S
          · rw [hlift_mem τ i hi, hσS i hi]
          · let r : Fin m := eS.symm ⟨i, Finset.mem_compl.mpr hi⟩
            have hi_eq : (eS r).1 = i := by simp [r]
            calc
              liftPerm τ i = liftPerm τ (eS r).1 := by rw [hi_eq]
              _ = (eT (τ r)).1 := hlift_not_mem τ r
              _ = σ (eS r).1 := by simp [τ, f]
              _ = σ i := by rw [hi_eq]
        · refine Finset.prod_bij (fun r _ ↦ (eS r).1) (fun r _ ↦ (eS r).2)
            (fun r₁ _ r₂ _ h ↦ eS.injective (Subtype.ext h))
            (fun i hi ↦ ⟨eS.symm ⟨i, hi⟩, Finset.mem_univ _, by simp⟩) (fun r _ ↦ ?_)
          dsimp only [Matrix.of_apply]
          rw [hlift_not_mem τ r]
      have hM'_ne : (Matrix.of (fun r c : Fin m ↦
          (MvPolynomial.X (M (eS r).1 (eT c).1) : P))).det ≠ 0 := by
        refine ih m hm_lt (fun r c ↦ M (eS r).1 (eT c).1) ?_ ?_
        · intro r c₁ c₂ h
          exact eT.injective (Subtype.ext (hrow (eS r).1 h))
        · intro c r₁ r₂ h
          exact eS.injective (Subtype.ext (hcol (eT c).1 h))
      exact hM'_ne (hcoeff_eq ▸ hcoeff_zero)

/-- Character orthogonality in a characteristic-`2` Galois field `K` having enough `|G|`-th roots of
unity for a finite odd-order abelian group `G`. -/
private lemma sum_monoidHom_galoisField_of_odd {G K : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] (hodd : Odd (Fintype.card G)) [Field K] [CharP K 2]
    [HasEnoughRootsOfUnity K (Monoid.exponent (Multiplicative G))]
    [Fintype (Multiplicative G →* Kˣ)] (g : G) :
    (∑ χ : Multiplicative G →* Kˣ, ((χ (Multiplicative.ofAdd g) : Kˣ) : K)) =
      if g = 0 then 1 else 0 := by
  have hcard_eq : Fintype.card (Multiplicative G →* Kˣ) = Fintype.card G := by
    rw [← Nat.card_eq_fintype_card, CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity,
      Nat.card_eq_fintype_card, Fintype.card_multiplicative]
  by_cases hg : g = 0
  · subst hg
    simp only [ofAdd_zero, map_one, Units.val_one, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one, ↓reduceIte, hcard_eq]
    obtain ⟨t, ht⟩ := hodd
    rw [ht, Nat.cast_add, Nat.cast_mul, CharP.cast_eq_zero K 2, Nat.cast_one,
      zero_mul, zero_add]
  · simp only [hg, ↓reduceIte]
    have hne : Multiplicative.ofAdd g ≠ 1 := fun h ↦ hg (Multiplicative.ofAdd.injective h)
    obtain ⟨ψ, hψ⟩ :=
      CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity (Multiplicative G) K hne
    let c : K := ((ψ (Multiplicative.ofAdd g) : Kˣ) : K)
    have hc_ne : c ≠ 1 := fun hc ↦ hψ (Units.ext hc)
    let S : K := ∑ χ : Multiplicative G →* Kˣ, ((χ (Multiplicative.ofAdd g) : Kˣ) : K)
    have hS : c * S = S := by
      calc
        c * S = ∑ χ : Multiplicative G →* Kˣ,
            c * ((χ (Multiplicative.ofAdd g) : Kˣ) : K) := Finset.mul_sum _ _ _
        _ = ∑ χ : Multiplicative G →* Kˣ,
            (((ψ * χ) (Multiplicative.ofAdd g) : Kˣ) : K) := by
          refine Finset.sum_congr rfl fun χ _ ↦ ?_
          simp only [c, MonoidHom.mul_apply, Units.val_mul]
        _ = S := Fintype.sum_equiv (Equiv.mulLeft ψ) _ _ (fun _ ↦ rfl)
    have hmul : (c - 1) * S = 0 := by
      rw [sub_mul, one_mul, hS, sub_self]
    exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hc_ne)

/-- Given odd-order finite abelian group `G`, finite field `K` of characteristic `2` with enough
roots of unity, and injective `m`-tuples `a, b : Fin m → G`, there exists a family of `m`
characters `ψ : Fin m → (Multiplicative G →* Kˣ)` whose character evaluation matrices on both `a`
and `b` have nonzero determinants over `K`. -/
private lemma exists_char_tuple_det_ne_zero_of_char_two {G K : Type*} [AddCommGroup G]
    [Fintype G] (hodd : Odd (Fintype.card G)) [Field K] [CharP K 2]
    [HasEnoughRootsOfUnity K (Monoid.exponent (Multiplicative G))] {m : ℕ}
    {a b : Fin m → G} (ha : Function.Injective a) (hb : Function.Injective b) :
    ∃ ψ : Fin m → (Multiplicative G →* Kˣ),
      (Matrix.of (fun u j ↦ ((ψ u (Multiplicative.ofAdd (a j)) : Kˣ) : K))).det ≠ 0 ∧
      (Matrix.of (fun u j ↦ ((ψ u (Multiplicative.ofAdd (b j)) : Kˣ) : K))).det ≠ 0 := by
  classical
  let Ghat := Multiplicative G →* Kˣ
  let _ : Fintype Ghat := Fintype.ofFinite Ghat
  let P := MvPolynomial G K
  let _ : CharP P 2 := charP_of_injective_algebraMap (MvPolynomial.C_injective G K) 2
  let evalChar : Ghat → G → P := fun χ g ↦ MvPolynomial.C ((χ (Multiplicative.ofAdd g) : Kˣ) : K)
  have hevalChar_add : ∀ χ u v, evalChar χ (u + v) = evalChar χ u * evalChar χ v := by
    intro χ u v
    simp only [evalChar, ofAdd_add, map_mul, Units.val_mul]
  let fourierCoeff : Ghat → P := fun χ ↦ ∑ g : G, evalChar χ (-g) * MvPolynomial.X g
  have hinv : ∀ h : G, ∑ χ : Ghat, fourierCoeff χ * evalChar χ h = MvPolynomial.X h := by
    intro h
    calc
      ∑ χ : Ghat, fourierCoeff χ * evalChar χ h
        = ∑ χ : Ghat, ∑ g : G, (evalChar χ (-g) * MvPolynomial.X g) * evalChar χ h := by
          refine Finset.sum_congr rfl fun χ _ ↦ Finset.sum_mul _ _ _
      _ = ∑ g : G, ∑ χ : Ghat, MvPolynomial.X g * (evalChar χ (-g) * evalChar χ h) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun g _ ↦ Finset.sum_congr rfl fun χ _ ↦ by ring
      _ = ∑ g : G, MvPolynomial.X g * ∑ χ : Ghat, evalChar χ (h - g) := by
          refine Finset.sum_congr rfl fun g _ ↦ ?_
          rw [← Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun χ _ ↦ ?_
          rw [← hevalChar_add, neg_add_eq_sub]
      _ = ∑ g : G, MvPolynomial.X g * (if h = g then 1 else 0) := by
          refine Finset.sum_congr rfl fun g _ ↦ ?_
          have hsum : (∑ χ : Ghat, evalChar χ (h - g)) =
              MvPolynomial.C (∑ χ : Ghat, ((χ (Multiplicative.ofAdd (h - g)) : Kˣ) : K)) := by
            simp only [evalChar, map_sum]
          rw [hsum, sum_monoidHom_galoisField_of_odd hodd (h - g), sub_eq_zero]
          split_ifs <;> simp
      _ = MvPolynomial.X h := by
          simp
  let M : Matrix (Fin m) (Fin m) P := Matrix.of (fun i j ↦ MvPolynomial.X (a i + b j))
  have hM_ne : M.det ≠ 0 := det_mvPolynomial_X_ne_zero_of_char_two m (fun i j ↦ a i + b j)
    (fun i j₁ j₂ h ↦ hb (add_left_cancel h))
    (fun j i₁ i₂ h ↦ ha (add_right_cancel h))
  have hM_expand : M.det = ∑ φ : Fin m → Ghat,
      (∏ i : Fin m, fourierCoeff (φ i)) * (∏ i : Fin m, evalChar (φ i) (a i)) *
        (Matrix.of (fun i j ↦ evalChar (φ i) (b j))).det := by
    rw [det_eq_sum_perm_row_of_char_two]
    have hstep1 : (∑ σ : Equiv.Perm (Fin m), ∏ i : Fin m, M i (σ i)) =
        ∑ σ : Equiv.Perm (Fin m), ∑ φ : Fin m → Ghat,
          ∏ i : Fin m, (fourierCoeff (φ i) * evalChar (φ i) (a i)) * evalChar (φ i) (b (σ i)) := by
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      have hterm : (∏ i : Fin m, M i (σ i)) =
          ∏ i : Fin m, ∑ χ : Ghat, (fourierCoeff χ * evalChar χ (a i)) * evalChar χ (b (σ i)) := by
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        dsimp only [M, Matrix.of_apply]
        rw [← hinv (a i + b (σ i))]
        refine Finset.sum_congr rfl fun χ _ ↦ ?_
        rw [hevalChar_add, mul_assoc]
      rw [hterm, Fintype.prod_sum]
    rw [hstep1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun φ _ ↦ ?_
    have hdetB_eq :
        (∑ σ : Equiv.Perm (Fin m), ∏ i : Fin m, evalChar (φ i) (b (σ i))) =
          (Matrix.of (fun i j ↦ evalChar (φ i) (b j))).det := by
      rw [det_eq_sum_perm_row_of_char_two]
      rfl
    calc
      (∑ σ : Equiv.Perm (Fin m), ∏ i : Fin m,
          (fourierCoeff (φ i) * evalChar (φ i) (a i)) * evalChar (φ i) (b (σ i)))
        = ∑ σ : Equiv.Perm (Fin m),
            ((∏ i : Fin m, fourierCoeff (φ i)) * ∏ i : Fin m, evalChar (φ i) (a i)) *
              ∏ i : Fin m, evalChar (φ i) (b (σ i)) := by
          refine Finset.sum_congr rfl fun σ _ ↦ ?_
          rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
      _ = (∏ i : Fin m, fourierCoeff (φ i)) * (∏ i : Fin m, evalChar (φ i) (a i)) *
            ∑ σ : Equiv.Perm (Fin m), ∏ i : Fin m, evalChar (φ i) (b (σ i)) := by
          rw [← Finset.mul_sum]
      _ = _ := by
          rw [hdetB_eq]
  let Inj : Finset (Fin m → Ghat) := Finset.univ.filter (fun φ ↦ Function.Injective φ)
  have hM_inj : M.det = ∑ φ ∈ Inj,
      (∏ i : Fin m, fourierCoeff (φ i)) * (∏ i : Fin m, evalChar (φ i) (a i)) *
        (Matrix.of (fun i j ↦ evalChar (φ i) (b j))).det := by
    rw [hM_expand]
    refine (Finset.sum_subset (Finset.filter_subset _ _) fun φ _ hφ ↦ ?_).symm
    have hnot : ¬ Function.Injective φ := by
      simpa [Inj] using hφ
    rw [Function.Injective] at hnot
    push Not at hnot
    obtain ⟨i₁, i₂, hφeq, hne⟩ := hnot
    have hdet0 : (Matrix.of (fun i j ↦ evalChar (φ i) (b j))).det = 0 :=
      Matrix.det_zero_of_row_eq hne (funext fun j ↦ by simp [hφeq])
    simp [hdet0]
  have hmaps : ∀ φ ∈ Inj, Finset.univ.image φ ∈ (Finset.univ : Finset Ghat).powersetCard m := by
    intro φ hφ
    have hφ_inj : Function.Injective φ := (Finset.mem_filter.mp hφ).2
    rw [Finset.mem_powersetCard_univ, Finset.card_image_of_injective _ hφ_inj, Finset.card_fin]
  have hM_fib : M.det = ∑ S ∈ (Finset.univ : Finset Ghat).powersetCard m,
      ∑ φ ∈ Inj with Finset.univ.image φ = S,
        (∏ i : Fin m, fourierCoeff (φ i)) * (∏ i : Fin m, evalChar (φ i) (a i)) *
          (Matrix.of (fun i j ↦ evalChar (φ i) (b j))).det := by
    rw [hM_inj]
    exact (Finset.sum_fiberwise_of_maps_to hmaps _).symm
  have hsum_ne : (∑ S ∈ (Finset.univ : Finset Ghat).powersetCard m,
      ∑ φ ∈ Inj with Finset.univ.image φ = S,
        (∏ i : Fin m, fourierCoeff (φ i)) * (∏ i : Fin m, evalChar (φ i) (a i)) *
          (Matrix.of (fun i j ↦ evalChar (φ i) (b j))).det) ≠ 0 :=
    hM_fib ▸ hM_ne
  obtain ⟨S, hS_mem, hS_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_ne
  have hS_card : #S = m := Finset.mem_powersetCard_univ.mp hS_mem
  let eS : Fin m ≃ S := (Finset.equivFinOfCardEq hS_card).symm
  let ψ : Fin m → Ghat := fun i ↦ (eS i : Ghat)
  have hψ_inj : Function.Injective ψ := Subtype.val_injective.comp eS.injective
  have hS_factor :
      (∑ φ ∈ Inj with Finset.univ.image φ = S,
        (∏ i : Fin m, fourierCoeff (φ i)) * (∏ i : Fin m, evalChar (φ i) (a i)) *
          (Matrix.of (fun i j ↦ evalChar (φ i) (b j))).det) =
      (∏ i : Fin m, fourierCoeff (ψ i)) *
        (Matrix.of (fun u j ↦ evalChar (ψ u) (a j))).det *
        (Matrix.of (fun u j ↦ evalChar (ψ u) (b j))).det := by
    have hbij :
        (∑ φ ∈ Inj with Finset.univ.image φ = S,
          (∏ i : Fin m, fourierCoeff (φ i)) * (∏ i : Fin m, evalChar (φ i) (a i)) *
            (Matrix.of (fun i j ↦ evalChar (φ i) (b j))).det) =
        ∑ τ : Equiv.Perm (Fin m),
          (∏ i : Fin m, fourierCoeff (ψ (τ i))) * (∏ i : Fin m, evalChar (ψ (τ i)) (a i)) *
            (Matrix.of (fun i j ↦ evalChar (ψ (τ i)) (b j))).det := by
      refine (Finset.sum_bij (s := (Finset.univ : Finset (Equiv.Perm (Fin m))))
        (t := Inj.filter (fun φ ↦ Finset.univ.image φ = S))
        (fun τ _ i ↦ ψ (τ i)) (fun τ _ ↦ ?_)
        (fun τ₁ _ τ₂ _ h ↦ ?_) (fun φ hφ ↦ ?_) (fun _ _ ↦ rfl)).symm
      · simp only [Finset.mem_filter, Inj, Finset.mem_univ, true_and]
        refine ⟨hψ_inj.comp τ.injective, ?_⟩
        ext χ
        simp only [Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨i, rfl⟩
          exact (eS (τ i)).2
        · intro hχ
          refine ⟨τ.symm (eS.symm ⟨χ, hχ⟩), ?_⟩
          simp [ψ]
      · exact Equiv.ext fun i ↦ hψ_inj (congrFun h i)
      · rcases Finset.mem_filter.mp hφ with ⟨hφ_inj, hφ_img⟩
        have hφ_inj' : Function.Injective φ := (Finset.mem_filter.mp hφ_inj).2
        have hmem : ∀ i, φ i ∈ S := fun i ↦
          hφ_img ▸ Finset.mem_image_of_mem φ (Finset.mem_univ i)
        let f : Fin m → Fin m := fun i ↦ eS.symm ⟨φ i, hmem i⟩
        have hf_inj : Function.Injective f := fun i₁ i₂ h ↦ by
          have hval := congrArg (fun z ↦ (eS z).1) h
          simp only [f, Equiv.apply_symm_apply] at hval
          exact hφ_inj' hval
        let τ : Equiv.Perm (Fin m) :=
          Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
        refine ⟨τ, Finset.mem_univ τ, ?_⟩
        refine funext fun i ↦ ?_
        simp [ψ, τ, f]
    rw [hbij]
    have hterm_eq : ∀ τ : Equiv.Perm (Fin m),
        (∏ i : Fin m, fourierCoeff (ψ (τ i))) * (∏ i : Fin m, evalChar (ψ (τ i)) (a i)) *
          (Matrix.of (fun i j ↦ evalChar (ψ (τ i)) (b j))).det =
        (∏ i : Fin m, fourierCoeff (ψ i)) * (∏ i : Fin m, evalChar (ψ (τ i)) (a i)) *
          (Matrix.of (fun u j ↦ evalChar (ψ u) (b j))).det := by
      intro τ
      have hfc : (∏ i : Fin m, fourierCoeff (ψ (τ i))) = ∏ i : Fin m, fourierCoeff (ψ i) :=
        Fintype.prod_equiv τ _ _ (fun _ ↦ rfl)
      have hdetB : (Matrix.of (fun i j ↦ evalChar (ψ (τ i)) (b j))).det =
          (Matrix.of (fun u j ↦ evalChar (ψ u) (b j))).det := by
        have hsub : Matrix.of (fun i j ↦ evalChar (ψ (τ i)) (b j)) =
            (Matrix.of (fun u j ↦ evalChar (ψ u) (b j))).submatrix τ id := rfl
        rw [hsub, Matrix.det_permute]
        have h2 : (2 : P) = 0 := CharP.cast_eq_zero P 2
        have hneg : ∀ z : P, -z = z := fun z ↦ by
          rw [neg_eq_iff_add_eq_zero, ← two_mul, h2, zero_mul]
        rcases Int.units_eq_one_or τ.sign with hs | hs
        · rw [hs]
          simp
        · rw [hs]
          simp [hneg]
      rw [hfc, hdetB]
    simp_rw [hterm_eq]
    have hdetA_eq :
        (∑ τ : Equiv.Perm (Fin m), ∏ i : Fin m, evalChar (ψ (τ i)) (a i)) =
          (Matrix.of (fun u j ↦ evalChar (ψ u) (a j))).det := by
      rw [det_eq_sum_perm_of_char_two]
      rfl
    calc
      ∑ τ : Equiv.Perm (Fin m),
          (∏ i : Fin m, fourierCoeff (ψ i)) * (∏ i : Fin m, evalChar (ψ (τ i)) (a i)) *
            (Matrix.of (fun u j ↦ evalChar (ψ u) (b j))).det
        = ∑ τ : Equiv.Perm (Fin m),
            (∏ i : Fin m, evalChar (ψ (τ i)) (a i)) *
              ((∏ i : Fin m, fourierCoeff (ψ i)) *
                (Matrix.of (fun u j ↦ evalChar (ψ u) (b j))).det) := by
          refine Finset.sum_congr rfl fun τ _ ↦ by ring
      _ = (∑ τ : Equiv.Perm (Fin m), ∏ i : Fin m, evalChar (ψ (τ i)) (a i)) *
            ((∏ i : Fin m, fourierCoeff (ψ i)) *
              (Matrix.of (fun u j ↦ evalChar (ψ u) (b j))).det) :=
          (Finset.sum_mul _ _ _).symm
      _ = (Matrix.of (fun u j ↦ evalChar (ψ u) (a j))).det *
            ((∏ i : Fin m, fourierCoeff (ψ i)) *
              (Matrix.of (fun u j ↦ evalChar (ψ u) (b j))).det) := by
          rw [hdetA_eq]
      _ = _ := by ring
  rw [hS_factor] at hS_ne
  have hdetA_P : (Matrix.of (fun u j ↦ evalChar (ψ u) (a j))).det ≠ 0 :=
    right_ne_zero_of_mul (left_ne_zero_of_mul hS_ne)
  have hdetB_P : (Matrix.of (fun u j ↦ evalChar (ψ u) (b j))).det ≠ 0 :=
    right_ne_zero_of_mul hS_ne
  refine ⟨ψ, ?_, ?_⟩
  · intro h0
    apply hdetA_P
    have hmapA : Matrix.of (fun u j ↦ evalChar (ψ u) (a j)) =
        (MvPolynomial.C : K →+* P).mapMatrix
          (Matrix.of (fun u j ↦ ((ψ u (Multiplicative.ofAdd (a j)) : Kˣ) : K))) := rfl
    rw [hmapA, ← RingHom.map_det, h0, map_zero]
  · intro h0
    apply hdetB_P
    have hmapB : Matrix.of (fun u j ↦ evalChar (ψ u) (b j)) =
        (MvPolynomial.C : K →+* P).mapMatrix
          (Matrix.of (fun u j ↦ ((ψ u (Multiplicative.ofAdd (b j)) : Kˣ) : K))) := rfl
    rw [hmapB, ← RingHom.map_det, h0, map_zero]

/-- **Arsovski's Theorem on Snevily's Conjecture** (Arsovski 2011): in every finite abelian group
`G` of odd cardinality, any two finite subsets `A, B : Finset G` with `#A = #B` admit a map
`f : G → G` bijecting `A` onto `B` such that `a ↦ a + f a` is injective on `A`. -/
theorem exists_bijOn_injOn_add_of_odd_card
    {G : Type*} [AddCommGroup G] [Fintype G] (hodd : Odd (Fintype.card G))
    (A B : Finset G) (hAB : #A = #B) :
    ∃ f : G → G, Set.BijOn f (A : Set G) (B : Set G) ∧
      Set.InjOn (fun a ↦ a + f a) (A : Set G) := by
  classical
  let n : ℕ := Fintype.card G
  have hn_pos : 0 < n := hodd.pos
  let _ : NeZero n := ⟨hn_pos.ne'⟩
  let s : ℕ := Nat.totient n
  have hs_pos : 0 < s := Nat.totient_pos.mpr hn_pos
  have hs_ne : s ≠ 0 := hs_pos.ne'
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let K : Type := GaloisField 2 s
  have hchar : CharP K 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) K).injective 2
  have hcard_nat : Nat.card K = 2 ^ s := GaloisField.card 2 s hs_ne
  have h2pow_ge : 2 ≤ 2 ^ s := by
    calc
      2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ s := Nat.pow_le_pow_right (by omega) hs_pos
  have hmod : 2 ^ s ≡ 1 [MOD n] := Nat.ModEq.pow_totient (Nat.coprime_two_left.mpr hodd)
  have hdvd : n ∣ Nat.card K - 1 := by
    rw [hcard_nat]
    exact (Nat.modEq_iff_dvd' (by omega)).mp hmod.symm
  let _ : HasEnoughRootsOfUnity K n := TauCeti.hasEnoughRootsOfUnity_of_dvd_natCard_sub_one hdvd
  have hexp : Monoid.exponent (Multiplicative G) ∣ n := by
    simpa [n, Fintype.card_multiplicative] using Group.exponent_dvd_card (G := Multiplicative G)
  let _ : HasEnoughRootsOfUnity K (Monoid.exponent (Multiplicative G)) :=
    HasEnoughRootsOfUnity.of_dvd K hexp
  let eA : Fin #A ≃ A := A.equivFin.symm
  let eB : Fin #A ≃ B := (finCongr hAB).trans B.equivFin.symm
  let a : Fin #A → G := fun i ↦ (eA i : G)
  let b : Fin #A → G := fun j ↦ (eB j : G)
  have ha : Function.Injective a := Subtype.val_injective.comp eA.injective
  have hb : Function.Injective b := Subtype.val_injective.comp eB.injective
  obtain ⟨ψ, hdetA, hdetB⟩ := exists_char_tuple_det_ne_zero_of_char_two (K := K) hodd ha hb
  let evalK : (Multiplicative G →* Kˣ) → G → K := fun χ g ↦ ((χ (Multiplicative.ofAdd g) : Kˣ) : K)
  have hevalK_add : ∀ χ u v, evalK χ (u + v) = evalK χ u * evalK χ v := by
    intro χ u v
    simp only [evalK, ofAdd_add, map_mul, Units.val_mul]
  have hsum_perm :
      (∑ σ : Equiv.Perm (Fin #A),
        (Matrix.of (fun u j ↦ evalK (ψ u) (a (σ j) + b j))).det) =
      (Matrix.of (fun u j ↦ evalK (ψ u) (a j))).det *
        (Matrix.of (fun u j ↦ evalK (ψ u) (b j))).det := by
    simp_rw [det_eq_sum_perm_of_char_two, Matrix.of_apply, hevalK_add, Finset.prod_mul_distrib]
    rw [Finset.sum_comm]
    have hinner : ∀ τ : Equiv.Perm (Fin #A),
        (∑ σ : Equiv.Perm (Fin #A), ∏ j : Fin #A, evalK (ψ (τ j)) (a (σ j))) =
          ∑ ν : Equiv.Perm (Fin #A), ∏ s : Fin #A, evalK (ψ (ν s)) (a s) := by
      intro τ
      let e : Equiv.Perm (Fin #A) ≃ Equiv.Perm (Fin #A) :=
        (Equiv.mulRight τ⁻¹).trans (Equiv.inv (Equiv.Perm (Fin #A)))
      refine Fintype.sum_equiv e _ _ fun σ ↦ ?_
      have h1 : (∏ j : Fin #A, evalK (ψ (τ j)) (a (σ j))) =
          ∏ r : Fin #A, evalK (ψ r) (a ((σ * τ⁻¹) r)) :=
        Fintype.prod_equiv τ _ _ fun j ↦ by simp
      have h2 : (∏ r : Fin #A, evalK (ψ r) (a ((σ * τ⁻¹) r))) =
          ∏ s : Fin #A, evalK (ψ ((e σ) s)) (a s) :=
        Fintype.prod_equiv (σ * τ⁻¹) _ _ fun r ↦ by
          have happ : (e σ) ((σ * τ⁻¹) r) = r := (σ * τ⁻¹).symm_apply_apply r
          rw [happ]
      exact h1.trans h2
    calc
      (∑ τ : Equiv.Perm (Fin #A), ∑ σ : Equiv.Perm (Fin #A),
          (∏ j : Fin #A, evalK (ψ (τ j)) (a (σ j))) *
            ∏ j : Fin #A, evalK (ψ (τ j)) (b j))
        = ∑ τ : Equiv.Perm (Fin #A),
            (∑ σ : Equiv.Perm (Fin #A), ∏ j : Fin #A, evalK (ψ (τ j)) (a (σ j))) *
              ∏ j : Fin #A, evalK (ψ (τ j)) (b j) :=
          Finset.sum_congr rfl fun τ _ ↦ (Finset.sum_mul _ _ _).symm
      _ = ∑ τ : Equiv.Perm (Fin #A),
            (∑ ν : Equiv.Perm (Fin #A), ∏ s : Fin #A, evalK (ψ (ν s)) (a s)) *
              ∏ j : Fin #A, evalK (ψ (τ j)) (b j) :=
          Finset.sum_congr rfl fun τ _ ↦ by rw [hinner τ]
      _ = (∑ ν : Equiv.Perm (Fin #A), ∏ s : Fin #A, evalK (ψ (ν s)) (a s)) *
            ∑ τ : Equiv.Perm (Fin #A), ∏ j : Fin #A, evalK (ψ (τ j)) (b j) :=
          (Finset.mul_sum _ _ _).symm
  have hsum_ne :
      (∑ σ : Equiv.Perm (Fin #A),
        (Matrix.of (fun u j ↦ evalK (ψ u) (a (σ j) + b j))).det) ≠ 0 := by
    rw [hsum_perm]
    exact mul_ne_zero hdetA hdetB
  obtain ⟨σ, _, hσ_det⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_ne
  have hσ_inj : Function.Injective (fun j ↦ a (σ j) + b j) := by
    intro j₁ j₂ hsum
    by_contra! hne
    apply hσ_det
    exact Matrix.det_zero_of_column_eq hne fun u ↦ by simp [hsum]
  let e : A ≃ B := eA.symm.trans (σ.symm.trans eB)
  refine exists_bijOn_injOn_add_of_equiv e ?_
  intro a₁ a₂ hsum
  let k₁ : Fin #A := σ.symm (eA.symm a₁)
  let k₂ : Fin #A := σ.symm (eA.symm a₂)
  have ha₁ : eA (σ k₁) = a₁ := by simp [k₁]
  have ha₂ : eA (σ k₂) = a₂ := by simp [k₂]
  have he₁ : e a₁ = eB k₁ := by simp [e, k₁]
  have he₂ : e a₂ = eB k₂ := by simp [e, k₂]
  have hsum' : a (σ k₁) + b k₁ = a (σ k₂) + b k₂ := by
    calc
      a (σ k₁) + b k₁ = (a₁ : G) + (e a₁ : G) := by simp [a, b, ha₁, he₁]
      _ = (a₂ : G) + (e a₂ : G) := hsum
      _ = a (σ k₂) + b k₂ := by simp [a, b, ha₂, he₂]
  have hk : k₁ = k₂ := hσ_inj hsum'
  rw [← ha₁, ← ha₂, hk]

/-- Subtype-equivalence form of Arsovski's theorem: for any finite abelian group `G` of odd
cardinality and finite subsets `A, B : Finset G` with `#A = #B`, there exists an equivalence
`e : A ≃ B` such that `a ↦ (a : G) + (e a : G)` is injective. -/
theorem exists_equiv_inj_add_of_odd_card {G : Type*} [AddCommGroup G] [Fintype G]
    (hodd : Odd (Fintype.card G)) (A B : Finset G) (hAB : #A = #B) :
    ∃ e : A ≃ B, Function.Injective (fun a : A ↦ (a : G) + (e a : G)) := by
  obtain ⟨f, hf_bij, hf_inj⟩ := exists_bijOn_injOn_add_of_odd_card hodd A B hAB
  refine ⟨hf_bij.equiv, ?_⟩
  intro a₁ a₂ hsum
  apply Subtype.ext
  exact hf_inj (Finset.mem_coe.mpr a₁.2) (Finset.mem_coe.mpr a₂.2) hsum

/-- Enumeration form of Arsovski's theorem: given a finite abelian group `G` of odd cardinality, a
finite subset `X : Finset G` of size `#X = m`, and an injective `m`-tuple `r : Fin m → G`, there
exists an injective enumeration `x : Fin m → G` of `X` such that `i ↦ x i + r i` is injective. -/
theorem exists_numbering_inj_add_of_odd_card {G : Type*} [DecidableEq G] [AddCommGroup G]
    [Fintype G] (hodd : Odd (Fintype.card G)) {m : ℕ} (X : Finset G) (hX : #X = m)
    {r : Fin m → G} (hr : Function.Injective r) :
    ∃ x : Fin m → G, Function.Injective x ∧ (∀ i, x i ∈ X) ∧ Finset.univ.image x = X ∧
      Function.Injective (fun i ↦ x i + r i) := by
  let R : Finset G := Finset.univ.image r
  have hR_card : #R = m := by
    rw [Finset.card_image_of_injective _ hr, Finset.card_fin]
  obtain ⟨e, he⟩ := exists_equiv_inj_add_of_odd_card hodd R X (hR_card.trans hX.symm)
  let rSub : Fin m → R := fun i ↦ ⟨r i, Finset.mem_image_of_mem r (Finset.mem_univ i)⟩
  have hrSub_inj : Function.Injective rSub := fun i j hij ↦ hr (congrArg Subtype.val hij)
  let x : Fin m → G := fun i ↦ (e (rSub i) : G)
  have hx_inj : Function.Injective x :=
    Subtype.val_injective.comp (e.injective.comp hrSub_inj)
  have hx_mem : ∀ i, x i ∈ X := fun i ↦ (e (rSub i)).2
  refine ⟨x, hx_inj, hx_mem, ?_, ?_⟩
  · refine Finset.eq_of_subset_of_card_le (fun y hy ↦ ?_) ?_
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
      exact hx_mem i
    · rw [Finset.card_image_of_injective _ hx_inj, Finset.card_fin, hX]
  · intro i j hij
    dsimp only [x] at hij
    have hcomm : (rSub i : G) + (e (rSub i) : G) = (rSub j : G) + (e (rSub j) : G) := by
      dsimp only [rSub]
      rw [add_comm (r i), hij, add_comm]
    exact hrSub_inj (he hcomm)

end GeneralOddAbelian

end Finset
