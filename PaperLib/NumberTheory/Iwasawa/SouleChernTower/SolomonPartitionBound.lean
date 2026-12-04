/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import PaperLib.NumberTheory.Iwasawa.SouleChernTower.TorusKunnethBase
public import PaperLib.NumberTheory.Iwasawa.SouleChernTower.UnitarySphereBetti

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Combinatorics.Enumerative.Partition.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.GetD
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Vandermonde Factorization, Bi-Symmetric Partitions, and the Solomon–Quillen Dimension Bound

Establishes the pure algebraic-combinatorial core of the Solomon–Quillen upper bound on
`H^d(GL_N(𝔽_q); 𝔽_ℓ)` under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`):

1. **Diagonal Vanishing and Vandermonde Factorization**:
   * `dvd_X_sub_X_of_diagSubst_eq_zero`: over any commutative ring `K`, if `P ∈ K[X_0, …, X_{N-1}]`
     vanishes upon substituting `X_a ↦ X_b` (`a ≠ b`), then `(X_a - X_b) ∣ P`.
   * `exists_vandermonde_mul_eq`: over an integral domain `K`, any polynomial divisible by
     `X_a - X_b` for all `0 ≤ a < b < k` factors as `vandermondePoly K N k * Q`.
   * `rename_swap_vandermondePoly`: swapping `a < b < k` negates `vandermondePoly K N k`, forcing
     the quotient `Q` of an antisymmetric polynomial to be symmetric in `{0, …, k - 1}` and
     symmetric in `{k, …, N - 1}`.
2. **Euler Odd-Distinct-Parts Bijection**:
   * `card_oddDistinctSubsets_eq_qOddStage`: the number of subsets `S ⊆ Fin M` with
     `∑ s ∈ S, (2 * s.val + 1) = m` equals `qOddStage M m`.
   * `solomon_partition_sum_le_adamsFiberBetti`: via `s_i = c_i + i` (`k^2 + 2|λ| = ∑ (2 s_i + 1)`),
     counting pairs of partitions `(λ, μ)` with `len(λ) ≤ k`, `2(|λ| + |μ|) + k^2 = d` sums over
     `k` to at most `adamsFiberBetti d`.
3. **Master Solomon–Quillen Dimension Bound (`finrank_solomonSubspace_le_adamsFiberBetti`)**:
   any subspace `V ≤ (DegTuple N d → K)` whose degree-`d` Künneth polynomials `polyOf I v` are
   orbit-determined by `I_k = {0, …, k - 1}`, antisymmetric/symmetric under swaps on `I_k` /
   `Fin N \ I_k`, and divisible by `X_a - X_b` (`a < b < k`) satisfies
   `Module.finrank K V ≤ adamsFiberBetti d`.

## References

* L. Solomon, *Invariants of finite reflection groups*, Nagoya Math. J. **22** (1963), 57–64.
* D. Quillen, *On the cohomology and K-theory of the general linear groups over a finite field*,
  Ann. of Math. (2) **96** (1972), 552–586, Sections 5–9.
-/

public noncomputable section

open MvPolynomial Module
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.TorusKunnethBase
open PaperLib.NumberTheory.Iwasawa.SouleChernTower.UnitarySphereBetti
open scoped BigOperators

namespace PaperLib.NumberTheory.Iwasawa.SouleChernTower.SolomonPartitionBound

/-! ### 1. Künneth Odd-Support / Even-Exponent Extraction and Diagonal Vanishing -/

section PolynomialExtraction

/-- Odd-degree coordinate support of a Künneth degree tuple `e : DegTuple N d`
(`\label{def:sct-spb-poly}`). -/
@[expose] def oddSupp {N d : ℕ} (e : DegTuple N d) : Finset (Fin N) :=
  Finset.univ.filter fun i : Fin N ↦ Odd (e.1 i)

/-- Halved even-exponent tuple `i ↦ e.1 i / 2` of `e : DegTuple N d`
(`\label{def:sct-spb-poly}`). -/
@[expose] def evenExp {N d : ℕ} (e : DegTuple N d) : Fin N → ℕ :=
  fun i ↦ e.1 i / 2

/-- Canonical subset `{0, …, k - 1} ⊆ Fin N` (`\label{def:sct-spb-poly}`). -/
@[expose] def firstKFinset (N k : ℕ) : Finset (Fin N) :=
  Finset.univ.filter fun i : Fin N ↦ i.val < k

/-- Coefficient polynomial `f_I ∈ K[X_0, …, X_{N-1}]` attached to `v : DegTuple N d → K` at odd
support `I ⊆ Fin N` (`\label{def:sct-spb-poly}`). -/
@[expose] def polyOf {K : Type*} [CommSemiring K] {N d : ℕ} (I : Finset (Fin N))
    (v : DegTuple N d → K) : MvPolynomial (Fin N) K :=
  ∑ e ∈ Finset.univ.filter (fun e : DegTuple N d ↦ oddSupp e = I),
    MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (evenExp e)) (v e)

@[simp] theorem mem_oddSupp {N d : ℕ} {e : DegTuple N d} {i : Fin N} :
    i ∈ oddSupp e ↔ Odd (e.1 i) := by simp [oddSupp]

@[simp] theorem evenExp_apply {N d : ℕ} (e : DegTuple N d) (i : Fin N) :
    evenExp e i = e.1 i / 2 := rfl

@[simp] theorem mem_firstKFinset {N k : ℕ} {i : Fin N} :
    i ∈ firstKFinset N k ↔ i.val < k := by simp [firstKFinset]

theorem polyOf_eq_sum {K : Type*} [CommSemiring K] {N d : ℕ} (I : Finset (Fin N))
    (v : DegTuple N d → K) :
    polyOf I v = ∑ e ∈ Finset.univ.filter (fun e : DegTuple N d ↦ oddSupp e = I),
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (evenExp e)) (v e) := rfl

lemma degTuple_eq_of_oddSupp_and_evenExp {N d : ℕ} {e₁ e₂ : DegTuple N d}
    (hodd : oddSupp e₁ = oddSupp e₂) (heven : evenExp e₁ = evenExp e₂) : e₁ = e₂ := by
  apply Subtype.ext; funext i
  have h1 : Odd (e₁.1 i) ↔ Odd (e₂.1 i) := by
    have := Finset.ext_iff.1 hodd i
    simpa [oddSupp] using this
  have h2 : e₁.1 i / 2 = e₂.1 i / 2 := congrFun heven i
  have hm : e₁.1 i % 2 = e₂.1 i % 2 := by
    by_cases ho : Odd (e₁.1 i)
    · have ho2 := h1.1 ho
      rw [Nat.odd_iff.1 ho, Nat.odd_iff.1 ho2]
    · have he1 : e₁.1 i % 2 = 0 := by
        have := Nat.not_odd_iff_even.1 ho; exact Nat.even_iff.1 this
      have he2 : e₂.1 i % 2 = 0 := by
        have := Nat.not_odd_iff_even.1 (fun h ↦ ho (h1.2 h)); exact Nat.even_iff.1 this
      rw [he1, he2]
  omega

lemma two_mul_sum_evenExp_add_card_oddSupp {N d : ℕ} (e : DegTuple N d) :
    2 * (∑ i : Fin N, evenExp e i) + (oddSupp e).card = d := by
  have hcard : (oddSupp e).card = ∑ i : Fin N, (if Odd (e.1 i) then 1 else 0) := by
    simp [oddSupp]
  rw [hcard, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans e.2
  change 2 * (e.1 i / 2) + (if Odd (e.1 i) then 1 else 0) = e.1 i
  by_cases ho : Odd (e.1 i)
  · rw [ite_eq_left ho]
    have := Nat.odd_iff.1 ho; omega
  · rw [ite_eq_right ho]
    have := Nat.even_iff.1 (Nat.not_odd_iff_even.1 ho); omega

lemma polyOf_zero {K : Type*} [CommSemiring K] {N d : ℕ} (I : Finset (Fin N)) :
    polyOf (K := K) (N := N) (d := d) I 0 = 0 := by
  simp [polyOf]

lemma polyOf_add {K : Type*} [CommSemiring K] {N d : ℕ} (I : Finset (Fin N))
    (u v : DegTuple N d → K) :
    polyOf I (u + v) = polyOf I u + polyOf I v := by
  simp only [polyOf, Pi.add_apply, map_add, Finset.sum_add_distrib]

lemma polyOf_smul {K : Type*} [CommSemiring K] {N d : ℕ} (I : Finset (Fin N)) (c : K)
    (v : DegTuple N d → K) :
    polyOf I (c • v) = c • polyOf I v := by
  simp only [polyOf, Pi.smul_apply, smul_eq_mul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [MvPolynomial.smul_monomial, smul_eq_mul]

lemma coeff_polyOf {K : Type*} [CommSemiring K] {N d : ℕ} (I : Finset (Fin N))
    (v : DegTuple N d → K) (e : DegTuple N d) (he : oddSupp e = I) :
    (polyOf I v).coeff (Finsupp.equivFunOnFinite.symm (evenExp e)) = v e := by
  classical
  simp only [polyOf, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  rw [Finset.sum_eq_single e]
  · simp
  · intro e' he' hne
    rw [Finset.mem_filter] at he'
    have hneq : Finsupp.equivFunOnFinite.symm (evenExp e') ≠
        Finsupp.equivFunOnFinite.symm (evenExp e) := fun h ↦
      hne (degTuple_eq_of_oddSupp_and_evenExp (he'.2.trans he.symm)
        (Finsupp.equivFunOnFinite.symm.injective h))
    rw [ite_eq_right hneq]
  · intro hm; exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ e, he⟩) hm

lemma coeff_polyOf_eq_zero_of_sum_ne {K : Type*} [CommSemiring K] {N d : ℕ}
    (I : Finset (Fin N)) (v : DegTuple N d → K) (α : Fin N →₀ ℕ)
    (hsum : 2 * (∑ i : Fin N, α i) + I.card ≠ d) :
    (polyOf I v).coeff α = 0 := by
  classical
  simp only [polyOf, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  refine Finset.sum_eq_zero fun e he ↦ ?_
  rw [Finset.mem_filter] at he
  have hneq : Finsupp.equivFunOnFinite.symm (evenExp e) ≠ α := fun h ↦ by
    have h1 : ∑ i : Fin N, α i = ∑ i : Fin N, evenExp e i := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← h]; rfl
    have h2 := two_mul_sum_evenExp_add_card_oddSupp e
    rw [he.2] at h2
    exact hsum (by rw [h1, h2])
  rw [ite_eq_right hneq]

lemma eq_zero_of_forall_polyOf_eq_zero {K : Type*} [CommSemiring K] {N d : ℕ}
    (v : DegTuple N d → K) (h : ∀ I : Finset (Fin N), polyOf I v = 0) : v = 0 := by
  funext e
  have hc := coeff_polyOf (oddSupp e) v e rfl
  rw [h (oddSupp e), AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hc
  exact hc.symm

/-- Linear substitution sending `X a ↦ X b` and fixing all other variables
(`\label{lem:sct-spb-diag-dvd}`). -/
@[expose] def diagSubst {K : Type*} [CommRing K] {N : ℕ} (a b : Fin N) :
    MvPolynomial (Fin N) K →ₐ[K] MvPolynomial (Fin N) K :=
  MvPolynomial.aeval (Function.update (fun i : Fin N ↦ MvPolynomial.X i) a (MvPolynomial.X b))

/-- **Diagonal Vanishing Divisibility**: if `diagSubst a b P = 0` (`a ≠ b`), then
`(X a - X b) ∣ P` in `MvPolynomial (Fin N) K` (`\label{lem:sct-spb-diag-dvd}`). -/
theorem dvd_X_sub_X_of_diagSubst_eq_zero {K : Type*} [CommRing K] {N : ℕ}
    {a b : Fin N} (hab : a ≠ b) (P : MvPolynomial (Fin N) K) (hP : diagSubst a b P = 0) :
    (MvPolynomial.X a - MvPolynomial.X b : MvPolynomial (Fin N) K) ∣ P := by
  classical
  -- Transport `a` to `none` via `Option {i : Fin N // i ≠ a} ≃ Fin N`
  let e : Option {i : Fin N // i ≠ a} ≃ Fin N :=
    { toFun := fun o ↦ o.elim a Subtype.val
      invFun := fun i ↦ if h : i = a then none else some ⟨i, h⟩
      left_inv := fun o ↦ by
        cases o with
        | none => simp
        | some x => simp [x.2]
      right_inv := fun i ↦ by
        by_cases h : i = a
        · subst h; simp
        · simp [h] }
  let b' : {i : Fin N // i ≠ a} := ⟨b, hab.symm⟩
  let Φ : MvPolynomial (Fin N) K ≃ₐ[K] Polynomial (MvPolynomial {i : Fin N // i ≠ a} K) :=
    (MvPolynomial.renameEquiv K e.symm).trans (MvPolynomial.optionEquivLeft K _)
  let ψ : MvPolynomial {i : Fin N // i ≠ a} K →ₐ[K] MvPolynomial (Fin N) K :=
    MvPolynomial.rename Subtype.val
  have heval_comm : ∀ Q : MvPolynomial (Fin N) K,
      ψ (Polynomial.eval (MvPolynomial.X b') (Φ Q)) = diagSubst a b Q := fun Q ↦ by
    induction Q using MvPolynomial.induction_on with
    | C r => simp [Φ, ψ, diagSubst]
    | add p q hp hq => simp only [map_add, Polynomial.eval_add, hp, hq]
    | mul_X p i hp =>
      simp only [map_mul, Polynomial.eval_mul, hp]
      congr 1
      by_cases hia : i = a
      · subst hia
        have hs : e.symm i = none := by simp [e]
        simp only [Φ, AlgEquiv.trans_apply, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X,
          hs, MvPolynomial.optionEquivLeft_X_none, Polynomial.eval_X, ψ, diagSubst,
          MvPolynomial.aeval_X, Function.update_self, b']
      · have hs : e.symm i = some ⟨i, hia⟩ := by simp [e, hia]
        simp only [Φ, AlgEquiv.trans_apply, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X,
          hs, MvPolynomial.optionEquivLeft_X_some, Polynomial.eval_C, ψ, diagSubst,
          MvPolynomial.aeval_X, Function.update_of_ne hia]
  have hψ_inj : Function.Injective ψ := MvPolynomial.rename_injective _ Subtype.val_injective
  have hroot : Polynomial.IsRoot (Φ P) (MvPolynomial.X b') := by
    rw [Polynomial.IsRoot.def]
    apply hψ_inj
    rw [heval_comm, hP, map_zero]
  obtain ⟨Q, hQ⟩ := Polynomial.dvd_iff_isRoot.2 hroot
  refine ⟨Φ.symm Q, ?_⟩
  apply Φ.injective
  rw [map_mul, map_sub, AlgEquiv.apply_symm_apply, hQ]
  congr 1
  have ha : e.symm a = none := by simp [e]
  have hb : e.symm b = some b' := by simp [e, b', hab.symm]
  simp [Φ, ha, hb]

/-- Over a field of characteristic `≠ 2`, swap-antisymmetry implies `(X a - X b) ∣ P`
(`\label{lem:sct-spb-diag-dvd}`). -/
theorem dvd_X_sub_X_of_rename_swap_neg {K : Type*} [Field K] {N : ℕ}
    (h2 : (2 : K) ≠ 0) {a b : Fin N} (hab : a ≠ b) (P : MvPolynomial (Fin N) K)
    (hneg : MvPolynomial.rename (Equiv.swap a b) P = -P) :
    (MvPolynomial.X a - MvPolynomial.X b : MvPolynomial (Fin N) K) ∣ P := by
  refine dvd_X_sub_X_of_diagSubst_eq_zero hab P ?_
  have hcomp : (diagSubst a b).comp (MvPolynomial.rename (Equiv.swap a b)) =
      diagSubst (K := K) a b := by
    apply MvPolynomial.algHom_ext; intro i
    simp only [AlgHom.comp_apply, MvPolynomial.rename_X, diagSubst, MvPolynomial.aeval_X]
    by_cases hia : i = a
    · subst hia; simp [Function.update_of_ne hab.symm]
    · by_cases hib : i = b
      · subst hib; simp [Function.update_of_ne hab.symm]
      · rw [Equiv.swap_apply_of_ne_of_ne hia hib, Function.update_of_ne hia]
  have hfix : diagSubst a b P = -diagSubst a b P := by
    calc diagSubst a b P
        = (diagSubst a b).comp (MvPolynomial.rename (Equiv.swap a b)) P := by rw [hcomp]
      _ = diagSubst a b (MvPolynomial.rename (Equiv.swap a b) P) := rfl
      _ = diagSubst a b (-P) := by rw [hneg]
      _ = -diagSubst a b P := map_neg _ _
  have h2P : (2 : K) • diagSubst a b P = 0 := by
    rw [two_smul]; exact add_eq_zero_iff_eq_neg.2 hfix
  have := congrArg ((2 : K)⁻¹ • ·) h2P
  rwa [smul_smul, inv_mul_cancel₀ h2, one_smul, smul_zero] at this

end PolynomialExtraction

/-! ### 2. Vandermonde Factorization and Quotient Bi-Symmetry -/

section VandermondeFactorization

/-- Ordered pairs `(a, b)` with `a < b < k` in `Fin N` (`\label{def:sct-spb-vdm}`). -/
@[expose] def ltPairs (N k : ℕ) : Finset (Fin N × Fin N) :=
  (firstKFinset N k ×ˢ firstKFinset N k).filter fun p ↦ p.1 < p.2

@[simp] theorem mem_ltPairs {N k : ℕ} {p : Fin N × Fin N} :
    p ∈ ltPairs N k ↔ p.1 ∈ firstKFinset N k ∧ p.2 ∈ firstKFinset N k ∧ p.1 < p.2 := by
  simp [ltPairs, and_assoc]

/-- Vandermonde polynomial `Δ_k = ∏_{0 ≤ a < b < k} (X a - X b)` in `MvPolynomial (Fin N) K`
(`\label{def:sct-spb-vdm}`). -/
@[expose] def vandermondePoly (K : Type*) [CommRing K] (N k : ℕ) : MvPolynomial (Fin N) K :=
  ∏ p ∈ ltPairs N k, (MvPolynomial.X p.1 - MvPolynomial.X p.2)

private lemma card_firstKFinset {N k : ℕ} (hk : k ≤ N) :
    (firstKFinset N k).card = k := by
  have hbij : firstKFinset N k = (Finset.univ : Finset (Fin k)).map
      ⟨Fin.castLE hk, Fin.castLE_injective hk⟩ := by
    ext x
    simp only [firstKFinset, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    exact ⟨fun hx ↦ ⟨⟨x.val, hx⟩, Fin.ext rfl⟩, fun ⟨i, hi⟩ ↦ by rw [← hi]; exact i.isLt⟩
  rw [hbij, Finset.card_map, Finset.card_univ, Fintype.card_fin]

private lemma ltPairs_card {N k : ℕ} (hk : k ≤ N) :
    2 * (ltPairs N k).card = k * (k - 1) := by
  have hcardK : (firstKFinset N k).card = k := card_firstKFinset hk
  let gtPairs := (firstKFinset N k ×ˢ firstKFinset N k).filter fun p ↦ p.2 < p.1
  let eqPairs := (firstKFinset N k ×ˢ firstKFinset N k).filter fun p ↦ p.1 = p.2
  have hgt_card : gtPairs.card = (ltPairs N k).card := by
    refine Finset.card_bij (fun p _ ↦ (p.2, p.1))
      (fun p hp ↦ by
        simp only [gtPairs, ltPairs, Finset.mem_filter, Finset.mem_product] at hp ⊢
        exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩)
      (fun p₁ _ p₂ _ h ↦ Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
      (fun p hp ↦ ⟨(p.2, p.1), by
        simp only [gtPairs, ltPairs, Finset.mem_filter, Finset.mem_product] at hp ⊢
        exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩, rfl⟩)
  have heq_card : eqPairs.card = k := by
    rw [← hcardK]
    refine Finset.card_bij (fun p _ ↦ p.1)
      (fun p hp ↦ (Finset.mem_product.1 (Finset.mem_filter.1 hp).1).1)
      (fun p₁ hp₁ p₂ hp₂ h ↦ Prod.ext h
        ((Finset.mem_filter.1 hp₁).2.symm.trans (h.trans (Finset.mem_filter.1 hp₂).2)))
      (fun x hx ↦ ⟨(x, x), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hx, hx⟩, rfl⟩, rfl⟩)
  have hunion : firstKFinset N k ×ˢ firstKFinset N k = (ltPairs N k ∪ gtPairs) ∪ eqPairs := by
    ext ⟨a, b⟩
    simp only [ltPairs, gtPairs, eqPairs, Finset.mem_union, Finset.mem_filter, Finset.mem_product]
    constructor
    · intro h
      rcases lt_trichotomy a b with hlt | heq | hgt
      · exact Or.inl (Or.inl ⟨h, hlt⟩)
      · exact Or.inr ⟨h, heq⟩
      · exact Or.inl (Or.inr ⟨h, hgt⟩)
    · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
  have hdisj1 : Disjoint (ltPairs N k) gtPairs := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    exact lt_asymm (Finset.mem_filter.1 h1).2 (Finset.mem_filter.1 h2).2
  have hdisj2 : Disjoint (ltPairs N k ∪ gtPairs) eqPairs := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    have heq := (Finset.mem_filter.1 h2).2
    rcases Finset.mem_union.1 h1 with hlt | hgt
    · exact ne_of_lt (Finset.mem_filter.1 hlt).2 heq
    · exact ne_of_gt (Finset.mem_filter.1 hgt).2 heq
  have htot := congrArg Finset.card hunion
  rw [Finset.card_product, hcardK, Finset.card_union_of_disjoint hdisj2,
    Finset.card_union_of_disjoint hdisj1, hgt_card, heq_card] at htot
  cases k with
  | zero => simp at htot; omega
  | succ k' =>
    have : (k' + 1) * (k' + 1) = (k' + 1) * k' + (k' + 1) := by ring
    simp only [Nat.add_sub_cancel]
    omega

private lemma X_sub_X_ne_zero {K : Type*} [CommRing K] [Nontrivial K] {N : ℕ}
    {a b : Fin N} (hab : a ≠ b) :
    (MvPolynomial.X a - MvPolynomial.X b : MvPolynomial (Fin N) K) ≠ 0 := by
  intro h0
  have hc := congrArg (fun P : MvPolynomial (Fin N) K ↦ P.coeff (Finsupp.single a 1)) h0
  have hne : Finsupp.single b (1 : ℕ) ≠ Finsupp.single a 1 :=
    (Finsupp.single_left_injective (by decide : (1 : ℕ) ≠ 0)).ne hab.symm
  rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_X, MvPolynomial.coeff_X,
    ite_eq_left rfl, ite_eq_right hne, sub_zero, AddMonoidAlgebra.coeff_zero,
    Finsupp.zero_apply] at hc
  exact one_ne_zero hc

private lemma vandermondePoly_ne_zero (K : Type*) [CommRing K] [IsDomain K] (N k : ℕ) :
    vandermondePoly K N k ≠ 0 := by
  rw [vandermondePoly, Finset.prod_ne_zero_iff]
  intro p hp
  exact X_sub_X_ne_zero (ne_of_lt (Finset.mem_filter.1 hp).2)

/-- **Vandermonde Factorization Theorem**: over an integral domain `K`, any polynomial `P`
divisible by `X a - X b` for every `0 ≤ a < b < k` is divisible by `vandermondePoly K N k`
(`\label{thm:sct-spb-vdm-factor}`). -/
theorem exists_vandermonde_mul_eq {K : Type*} [CommRing K] [IsDomain K] {N k : ℕ}
    (P : MvPolynomial (Fin N) K)
    (hdvd : ∀ a b : Fin N, a < b → b.val < k →
      (MvPolynomial.X a - MvPolynomial.X b : MvPolynomial (Fin N) K) ∣ P) :
    ∃ Q : MvPolynomial (Fin N) K, P = vandermondePoly K N k * Q := by
  classical
  have hgen : ∀ S : Finset (Fin N × Fin N), S ⊆ ltPairs N k →
      ∃ Q : MvPolynomial (Fin N) K,
        P = (∏ p ∈ S, (MvPolynomial.X p.1 - MvPolynomial.X p.2)) * Q := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro _; exact ⟨P, by simp⟩
    | insert p₀ S hp₀ ih =>
      intro hsub
      obtain ⟨Q, hQ⟩ := ih (Finset.Subset.trans (Finset.subset_insert p₀ S) hsub)
      have hp₀_mem : p₀ ∈ ltPairs N k := hsub (Finset.mem_insert_self p₀ S)
      have hp₀_lt : p₀.1 < p₀.2 := (Finset.mem_filter.1 hp₀_mem).2
      have hp₀_bk : p₀.2.val < k :=
        (Finset.mem_filter.1 (Finset.mem_product.1 (Finset.mem_filter.1 hp₀_mem).1).2).2
      have hne : p₀.1 ≠ p₀.2 := ne_of_lt hp₀_lt
      have hdvd0 : diagSubst p₀.1 p₀.2 P = 0 := by
        obtain ⟨R, hR⟩ := hdvd p₀.1 p₀.2 hp₀_lt hp₀_bk
        rw [hR, map_mul, map_sub, diagSubst, MvPolynomial.aeval_X, MvPolynomial.aeval_X,
          Function.update_self, Function.update_of_ne hne.symm, sub_self, zero_mul]
      rw [hQ, map_mul] at hdvd0
      have hprod_ne : diagSubst p₀.1 p₀.2
          (∏ p ∈ S, (MvPolynomial.X p.1 - MvPolynomial.X p.2 : MvPolynomial (Fin N) K)) ≠ 0 := by
        rw [map_prod, Finset.prod_ne_zero_iff]
        intro p hp hzero
        have hp_mem : p ∈ ltPairs N k := hsub (Finset.mem_insert_of_mem hp)
        have hp_lt : p.1 < p.2 := (Finset.mem_filter.1 hp_mem).2
        have hne_p : p ≠ p₀ := fun h ↦ hp₀ (h ▸ hp)
        let f : Fin N → Fin N := Function.update id p₀.1 p₀.2
        have hfeq : f p.1 ≠ f p.2 := by
          intro hfeq
          dsimp [f] at hfeq
          by_cases h1 : p.1 = p₀.1 <;> by_cases h2 : p.2 = p₀.1
          · exact ne_of_lt hp_lt (h1.trans h2.symm)
          · simp only [h1, Function.update_self, Function.update_of_ne h2, id_eq] at hfeq
            exact hne_p (Prod.ext h1 hfeq.symm)
          · simp only [Function.update_of_ne h1, h2, Function.update_self, id_eq] at hfeq
            rw [h2, hfeq] at hp_lt
            exact lt_asymm hp₀_lt hp_lt
          · simp only [Function.update_of_ne h1, Function.update_of_ne h2, id_eq] at hfeq
            exact ne_of_lt hp_lt hfeq
        have hsub_val : diagSubst p₀.1 p₀.2
            (MvPolynomial.X p.1 - MvPolynomial.X p.2 : MvPolynomial (Fin N) K) =
            MvPolynomial.X (f p.1) - MvPolynomial.X (f p.2) := by
          simp only [map_sub, diagSubst, MvPolynomial.aeval_X, f]
          congr 1
          · by_cases h1 : p.1 = p₀.1 <;> simp [h1]
          · by_cases h2 : p.2 = p₀.1 <;> simp [h2]
        rw [hsub_val] at hzero
        exact X_sub_X_ne_zero hfeq hzero
      have hQ0 : diagSubst p₀.1 p₀.2 Q = 0 := (mul_eq_zero.1 hdvd0).resolve_left hprod_ne
      obtain ⟨R, hR⟩ := dvd_X_sub_X_of_diagSubst_eq_zero hne Q hQ0
      refine ⟨R, ?_⟩
      rw [Finset.prod_insert hp₀, hQ, hR]; ring
  exact hgen (ltPairs N k) Finset.Subset.rfl

/-- Swapping `a < b < k` negates `vandermondePoly K N k` (`\label{prop:sct-spb-vdm-swap}`). -/
theorem rename_swap_vandermondePoly (K : Type*) [CommRing K] {N k : ℕ}
    {a b : Fin N} (hab : a < b) (hb : b.val < k) :
    MvPolynomial.rename (Equiv.swap a b) (vandermondePoly K N k) = -vandermondePoly K N k := by
  classical
  let σ : Equiv.Perm (Fin N) := Equiv.swap a b
  have hσ2 : ∀ x : Fin N, σ (σ x) = x := Equiv.swap_apply_self a b
  have hσ_mem : ∀ i : Fin N, i ∈ firstKFinset N k → σ i ∈ firstKFinset N k := fun i hi ↦ by
    simp only [firstKFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    by_cases hia : i = a
    · subst hia; simp [σ, hb]
    · by_cases hib : i = b
      · subst hib; simp only [σ, Equiv.swap_apply_right]; exact lt_trans hab hb
      · rw [Equiv.swap_apply_of_ne_of_ne hia hib]; exact hi
  let τ : Fin N × Fin N → Fin N × Fin N := fun p ↦
    if σ p.1 < σ p.2 then (σ p.1, σ p.2) else (σ p.2, σ p.1)
  have hτ_mem : ∀ p ∈ ltPairs N k, τ p ∈ ltPairs N k := fun p hp ↦ by
    simp only [ltPairs, Finset.mem_filter, Finset.mem_product] at hp ⊢
    have hne : σ p.1 ≠ σ p.2 := σ.injective.ne (ne_of_lt hp.2)
    by_cases h : σ p.1 < σ p.2
    · simp only [τ, ite_eq_left h]
      exact ⟨⟨hσ_mem p.1 hp.1.1, hσ_mem p.2 hp.1.2⟩, h⟩
    · simp only [τ, ite_eq_right h]
      exact ⟨⟨hσ_mem p.2 hp.1.2, hσ_mem p.1 hp.1.1⟩, lt_of_le_of_ne (not_lt.1 h) hne.symm⟩
  have hτ_inv : ∀ p ∈ ltPairs N k, τ (τ p) = p := fun p hp ↦ by
    have hlt : p.1 < p.2 := (Finset.mem_filter.1 hp).2
    by_cases h : σ p.1 < σ p.2
    · simp only [τ, ite_eq_left h, hσ2, ite_eq_left hlt]
    · have hgt : ¬ p.2 < p.1 := not_lt.2 (le_of_lt hlt)
      simp only [τ, ite_eq_right h, hσ2, ite_eq_right hgt]
  let sgn : Fin N × Fin N → K := fun p ↦ if σ p.1 < σ p.2 then 1 else -1
  have hterm : ∀ p ∈ ltPairs N k,
      MvPolynomial.rename σ (MvPolynomial.X p.1 - MvPolynomial.X p.2 : MvPolynomial (Fin N) K) =
        MvPolynomial.C (sgn p) * (MvPolynomial.X (τ p).1 - MvPolynomial.X (τ p).2) := fun p _ ↦ by
    simp only [map_sub, MvPolynomial.rename_X, sgn, τ]
    by_cases h : σ p.1 < σ p.2
    · simp [h]
    · simp [h]
  rw [vandermondePoly, map_prod, Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, ← map_prod]
  have hprod_eq : ∏ p ∈ ltPairs N k,
        (MvPolynomial.X (τ p).1 - MvPolynomial.X (τ p).2 : MvPolynomial (Fin N) K) =
      vandermondePoly K N k :=
    Finset.prod_nbij' τ τ hτ_mem hτ_mem hτ_inv hτ_inv (fun _ _ ↦ rfl)
  rw [hprod_eq]
  -- Count inversions of `σ = Equiv.swap a b` on `ltPairs N k`: `{ (a, b) } ∪ midA ∪ midB`
  let invSet := (ltPairs N k).filter fun p ↦ ¬ σ p.1 < σ p.2
  have hsgn_prod : ∏ p ∈ ltPairs N k, sgn p = (-1 : K) ^ invSet.card := by
    rw [← Finset.prod_filter_mul_prod_filter_not (ltPairs N k) (fun p ↦ σ p.1 < σ p.2)]
    have h1 : ∏ p ∈ (ltPairs N k).filter (fun p ↦ σ p.1 < σ p.2), sgn p = 1 :=
      Finset.prod_eq_one fun p hp ↦ by simp [sgn, (Finset.mem_filter.1 hp).2]
    have h2 : ∏ p ∈ invSet, sgn p = (-1 : K) ^ invSet.card := by
      rw [← Finset.prod_const]
      refine Finset.prod_congr rfl fun p hp ↦ ?_
      simp [sgn, (Finset.mem_filter.1 hp).2]
    rw [h1, one_mul]; exact h2
  let mid := Finset.univ.filter fun c : Fin N ↦ a < c ∧ c < b
  let midA := mid.image fun c ↦ (a, c)
  let midB := mid.image fun c ↦ (c, b)
  have hinv_eq : invSet = insert (a, b) (midA ∪ midB) := by
    ext ⟨i, j⟩
    simp only [invSet, ltPairs, midA, midB, mid, Finset.mem_insert, Finset.mem_union,
      Finset.mem_image, Finset.mem_filter, Finset.mem_product, firstKFinset, Finset.mem_univ,
      true_and, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨⟨hi, hj⟩, hij⟩, hnot⟩
      by_cases hia : i = a
      · subst hia
        by_cases hjb : j = b
        · exact Or.inl ⟨rfl, hjb⟩
        · right; left; refine ⟨j, ⟨hij, ?_⟩, rfl, rfl⟩
          have hσj : σ j = j := Equiv.swap_apply_of_ne_of_ne (ne_of_gt hij) hjb
          have hσa : σ i = b := Equiv.swap_apply_left i b
          rw [hσa, hσj] at hnot
          exact lt_of_le_of_ne (not_lt.1 hnot) hjb
      · by_cases hjb : j = b
        · subst hjb
          right; right; refine ⟨i, ⟨?_, hij⟩, rfl, rfl⟩
          have hσi : σ i = i := Equiv.swap_apply_of_ne_of_ne hia (ne_of_lt hij)
          have hσb : σ j = a := Equiv.swap_apply_right a j
          rw [hσi, hσb] at hnot
          exact lt_of_le_of_ne (not_lt.1 hnot) (Ne.symm hia)
        · exfalso
          by_cases hib : i = b
          · subst hib
            have hσi : σ i = a := Equiv.swap_apply_right a i
            have hσj : σ j = j := Equiv.swap_apply_of_ne_of_ne (ne_of_gt (lt_trans hab hij)) hjb
            rw [hσi, hσj] at hnot
            exact hnot (lt_trans hab hij)
          · by_cases hja : j = a
            · subst hja
              have hσi : σ i = i := Equiv.swap_apply_of_ne_of_ne hia (ne_of_lt (lt_trans hij hab))
              have hσj : σ j = b := Equiv.swap_apply_left j b
              rw [hσi, hσj] at hnot
              exact hnot (lt_trans hij hab)
            · rw [Equiv.swap_apply_of_ne_of_ne hia hib, Equiv.swap_apply_of_ne_of_ne hja hjb]
                at hnot
              exact hnot hij
    · rintro (⟨rfl, rfl⟩ | ⟨c, ⟨hac, hcb⟩, rfl, rfl⟩ | ⟨c, ⟨hac, hcb⟩, rfl, rfl⟩)
      · refine ⟨⟨⟨lt_trans hab hb, hb⟩, hab⟩, ?_⟩
        simp only [σ, Equiv.swap_apply_left, Equiv.swap_apply_right]
        exact not_lt.2 (le_of_lt hab)
      · refine ⟨⟨⟨lt_trans hab hb, lt_trans hcb hb⟩, hac⟩, ?_⟩
        rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne (ne_of_gt hac) (ne_of_lt hcb)]
        exact not_lt.2 (le_of_lt hcb)
      · refine ⟨⟨⟨lt_trans hcb hb, hb⟩, hcb⟩, ?_⟩
        rw [Equiv.swap_apply_of_ne_of_ne (ne_of_gt hac) (ne_of_lt hcb), Equiv.swap_apply_right]
        exact not_lt.2 (le_of_lt hac)
  have hab_not : (a, b) ∉ midA ∪ midB := by
    intro h
    rcases Finset.mem_union.1 h with h1 | h2
    · obtain ⟨c, hc, hce⟩ := Finset.mem_image.1 h1
      exact ne_of_lt (Finset.mem_filter.1 hc).2.2 (congrArg Prod.snd hce)
    · obtain ⟨c, hc, hce⟩ := Finset.mem_image.1 h2
      exact ne_of_lt (Finset.mem_filter.1 hc).2.1 (congrArg Prod.fst hce).symm
  have hdisjAB : Disjoint midA midB := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    obtain ⟨c₁, _, rfl⟩ := Finset.mem_image.1 h1
    obtain ⟨c₂, hc₂, h2'⟩ := Finset.mem_image.1 h2
    exact ne_of_gt (Finset.mem_filter.1 hc₂).2.1 (congrArg Prod.fst h2')
  have hcardA : midA.card = mid.card :=
    Finset.card_image_of_injective _ fun _ _ h ↦ congrArg Prod.snd h
  have hcardB : midB.card = mid.card :=
    Finset.card_image_of_injective _ fun _ _ h ↦ congrArg Prod.fst h
  have hinv_card : invSet.card = 2 * mid.card + 1 := by
    rw [hinv_eq, Finset.card_insert_of_notMem hab_not, Finset.card_union_of_disjoint hdisjAB,
      hcardA, hcardB]
    omega
  rw [hsgn_prod, hinv_card, Odd.neg_one_pow ⟨mid.card, rfl⟩, map_neg, map_one, neg_one_mul]
  rfl

/-- Swapping `a, b ≥ k` fixes `vandermondePoly K N k` (`\label{prop:sct-spb-vdm-swap}`). -/
theorem rename_swap_vandermondePoly_compl (K : Type*) [CommRing K] {N k : ℕ}
    {a b : Fin N} (ha : k ≤ a.val) (hb : k ≤ b.val) :
    MvPolynomial.rename (Equiv.swap a b) (vandermondePoly K N k) = vandermondePoly K N k := by
  rw [vandermondePoly, map_prod]
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  have h1 : p.1.val < k :=
    (Finset.mem_filter.1 (Finset.mem_product.1 (Finset.mem_filter.1 hp).1).1).2
  have h2 : p.2.val < k :=
    (Finset.mem_filter.1 (Finset.mem_product.1 (Finset.mem_filter.1 hp).1).2).2
  have hne1a : p.1 ≠ a := fun h ↦ by rw [h] at h1; omega
  have hne1b : p.1 ≠ b := fun h ↦ by rw [h] at h1; omega
  have hne2a : p.2 ≠ a := fun h ↦ by rw [h] at h2; omega
  have hne2b : p.2 ≠ b := fun h ↦ by rw [h] at h2; omega
  simp only [map_sub, MvPolynomial.rename_X, Equiv.swap_apply_of_ne_of_ne hne1a hne1b,
    Equiv.swap_apply_of_ne_of_ne hne2a hne2b]

private lemma vandermondePoly_isHomogeneous (K : Type*) [CommRing K] (N k : ℕ) :
    (vandermondePoly K N k).IsHomogeneous (ltPairs N k).card := by
  have hgen : ∀ S : Finset (Fin N × Fin N),
      (∏ p ∈ S, (MvPolynomial.X p.1 - MvPolynomial.X p.2 : MvPolynomial (Fin N) K)).IsHomogeneous
        S.card := by
    intro S
    induction S using Finset.induction_on with
    | empty => simpa using MvPolynomial.isHomogeneous_one (Fin N) K
    | insert p S hp ih =>
      rw [Finset.prod_insert hp, Finset.card_insert_of_notMem hp, add_comm]
      have hlin : (MvPolynomial.X p.1 - MvPolynomial.X p.2 : MvPolynomial (Fin N) K).IsHomogeneous
          1 := (MvPolynomial.isHomogeneous_X K p.1).sub (MvPolynomial.isHomogeneous_X K p.2)
      exact hlin.mul ih
  exact hgen (ltPairs N k)

private lemma homogeneousComponent_mul_left {K : Type*} [CommRing K] {N m : ℕ}
    {P Q : MvPolynomial (Fin N) K} (hP : P.IsHomogeneous m) (r : ℕ) :
    MvPolynomial.homogeneousComponent (m + r) (P * Q) =
      P * MvPolynomial.homogeneousComponent r Q := by
  conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent (φ := Q), Finset.mul_sum, map_sum]
  by_cases hr : r ≤ Q.totalDegree
  · rw [Finset.sum_eq_single r]
    · exact MvPolynomial.homogeneousComponent_eq_self
        (hP.mul (MvPolynomial.homogeneousComponent_isHomogeneous r Q))
    · intro j _ hjr
      rw [MvPolynomial.homogeneousComponent_of_mem
        (hP.mul (MvPolynomial.homogeneousComponent_isHomogeneous j Q)),
        ite_eq_right (by omega)]
    · intro hm; exact absurd (Finset.mem_range.2 (by omega)) hm
  · have hQr0 : MvPolynomial.homogeneousComponent r Q = 0 :=
      MvPolynomial.homogeneousComponent_eq_zero r Q (by omega)
    rw [hQr0, mul_zero]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    rw [MvPolynomial.homogeneousComponent_of_mem
      (hP.mul (MvPolynomial.homogeneousComponent_isHomogeneous j Q)),
      ite_eq_right (by omega)]

private lemma isHomogeneous_of_mul_homogeneous {K : Type*} [CommRing K] [IsDomain K] {N m n : ℕ}
    {P Q : MvPolynomial (Fin N) K} (hP : P.IsHomogeneous m) (hP0 : P ≠ 0)
    (hPQ : (P * Q).IsHomogeneous (m + n)) : Q.IsHomogeneous n := by
  intro d hd
  by_contra hne
  have hwt : (Finsupp.weight (1 : Fin N → ℕ)) d = d.degree := by
    change d.sum (fun _ c ↦ c • (1 : ℕ)) = ∑ i ∈ d.support, d i
    simp [Finsupp.sum]
  rw [hwt] at hne
  have h0 : P * MvPolynomial.homogeneousComponent d.degree Q = 0 := by
    rw [← homogeneousComponent_mul_left hP d.degree,
      MvPolynomial.homogeneousComponent_of_mem hPQ, ite_eq_right (by omega)]
  have hcomp0 : MvPolynomial.homogeneousComponent d.degree Q = 0 :=
    (mul_eq_zero.1 h0).resolve_left hP0
  have hc := congrArg (fun R : MvPolynomial (Fin N) K ↦ R.coeff d) hcomp0
  rw [MvPolynomial.coeff_homogeneousComponent, ite_eq_left rfl,
    AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hc
  exact hd hc

private lemma eq_zero_of_mul_homogeneous_lt {K : Type*} [CommRing K] [IsDomain K] {N m r : ℕ}
    {P Q : MvPolynomial (Fin N) K} (hP : P.IsHomogeneous m) (hP0 : P ≠ 0)
    (hPQ : (P * Q).IsHomogeneous r) (hlt : r < m) : Q = 0 := by
  ext d
  rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  have h0 : P * MvPolynomial.homogeneousComponent d.degree Q = 0 := by
    rw [← homogeneousComponent_mul_left hP d.degree,
      MvPolynomial.homogeneousComponent_of_mem hPQ, ite_eq_right (by omega)]
  have hcomp0 : MvPolynomial.homogeneousComponent d.degree Q = 0 :=
    (mul_eq_zero.1 h0).resolve_left hP0
  have hc := congrArg (fun R : MvPolynomial (Fin N) K ↦ R.coeff d) hcomp0
  rwa [MvPolynomial.coeff_homogeneousComponent, ite_eq_left rfl,
    AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hc

private lemma rename_eq_of_swap_invariance {K : Type*} [CommRing K] {N : ℕ}
    (S : Finset (Fin N)) (Q : MvPolynomial (Fin N) K)
    (hswap : ∀ a ∈ S, ∀ b ∈ S, MvPolynomial.rename (Equiv.swap a b) Q = Q) :
    ∀ w : Equiv.Perm (Fin N), (∀ i ∉ S, w i = i) → MvPolynomial.rename w Q = Q := by
  classical
  have hind : ∀ c : ℕ, ∀ w : Equiv.Perm (Fin N),
      (∀ i ∉ S, w i = i) → (S.filter fun i ↦ w i ≠ i).card ≤ c →
      MvPolynomial.rename w Q = Q := by
    intro c
    induction c with
    | zero =>
      intro w hfix hc
      have hw : w = 1 := Equiv.ext fun i ↦ by
        by_cases hi : i ∈ S
        · by_contra hne
          have hpos : 0 < (S.filter fun j ↦ w j ≠ j).card :=
            Finset.card_pos.2 ⟨i, Finset.mem_filter.2 ⟨hi, hne⟩⟩
          omega
        · exact hfix i hi
      rw [hw]; simp
    | succ c ih =>
      intro w hfix hc
      by_cases hne : (S.filter fun i ↦ w i ≠ i).Nonempty
      · obtain ⟨i₀, hi₀⟩ := hne
        have hi₀S : i₀ ∈ S := (Finset.mem_filter.1 hi₀).1
        have hwi₀ : w i₀ ≠ i₀ := (Finset.mem_filter.1 hi₀).2
        have hwi₀S : w i₀ ∈ S := by
          by_contra hnot
          exact hwi₀ (w.injective (hfix (w i₀) hnot))
        let σ := Equiv.swap i₀ (w i₀)
        let w' : Equiv.Perm (Fin N) := σ * w
        have hw'_fix : ∀ i ∉ S, w' i = i := fun i hi ↦ by
          change σ (w i) = i
          rw [hfix i hi]
          exact Equiv.swap_apply_of_ne_of_ne (fun h ↦ hi (h ▸ hi₀S)) (fun h ↦ hi (h ▸ hwi₀S))
        have hw'_sub : (S.filter fun i ↦ w' i ≠ i) ⊆ (S.filter fun i ↦ w i ≠ i).erase i₀ := by
          intro i hi
          rw [Finset.mem_filter] at hi
          rw [Finset.mem_erase, Finset.mem_filter]
          have hne_i₀ : i ≠ i₀ := fun h ↦ by
            subst h; apply hi.2; change σ (w i) = i; simp [σ]
          refine ⟨hne_i₀, hi.1, fun hwi ↦ hi.2 ?_⟩
          change σ (w i) = i; rw [hwi]
          exact Equiv.swap_apply_of_ne_of_ne hne_i₀ (fun h ↦ hwi₀ (w.injective (h ▸ hwi)))
        have hw'_card : (S.filter fun i ↦ w' i ≠ i).card ≤ c := by
          have h1 := Finset.card_le_card hw'_sub
          rw [Finset.card_erase_of_mem hi₀] at h1
          omega
        have hrec := ih w' hw'_fix hw'_card
        have hw_eq : (w : Fin N → Fin N) = σ ∘ w' := by
          funext i; change w i = σ (σ (w i)); simp [σ]
        have hr : MvPolynomial.rename w Q = MvPolynomial.rename σ (MvPolynomial.rename w' Q) := by
          rw [MvPolynomial.rename_rename, ← hw_eq]
        rw [hr, hrec]
        exact hswap i₀ hi₀S (w i₀) hwi₀S
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        exact ih w hfix (by rw [hne]; simp)
  intro w hfix
  exact hind (S.filter fun i ↦ w i ≠ i).card w hfix le_rfl

end VandermondeFactorization

/-! ### 3. Euler Odd-Distinct-Parts Bijection and Solomon–Quillen Partition Count -/

section EulerBijection

/-- Subsets `S ⊆ Fin M` whose odd weights `2 * s + 1` sum to `m`
(`\label{def:sct-spb-euler}`). -/
@[expose] def OddDistinctSubsets (M m : ℕ) : Type :=
  {S : Finset (Fin M) // ∑ s ∈ S, (2 * s.val + 1) = m}

instance instFintypeOddDistinctSubsets (M m : ℕ) : Fintype (OddDistinctSubsets M m) :=
  Subtype.fintype _

/-- **Exact Cardinality of Odd-Distinct Subsets**:
`Fintype.card (OddDistinctSubsets M m) = qOddStage M m` (`\label{lem:sct-spb-euler}`). -/
theorem card_oddDistinctSubsets_eq_qOddStage (M : ℕ) :
    ∀ m : ℕ, Fintype.card (OddDistinctSubsets M m) = qOddStage M m := by
  induction M with
  | zero =>
    intro m
    by_cases hm : m = 0
    · subst hm
      have : Unique (OddDistinctSubsets 0 0) :=
        ⟨⟨⟨∅, by simp⟩⟩, fun ⟨S, _⟩ ↦ Subtype.ext (by ext i; exact Fin.elim0 i)⟩
      rw [Fintype.card_unique, qOddStage_zero, ite_eq_left rfl]
    · have : IsEmpty (OddDistinctSubsets 0 m) :=
        ⟨fun ⟨S, hS⟩ ↦ hm (by
          have hE : S = ∅ := by ext i; exact Fin.elim0 i
          rw [hE] at hS; simpa using hS.symm)⟩
      rw [Fintype.card_eq_zero, qOddStage_zero, ite_eq_right hm]
  | succ M ih =>
    intro m
    classical
    let A := {x : OddDistinctSubsets (M + 1) m // Fin.last M ∉ x.1}
    let B := {x : OddDistinctSubsets (M + 1) m // Fin.last M ∈ x.1}
    have hsplit : Fintype.card (OddDistinctSubsets (M + 1) m) =
        Fintype.card A + Fintype.card B := by
      have heq : OddDistinctSubsets (M + 1) m ≃ A ⊕ B :=
        { toFun := fun x ↦ if h : Fin.last M ∈ x.1 then Sum.inr ⟨x, h⟩ else Sum.inl ⟨x, h⟩
          invFun := Sum.elim Subtype.val Subtype.val
          left_inv := fun x ↦ by by_cases h : Fin.last M ∈ x.1 <;> simp [h]
          right_inv := fun y ↦ by
            cases y with
            | inl a => simp [a.2]
            | inr b => simp [b.2] }
      rw [Fintype.card_congr heq, Fintype.card_sum]
    have hA : Fintype.card A = qOddStage M m := by
      rw [← ih m]
      refine Fintype.card_congr
        { toFun := fun ⟨⟨S, hS⟩, hnot⟩ ↦
            ⟨S.preimage Fin.castSucc (Fin.castSucc_injective M).injOn, by
              have hmap : (S.preimage Fin.castSucc (Fin.castSucc_injective M).injOn).image
                  Fin.castSucc = S := by
                ext x; simp only [Finset.mem_image, Finset.mem_preimage]
                constructor
                · rintro ⟨i, hi, rfl⟩; exact hi
                · intro hx
                  cases x using Fin.lastCases with
                  | last => exact absurd hx hnot
                  | cast j => exact ⟨j, hx, rfl⟩
              calc ∑ s ∈ S.preimage Fin.castSucc (Fin.castSucc_injective M).injOn, (2 * s.val + 1)
                  = ∑ s ∈ (S.preimage Fin.castSucc (Fin.castSucc_injective M).injOn).image
                      Fin.castSucc, (2 * s.val + 1) := by
                    rw [Finset.sum_image (fun _ _ _ _ h ↦ Fin.castSucc_injective M h)]
                    simp only [Fin.val_castSucc]
                _ = ∑ s ∈ S, (2 * s.val + 1) := by rw [hmap]
                _ = m := hS⟩
          invFun := fun ⟨T, hT⟩ ↦
            ⟨⟨T.image Fin.castSucc, by
              rw [Finset.sum_image (fun _ _ _ _ h ↦ Fin.castSucc_injective M h)]
              simpa only [Fin.val_castSucc] using hT⟩, by
              simp only [Finset.mem_image, not_exists, not_and]
              intro j _ h; exact Fin.castSucc_ne_last j h⟩
          left_inv := fun ⟨⟨S, hS⟩, hnot⟩ ↦ Subtype.ext <| Subtype.ext <| by
            ext x; simp only [Finset.mem_image, Finset.mem_preimage]
            constructor
            · rintro ⟨i, hi, rfl⟩; exact hi
            · intro hx
              cases x using Fin.lastCases with
              | last => exact absurd hx hnot
              | cast j => exact ⟨j, hx, rfl⟩
          right_inv := fun ⟨T, hT⟩ ↦ Subtype.ext <| by
            ext i; simp [Fin.castSucc_injective M |>.eq_iff] }
    have hB : Fintype.card B =
        if 2 * M + 1 ≤ m then qOddStage M (m - (2 * M + 1)) else 0 := by
      by_cases hle : 2 * M + 1 ≤ m
      · rw [ite_eq_left hle, ← ih (m - (2 * M + 1))]
        refine Fintype.card_congr
          { toFun := fun ⟨⟨S, hS⟩, hmem⟩ ↦
              let S' := S.erase (Fin.last M)
              ⟨S'.preimage Fin.castSucc (Fin.castSucc_injective M).injOn, by
                have hmap : (S'.preimage Fin.castSucc (Fin.castSucc_injective M).injOn).image
                    Fin.castSucc = S' := by
                  ext x; simp only [Finset.mem_image, Finset.mem_preimage]
                  constructor
                  · rintro ⟨i, hi, rfl⟩; exact hi
                  · intro hx
                    have hne : x ≠ Fin.last M := (Finset.mem_erase.1 hx).1
                    cases x using Fin.lastCases with
                    | last => exact absurd rfl hne
                    | cast j => exact ⟨j, hx, rfl⟩
                have hsum : ∑ s ∈ S', (2 * s.val + 1) + (2 * M + 1) = m := by
                  have h1 := Finset.add_sum_erase S (fun s : Fin (M + 1) ↦ 2 * s.val + 1) hmem
                  simp only [Fin.val_last] at h1
                  rw [add_comm] at h1; exact h1.trans hS
                have hpre : ∑ s ∈ S'.preimage Fin.castSucc (Fin.castSucc_injective M).injOn,
                    (2 * s.val + 1) = ∑ s ∈ S', (2 * s.val + 1) := by
                  calc
                    ∑ s ∈ S'.preimage Fin.castSucc (Fin.castSucc_injective M).injOn,
                        (2 * s.val + 1)
                      = ∑ s ∈ (S'.preimage Fin.castSucc (Fin.castSucc_injective M).injOn).image
                          Fin.castSucc, (2 * s.val + 1) := by
                        rw [Finset.sum_image (fun _ _ _ _ h ↦ Fin.castSucc_injective M h)]
                        simp only [Fin.val_castSucc]
                    _ = ∑ s ∈ S', (2 * s.val + 1) := by rw [hmap]
                rw [hpre]; omega⟩
            invFun := fun ⟨T, hT⟩ ↦
              ⟨⟨insert (Fin.last M) (T.image Fin.castSucc), by
                have hnot : Fin.last M ∉ T.image Fin.castSucc := by
                  simp only [Finset.mem_image, not_exists, not_and]
                  intro j _ h; exact Fin.castSucc_ne_last j h
                rw [Finset.sum_insert hnot, Fin.val_last,
                  Finset.sum_image (fun _ _ _ _ h ↦ Fin.castSucc_injective M h)]
                simp only [Fin.val_castSucc]
                rw [hT]; omega⟩, Finset.mem_insert_self _ _⟩
            left_inv := fun ⟨⟨S, hS⟩, hmem⟩ ↦ Subtype.ext <| Subtype.ext <| by
              ext x
              simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_preimage,
                Finset.mem_erase]
              constructor
              · rintro (rfl | ⟨i, ⟨_, hi⟩, rfl⟩)
                · exact hmem
                · exact hi
              · intro hx
                cases x using Fin.lastCases with
                | last => exact Or.inl rfl
                | cast j => exact Or.inr ⟨j, ⟨Fin.castSucc_ne_last j, hx⟩, rfl⟩
            right_inv := fun ⟨T, hT⟩ ↦ Subtype.ext <| by
              ext i
              simp [Fin.castSucc_ne_last, (Fin.castSucc_injective M).eq_iff] }
      · rw [ite_eq_right hle]
        have : IsEmpty B := ⟨fun ⟨⟨S, hS⟩, hmem⟩ ↦ hle <| by
          have hle' := Finset.single_le_sum (f := fun s : Fin (M + 1) ↦ 2 * s.val + 1)
            (fun _ _ ↦ Nat.zero_le _) hmem
          simp only [Fin.val_last] at hle'
          omega⟩
        exact Fintype.card_eq_zero
    rw [hsplit, hA, hB, qOddStage_succ]

/-- Length-bounded partitions `{ν : Nat.Partition a // ν.parts.card ≤ k}`
(`\label{def:sct-spb-euler}`). -/
abbrev BoundedPart (k a : ℕ) : Type :=
  {ν : Nat.Partition a // ν.parts.card ≤ k}

/-- Bi-partition index `(k, a, ν, μ)` parameterizing bi-symmetric quotient polynomials `Q_k` of
total degree `d = k^2 + 2 * a + 2 * b` with `len(ν) ≤ k`, `len(μ) ≤ N - k`
(`\label{def:sct-spb-euler}`). -/
@[expose] def SolomonIdx (N d : ℕ) : Type :=
  Σ k : Fin (N + 1), Σ a : Fin (d + 1),
    Subtype (fun _ : BoundedPart k.val a.val × BoundedPart (N - k.val)
      ((d - k.val * k.val) / 2 - a.val) ↦
      k.val * k.val + 2 * a.val ≤ d ∧ Even (d - k.val * k.val))

instance instFintypeSolomonIdx (N d : ℕ) : Fintype (SolomonIdx N d) :=
  Sigma.instFintype

/-- **Euler Odd-Distinct-Parts Injection**: `(k, a, ν)` (`len(ν) ≤ k`, `k^2 + 2a = m`) injects into
`OddDistinctSubsets m m` via `s_i = c_i + i` (`\label{thm:sct-spb-euler}`). -/
theorem card_solomonIdx_le_adamsFiberBetti (N d : ℕ) :
    Fintype.card (SolomonIdx N d) ≤ adamsFiberBetti d := by
  classical
  let Target : Type :=
    Σ e : Fin (d + 1),
      Subtype (fun _ : Nat.Partition (e.val / 2) ×
        OddDistinctSubsets (d - e.val) (d - e.val) ↦ Even e.val)
  have htarget_card : Fintype.card Target = adamsFiberBetti d := by
    rw [Fintype.card_sigma, adamsFiberBetti_eq_sum, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    by_cases he : Even e.val
    · have heq :
          Subtype (fun _ : Nat.Partition (e.val / 2) ×
            OddDistinctSubsets (d - e.val) (d - e.val) ↦ Even e.val) ≃
          Nat.Partition (e.val / 2) × OddDistinctSubsets (d - e.val) (d - e.val) :=
        { toFun := Subtype.val
          invFun := fun p ↦ ⟨p, he⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      rw [Fintype.card_congr heq, Fintype.card_prod, card_oddDistinctSubsets_eq_qOddStage,
        pEven_of_even he, qOdd_eq_stage]
    · have : IsEmpty
          (Subtype (fun _ : Nat.Partition (e.val / 2) ×
            OddDistinctSubsets (d - e.val) (d - e.val) ↦ Even e.val)) := ⟨fun x ↦ he x.2⟩
      rw [Fintype.card_eq_zero, pEven_of_odd (Nat.not_even_iff_odd.1 he), zero_mul]
  rw [← htarget_card]
  let padTuple (k a : ℕ) (ν : BoundedPart k a) : Fin k → ℕ := fun i ↦
    let L := ν.1.parts.sort (· ≤ ·)
    let pad := k - ν.1.parts.card
    if _ : pad ≤ i.val then L.getD (i.val - pad) 0 else 0
  have hpad_mono : ∀ (k a : ℕ) (ν : BoundedPart k a), Monotone (padTuple k a ν) := by
    intro k a ν i j hij
    dsimp only [padTuple]
    let L := ν.1.parts.sort (· ≤ ·)
    have hLlen : L.length = ν.1.parts.card := Multiset.length_sort _
    have hLsort : L.Pairwise (· ≤ ·) := Multiset.pairwise_sort _ _
    by_cases hi : k - ν.1.parts.card ≤ i.val
    · have hj : k - ν.1.parts.card ≤ j.val := le_trans hi hij
      rw [dite_eq_left hi, dite_eq_left hj]
      have hi_lt : i.val - (k - ν.1.parts.card) < L.length := by
        have := i.isLt; have := ν.2; omega
      have hj_lt : j.val - (k - ν.1.parts.card) < L.length := by
        have := j.isLt; have := ν.2; omega
      rw [List.getD_eq_getElem _ _ hi_lt, List.getD_eq_getElem _ _ hj_lt]
      rcases eq_or_lt_of_le (Nat.sub_le_sub_right hij (k - ν.1.parts.card)) with heq | hlt
      · simp [heq]
      · exact List.pairwise_iff_getElem.1 hLsort _ _ hi_lt hj_lt hlt
    · rw [dite_eq_right hi]; exact Nat.zero_le _
  have hpad_sum : ∀ (k a : ℕ) (ν : BoundedPart k a), ∑ i : Fin k, padTuple k a ν i = a := by
    intro k a ν
    let L := ν.1.parts.sort (· ≤ ·)
    have hLlen : L.length = ν.1.parts.card := Multiset.length_sort _
    have hLsum : L.sum = a := by
      rw [← Multiset.sum_coe, Multiset.sort_eq, ν.1.parts_sum]
    let S := (Finset.univ : Finset (Fin k)).filter fun i ↦ k - ν.1.parts.card ≤ i.val
    rw [← Finset.sum_subset (Finset.subset_univ S)]
    · have hbij : ∑ i ∈ S, padTuple k a ν i = ∑ j : Fin L.length, L[j.val] := by
        refine Finset.sum_bij
          (fun i hi ↦ ⟨i.val - (k - ν.1.parts.card), by
            have := i.isLt; have := ν.2; have := (Finset.mem_filter.1 hi).2; omega⟩)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun i₁ hi₁ i₂ hi₂ h ↦ Fin.ext <| by
            have h1 := (Finset.mem_filter.1 hi₁).2
            have h2 := (Finset.mem_filter.1 hi₂).2
            have hv := congrArg Fin.val h; dsimp at hv; omega)
          (fun j _ ↦ ⟨⟨j.val + (k - ν.1.parts.card), by have := j.isLt; have := ν.2; omega⟩,
            Finset.mem_filter.2 ⟨Finset.mem_univ _, by dsimp; omega⟩, Fin.ext (by dsimp; omega)⟩)
          (fun i hi ↦ by
            have h := (Finset.mem_filter.1 hi).2
            dsimp only [padTuple]
            rw [dite_eq_left h]
            exact List.getD_eq_getElem _ _ (by rw [hLlen]; have := i.isLt; have := ν.2; omega))
      rw [hbij, Fin.sum_univ_getElem, hLsum]
    · intro i _ hi
      have hnot : ¬ k - ν.1.parts.card ≤ i.val := fun h ↦
        hi (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
      dsimp only [padTuple]; rw [dite_eq_right hnot]
  have hpad_parts : ∀ (k a : ℕ) (ν : BoundedPart k a),
      ((Finset.univ : Finset (Fin k)).val.map (padTuple k a ν)).filter (0 < ·) = ν.1.parts := by
    intro k a ν
    let L := ν.1.parts.sort (· ≤ ·)
    have hLlen : L.length = ν.1.parts.card := Multiset.length_sort _
    have hLcoe : (L : Multiset ℕ) = ν.1.parts := Multiset.sort_eq _ _
    have hlist : (List.finRange k).map (padTuple k a ν) =
        List.replicate (k - ν.1.parts.card) 0 ++ L := by
      refine List.ext_getElem (by simp [hLlen]; have := ν.2; omega) fun n hn1 hn2 ↦ ?_
      simp only [List.getElem_map, List.getElem_finRange, Fin.cast_mk]
      by_cases h : k - ν.1.parts.card ≤ n
      · rw [List.getElem_append_right (by simp; omega)]
        simp only [List.length_replicate, padTuple, dite_eq_left h]
        exact List.getD_eq_getElem _ _ (by simp at hn1; rw [hLlen]; have := ν.2; omega)
      · rw [List.getElem_append_left (by simp; omega), List.getElem_replicate]
        simp only [padTuple, dite_eq_right h]
    have hperm : (Finset.univ : Finset (Fin k)).val =
        ((List.finRange k : List (Fin k)) : Multiset (Fin k)) := by
      have hp := List.perm_ext_iff_of_nodup (Finset.nodup_toList (Finset.univ : Finset (Fin k)))
        (List.nodup_finRange k) |>.2 (fun i ↦ by simp)
      exact (Finset.coe_toList _).symm.trans (Quotient.sound hp)
    rw [hperm, Multiset.map_coe, hlist, ← Multiset.coe_add, Multiset.filter_add,
      hLcoe, Multiset.filter_eq_self.2 (fun x hx ↦ ν.1.parts_pos hx)]
    have h0 : Multiset.filter (0 < ·)
        ((List.replicate (k - ν.1.parts.card) 0 : List ℕ) : Multiset ℕ) = 0 := by
      rw [Multiset.filter_eq_nil]; intro x hx
      rw [Multiset.mem_coe, List.mem_replicate] at hx
      omega
    rw [h0, zero_add]
  have hodd_sum : ∀ k : ℕ, ∑ i : Fin k, (2 * i.val + 1) = k * k := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih]; ring
  let toTarget : SolomonIdx N d → Target := fun ⟨k, a, ⟨⟨ν, μ⟩, hle, hev⟩⟩ ↦
    let b := (d - k.val * k.val) / 2 - a.val
    let e : Fin (d + 1) := ⟨2 * b, by omega⟩
    let m := d - e.val
    have hm_eq : m = k.val * k.val + 2 * a.val := by
      obtain ⟨t, ht⟩ := hev
      dsimp only [m, e, b]; omega
    let f : Fin k.val → Fin m := fun i ↦
      ⟨padTuple k.val a.val ν i + i.val, by
        have h1 : padTuple k.val a.val ν i ≤ a.val := by
          calc padTuple k.val a.val ν i
              ≤ ∑ j : Fin k.val, padTuple k.val a.val ν j :=
                Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
            _ = a.val := hpad_sum k.val a.val ν
        have hi := i.isLt
        have hk2 : k.val ≤ k.val * k.val := Nat.le_mul_self k.val
        omega⟩
    have hf_strict : StrictMono f := fun i j hij ↦ by
      have hm := hpad_mono k.val a.val ν (le_of_lt hij)
      change padTuple k.val a.val ν i + i.val < padTuple k.val a.val ν j + j.val
      omega
    let S : Finset (Fin m) := Finset.univ.image f
    have hS_sum : ∑ s ∈ S, (2 * s.val + 1) = m := by
      rw [Finset.sum_image (fun _ _ _ _ h ↦ hf_strict.injective h)]
      have hterm : ∀ i : Fin k.val,
          2 * (f i).val + 1 = 2 * padTuple k.val a.val ν i + (2 * i.val + 1) := fun i ↦ by
        change 2 * (padTuple k.val a.val ν i + i.val) + 1 = _
        ring
      rw [Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_add_distrib, ← Finset.mul_sum,
        hpad_sum, hodd_sum]
      omega
    ⟨e, ⟨⟨cast (congrArg Nat.Partition (by dsimp [e]; omega)) μ.1, ⟨S, hS_sum⟩⟩,
      ⟨b, by dsimp [e]; omega⟩⟩⟩
  refine Fintype.card_le_of_injective toTarget ?_
  rintro ⟨k₁, a₁, ⟨⟨ν₁, μ₁⟩, hle₁, hev₁⟩⟩ ⟨k₂, a₂, ⟨⟨ν₂, μ₂⟩, hle₂, hev₂⟩⟩ hEq
  have he_eq : (2 * ((d - k₁.val * k₁.val) / 2 - a₁.val)) =
      (2 * ((d - k₂.val * k₂.val) / 2 - a₂.val)) :=
    congrArg (fun t : Target ↦ t.1.val) hEq
  have hb_eq : (d - k₁.val * k₁.val) / 2 - a₁.val = (d - k₂.val * k₂.val) / 2 - a₂.val := by omega
  have hm_eq : k₁.val * k₁.val + 2 * a₁.val = k₂.val * k₂.val + 2 * a₂.val := by
    obtain ⟨t₁, ht₁⟩ := hev₁; obtain ⟨t₂, ht₂⟩ := hev₂; omega
  have hS_val :
      (Finset.univ.image (fun i : Fin k₁.val ↦ padTuple k₁.val a₁.val ν₁ i + i.val) : Finset ℕ) =
      Finset.univ.image (fun i : Fin k₂.val ↦ padTuple k₂.val a₂.val ν₂ i + i.val) := by
    have hP : ∀ (t₁ t₂ : Target), t₁ = t₂ →
        t₁.2.1.2.1.image Fin.val = t₂.2.1.2.1.image Fin.val := by
      rintro t _ rfl; rfl
    simpa only [toTarget, Finset.image_image, Function.comp_def] using hP _ _ hEq
  have hf1_strict : StrictMono (fun i : Fin k₁.val ↦ padTuple k₁.val a₁.val ν₁ i + i.val) :=
    fun i j hij ↦ by
      have := hpad_mono k₁.val a₁.val ν₁ (le_of_lt hij)
      dsimp only; omega
  have hf2_strict : StrictMono (fun i : Fin k₂.val ↦ padTuple k₂.val a₂.val ν₂ i + i.val) :=
    fun i j hij ↦ by
      have := hpad_mono k₂.val a₂.val ν₂ (le_of_lt hij)
      dsimp only; omega
  have hk_eq : k₁ = k₂ := Fin.ext <| by
    have hc := congrArg Finset.card hS_val
    rw [Finset.card_image_of_injective _ hf1_strict.injective,
      Finset.card_image_of_injective _ hf2_strict.injective,
      Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_fin] at hc
    exact hc
  subst hk_eq
  have ha_eq : a₁ = a₂ := Fin.ext (by omega)
  subst ha_eq
  have hfun_eq : (fun i : Fin k₁.val ↦ padTuple k₁.val a₁.val ν₁ i + i.val) =
      (fun i : Fin k₁.val ↦ padTuple k₁.val a₁.val ν₂ i + i.val) := by
    have horder : ∀ (f g : Fin k₁.val → ℕ), StrictMono f → StrictMono g →
        Finset.univ.image f = Finset.univ.image g → f = g := by
      intro f g hf hg him
      have hind : ∀ n : ℕ, ∀ hn : n < k₁.val, f ⟨n, hn⟩ = g ⟨n, hn⟩ := by
        intro n
        induction n using Nat.strong_induction_on with
        | ind n ih =>
          intro hn
          let i : Fin k₁.val := ⟨n, hn⟩
          have hmem1 : f i ∈ Finset.univ.image g :=
            him ▸ Finset.mem_image_of_mem f (Finset.mem_univ i)
          obtain ⟨j₁, _, hj₁⟩ := Finset.mem_image.1 hmem1
          have hmem2 : g i ∈ Finset.univ.image f :=
            him.symm ▸ Finset.mem_image_of_mem g (Finset.mem_univ i)
          obtain ⟨j₂, _, hj₂⟩ := Finset.mem_image.1 hmem2
          have hj1_ge : i ≤ j₁ := by
            by_contra hlt
            have hjlt : j₁ < i := not_le.1 hlt
            have := ih j₁.val hjlt j₁.isLt
            rw [← this] at hj₁
            exact ne_of_lt (hf hjlt) hj₁
          have hj2_ge : i ≤ j₂ := by
            by_contra hlt
            have hjlt : j₂ < i := not_le.1 hlt
            have := ih j₂.val hjlt j₂.isLt
            rw [this] at hj₂
            exact ne_of_lt (hg hjlt) hj₂
          have hle1 : g i ≤ f i := hj₁ ▸ hg.monotone hj1_ge
          have hle2 : f i ≤ g i := hj₂ ▸ hf.monotone hj2_ge
          exact le_antisymm hle2 hle1
      funext i; exact hind i.val i.isLt
    exact horder _ _ hf1_strict hf2_strict hS_val
  have hpad_eq : padTuple k₁.val a₁.val ν₁ = padTuple k₁.val a₁.val ν₂ := by
    funext i
    have hi := congrFun hfun_eq i
    omega
  have hν_eq : ν₁ = ν₂ := Subtype.ext <| Nat.Partition.ext <| by
    rw [← hpad_parts k₁.val a₁.val ν₁, ← hpad_parts k₁.val a₁.val ν₂, hpad_eq]
  have hμ_eq : μ₁ = μ₂ := Subtype.ext <| by
    have hP : ∀ (t₁ t₂ : Target), t₁ = t₂ →
        t₁.2.1.1.parts = t₂.2.1.1.parts := by rintro t _ rfl; rfl
    have hparts := hP _ _ hEq
    have hcast : ∀ {n₁ n₂ : ℕ} (h : n₁ = n₂) (p : Nat.Partition n₁),
        (cast (congrArg Nat.Partition h) p).parts = p.parts := by rintro _ _ rfl _; rfl
    dsimp only [toTarget] at hparts
    rw [hcast (by omega), hcast (by omega)] at hparts
    exact Nat.Partition.ext hparts
  subst hν_eq; subst hμ_eq; rfl

end EulerBijection

/-! ### 4. Master Solomon–Quillen Dimension Bound -/

section MasterSolomonBound

/-- **Master Solomon–Quillen Dimension Bound**:
over any field `K`, if a subspace `V ≤ (DegTuple N d → K)` satisfies:
1. orbit-determination by `firstKFinset N k`,
2. swap-antisymmetry on `firstKFinset N k` and swap-symmetry on its complement, and
3. `(X a - X b) ∣ polyOf (firstKFinset N k) v` for all `a < b < k`,
then `Module.finrank K V ≤ adamsFiberBetti d` (`\label{thm:sct-spb-main}`). -/
theorem finrank_solomonSubspace_le_adamsFiberBetti {K : Type*} [Field K] {N d : ℕ}
    (V : Submodule K (DegTuple N d → K))
    (hdet : ∀ v ∈ V, ∀ I : Finset (Fin N),
      polyOf (firstKFinset N I.card) v = 0 → polyOf I v = 0)
    (hanti : ∀ v ∈ V, ∀ (k : ℕ) (a b : Fin N), a < b → b.val < k →
      MvPolynomial.rename (Equiv.swap a b) (polyOf (firstKFinset N k) v) =
        -polyOf (firstKFinset N k) v)
    (hsym : ∀ v ∈ V, ∀ (k : ℕ) (a b : Fin N), k ≤ a.val → k ≤ b.val →
      MvPolynomial.rename (Equiv.swap a b) (polyOf (firstKFinset N k) v) =
        polyOf (firstKFinset N k) v)
    (hdvd : ∀ v ∈ V, ∀ (k : ℕ) (a b : Fin N), a < b → b.val < k →
      (MvPolynomial.X a - MvPolynomial.X b : MvPolynomial (Fin N) K) ∣
        polyOf (firstKFinset N k) v) :
    Module.finrank K V ≤ adamsFiberBetti d := by
  classical
  have hQex : ∀ (k : Fin (N + 1)) (v : V),
      ∃ Q : MvPolynomial (Fin N) K,
        polyOf (firstKFinset N k.val) v.1 = vandermondePoly K N k.val * Q :=
    fun k v ↦ exists_vandermonde_mul_eq _ (hdvd v.1 v.2 k.val)
  let Q (k : Fin (N + 1)) (v : V) : MvPolynomial (Fin N) K := (hQex k v).choose
  have hQ_eq (k : Fin (N + 1)) (v : V) :
      polyOf (firstKFinset N k.val) v.1 = vandermondePoly K N k.val * Q k v :=
    (hQex k v).choose_spec
  have hQ_add (k : Fin (N + 1)) (u v : V) : Q k (u + v) = Q k u + Q k v := by
    apply mul_left_cancel₀ (vandermondePoly_ne_zero K N k.val)
    rw [mul_add, ← hQ_eq, ← hQ_eq, ← hQ_eq]
    exact polyOf_add _ u.1 v.1
  have hQ_smul (k : Fin (N + 1)) (c : K) (v : V) : Q k (c • v) = c • Q k v := by
    apply mul_left_cancel₀ (vandermondePoly_ne_zero K N k.val)
    rw [mul_smul_comm, ← hQ_eq, ← hQ_eq]
    exact polyOf_smul _ c v.1
  have hQ_symL (k : Fin (N + 1)) (v : V) :
      ∀ w : Equiv.Perm (Fin N), (∀ i ∉ firstKFinset N k.val, w i = i) →
        MvPolynomial.rename w (Q k v) = Q k v := by
    refine rename_eq_of_swap_invariance (firstKFinset N k.val) (Q k v) fun a ha b hb ↦ ?_
    have ha' : a.val < k.val := (Finset.mem_filter.1 ha).2
    have hb' : b.val < k.val := (Finset.mem_filter.1 hb).2
    rcases lt_trichotomy a b with hlt | rfl | hgt
    · apply mul_left_cancel₀ (vandermondePoly_ne_zero K N k.val)
      have h1 : MvPolynomial.rename (Equiv.swap a b)
          (vandermondePoly K N k.val * Q k v) = -(vandermondePoly K N k.val * Q k v) := by
        rw [← hQ_eq]; exact hanti v.1 v.2 k.val a b hlt hb'
      rw [map_mul, rename_swap_vandermondePoly K hlt hb', neg_mul] at h1
      exact neg_injective h1
    · simp
    · apply mul_left_cancel₀ (vandermondePoly_ne_zero K N k.val)
      have h1 : MvPolynomial.rename (Equiv.swap b a)
          (vandermondePoly K N k.val * Q k v) = -(vandermondePoly K N k.val * Q k v) := by
        rw [← hQ_eq]; exact hanti v.1 v.2 k.val b a hgt ha'
      rw [map_mul, rename_swap_vandermondePoly K hgt ha', Equiv.swap_comm b a, neg_mul] at h1
      exact neg_injective h1
  have hQ_symR (k : Fin (N + 1)) (v : V) :
      ∀ w : Equiv.Perm (Fin N), (∀ i ∉ (Finset.univ \ firstKFinset N k.val), w i = i) →
        MvPolynomial.rename w (Q k v) = Q k v := by
    refine rename_eq_of_swap_invariance (Finset.univ \ firstKFinset N k.val) (Q k v)
      fun a ha b hb ↦ ?_
    have ha' : k.val ≤ a.val := by
      have := (Finset.mem_sdiff.1 ha).2
      simp only [firstKFinset, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at this
      exact this
    have hb' : k.val ≤ b.val := by
      have := (Finset.mem_sdiff.1 hb).2
      simp only [firstKFinset, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at this
      exact this
    apply mul_left_cancel₀ (vandermondePoly_ne_zero K N k.val)
    have h1 : MvPolynomial.rename (Equiv.swap a b) (vandermondePoly K N k.val * Q k v) =
        vandermondePoly K N k.val * Q k v := by
      rw [← hQ_eq]; exact hsym v.1 v.2 k.val a b ha' hb'
    rwa [map_mul, rename_swap_vandermondePoly_compl K ha' hb'] at h1
  let monoOf : SolomonIdx N d → (Fin N →₀ ℕ) := fun ⟨k, _, ⟨⟨ν, μ⟩, _, _⟩⟩ ↦
    let L1 := ν.1.parts.sort (· ≥ ·)
    let L2 := μ.1.parts.sort (· ≥ ·)
    Finsupp.equivFunOnFinite.symm fun i : Fin N ↦
      if i.val < k.val then L1.getD i.val 0 else L2.getD (i.val - k.val) 0
  let ev : V →ₗ[K] (SolomonIdx N d → K) :=
    { toFun := fun v idx ↦ (Q idx.1 v).coeff (monoOf idx)
      map_add' := fun u v ↦ funext fun idx ↦ by rw [hQ_add, AddMonoidAlgebra.coeff_add]; rfl
      map_smul' := fun c v ↦ funext fun idx ↦ by rw [hQ_smul, MvPolynomial.coeff_smul]; rfl }
  have hev_inj : Function.Injective ev := by
    intro u v huv
    apply Subtype.ext; apply sub_eq_zero.1
    set w : V := u - v
    have hw0 : ∀ idx : SolomonIdx N d, (Q idx.1 w).coeff (monoOf idx) = 0 := fun idx ↦
      congrFun (by rw [map_sub, huv, sub_self] : ev (u - v) = 0) idx
    refine eq_zero_of_forall_polyOf_eq_zero w.1 fun I ↦ hdet w.1 w.2 I ?_
    have hI_le : I.card ≤ N := by simpa using Finset.card_le_univ I
    let k : Fin (N + 1) := ⟨I.card, by omega⟩
    change polyOf (firstKFinset N k.val) w.1 = 0
    rw [hQ_eq k w]
    suffices hQk0 : Q k w = 0 by rw [hQk0, mul_zero]
    have hcardK : (firstKFinset N k.val).card = k.val := card_firstKFinset (by omega)
    have hlt_card : 2 * (ltPairs N k.val).card = k.val * (k.val - 1) :=
      ltPairs_card (by omega)
    have hk2_eq : 2 * (ltPairs N k.val).card + k.val = k.val * k.val := by
      cases hk0 : k.val with
      | zero => rw [hk0] at hlt_card; omega
      | succ k' =>
        rw [hk0] at hlt_card
        have : (k' + 1) * k' + (k' + 1) = (k' + 1) * (k' + 1) := by ring
        simp only [Nat.add_sub_cancel] at hlt_card
        omega
    have hP_hom : ∀ r : ℕ, 2 * r + k.val = d →
        (polyOf (firstKFinset N k.val) w.1).IsHomogeneous r := fun r hr α hα ↦ by
      by_contra hne
      have hwt : (Finsupp.weight (1 : Fin N → ℕ)) α = α.degree := by
        change α.sum (fun _ c ↦ c • (1 : ℕ)) = ∑ i ∈ α.support, α i
        simp [Finsupp.sum]
      rw [hwt] at hne
      have hsum_eq : ∑ i : Fin N, α i = α.degree := by
        rw [Finsupp.degree]
        exact (Finsupp.sum_fintype α (fun _ n ↦ n) (fun _ ↦ rfl)).symm
      exact hα (coeff_polyOf_eq_zero_of_sum_ne (firstKFinset N k.val) w.1 α (by
        rw [hcardK, hsum_eq]; omega))
    by_cases hvalid : k.val * k.val ≤ d ∧ Even (d - k.val * k.val)
    · let degQ := (d - k.val * k.val) / 2
      have hdegP : 2 * ((ltPairs N k.val).card + degQ) + k.val = d := by
        obtain ⟨t, ht⟩ := hvalid.2
        dsimp [degQ]; omega
      have hQ_hom : (Q k w).IsHomogeneous degQ :=
        isHomogeneous_of_mul_homogeneous (vandermondePoly_isHomogeneous K N k.val)
          (vandermondePoly_ne_zero K N k.val) (hQ_eq k w ▸ hP_hom _ hdegP)
      ext α
      rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
      by_cases hαdeg : α.degree = degQ
      · let fL : Fin k.val → ℕ := fun i ↦ α ⟨i.val, by omega⟩
        let fR : Fin (N - k.val) → ℕ := fun j ↦ α ⟨k.val + j.val, by omega⟩
        let σL : Equiv.Perm (Fin k.val) := Tuple.sort (fun i ↦ OrderDual.toDual (fL i))
        let σR : Equiv.Perm (Fin (N - k.val)) := Tuple.sort (fun j ↦ OrderDual.toDual (fR j))
        let eSplit : Fin k.val ⊕ Fin (N - k.val) ≃ Fin N :=
          finSumFinEquiv.trans (finCongr (by omega : k.val + (N - k.val) = N))
        let wL : Equiv.Perm (Fin N) :=
          eSplit.symm.trans ((σL.symm.sumCongr (Equiv.refl _)).trans eSplit)
        let wR : Equiv.Perm (Fin N) :=
          eSplit.symm.trans (((Equiv.refl _).sumCongr σR.symm).trans eSplit)
        have hwL_fix : ∀ i ∉ firstKFinset N k.val, wL i = i := fun i hi ↦ by
          have hge : k.val ≤ i.val := by
            simp only [firstKFinset, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
            exact hi
          let j : Fin (N - k.val) := ⟨i.val - k.val, by omega⟩
          have hi_eq : i = eSplit (Sum.inr j) := by ext; simp [eSplit, j]; omega
          rw [hi_eq]; simp [wL]
        have hwR_fix : ∀ i ∉ (Finset.univ \ firstKFinset N k.val), wR i = i := fun i hi ↦ by
          have hlt : i.val < k.val := by
            simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, firstKFinset, Finset.mem_filter,
              not_not] at hi
            exact hi
          let j : Fin k.val := ⟨i.val, hlt⟩
          have hi_eq : i = eSplit (Sum.inl j) := by ext; simp [eSplit, j]
          rw [hi_eq]; simp [wR]
        have hcoeff_eq : ∀ (π : Equiv.Perm (Fin N)) (P : MvPolynomial (Fin N) K)
            (β : Fin N →₀ ℕ),
            MvPolynomial.rename π P = P → P.coeff β = P.coeff (β.equivMapDomain π) := by
          intro π P β hπ
          calc P.coeff β
              = (MvPolynomial.rename π P).coeff (Finsupp.mapDomain π β) :=
                (MvPolynomial.coeff_rename_mapDomain π π.injective P β).symm
            _ = P.coeff (β.equivMapDomain π) := by
                rw [hπ, Finsupp.equivMapDomain_eq_mapDomain]
        have hstep1 := hcoeff_eq wL (Q k w) α (hQ_symL k w wL hwL_fix)
        have hstep2 := hcoeff_eq wR (Q k w) (α.equivMapDomain wL) (hQ_symR k w wR hwR_fix)
        rw [hstep1, hstep2]
        let aVal := ∑ i : Fin k.val, fL i
        let bVal := ∑ j : Fin (N - k.val), fR j
        have hab_sum : aVal + bVal = degQ := by
          have hsum : ∑ i : Fin N, α i = degQ := by
            rw [← hαdeg, Finsupp.degree]
            exact (Finsupp.sum_fintype α (fun _ n ↦ n) (fun _ ↦ rfl)).symm
          rw [← hsum, ← Equiv.sum_comp eSplit, Fintype.sum_sum_type]
          apply congrArg₂ (· + ·)
          · refine Finset.sum_congr rfl fun i _ ↦ ?_
            change α ⟨i.val, _⟩ = α (eSplit (Sum.inl i))
            exact congrArg α (Fin.ext (by simp [eSplit]))
          · refine Finset.sum_congr rfl fun j _ ↦ ?_
            change α ⟨k.val + j.val, _⟩ = α (eSplit (Sum.inr j))
            exact congrArg α (Fin.ext (by simp [eSplit]))
        have hpos_sum : ∀ {m : ℕ} (f : Fin m → ℕ),
            (((Finset.univ : Finset (Fin m)).val.map f).filter (0 < ·)).sum = ∑ i : Fin m, f i := by
          intro m f
          have h := (Multiset.filter_add_not (0 < ·)
            ((Finset.univ : Finset (Fin m)).val.map f)).symm
          have h0 : (Multiset.filter (fun x ↦ ¬ 0 < x)
              ((Finset.univ : Finset (Fin m)).val.map f)).sum = 0 :=
            Multiset.sum_eq_zero fun x hx ↦ by
              have := (Multiset.mem_filter.1 hx).2; omega
          have hs := congrArg Multiset.sum h
          rw [Multiset.sum_add, h0, add_zero] at hs
          exact hs.symm
        let pL : Multiset ℕ := ((Finset.univ : Finset (Fin k.val)).val.map fL).filter (0 < ·)
        let pR : Multiset ℕ := ((Finset.univ : Finset (Fin (N - k.val))).val.map fR).filter (0 < ·)
        have hpL_card : pL.card ≤ k.val := by
          calc pL.card
              ≤ ((Finset.univ : Finset (Fin k.val)).val.map fL).card :=
                Multiset.card_le_card (Multiset.filter_le _ _)
            _ = k.val := by rw [Multiset.card_map, Finset.card_val, Finset.card_univ,
                Fintype.card_fin]
        have hpR_card : pR.card ≤ N - k.val := by
          calc pR.card
              ≤ ((Finset.univ : Finset (Fin (N - k.val))).val.map fR).card :=
                Multiset.card_le_card (Multiset.filter_le _ _)
            _ = N - k.val := by rw [Multiset.card_map, Finset.card_val, Finset.card_univ,
                Fintype.card_fin]
        let ν : BoundedPart k.val aVal :=
          ⟨⟨pL, fun {x} hx ↦ (Multiset.mem_filter.1 hx).2, hpos_sum fL⟩, hpL_card⟩
        let μ : BoundedPart (N - k.val) (degQ - aVal) :=
          ⟨⟨pR, fun {x} hx ↦ (Multiset.mem_filter.1 hx).2, by rw [hpos_sum fR]; omega⟩, hpR_card⟩
        have haVal_le : aVal ≤ degQ := by omega
        let idx : SolomonIdx N d :=
          ⟨k, ⟨aVal, by dsimp [degQ] at haVal_le; omega⟩, ⟨⟨ν, μ⟩, by
            obtain ⟨t, ht⟩ := hvalid.2; dsimp only [degQ] at haVal_le ⊢; omega, hvalid.2⟩⟩
        have hsort_getD : ∀ {m : ℕ} (f : Fin m → ℕ),
            let σ : Equiv.Perm (Fin m) := Tuple.sort (fun i ↦ OrderDual.toDual (f i))
            let L := (((Finset.univ : Finset (Fin m)).val.map f).filter (0 < ·)).sort (· ≥ ·)
            ∀ i : Fin m, f (σ i) = L.getD i.val 0 := by
          intro m f σ L
          have hanti_f : Antitone (f ∘ σ) := fun i j hij ↦
            Tuple.monotone_sort (fun t ↦ OrderDual.toDual (f t)) hij
          have hlist_f : (List.finRange m).map (f ∘ σ) =
              L ++ List.replicate (m - L.length) 0 := by
            have hLlen : L.length ≤ m := by
              rw [Multiset.length_sort]
              exact (Multiset.card_le_card (Multiset.filter_le _ _)).trans (by simp)
            have hperm_all : ((List.finRange m).map (f ∘ σ)).Perm
                (L ++ List.replicate (m - L.length) 0) := by
              rw [← Multiset.coe_eq_coe, ← Multiset.coe_add, Multiset.sort_eq]
              have hfin : ((List.finRange m).map (f ∘ σ) : Multiset ℕ) =
                  (Finset.univ : Finset (Fin m)).val.map f := by
                have h1 : ((List.finRange m : List (Fin m)) : Multiset (Fin m)) =
                    (Finset.univ : Finset (Fin m)).val := by
                  have hp := List.perm_ext_iff_of_nodup (List.nodup_finRange m)
                    (Finset.nodup_toList (Finset.univ : Finset (Fin m))) |>.2 (fun i ↦ by simp)
                  exact (Quotient.sound hp).trans (Finset.coe_toList _)
                rw [← Multiset.map_coe, h1, ← Multiset.map_map]
                have hσu : (Finset.univ : Finset (Fin m)).val.map σ =
                    (Finset.univ : Finset (Fin m)).val := by
                  simp
                rw [hσu]
              rw [hfin]
              have hsp := (Multiset.filter_add_not (0 < ·)
                ((Finset.univ : Finset (Fin m)).val.map f)).symm
              conv_lhs => rw [hsp]
              congr 1
              have hzeros : Multiset.filter (fun x ↦ ¬ 0 < x)
                  ((Finset.univ : Finset (Fin m)).val.map f) =
                  Multiset.replicate (m - L.length) 0 := by
                have hle0 : ∀ x ∈ Multiset.filter (fun x ↦ ¬ 0 < x)
                    ((Finset.univ : Finset (Fin m)).val.map f), x = 0 := fun x hx ↦ by
                  have := (Multiset.mem_filter.1 hx).2; omega
                rw [Multiset.eq_replicate]
                refine ⟨?_, hle0⟩
                have hcs := congrArg Multiset.card hsp
                rw [Multiset.card_add, Multiset.card_map, Finset.card_val, Finset.card_univ,
                  Fintype.card_fin] at hcs
                rw [Multiset.length_sort]; omega
              rw [hzeros]; rfl
            have hpw1 : ((List.finRange m).map (f ∘ σ)).Pairwise (· ≥ ·) := by
              rw [List.pairwise_iff_getElem]
              intro i j hi hj hij
              simp only [List.getElem_map, List.getElem_finRange]
              exact hanti_f (Fin.mk_le_mk.2 (le_of_lt hij))
            have hpw2 : (L ++ List.replicate (m - L.length) 0).Pairwise (· ≥ ·) := by
              rw [List.pairwise_append]
              refine ⟨Multiset.pairwise_sort _ _, List.pairwise_replicate.2 (Or.inr le_rfl),
                fun x _ y hy ↦ ?_⟩
              rw [List.mem_replicate] at hy; rw [hy.2]; exact Nat.zero_le _
            exact hperm_all.eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ le_antisymm h2 h1) hpw1 hpw2
          intro i
          have hi_lt : i.val < ((List.finRange m).map (f ∘ σ)).length := by simp
          have hget := congrArg (fun l : List ℕ ↦ l.getD i.val 0) hlist_f
          rw [List.getD_eq_getElem _ _ hi_lt] at hget
          simp only [List.getElem_map, List.getElem_finRange, Fin.cast_mk, Fin.eta,
            Function.comp_apply] at hget
          rw [hget]
          by_cases hil : i.val < L.length
          · rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left hil,
              List.getD_eq_getElem _ _ hil]
          · have hi2 : i.val < (L ++ List.replicate (m - L.length) 0).length := by
              rw [← hlist_f]; simp
            rw [List.getD_eq_getElem _ _ hi2, List.getElem_append_right (not_lt.1 hil),
              List.getElem_replicate, List.getD_eq_default _ _ (not_lt.1 hil)]
        have hα_eq : (α.equivMapDomain wL).equivMapDomain wR = monoOf idx := by
          ext i
          rw [Finsupp.equivMapDomain_apply, Finsupp.equivMapDomain_apply]
          dsimp only [monoOf, idx]
          change α (wL.symm (wR.symm i)) =
            if i.val < k.val then (ν.1.parts.sort (· ≥ ·)).getD i.val 0
            else (μ.1.parts.sort (· ≥ ·)).getD (i.val - k.val) 0
          by_cases hik : i.val < k.val
          · rw [ite_eq_left hik]
            let j : Fin k.val := ⟨i.val, hik⟩
            have hi_eq : i = eSplit (Sum.inl j) := by ext; simp [eSplit, j]
            have hw : wL.symm (wR.symm i) = ⟨(σL j).val, by omega⟩ := by
              conv_lhs => rw [hi_eq]
              ext; simp [wL, wR, eSplit]
            rw [hw]
            exact hsort_getD fL j
          · rw [ite_eq_right hik]
            let j : Fin (N - k.val) := ⟨i.val - k.val, by omega⟩
            have hi_eq : i = eSplit (Sum.inr j) := by ext; simp [eSplit, j]; omega
            have hw : wL.symm (wR.symm i) = ⟨k.val + (σR j).val, by omega⟩ := by
              conv_lhs => rw [hi_eq]
              ext; simp [wL, wR, eSplit]
            rw [hw]
            exact hsort_getD fR j
        rw [hα_eq]
        exact hw0 idx
      · exact hQ_hom.coeff_eq_zero hαdeg
    · by_cases hpar : Even (d - k.val) ∧ k.val ≤ d
      · have hdeg_lt : (d - k.val) / 2 < (ltPairs N k.val).card := by
          have hnot_le : ¬ k.val * k.val ≤ d := fun hle ↦ hvalid ⟨hle, by
            obtain ⟨t, ht⟩ := hpar.1
            refine ⟨t - (ltPairs N k.val).card, ?_⟩; omega⟩
          omega
        exact eq_zero_of_mul_homogeneous_lt (vandermondePoly_isHomogeneous K N k.val)
          (vandermondePoly_ne_zero K N k.val)
          (hQ_eq k w ▸ hP_hom ((d - k.val) / 2) (by obtain ⟨t, ht⟩ := hpar.1; omega)) hdeg_lt
      · have hP0 : polyOf (firstKFinset N k.val) w.1 = 0 := by
          ext α
          rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
          refine coeff_polyOf_eq_zero_of_sum_ne (firstKFinset N k.val) w.1 α fun hsum ↦ hpar ?_
          rw [hcardK] at hsum
          exact ⟨⟨∑ i : Fin N, α i, by omega⟩, by omega⟩
        have hmul0 : vandermondePoly K N k.val * Q k w = 0 := (hQ_eq k w).symm.trans hP0
        exact (mul_eq_zero.1 hmul0).resolve_left (vandermondePoly_ne_zero K N k.val)
  calc Module.finrank K V
      ≤ Module.finrank K (SolomonIdx N d → K) := LinearMap.finrank_le_finrank_of_injective hev_inj
    _ = Fintype.card (SolomonIdx N d) := Module.finrank_pi K
    _ ≤ adamsFiberBetti d := card_solomonIdx_le_adamsFiberBetti N d

end MasterSolomonBound

/-! ### 5. Ground Witnesses and Sharpness -/

section GroundAndSharpness

/-- Ground witnesses and sharpness for `SolomonPartitionBound`:
1. `Fintype.card (OddDistinctSubsets 3 4) = 1 = qOddStage 3 4` (`{1, 3}` sums to `4`);
2. `Fintype.card (SolomonIdx 2 3) ≤ adamsFiberBetti 3`;
3. Sharpness: `vandermondePoly (ZMod 3) 2 2 ≠ 0` and swapping `0, 1` negates it
   (`\label{prop:sct-spb-ground}`). -/
theorem ground_and_sharpness_solomonPartitionBound :
    Fintype.card (OddDistinctSubsets 3 4) = 1 ∧
      Fintype.card (SolomonIdx 2 3) ≤ adamsFiberBetti 3 ∧
      vandermondePoly (ZMod 3) 2 2 ≠ 0 ∧
      MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (vandermondePoly (ZMod 3) 2 2) =
        -vandermondePoly (ZMod 3) 2 2 := by
  have _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  refine ⟨by rw [card_oddDistinctSubsets_eq_qOddStage]; decide,
    card_solomonIdx_le_adamsFiberBetti 2 3,
    vandermondePoly_ne_zero (ZMod 3) 2 2,
    rename_swap_vandermondePoly (ZMod 3) (by decide : (0 : Fin 2) < 1) (by decide)⟩

end GroundAndSharpness

end PaperLib.NumberTheory.Iwasawa.SouleChernTower.SolomonPartitionBound
