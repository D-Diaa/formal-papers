/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.ProjectiveSpace.GeneralPoints

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.Algebra.MvPolynomial.Monomial

/-!
# The Cremona Transform and Very General Waldschmidt Constants

This module develops the standard Cremona polynomial endomorphism on homogeneous coordinate rings
of projective space `ℙ^N_K` and applies it to establish sharp lower bounds on the very general
Waldschmidt constant `Projectivization.veryGeneralWaldschmidt` and Demailly's bound at order `m = 3`
for up to `N + 2` very general points in `ℙ^N_K`. All results are proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

1. **Cremona polynomial transform**: `Projectivization.cremonaPolynomial N K` is the `K`-algebra
   endomorphism of `K[X_0, ..., X_N]` sending each coordinate variable `X_i` to the degree-`N`
   monomial `∏_{j ≠ i} X_j`. It scales homogeneous degrees by `N`
   (`Projectivization.cremonaPolynomial_hom`) and is injective on nonzero homogeneous forms when
   `1 ≤ N` (`Projectivization.cremonaPolynomial_ne_zero_of_isHomogeneous`).
2. **Coordinate-point and Cremona lower bounds**: over an uncountable field `K` with `1 ≤ N`,
   specializing `N + 1` points to the coordinate points `[e_0], ..., [e_N]` gives
   `(N + 1) / N ≤ veryGeneralWaldschmidt K N s` for all `N + 1 ≤ s`
   (`Projectivization.veryGeneralWaldschmidt_ge_add_one_div`). Adjoining `[1 : ⋯ : 1]` and
   factoring out `(∏_j X_j)^m` from the Cremona transform of a minimal-degree form yields
   `(N + 2) / N ≤ veryGeneralWaldschmidt K N s` for all `N + 2 ≤ s`
   (`Projectivization.cremona_veryGeneralWaldschmidt_ge`).
3. **Demailly's bound at order `3`**: combining linear-system upper bounds, the Zariski-open locus
   of `N + 1` linearly independent points, and the Cremona lower bound proves that for `3 ≤ N` and
   `1 ≤ s ≤ N + 2`, very general `s`-tuples of points in `ℙ^N_K` satisfy Demailly's bound
   `Ideal.SatisfiesDemaillyBound N (pointSetIdeal a) 3`
   (`Projectivization.holdsForVeryGeneralPoints_demaillyThree_of_le_add_two`).

## Main definitions

* `Projectivization.cremonaPolynomial`: the standard Cremona `K`-algebra endomorphism on
  `MvPolynomial (Fin (N + 1)) K`, sending `X i` to `∏ j ≠ i, X j`.

## Main results

* `Projectivization.cremonaPolynomial_def`, `Projectivization.cremonaPolynomial_X`,
  `Projectivization.cremonaPolynomial_hom`,
  `Projectivization.cremonaPolynomial_ne_zero_of_isHomogeneous`: definitional expansion,
  indeterminate action, degree scaling, and nonvanishing on nonzero homogeneous forms.
* `Projectivization.veryGeneralWaldschmidt_ge_add_one_div`,
  `Projectivization.cremona_veryGeneralWaldschmidt_ge`: coordinate-point and Cremona lower bounds
  for `veryGeneralWaldschmidt K N s`.
* `Projectivization.holdsForVeryGeneralPoints_demaillyThree_of_le_add_two`: Demailly's bound at
  order `3` for `1 ≤ s ≤ N + 2` very general points in `ℙ^N_K` (`3 ≤ N`).

## References

* M. Nagata, *On the 14-th problem of Hilbert*, Amer. J. Math. 81 (1959), no. 3, 766–772,
  doi:10.2307/2372927.
* C. Bocci and B. Harbourne, *Comparing powers and symbolic powers of ideals*,
  J. Algebraic Geom. 19 (2010), no. 3, 399–417, doi:10.1090/s1056-3911-09-00530-x.
* M. Dumnicki and H. Tutaj-Gasińska, *A containment result in $\mathbb{P}^n$ and the Chudnovsky
  conjecture*, Proc. Amer. Math. Soc. 145 (2017), no. 9, 3689–3694, doi:10.1090/proc/13582.
* I. V. Dolgachev, *Classical Algebraic Geometry: A Modern View*, Cambridge University Press,
  2012, doi:10.1017/9781009759700.
* R. Lazarsfeld, *Positivity in Algebraic Geometry I: Classical Setting: Line Bundles and Linear
  Series*, Ergebnisse der Mathematik und ihrer Grenzgebiete, Springer, 2004,
  doi:10.1007/978-3-642-18808-4.

## Tags

projective space, Cremona transformation, Waldschmidt constant, symbolic powers, Demailly bound
-/

public section

namespace Projectivization

universe u

open scoped BigOperators

attribute [local instance] MvPolynomial.gradedAlgebra

/-! ### 1. The Standard Cremona Polynomial Endomorphism -/

section CremonaTransform

/-- The standard Cremona `K`-algebra endomorphism on `MvPolynomial (Fin (N + 1)) K`, sending each
coordinate indeterminate `X i` to `∏ j ∈ Finset.univ.erase i, X j`. -/
noncomputable def cremonaPolynomial (N : ℕ) (K : Type u) [CommSemiring K] :
    MvPolynomial (Fin (N + 1)) K →ₐ[K] MvPolynomial (Fin (N + 1)) K :=
  MvPolynomial.aeval fun i ↦ ∏ j ∈ Finset.univ.erase i, MvPolynomial.X j

/-- Definitional expansion of `Projectivization.cremonaPolynomial`. -/
theorem cremonaPolynomial_def (N : ℕ) (K : Type u) [CommSemiring K] :
    cremonaPolynomial N K =
      MvPolynomial.aeval fun i ↦ ∏ j ∈ Finset.univ.erase i, MvPolynomial.X j := by
  rfl

/-- Action of `Projectivization.cremonaPolynomial` on coordinate indeterminates. -/
@[simp]
theorem cremonaPolynomial_X (N : ℕ) (K : Type u) [CommSemiring K] (i : Fin (N + 1)) :
    cremonaPolynomial N K (MvPolynomial.X i) = ∏ j ∈ Finset.univ.erase i, MvPolynomial.X j := by
  rw [cremonaPolynomial_def, MvPolynomial.aeval_X]

/-- Applying `Projectivization.cremonaPolynomial` to a degree-`d` homogeneous polynomial yields a
homogeneous polynomial of degree `N * d`. -/
theorem cremonaPolynomial_hom {K : Type u} [CommSemiring K] {N d : ℕ}
    {f : MvPolynomial (Fin (N + 1)) K} (hf : f.IsHomogeneous d) :
    (cremonaPolynomial N K f).IsHomogeneous (N * d) := by
  rw [cremonaPolynomial_def]
  refine hf.aeval _ fun i ↦ ?_
  have hcard : ∑ _ ∈ Finset.univ.erase i, 1 = N := by
    simp [Finset.card_erase_of_mem]
  have hprod := MvPolynomial.IsHomogeneous.prod (Finset.univ.erase i)
    (fun j ↦ (MvPolynomial.X j : MvPolynomial (Fin (N + 1)) K)) (fun _ ↦ 1)
    (fun j _ ↦ MvPolynomial.isHomogeneous_X K j)
  rwa [hcard] at hprod

private noncomputable def cremonaExp {N : ℕ} (α : Fin (N + 1) →₀ ℕ) : Fin (N + 1) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun j ↦ ∑ i ∈ Finset.univ.erase j, α i

private lemma cremonaExp_apply {N : ℕ} (α : Fin (N + 1) →₀ ℕ) (j : Fin (N + 1)) :
    cremonaExp α j = ∑ i ∈ Finset.univ.erase j, α i :=
  rfl

private lemma cremonaExp_eq_erase_degree {N : ℕ} (α : Fin (N + 1) →₀ ℕ) (j : Fin (N + 1)) :
    cremonaExp α j = (α.erase j).degree := by
  rw [cremonaExp_apply, Finsupp.degree_apply]
  have hsupp_sub : (α.erase j).support ⊆ Finset.univ.erase j := fun i hi ↦
    Finset.mem_erase.mpr ⟨fun hij ↦ by subst hij; simp at hi, Finset.mem_univ i⟩
  rw [Finset.sum_subset hsupp_sub (fun i _ hi ↦ by
    simp only [Finsupp.mem_support_iff, not_not] at hi; exact hi)]
  exact Finset.sum_congr rfl fun i hi ↦ (Finsupp.erase_ne (Finset.mem_erase.mp hi).1).symm

private lemma cremonaPolynomial_monomial {K : Type u} [CommSemiring K] {N : ℕ}
    (α : Fin (N + 1) →₀ ℕ) (c : K) :
    cremonaPolynomial N K (MvPolynomial.monomial α c) =
      MvPolynomial.monomial (cremonaExp α) c := by
  rw [cremonaPolynomial_def, MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq,
    MvPolynomial.monomial_eq]
  congr 1
  rw [Finsupp.prod_fintype _ _ (by simp), Finsupp.prod_fintype _ _ (by simp)]
  have hterm (i : Fin (N + 1)) :
      (∏ j ∈ Finset.univ.erase i,
          (MvPolynomial.X j : MvPolynomial (Fin (N + 1)) K)) ^ α i =
        ∏ j : Fin (N + 1),
          (MvPolynomial.X j : MvPolynomial (Fin (N + 1)) K) ^ (if j = i then 0 else α i) := by
    rw [← Finset.prod_pow, ← Finset.mul_prod_erase Finset.univ
      (fun j ↦ (MvPolynomial.X j : MvPolynomial (Fin (N + 1)) K) ^
        (if j = i then 0 else α i)) (Finset.mem_univ i)]
    simp only [↓reduceIte, pow_zero, one_mul]
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    simp [(Finset.mem_erase.mp hj).1]
  simp_rw [hterm]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [Finset.prod_pow_eq_pow_sum]
  have hsum : ∑ i : Fin (N + 1), (if j = i then 0 else α i) = cremonaExp α j := by
    rw [← Finset.add_sum_erase Finset.univ (fun i ↦ if j = i then 0 else α i)
      (Finset.mem_univ j)]
    simp only [↓reduceIte, zero_add, cremonaExp_apply]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    simp [(Finset.mem_erase.mp hi).1.symm]
  rw [hsum]

private lemma cremonaPolynomial_eq_sum_monomial {K : Type u} [CommSemiring K] {N : ℕ}
    (f : MvPolynomial (Fin (N + 1)) K) :
    cremonaPolynomial N K f =
      ∑ α ∈ f.support, MvPolynomial.monomial (cremonaExp α) (f.coeff α) := by
  conv_lhs => rw [f.as_sum, map_sum]
  exact Finset.sum_congr rfl fun α _ ↦ cremonaPolynomial_monomial α (f.coeff α)

private lemma exists_mem_support_cremonaExp_eq {K : Type u} [CommSemiring K] {N : ℕ}
    {f : MvPolynomial (Fin (N + 1)) K} {β : Fin (N + 1) →₀ ℕ}
    (hβ : β ∈ (cremonaPolynomial N K f).support) :
    ∃ α ∈ f.support, cremonaExp α = β := by
  by_contra! hno
  have hzero : (cremonaPolynomial N K f).coeff β = 0 := by
    rw [cremonaPolynomial_eq_sum_monomial, MvPolynomial.coeff_sum]
    refine Finset.sum_eq_zero fun α hα ↦ ?_
    rw [MvPolynomial.coeff_monomial, ite_eq_right (hno α hα)]
  exact MvPolynomial.mem_support_iff.mp hβ hzero

private lemma cremonaExp_injOn_degree {N d : ℕ} (hN : 1 ≤ N) {α₁ α₂ : Fin (N + 1) →₀ ℕ}
    (h₁ : α₁.degree = d) (h₂ : α₂.degree = d) (heq : cremonaExp α₁ = cremonaExp α₂) :
    α₁ = α₂ := by
  have hsum (α : Fin (N + 1) →₀ ℕ) (hdeg : α.degree = d) (j : Fin (N + 1)) :
      ∑ i ∈ Finset.univ.erase j, cremonaExp α i = (N - 1) * d + α j := by
    have hcomp : ∀ i : Fin (N + 1), α i + cremonaExp α i = d := fun i ↦ by
      rw [cremonaExp_apply, Finset.add_sum_erase Finset.univ α (Finset.mem_univ i),
        ← Finsupp.degree_eq_sum, hdeg]
    have hpair : (∑ i ∈ Finset.univ.erase j, α i) +
        ∑ i ∈ Finset.univ.erase j, cremonaExp α i = N * d := by
      rw [← Finset.sum_add_distrib]
      simp_rw [hcomp]
      simp [Finset.card_erase_of_mem]
    have hj_add : α j + ∑ i ∈ Finset.univ.erase j, α i = d := by
      rw [Finset.add_sum_erase Finset.univ α (Finset.mem_univ j), ← Finsupp.degree_eq_sum, hdeg]
    have hNd : N * d = (N - 1) * d + d := by
      calc N * d = ((N - 1) + 1) * d := by rw [Nat.sub_add_cancel hN]
        _ = (N - 1) * d + d := by ring
    omega
  ext j
  have hs₁ := hsum α₁ h₁ j
  have hs₂ := hsum α₂ h₂ j
  rw [heq] at hs₁
  omega

/-- For `1 ≤ N`, the Cremona endomorphism maps every nonzero homogeneous polynomial `f` to a
nonzero polynomial. -/
theorem cremonaPolynomial_ne_zero_of_isHomogeneous {K : Type u} [CommSemiring K] {N d : ℕ}
    (hN : 1 ≤ N) {f : MvPolynomial (Fin (N + 1)) K} (hf : f.IsHomogeneous d) (hf0 : f ≠ 0) :
    cremonaPolynomial N K f ≠ 0 := by
  obtain ⟨α₀, hα₀⟩ := MvPolynomial.support_nonempty.mpr hf0
  have hcoeff : (cremonaPolynomial N K f).coeff (cremonaExp α₀) = f.coeff α₀ := by
    rw [cremonaPolynomial_eq_sum_monomial, MvPolynomial.coeff_sum]
    simp_rw [MvPolynomial.coeff_monomial]
    rw [Finset.sum_eq_single α₀]
    · simp
    · intro α hα hne
      have hdeg : α.degree = d := by
        rw [Finsupp.degree_eq_weight_one]; exact hf (MvPolynomial.mem_support_iff.mp hα)
      have hdeg₀ : α₀.degree = d := by
        rw [Finsupp.degree_eq_weight_one]; exact hf (MvPolynomial.mem_support_iff.mp hα₀)
      rw [ite_eq_right (fun heq ↦ hne (cremonaExp_injOn_degree hN hdeg hdeg₀ heq))]
    · intro hnot; exact False.elim (hnot hα₀)
  intro h0
  rw [h0, AddMonoidAlgebra.coeff_zero] at hcoeff
  exact MvPolynomial.mem_support_iff.mp hα₀ hcoeff.symm

end CremonaTransform

/-! ### 2. Lower Bounds on the Very General Waldschmidt Constant -/

section WaldschmidtLowerBounds

private lemma taylor_monomial_single {K : Type u} [CommSemiring K] {N : ℕ}
    (j : Fin (N + 1)) (u : Fin (N + 1) →₀ ℕ) (c : K) :
    MvPolynomial.taylor (Pi.single j (1 : K)) (MvPolynomial.monomial u c) =
      MvPolynomial.monomial (u.erase j) c *
        (MvPolynomial.X j + 1 : MvPolynomial (Fin (N + 1)) K) ^ u j := by
  have hu_eq : u = u.erase j + Finsupp.single j (u j) :=
    (Finsupp.single_add_erase j u).symm.trans (add_comm _ _)
  conv_lhs => arg 2; arg 1; rw [hu_eq]
  rw [MvPolynomial.monomial_add_single, map_mul, map_pow, MvPolynomial.taylor_X]
  have her : MvPolynomial.aeval
      (fun i : Fin (N + 1) ↦ MvPolynomial.X i + MvPolynomial.C ((Pi.single j (1 : K)) i))
      (MvPolynomial.monomial (u.erase j) c) =
      MvPolynomial.monomial (u.erase j) c := by
    rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq, MvPolynomial.monomial_eq]
    congr 1
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hij : i ≠ j := by rintro rfl; simp at hi
    simp [hij]
  rw [MvPolynomial.taylor_apply, her, Pi.single_eq_same, map_one]

private lemma erase_eq_zero_of_mem_support_X_add_one_pow {K : Type u} [CommSemiring K]
    [Nontrivial K] {N : ℕ} {j : Fin (N + 1)} {k : ℕ} {w : Fin (N + 1) →₀ ℕ}
    (hw : w ∈ ((MvPolynomial.X j + 1 : MvPolynomial (Fin (N + 1)) K) ^ k).support) :
    w.erase j = 0 := by
  ext r
  by_cases hrj : r = j
  · simp [hrj]
  · rw [Finsupp.erase_ne hrj, Finsupp.zero_apply]
    by_contra hwr
    have hdegOf :
        0 < ((MvPolynomial.X j + 1 : MvPolynomial (Fin (N + 1)) K) ^ k).degreeOf r :=
      lt_of_lt_of_le (Nat.pos_of_ne_zero hwr) (MvPolynomial.monomial_le_degreeOf r hw)
    have hle : ((MvPolynomial.X j + 1 : MvPolynomial (Fin (N + 1)) K) ^ k).degreeOf r ≤
        k * (MvPolynomial.X j + 1 : MvPolynomial (Fin (N + 1)) K).degreeOf r :=
      MvPolynomial.degreeOf_pow_le r _ _
    have h0 : (MvPolynomial.X j + 1 : MvPolynomial (Fin (N + 1)) K).degreeOf r = 0 :=
      Nat.eq_zero_of_le_zero ((MvPolynomial.degreeOf_add_le r
        (MvPolynomial.X j : MvPolynomial (Fin (N + 1)) K) 1).trans
        (by simp [MvPolynomial.degreeOf_X, hrj]))
    rw [h0, mul_zero] at hle
    omega

private lemma le_erase_degree_of_le_orderAt_single {K : Type u} [CommSemiring K] [Nontrivial K]
    {N d m : ℕ} {F : MvPolynomial (Fin (N + 1)) K} (hF : F.IsHomogeneous d) {j : Fin (N + 1)}
    (hord : (m : ℕ∞) ≤ F.orderAt (Pi.single j (1 : K)))
    {α : Fin (N + 1) →₀ ℕ} (hα : α ∈ F.support) :
    m ≤ (α.erase j).degree := by
  classical
  have hcoeff_eq :
      (MvPolynomial.taylor (Pi.single j (1 : K)) F).coeff (α.erase j) = F.coeff α := by
    conv_lhs => rw [F.as_sum, map_sum, MvPolynomial.coeff_sum]
    rw [Finset.sum_eq_single α]
    · rw [taylor_monomial_single, mul_comm]
      rw [show (((MvPolynomial.X j + 1 : MvPolynomial (Fin (N + 1)) K) ^ α j) *
            MvPolynomial.monomial (α.erase j) (F.coeff α)).coeff (α.erase j) =
          (((MvPolynomial.X j + 1 : MvPolynomial (Fin (N + 1)) K) ^ α j) *
            MvPolynomial.monomial (α.erase j) (F.coeff α)).coeff (0 + α.erase j) by
          rw [zero_add],
        MvPolynomial.coeff_mul_monomial]
      have hconst : ((MvPolynomial.X j + 1 : MvPolynomial (Fin (N + 1)) K) ^ α j).coeff 0 = 1 := by
        rw [← MvPolynomial.constantCoeff_eq, map_pow, map_add, MvPolynomial.constantCoeff_X,
          map_one, zero_add, one_pow]
      rw [hconst, one_mul]
    · intro u hu hne
      rw [taylor_monomial_single]
      by_contra hnz
      obtain ⟨u', hu', w, hw, huw⟩ :=
        Finset.mem_add.mp (MvPolynomial.support_mul _ _ (MvPolynomial.mem_support_iff.mpr hnz))
      have hu'_eq : u' = u.erase j := by
        rw [MvPolynomial.support_monomial, ite_eq_right (MvPolynomial.mem_support_iff.mp hu),
          Finset.mem_singleton] at hu'
        exact hu'
      subst hu'_eq
      have her_eq : u.erase j = α.erase j := by
        have h1 := congrArg (fun z : Fin (N + 1) →₀ ℕ ↦ z.erase j) huw
        simpa [Finsupp.erase_add, erase_eq_zero_of_mem_support_X_add_one_pow hw] using h1
      have hu_deg : u.degree = d := by
        rw [Finsupp.degree_eq_weight_one]; exact hF (MvPolynomial.mem_support_iff.mp hu)
      have hα_deg : α.degree = d := by
        rw [Finsupp.degree_eq_weight_one]; exact hF (MvPolynomial.mem_support_iff.mp hα)
      have hsum_u : u j + (u.erase j).degree = d := by
        rw [← Finsupp.degree_single j (u j), ← map_add, Finsupp.single_add_erase, hu_deg]
      have hsum_α : α j + (α.erase j).degree = d := by
        rw [← Finsupp.degree_single j (α j), ← map_add, Finsupp.single_add_erase, hα_deg]
      have huj : u j = α j := by rw [her_eq] at hsum_u; omega
      exact hne (by
        rw [← Finsupp.single_add_erase j u, ← Finsupp.single_add_erase j α, huj, her_eq])
    · intro hnot; exact False.elim (hnot hα)
  have hcoeff_ne :
      (MvPolynomial.taylor (Pi.single j (1 : K)) F).coeff (α.erase j) ≠ 0 := by
    rw [hcoeff_eq]; exact MvPolynomial.mem_support_iff.mp hα
  exact_mod_cast hord.trans (MvPolynomial.orderAt_le hcoeff_ne)

private lemma single_ne_zero_of_field {K : Type u} [Field K] {N : ℕ} (j : Fin (N + 1)) :
    (Pi.single j (1 : K) : Fin (N + 1) → K) ≠ 0 := fun h0 ↦ by
  have hjj := congrFun h0 j
  simp at hjj

private lemma le_orderAt_of_mem_minimalSymbolicPow_pointSetIdeal
    {K : Type u} [Field K] {N s m d : ℕ} {a : Fin s → Fin (N + 1) → K}
    {F : MvPolynomial (Fin (N + 1)) K} (hFhom : F.IsHomogeneous d)
    (hFI : F ∈ (pointSetIdeal a).minimalSymbolicPow m)
    {i : Fin s} (hi : a i ≠ 0) :
    (m : ℕ∞) ≤ F.orderAt (a i) := by
  have hP : pointOfTuple (a i) hi ∈ pointSetOfTuple a :=
    mem_pointSetOfTuple_iff.mpr ⟨i, hi, rfl⟩
  have hmem := (MvPolynomial.mem_minimalSymbolicPow_projPointsIdeal_iff_of_isHomogeneous
    (pointSetOfTuple a) hFhom m).mp (by simpa [pointSetIdeal_def] using hFI) _ hP
  rwa [pointOfTuple_def, MvPolynomial.orderAt_rep_eq_of_mk_eq hi rfl hFhom] at hmem

private lemma orderAt_le_orderAt_cremonaPolynomial_ones
    {K : Type u} [CommRing K] {N : ℕ} (F : MvPolynomial (Fin (N + 1)) K) :
    F.orderAt (fun _ : Fin (N + 1) ↦ (1 : K)) ≤
      (cremonaPolynomial N K F).orderAt (fun _ : Fin (N + 1) ↦ (1 : K)) := by
  have h1 := MvPolynomial.orderAt_le_orderAt_aeval
    (fun i : Fin (N + 1) ↦ ∏ j ∈ Finset.univ.erase i, MvPolynomial.X j)
    (fun _ : Fin (N + 1) ↦ (1 : K)) F
  have hev : (fun i : Fin (N + 1) ↦ MvPolynomial.eval (fun _ : Fin (N + 1) ↦ (1 : K))
      (∏ j ∈ Finset.univ.erase i, MvPolynomial.X j)) = fun _ ↦ (1 : K) := by
    ext i; simp
  rw [hev] at h1
  simpa [cremonaPolynomial_def] using h1

/-- **Coordinate-point lower bound**: over an uncountable field `K` with `1 ≤ N`, the very general
Waldschmidt constant of `s ≥ N + 1` points in `ℙ^N_K` satisfies
`(N + 1) / N ≤ veryGeneralWaldschmidt K N s`. -/
theorem veryGeneralWaldschmidt_ge_add_one_div {K : Type u} [Field K] [Uncountable K]
    {N s : ℕ} (hN : 1 ≤ N) (hs : N + 1 ≤ s) :
    ((N : ℝ) + 1) / (N : ℝ) ≤ veryGeneralWaldschmidt K N s := by
  -- Step 1: Specialize `N + 1` points to the coordinate basis vectors `[e_0], ..., [e_N]`.
  have hbase : ((N : ℝ) + 1) / (N : ℝ) ≤ veryGeneralWaldschmidt K N (N + 1) := by
    let a : Fin (N + 1) → Fin (N + 1) → K := fun j ↦ Pi.single j (1 : K)
    have ha_nz : IsNonzeroCoordTuple a :=
      isNonzeroCoordTuple_iff.mpr fun j ↦ single_ne_zero_of_field j
    have ha_row : ∀ j : Fin (N + 1), a j ≠ 0 := isNonzeroCoordTuple_iff.mp ha_nz
    refine le_veryGeneralWaldschmidt_of_exists N (N + 1) ⟨a, ha_nz, ?_⟩
    rw [Ideal.le_waldschmidtConstant_iff]
    intro m hm
    let I := (pointSetIdeal a).minimalSymbolicPow m
    obtain ⟨F, hFI, hF0, hFhom⟩ := Ideal.exists_mem_isHomogeneous_initialDegree
      (isHomogeneous_minimalSymbolicPow_pointSetIdeal a m)
      (minimalSymbolicPow_pointSetIdeal_ne_bot hN a m)
    set d : ℕ :=
      (I.initialDegree (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K)).toNat
    -- Step 2: Bound `|(α.erase j)| ≥ m` for any `α ∈ F.support` and sum over `j`.
    obtain ⟨α, hα⟩ := MvPolynomial.support_nonempty.mpr hF0
    have hα_deg : α.degree = d := by
      rw [Finsupp.degree_eq_weight_one]; exact hFhom (MvPolynomial.mem_support_iff.mp hα)
    have hm_le : ∀ j : Fin (N + 1), m ≤ (α.erase j).degree := fun j ↦
      le_erase_degree_of_le_orderAt_single hFhom
        (le_orderAt_of_mem_minimalSymbolicPow_pointSetIdeal hFhom hFI (ha_row j)) hα
    have hsum_er : ∀ j : Fin (N + 1), α j + (α.erase j).degree = d := fun j ↦ by
      rw [← Finsupp.degree_single j (α j), ← map_add, Finsupp.single_add_erase, hα_deg]
    have hsum_all : (∑ j : Fin (N + 1), α j) + ∑ j : Fin (N + 1), (α.erase j).degree =
        (N + 1) * d := by
      rw [← Finset.sum_add_distrib]
      simp_rw [hsum_er]
      simp
    have hsum_α : ∑ j : Fin (N + 1), α j = d := by
      rw [← hα_deg, Finsupp.degree_eq_sum]
    have hsum_m : (N + 1) * m ≤ ∑ j : Fin (N + 1), (α.erase j).degree := by
      calc (N + 1) * m = ∑ _ : Fin (N + 1), m := by simp
        _ ≤ ∑ j : Fin (N + 1), (α.erase j).degree := Finset.sum_le_sum fun j _ ↦ hm_le j
    have hnat : (N + 1) * m ≤ d * N := by
      have h1 : (N + 1) * m + d ≤ (N + 1) * d := by omega
      have h2 : (N + 1) * d = d * N + d := by ring
      omega
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
    rw [div_le_div_iff₀ hNpos hmpos]
    exact_mod_cast hnat
  exact hbase.trans (veryGeneralWaldschmidt_mono_points hN hs)

/-- **Cremona lower bound**: over an uncountable field `K` with `1 ≤ N`, the very general
Waldschmidt constant of `s ≥ N + 2` points in `ℙ^N_K` satisfies
`(N + 2) / N ≤ veryGeneralWaldschmidt K N s`. -/
theorem cremona_veryGeneralWaldschmidt_ge {K : Type u} [Field K] [Uncountable K]
    {N s : ℕ} (hN : 1 ≤ N) (hs : N + 2 ≤ s) :
    ((N : ℝ) + 2) / (N : ℝ) ≤ veryGeneralWaldschmidt K N s := by
  -- Step 1: Specialize `N + 2` points to `[e_0], ..., [e_N]` and `[1 : ⋯ : 1]`.
  have hbase : ((N : ℝ) + 2) / (N : ℝ) ≤ veryGeneralWaldschmidt K N (N + 2) := by
    let a : Fin (N + 2) → Fin (N + 1) → K :=
      Fin.snoc (fun j : Fin (N + 1) ↦ Pi.single j (1 : K)) (fun _ ↦ 1)
    have ha_nz : IsNonzeroCoordTuple a := isNonzeroCoordTuple_iff.mpr fun i ↦ by
      cases i using Fin.lastCases with
      | last =>
        intro h0
        have h := congrFun h0 0
        simp [a] at h
      | cast j =>
        simp [a]
    have ha_row : ∀ i : Fin (N + 2), a i ≠ 0 := isNonzeroCoordTuple_iff.mp ha_nz
    refine le_veryGeneralWaldschmidt_of_exists N (N + 2) ⟨a, ha_nz, ?_⟩
    rw [Ideal.le_waldschmidtConstant_iff]
    intro m hm
    let I := (pointSetIdeal a).minimalSymbolicPow m
    obtain ⟨F, hFI, hF0, hFhom⟩ := Ideal.exists_mem_isHomogeneous_initialDegree
      (isHomogeneous_minimalSymbolicPow_pointSetIdeal a m)
      (minimalSymbolicPow_pointSetIdeal_ne_bot hN a m)
    set d : ℕ :=
      (I.initialDegree (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K)).toNat
    have hord_single : ∀ j : Fin (N + 1), (m : ℕ∞) ≤ F.orderAt (Pi.single j (1 : K)) := fun j ↦ by
      simpa [a] using le_orderAt_of_mem_minimalSymbolicPow_pointSetIdeal hFhom hFI
        (ha_row (Fin.castSucc j))
    have hord_one : (m : ℕ∞) ≤ F.orderAt (fun _ : Fin (N + 1) ↦ (1 : K)) := by
      simpa [a] using le_orderAt_of_mem_minimalSymbolicPow_pointSetIdeal hFhom hFI
        (ha_row (Fin.last (N + 1)))
    -- Step 2: Apply the Cremona transform and factor out `M = (∏_j X_j)^m` from `G = Cr_N(F)`.
    let G : MvPolynomial (Fin (N + 1)) K := cremonaPolynomial N K F
    have hG_hom : G.IsHomogeneous (N * d) := cremonaPolynomial_hom hFhom
    have hG0 : G ≠ 0 := cremonaPolynomial_ne_zero_of_isHomogeneous hN hFhom hF0
    have hm_le_G : ∀ β ∈ G.support, ∀ j : Fin (N + 1), m ≤ β j := by
      intro β hβ j
      obtain ⟨α, hα, rfl⟩ := exists_mem_support_cremonaExp_eq hβ
      rw [cremonaExp_eq_erase_degree]
      exact le_erase_degree_of_le_orderAt_single hFhom (hord_single j) hα
    let μ : Fin (N + 1) →₀ ℕ := Finsupp.equivFunOnFinite.symm fun _ ↦ m
    let M : MvPolynomial (Fin (N + 1)) K :=
      (∏ j : Fin (N + 1), (MvPolynomial.X j : MvPolynomial (Fin (N + 1)) K)) ^ m
    have hM_mon : M = MvPolynomial.monomial μ (1 : K) :=
      TauCeti.prod_X_pow_eq_monomial_equivFunOnFinite_symm m
    let H : MvPolynomial (Fin (N + 1)) K :=
      ∑ β ∈ G.support, MvPolynomial.monomial (β - μ) (G.coeff β)
    have hμ_app : ∀ j : Fin (N + 1), μ j = m := fun _ ↦ rfl
    have hG_eq : G = M * H := by
      rw [hM_mon, Finset.mul_sum]
      conv_lhs => rw [G.as_sum]
      refine Finset.sum_congr rfl fun β hβ ↦ ?_
      rw [MvPolynomial.monomial_mul_monomial, one_mul]
      refine congrArg (fun e ↦ MvPolynomial.monomial e (G.coeff β)) (Finsupp.ext fun j ↦ ?_)
      simp only [Finsupp.add_apply, Finsupp.tsub_apply, hμ_app j]
      exact (Nat.add_sub_cancel' (hm_le_G β hβ j)).symm
    have hH0 : H ≠ 0 := fun h0 ↦ hG0 (by rw [hG_eq, h0, mul_zero])
    have hμ_deg : μ.degree = (N + 1) * m := by
      rw [Finsupp.degree_eq_sum]
      simp [hμ_app]
    have hmul_le_Nd : (N + 1) * m ≤ N * d := by
      obtain ⟨β₀, hβ₀⟩ := MvPolynomial.support_nonempty.mpr hG0
      have hβ₀_deg : β₀.degree = N * d := by
        rw [Finsupp.degree_eq_weight_one]; exact hG_hom (MvPolynomial.mem_support_iff.mp hβ₀)
      calc (N + 1) * m = μ.degree := hμ_deg.symm
        _ = ∑ j : Fin (N + 1), μ j := Finsupp.degree_eq_sum μ
        _ ≤ ∑ j : Fin (N + 1), β₀ j :=
          Finset.sum_le_sum fun j _ ↦ (hμ_app j) ▸ hm_le_G β₀ hβ₀ j
        _ = β₀.degree := (Finsupp.degree_eq_sum β₀).symm
        _ = N * d := hβ₀_deg
    have hH_hom : H.IsHomogeneous (N * d - (N + 1) * m) := by
      refine MvPolynomial.IsHomogeneous.sum _ _ _ fun β hβ ↦ ?_
      refine MvPolynomial.isHomogeneous_monomial (G.coeff β) ?_
      have hβ_deg : β.degree = N * d := by
        rw [Finsupp.degree_eq_weight_one]; exact hG_hom (MvPolynomial.mem_support_iff.mp hβ)
      have hμ_le : μ ≤ β := fun j ↦ by
        rw [hμ_app j]; exact hm_le_G β hβ j
      have hdeg_add := congrArg Finsupp.degree (add_tsub_cancel_of_le hμ_le)
      rw [map_add, hμ_deg, hβ_deg] at hdeg_add
      omega
    -- Step 3: Track vanishing order at `(1, ..., 1)` to bound `m ≤ deg(H) = N * d - (N + 1) * m`.
    have hM_ord : M.orderAt (fun _ : Fin (N + 1) ↦ (1 : K)) = 0 := by
      rw [MvPolynomial.orderAt_eq_zero_iff]
      simp [M]
    have hG_ord : G.orderAt (fun _ : Fin (N + 1) ↦ (1 : K)) =
        H.orderAt (fun _ : Fin (N + 1) ↦ (1 : K)) := by
      rw [hG_eq, MvPolynomial.orderAt_mul, hM_ord, zero_add]
    have hH_ord : H.orderAt (fun _ : Fin (N + 1) ↦ (1 : K)) ≤ ((N * d - (N + 1) * m : ℕ) : ℕ∞) := by
      rw [← hH_hom.totalDegree hH0]
      exact MvPolynomial.orderAt_le_totalDegree hH0 _
    have hm_le_sub : m ≤ N * d - (N + 1) * m := by
      exact_mod_cast hord_one.trans
        ((orderAt_le_orderAt_cremonaPolynomial_ones F).trans (hG_ord ▸ hH_ord))
    have hnat : (N + 2) * m ≤ d * N := by
      have h1 : (N + 2) * m = (N + 1) * m + m := by ring
      have h2 : d * N = N * d := by ring
      omega
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
    rw [div_le_div_iff₀ hNpos hmpos]
    exact_mod_cast hnat
  exact hbase.trans (veryGeneralWaldschmidt_mono_points hN hs)

end WaldschmidtLowerBounds

/-! ### 3. Demailly's Bound at Order `3` for Up to `N + 2` Very General Points -/

section DemaillyThree

private lemma add_two_mul_choose_lt_add_five {N : ℕ} (hN : 3 ≤ N) :
    (N + 2) * (N + 2).choose N < (N + 5).choose N := by
  have hc2 : (N + 2).choose N = (N + 2).choose 2 := by
    rw [← Nat.choose_symm (by omega : N ≤ N + 2), show N + 2 - N = 2 by omega]
  have hc5 : (N + 5).choose N = (N + 5).choose 5 := by
    rw [← Nat.choose_symm (by omega : N ≤ N + 5), show N + 5 - N = 5 by omega]
  rw [hc2, hc5]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hN
  have hd2 : 2 * (k + 3 + 2).choose 2 = (k + 3 + 2) * (k + 3 + 1) := by
    have h := Nat.descFactorial_eq_factorial_mul_choose (k + 3 + 2) 2
    rw [Nat.descFactorial_succ, Nat.descFactorial_one, Nat.factorial_two] at h
    rw [show k + 3 + 2 - 1 = k + 3 + 1 by omega] at h
    linarith
  have hd5 : 120 * (k + 3 + 5).choose 5 =
      (k + 3 + 5) * (k + 3 + 4) * (k + 3 + 3) * (k + 3 + 2) * (k + 3 + 1) := by
    have h := Nat.descFactorial_eq_factorial_mul_choose (k + 3 + 5) 5
    have hfact : Nat.factorial 5 = 120 := by decide
    have hdesc : (k + 3 + 5).descFactorial 5 =
        (k + 3 + 5) * (k + 3 + 4) * (k + 3 + 3) * (k + 3 + 2) * (k + 3 + 1) := by
      simp only [Nat.descFactorial_succ, Nat.descFactorial_zero]
      rw [show k + 3 + 5 - 4 = k + 3 + 1 by omega,
        show k + 3 + 5 - 3 = k + 3 + 2 by omega,
        show k + 3 + 5 - 2 = k + 3 + 3 by omega,
        show k + 3 + 5 - 1 = k + 3 + 4 by omega,
        show k + 3 + 5 - 0 = k + 3 + 5 by omega]
      ring
    rw [hfact, hdesc] at h
    exact h.symm
  have hmul : 120 * ((k + 3 + 2) * (k + 3 + 2).choose 2) =
      60 * (k + 3 + 2) * (2 * (k + 3 + 2).choose 2) := by
    ring
  rw [← Nat.mul_lt_mul_left (by decide : 0 < 120), hmul, hd2, hd5]
  have hcub : 60 * (k + 3 + 2) < (k + 3 + 5) * (k + 3 + 4) * (k + 3 + 3) := by
    have hid : (k + 3 + 5) * (k + 3 + 4) * (k + 3 + 3) =
        60 * (k + 3 + 2) + (k ^ 3 + 21 * k ^ 2 + 86 * k + 36) := by ring
    omega
  have hpos : 0 < (k + 3 + 2) * (k + 3 + 1) := by positivity
  calc 60 * (k + 3 + 2) * ((k + 3 + 2) * (k + 3 + 1))
      < (k + 3 + 5) * (k + 3 + 4) * (k + 3 + 3) * ((k + 3 + 2) * (k + 3 + 1)) :=
        Nat.mul_lt_mul_of_pos_right hcub hpos
    _ = (k + 3 + 5) * (k + 3 + 4) * (k + 3 + 3) * (k + 3 + 2) * (k + 3 + 1) := by ring

private lemma satisfiesDemaillyBound_three_of_initialDegree_le
    {K : Type u} [Field K] {N s d : ℕ} (hN : 3 ≤ N) {a : Fin s → Fin (N + 1) → K}
    (hinit : ((pointSetIdeal a).minimalSymbolicPow 3).initialDegree
      (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K) ≤ (d : ℕ))
    {c : ℝ} (hfrac : ((d : ℝ) + (N : ℝ) - 1) / ((3 : ℝ) + (N : ℝ) - 1) ≤ c)
    (hwc : c ≤ (pointSetIdeal a).waldschmidtConstant
      (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K)) :
    Ideal.SatisfiesDemaillyBound N (pointSetIdeal a) 3 := by
  have hden_pos : (0 : ℝ) < (3 : ℝ) + (N : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN
    linarith
  rw [Ideal.satisfiesDemaillyBound_iff]
  have hinit_real :
      ((((pointSetIdeal a).minimalSymbolicPow 3).initialDegree
        (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K)).toNat : ℝ) ≤ (d : ℝ) := by
    exact_mod_cast ENat.toNat_le_of_le_natCast hinit
  have hnum :
      (((((pointSetIdeal a).minimalSymbolicPow 3).initialDegree
          (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K)).toNat : ℝ) +
        (N : ℝ) - 1) / ((3 : ℝ) + (N : ℝ) - 1) ≤
        ((d : ℝ) + (N : ℝ) - 1) / ((3 : ℝ) + (N : ℝ) - 1) :=
    div_le_div_of_nonneg_right (by linarith) hden_pos.le
  exact hnum.trans (hfrac.trans hwc)

private lemma initialDegree_minimalSymbolicPow_three_le_three_of_le
    {K : Type u} [Field K] {N s : ℕ} (hsN : s ≤ N) (a : Fin s → Fin (N + 1) → K) :
    ((pointSetIdeal a).minimalSymbolicPow 3).initialDegree
      (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K) ≤ (3 : ℕ) := by
  let T : (Fin (N + 1) → K) →ₗ[K] (Fin s → K) :=
    { toFun := fun v i ↦ ∑ j : Fin (N + 1), a i j * v j
      map_add' := fun u v ↦ funext fun i ↦ by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c v ↦ funext fun i ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by ring }
  have hker_pos : 0 < Module.finrank K (LinearMap.ker T) := by
    have hsum := LinearMap.finrank_range_add_finrank_ker T
    have hdom : Module.finrank K (Fin (N + 1) → K) = N + 1 := by
      simp [Module.finrank_fintype_fun_eq_card]
    have hrange : Module.finrank K (LinearMap.range T) ≤ s := by
      simpa [Module.finrank_fintype_fun_eq_card] using Submodule.finrank_le (LinearMap.range T)
    omega
  have hker_ne : LinearMap.ker T ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hker_pos; omega
  obtain ⟨c, hc_ker, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  let L : MvPolynomial (Fin (N + 1)) K :=
    ∑ j : Fin (N + 1), MvPolynomial.C (c j) * MvPolynomial.X j
  have hL0 : L ≠ 0 := by
    obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin (N + 1), c j₀ ≠ 0 := by
      by_contra! hall; exact hc0 (funext hall)
    intro h0
    have hc := congrArg
      (fun p : MvPolynomial (Fin (N + 1)) K ↦ p.coeff (Finsupp.single j₀ 1)) h0
    simp only [L, MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X,
      AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hc
    rw [Finset.sum_eq_single j₀] at hc
    · simp only [↓reduceIte, mul_one] at hc; exact hj₀ hc
    · intro j _ hj
      have hsne : Finsupp.single j (1 : ℕ) ≠ Finsupp.single j₀ 1 := fun h ↦
        hj ((Finsupp.single_left_inj one_ne_zero).mp h)
      rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hsne h)), mul_zero]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ j₀))
  have hLhom : L.IsHomogeneous 1 := MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ ↦
    MvPolynomial.isHomogeneous_C_mul_X (c j) j
  have hL3_hom : (L ^ 3).IsHomogeneous 3 := by
    simpa only [one_mul] using hLhom.pow 3
  have hL3_mem : L ^ 3 ∈ (pointSetIdeal a).minimalSymbolicPow 3 := by
    rw [pointSetIdeal_def,
      MvPolynomial.mem_minimalSymbolicPow_projPointsIdeal_iff_of_isHomogeneous
        (pointSetOfTuple a) hL3_hom 3]
    intro P hP
    obtain ⟨i, hi, rfl⟩ := mem_pointSetOfTuple_iff.mp hP
    rw [pointOfTuple_def, MvPolynomial.orderAt_rep_eq_of_mk_eq hi rfl hL3_hom,
      MvPolynomial.orderAt_pow]
    have hev : MvPolynomial.eval (a i) L = 0 := by
      simp only [L, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
      have hi0 := congrFun (LinearMap.mem_ker.mp hc_ker) i
      simpa [T, mul_comm] using hi0
    have hord1 : (1 : ℕ∞) ≤ L.orderAt (a i) :=
      Order.one_le_iff_pos.mpr (MvPolynomial.orderAt_pos_iff.mpr hev)
    simpa using nsmul_le_nsmul_right hord1 3
  exact Ideal.initialDegree_le_of_mem hL3_mem
    ((MvPolynomial.mem_homogeneousSubmodule 3 _).mpr hL3_hom) (pow_ne_zero 3 hL0)

private lemma holdsForVeryGeneralPoints_det_ne_zero {K : Type u} [Field K] (N : ℕ) :
    HoldsForVeryGeneralPoints K N (N + 1) (fun a ↦ (Matrix.of a).det ≠ 0) := by
  let detPoly : MvPolynomial (Fin (N + 1) × Fin (N + 1)) K :=
    (Matrix.of fun i j ↦ MvPolynomial.X (i, j)).det
  have hmap (a : Fin (N + 1) → Fin (N + 1) → K) :
      MvPolynomial.eval (Function.uncurry a) detPoly = (Matrix.of a).det := by
    dsimp only [detPoly]
    rw [RingHom.map_det]
    congr 1
    ext i j
    simp
  have hdet_ne : detPoly ≠ 0 := by
    let idMat : Matrix (Fin (N + 1)) (Fin (N + 1)) K := 1
    intro h0
    have hev := congrArg (MvPolynomial.eval (Function.uncurry fun i j ↦ idMat i j)) h0
    rw [hmap, show Matrix.of (fun i j ↦ idMat i j) = idMat from rfl, Matrix.det_one, map_zero]
      at hev
    exact one_ne_zero hev
  exact HoldsForGeneralPoints.toVeryGeneral <| holdsForGeneralPoints_iff.mpr
    ⟨detPoly, hdet_ne, fun a ha ↦ by rwa [← hmap]⟩

private lemma initialDegree_minimalSymbolicPow_three_le_four_of_det_ne_zero
    {K : Type u} [Field K] {N : ℕ} (hN : 3 ≤ N) {a : Fin (N + 1) → Fin (N + 1) → K}
    (hdet : (Matrix.of a).det ≠ 0) :
    ((pointSetIdeal a).minimalSymbolicPow 3).initialDegree
      (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K) ≤ (4 : ℕ) := by
  classical
  let A : Matrix (Fin (N + 1)) (Fin (N + 1)) K := Matrix.of a
  let : Invertible A.det := (isUnit_iff_ne_zero.mpr hdet).invertible
  let : Invertible A := Matrix.invertibleOfDetInvertible A
  let M : Matrix (Fin (N + 1)) (Fin (N + 1)) K := A⁻¹
  have hAM : A * M = 1 := Matrix.mul_inv_of_invertible A
  let L : Fin (N + 1) → MvPolynomial (Fin (N + 1)) K := fun r ↦
    ∑ j : Fin (N + 1), MvPolynomial.C (M j r) * MvPolynomial.X j
  have hL_eval : ∀ i r : Fin (N + 1),
      MvPolynomial.eval (a i) (L r) = if i = r then 1 else 0 := fun i r ↦ by
    simp only [L, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
    have hmul := congrFun (congrFun hAM i) r
    simpa [A, M, Matrix.mul_apply, mul_comm, Matrix.one_apply] using hmul
  have hL_ne : ∀ r : Fin (N + 1), L r ≠ 0 := fun r h0 ↦ by
    have hev := congrArg (MvPolynomial.eval (a r)) h0
    rw [hL_eval r r, map_zero] at hev
    simp at hev
  have hL_hom : ∀ r : Fin (N + 1), (L r).IsHomogeneous 1 := fun r ↦
    MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ ↦
      MvPolynomial.isHomogeneous_C_mul_X (M j r) j
  let ι : Fin 4 → Fin (N + 1) := fun k ↦ ⟨k.1, by omega⟩
  have hι_inj : Function.Injective ι := fun _ _ h ↦ Fin.ext (Fin.mk.inj h)
  let F : MvPolynomial (Fin (N + 1)) K := ∏ k : Fin 4, L (ι k)
  have hF0 : F ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ ↦ hL_ne (ι k)
  have hFhom : F.IsHomogeneous 4 := by
    have h4 : ∑ _ : Fin 4, 1 = 4 := by simp
    rw [← h4]
    exact MvPolynomial.IsHomogeneous.prod _ _ _ fun k _ ↦ hL_hom (ι k)
  have hFmem : F ∈ (pointSetIdeal a).minimalSymbolicPow 3 := by
    rw [pointSetIdeal_def,
      MvPolynomial.mem_minimalSymbolicPow_projPointsIdeal_iff_of_isHomogeneous
        (pointSetOfTuple a) hFhom 3]
    intro P hP
    obtain ⟨i, hi, rfl⟩ := mem_pointSetOfTuple_iff.mp hP
    rw [pointOfTuple_def, MvPolynomial.orderAt_rep_eq_of_mk_eq hi rfl hFhom]
    dsimp only [F]
    rw [MvPolynomial.orderAt_prod]
    let S : Finset (Fin 4) := Finset.univ.filter fun k ↦ ι k ≠ i
    have hS_card : 3 ≤ S.card := by
      have hcomp : (Finset.univ.filter fun k : Fin 4 ↦ ι k = i).card ≤ 1 := by
        rw [Finset.card_le_one]
        intro k₁ hk₁ k₂ hk₂
        exact hι_inj ((Finset.mem_filter.mp hk₁).2.trans (Finset.mem_filter.mp hk₂).2.symm)
      have hpart := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin 4))) (fun k ↦ ι k = i)
      simp only [Finset.card_univ, Fintype.card_fin] at hpart
      change _ + S.card = 4 at hpart
      omega
    calc (3 : ℕ∞) ≤ (S.card : ℕ∞) := Nat.cast_le.mpr hS_card
      _ = ∑ _ ∈ S, (1 : ℕ∞) := by simp
      _ ≤ ∑ k ∈ S, (L (ι k)).orderAt (a i) := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        have hne : i ≠ ι k := (Finset.mem_filter.mp hk).2.symm
        exact Order.one_le_iff_pos.mpr (MvPolynomial.orderAt_pos_iff.mpr (by
          rw [hL_eval i (ι k), ite_eq_right_iff.mpr (fun h ↦ False.elim (hne h))]))
      _ ≤ ∑ k : Fin 4, (L (ι k)).orderAt (a i) :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  exact Ideal.initialDegree_le_of_mem hFmem
    ((MvPolynomial.mem_homogeneousSubmodule 4 _).mpr hFhom) hF0

/-- **Demailly's bound at order `3` for up to `N + 2` very general points**: over an uncountable
field `K`, whenever `3 ≤ N` and `1 ≤ s ≤ N + 2`, very general `s`-tuples of points in `ℙ^N_K`
satisfy `Ideal.SatisfiesDemaillyBound N (pointSetIdeal a) 3`. -/
theorem holdsForVeryGeneralPoints_demaillyThree_of_le_add_two
    {K : Type u} [Field K] [Uncountable K] {N s : ℕ} (hN : 3 ≤ N) (hs1 : 1 ≤ s)
    (hs : s ≤ N + 2) :
    HoldsForVeryGeneralPoints K N s
      (fun a ↦ Ideal.SatisfiesDemaillyBound N (pointSetIdeal a) 3) := by
  have hwc := holdsForVeryGeneralPoints_le_veryGeneralWaldschmidt (K := K) N s
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hden_pos : (0 : ℝ) < (3 : ℝ) + (N : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN
    linarith
  by_cases hsN : s ≤ N
  · -- Case 1: `1 ≤ s ≤ N`, where `α(I^{(3)}) ≤ 3` and `widehat{α}_{N, s}(K) ≥ 1`.
    have h1_le : (1 : ℝ) ≤ veryGeneralWaldschmidt K N s := by
      rw [← veryGeneralWaldschmidt_one (K := K) (by omega : 1 ≤ N)]
      exact veryGeneralWaldschmidt_mono_points (by omega : 1 ≤ N) hs1
    refine hwc.mono fun a ha ↦ satisfiesDemaillyBound_three_of_initialDegree_le hN
      (initialDegree_minimalSymbolicPow_three_le_three_of_le hsN a) ?_ (h1_le.trans ha)
    rw [div_le_one hden_pos]
    norm_num
  · rcases eq_or_lt_of_le (show N + 1 ≤ s by omega) with rfl | hgt
    · -- Case 2: `s = N + 1`, where `α(I^{(3)}) ≤ 4` on `det(a) ≠ 0` and
      -- `widehat{α}_{N, N + 1}(K) ≥ (N + 1) / N`.
      have hwc_ge : ((N : ℝ) + 1) / (N : ℝ) ≤ veryGeneralWaldschmidt K N (N + 1) :=
        veryGeneralWaldschmidt_ge_add_one_div (by omega : 1 ≤ N) le_rfl
      refine ((holdsForVeryGeneralPoints_det_ne_zero (K := K) N).and hwc).mono
        fun a ⟨hdet, ha_wc⟩ ↦ satisfiesDemaillyBound_three_of_initialDegree_le hN
          (initialDegree_minimalSymbolicPow_three_le_four_of_det_ne_zero hN hdet) ?_
          (hwc_ge.trans ha_wc)
      rw [div_le_div_iff₀ hden_pos hNpos]
      norm_num
      nlinarith
    · -- Case 3: `s = N + 2`, where `α(I^{(3)}) ≤ 5` by dimension count and
      -- `widehat{α}_{N, N + 2}(K) ≥ (N + 2) / N` by the Cremona lower bound.
      have hs_eq : s = N + 2 := by omega
      subst hs_eq
      have hwc_ge : ((N : ℝ) + 2) / (N : ℝ) ≤ veryGeneralWaldschmidt K N (N + 2) :=
        cremona_veryGeneralWaldschmidt_ge (by omega : 1 ≤ N) le_rfl
      refine hwc.mono fun a ha_wc ↦ satisfiesDemaillyBound_three_of_initialDegree_le hN
        (initialDegree_minimalSymbolicPow_le_of_lt_choose (d := 5) a (by
          simpa [show N + 3 - 1 = N + 2 by omega] using add_two_mul_choose_lt_add_five hN))
        ?_ (hwc_ge.trans ha_wc)
      rw [div_le_div_iff₀ hden_pos hNpos]
      norm_num
      nlinarith

end DemaillyThree

end Projectivization

end
