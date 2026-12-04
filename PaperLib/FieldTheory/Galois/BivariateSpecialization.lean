module

/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import PaperLib.FieldTheory.Galois.BertiniNoether
public import PaperLib.NumberTheory.NumberField.RegularSpecialization

import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.RingTheory.Polynomial.GaussLemma

/-!
# Integral Bivariate Specialization Criterion for Regular Galois Models

This module provides the denominator-clearing and specialization algebra
needed for Cohen's quantitative Hilbert irreducibility theorem over `ℚ`:

1. **Denominator clearing & `modByMonic` toolbox over `(ℤ[X])[X]`**:
   lifts finite families of polynomials in `(RatFunc ℚ)[X]`, minimal polynomials of algebraic
   elements over `RatFunc ℚ`, Bézout separability identities, and polynomial representations in a
   primitive-element basis to `(ℤ[X])[X]`, together with divisibility-preservation lemmas under
   rational and modulo-`p` specializations.
2. **Trivial-group case (`PaperLib.hasGaloisSpecialization_of_subsingleton`)**:
   proves `HasGaloisSpecialization f G t₀` for every `t₀ : ℤ` when `Subsingleton G`.
3. **Primitive-element specialization criterion**:
   `PaperLib.exists_regularGaloisModel_primitiveData` takes an integral monic regular Galois
   model `f : (ℤ[X])[X]` for a nontrivial group `G` and constructs a primitive element `β` of
   `L₀ = (genericRatFunc f).SplittingField` over `RatFunc ℚ` with monic integral minimal
   polynomial `g : (ℤ[X])[X]` of degree `|Gal(L₀ / RatFunc ℚ)| ≥ 2`, polynomial representations
   `D₁ * σ β = (P σ)(β)`, an integral Bézout identity `A_g * g + B_g * g' = C Δ_g`, and a
   nonzero discriminant polynomial `D_bad : ℤ[X]` such that:
   - whenever `D_bad(t₀) ≠ 0` and `g(t₀, X)` is irreducible over `ℚ`, `f` has a `G`-Galois
     specialization at `t₀`; and
   - whenever `D_bad(t₀) ≠ 0` and `g(t₀, X)` is reducible over `ℚ`, some monic factor
     `u : ℤ[X]` splits over `AlgebraicClosure ℚ` as `∏ σ ∈ I, (X - C (P_σ(t₀, β₀) / D₁(t₀)))`
     for a proper nonempty `I ⊊ Gal(L₀ / RatFunc ℚ)`.

## Main definitions

* `PaperLib.intPolyToRatFunc`: canonical ring embedding `ℤ[X] →+* RatFunc ℚ`.

## Main results

* `PaperLib.exists_intPoly_div_eq_ratFunc`, `PaperLib.exists_common_denom_poly_fin`: lift
  `RatFunc ℚ` elements and finite `(RatFunc ℚ)[X]` families to `(ℤ[X])[X]` over `ℤ[X]`.
* `PaperLib.exists_monic_int_minpoly`, `PaperLib.exists_bezout_int`: monic integral minimal
  polynomials and integral Bézout identities from generic separability.
* `PaperLib.dvd_of_aeval_root_eq_zero`, `PaperLib.exists_poly_repr_of_mem_adjoin`: monic
  Euclidean divisibility and primitive-element polynomial representations over `(ℤ[X])[X]`.
* `PaperLib.separable_specRat_of_bezout`, `PaperLib.eval_specRat_zero_of_dvd`,
  `PaperLib.eval_modp_zero_of_dvd`, `PaperLib.exists_splitting_prod_eq_of_roots_nodup`:
  specialization separability, root-vanishing over `ℚ` and `ZMod p`, and distinct splittings.
* `PaperLib.hasGaloisSpecialization_of_subsingleton`: Galois specialization for `Subsingleton G`.
* `PaperLib.exists_regularGaloisModel_primitiveData`: primitive-element specialization criterion.

## References

* S. D. Cohen (1981), "The Distribution of Galois Groups and Hilbert's Irreducibility Theorem",
  *Proc. London Math. Soc.* (3) **43**, no. 2, 227–250 (DOI: `10.1112/plms/s3-43.2.227`);
* J.-P. Serre (1997), *Lectures on the Mordell–Weil Theorem*, 3rd ed., Vieweg, Ch. 9 & Ch. 13
  (DOI: `10.1007/978-3-663-10632-6`);
* M. D. Fried and M. Jarden (2008), *Field Arithmetic*, 3rd ed., Springer, Ch. 13
  (DOI: `10.1007/978-3-540-77270-5`).
-/

public section

open Finset Polynomial
open scoped BigOperators IntermediateField

namespace PaperLib

/-! ### 1. Denominator Clearing and `modByMonic` Toolbox over `(ℤ[X])[X]` -/

section DenominatorToolbox

/-- The canonical ring embedding `ℤ[X] →+* RatFunc ℚ`. -/
noncomputable def intPolyToRatFunc : ℤ[X] →+* RatFunc ℚ :=
  (algebraMap ℚ[X] (RatFunc ℚ)).comp (Polynomial.mapRingHom (algebraMap ℤ ℚ))

/-- Definitional unfolding of `PaperLib.intPolyToRatFunc`. -/
theorem intPolyToRatFunc_def :
    intPolyToRatFunc =
      (algebraMap ℚ[X] (RatFunc ℚ)).comp (Polynomial.mapRingHom (algebraMap ℤ ℚ)) := by
  rfl

/-- The canonical ring homomorphism `intPolyToRatFunc : ℤ[X] →+* RatFunc ℚ` is injective. -/
lemma intPolyToRatFunc_injective : Function.Injective intPolyToRatFunc :=
  (IsFractionRing.injective ℚ[X] (RatFunc ℚ)).comp
    (Polynomial.map_injective _
      (show Function.Injective (algebraMap ℤ ℚ) from Int.cast_injective))

/-- Mapping via `intPolyToRatFunc` coincides with `genericRatFunc`. -/
lemma map_intPolyToRatFunc_eq_genericRatFunc (p : (ℤ[X])[X]) :
    p.map intPolyToRatFunc = genericRatFunc p := by
  rw [genericRatFunc_def, intPolyToRatFunc_def]

/-- Coefficientwise mapping `(ℤ[X])[X] → (RatFunc ℚ)[X]` via `intPolyToRatFunc` is injective. -/
lemma map_intPolyToRatFunc_injective : Function.Injective (Polynomial.map intPolyToRatFunc) :=
  Polynomial.map_injective intPolyToRatFunc intPolyToRatFunc_injective

private lemma map_C_natCast_int_rat (m : ℕ) :
    (C (m : ℤ)).map (algebraMap ℤ ℚ) = C (m : ℚ) := by
  simp

private lemma exists_nat_mul_ratPoly_eq_map_intPoly (p : ℚ[X]) :
    ∃ (m : ℕ) (q : ℤ[X]), 0 < m ∧ q.map (algebraMap ℤ ℚ) = C (m : ℚ) * p := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ =>
      rcases ih₁ with ⟨m₁, q₁, hm₁, hq₁⟩
      rcases ih₂ with ⟨m₂, q₂, hm₂, hq₂⟩
      refine ⟨m₁ * m₂, C (m₂ : ℤ) * q₁ + C (m₁ : ℤ) * q₂,
        Nat.mul_pos hm₁ hm₂, ?_⟩
      rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul,
        map_C_natCast_int_rat, map_C_natCast_int_rat, hq₁, hq₂, Nat.cast_mul, Polynomial.C_mul]
      ring
  | monomial n a =>
      refine ⟨a.den, Polynomial.monomial n a.num, a.pos, ?_⟩
      rw [Polynomial.map_monomial, Polynomial.C_mul_monomial, eq_intCast]
      congr 1
      have hne : (a.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr a.pos.ne'
      field_simp [hne]
      exact (Rat.mul_den_eq_num a).symm.trans (mul_comm _ _)

/-- Every `r : RatFunc ℚ` equals `intPolyToRatFunc a / intPolyToRatFunc b` for `b ≠ 0`. -/
theorem exists_intPoly_div_eq_ratFunc (r : RatFunc ℚ) :
    ∃ (a b : ℤ[X]), b ≠ 0 ∧ r = intPolyToRatFunc a / intPolyToRatFunc b := by
  obtain ⟨m₁, p₁, hm₁, hp₁⟩ := exists_nat_mul_ratPoly_eq_map_intPoly r.num
  obtain ⟨m₂, p₂, hm₂, hp₂⟩ := exists_nat_mul_ratPoly_eq_map_intPoly r.denom
  have hm₁_ne : (m₁ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm₁.ne'
  have hm₂_ne : (m₂ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm₂.ne'
  have hden_ne : r.denom ≠ 0 := RatFunc.denom_ne_zero r
  refine ⟨C (m₂ : ℤ) * p₁, C (m₁ : ℤ) * p₂, ?_, ?_⟩
  · intro h0
    have hmap : (C (m₁ : ℤ) * p₂).map (algebraMap ℤ ℚ) = 0 := by
      rw [h0, Polynomial.map_zero]
    rw [Polynomial.map_mul, map_C_natCast_int_rat, hp₂] at hmap
    have h1 : C ((m₁ : ℚ) * (m₂ : ℚ)) * r.denom = 0 := by
      rw [Polynomial.C_mul]; linear_combination hmap
    rcases mul_eq_zero.mp h1 with hC | hden
    · exact mul_ne_zero hm₁_ne hm₂_ne (Polynomial.C_eq_zero.mp hC)
    · exact hden_ne hden
  · have h1 : (C (m₂ : ℤ) * p₁).map (algebraMap ℤ ℚ) =
        C ((m₁ : ℚ) * (m₂ : ℚ)) * r.num := by
      rw [Polynomial.map_mul, map_C_natCast_int_rat, hp₁, Polynomial.C_mul]; ring
    have h2 : (C (m₁ : ℤ) * p₂).map (algebraMap ℤ ℚ) =
        C ((m₁ : ℚ) * (m₂ : ℚ)) * r.denom := by
      rw [Polynomial.map_mul, map_C_natCast_int_rat, hp₂, Polynomial.C_mul]; ring
    have hcm_ne : (algebraMap ℚ[X] (RatFunc ℚ)) (C ((m₁ : ℚ) * (m₂ : ℚ))) ≠ 0 := by
      intro h0
      have h0' : C ((m₁ : ℚ) * (m₂ : ℚ)) = 0 :=
        IsFractionRing.injective ℚ[X] (RatFunc ℚ) (h0.trans (map_zero _).symm)
      exact mul_ne_zero hm₁_ne hm₂_ne (Polynomial.C_eq_zero.mp h0')
    have hnum_div :
        r = algebraMap ℚ[X] (RatFunc ℚ) r.num / algebraMap ℚ[X] (RatFunc ℚ) r.denom :=
      (RatFunc.num_div_denom r).symm
    change r = algebraMap ℚ[X] (RatFunc ℚ) ((C (m₂ : ℤ) * p₁).map (algebraMap ℤ ℚ)) /
      algebraMap ℚ[X] (RatFunc ℚ) ((C (m₁ : ℤ) * p₂).map (algebraMap ℤ ℚ))
    rw [h1, h2, map_mul (algebraMap ℚ[X] (RatFunc ℚ)), map_mul (algebraMap ℚ[X] (RatFunc ℚ)),
      mul_div_mul_left _ _ hcm_ne, ← hnum_div]

/-- Any finite family `q : ι → (RatFunc ℚ)[X]` admits a nonzero common denominator `D : ℤ[X]` and
lifts `P : ι → (ℤ[X])[X]` with `genericRatFunc (P i) = C (intPolyToRatFunc D) * q i`. -/
theorem exists_common_denom_poly_fin {ι : Type*} [Finite ι]
    (q : ι → (RatFunc ℚ)[X]) :
    ∃ (D : ℤ[X]) (P : ι → (ℤ[X])[X]),
      D ≠ 0 ∧ ∀ i : ι, genericRatFunc (P i) = C (intPolyToRatFunc D) * q i := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  let M : ℕ := Finset.univ.sup (fun i : ι ↦ (q i).natDegree + 1)
  choose a b hb_ne hcoeff using fun (i : ι) (k : ℕ) ↦
    exists_intPoly_div_eq_ratFunc ((q i).coeff k)
  let pairs : Finset (ι × ℕ) := Finset.univ ×ˢ Finset.range M
  let D : ℤ[X] := ∏ ik ∈ pairs, b ik.1 ik.2
  have hD_ne : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun ik _ ↦ hb_ne ik.1 ik.2
  let P : ι → (ℤ[X])[X] := fun i ↦
    ∑ k ∈ Finset.range M,
      C (a i k * ∏ ik ∈ pairs.erase (i, k), b ik.1 ik.2) * X ^ k
  refine ⟨D, P, hD_ne, fun i ↦ ?_⟩
  apply AddMonoidAlgebra.ext; apply Finsupp.ext; intro k
  rw [← map_intPolyToRatFunc_eq_genericRatFunc, Polynomial.coeff_map, Polynomial.coeff_C_mul]
  by_cases hk : k < M
  · have hmem : (i, k) ∈ pairs :=
      Finset.mem_product.mpr ⟨Finset.mem_univ i, Finset.mem_range.mpr hk⟩
    have hD_split : D = b i k * ∏ ik ∈ pairs.erase (i, k), b ik.1 ik.2 :=
      (Finset.mul_prod_erase pairs (fun ik : ι × ℕ ↦ b ik.1 ik.2) hmem).symm
    have hPk : (P i).coeff k = a i k * ∏ ik ∈ pairs.erase (i, k), b ik.1 ik.2 := by
      simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        mul_ite, mul_one, mul_zero]
      rw [Finset.sum_eq_single k]
      · simp
      · intro j _ hjk; simp [Ne.symm hjk]
      · intro hnot; exact absurd (Finset.mem_range.mpr hk) hnot
    have hb_ne' : intPolyToRatFunc (b i k) ≠ 0 :=
      fun h0 ↦ hb_ne i k (intPolyToRatFunc_injective (h0.trans intPolyToRatFunc.map_zero.symm))
    rw [hPk, hcoeff i k, hD_split, map_mul, map_mul]
    field_simp [hb_ne']
  · have hge : (q i).natDegree < k := by
      have h1 : (q i).natDegree + 1 ≤ M :=
        Finset.le_sup (f := fun j : ι ↦ (q j).natDegree + 1) (Finset.mem_univ i)
      omega
    have hqk : (q i).coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt hge
    have hPk : (P i).coeff k = 0 := by
      simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        mul_ite, mul_one, mul_zero]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hne : k ≠ j := by
        have := Finset.mem_range.mp hj
        omega
      simp [hne]
    rw [hPk, hqk, map_zero, mul_zero]

/-- Rescales an integral `α : L` by `D ≠ 0` so `genericRatFunc H` is the minimal polynomial
of `algebraMap (RatFunc ℚ) L (intPolyToRatFunc D) * α` with monic `H` of the same degree. -/
theorem exists_monic_int_minpoly {L : Type*} [Field L] [Algebra (RatFunc ℚ) L]
    {α : L} (hα : IsIntegral (RatFunc ℚ) α) :
    ∃ (D : ℤ[X]) (H : (ℤ[X])[X]),
      D ≠ 0 ∧ H.Monic ∧ H.natDegree = (minpoly (RatFunc ℚ) α).natDegree ∧
      genericRatFunc H =
        minpoly (RatFunc ℚ) (algebraMap (RatFunc ℚ) L (intPolyToRatFunc D) * α) := by
  classical
  let g₀ : (RatFunc ℚ)[X] := minpoly (RatFunc ℚ) α
  let n : ℕ := g₀.natDegree
  have hg₀_monic : g₀.Monic := minpoly.monic hα
  choose a b hb_ne hcoeff_eq using fun k : ℕ ↦
    exists_intPoly_div_eq_ratFunc (g₀.coeff k)
  let D : ℤ[X] := ∏ j ∈ Finset.range n, b j
  have hD_ne : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ ↦ hb_ne j
  let cInt (k : ℕ) : ℤ[X] :=
    D ^ (n - 1 - k) * a k * ∏ j ∈ (Finset.range n).erase k, b j
  let H : (ℤ[X])[X] := X ^ n + ∑ k ∈ Finset.range n, C (cInt k) * X ^ k
  have hsum_deg_lt :
      (∑ k ∈ Finset.range n, C (cInt k) * X ^ k).degree < (X ^ n : (ℤ[X])[X]).degree := by
    rw [Polynomial.degree_X_pow]
    refine (Polynomial.degree_sum_le _ _).trans_lt ?_
    refine (Finset.sup_lt_iff (WithBot.bot_lt_coe n)).mpr fun k hk ↦ ?_
    have hk_lt : k < n := Finset.mem_range.mp hk
    refine (Polynomial.degree_C_mul_X_pow_le k (cInt k)).trans_lt ?_
    exact WithBot.coe_lt_coe.mpr hk_lt
  have hH_monic : H.Monic := (Polynomial.monic_X_pow n).add_of_left hsum_deg_lt
  have hH_deg : H.natDegree = n := by
    have hdeg : H.degree = (X ^ n : (ℤ[X])[X]).degree :=
      Polynomial.degree_add_eq_left_of_degree_lt hsum_deg_lt
    rw [Polynomial.degree_X_pow] at hdeg
    exact Polynomial.natDegree_eq_of_degree_eq_some hdeg
  let dF : RatFunc ℚ := intPolyToRatFunc D
  have hdF_ne : dF ≠ 0 :=
    fun h0 ↦ hD_ne (intPolyToRatFunc_injective (h0.trans intPolyToRatFunc.map_zero.symm))
  have hcInt_map : ∀ k ∈ Finset.range n,
      intPolyToRatFunc (cInt k) = dF ^ (n - k) * g₀.coeff k := fun k hk ↦ by
    have hk_lt : k < n := Finset.mem_range.mp hk
    have hD_split : D = b k * ∏ j ∈ (Finset.range n).erase k, b j :=
      (Finset.mul_prod_erase (Finset.range n) b hk).symm
    have hbk_ne : intPolyToRatFunc (b k) ≠ 0 :=
      fun h0 ↦ hb_ne k (intPolyToRatFunc_injective (h0.trans intPolyToRatFunc.map_zero.symm))
    have hpow : n - k = (n - 1 - k) + 1 := by omega
    have hd_split : dF = intPolyToRatFunc (b k) *
        intPolyToRatFunc (∏ j ∈ (Finset.range n).erase k, b j) := by
      dsimp [dF]; rw [← map_mul, ← hD_split]
    calc intPolyToRatFunc (cInt k)
        = dF ^ (n - 1 - k) * intPolyToRatFunc (a k) *
            intPolyToRatFunc (∏ j ∈ (Finset.range n).erase k, b j) := by
          simp only [cInt, map_mul, map_pow]; rfl
      _ = dF ^ (n - 1 - k) *
            (intPolyToRatFunc (b k) *
              intPolyToRatFunc (∏ j ∈ (Finset.range n).erase k, b j)) *
            (intPolyToRatFunc (a k) / intPolyToRatFunc (b k)) := by
          field_simp [hbk_ne]
      _ = dF ^ (n - k) * g₀.coeff k := by
          rw [← hd_split, ← pow_succ, ← hpow, ← hcoeff_eq k]
  let dL : L := algebraMap (RatFunc ℚ) L dF
  have hdL_ne : dL ≠ 0 := (_root_.map_ne_zero _).mpr hdF_ne
  let β : L := dL * α
  have hH_gen : genericRatFunc H =
      X ^ n + ∑ k ∈ Finset.range n, C (dF ^ (n - k) * g₀.coeff k) * X ^ k := by
    rw [← map_intPolyToRatFunc_eq_genericRatFunc]
    simp only [H, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C]
    congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [hcInt_map k hk]
  have haeval_β : Polynomial.aeval β (genericRatFunc H) = 0 := by
    rw [hH_gen, map_add, map_pow, Polynomial.aeval_X, map_sum]
    have hterm : ∀ k ∈ Finset.range n,
        Polynomial.aeval β (C (dF ^ (n - k) * g₀.coeff k) * X ^ k) =
          dL ^ n * (algebraMap (RatFunc ℚ) L (g₀.coeff k) * α ^ k) := fun k hk ↦ by
      have hk_le : k ≤ n := (Finset.mem_range.mp hk).le
      rw [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X, map_mul, map_pow]
      have hpow_d : dL ^ (n - k) * dL ^ k = dL ^ n := by
        rw [← pow_add, Nat.sub_add_cancel hk_le]
      calc (dL ^ (n - k) * algebraMap (RatFunc ℚ) L (g₀.coeff k)) * (dL * α) ^ k
          = (dL ^ (n - k) * dL ^ k) * (algebraMap (RatFunc ℚ) L (g₀.coeff k) * α ^ k) := by
            rw [mul_pow]; ring
        _ = dL ^ n * (algebraMap (RatFunc ℚ) L (g₀.coeff k) * α ^ k) := by rw [hpow_d]
    have hsum_eq :
        ∑ k ∈ Finset.range n, Polynomial.aeval β (C (dF ^ (n - k) * g₀.coeff k) * X ^ k) =
          dL ^ n *
            ∑ k ∈ Finset.range n, algebraMap (RatFunc ℚ) L (g₀.coeff k) * α ^ k := by
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    have hg₀_aeval :
        α ^ n + ∑ k ∈ Finset.range n, algebraMap (RatFunc ℚ) L (g₀.coeff k) * α ^ k =
          Polynomial.aeval α g₀ := by
      conv_rhs => rw [g₀.as_sum_range' (n + 1) (Nat.lt_succ_self n), Finset.sum_range_succ,
        hg₀_monic.coeff_natDegree]
      simp [add_comm]
    rw [hsum_eq, show β ^ n = dL ^ n * α ^ n by simp [β, mul_pow], ← mul_add, hg₀_aeval,
      minpoly.aeval, mul_zero]
  have hβ_int : IsIntegral (RatFunc ℚ) β := isIntegral_algebraMap.mul hα
  have hadj_eq : (RatFunc ℚ)⟮β⟯ = (RatFunc ℚ)⟮α⟯ := by
    apply le_antisymm
    · refine IntermediateField.adjoin_simple_le_iff.mpr ?_
      exact mul_mem (IntermediateField.algebraMap_mem _ _)
        (IntermediateField.mem_adjoin_simple_self _ _)
    · refine IntermediateField.adjoin_simple_le_iff.mpr ?_
      have hα_eq : α = algebraMap (RatFunc ℚ) L dF⁻¹ * β := by
        simp only [β, dL, map_inv₀, inv_mul_cancel_left₀ hdL_ne]
      rw [hα_eq]
      exact mul_mem (IntermediateField.algebraMap_mem _ _)
        (IntermediateField.mem_adjoin_simple_self _ _)
  have hmin_deg : (minpoly (RatFunc ℚ) β).natDegree = n := by
    have h1 :
        Module.finrank (RatFunc ℚ) (RatFunc ℚ)⟮β⟯ = (minpoly (RatFunc ℚ) β).natDegree :=
      IntermediateField.adjoin.finrank hβ_int
    have h2 : Module.finrank (RatFunc ℚ) (RatFunc ℚ)⟮α⟯ = n :=
      IntermediateField.adjoin.finrank hα
    rw [hadj_eq] at h1
    exact h1.symm.trans h2
  have hdvd : minpoly (RatFunc ℚ) β ∣ genericRatFunc H :=
    minpoly.dvd (RatFunc ℚ) β haeval_β
  have heq : genericRatFunc H = minpoly (RatFunc ℚ) β :=
    Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hβ_int)
      (monic_genericRatFunc hH_monic) hdvd
      (by rw [natDegree_genericRatFunc_of_monic hH_monic, hH_deg, hmin_deg])
  exact ⟨D, H, hD_ne, hH_monic, hH_deg, heq⟩

/-- Generic separability of `H` gives `A * H + B * derivative H = C Δ` with `Δ ≠ 0`. -/
theorem exists_bezout_int {H : (ℤ[X])[X]} (hsep : (genericRatFunc H).Separable) :
    ∃ (A B : (ℤ[X])[X]) (Δ : ℤ[X]), Δ ≠ 0 ∧ A * H + B * derivative H = C Δ := by
  obtain ⟨a, b, hab⟩ := hsep
  obtain ⟨Δ, P, hΔ_ne, hP⟩ := exists_common_denom_poly_fin ![a, b]
  refine ⟨P 0, P 1, Δ, hΔ_ne, ?_⟩
  apply map_intPolyToRatFunc_injective
  rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C,
    map_intPolyToRatFunc_eq_genericRatFunc, map_intPolyToRatFunc_eq_genericRatFunc,
    map_intPolyToRatFunc_eq_genericRatFunc, map_intPolyToRatFunc_eq_genericRatFunc]
  have hder : (derivative H).map intPolyToRatFunc = derivative (genericRatFunc H) := by
    rw [← Polynomial.derivative_map, map_intPolyToRatFunc_eq_genericRatFunc]
  rw [← map_intPolyToRatFunc_eq_genericRatFunc (derivative H), hder, hP 0, hP 1]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  calc C (intPolyToRatFunc Δ) * a * genericRatFunc H +
        C (intPolyToRatFunc Δ) * b * derivative (genericRatFunc H)
      = C (intPolyToRatFunc Δ) *
          (a * genericRatFunc H + b * derivative (genericRatFunc H)) := by ring
    _ = C (intPolyToRatFunc Δ) := by rw [hab, mul_one]

/-- If `g : (ℤ[X])[X]` is monic with `genericRatFunc g = minpoly (RatFunc ℚ) β` and `β` is a
root of `genericRatFunc P`, then `g ∣ P` in `(ℤ[X])[X]`. -/
theorem dvd_of_aeval_root_eq_zero {L : Type*} [Field L] [Algebra (RatFunc ℚ) L]
    {g P : (ℤ[X])[X]} (hg : g.Monic) {β : L}
    (hmin : genericRatFunc g = minpoly (RatFunc ℚ) β)
    (hP : Polynomial.aeval β (genericRatFunc P) = 0) :
    g ∣ P := by
  let R : (ℤ[X])[X] := P %ₘ g
  have hdiv : R + g * (P /ₘ g) = P := Polynomial.modByMonic_add_div P g
  have hR_aeval : Polynomial.aeval β (genericRatFunc R) = 0 := by
    have h1 : genericRatFunc R + genericRatFunc g * genericRatFunc (P /ₘ g) =
        genericRatFunc P := by
      have := congrArg (Polynomial.map intPolyToRatFunc) hdiv
      simpa [map_intPolyToRatFunc_eq_genericRatFunc] using this
    have h2 := congrArg (Polynomial.aeval β) h1
    rw [map_add, map_mul, hmin, minpoly.aeval, zero_mul, add_zero, hP] at h2
    exact h2
  have hdvd : genericRatFunc g ∣ genericRatFunc R :=
    hmin ▸ minpoly.dvd (RatFunc ℚ) β hR_aeval
  have hR0 : R = 0 := by
    by_contra hne
    have hRgen_ne : genericRatFunc R ≠ 0 := fun h0 ↦
      hne (map_intPolyToRatFunc_injective (by
        rw [map_intPolyToRatFunc_eq_genericRatFunc, Polynomial.map_zero]; exact h0))
    have hdeg_le : (genericRatFunc g).natDegree ≤ (genericRatFunc R).natDegree :=
      Polynomial.natDegree_le_of_dvd hdvd hRgen_ne
    have hR_deg : (genericRatFunc R).natDegree ≤ R.natDegree := by
      rw [genericRatFunc_def]
      exact Polynomial.natDegree_map_le
    have hR_lt : R.natDegree < g.natDegree := by
      by_cases hg0 : g.natDegree = 0
      · have hg1 : g = 1 := Polynomial.eq_one_of_monic_natDegree_zero hg hg0
        exact absurd (by simp [R, hg1]) hne
      · have hg_ne1 : g ≠ 1 := fun h1 ↦ hg0 (by rw [h1, Polynomial.natDegree_one])
        exact Polynomial.natDegree_modByMonic_lt P hg hg_ne1
    rw [natDegree_genericRatFunc_of_monic hg] at hdeg_le
    omega
  exact ⟨P /ₘ g, by simpa [hR0] using hdiv.symm⟩

/-- When `β` is integral and `(RatFunc ℚ)⟮β⟯ = ⊤`, finite `v : ι → L` admit `D ≠ 0` and `P` with
`algebraMap _ L (intPolyToRatFunc D) * v i = Polynomial.aeval β (genericRatFunc (P i))`. -/
theorem exists_poly_repr_of_mem_adjoin {L : Type*} [Field L] [Algebra (RatFunc ℚ) L]
    {β : L} (hβ_int : IsIntegral (RatFunc ℚ) β) (hβ_top : (RatFunc ℚ)⟮β⟯ = ⊤)
    {ι : Type*} [Finite ι] (v : ι → L) :
    ∃ (D : ℤ[X]) (P : ι → (ℤ[X])[X]),
      D ≠ 0 ∧ ∀ i : ι, algebraMap (RatFunc ℚ) L (intPolyToRatFunc D) * v i =
        Polynomial.aeval β (genericRatFunc (P i)) := by
  classical
  have hex : ∀ i : ι, ∃ q : (RatFunc ℚ)[X], Polynomial.aeval β q = v i := fun i ↦ by
    have hmem : v i ∈ (RatFunc ℚ)⟮β⟯ := hβ_top ▸ IntermediateField.mem_top
    have hmem' : v i ∈ Algebra.adjoin (RatFunc ℚ) ({β} : Set L) := by
      rwa [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hβ_int.isAlgebraic]
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hmem'
    exact hmem'
  choose q hq using hex
  obtain ⟨D, P, hD_ne, hP⟩ := exists_common_denom_poly_fin q
  refine ⟨D, P, hD_ne, fun i ↦ ?_⟩
  rw [hP i, map_mul, Polynomial.aeval_C, hq i]

/-- `mapIntBivariate (AlgebraicClosure (ZMod p))` factors through `mapIntBivariate (ZMod p)`. -/
lemma mapIntBivariate_algClosure_zmod (p : ℕ) [Fact p.Prime] (H : (ℤ[X])[X]) :
    mapIntBivariate (AlgebraicClosure (ZMod p)) H =
      (mapIntBivariate (ZMod p) H).map
        (Polynomial.mapRingHom (algebraMap (ZMod p) (AlgebraicClosure (ZMod p)))) := by
  simp only [mapIntBivariate_def, Polynomial.map_map]
  congr 1
  apply Polynomial.ringHom_ext
  · intro n; simp
  · simp

/-- Specializing `mapIntBivariate (ZMod p) H` at `t₀` equals `specializeInt H t₀` mod `p`. -/
lemma mapIntBivariate_zmod_eval_eq (p : ℕ) [Fact p.Prime] (H : (ℤ[X])[X]) (t₀ : ℤ) :
    (mapIntBivariate (ZMod p) H).map (Polynomial.evalRingHom (t₀ : ZMod p)) =
      (specializeInt H t₀).map (Int.castRingHom (ZMod p)) := by
  simp only [mapIntBivariate_def, specializeInt_def, Polynomial.map_map]
  congr 1
  apply Polynomial.ringHom_ext
  · intro n; simp
  · simp

/-- If `¬ ((p : ℤ) ∣ D.leadingCoeff)`, then `D.map (Int.castRingHom (ZMod p)) ≠ 0`. -/
lemma map_intCast_ne_zero_of_not_dvd_leadingCoeff (p : ℕ) [Fact p.Prime]
    {D : ℤ[X]} (hp : ¬ ((p : ℤ) ∣ D.leadingCoeff)) :
    D.map (Int.castRingHom (ZMod p)) ≠ 0 := by
  intro h0
  have hc : (D.map (Int.castRingHom (ZMod p))).coeff D.natDegree = 0 := by rw [h0, coeff_zero]
  rw [Polynomial.coeff_map, Polynomial.coeff_natDegree] at hc
  exact hp ((ZMod.intCast_zmod_eq_zero_iff_dvd D.leadingCoeff p).mp hc)

/-- `A * H + B * derivative H = C Δ` and `Δ.eval t₀ ≠ 0` imply `(specRat H t₀).Separable`. -/
lemma separable_specRat_of_bezout {H A B : (ℤ[X])[X]} {Δ : ℤ[X]}
    (hbez : A * H + B * derivative H = C Δ) {t₀ : ℤ} (hΔ : Δ.eval t₀ ≠ 0) :
    (specRat H t₀).Separable := by
  have h1 := congrArg (fun P : (ℤ[X])[X] ↦ specRat P t₀) hbez
  have hadd : ∀ P Q : (ℤ[X])[X],
      specRat (P + Q) t₀ = specRat P t₀ + specRat Q t₀ := fun P Q ↦ by
    simp [specRat_def, specializeInt_def]
  have hmul : ∀ P Q : (ℤ[X])[X],
      specRat (P * Q) t₀ = specRat P t₀ * specRat Q t₀ := fun P Q ↦ by
    simp [specRat_def, specializeInt_def]
  have hder : specRat (derivative H) t₀ = derivative (specRat H t₀) := by
    simp [specRat_def, specializeInt_def, Polynomial.derivative_map]
  have hC : specRat (C Δ) t₀ = C ((Δ.eval t₀ : ℤ) : ℚ) := by
    simp [specRat_def, specializeInt_def]
  rw [hadd, hmul, hmul, hder, hC] at h1
  have hΔQ : ((Δ.eval t₀ : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hΔ
  refine ⟨C (((Δ.eval t₀ : ℤ) : ℚ))⁻¹ * specRat A t₀,
    C (((Δ.eval t₀ : ℤ) : ℚ))⁻¹ * specRat B t₀, ?_⟩
  calc C (((Δ.eval t₀ : ℤ) : ℚ))⁻¹ * specRat A t₀ * specRat H t₀ +
        C (((Δ.eval t₀ : ℤ) : ℚ))⁻¹ * specRat B t₀ * derivative (specRat H t₀)
      = C (((Δ.eval t₀ : ℤ) : ℚ))⁻¹ *
          (specRat A t₀ * specRat H t₀ +
            specRat B t₀ * derivative (specRat H t₀)) := by ring
    _ = C (((Δ.eval t₀ : ℤ) : ℚ))⁻¹ * C ((Δ.eval t₀ : ℤ) : ℚ) := by rw [h1]
    _ = 1 := by rw [← map_mul, inv_mul_cancel₀ hΔQ, map_one]

/-- Divisibility `g ∣ P` preserves root vanishing under `specRat · t₀` at any `t₀ : ℤ`. -/
lemma eval_specRat_zero_of_dvd {g P : (ℤ[X])[X]} (hdvd : g ∣ P)
    {t₀ : ℤ} {E : Type*} [Field E] [Algebra ℚ E] {β₀ : E}
    (hβ : Polynomial.aeval β₀ (specRat g t₀) = 0) :
    Polynomial.aeval β₀ (specRat P t₀) = 0 := by
  rcases hdvd with ⟨Q, rfl⟩
  have hmul : specRat (g * Q) t₀ = specRat g t₀ * specRat Q t₀ := by
    simp [specRat_def, specializeInt_def]
  rw [hmul, map_mul, hβ, zero_mul]

/-- If `g ∣ P` and `g mod p` is irreducible over `RatFunc (ZMod p)`, then the canonical
root of `g mod p` in `AdjoinRoot` is also a root of `P mod p`. -/
lemma eval_modp_zero_of_dvd (p : ℕ) [Fact p.Prime] {g P : (ℤ[X])[X]} (hdvd : g ∣ P)
    (hirr : Irreducible (bivariateToRatFunc (mapIntBivariate (ZMod p) g))) :
    let _ : Fact (Irreducible (bivariateToRatFunc (mapIntBivariate (ZMod p) g))) := ⟨hirr⟩
    Polynomial.aeval (AdjoinRoot.root (bivariateToRatFunc (mapIntBivariate (ZMod p) g)))
      (bivariateToRatFunc (mapIntBivariate (ZMod p) P)) = 0 := by
  let _ : Fact (Irreducible (bivariateToRatFunc (mapIntBivariate (ZMod p) g))) := ⟨hirr⟩
  rcases hdvd with ⟨Q, rfl⟩
  have hmul : bivariateToRatFunc (mapIntBivariate (ZMod p) (g * Q)) =
      bivariateToRatFunc (mapIntBivariate (ZMod p) g) *
        bivariateToRatFunc (mapIntBivariate (ZMod p) Q) := by
    simp [bivariateToRatFunc_def, mapIntBivariate_def]
  dsimp only
  rw [hmul, map_mul, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self, zero_mul]

/-- A monic separable polynomial `p : K[X]` splitting over `L` factors as
`∏ j : Fin p.natDegree, (X - C (r j))` for an injective family `r : Fin p.natDegree → L`. -/
lemma exists_splitting_prod_eq_of_roots_nodup {K L : Type*} [Field K] [Field L]
    [Algebra K L] {p : K[X]} (hp_monic : p.Monic) (hp_sep : p.Separable)
    (hp_splits : (p.map (algebraMap K L)).Splits) :
    ∃ r : Fin p.natDegree → L, Function.Injective r ∧
      p.map (algebraMap K L) = ∏ j : Fin p.natDegree, (X - C (r j)) := by
  classical
  let pL : L[X] := p.map (algebraMap K L)
  have hpL_monic : pL.Monic := hp_monic.map _
  have hpL_sep : pL.Separable := hp_sep.map
  have hpL_nodup : pL.roots.Nodup := Polynomial.nodup_roots hpL_sep
  have hpL_card : pL.roots.card = p.natDegree := by
    rw [hp_splits.natDegree_eq_card_roots.symm, hp_monic.natDegree_map]
  let e : Fin p.natDegree ≃ {x : L // x ∈ pL.roots.toFinset} :=
    (Fintype.equivFinOfCardEq (by
      rw [Fintype.card_coe, Multiset.toFinset_card_of_nodup hpL_nodup, hpL_card])).symm
  refine ⟨fun j ↦ (e j).1, fun i j hij ↦ e.injective (Subtype.ext hij), ?_⟩
  rw [hp_splits.eq_prod_roots_of_monic hpL_monic]
  have h1 : (pL.roots.map fun α ↦ X - C α).prod = ∏ α ∈ pL.roots.toFinset, (X - C α) := by
    have hval : pL.roots.toFinset.val = pL.roots := by
      rw [Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hpL_nodup]
    rw [Finset.prod_eq_multiset_prod, hval]
  rw [h1, ← Finset.prod_coe_sort pL.roots.toFinset]
  exact (Fintype.prod_equiv e (fun j ↦ X - C (e j).1) (fun x ↦ X - C x.1) fun _ ↦ rfl).symm

private lemma injective_of_nodup_map_univ {α β : Type*} [Fintype α] {f : α → β}
    (h : (Finset.univ.val.map f).Nodup) : Function.Injective f := by
  intro a₁ a₂ heq
  have hinj := (Multiset.nodup_map_iff_inj_on Finset.univ.nodup).mp h
  exact hinj a₁ (Finset.mem_univ a₁) a₂ (Finset.mem_univ a₂) heq

private lemma aeval_mem_adjoin_simple {K L : Type*} [Field K] [Field L] [Algebra K L]
    (x : L) (p : K[X]) : Polynomial.aeval x p ∈ K⟮x⟯ := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | monomial n a =>
      rw [Polynomial.aeval_monomial]
      exact mul_mem (IntermediateField.algebraMap_mem _ _)
        (pow_mem (IntermediateField.mem_adjoin_simple_self _ _) _)

private lemma multiset_eq_of_nodup_iff {α : Type*} {s t : Multiset α}
    (hs : s.Nodup) (ht : t.Nodup) (hiff : ∀ x, x ∈ s ↔ x ∈ t) : s = t := by
  classical
  refine Multiset.ext.mpr fun x ↦ ?_
  by_cases hx : x ∈ s
  · rw [Multiset.count_eq_one_of_mem hs hx,
      Multiset.count_eq_one_of_mem ht ((hiff x).mp hx)]
  · rw [Multiset.count_eq_zero_of_notMem hx,
      Multiset.count_eq_zero_of_notMem (fun h ↦ hx ((hiff x).mpr h))]

end DenominatorToolbox

/-! ### 2. Trivial-Group Case and Primitive-Element Specialization Criterion -/

section SpecializationCriterion

/-- When the Galois group `G` is a subsingleton, generic irreducibility forces `f.natDegree = 1`,
so every integer specialization `t₀ : ℤ` yields a `G`-Galois specialization. -/
theorem hasGaloisSpecialization_of_subsingleton.{u} {f : (ℤ[X])[X]} {G : Type u} [Group G]
    [Subsingleton G] (hf : IsRegularGaloisModel f G) (t₀ : ℤ) :
    HasGaloisSpecialization f G t₀ := by
  classical
  rcases hf with ⟨hf_monic, hf_irr, _, ⟨eG⟩⟩
  let L₀ := (genericRatFunc f).SplittingField
  have hsep : (genericRatFunc f).Separable := hf_irr.separable
  have _ : FiniteDimensional (RatFunc ℚ) L₀ :=
    Polynomial.IsSplittingField.finiteDimensional L₀ (genericRatFunc f)
  have _ : IsGalois (RatFunc ℚ) L₀ := IsGalois.of_separable_splitting_field hsep
  have hcard1 : Nat.card (L₀ ≃ₐ[RatFunc ℚ] L₀) = 1 := by
    have _ : Subsingleton (L₀ ≃ₐ[RatFunc ℚ] L₀) := eG.toEquiv.subsingleton
    exact Nat.card_unique
  have hdim1 : Module.finrank (RatFunc ℚ) L₀ = 1 := by
    rw [← IsGalois.card_aut_eq_finrank (RatFunc ℚ) L₀, hcard1]
  have hf_deg1 : f.natDegree = 1 := by
    have hsplit : ((genericRatFunc f).map (algebraMap (RatFunc ℚ) L₀)).Splits :=
      Polynomial.IsSplittingField.splits L₀ (genericRatFunc f)
    have hdeg_pos : 0 < (genericRatFunc f).natDegree := hf_irr.natDegree_pos
    obtain ⟨r, hr⟩ := hsplit.exists_eval_eq_zero (by
      rw [Polynomial.degree_map, Polynomial.degree_eq_natDegree hf_irr.ne_zero]
      exact_mod_cast hdeg_pos.ne')
    have hr_aeval : Polynomial.aeval r (genericRatFunc f) = 0 := by
      simpa [Polynomial.aeval_def, Polynomial.eval_map] using hr
    have hmin : minpoly (RatFunc ℚ) r = genericRatFunc f :=
      (minpoly.eq_of_irreducible_of_monic hf_irr hr_aeval (monic_genericRatFunc hf_monic)).symm
    have hdeg_min : (genericRatFunc f).natDegree = (minpoly (RatFunc ℚ) r).natDegree :=
      congrArg Polynomial.natDegree hmin.symm
    have hle : (genericRatFunc f).natDegree ≤ Module.finrank (RatFunc ℚ) L₀ := by
      rw [hdeg_min, ← IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral r)]
      exact Submodule.finrank_le (RatFunc ℚ)⟮r⟯.toSubmodule
    rw [natDegree_genericRatFunc_of_monic hf_monic] at hle hdeg_pos
    omega
  have hdeg_t : (specRat f t₀).natDegree = 1 :=
    (natDegree_specRat_of_monic hf_monic t₀).trans hf_deg1
  have hlin : specRat f t₀ = X + C ((specRat f t₀).coeff 0) := by
    have h1 := Polynomial.eq_X_add_C_of_degree_le_one
      (Polynomial.degree_le_of_natDegree_le hdeg_t.le)
    rw [show (specRat f t₀).coeff 1 = 1 by
      rw [← hdeg_t]; exact (monic_specRat hf_monic t₀).leadingCoeff, C_1, one_mul] at h1
    exact h1
  have hsep_t : (specRat f t₀).Separable := by
    rw [hlin]; exact Polynomial.separable_X_add_C _
  have hroot_sub : (specRat f t₀).rootSet (AlgebraicClosure ℚ) ⊆
      {algebraMap ℚ (AlgebraicClosure ℚ) (-((specRat f t₀).coeff 0))} := by
    intro z hz
    have h0 : Polynomial.aeval z (specRat f t₀) = 0 :=
      (Polynomial.mem_rootSet_of_ne (monic_specRat hf_monic t₀).ne_zero).mp hz
    rw [hlin, map_add, Polynomial.aeval_X, Polynomial.aeval_C] at h0
    simp only [Set.mem_singleton_iff, map_neg]
    exact eq_neg_of_add_eq_zero_left h0
  have hbot : specSplittingField f t₀ = ⊥ := by
    rw [eq_bot_iff, specSplittingField_def, IntermediateField.adjoin_le_iff]
    intro z hz
    rw [hroot_sub hz]
    exact IntermediateField.algebraMap_mem _ _
  have hsub_aut :
      Subsingleton (specSplittingField f t₀ ≃ₐ[ℚ] specSplittingField f t₀) := by
    refine ⟨fun σ₁ σ₂ ↦ AlgEquiv.ext fun x ↦ ?_⟩
    have hx :
        (x : AlgebraicClosure ℚ) ∈ (⊥ : IntermediateField ℚ (AlgebraicClosure ℚ)) := by
      rw [← hbot]; exact x.2
    obtain ⟨q, hq⟩ := IntermediateField.mem_bot.mp hx
    have hxq : x = algebraMap ℚ (specSplittingField f t₀) q := Subtype.ext hq.symm
    rw [hxq, AlgEquiv.commutes, AlgEquiv.commutes]
  exact ⟨hsep_t, ⟨{
    toFun := fun _ ↦ 1
    invFun := fun _ ↦ 1
    left_inv := fun _ ↦ Subsingleton.elim _ _
    right_inv := fun _ ↦ Subsingleton.elim _ _
    map_mul' := fun _ _ ↦ by simp }⟩⟩

/-- Given an integral monic regular Galois model `f` for a nontrivial group `G`, constructs a
primitive element `β` of `L₀ = (genericRatFunc f).SplittingField` over `RatFunc ℚ` with monic
integral minimal polynomial `g`, polynomial conjugate representations `D₁ * σ β = P_σ(β)`,
integral Bézout identity `A_g * g + B_g * g' = C Δ_g`, nonzero bad discriminant `D_bad`, and both
the irreducibility-to-Galois specialization criterion and the reducibility-to-proper-subset root
factorization criterion. -/
theorem exists_regularGaloisModel_primitiveData.{u} {f : (ℤ[X])[X]}
    {G : Type u} [Group G] [Nontrivial G] (hf : IsRegularGaloisModel f G) :
    let K₀ := RatFunc ℚ
    let L₀ := (genericRatFunc f).SplittingField
    let Gal₀ := L₀ ≃ₐ[K₀] L₀
    ∃ (β : L₀) (g A_g B_g : (ℤ[X])[X]) (Δ_g D₁ D_bad : ℤ[X])
      (P : Gal₀ → (ℤ[X])[X]),
      IsIntegral K₀ β ∧
      K₀⟮β⟯ = ⊤ ∧
      g.Monic ∧
      genericRatFunc g = minpoly K₀ β ∧
      (genericRatFunc g).map (algebraMap K₀ L₀) = ∏ σ : Gal₀, (X - C (σ β)) ∧
      Irreducible (mapIntBivariate (AlgebraicClosure ℚ) g) ∧
      2 ≤ g.natDegree ∧
      g.natDegree = Nat.card Gal₀ ∧
      Δ_g ≠ 0 ∧
      A_g * g + B_g * derivative g = C Δ_g ∧
      D₁ ≠ 0 ∧
      D_bad ≠ 0 ∧
      (∀ t₀ : ℤ, D_bad.eval t₀ ≠ 0 → D₁.eval t₀ ≠ 0 ∧ Δ_g.eval t₀ ≠ 0) ∧
      (∀ σ : Gal₀, algebraMap K₀ L₀ (intPolyToRatFunc D₁) * σ β =
        Polynomial.aeval β (genericRatFunc (P σ))) ∧
      (∀ k : ℕ, g ∣ (C (D₁ ^ g.natDegree * g.coeff k) -
        (∏ σ : Gal₀, (C (C D₁) * X - C (P σ))).coeff k)) ∧
      (∀ t₀ : ℤ, D_bad.eval t₀ ≠ 0 → Irreducible (specRat g t₀) →
        HasGaloisSpecialization f G t₀) ∧
      (∀ t₀ : ℤ, D_bad.eval t₀ ≠ 0 → ¬ Irreducible (specRat g t₀) →
        ∃ (β₀ : AlgebraicClosure ℚ) (I : Finset Gal₀) (u : ℤ[X]),
          Polynomial.aeval β₀ (specRat g t₀) = 0 ∧
          I.Nonempty ∧
          I ≠ Finset.univ ∧
          u.map (algebraMap ℤ (AlgebraicClosure ℚ)) =
            ∏ σ ∈ I, (X - C (Polynomial.aeval β₀ (specRat (P σ) t₀) /
              algebraMap ℚ (AlgebraicClosure ℚ) ((D₁.eval t₀ : ℤ) : ℚ)))) := by
  classical
  rcases hf with ⟨hf_monic, hf_irr, hreg_L₀, ⟨eG⟩⟩
  let K₀ := RatFunc ℚ
  let L₀ := (genericRatFunc f).SplittingField
  have hf_sep : (genericRatFunc f).Separable := hf_irr.separable
  have _ : FiniteDimensional K₀ L₀ :=
    Polynomial.IsSplittingField.finiteDimensional L₀ (genericRatFunc f)
  have _ : IsGalois K₀ L₀ := IsGalois.of_separable_splitting_field hf_sep
  let Gal₀ := L₀ ≃ₐ[K₀] L₀
  have hcard_Gal_ge2 : 2 ≤ Fintype.card Gal₀ := by
    obtain ⟨g₁, g₂, hne⟩ := exists_pair_ne G
    have hnt_gal : Nontrivial Gal₀ :=
      ⟨⟨eG.symm g₁, eG.symm g₂, fun h ↦ hne (eG.symm.injective h)⟩⟩
    exact @Fintype.one_lt_card Gal₀ _ hnt_gal
  have hfinrank_L₀ : Module.finrank K₀ L₀ = Fintype.card Gal₀ := by
    rw [← Nat.card_eq_fintype_card]
    exact (IsGalois.card_aut_eq_finrank K₀ L₀).symm
  -- Step 1: Primitive element β of L₀/K₀ with monic integral minimal polynomial g
  obtain ⟨α₀, hα₀_top⟩ := Field.exists_primitive_element K₀ L₀
  obtain ⟨D_prim, g, hD_prim_ne, hg_monic, hg_deg_eq, hg_min⟩ :=
    exists_monic_int_minpoly (Algebra.IsIntegral.isIntegral (R := K₀) α₀)
  let β : L₀ := algebraMap K₀ L₀ (intPolyToRatFunc D_prim) * α₀
  have hβ_int : IsIntegral K₀ β := Algebra.IsIntegral.isIntegral β
  have hβ_top : K₀⟮β⟯ = ⊤ := by
    have hd_ne : algebraMap K₀ L₀ (intPolyToRatFunc D_prim) ≠ 0 := by
      intro h0
      have h1 : intPolyToRatFunc D_prim = 0 :=
        FaithfulSMul.algebraMap_injective K₀ L₀ (h0.trans (map_zero _).symm)
      exact hD_prim_ne (intPolyToRatFunc_injective (h1.trans intPolyToRatFunc.map_zero.symm))
    rw [eq_top_iff, ← hα₀_top]
    refine IntermediateField.adjoin_simple_le_iff.mpr ?_
    have hα_eq : α₀ = algebraMap K₀ L₀ (intPolyToRatFunc D_prim)⁻¹ * β := by
      simp only [β, map_inv₀, inv_mul_cancel_left₀ hd_ne]
    rw [hα_eq]
    exact mul_mem (IntermediateField.algebraMap_mem _ _)
      (IntermediateField.mem_adjoin_simple_self _ _)
  have hg_irr : Irreducible (genericRatFunc g) := hg_min ▸ minpoly.irreducible hβ_int
  have hg_sep : (genericRatFunc g).Separable := hg_irr.separable
  let N : ℕ := g.natDegree
  have hN_eq_card : N = Fintype.card Gal₀ := by
    have h1 : Module.finrank K₀ K₀⟮β⟯ = (genericRatFunc g).natDegree := by
      rw [hg_min]; exact IntermediateField.adjoin.finrank hβ_int
    rw [hβ_top, LinearEquiv.finrank_eq IntermediateField.topEquiv.toLinearEquiv,
      hfinrank_L₀, natDegree_genericRatFunc_of_monic hg_monic] at h1
    exact h1.symm
  have hN_ge2 : 2 ≤ N := hN_eq_card.symm ▸ hcard_Gal_ge2
  -- Absolute irreducibility of g from geometric regularity of L₀
  have hg_abs_irr : Irreducible (mapIntBivariate (AlgebraicClosure ℚ) g) := by
    have hg_eq_biv : bivariateToRatFunc (mapIntBivariate ℚ g) = genericRatFunc g := by
      rw [bivariateToRatFunc_mapIntBivariate_rat, genericRatFunc_def]
    have _ : Fact (Irreducible (bivariateToRatFunc (mapIntBivariate ℚ g))) :=
      ⟨hg_eq_biv.symm ▸ hg_irr⟩
    have hβ_eval2 : Polynomial.eval₂ (algebraMap K₀ L₀) β
        (bivariateToRatFunc (mapIntBivariate ℚ g)) = 0 := by
      rw [hg_eq_biv, ← Polynomial.aeval_def, hg_min, minpoly.aeval]
    let eGL_ring : AdjoinRoot (bivariateToRatFunc (mapIntBivariate ℚ g)) →+* L₀ :=
      AdjoinRoot.lift (algebraMap K₀ L₀) β hβ_eval2
    let eGL : AdjoinRoot (bivariateToRatFunc (mapIntBivariate ℚ g)) →ₐ[ℚ] L₀ :=
      { eGL_ring with
        commutes' := fun q ↦ by
          change AdjoinRoot.lift (algebraMap K₀ L₀) β hβ_eval2
            (AdjoinRoot.of _ (algebraMap ℚ K₀ q)) = algebraMap ℚ L₀ q
          rw [AdjoinRoot.lift_of, ← IsScalarTower.algebraMap_apply] }
    have hreg_g : Algebra.IsRegularExtension ℚ
        (AdjoinRoot (bivariateToRatFunc (mapIntBivariate ℚ g))) :=
      Algebra.IsRegularExtension.of_algHom eGL
    exact isAbsolutelyIrreducible_monic_of_isRegularExtension hg_monic hreg_g
  -- Step 2: Explicit polynomial representations of Galois conjugates σ β and roots r' j of f
  obtain ⟨r, _, hf_prod⟩ := exists_splitting_prod_eq_of_roots_nodup
    (monic_genericRatFunc hf_monic) hf_sep
    (Polynomial.IsSplittingField.splits L₀ (genericRatFunc f))
  have hfr_deg : (genericRatFunc f).natDegree = f.natDegree :=
    natDegree_genericRatFunc_of_monic hf_monic
  let r' : Fin f.natDegree → L₀ := fun j ↦ r (finCongr hfr_deg.symm j)
  have hf_prod' : (genericRatFunc f).map (algebraMap K₀ L₀) =
      ∏ j : Fin f.natDegree, (X - C (r' j)) := by
    rw [hf_prod]
    exact (Fintype.prod_equiv (finCongr hfr_deg.symm) _ _ fun _ ↦ rfl).symm
  have hg_prod : (genericRatFunc g).map (algebraMap K₀ L₀) =
      ∏ σ : Gal₀, (X - C (σ β)) := by
    have hσ_inj : Function.Injective (fun σ : Gal₀ ↦ σ β) := fun σ₁ σ₂ h ↦ by
      have heq : σ₁.toAlgHom = σ₂.toAlgHom := by
        have hsub : Algebra.adjoin K₀ ({β} : Set L₀) = ⊤ := by
          rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hβ_int.isAlgebraic,
            hβ_top]
          rfl
        exact AlgHom.ext_of_adjoin_eq_top hsub fun x hx ↦ by
          rw [Set.mem_singleton_iff.mp hx]; exact h
      exact AlgEquiv.ext fun x ↦ AlgHom.congr_fun heq x
    have hdvd_each : ∀ σ : Gal₀,
        (X - C (σ β)) ∣ (genericRatFunc g).map (algebraMap K₀ L₀) := fun σ ↦ by
      rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot, Polynomial.eval_map,
        ← Polynomial.aeval_def]
      calc Polynomial.aeval (σ β) (genericRatFunc g)
          = σ (Polynomial.aeval β (genericRatFunc g)) :=
            Polynomial.aeval_algHom_apply σ.toAlgHom β (genericRatFunc g)
        _ = σ 0 := by rw [hg_min, minpoly.aeval]
        _ = 0 := map_zero σ
    have hdvd_prod :
        (∏ σ : Gal₀, (X - C (σ β))) ∣ (genericRatFunc g).map (algebraMap K₀ L₀) := by
      refine Finset.prod_dvd_of_coprime (fun σ₁ _ σ₂ _ hne ↦ ?_) (fun σ _ ↦ hdvd_each σ)
      exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub
        (sub_ne_zero.mpr (hσ_inj.ne hne)).isUnit
    have hprod_monic : (∏ σ : Gal₀, (X - C (σ β))).Monic :=
      Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _
    have hprod_deg : (∏ σ : Gal₀, (X - C (σ β))).natDegree =
        ((genericRatFunc g).map (algebraMap K₀ L₀)).natDegree := by
      rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _]
      simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, Finset.card_univ, smul_eq_mul,
        mul_one]
      rw [(monic_genericRatFunc hg_monic).natDegree_map, natDegree_genericRatFunc_of_monic hg_monic]
      exact hN_eq_card.symm
    exact Polynomial.eq_of_monic_of_dvd_of_natDegree_le hprod_monic
      ((monic_genericRatFunc hg_monic).map _) hdvd_prod hprod_deg.ge
  -- Represent all σ β and r' j over K₀[β] with a single denominator D₁
  let family : Gal₀ ⊕ Fin f.natDegree → L₀ := Sum.elim (fun σ ↦ σ β) r'
  obtain ⟨D₁, PR, hD₁_ne, hPR⟩ := exists_poly_repr_of_mem_adjoin hβ_int hβ_top family
  let P : Gal₀ → (ℤ[X])[X] := fun σ ↦ PR (Sum.inl σ)
  let R : Fin f.natDegree → (ℤ[X])[X] := fun j ↦ PR (Sum.inr j)
  have hP_eq : ∀ σ : Gal₀,
      algebraMap K₀ L₀ (intPolyToRatFunc D₁) * σ β =
        Polynomial.aeval β (genericRatFunc (P σ)) :=
    fun σ ↦ hPR (Sum.inl σ)
  have hR_eq : ∀ j : Fin f.natDegree,
      algebraMap K₀ L₀ (intPolyToRatFunc D₁) * r' j =
        Polynomial.aeval β (genericRatFunc (R j)) :=
    fun j ↦ hPR (Sum.inr j)
  -- Express β as a multivariate polynomial in r' over K₀, cleared by D₂
  have hβ_in_r :
      ∃ Q₀ : MvPolynomial (Fin f.natDegree) K₀, MvPolynomial.aeval r' Q₀ = β := by
    have hrange : Set.range r' = (genericRatFunc f).rootSet L₀ := by
      ext z
      rw [Polynomial.mem_rootSet_of_ne hf_irr.ne_zero, Polynomial.aeval_def,
        ← Polynomial.eval_map, hf_prod', Polynomial.eval_prod, Finset.prod_eq_zero_iff]
      simp only [Set.mem_range, Finset.mem_univ, true_and, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero]
      exact exists_congr fun _ ↦ eq_comm
    have htop_r : Algebra.adjoin K₀ (Set.range r') = ⊤ := by
      rw [hrange]
      exact Polynomial.IsSplittingField.adjoin_rootSet L₀ (genericRatFunc f)
    have hmem : β ∈ (MvPolynomial.aeval (R := K₀) r').range := by
      rw [← Algebra.adjoin_range_eq_range_aeval, htop_r]
      trivial
    exact hmem
  obtain ⟨Q₀, hQ₀⟩ := hβ_in_r
  choose qa qb hqb_ne hq_eq using fun m : Fin f.natDegree →₀ ℕ ↦
    exists_intPoly_div_eq_ratFunc (Q₀.coeff m)
  let D₂ : ℤ[X] := ∏ m ∈ Q₀.support, qb m
  have hD₂_ne : D₂ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun m _ ↦ hqb_ne m
  let qInt (m : Fin f.natDegree →₀ ℕ) : ℤ[X] :=
    if m ∈ Q₀.support then qa m * ∏ m' ∈ Q₀.support.erase m, qb m' else 0
  have hqInt_map : ∀ m ∈ Q₀.support,
      intPolyToRatFunc (qInt m) = intPolyToRatFunc D₂ * Q₀.coeff m := fun m hm ↦ by
    have hD₂_split : D₂ = qb m * ∏ m' ∈ Q₀.support.erase m, qb m' :=
      (Finset.mul_prod_erase Q₀.support qb hm).symm
    have hqb_ne' : intPolyToRatFunc (qb m) ≠ 0 :=
      fun h0 ↦ hqb_ne m (intPolyToRatFunc_injective (h0.trans intPolyToRatFunc.map_zero.symm))
    simp only [qInt, hm, ↓reduceIte, map_mul, hD₂_split, hq_eq m]
    field_simp [hqb_ne']
  let E_Q : ℕ := Q₀.support.sup fun m ↦ m.sum fun _ k ↦ k
  let Q_Z : (ℤ[X])[X] :=
    ∑ m ∈ Q₀.support,
      C (qInt m * D₁ ^ (E_Q - m.sum fun _ k ↦ k)) * ∏ j : Fin f.natDegree, (R j) ^ (m j)
  have hdvd_QZ : g ∣ (Q_Z - C (D₁ ^ E_Q * D₂) * X) := by
    refine dvd_of_aeval_root_eq_zero hg_monic hg_min ?_
    rw [map_sub genericRatFunc, map_sub, sub_eq_zero]
    have hLHS : Polynomial.aeval β (genericRatFunc Q_Z) =
        algebraMap K₀ L₀ (intPolyToRatFunc D₁) ^ E_Q *
          (algebraMap K₀ L₀ (intPolyToRatFunc D₂) * β) := by
      have hQ₀_sum : β = ∑ m ∈ Q₀.support,
          algebraMap K₀ L₀ (Q₀.coeff m) * ∏ j : Fin f.natDegree, (r' j) ^ (m j) := by
        rw [← hQ₀, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
      rw [← map_intPolyToRatFunc_eq_genericRatFunc Q_Z]
      simp only [Q_Z, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C,
        Polynomial.map_prod, Polynomial.map_pow, map_sum, map_mul, Polynomial.aeval_C,
        map_prod, map_pow]
      conv_rhs => rw [hQ₀_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hprod_R : ∏ j : Fin f.natDegree,
          (Polynomial.aeval β ((R j).map intPolyToRatFunc)) ^ (m j) =
          algebraMap K₀ L₀ (intPolyToRatFunc D₁) ^ (m.sum fun _ k ↦ k) *
            ∏ j : Fin f.natDegree, (r' j) ^ (m j) := by
        have h1 : ∀ j : Fin f.natDegree,
            (Polynomial.aeval β ((R j).map intPolyToRatFunc)) ^ (m j) =
              algebraMap K₀ L₀ (intPolyToRatFunc D₁) ^ (m j) * (r' j) ^ (m j) := fun j ↦ by
          rw [map_intPolyToRatFunc_eq_genericRatFunc, ← hR_eq j, mul_pow]
        simp_rw [h1, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
        congr 2
        rw [Finsupp.sum_fintype _ _ fun _ ↦ rfl]
      rw [hprod_R, hqInt_map m hm, map_mul]
      have hm_le : (m.sum fun _ k ↦ k) ≤ E_Q :=
        Finset.le_sup (f := fun m : Fin f.natDegree →₀ ℕ ↦ m.sum fun _ k ↦ k) hm
      have hpow_add : algebraMap K₀ L₀ (intPolyToRatFunc D₁) ^ (E_Q - m.sum fun _ k ↦ k) *
          algebraMap K₀ L₀ (intPolyToRatFunc D₁) ^ (m.sum fun _ k ↦ k) =
          algebraMap K₀ L₀ (intPolyToRatFunc D₁) ^ E_Q := by
        rw [← pow_add, Nat.sub_add_cancel hm_le]
      calc (algebraMap K₀ L₀ (intPolyToRatFunc D₂) * algebraMap K₀ L₀ (Q₀.coeff m)) *
            algebraMap K₀ L₀ (intPolyToRatFunc D₁) ^ (E_Q - m.sum fun _ k ↦ k) *
            (algebraMap K₀ L₀ (intPolyToRatFunc D₁) ^ (m.sum fun _ k ↦ k) *
              ∏ j : Fin f.natDegree, (r' j) ^ (m j))
          = (algebraMap K₀ L₀ (intPolyToRatFunc D₁) ^ (E_Q - m.sum fun _ k ↦ k) *
              algebraMap K₀ L₀ (intPolyToRatFunc D₁) ^ (m.sum fun _ k ↦ k)) *
            (algebraMap K₀ L₀ (intPolyToRatFunc D₂) *
              (algebraMap K₀ L₀ (Q₀.coeff m) *
                ∏ j : Fin f.natDegree, (r' j) ^ (m j))) := by ring
        _ = algebraMap K₀ L₀ (intPolyToRatFunc D₁) ^ E_Q *
            (algebraMap K₀ L₀ (intPolyToRatFunc D₂) *
              (algebraMap K₀ L₀ (Q₀.coeff m) *
                ∏ j : Fin f.natDegree, (r' j) ^ (m j))) := by rw [hpow_add]
    rw [hLHS, ← map_intPolyToRatFunc_eq_genericRatFunc (C (D₁ ^ E_Q * D₂) * X),
      Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X, map_mul, Polynomial.aeval_C,
      Polynomial.aeval_X, map_mul, map_pow, map_mul, map_pow]
    ring
  -- Divisibility identities for gProdY, fProdY, and Galois composition
  let gProdY : ((ℤ[X])[X])[X] := ∏ σ : Gal₀, (C (C D₁) * X - C (P σ))
  let fProdY : ((ℤ[X])[X])[X] := ∏ j : Fin f.natDegree, (C (C D₁) * X - C (R j))
  have hdvd_gProd : ∀ k : ℕ, g ∣ (C (D₁ ^ N * g.coeff k) - gProdY.coeff k) := fun k ↦ by
    refine dvd_of_aeval_root_eq_zero hg_monic hg_min ?_
    let evL₀ : (ℤ[X])[X] →+* L₀ :=
      (Polynomial.aeval (R := K₀) β).toRingHom.comp (Polynomial.mapRingHom intPolyToRatFunc)
    have hev_gProd : gProdY.map evL₀ =
        C (algebraMap K₀ L₀ (intPolyToRatFunc D₁) ^ N) *
          (genericRatFunc g).map (algebraMap K₀ L₀) := by
      rw [hg_prod]
      simp only [gProdY, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_mul,
        Polynomial.map_C, Polynomial.map_X]
      have hfactor : ∀ σ : Gal₀,
          C (evL₀ (C D₁)) * X - C (evL₀ (P σ)) =
            C (algebraMap K₀ L₀ (intPolyToRatFunc D₁)) * (X - C (σ β)) := fun σ ↦ by
        have h1 : evL₀ (C D₁) = algebraMap K₀ L₀ (intPolyToRatFunc D₁) := by
          simp [evL₀, Polynomial.aeval_C]
        have h2 : evL₀ (P σ) = algebraMap K₀ L₀ (intPolyToRatFunc D₁) * σ β := by
          change Polynomial.aeval β ((P σ).map intPolyToRatFunc) = _
          rw [map_intPolyToRatFunc_eq_genericRatFunc, ← hP_eq σ]
        rw [h1, h2, mul_sub, ← map_mul]
      simp_rw [hfactor, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← map_pow,
        hN_eq_card]
    have hcoeff := congrArg (fun p : L₀[X] ↦ p.coeff k) hev_gProd
    rw [Polynomial.coeff_map, Polynomial.coeff_C_mul, Polynomial.coeff_map] at hcoeff
    have hL :
        Polynomial.aeval β (genericRatFunc (C (D₁ ^ N * g.coeff k) - gProdY.coeff k)) =
        algebraMap K₀ L₀ (intPolyToRatFunc D₁) ^ N *
          algebraMap K₀ L₀ ((genericRatFunc g).coeff k) - evL₀ (gProdY.coeff k) := by
      rw [map_sub genericRatFunc, map_sub,
        ← map_intPolyToRatFunc_eq_genericRatFunc (C (D₁ ^ N * g.coeff k)), Polynomial.map_C,
        Polynomial.aeval_C, map_mul, map_pow, map_mul, map_pow,
        ← map_intPolyToRatFunc_eq_genericRatFunc g, Polynomial.coeff_map,
        ← map_intPolyToRatFunc_eq_genericRatFunc (gProdY.coeff k)]
      rfl
    rw [hL, hcoeff, sub_self]
  have hdvd_fProd :
      ∀ k : ℕ, g ∣ (C (D₁ ^ f.natDegree * f.coeff k) - fProdY.coeff k) := fun k ↦ by
    refine dvd_of_aeval_root_eq_zero hg_monic hg_min ?_
    let evL₀ : (ℤ[X])[X] →+* L₀ :=
      (Polynomial.aeval (R := K₀) β).toRingHom.comp (Polynomial.mapRingHom intPolyToRatFunc)
    have hev_fProd : fProdY.map evL₀ =
        C (algebraMap K₀ L₀ (intPolyToRatFunc D₁) ^ f.natDegree) *
          (genericRatFunc f).map (algebraMap K₀ L₀) := by
      rw [hf_prod']
      simp only [fProdY, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_mul,
        Polynomial.map_C, Polynomial.map_X]
      have hfactor : ∀ j : Fin f.natDegree,
          C (evL₀ (C D₁)) * X - C (evL₀ (R j)) =
            C (algebraMap K₀ L₀ (intPolyToRatFunc D₁)) * (X - C (r' j)) := fun j ↦ by
        have h1 : evL₀ (C D₁) = algebraMap K₀ L₀ (intPolyToRatFunc D₁) := by
          simp [evL₀, Polynomial.aeval_C]
        have h2 : evL₀ (R j) = algebraMap K₀ L₀ (intPolyToRatFunc D₁) * r' j := by
          change Polynomial.aeval β ((R j).map intPolyToRatFunc) = _
          rw [map_intPolyToRatFunc_eq_genericRatFunc, ← hR_eq j]
        rw [h1, h2, mul_sub, ← map_mul]
      simp_rw [hfactor, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, ← map_pow]
    have hcoeff := congrArg (fun p : L₀[X] ↦ p.coeff k) hev_fProd
    rw [Polynomial.coeff_map, Polynomial.coeff_C_mul, Polynomial.coeff_map] at hcoeff
    have hL :
        Polynomial.aeval β (genericRatFunc (C (D₁ ^ f.natDegree * f.coeff k) - fProdY.coeff k)) =
        algebraMap K₀ L₀ (intPolyToRatFunc D₁) ^ f.natDegree *
          algebraMap K₀ L₀ ((genericRatFunc f).coeff k) - evL₀ (fProdY.coeff k) := by
      have hf_coeff : (genericRatFunc f).coeff k = intPolyToRatFunc (f.coeff k) := by
        rw [← map_intPolyToRatFunc_eq_genericRatFunc f, Polynomial.coeff_map]
      rw [map_sub genericRatFunc, map_sub,
        ← map_intPolyToRatFunc_eq_genericRatFunc (C (D₁ ^ f.natDegree * f.coeff k)),
        Polynomial.map_C, Polynomial.aeval_C, map_mul, map_pow, map_mul, map_pow, hf_coeff,
        ← map_intPolyToRatFunc_eq_genericRatFunc (fProdY.coeff k)]
      rfl
    rw [hL, hcoeff, sub_self]
  let compPoly (σ τ : Gal₀) : (ℤ[X])[X] :=
    ∑ k ∈ Finset.range ((P σ).natDegree + 1),
      C ((P σ).coeff k * D₁ ^ ((P σ).natDegree - k)) * (P τ) ^ k
  have hdvd_comp : ∀ σ τ : Gal₀,
      g ∣ (compPoly σ τ - C (D₁ ^ (P σ).natDegree) * P (τ * σ)) := fun σ τ ↦ by
    refine dvd_of_aeval_root_eq_zero hg_monic hg_min ?_
    rw [map_sub genericRatFunc, map_sub, sub_eq_zero]
    have hLHS : Polynomial.aeval β (genericRatFunc (compPoly σ τ)) =
        algebraMap K₀ L₀ (intPolyToRatFunc D₁) ^ (P σ).natDegree *
          Polynomial.aeval (τ β) (genericRatFunc (P σ)) := by
      rw [← map_intPolyToRatFunc_eq_genericRatFunc (compPoly σ τ),
        ← map_intPolyToRatFunc_eq_genericRatFunc (P σ)]
      simp only [compPoly, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C,
        Polynomial.map_pow, map_sum, map_mul, Polynomial.aeval_C, map_pow]
      conv_rhs =>
        rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range' (algebraMap K₀ L₀)
          (n := (P σ).natDegree + 1) (Nat.lt_succ_of_le Polynomial.natDegree_map_le)]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_le : k ≤ (P σ).natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [map_intPolyToRatFunc_eq_genericRatFunc, ← hP_eq τ, mul_pow, Polynomial.coeff_map]
      have hpow_add : algebraMap K₀ L₀ (intPolyToRatFunc D₁) ^ ((P σ).natDegree - k) *
          algebraMap K₀ L₀ (intPolyToRatFunc D₁) ^ k =
          algebraMap K₀ L₀ (intPolyToRatFunc D₁) ^ (P σ).natDegree := by
        rw [← pow_add, Nat.sub_add_cancel hk_le]
      calc (algebraMap K₀ L₀ (intPolyToRatFunc ((P σ).coeff k)) *
              algebraMap K₀ L₀ (intPolyToRatFunc D₁) ^ ((P σ).natDegree - k)) *
            (algebraMap K₀ L₀ (intPolyToRatFunc D₁) ^ k * τ β ^ k)
          = (algebraMap K₀ L₀ (intPolyToRatFunc D₁) ^ ((P σ).natDegree - k) *
              algebraMap K₀ L₀ (intPolyToRatFunc D₁) ^ k) *
            (algebraMap K₀ L₀ (intPolyToRatFunc ((P σ).coeff k)) * τ β ^ k) := by ring
        _ = algebraMap K₀ L₀ (intPolyToRatFunc D₁) ^ (P σ).natDegree *
            (algebraMap K₀ L₀ (intPolyToRatFunc ((P σ).coeff k)) * τ β ^ k) := by
            rw [hpow_add]
    have hτ_Pσ : Polynomial.aeval (τ β) (genericRatFunc (P σ)) =
        algebraMap K₀ L₀ (intPolyToRatFunc D₁) * (τ * σ) β := by
      calc Polynomial.aeval (τ β) (genericRatFunc (P σ))
          = τ (Polynomial.aeval β (genericRatFunc (P σ))) :=
            Polynomial.aeval_algHom_apply τ.toAlgHom β (genericRatFunc (P σ))
        _ = τ (algebraMap K₀ L₀ (intPolyToRatFunc D₁) * σ β) := by rw [← hP_eq σ]
        _ = algebraMap K₀ L₀ (intPolyToRatFunc D₁) * (τ * σ) β := by
            rw [map_mul, AlgEquiv.commutes]; rfl
    rw [hLHS, hτ_Pσ,
      ← map_intPolyToRatFunc_eq_genericRatFunc (C (D₁ ^ (P σ).natDegree) * P (τ * σ)),
      Polynomial.map_mul, Polynomial.map_C, map_mul (Polynomial.aeval β), Polynomial.aeval_C,
      map_intPolyToRatFunc_eq_genericRatFunc, ← hP_eq (τ * σ), map_pow, map_pow]
  -- Bézout identities for g and f
  obtain ⟨A_g, B_g, Δ_g, hΔg_ne, hbez_g⟩ := exists_bezout_int hg_sep
  obtain ⟨A_f, B_f, Δ_f, hΔf_ne, hbez_f⟩ := exists_bezout_int hf_sep
  let D_bad : ℤ[X] := D₁ * D₂ * Δ_g * Δ_f
  have hD_bad_ne : D_bad ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hD₁_ne hD₂_ne) hΔg_ne) hΔf_ne
  -- Shared specialization factorization lemma for specRat g t₀ at any root β₀
  have hg_t_prod_of_root : ∀ (t₀ : ℤ), D₁.eval t₀ ≠ 0 →
      ∀ β₀ : AlgebraicClosure ℚ, Polynomial.aeval β₀ (specRat g t₀) = 0 →
        (specRat g t₀).map (algebraMap ℚ (AlgebraicClosure ℚ)) =
          ∏ σ : Gal₀, (X - C (Polynomial.aeval β₀ (specRat (P σ) t₀) /
            algebraMap ℚ (AlgebraicClosure ℚ) ((D₁.eval t₀ : ℤ) : ℚ))) := by
    intro t₀ hD₁_t β₀ hβ₀_root
    let d₁Q : AlgebraicClosure ℚ :=
      algebraMap ℚ (AlgebraicClosure ℚ) ((D₁.eval t₀ : ℤ) : ℚ)
    have hd₁Q_ne : d₁Q ≠ 0 := (_root_.map_ne_zero _).mpr (Int.cast_ne_zero.mpr hD₁_t)
    let β_conj : Gal₀ → AlgebraicClosure ℚ :=
      fun σ ↦ Polynomial.aeval β₀ (specRat (P σ) t₀) / d₁Q
    let ev₀ : (ℤ[X])[X] →+* AlgebraicClosure ℚ :=
      (Polynomial.aeval (R := ℚ) β₀).toRingHom.comp
        ((Polynomial.mapRingHom (algebraMap ℤ ℚ)).comp
          (Polynomial.mapRingHom (Polynomial.evalRingHom t₀)))
    have hev₀_eq : ∀ H : (ℤ[X])[X],
        ev₀ H = Polynomial.aeval β₀ (specRat H t₀) := fun H ↦ by
      simp [ev₀, specRat_def, specializeInt_def, Polynomial.map_map]
    have h1 : gProdY.map ev₀ =
        C (d₁Q ^ N) * (specRat g t₀).map (algebraMap ℚ (AlgebraicClosure ℚ)) := by
      apply AddMonoidAlgebra.ext; apply Finsupp.ext; intro k
      rw [Polynomial.coeff_map, Polynomial.coeff_C_mul, Polynomial.coeff_map]
      have hzero := eval_specRat_zero_of_dvd (hdvd_gProd k) hβ₀_root
      rw [show specRat (C (D₁ ^ N * g.coeff k) - gProdY.coeff k) t₀ =
          C (((D₁.eval t₀ : ℤ) : ℚ) ^ N * (((g.coeff k).eval t₀ : ℤ) : ℚ)) -
            specRat (gProdY.coeff k) t₀ by
        simp [specRat_def, specializeInt_def]] at hzero
      rw [map_sub, sub_eq_zero, Polynomial.aeval_C] at hzero
      rw [hev₀_eq, ← hzero]
      simp [d₁Q, specRat_def, specializeInt_def, map_mul, map_pow]
    have h2 : gProdY.map ev₀ = C (d₁Q ^ N) * ∏ σ : Gal₀, (X - C (β_conj σ)) := by
      simp only [gProdY, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_mul,
        Polynomial.map_C, Polynomial.map_X]
      have hfac : ∀ σ : Gal₀, C (ev₀ (C D₁)) * X - C (ev₀ (P σ)) =
          C d₁Q * (X - C (β_conj σ)) := fun σ ↦ by
        have hc : ev₀ (C D₁) = d₁Q := by
          simp [hev₀_eq, d₁Q, specRat_def, specializeInt_def]
        rw [hc, hev₀_eq, mul_sub, ← map_mul, mul_div_cancel₀ _ hd₁Q_ne]
      simp_rw [hfac, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        ← map_pow, hN_eq_card]
    have hC_ne : (C (d₁Q ^ N) : (AlgebraicClosure ℚ)[X]) ≠ 0 :=
      Polynomial.C_ne_zero.mpr (pow_ne_zero N hd₁Q_ne)
    exact mul_left_cancel₀ hC_ne (h1.symm.trans h2)
  -- Step 3: Specialization criterion: D_bad(t₀) ≠ 0 ∧ Irreducible (specRat g t₀) ⇒ Galois
  have hspec_gal : ∀ t₀ : ℤ, D_bad.eval t₀ ≠ 0 → Irreducible (specRat g t₀) →
      HasGaloisSpecialization f G t₀ := by
    intro t₀ hbad_ne hg_t_irr
    have hD₁_t : D₁.eval t₀ ≠ 0 := fun h0 ↦ hbad_ne (by simp [D_bad, h0])
    have hD₂_t : D₂.eval t₀ ≠ 0 := fun h0 ↦ hbad_ne (by simp [D_bad, h0])
    have hΔg_t : Δ_g.eval t₀ ≠ 0 := fun h0 ↦ hbad_ne (by simp [D_bad, h0])
    have hΔf_t : Δ_f.eval t₀ ≠ 0 := fun h0 ↦ hbad_ne (by simp [D_bad, h0])
    have hf_t_sep : (specRat f t₀).Separable := separable_specRat_of_bezout hbez_f hΔf_t
    have hg_t_sep : (specRat g t₀).Separable := separable_specRat_of_bezout hbez_g hΔg_t
    refine ⟨hf_t_sep, ?_⟩
    have hg_t_deg : (specRat g t₀).natDegree = N := natDegree_specRat_of_monic hg_monic t₀
    obtain ⟨β₀, hβ₀_root⟩ :=
      IsAlgClosed.exists_aeval_eq_zero (AlgebraicClosure ℚ) (specRat g t₀)
        (by rw [Polynomial.degree_eq_natDegree (monic_specRat hg_monic t₀).ne_zero, hg_t_deg]
            exact_mod_cast (show N ≠ 0 by omega))
    let d₁Q : AlgebraicClosure ℚ :=
      algebraMap ℚ (AlgebraicClosure ℚ) ((D₁.eval t₀ : ℤ) : ℚ)
    let d₂Q : AlgebraicClosure ℚ :=
      algebraMap ℚ (AlgebraicClosure ℚ) ((D₂.eval t₀ : ℤ) : ℚ)
    have hd₁Q_ne : d₁Q ≠ 0 := (_root_.map_ne_zero _).mpr (Int.cast_ne_zero.mpr hD₁_t)
    have hd₂Q_ne : d₂Q ≠ 0 := (_root_.map_ne_zero _).mpr (Int.cast_ne_zero.mpr hD₂_t)
    let β_conj : Gal₀ → AlgebraicClosure ℚ :=
      fun σ ↦ Polynomial.aeval β₀ (specRat (P σ) t₀) / d₁Q
    let r₀ : Fin f.natDegree → AlgebraicClosure ℚ :=
      fun j ↦ Polynomial.aeval β₀ (specRat (R j) t₀) / d₁Q
    let ev₀ : (ℤ[X])[X] →+* AlgebraicClosure ℚ :=
      (Polynomial.aeval (R := ℚ) β₀).toRingHom.comp
        ((Polynomial.mapRingHom (algebraMap ℤ ℚ)).comp
          (Polynomial.mapRingHom (Polynomial.evalRingHom t₀)))
    have hev₀_eq : ∀ H : (ℤ[X])[X],
        ev₀ H = Polynomial.aeval β₀ (specRat H t₀) := fun H ↦ by
      simp [ev₀, specRat_def, specializeInt_def, Polynomial.map_map]
    have hg_t_prod : (specRat g t₀).map (algebraMap ℚ (AlgebraicClosure ℚ)) =
        ∏ σ : Gal₀, (X - C (β_conj σ)) :=
      hg_t_prod_of_root t₀ hD₁_t β₀ hβ₀_root
    have hf_t_prod : (specRat f t₀).map (algebraMap ℚ (AlgebraicClosure ℚ)) =
        ∏ j : Fin f.natDegree, (X - C (r₀ j)) := by
      have h1 : fProdY.map ev₀ =
          C (d₁Q ^ f.natDegree) *
            (specRat f t₀).map (algebraMap ℚ (AlgebraicClosure ℚ)) := by
        apply AddMonoidAlgebra.ext; apply Finsupp.ext; intro k
        rw [Polynomial.coeff_map, Polynomial.coeff_C_mul, Polynomial.coeff_map]
        have hzero := eval_specRat_zero_of_dvd (hdvd_fProd k) hβ₀_root
        have hf_spec :
            specRat (C (D₁ ^ f.natDegree * f.coeff k) - fProdY.coeff k) t₀ =
            C (((D₁.eval t₀ : ℤ) : ℚ) ^ f.natDegree *
              (((f.coeff k).eval t₀ : ℤ) : ℚ)) - specRat (fProdY.coeff k) t₀ := by
          simp [specRat_def, specializeInt_def]
        rw [hf_spec, map_sub, sub_eq_zero, Polynomial.aeval_C] at hzero
        rw [hev₀_eq, ← hzero]
        simp [d₁Q, specRat_def, specializeInt_def, map_mul, map_pow]
      have h2 : fProdY.map ev₀ =
          C (d₁Q ^ f.natDegree) * ∏ j : Fin f.natDegree, (X - C (r₀ j)) := by
        simp only [fProdY, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_mul,
          Polynomial.map_C, Polynomial.map_X]
        have hfac : ∀ j : Fin f.natDegree, C (ev₀ (C D₁)) * X - C (ev₀ (R j)) =
            C d₁Q * (X - C (r₀ j)) := fun j ↦ by
          have hc : ev₀ (C D₁) = d₁Q := by
            simp [hev₀_eq, d₁Q, specRat_def, specializeInt_def]
          rw [hc, hev₀_eq, mul_sub, ← map_mul, mul_div_cancel₀ _ hd₁Q_ne]
        simp_rw [hfac, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin, ← map_pow]
      have hC_ne : (C (d₁Q ^ f.natDegree) : (AlgebraicClosure ℚ)[X]) ≠ 0 :=
        Polynomial.C_ne_zero.mpr (pow_ne_zero _ hd₁Q_ne)
      exact mul_left_cancel₀ hC_ne (h1.symm.trans h2)
    -- Show ℚ⟮β₀⟯ = specSplittingField f t₀
    have hsplit_eq : ℚ⟮β₀⟯ = specSplittingField f t₀ := by
      have hrootSet : (specRat f t₀).rootSet (AlgebraicClosure ℚ) = Set.range r₀ := by
        ext z
        rw [Polynomial.mem_rootSet_of_ne (monic_specRat hf_monic t₀).ne_zero, Polynomial.aeval_def,
          ← Polynomial.eval_map, hf_t_prod, Polynomial.eval_prod, Finset.prod_eq_zero_iff]
        simp only [Set.mem_range, Finset.mem_univ, true_and, Polynomial.eval_sub,
          Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero]
        exact exists_congr fun _ ↦ eq_comm
      apply le_antisymm
      · refine IntermediateField.adjoin_simple_le_iff.mpr ?_
        have hzero := eval_specRat_zero_of_dvd hdvd_QZ hβ₀_root
        have hQZ_spec : specRat (Q_Z - C (D₁ ^ E_Q * D₂) * X) t₀ =
            specRat Q_Z t₀ -
              C (((D₁.eval t₀ : ℤ) : ℚ) ^ E_Q * ((D₂.eval t₀ : ℤ) : ℚ)) * X := by
          simp [specRat_def, specializeInt_def]
        rw [hQZ_spec, map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X,
          sub_eq_zero] at hzero
        have hr₀_mem :
            ∀ j : Fin f.natDegree, r₀ j ∈ specSplittingField f t₀ := fun j ↦ by
          rw [specSplittingField_def]
          exact IntermediateField.subset_adjoin ℚ _ (hrootSet ▸ Set.mem_range_self j)
        have hQZ_mem : Polynomial.aeval β₀ (specRat Q_Z t₀) ∈ specSplittingField f t₀ := by
          have hQZ_eq : Polynomial.aeval β₀ (specRat Q_Z t₀) =
              ∑ m ∈ Q₀.support,
                algebraMap ℚ (AlgebraicClosure ℚ)
                  ((((qInt m).eval t₀ : ℤ) : ℚ) *
                    ((D₁.eval t₀ : ℤ) : ℚ) ^ (E_Q - m.sum fun _ k ↦ k)) *
                  ∏ j : Fin f.natDegree, (d₁Q * r₀ j) ^ (m j) := by
            simp only [Q_Z, specRat_def, specializeInt_def, Polynomial.map_C,
              map_sum, map_mul, Polynomial.aeval_C, map_prod, map_pow]
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            congr 1
            refine Finset.prod_congr rfl fun j _ ↦ ?_
            have hRj : d₁Q * r₀ j = Polynomial.aeval β₀ (specRat (R j) t₀) :=
              mul_div_cancel₀ _ hd₁Q_ne
            rw [hRj, specRat_def, specializeInt_def]
          rw [hQZ_eq]
          refine sum_mem fun m _ ↦ mul_mem (IntermediateField.algebraMap_mem _ _) ?_
          exact prod_mem fun j _ ↦ pow_mem (mul_mem (IntermediateField.algebraMap_mem _ _)
            (hr₀_mem j)) _
        have hβ₀_eq : β₀ = (algebraMap ℚ (AlgebraicClosure ℚ)
            ((((D₁.eval t₀ : ℤ) : ℚ) ^ E_Q * ((D₂.eval t₀ : ℤ) : ℚ))⁻¹)) *
            Polynomial.aeval β₀ (specRat Q_Z t₀) := by
          have hden_ne : (algebraMap ℚ (AlgebraicClosure ℚ)
              (((D₁.eval t₀ : ℤ) : ℚ) ^ E_Q * ((D₂.eval t₀ : ℤ) : ℚ))) ≠ 0 := by
            rw [map_mul, map_pow]
            exact mul_ne_zero (pow_ne_zero E_Q hd₁Q_ne) hd₂Q_ne
          rw [hzero, map_inv₀, inv_mul_cancel_left₀ hden_ne]
        rw [hβ₀_eq]
        exact mul_mem (IntermediateField.algebraMap_mem _ _) hQZ_mem
      · rw [specSplittingField_def, hrootSet, IntermediateField.adjoin_le_iff]
        rintro _ ⟨j, rfl⟩
        refine div_mem ?_ (IntermediateField.algebraMap_mem _ _)
        exact aeval_mem_adjoin_simple β₀ (specRat (R j) t₀)
    -- Construct MulEquiv : Gal₀ ≃* (ℚ⟮β₀⟯ ≃ₐ[ℚ] ℚ⟮β₀⟯)
    have hβ₀_int : IsIntegral ℚ β₀ := Algebra.IsIntegral.isIntegral β₀
    have hmin_β₀ : minpoly ℚ β₀ = specRat g t₀ :=
      (minpoly.eq_of_irreducible_of_monic hg_t_irr hβ₀_root (monic_specRat hg_monic t₀)).symm
    let pb₀ := IntermediateField.adjoin.powerBasis hβ₀_int
    have hpb₀_min : minpoly ℚ pb₀.gen = specRat g t₀ := by
      rw [IntermediateField.adjoin.powerBasis_gen, IntermediateField.minpoly_eq]
      exact hmin_β₀
    have hβ_conj_mem : ∀ σ : Gal₀, β_conj σ ∈ ℚ⟮β₀⟯ := fun σ ↦
      div_mem (aeval_mem_adjoin_simple β₀ (specRat (P σ) t₀))
        (IntermediateField.algebraMap_mem _ _)
    have hβ_conj_root : ∀ σ : Gal₀,
        Polynomial.aeval (⟨β_conj σ, hβ_conj_mem σ⟩ : ℚ⟮β₀⟯)
          (minpoly ℚ pb₀.gen) = 0 :=
      fun σ ↦ by
        apply (ℚ⟮β₀⟯).val.injective
        rw [map_zero]
        change (ℚ⟮β₀⟯).val
          (Polynomial.aeval (⟨β_conj σ, hβ_conj_mem σ⟩ : ℚ⟮β₀⟯)
            (minpoly ℚ pb₀.gen)) = 0
        rw [← Polynomial.aeval_algHom_apply (ℚ⟮β₀⟯).val _ _, hpb₀_min,
          Polynomial.aeval_def, ← Polynomial.eval_map, hg_t_prod, Polynomial.eval_prod]
        exact Finset.prod_eq_zero (Finset.mem_univ σ) (by simp)
    let φ_end (σ : Gal₀) : ℚ⟮β₀⟯ →ₐ[ℚ] ℚ⟮β₀⟯ :=
      pb₀.lift ⟨β_conj σ, hβ_conj_mem σ⟩ (hβ_conj_root σ)
    have hφ_bij : ∀ σ : Gal₀, Function.Bijective (φ_end σ) := fun σ ↦ by
      have _ : FiniteDimensional ℚ ℚ⟮β₀⟯ := pb₀.finite
      exact LinearMap.injective_iff_surjective.mp (φ_end σ).injective |>
        fun hsurj ↦ ⟨(φ_end σ).injective, hsurj⟩
    let Φ_fun (σ : Gal₀) : ℚ⟮β₀⟯ ≃ₐ[ℚ] ℚ⟮β₀⟯ :=
      AlgEquiv.ofBijective (φ_end σ) (hφ_bij σ)
    have hΦ_gen : ∀ σ : Gal₀,
        (Φ_fun σ pb₀.gen : AlgebraicClosure ℚ) = β_conj σ := fun σ ↦ by
      change (φ_end σ pb₀.gen : AlgebraicClosure ℚ) = β_conj σ
      rw [PowerBasis.lift_gen]
    have hΦ_mul : ∀ τ σ : Gal₀, Φ_fun (τ * σ) = Φ_fun τ * Φ_fun σ := fun τ σ ↦ by
      apply AlgEquiv.ext
      have hhom : (Φ_fun (τ * σ)).toAlgHom = (Φ_fun τ * Φ_fun σ).toAlgHom := by
        apply pb₀.algHom_ext
        apply Subtype.ext
        change (Φ_fun (τ * σ) pb₀.gen : AlgebraicClosure ℚ) =
          (Φ_fun τ (Φ_fun σ pb₀.gen) : AlgebraicClosure ℚ)
        rw [hΦ_gen (τ * σ)]
        have hPσ_img : (Φ_fun σ pb₀.gen : AlgebraicClosure ℚ) =
            Polynomial.aeval β₀ (specRat (P σ) t₀) / d₁Q := hΦ_gen σ
        have hsub_eq : Φ_fun σ pb₀.gen =
            Polynomial.aeval pb₀.gen (specRat (P σ) t₀) /
              algebraMap ℚ ℚ⟮β₀⟯ ((D₁.eval t₀ : ℤ) : ℚ) := by
          apply Subtype.ext
          change (Φ_fun σ pb₀.gen : AlgebraicClosure ℚ) =
            (ℚ⟮β₀⟯).val (Polynomial.aeval pb₀.gen (specRat (P σ) t₀) /
              algebraMap ℚ ℚ⟮β₀⟯ ((D₁.eval t₀ : ℤ) : ℚ))
          rw [hPσ_img, map_div₀]
          congr 1
          simp [pb₀, IntermediateField.adjoin.powerBasis_gen]
        rw [hsub_eq, map_div₀, AlgEquiv.commutes]
        have hτ_aeval : Φ_fun τ (Polynomial.aeval pb₀.gen (specRat (P σ) t₀)) =
            Polynomial.aeval (Φ_fun τ pb₀.gen) (specRat (P σ) t₀) :=
          (Polynomial.aeval_algHom_apply (Φ_fun τ).toAlgHom pb₀.gen (specRat (P σ) t₀)).symm
        rw [hτ_aeval]
        change β_conj (τ * σ) =
          (ℚ⟮β₀⟯).val (Polynomial.aeval (Φ_fun τ pb₀.gen) (specRat (P σ) t₀) /
            algebraMap ℚ ℚ⟮β₀⟯ ((D₁.eval t₀ : ℤ) : ℚ))
        rw [map_div₀]
        have hval_aeval :
            (ℚ⟮β₀⟯).val (Polynomial.aeval (Φ_fun τ pb₀.gen) (specRat (P σ) t₀)) =
              Polynomial.aeval (β_conj τ) (specRat (P σ) t₀) := by
          have h1 :=
            Polynomial.aeval_algHom_apply (ℚ⟮β₀⟯).val
              (Φ_fun τ pb₀.gen) (specRat (P σ) t₀)
          rw [← h1]
          exact congrArg (fun z ↦ Polynomial.aeval z (specRat (P σ) t₀)) (hΦ_gen τ)
        rw [hval_aeval]
        change β_conj (τ * σ) = Polynomial.aeval (β_conj τ) (specRat (P σ) t₀) / d₁Q
        have hcomp_zero := eval_specRat_zero_of_dvd (hdvd_comp σ τ) hβ₀_root
        have hcomp_spec : Polynomial.aeval β₀ (specRat (compPoly σ τ) t₀) =
            d₁Q ^ (P σ).natDegree * Polynomial.aeval (β_conj τ) (specRat (P σ) t₀) := by
          conv_rhs =>
            rw [Polynomial.aeval_def,
              Polynomial.eval₂_eq_sum_range' (algebraMap ℚ (AlgebraicClosure ℚ))
                (n := (P σ).natDegree + 1)
                (Nat.lt_succ_of_le (by
                  calc (specRat (P σ) t₀).natDegree ≤ (specializeInt (P σ) t₀).natDegree := by
                        rw [specRat_def]; exact Polynomial.natDegree_map_le
                    _ ≤ (P σ).natDegree := by
                        rw [specializeInt_def]; exact Polynomial.natDegree_map_le))]
          rw [Finset.mul_sum]
          simp only [compPoly, specRat_def, specializeInt_def, Polynomial.map_C,
            map_sum, map_mul, Polynomial.aeval_C, map_pow]
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hk_le : k ≤ (P σ).natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          have hPτ : Polynomial.aeval β₀ (specRat (P τ) t₀) = d₁Q * β_conj τ :=
            (mul_div_cancel₀ _ hd₁Q_ne).symm
          rw [← specializeInt_def (P τ) t₀, ← specRat_def (P τ) t₀,
            ← specializeInt_def (P σ) t₀, ← specRat_def (P σ) t₀]
          change (algebraMap ℚ (AlgebraicClosure ℚ) (((P σ).coeff k).eval t₀ : ℤ) *
                d₁Q ^ ((P σ).natDegree - k)) * (Polynomial.aeval β₀ (specRat (P τ) t₀)) ^ k =
              d₁Q ^ (P σ).natDegree *
                (algebraMap ℚ (AlgebraicClosure ℚ) ((specRat (P σ) t₀).coeff k) *
                  β_conj τ ^ k)
          rw [hPτ, mul_pow]
          have hpow_add :
              d₁Q ^ ((P σ).natDegree - k) * d₁Q ^ k = d₁Q ^ (P σ).natDegree := by
            rw [← pow_add, Nat.sub_add_cancel hk_le]
          have hcoeff_spec :
              (specRat (P σ) t₀).coeff k = (((P σ).coeff k).eval t₀ : ℤ) := by
            simp [specRat_def, specializeInt_def]
          rw [hcoeff_spec]
          calc (algebraMap ℚ (AlgebraicClosure ℚ) (((P σ).coeff k).eval t₀ : ℤ) *
                d₁Q ^ ((P σ).natDegree - k)) * (d₁Q ^ k * β_conj τ ^ k)
              = (d₁Q ^ ((P σ).natDegree - k) * d₁Q ^ k) *
                (algebraMap ℚ (AlgebraicClosure ℚ) (((P σ).coeff k).eval t₀ : ℤ) *
                  β_conj τ ^ k) := by ring
            _ = d₁Q ^ (P σ).natDegree *
                (algebraMap ℚ (AlgebraicClosure ℚ) (((P σ).coeff k).eval t₀ : ℤ) *
                  β_conj τ ^ k) := by rw [hpow_add]
        have hcomp_eq : specRat (compPoly σ τ - C (D₁ ^ (P σ).natDegree) * P (τ * σ)) t₀ =
            specRat (compPoly σ τ) t₀ -
              C (((D₁.eval t₀ : ℤ) : ℚ) ^ (P σ).natDegree) * specRat (P (τ * σ)) t₀ := by
          simp [specRat_def, specializeInt_def]
        rw [hcomp_eq, map_sub, map_mul, Polynomial.aeval_C, sub_eq_zero, hcomp_spec,
          map_pow] at hcomp_zero
        have heq_mul : Polynomial.aeval (β_conj τ) (specRat (P σ) t₀) =
            Polynomial.aeval β₀ (specRat (P (τ * σ)) t₀) :=
          mul_left_cancel₀ (pow_ne_zero _ hd₁Q_ne) hcomp_zero
        rw [heq_mul]
      exact fun x ↦ AlgHom.congr_fun hhom x
    let Φ : Gal₀ →* (ℚ⟮β₀⟯ ≃ₐ[ℚ] ℚ⟮β₀⟯) := MonoidHom.mk' Φ_fun hΦ_mul
    have hΦ_inj : Function.Injective Φ := fun σ₁ σ₂ h ↦ by
      have heq : β_conj σ₁ = β_conj σ₂ := by
        have h1 :=
          congrArg (fun e : ℚ⟮β₀⟯ ≃ₐ[ℚ] ℚ⟮β₀⟯ ↦
            (e pb₀.gen : AlgebraicClosure ℚ)) h
        simpa [Φ, hΦ_gen] using h1
      have hnodup :
          ((specRat g t₀).map (algebraMap ℚ (AlgebraicClosure ℚ))).roots.Nodup :=
        Polynomial.nodup_roots hg_t_sep.map
      rw [hg_t_prod] at hnodup
      have hroots_eq : (∏ σ : Gal₀, (X - C (β_conj σ))).roots =
          Finset.univ.val.map β_conj := by
        rw [Polynomial.roots_prod _ _ (Finset.prod_ne_zero_iff.mpr fun _ _ ↦
          Polynomial.X_sub_C_ne_zero _)]
        simp [Polynomial.roots_X_sub_C]
      rw [hroots_eq] at hnodup
      exact injective_of_nodup_map_univ hnodup heq
    have _ : FiniteDimensional ℚ ℚ⟮β₀⟯ := pb₀.finite
    have _ : IsGalois ℚ ℚ⟮β₀⟯ := by
      rw [hsplit_eq]; exact isGalois_specSplittingField hf_t_sep
    have hcard_eq :
        Fintype.card Gal₀ = Fintype.card (ℚ⟮β₀⟯ ≃ₐ[ℚ] ℚ⟮β₀⟯) := by
      rw [← Nat.card_eq_fintype_card (α := ℚ⟮β₀⟯ ≃ₐ[ℚ] ℚ⟮β₀⟯),
        IsGalois.card_aut_eq_finrank ℚ ℚ⟮β₀⟯,
        IntermediateField.adjoin.finrank hβ₀_int,
        hmin_β₀, hg_t_deg, hN_eq_card]
    have hΦ_bij : Function.Bijective Φ :=
      (Fintype.bijective_iff_injective_and_card Φ).mpr ⟨hΦ_inj, hcard_eq⟩
    let eΦ : Gal₀ ≃* (ℚ⟮β₀⟯ ≃ₐ[ℚ] ℚ⟮β₀⟯) :=
      MulEquiv.ofBijective Φ hΦ_bij
    let eEq : ℚ⟮β₀⟯ ≃ₐ[ℚ] specSplittingField f t₀ :=
      IntermediateField.equivOfEq hsplit_eq
    let eConj :
        (specSplittingField f t₀ ≃ₐ[ℚ] specSplittingField f t₀) ≃*
          (ℚ⟮β₀⟯ ≃ₐ[ℚ] ℚ⟮β₀⟯) :=
      { toFun := fun ψ ↦ (eEq.trans ψ).trans eEq.symm
        invFun := fun ψ ↦ (eEq.symm.trans ψ).trans eEq
        left_inv := fun ψ ↦ by ext x; simp
        right_inv := fun ψ ↦ by ext x; simp
        map_mul' := fun ψ₁ ψ₂ ↦ by ext x; simp }
    exact ⟨(eConj.trans eΦ.symm).trans eG⟩
  -- Step 4: Reducibility of g(t₀, X) gives a monic integral factor matching a proper nonempty I
  have hreducible_subset :
      ∀ t₀ : ℤ, D_bad.eval t₀ ≠ 0 → ¬ Irreducible (specRat g t₀) →
        ∃ (β₀ : AlgebraicClosure ℚ) (I : Finset Gal₀) (u : ℤ[X]),
          Polynomial.aeval β₀ (specRat g t₀) = 0 ∧
          I.Nonempty ∧
          I ≠ Finset.univ ∧
          u.map (algebraMap ℤ (AlgebraicClosure ℚ)) =
            ∏ σ ∈ I, (X - C (Polynomial.aeval β₀ (specRat (P σ) t₀) /
              algebraMap ℚ (AlgebraicClosure ℚ) ((D₁.eval t₀ : ℤ) : ℚ))) := by
    intro t₀ hD0 hg_not_irr
    have hD₁_t : D₁.eval t₀ ≠ 0 := fun h0 ↦ hD0 (by simp [D_bad, h0])
    have hΔg_t : Δ_g.eval t₀ ≠ 0 := fun h0 ↦ hD0 (by simp [D_bad, h0])
    have hg_t_sep : (specRat g t₀).Separable := separable_specRat_of_bezout hbez_g hΔg_t
    have hg_int_monic : (specializeInt g t₀).Monic := monic_specializeInt hg_monic t₀
    have hg_int_deg : (specializeInt g t₀).natDegree = N := by
      rw [specializeInt_def, hg_monic.natDegree_map]
    have hg_int_not_irr : ¬ Irreducible (specializeInt g t₀) := fun hirr ↦
      hg_not_irr (by
        rw [specRat_def]
        exact (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast
          hg_int_monic.isPrimitive).mp hirr)
    have hg_not_unit : ¬ IsUnit (specializeInt g t₀) := fun hu ↦ by
      have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
      omega
    rw [irreducible_iff] at hg_int_not_irr
    push Not at hg_int_not_irr
    obtain ⟨u₀, v₀, huv, hu₀_nu, hv₀_nu⟩ := hg_int_not_irr hg_not_unit
    have hu₀_lc_unit : IsUnit u₀.leadingCoeff := by
      have hlc : u₀.leadingCoeff * v₀.leadingCoeff = 1 := by
        rw [← Polynomial.leadingCoeff_mul, ← huv, hg_int_monic.leadingCoeff]
      exact isUnit_iff_exists_inv.mpr ⟨_, hlc⟩
    let sgn : ℤ := u₀.leadingCoeff
    have hsgn_sq : sgn * sgn = 1 := by
      rcases Int.isUnit_iff.mp hu₀_lc_unit with h1 | h1 <;> simp [sgn, h1]
    let u : ℤ[X] := C sgn * u₀
    let v : ℤ[X] := C sgn * v₀
    have huv' : u * v = specializeInt g t₀ := by
      calc u * v = C (sgn * sgn) * (u₀ * v₀) := by rw [map_mul]; ring
        _ = specializeInt g t₀ := by rw [hsgn_sq, map_one, one_mul, huv]
    have hu_monic : u.Monic := by
      rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C]
      exact hsgn_sq
    have hv_monic : v.Monic := by
      have hlc : u.leadingCoeff * v.leadingCoeff = 1 := by
        rw [← Polynomial.leadingCoeff_mul, huv', hg_int_monic.leadingCoeff]
      rwa [hu_monic.leadingCoeff, one_mul] at hlc
    have hu_deg_pos : 1 ≤ u.natDegree := by
      by_contra h0
      have hdeg0 : u.natDegree = 0 := by omega
      have hu1 : u = 1 := by
        rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0,
          show u.coeff 0 = u.leadingCoeff by rw [Polynomial.leadingCoeff, hdeg0],
          hu_monic.leadingCoeff, C_1]
      have hu₀_eq : u₀ = C sgn := by
        calc u₀ = C (sgn * sgn) * u₀ := by rw [hsgn_sq, map_one, one_mul]
          _ = C sgn * u := by rw [map_mul]; ring
          _ = C sgn := by rw [hu1, mul_one]
      exact hu₀_nu (hu₀_eq ▸ isUnit_C.mpr hu₀_lc_unit)
    have hv_deg_pos : 1 ≤ v.natDegree := by
      by_contra h0
      have hdeg0 : v.natDegree = 0 := by omega
      have hv1 : v = 1 := by
        rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0,
          show v.coeff 0 = v.leadingCoeff by rw [Polynomial.leadingCoeff, hdeg0],
          hv_monic.leadingCoeff, C_1]
      have hv₀_eq : v₀ = C sgn := by
        calc v₀ = C (sgn * sgn) * v₀ := by rw [hsgn_sq, map_one, one_mul]
          _ = C sgn * v := by rw [map_mul]; ring
          _ = C sgn := by rw [hv1, mul_one]
      exact hv₀_nu (hv₀_eq ▸ isUnit_C.mpr hu₀_lc_unit)
    have hu_deg_lt : u.natDegree < N := by
      have hsum : u.natDegree + v.natDegree = N := by
        rw [← hg_int_deg, ← huv', hu_monic.natDegree_mul hv_monic]
      omega
    obtain ⟨β₀, hβ₀_root⟩ :=
      IsAlgClosed.exists_aeval_eq_zero (AlgebraicClosure ℚ) (specRat g t₀)
        (by rw [Polynomial.degree_eq_natDegree (monic_specRat hg_monic t₀).ne_zero,
                natDegree_specRat_of_monic hg_monic t₀]
            exact_mod_cast (show N ≠ 0 by omega))
    let d₁Q : AlgebraicClosure ℚ :=
      algebraMap ℚ (AlgebraicClosure ℚ) ((D₁.eval t₀ : ℤ) : ℚ)
    let β_conj : Gal₀ → AlgebraicClosure ℚ :=
      fun σ ↦ Polynomial.aeval β₀ (specRat (P σ) t₀) / d₁Q
    have hg_t_prod : (specRat g t₀).map (algebraMap ℚ (AlgebraicClosure ℚ)) =
        ∏ σ : Gal₀, (X - C (β_conj σ)) :=
      hg_t_prod_of_root t₀ hD₁_t β₀ hβ₀_root
    let uC : (AlgebraicClosure ℚ)[X] := u.map (algebraMap ℤ (AlgebraicClosure ℚ))
    have huC_monic : uC.Monic := hu_monic.map _
    have huC_dvd : uC ∣ (specRat g t₀).map (algebraMap ℚ (AlgebraicClosure ℚ)) := by
      have hcomp : (algebraMap ℤ (AlgebraicClosure ℚ)) =
          (algebraMap ℚ (AlgebraicClosure ℚ)).comp (algebraMap ℤ ℚ) := by
        ext n; simp
      refine ⟨v.map (algebraMap ℤ (AlgebraicClosure ℚ)), ?_⟩
      rw [specRat_def, Polynomial.map_map, ← hcomp, ← huv', Polynomial.map_mul]
    have hnodup_g : (Finset.univ.val.map β_conj).Nodup := by
      have h1 : ((specRat g t₀).map (algebraMap ℚ (AlgebraicClosure ℚ))).roots.Nodup :=
        Polynomial.nodup_roots hg_t_sep.map
      rw [hg_t_prod, Polynomial.roots_prod _ _ (Finset.prod_ne_zero_iff.mpr fun _ _ ↦
        Polynomial.X_sub_C_ne_zero _)] at h1
      simpa [Polynomial.roots_X_sub_C] using h1
    have huC_roots_le : uC.roots ≤ Finset.univ.val.map β_conj := by
      have h1 := Polynomial.roots.le_of_dvd
        ((monic_specRat hg_monic t₀).map (algebraMap ℚ (AlgebraicClosure ℚ))).ne_zero huC_dvd
      rw [hg_t_prod, Polynomial.roots_prod _ _ (Finset.prod_ne_zero_iff.mpr fun _ _ ↦
        Polynomial.X_sub_C_ne_zero _)] at h1
      simpa [Polynomial.roots_X_sub_C] using h1
    let I : Finset Gal₀ := Finset.univ.filter fun σ ↦ β_conj σ ∈ uC.roots
    have huC_roots_eq : uC.roots = I.val.map β_conj := by
      have hnodup_u : uC.roots.Nodup := Multiset.nodup_of_le huC_roots_le hnodup_g
      have hnodup_I : (I.val.map β_conj).Nodup :=
        Multiset.nodup_of_le
          (Multiset.map_le_map (Finset.val_le_iff.mpr (Finset.filter_subset _ _)))
          hnodup_g
      refine multiset_eq_of_nodup_iff hnodup_u hnodup_I fun x ↦ ?_
      rw [Multiset.mem_map]
      constructor
      · intro hx
        have hx_g : x ∈ Finset.univ.val.map β_conj := Multiset.subset_of_le huC_roots_le hx
        obtain ⟨σ, _, rfl⟩ := Multiset.mem_map.mp hx_g
        exact ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ σ, hx⟩, rfl⟩
      · rintro ⟨σ, hσI, rfl⟩
        exact (Finset.mem_filter.mp hσI).2
    have huC_eq : uC = ∏ σ ∈ I, (X - C (β_conj σ)) := by
      rw [(IsAlgClosed.splits uC).eq_prod_roots_of_monic huC_monic, huC_roots_eq,
        Multiset.map_map]
      rfl
    have hI_card : I.card = u.natDegree := by
      have h1 := (IsAlgClosed.splits uC).natDegree_eq_card_roots
      rw [huC_roots_eq, Multiset.card_map, Finset.card_val, hu_monic.natDegree_map] at h1
      exact h1.symm
    have hI_ne : I.Nonempty := Finset.card_pos.mp (by omega)
    have hI_proper : I ≠ Finset.univ := fun heq ↦ by
      have hc : I.card = N := by rw [heq, Finset.card_univ, hN_eq_card]
      omega
    exact ⟨β₀, I, u, hβ₀_root, hI_ne, hI_proper, huC_eq⟩
  refine ⟨β, g, A_g, B_g, Δ_g, D₁, D_bad, P, hβ_int, hβ_top, hg_monic, hg_min, hg_prod,
    hg_abs_irr, hN_ge2, ?_, hΔg_ne, hbez_g, hD₁_ne, hD_bad_ne, ?_, hP_eq, hdvd_gProd, hspec_gal,
    hreducible_subset⟩
  · rw [Nat.card_eq_fintype_card]; exact hN_eq_card
  · intro t₀ hD0
    exact ⟨fun h0 ↦ hD0 (by simp [D_bad, h0]), fun h0 ↦ hD0 (by simp [D_bad, h0])⟩

end SpecializationCriterion

end PaperLib
