module

/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
public import PaperLib.FieldTheory.Separable.Regular

import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# Ostrowski–Bertini–Noether Good Reduction for Regular Monic Bivariate Polynomials

This module proves the quantitative degree bound for monic factorizations of bivariate polynomials
and the classical **Ostrowski–Bertini–Noether theorem** (via Hilbert's Nullstellensatz) for monic
bivariate integer polynomials `g : (ℤ[X])[X]`: if `g` is absolutely irreducible over `ℚ` (for
instance, when `g.genericRatFunc` is irreducible and defines a regular extension of `ℚ`), then for
all sufficiently large primes `p` (outside the prime divisors of an explicit positive integer `B`),
the reduction `g mod p ∈ (ZMod p)[X][X]` remains irreducible over `AlgebraicClosure (ZMod p)`,
and the function field `AdjoinRoot (g_p over RatFunc (ZMod p))` has exact constant field `ZMod p`.

## Main declarations

* `PaperLib.natDegree_coeff_dvd_le_of_monic`: if `g, u, v ∈ Ω[t][Y]` are monic with `g = u * v`
  and every `t`-coefficient of `g` has `natDegree ≤ M`, then every `t`-coefficient of `u` has
  `natDegree ≤ u.natDegree * M`.
* `PaperLib.isAbsolutelyIrreducible_monic_of_isRegularExtension`: if `g : (ℤ[X])[X]` is monic,
  irreducible over `RatFunc ℚ`, and `AdjoinRoot g_ℚ(t)` is a regular extension of `ℚ`, then `g`
  is irreducible in `(AlgebraicClosure ℚ)[X][X]`.
* `PaperLib.bertini_noether_exists_bound`: for any monic `g : (ℤ[X])[X]` irreducible in
  `(AlgebraicClosure ℚ)[X][X]`, there exists `B ≥ 1` such that for every prime `p ∤ B`, the
  reduction of `g` modulo `p` is irreducible in `(AlgebraicClosure (ZMod p))[X][X]`.
* `PaperLib.isIntegrallyClosedIn_adjoinRoot_of_irreducible_algClosure`: if a monic bivariate
  polynomial `h : k[X][X]` is irreducible in `(AlgebraicClosure k)[X][X]`, then `k` is integrally
  closed in `AdjoinRoot (h.map (algebraMap k[X] (RatFunc k)))`.

## References

* A. Ostrowski (1919), "Zur arithmetischen Theorie der algebraischen Größen", *Nachr. Ges. Wiss.
  Göttingen, Math.-Phys. Kl.* **1919**, 279–298;
* E. Noether (1922), "Ein algebraisches Kriterium für absolute Irreduzibilität", *Math. Ann.*
  **85**, 26–33 (DOI: `10.1007/BF01449600`);
* M. D. Fried and M. Jarden (2008), *Field Arithmetic*, 3rd ed., Ergebnisse der Mathematik und
  ihrer Grenzgebiete (3) **11**, Springer, Proposition 9.4.3 (DOI: `10.1007/978-3-540-77270-5`).
-/

public section

open Polynomial
open scoped TensorProduct

namespace PaperLib

/-! ### 1. Coefficient Degree Bound for Monic Bivariate Factorizations -/

section DegreeBound

/-- Given a bivariate polynomial `P ∈ Ω[t][Y]` of `Y`-degree `d` and an integer weight `M`, form
the shifted Laurent-scaled polynomial `∑_{j ≤ d} (s^{M (d - j)} P_j(s⁻¹)) W^j ∈ (RatFunc Ω)[W]`. -/
private noncomputable def scaledRevRatFunc {Ω : Type*} [Field Ω] (M d : ℕ) (P : Ω[X][X]) :
    (RatFunc Ω)[X] :=
  ∑ j ∈ Finset.range (d + 1),
    C ((RatFunc.X : RatFunc Ω) ^ (M * (d - j)) *
      Polynomial.aeval (RatFunc.X : RatFunc Ω)⁻¹ (P.coeff j)) * X ^ j

private lemma coeff_scaledRevRatFunc {Ω : Type*} [Field Ω] (M d : ℕ) (P : Ω[X][X]) (j : ℕ) :
    (scaledRevRatFunc M d P).coeff j =
      if j ≤ d then
        (RatFunc.X : RatFunc Ω) ^ (M * (d - j)) *
          Polynomial.aeval (RatFunc.X : RatFunc Ω)⁻¹ (P.coeff j)
      else 0 := by
  classical
  simp only [scaledRevRatFunc, finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one,
    mul_zero]
  by_cases hj : j ≤ d
  · simp only [hj, ↓reduceIte]
    rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hne; simp [Ne.symm hne]
    · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)) hnot
  · simp only [hj, ↓reduceIte]
    refine Finset.sum_eq_zero fun b hb ↦ ?_
    have : j ≠ b := by have := Finset.mem_range.mp hb; omega
    simp [this]

private lemma scaledRevRatFunc_monic {Ω : Type*} [Field Ω] (M : ℕ) {P : Ω[X][X]}
    (hP : P.Monic) : (scaledRevRatFunc M P.natDegree P).Monic := by
  have hlt : ∀ j ∈ Finset.range P.natDegree,
      (C ((RatFunc.X : RatFunc Ω) ^ (M * (P.natDegree - j)) *
        Polynomial.aeval (RatFunc.X : RatFunc Ω)⁻¹ (P.coeff j)) *
          (X : (RatFunc Ω)[X]) ^ j).degree <
        ((X : (RatFunc Ω)[X]) ^ P.natDegree).degree := fun j hj ↦ by
    rw [degree_X_pow]
    exact (degree_C_mul_X_pow_le j _).trans_lt
      (WithBot.coe_lt_coe.mpr (Finset.mem_range.mp hj))
  rw [scaledRevRatFunc, Finset.sum_range_succ, Nat.sub_self, mul_zero, pow_zero, one_mul,
    hP.coeff_natDegree, map_one, C_1, one_mul, add_comm]
  refine (monic_X_pow P.natDegree).add_of_left ?_
  have hbot : (⊥ : WithBot ℕ) < ((X : (RatFunc Ω)[X]) ^ P.natDegree).degree := by
    rw [degree_X_pow]; exact WithBot.bot_lt_coe _
  exact (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff hbot).mpr hlt)

private lemma scaledRevRatFunc_mul {Ω : Type*} [Field Ω] (M : ℕ) {u v : Ω[X][X]}
    (hu : u.Monic) (hv : v.Monic) :
    scaledRevRatFunc M (u * v).natDegree (u * v) =
      scaledRevRatFunc M u.natDegree u * scaledRevRatFunc M v.natDegree v := by
  have hdeg : (u * v).natDegree = u.natDegree + v.natDegree := hu.natDegree_mul hv
  ext k
  rw [coeff_scaledRevRatFunc, coeff_mul, hdeg]
  by_cases hk : k ≤ u.natDegree + v.natDegree
  · simp only [hk, ↓reduceIte, coeff_mul, map_sum, map_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ij hij ↦ ?_
    rw [coeff_scaledRevRatFunc, coeff_scaledRevRatFunc]
    have hsum : ij.1 + ij.2 = k := Finset.mem_antidiagonal.mp hij
    by_cases h1 : ij.1 ≤ u.natDegree
    · by_cases h2 : ij.2 ≤ v.natDegree
      · simp only [h1, h2, ↓reduceIte]
        have hexp : M * (u.natDegree + v.natDegree - k) =
            M * (u.natDegree - ij.1) + M * (v.natDegree - ij.2) := by
          rw [← mul_add]; congr 1; omega
        rw [hexp, pow_add]; ring
      · have hv0 : v.coeff ij.2 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
        simp [h1, h2, hv0]
    · have hu0 : u.coeff ij.1 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
      simp [h1, hu0]
  · simp only [hk, ↓reduceIte]
    rw [coeff_mul]
    exact (Finset.sum_eq_zero fun ij hij ↦ by
      have hsum : ij.1 + ij.2 = k := Finset.mem_antidiagonal.mp hij
      rw [coeff_scaledRevRatFunc, coeff_scaledRevRatFunc]
      by_cases h1 : ij.1 ≤ u.natDegree
      · have h2 : ¬ ij.2 ≤ v.natDegree := by omega
        simp [h1, h2]
      · simp [h1]).symm

private lemma aeval_inv_X_mul_pow_mem_range_iff {Ω : Type*} [Field Ω] (q : Ω[X]) (K : ℕ) :
    (∃ r : Ω[X], algebraMap Ω[X] (RatFunc Ω) r =
        (RatFunc.X : RatFunc Ω) ^ K * Polynomial.aeval (RatFunc.X : RatFunc Ω)⁻¹ q) ↔
      q.natDegree ≤ K := by
  have hXne : (RatFunc.X : RatFunc Ω) ≠ 0 := RatFunc.X_ne_zero
  constructor
  · rintro ⟨r, hr⟩
    by_contra hgt
    push Not at hgt
    set d : ℕ := q.natDegree
    have hq_ne : q ≠ 0 := fun h0 ↦ by simp [d, h0] at hgt
    have hd_pos : 0 < d := by omega
    let revQ : Ω[X] := ∑ i ∈ Finset.range (d + 1), C (q.coeff i) * X ^ (d - i)
    have hrev_map : algebraMap Ω[X] (RatFunc Ω) revQ =
        (RatFunc.X : RatFunc Ω) ^ d * Polynomial.aeval (RatFunc.X : RatFunc Ω)⁻¹ q := by
      rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_self d), Finset.mul_sum]
      simp only [revQ, map_sum, map_mul, map_pow, RatFunc.algebraMap_X,
        RatFunc.algebraMap_C]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi_le : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [Algebra.smul_def, inv_pow]
      have hpow : (RatFunc.X : RatFunc Ω) ^ d * ((RatFunc.X : RatFunc Ω) ^ i)⁻¹ =
          (RatFunc.X : RatFunc Ω) ^ (d - i) := by
        rw [← div_eq_mul_inv, div_eq_iff (pow_ne_zero i hXne), ← pow_add, Nat.sub_add_cancel hi_le]
      calc (RatFunc.C (q.coeff i) : RatFunc Ω) * (RatFunc.X : RatFunc Ω) ^ (d - i)
          = (RatFunc.C (q.coeff i) : RatFunc Ω) *
              ((RatFunc.X : RatFunc Ω) ^ d * ((RatFunc.X : RatFunc Ω) ^ i)⁻¹) := by rw [hpow]
        _ = (RatFunc.X : RatFunc Ω) ^ d *
              (algebraMap Ω (RatFunc Ω) (q.coeff i) * ((RatFunc.X : RatFunc Ω) ^ i)⁻¹) := by
            simp only [RatFunc.algebraMap_eq_C]; ring
    have heq_rf : algebraMap Ω[X] (RatFunc Ω) (X ^ (d - K) * r) =
        algebraMap Ω[X] (RatFunc Ω) revQ := by
      rw [map_mul, map_pow, RatFunc.algebraMap_X, hr, hrev_map, ← mul_assoc, ← pow_add,
        Nat.sub_add_cancel hgt.le]
    have heq_poly : X ^ (d - K) * r = revQ := RatFunc.algebraMap_injective Ω heq_rf
    have heval0 := congrArg (Polynomial.eval 0) heq_poly
    have hlhs0 : (X ^ (d - K) * r).eval 0 = 0 := by
      rw [eval_mul, eval_pow, eval_X, zero_pow (by omega), zero_mul]
    have hrhs0 : revQ.eval 0 = q.coeff d := by
      rw [show revQ.eval 0 = evalRingHom 0 revQ from rfl, map_sum]
      simp only [map_mul, map_pow, coe_evalRingHom, eval_C, eval_X]
      rw [Finset.sum_eq_single d]
      · simp
      · intro i hi hne
        have hi_lt : i < d := by have := Finset.mem_range.mp hi; omega
        rw [zero_pow (Nat.sub_ne_zero_of_lt hi_lt), mul_zero]
      · intro hd_not; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self d)) hd_not
    rw [hlhs0, hrhs0] at heval0
    exact (leadingCoeff_ne_zero.mpr hq_ne) heval0.symm
  · intro hle
    refine ⟨∑ i ∈ Finset.range (q.natDegree + 1), C (q.coeff i) * X ^ (K - i), ?_⟩
    rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_self q.natDegree), Finset.mul_sum]
    simp only [map_sum, map_mul, map_pow, RatFunc.algebraMap_X, RatFunc.algebraMap_C]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_le : i ≤ K := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)).trans hle
    rw [Algebra.smul_def, inv_pow]
    have hpow : (RatFunc.X : RatFunc Ω) ^ K * ((RatFunc.X : RatFunc Ω) ^ i)⁻¹ =
        (RatFunc.X : RatFunc Ω) ^ (K - i) := by
      rw [← div_eq_mul_inv, div_eq_iff (pow_ne_zero i hXne), ← pow_add, Nat.sub_add_cancel hi_le]
    calc (RatFunc.C (q.coeff i) : RatFunc Ω) * (RatFunc.X : RatFunc Ω) ^ (K - i)
        = (RatFunc.C (q.coeff i) : RatFunc Ω) *
            ((RatFunc.X : RatFunc Ω) ^ K * ((RatFunc.X : RatFunc Ω) ^ i)⁻¹) := by rw [hpow]
      _ = (RatFunc.X : RatFunc Ω) ^ K *
            (algebraMap Ω (RatFunc Ω) (q.coeff i) * ((RatFunc.X : RatFunc Ω) ^ i)⁻¹) := by
          simp only [RatFunc.algebraMap_eq_C]; ring

/-- **Coefficient degree bound for monic bivariate factorizations**: over any field `Ω`, if
`g, u, v ∈ Ω[t][Y]` are monic with `g = u * v` and every `t`-coefficient of `g` has
`natDegree ≤ M`, then every `t`-coefficient of `u` has `natDegree ≤ u.natDegree * M`. -/
theorem natDegree_coeff_dvd_le_of_monic {Ω : Type*} [Field Ω] {g u v : Ω[X][X]}
    (hg : g.Monic) (hu : u.Monic) (hv : v.Monic) (hfac : g = u * v)
    {M : ℕ} (hM : ∀ j, (g.coeff j).natDegree ≤ M) :
    ∀ j, (u.coeff j).natDegree ≤ u.natDegree * M := by
  have hG_coeff : ∀ j, ∃ r : Ω[X], algebraMap Ω[X] (RatFunc Ω) r =
      (scaledRevRatFunc M g.natDegree g).coeff j := fun j ↦ by
    rw [coeff_scaledRevRatFunc]
    split_ifs with hj
    · by_cases hlt : j < g.natDegree
      · refine (aeval_inv_X_mul_pow_mem_range_iff (g.coeff j) (M * (g.natDegree - j))).mpr ?_
        exact (hM j).trans (Nat.le_mul_of_pos_right M (by omega))
      · have heq : j = g.natDegree := by omega
        subst heq
        refine ⟨1, ?_⟩
        simp [hg.coeff_natDegree]
    · exact ⟨0, by simp⟩
  choose rG hrG using hG_coeff
  let G : Ω[X][X] := ∑ j ∈ Finset.range (g.natDegree + 1), C (rG j) * X ^ j
  have hG_map : G.map (algebraMap Ω[X] (RatFunc Ω)) = scaledRevRatFunc M g.natDegree g := by
    ext j
    rw [coeff_map]
    simp only [G, finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
    by_cases hj : j ≤ g.natDegree
    · rw [Finset.sum_eq_single j]
      · simp [hrG j]
      · intro b _ hne; simp [Ne.symm hne]
      · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)) hnot
    · have h0 : (∑ b ∈ Finset.range (g.natDegree + 1), if j = b then rG b else 0) = 0 :=
        Finset.sum_eq_zero fun b hb ↦ by
          have : j ≠ b := by have := Finset.mem_range.mp hb; omega
          simp [this]
      rw [h0, map_zero, coeff_scaledRevRatFunc]
      simp [hj]
  have hG_monic : G.Monic := by
    have hmon := scaledRevRatFunc_monic M hg
    rw [← hG_map] at hmon
    exact Polynomial.monic_of_injective (RatFunc.algebraMap_injective Ω) hmon
  have hdvd : scaledRevRatFunc M u.natDegree u ∣ G.map (algebraMap Ω[X] (RatFunc Ω)) := by
    rw [hG_map, hfac, scaledRevRatFunc_mul M hu hv]
    exact dvd_mul_right _ _
  obtain ⟨U, hU⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd (RatFunc Ω) hG_monic hdvd
  have hU_monic : (scaledRevRatFunc M u.natDegree u).Monic := scaledRevRatFunc_monic M hu
  rw [hU_monic.leadingCoeff, C_1, mul_one] at hU
  intro j
  by_cases hj : j ≤ u.natDegree
  · have hmem : ∃ r : Ω[X], algebraMap Ω[X] (RatFunc Ω) r =
        (RatFunc.X : RatFunc Ω) ^ (M * (u.natDegree - j)) *
          Polynomial.aeval (RatFunc.X : RatFunc Ω)⁻¹ (u.coeff j) := by
      refine ⟨U.coeff j, ?_⟩
      have hcj := congrArg (fun p : (RatFunc Ω)[X] ↦ p.coeff j) hU
      rw [coeff_map, coeff_scaledRevRatFunc] at hcj
      simp only [hj, ↓reduceIte] at hcj
      exact hcj
    have hle := (aeval_inv_X_mul_pow_mem_range_iff (u.coeff j) (M * (u.natDegree - j))).mp hmem
    exact hle.trans (by rw [mul_comm]; exact Nat.mul_le_mul_right M (Nat.sub_le _ _))
  · rw [coeff_eq_zero_of_natDegree_lt (by omega), natDegree_zero]
    exact Nat.zero_le _

end DegreeBound

/-! ### 2. Absolute Irreducibility from Regularity -/

section AbsoluteIrreducibility

/-- Canonical embedding `(ℤ[X])[X] → (K[X])[X]` for any field `K` (mapping coefficients via
`Int.castRingHom K`). -/
noncomputable def mapIntBivariate (K : Type*) [CommRing K] (g : (ℤ[X])[X]) : K[X][X] :=
  g.map (Polynomial.mapRingHom (Int.castRingHom K))

/-- Definitional unfolding of `PaperLib.mapIntBivariate`. -/
theorem mapIntBivariate_def (K : Type*) [CommRing K] (g : (ℤ[X])[X]) :
    mapIntBivariate K g = g.map (Polynomial.mapRingHom (Int.castRingHom K)) := by rfl

/-- Map `K[X][X]` to `(RatFunc K)[X]` via `algebraMap K[X] (RatFunc K)`. -/
noncomputable def bivariateToRatFunc {K : Type*} [Field K] (h : K[X][X]) : (RatFunc K)[X] :=
  h.map (algebraMap K[X] (RatFunc K))

/-- Definitional unfolding of `PaperLib.bivariateToRatFunc`. -/
theorem bivariateToRatFunc_def {K : Type*} [Field K] (h : K[X][X]) :
    bivariateToRatFunc h = h.map (algebraMap K[X] (RatFunc K)) := by rfl

lemma mapIntBivariate_monic (K : Type*) [CommRing K] {g : (ℤ[X])[X]} (hg : g.Monic) :
    (mapIntBivariate K g).Monic :=
  hg.map _

lemma natDegree_mapIntBivariate (K : Type*) [CommRing K] [Nontrivial K] {g : (ℤ[X])[X]}
    (hg : g.Monic) : (mapIntBivariate K g).natDegree = g.natDegree :=
  hg.natDegree_map _

lemma bivariateToRatFunc_monic {K : Type*} [Field K] {h : K[X][X]} (hh : h.Monic) :
    (bivariateToRatFunc h).Monic :=
  hh.map _

lemma natDegree_bivariateToRatFunc {K : Type*} [Field K] {h : K[X][X]} (hh : h.Monic) :
    (bivariateToRatFunc h).natDegree = h.natDegree :=
  hh.natDegree_map _

lemma bivariateToRatFunc_mapIntBivariate_rat (g : (ℤ[X])[X]) :
    bivariateToRatFunc (mapIntBivariate ℚ g) =
      g.map ((algebraMap ℚ[X] (RatFunc ℚ)).comp (Polynomial.mapRingHom (algebraMap ℤ ℚ))) := by
  simp only [bivariateToRatFunc, mapIntBivariate, Polynomial.map_map]
  rfl

/-- Auxiliary `k`-linear independence of `{t^i y^j : i : ℕ, j : Fin N}` in `AdjoinRoot g`, stated
explicitly via `algebraMap k (RatFunc k)` to avoid `Algebra ℚ` diamond issues. -/
private lemma linearIndependent_X_pow_mul_root_pow {k : Type*} [Field k] {g : (RatFunc k)[X]}
    (hg_monic : g.Monic) (hg_irr : Irreducible g)
    (s : Finset (ℕ × Fin g.natDegree)) (c : ℕ × Fin g.natDegree → k)
    (hc : ∑ q ∈ s,
      algebraMap (RatFunc k) (AdjoinRoot g)
          (algebraMap k (RatFunc k) (c q) * (RatFunc.X : RatFunc k) ^ q.1) *
        (AdjoinRoot.root g) ^ (q.2 : ℕ) = 0) :
    ∀ p ∈ s, c p = 0 := by
  classical
  have _ : Fact (Irreducible g) := ⟨hg_irr⟩
  intro p hp
  have hreorg :
      ∑ j : Fin g.natDegree,
        algebraMap (RatFunc k) (AdjoinRoot g)
          (∑ i ∈ s.image Prod.fst,
            if (i, j) ∈ s then algebraMap k (RatFunc k) (c (i, j)) * (RatFunc.X : RatFunc k) ^ i
            else 0) *
          (AdjoinRoot.root g) ^ (j : ℕ) = 0 := by
    have h1 : ∀ j : Fin g.natDegree,
        algebraMap (RatFunc k) (AdjoinRoot g)
          (∑ i ∈ s.image Prod.fst,
            if (i, j) ∈ s then algebraMap k (RatFunc k) (c (i, j)) * (RatFunc.X : RatFunc k) ^ i
            else 0) * (AdjoinRoot.root g) ^ (j : ℕ) =
        ∑ i ∈ s.image Prod.fst,
          if (i, j) ∈ s then
            algebraMap (RatFunc k) (AdjoinRoot g)
                (algebraMap k (RatFunc k) (c (i, j)) * (RatFunc.X : RatFunc k) ^ i) *
              (AdjoinRoot.root g) ^ (j : ℕ)
          else 0 := fun j ↦ by
      rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs <;> simp
    simp_rw [h1]
    rw [Finset.sum_comm]
    have h2 : ∑ i ∈ s.image Prod.fst, ∑ j : Fin g.natDegree,
          (if (i, j) ∈ s then
            algebraMap (RatFunc k) (AdjoinRoot g)
                (algebraMap k (RatFunc k) (c (i, j)) * (RatFunc.X : RatFunc k) ^ i) *
              (AdjoinRoot.root g) ^ (j : ℕ)
          else 0) =
        ∑ q ∈ s, algebraMap (RatFunc k) (AdjoinRoot g)
            (algebraMap k (RatFunc k) (c q) * (RatFunc.X : RatFunc k) ^ q.1) *
          (AdjoinRoot.root g) ^ (q.2 : ℕ) := by
      rw [← Finset.sum_product']
      rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr fun q hq ↦
        Finset.mem_product.mpr ⟨Finset.mem_image_of_mem Prod.fst hq, Finset.mem_univ _⟩]
    rw [h2, hc]
  let pb := AdjoinRoot.powerBasis' hg_monic
  have hli_pb : LinearIndependent (RatFunc k)
      (fun j : Fin g.natDegree ↦ (AdjoinRoot.root g) ^ (j : ℕ)) := by
    convert pb.basis.linearIndependent.comp
      (finCongr (AdjoinRoot.powerBasis'_dim hg_monic).symm) (Equiv.injective _)
    simp [pb]
  have hcoeff_rf : ∀ j : Fin g.natDegree,
      ∑ i ∈ s.image Prod.fst,
        (if (i, j) ∈ s then algebraMap k (RatFunc k) (c (i, j)) * (RatFunc.X : RatFunc k) ^ i
         else 0) = 0 := by
    intro j
    exact (Fintype.linearIndependent_iff.mp hli_pb)
      (fun j' ↦ ∑ i ∈ s.image Prod.fst,
        if (i, j') ∈ s then algebraMap k (RatFunc k) (c (i, j')) * (RatFunc.X : RatFunc k) ^ i
        else 0)
      (by
        simp only [Algebra.smul_def]
        exact hreorg) j
  have hpoly_zero :
      (∑ i ∈ s.image Prod.fst,
        if (i, p.2) ∈ s then C (c (i, p.2)) * (X : k[X]) ^ i else 0) = 0 := by
    apply RatFunc.algebraMap_injective k
    rw [map_zero, map_sum]
    convert hcoeff_rf p.2 using 2 with i hi
    split_ifs
    · rw [map_mul, map_pow, RatFunc.algebraMap_X, RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C]
    · simp
  have hcp := congrArg (fun q : k[X] ↦ q.coeff p.1) hpoly_zero
  simp only [coeff_zero, finsetSum_coeff] at hcp
  have hcp' : ∑ i ∈ s.image Prod.fst,
      (if (i, p.2) ∈ s then C (c (i, p.2)) * (X : k[X]) ^ i else 0).coeff p.1 = c p := by
    rw [Finset.sum_eq_single p.1]
    · simp [hp]
    · intro i _ hne
      split_ifs
      · rw [coeff_C_mul, coeff_X_pow]
        simp [Ne.symm hne]
      · simp
    · intro hnot; exact absurd (Finset.mem_image_of_mem Prod.fst hp) hnot
  rw [hcp'] at hcp
  exact hcp

/-- Base change of linear independence along `ℚ → K` into `K ⊗[ℚ] E`. -/
private lemma linearIndependent_one_tmul {K E ι : Type*} [Field K] [Field E] [Algebra ℚ K]
    [Algebra ℚ E] {v : ι → E} (hv : LinearIndependent ℚ v) :
    LinearIndependent K (fun i ↦ (1 : K) ⊗ₜ[ℚ] v i) := by
  classical
  rw [linearIndependent_iff']
  intro s c hc i hi
  let S : Submodule ℚ E := Submodule.span ℚ (Set.range v)
  obtain ⟨T, hST⟩ := Submodule.exists_isCompl S
  let proj : E →ₗ[ℚ] S := S.projectionOnto T hST
  let bS : Module.Basis ι ℚ S := Module.Basis.span hv
  let coord : E →ₗ[ℚ] ℚ := (bS.coord i).comp proj
  have hcoord : ∀ j : ι, coord (v j) = if j = i then 1 else 0 := fun j ↦ by
    have hmem : v j ∈ S := Submodule.subset_span ⟨j, rfl⟩
    have hproj : proj (v j) = ⟨v j, hmem⟩ := Submodule.projectionOnto_apply_left hST ⟨v j, hmem⟩
    have hbj : bS j = ⟨v j, hmem⟩ := Module.Basis.span_apply hv j
    change bS.coord i (proj (v j)) = _
    rw [hproj, ← hbj, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
  let Φ : K ⊗[ℚ] E →ₗ[ℚ] K := (TensorProduct.rid ℚ K).toLinearMap.comp
    (LinearMap.lTensor K coord)
  have hΦ_apply : ∀ (a : K) (x : E), Φ (a ⊗ₜ[ℚ] x) = a * algebraMap ℚ K (coord x) := fun a x ↦ by
    change TensorProduct.rid ℚ K (a ⊗ₜ[ℚ] coord x) = _
    rw [TensorProduct.rid_tmul, Algebra.smul_def, mul_comm]
  have h0 := congrArg Φ hc
  rw [map_zero, map_sum] at h0
  have hsum : ∑ j ∈ s, Φ (c j • ((1 : K) ⊗ₜ[ℚ] v j)) = c i := by
    rw [Finset.sum_eq_single i]
    · rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one, hΦ_apply, hcoord i]
      simp
    · intro j _ hne
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one, hΦ_apply, hcoord j]
      simp [hne]
    · intro hnot; exact absurd hi hnot
  rw [hsum] at h0
  exact h0

/-- **Absolute irreducibility from geometric regularity**: if `g : (ℤ[X])[X]` is monic,
`g_ℚ(t) := bivariateToRatFunc (mapIntBivariate ℚ g)` is irreducible over `RatFunc ℚ`, and
`AdjoinRoot g_ℚ(t)` is a regular extension of `ℚ`, then `mapIntBivariate (AlgebraicClosure ℚ) g`
is irreducible in `(AlgebraicClosure ℚ)[X][X]`. -/
theorem isAbsolutelyIrreducible_monic_of_isRegularExtension {g : (ℤ[X])[X]}
    (hg_monic : g.Monic)
    [hg_irr_fact : Fact (Irreducible (bivariateToRatFunc (mapIntBivariate ℚ g)))]
    (hreg : Algebra.IsRegularExtension ℚ
      (AdjoinRoot (bivariateToRatFunc (mapIntBivariate ℚ g)))) :
    Irreducible (mapIntBivariate (AlgebraicClosure ℚ) g) := by
  have hg_irr : Irreducible (bivariateToRatFunc (mapIntBivariate ℚ g)) := hg_irr_fact.out
  let gQ : (RatFunc ℚ)[X] := bivariateToRatFunc (mapIntBivariate ℚ g)
  let E := AdjoinRoot gQ
  let K := AlgebraicClosure ℚ
  have _ : Algebra.IsRegularExtension ℚ E := hreg
  have _ : IsDomain (K ⊗[ℚ] E) := Algebra.IsRegularExtension.isDomain_tensorProduct' K
  have hgK_monic : (mapIntBivariate K g).Monic := mapIntBivariate_monic K hg_monic
  have hgK_deg : (mapIntBivariate K g).natDegree = gQ.natDegree := by
    rw [natDegree_mapIntBivariate K hg_monic,
      natDegree_bivariateToRatFunc (mapIntBivariate_monic ℚ hg_monic),
      natDegree_mapIntBivariate ℚ hg_monic]
  have hgQ_monic : gQ.Monic := bivariateToRatFunc_monic (mapIntBivariate_monic ℚ hg_monic)
  have hgQ_deg_pos : 0 < gQ.natDegree := by
    have hne : gQ.natDegree ≠ 0 := fun h0 ↦
      hg_irr.not_isUnit (isUnit_iff_degree_eq_zero.mpr (by
        rw [degree_eq_natDegree hg_irr.ne_zero, h0]; rfl))
    omega
  -- Construct `ψ : K[X][X] →+* K ⊗[ℚ] E` sending `c ∈ K ↦ c ⊗ 1`, `t ↦ 1 ⊗ t`, `Y ↦ 1 ⊗ y`.
  let ιK : K →+* K ⊗[ℚ] E := Algebra.TensorProduct.includeLeftRingHom
  let tE : E := algebraMap (RatFunc ℚ) E RatFunc.X
  let yE : E := AdjoinRoot.root gQ
  let ψ1 : K[X] →+* K ⊗[ℚ] E := Polynomial.eval₂RingHom ιK ((1 : K) ⊗ₜ[ℚ] tE)
  let ψ : K[X][X] →+* K ⊗[ℚ] E := Polynomial.eval₂RingHom ψ1 ((1 : K) ⊗ₜ[ℚ] yE)
  have htmul_pow : ∀ (x : E) (n : ℕ), ((1 : K) ⊗ₜ[ℚ] x) ^ n = (1 : K) ⊗ₜ[ℚ] (x ^ n) := by
    intro x n
    induction n with
    | zero => simp [Algebra.TensorProduct.one_def]
    | succ m hm => rw [pow_succ, hm, Algebra.TensorProduct.tmul_mul_tmul, one_mul, pow_succ]
  have hψ1_int : ∀ a : ℤ[X],
      ψ1 (a.map (Int.castRingHom K)) =
        (1 : K) ⊗ₜ[ℚ]
          (algebraMap (RatFunc ℚ) E (algebraMap ℚ[X] (RatFunc ℚ) (a.map (Int.castRingHom ℚ)))) := by
    intro a
    induction a using Polynomial.induction_on' with
    | add p q hp hq =>
      simp only [Polynomial.map_add, map_add, hp, hq, TensorProduct.tmul_add]
    | monomial n c =>
      rw [Polynomial.map_monomial, Polynomial.map_monomial]
      have hι : ιK (c : K) = ((c : ℚ) • (1 : K)) ⊗ₜ[ℚ] (1 : E) := by
        change (c : K) ⊗ₜ[ℚ] (1 : E) = ((c : ℚ) • (1 : K)) ⊗ₜ[ℚ] (1 : E)
        simp [Algebra.smul_def]
      rw [show (monomial n (Int.castRingHom K c)) = C (c : K) * X ^ n by
          rw [C_mul_X_pow_eq_monomial]; rfl,
        map_mul, map_pow, show ψ1 (C (c : K)) = ιK (c : K) from eval₂_C _ _,
        show ψ1 X = (1 : K) ⊗ₜ[ℚ] tE from eval₂_X _ _, hι, htmul_pow,
        Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, TensorProduct.smul_tmul,
        Algebra.smul_def]
      congr 1
      rw [show (monomial n (Int.castRingHom ℚ c)) = C (c : ℚ) * X ^ n by
          rw [C_mul_X_pow_eq_monomial]; rfl,
        map_mul, map_pow, RatFunc.algebraMap_X, RatFunc.algebraMap_C, map_mul, map_pow]
      congr 1
      change (algebraMap ℚ E) (c : ℚ) =
        ((algebraMap (RatFunc ℚ) E).comp
          ((algebraMap ℚ[X] (RatFunc ℚ)).comp Polynomial.C)) (c : ℚ)
      exact RingHom.congr_fun (Subsingleton.elim _ _) (c : ℚ)
  have hψ_g : ψ (mapIntBivariate K g) = 0 := by
    have hsum : ψ (mapIntBivariate K g) = (1 : K) ⊗ₜ[ℚ] (Polynomial.aeval yE gQ) := by
      rw [mapIntBivariate, g.as_sum_range' (g.natDegree + 1) (Nat.lt_succ_self _),
        Polynomial.map_sum, map_sum, Polynomial.aeval_eq_sum_range' (n := g.natDegree + 1)
          (by rw [← hgK_deg, natDegree_mapIntBivariate K hg_monic]; exact Nat.lt_succ_self _)]
      rw [TensorProduct.tmul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Polynomial.map_monomial,
        show monomial j ((Polynomial.mapRingHom (Int.castRingHom K)) (g.coeff j)) =
          C ((g.coeff j).map (Int.castRingHom K)) * X ^ j from (C_mul_X_pow_eq_monomial).symm,
        map_mul, map_pow, show ψ (C ((g.coeff j).map (Int.castRingHom K))) =
          ψ1 ((g.coeff j).map (Int.castRingHom K)) from eval₂_C _ _,
        show ψ X = (1 : K) ⊗ₜ[ℚ] yE from eval₂_X _ _, hψ1_int, htmul_pow,
        Algebra.TensorProduct.tmul_mul_tmul, one_mul]
      congr 1
      rw [Algebra.smul_def]
      congr 1
      simp only [gQ, bivariateToRatFunc, mapIntBivariate, coeff_map]
      rfl
    rw [hsum, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self, TensorProduct.tmul_zero]
  have hli_Q : LinearIndependent ℚ
      (fun p : ℕ × Fin gQ.natDegree ↦
        algebraMap (RatFunc ℚ) E ((RatFunc.X : RatFunc ℚ) ^ p.1) * yE ^ (p.2 : ℕ)) := by
    rw [linearIndependent_iff']
    intro s c hc
    refine linearIndependent_X_pow_mul_root_pow hgQ_monic hg_irr s c ?_
    convert hc using 2 with q
    rw [map_mul, Algebra.smul_def, mul_assoc]
    congr 1
    change ((algebraMap (RatFunc ℚ) E).comp _) (c q) = (algebraMap ℚ E) (c q)
    exact RingHom.congr_fun (Subsingleton.elim _ _) (c q)
  have hli_K : LinearIndependent K
      (fun p : ℕ × Fin gQ.natDegree ↦
        (1 : K) ⊗ₜ[ℚ] (algebraMap (RatFunc ℚ) E ((RatFunc.X : RatFunc ℚ) ^ p.1) *
          yE ^ (p.2 : ℕ))) :=
    linearIndependent_one_tmul hli_Q
  have hψ_inj_lt : ∀ u : K[X][X], u.natDegree < gQ.natDegree → ψ u = 0 → u = 0 := by
    intro u hu_deg hu_zero
    let M : ℕ := (Finset.range gQ.natDegree).sup (fun j ↦ (u.coeff j).natDegree)
    let S : Finset (ℕ × Fin gQ.natDegree) := Finset.range (M + 1) ×ˢ Finset.univ
    have hψ_expand : ψ u = ∑ p ∈ S, ((u.coeff p.2.1).coeff p.1) •
        ((1 : K) ⊗ₜ[ℚ] (algebraMap (RatFunc ℚ) E ((RatFunc.X : RatFunc ℚ) ^ p.1) *
          yE ^ (p.2 : ℕ))) := by
      have hu_sum : u = ∑ j : Fin gQ.natDegree, C (u.coeff j.1) * X ^ j.1 := by
        apply AddMonoidAlgebra.ext
        apply Finsupp.ext
        intro j
        rw [finsetSum_coeff]
        by_cases hj : j < gQ.natDegree
        · rw [Finset.sum_eq_single ⟨j, hj⟩]
          · simp
          · intro b _ hne
            have hne' : b.1 ≠ j := fun h ↦ hne (Fin.ext h)
            rw [coeff_C_mul, coeff_X_pow]
            simp [Ne.symm hne']
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
          symm
          refine Finset.sum_eq_zero fun b _ ↦ ?_
          have hne : b.1 ≠ j := by omega
          rw [coeff_C_mul, coeff_X_pow]
          simp [Ne.symm hne]
      conv_lhs => rw [hu_sum]
      rw [map_sum, Finset.sum_product_right]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hjM : (u.coeff j.1).natDegree ≤ M :=
        Finset.le_sup (f := fun j ↦ (u.coeff j).natDegree) (Finset.mem_range.mpr j.2)
      have hcoeff_sum : u.coeff j.1 =
          ∑ i ∈ Finset.range (M + 1), C ((u.coeff j.1).coeff i) * X ^ i := by
        conv_lhs => rw [(u.coeff j.1).as_sum_range' (M + 1) (Nat.lt_succ_of_le hjM)]
        refine Finset.sum_congr rfl fun i _ ↦ (C_mul_X_pow_eq_monomial).symm
      rw [map_mul, map_pow, show ψ (C (u.coeff j.1)) = ψ1 (u.coeff j.1) from eval₂_C _ _,
        show ψ X = (1 : K) ⊗ₜ[ℚ] yE from eval₂_X _ _]
      conv_lhs => rw [hcoeff_sum]
      rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_mul, map_pow,
        show ψ1 (C ((u.coeff j.1).coeff i)) = ιK ((u.coeff j.1).coeff i) from eval₂_C _ _,
        show ψ1 X = (1 : K) ⊗ₜ[ℚ] tE from eval₂_X _ _, htmul_pow, htmul_pow,
        show ιK ((u.coeff j.1).coeff i) = ((u.coeff j.1).coeff i) ⊗ₜ[ℚ] (1 : E) from rfl,
        Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
        mul_one, mul_one, one_mul, map_pow, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [hψ_expand] at hu_zero
    have hcoeff0 := (linearIndependent_iff'.mp hli_K) S (fun p ↦ (u.coeff p.2.1).coeff p.1) hu_zero
    ext j i
    by_cases hj : j < gQ.natDegree
    · by_cases hi : i ≤ M
      · exact hcoeff0 (i, ⟨j, hj⟩) (Finset.mem_product.mpr
          ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hi), Finset.mem_univ _⟩)
      · have hjM : (u.coeff j).natDegree ≤ M :=
          Finset.le_sup (f := fun j ↦ (u.coeff j).natDegree) (Finset.mem_range.mpr hj)
        exact coeff_eq_zero_of_natDegree_lt (by omega)
    · have hj_gt : u.natDegree < j := by omega
      simp [coeff_eq_zero_of_natDegree_lt hj_gt]
  -- Deduce irreducibility of `mapIntBivariate K g` in `K[X][X]`.
  rw [irreducible_iff]
  refine ⟨?_, fun a b hab ↦ ?_⟩
  · intro hu
    have hdeg0 : (mapIntBivariate K g).natDegree = 0 := natDegree_eq_zero_of_isUnit hu
    omega
  · have ha_ne : a ≠ 0 := fun h0 ↦ hgK_monic.ne_zero (by rw [hab, h0, zero_mul])
    have hb_ne : b ≠ 0 := fun h0 ↦ hgK_monic.ne_zero (by rw [hab, h0, mul_zero])
    have hdeg_sum : a.natDegree + b.natDegree = gQ.natDegree := by
      rw [← natDegree_mul ha_ne hb_ne, ← hab, hgK_deg]
    by_cases ha0 : a.natDegree = 0
    · left
      have hlc : a.leadingCoeff * b.leadingCoeff = 1 := by
        rw [← leadingCoeff_mul, ← hab, hgK_monic.leadingCoeff]
      have hunit_lc : IsUnit a.leadingCoeff := isUnit_iff_exists_inv.mpr ⟨_, hlc⟩
      rw [eq_C_of_natDegree_eq_zero ha0]
      exact (isUnit_C.mpr (by simpa [leadingCoeff, ha0] using hunit_lc))
    · by_cases hb0 : b.natDegree = 0
      · right
        have hlc : a.leadingCoeff * b.leadingCoeff = 1 := by
          rw [← leadingCoeff_mul, ← hab, hgK_monic.leadingCoeff]
        have hunit_lc : IsUnit b.leadingCoeff := isUnit_iff_exists_inv'.mpr ⟨_, hlc⟩
        rw [eq_C_of_natDegree_eq_zero hb0]
        exact (isUnit_C.mpr (by simpa [leadingCoeff, hb0] using hunit_lc))
      · exfalso
        have hmul0 : ψ a * ψ b = 0 := by rw [← map_mul, ← hab, hψ_g]
        rcases mul_eq_zero.mp hmul0 with ha_z | hb_z
        · exact ha_ne (hψ_inj_lt a (by omega) ha_z)
        · exact hb_ne (hψ_inj_lt b (by omega) hb_z)

end AbsoluteIrreducibility

/-! ### 3. Ostrowski–Bertini–Noether Theorem via Hilbert's Nullstellensatz -/

section BertiniNoether

/-- Index type for the unknown `t`-coefficients of a monic factorization `g = u * v` of degrees
`k` and `N - k` with `t`-degree bound `D`. -/
private abbrev FactorVar (k N D : ℕ) :=
  (Fin k × Fin (D + 1)) ⊕ (Fin (N - k) × Fin (D + 1))

/-- Generic bivariate polynomial over `MvPolynomial (FactorVar k N D) ℤ` representing `u`. -/
private noncomputable def genericLeftFactor (k N D : ℕ) :
    (MvPolynomial (FactorVar k N D) ℤ)[X][X] :=
  X ^ k + ∑ j : Fin k, C (∑ i : Fin (D + 1),
    C (MvPolynomial.X (Sum.inl (j, i))) * X ^ i.1) * X ^ j.1

/-- Generic bivariate polynomial over `MvPolynomial (FactorVar k N D) ℤ` representing `v`. -/
private noncomputable def genericRightFactor (k N D : ℕ) :
    (MvPolynomial (FactorVar k N D) ℤ)[X][X] :=
  X ^ (N - k) + ∑ j : Fin (N - k), C (∑ i : Fin (D + 1),
    C (MvPolynomial.X (Sum.inr (j, i))) * X ^ i.1) * X ^ j.1

private lemma eval_genericLeftFactor {R : Type*} [CommRing R] (k N D : ℕ)
    (x : FactorVar k N D → R) :
    (genericLeftFactor k N D).map
        (Polynomial.mapRingHom (MvPolynomial.eval₂Hom (Int.castRingHom R) x)) =
      X ^ k + ∑ j : Fin k, C (∑ i : Fin (D + 1), C (x (Sum.inl (j, i))) * X ^ i.1) * X ^ j.1 := by
  simp only [genericLeftFactor, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, Polynomial.coe_mapRingHom]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  simp only [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X]

private lemma eval_genericRightFactor {R : Type*} [CommRing R] (k N D : ℕ)
    (x : FactorVar k N D → R) :
    (genericRightFactor k N D).map
        (Polynomial.mapRingHom (MvPolynomial.eval₂Hom (Int.castRingHom R) x)) =
      X ^ (N - k) + ∑ j : Fin (N - k),
        C (∑ i : Fin (D + 1), C (x (Sum.inr (j, i))) * X ^ i.1) * X ^ j.1 := by
  simp only [genericRightFactor, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, Polynomial.coe_mapRingHom]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  simp only [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X]

/-- Coefficient-matching equations over `ℤ` for `u * v - g = 0` at degree split `(k, N - k)` with
`t`-degree bound `D`. -/
private noncomputable def factorEquation (g : (ℤ[X])[X]) (k N D : ℕ) (j i : ℕ) :
    MvPolynomial (FactorVar k N D) ℤ :=
  (((genericLeftFactor k N D * genericRightFactor k N D) -
    g.map (Polynomial.mapRingHom MvPolynomial.C)).coeff j).coeff i

private lemma eval₂_factorEquation {R : Type*} [CommRing R] (g : (ℤ[X])[X]) (k N D : ℕ)
    (x : FactorVar k N D → R) (j i : ℕ) :
    MvPolynomial.eval₂ (Int.castRingHom R) x (factorEquation g k N D j i) =
      ((((genericLeftFactor k N D).map
          (Polynomial.mapRingHom (MvPolynomial.eval₂Hom (Int.castRingHom R) x)) *
        (genericRightFactor k N D).map
          (Polynomial.mapRingHom (MvPolynomial.eval₂Hom (Int.castRingHom R) x))) -
        mapIntBivariate R g).coeff j).coeff i := by
  let φ := MvPolynomial.eval₂Hom (Int.castRingHom R) x
  have hmap_g :
      (g.map (Polynomial.mapRingHom MvPolynomial.C)).map (Polynomial.mapRingHom φ) =
        mapIntBivariate R g := by
    rw [Polynomial.map_map, mapIntBivariate]
    congr 1
    ext c <;> simp [φ]
  have h1 : ∀ P : (MvPolynomial (FactorVar k N D) ℤ)[X][X],
      φ ((P.coeff j).coeff i) = ((P.map (Polynomial.mapRingHom φ)).coeff j).coeff i := fun P ↦ by
    rw [coeff_map, Polynomial.coe_mapRingHom, coeff_map]
  have h2 := h1 (genericLeftFactor k N D * genericRightFactor k N D -
    g.map (Polynomial.mapRingHom MvPolynomial.C))
  rw [Polynomial.map_sub, Polynomial.map_mul, hmap_g] at h2
  exact h2

/-- Fixed-degree Ostrowski–Bertini–Noether bound: if `mapIntBivariate (AlgebraicClosure ℚ) g`
admits no monic factorization of degrees `(k, N - k)` with `t`-degrees `≤ D`, then there exists
`m ≥ 1` such that for every field `Ω` of characteristic not dividing `m`, `mapIntBivariate Ω g`
likewise admits no such factorization. -/
private lemma exists_nat_pos_no_factor_of_deg {g : (ℤ[X])[X]}
    (k N D : ℕ)
    (hno : ∀ x : FactorVar k N D → AlgebraicClosure ℚ,
      ∃ j i : ℕ, MvPolynomial.eval₂ (Int.castRingHom (AlgebraicClosure ℚ)) x
        (factorEquation g k N D j i) ≠ 0) :
    ∃ m : ℕ, 0 < m ∧ ∀ (Ω : Type) [Field Ω], ((m : Ω) ≠ 0) →
      ∀ x : FactorVar k N D → Ω,
        ∃ j i : ℕ, MvPolynomial.eval₂ (Int.castRingHom Ω) x
          (factorEquation g k N D j i) ≠ 0 := by
  classical
  let eqQ : ℕ × ℕ → MvPolynomial (FactorVar k N D) ℚ :=
    fun p ↦ MvPolynomial.map (Int.castRingHom ℚ) (factorEquation g k N D p.1 p.2)
  let IQ : Ideal (MvPolynomial (FactorVar k N D) ℚ) := Ideal.span (Set.range eqQ)
  have hzero_empty : MvPolynomial.zeroLocus (AlgebraicClosure ℚ) IQ = ∅ := by
    ext x
    simp only [Set.mem_empty_iff_false, iff_false, MvPolynomial.mem_zeroLocus_iff]
    intro hx
    obtain ⟨j, i, hne⟩ := hno x
    have hmem : eqQ (j, i) ∈ IQ := Ideal.subset_span ⟨(j, i), rfl⟩
    have h0 := hx (eqQ (j, i)) hmem
    have haeval : MvPolynomial.aeval x (eqQ (j, i)) =
        MvPolynomial.eval₂ (Int.castRingHom (AlgebraicClosure ℚ)) x
          (factorEquation g k N D j i) := by
      simp only [eqQ, MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
      congr 1
    exact hne (haeval ▸ h0)
  have h1_rad : (1 : MvPolynomial (FactorVar k N D) ℚ) ∈ IQ.radical := by
    rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := AlgebraicClosure ℚ) IQ,
      hzero_empty]
    simp [MvPolynomial.vanishingIdeal]
  have h1_mem : (1 : MvPolynomial (FactorVar k N D) ℚ) ∈ IQ := by
    rcases h1_rad with ⟨n, hn⟩
    simpa only [one_pow] using hn
  obtain ⟨c, hsum⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp h1_mem
  let denoms (p : ℕ × ℕ) : ℕ := ∏ d ∈ (c p).support, ((c p).coeff d).den
  let m : ℕ := ∏ p ∈ c.support, denoms p
  have hm_pos : 0 < m := Finset.prod_pos fun p _ ↦
    Finset.prod_pos fun d _ ↦ Rat.den_pos _
  have hclear : ∀ p ∈ c.support, ∃ qZ : MvPolynomial (FactorVar k N D) ℤ,
      MvPolynomial.map (Int.castRingHom ℚ) qZ =
        (m : MvPolynomial (FactorVar k N D) ℚ) * c p := by
    intro p hp
    have hdiv : ∀ d ∈ (c p).support, (((c p).coeff d).den : ℕ) ∣ m := fun d hd ↦
      dvd_trans (Finset.dvd_prod_of_mem (fun d ↦ ((c p).coeff d).den) hd)
        (Finset.dvd_prod_of_mem denoms hp)
    refine ⟨∑ d ∈ (c p).support,
      MvPolynomial.monomial d
        (((c p).coeff d).num * ((m / ((c p).coeff d).den : ℕ) : ℤ)), ?_⟩
    rw [map_sum]
    have hcp : c p = ∑ d ∈ (c p).support, MvPolynomial.monomial d ((c p).coeff d) :=
      (c p).as_sum
    conv_rhs => rw [hcp, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    rw [MvPolynomial.map_monomial,
      show (m : MvPolynomial (FactorVar k N D) ℚ) = MvPolynomial.C (m : ℚ) by simp,
      MvPolynomial.C_mul_monomial]
    congr 1
    have hd_pos : (((c p).coeff d).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Rat.den_pos _).ne'
    have hdm : ((m / ((c p).coeff d).den : ℕ) : ℚ) * (((c p).coeff d).den : ℚ) = (m : ℚ) := by
      exact_mod_cast Nat.div_mul_cancel (hdiv d hd)
    simp only [Int.coe_castRingHom, Int.cast_mul, Int.cast_natCast]
    conv_rhs => rw [← Rat.num_div_den ((c p).coeff d)]
    field_simp [hd_pos]
    rw [← hdm]; ring
  choose qZ hqZ using hclear
  have hcomb_Z : (m : MvPolynomial (FactorVar k N D) ℤ) =
      ∑ p ∈ c.support.attach, qZ p.1 p.2 * factorEquation g k N D p.1.1 p.1.2 := by
    apply MvPolynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
    rw [map_natCast, map_sum]
    have h1 : ∑ p ∈ c.support.attach,
        MvPolynomial.map (Int.castRingHom ℚ)
          (qZ p.1 p.2 * factorEquation g k N D p.1.1 p.1.2) =
        ∑ p ∈ c.support.attach, (m : MvPolynomial (FactorVar k N D) ℚ) * (c p.1 * eqQ p.1) := by
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [map_mul, hqZ p.1 p.2, mul_assoc]
    rw [h1, ← Finset.mul_sum, Finset.sum_attach c.support (fun p ↦ c p * eqQ p)]
    have hsum' : ∑ p ∈ c.support, c p * eqQ p = 1 := by
      simpa only [Finsupp.sum, smul_eq_mul] using hsum
    rw [hsum', mul_one]
  refine ⟨m, hm_pos, fun Ω _ hmΩ x ↦ ?_⟩
  by_contra hall
  push Not at hall
  have heval := congrArg (MvPolynomial.eval₂ (Int.castRingHom Ω) x) hcomb_Z
  simp only [MvPolynomial.eval₂_natCast, MvPolynomial.eval₂_sum, MvPolynomial.eval₂_mul] at heval
  have hrhs : ∑ p ∈ c.support.attach,
      MvPolynomial.eval₂ (Int.castRingHom Ω) x (qZ p.1 p.2) *
        MvPolynomial.eval₂ (Int.castRingHom Ω) x (factorEquation g k N D p.1.1 p.1.2) = 0 :=
    Finset.sum_eq_zero fun p _ ↦ by rw [hall, mul_zero]
  rw [hrhs] at heval
  exact hmΩ heval

/-- **Ostrowski–Bertini–Noether theorem**: for any monic bivariate integer polynomial
`g : (ℤ[X])[X]` that is irreducible in `(AlgebraicClosure ℚ)[X][X]`, there exists a positive
integer `B ≥ 1` such that for every prime `p` with `¬ (p ∣ B)`, the reduction
`mapIntBivariate (AlgebraicClosure (ZMod p)) g` is irreducible in
`(AlgebraicClosure (ZMod p))[X][X]`. -/
theorem bertini_noether_exists_bound {g : (ℤ[X])[X]} (hg_monic : g.Monic)
    (hg_irr : Irreducible (mapIntBivariate (AlgebraicClosure ℚ) g)) :
    ∃ B : ℕ, 0 < B ∧ ∀ (p : ℕ) [Fact p.Prime], ¬ (p ∣ B) →
      Irreducible (mapIntBivariate (AlgebraicClosure (ZMod p)) g) := by
  let N : ℕ := g.natDegree
  have hN_pos : 0 < N := by
    have hne : (mapIntBivariate (AlgebraicClosure ℚ) g).natDegree ≠ 0 := fun h0 ↦ by
      have h1 : mapIntBivariate (AlgebraicClosure ℚ) g = 1 := by
        rw [eq_C_of_natDegree_eq_zero h0, show (mapIntBivariate (AlgebraicClosure ℚ) g).coeff 0 =
            (mapIntBivariate (AlgebraicClosure ℚ) g).leadingCoeff by rw [leadingCoeff, h0],
          (mapIntBivariate_monic (AlgebraicClosure ℚ) hg_monic).leadingCoeff, C_1]
      exact hg_irr.not_isUnit (h1 ▸ isUnit_one)
    rw [natDegree_mapIntBivariate _ hg_monic] at hne
    omega
  let M : ℕ := (Finset.range (N + 1)).sup (fun j ↦ (g.coeff j).natDegree)
  let D : ℕ := N * M
  have hno_k : ∀ k ∈ Finset.Ico 1 N,
      ∀ x : FactorVar k N D → AlgebraicClosure ℚ,
        ∃ j i : ℕ, MvPolynomial.eval₂ (Int.castRingHom (AlgebraicClosure ℚ)) x
          (factorEquation g k N D j i) ≠ 0 := by
    intro k hk x
    have hk_ge : 1 ≤ k := (Finset.mem_Ico.mp hk).1
    have hk_lt : k < N := (Finset.mem_Ico.mp hk).2
    by_contra hall
    push Not at hall
    let u := (genericLeftFactor k N D).map
      (Polynomial.mapRingHom (MvPolynomial.eval₂Hom (Int.castRingHom (AlgebraicClosure ℚ)) x))
    let v := (genericRightFactor k N D).map
      (Polynomial.mapRingHom (MvPolynomial.eval₂Hom (Int.castRingHom (AlgebraicClosure ℚ)) x))
    have huv : u * v = mapIntBivariate (AlgebraicClosure ℚ) g := by
      apply sub_eq_zero.mp
      ext j i
      rw [← eval₂_factorEquation g k N D x j i]
      exact hall j i
    have hu_eq' : u = X ^ k + ∑ j : Fin k,
        C (∑ i : Fin (D + 1), C (x (Sum.inl (j, i))) * X ^ i.1) * X ^ j.1 :=
      eval_genericLeftFactor k N D x
    have hv_eq' : v = X ^ (N - k) + ∑ j : Fin (N - k),
        C (∑ i : Fin (D + 1), C (x (Sum.inr (j, i))) * X ^ i.1) * X ^ j.1 :=
      eval_genericRightFactor k N D x
    have hu_lt : (∑ j : Fin k,
        C (∑ i : Fin (D + 1), C (x (Sum.inl (j, i))) * X ^ i.1) *
          (X : (AlgebraicClosure ℚ)[X][X]) ^ j.1).degree <
        ((X : (AlgebraicClosure ℚ)[X][X]) ^ k).degree := by
      rw [degree_X_pow]
      exact (degree_sum_le _ _).trans_lt
        ((Finset.sup_lt_iff (WithBot.bot_lt_coe k)).mpr fun j _ ↦
          (degree_C_mul_X_pow_le j.1 _).trans_lt (WithBot.coe_lt_coe.mpr j.2))
    have hv_lt : (∑ j : Fin (N - k),
        C (∑ i : Fin (D + 1), C (x (Sum.inr (j, i))) * X ^ i.1) *
          (X : (AlgebraicClosure ℚ)[X][X]) ^ j.1).degree <
        ((X : (AlgebraicClosure ℚ)[X][X]) ^ (N - k)).degree := by
      rw [degree_X_pow]
      exact (degree_sum_le _ _).trans_lt
        ((Finset.sup_lt_iff (WithBot.bot_lt_coe (N - k))).mpr fun j _ ↦
          (degree_C_mul_X_pow_le j.1 _).trans_lt (WithBot.coe_lt_coe.mpr j.2))
    have hu_deg : u.natDegree = k := by
      apply natDegree_eq_of_degree_eq_some
      rw [hu_eq', degree_add_eq_left_of_degree_lt hu_lt, degree_X_pow]
    have hv_deg : v.natDegree = N - k := by
      apply natDegree_eq_of_degree_eq_some
      rw [hv_eq', degree_add_eq_left_of_degree_lt hv_lt, degree_X_pow]
    rcases hg_irr.isUnit_or_isUnit huv.symm with hu_u | hv_u
    · have := natDegree_eq_zero_of_isUnit hu_u; omega
    · have := natDegree_eq_zero_of_isUnit hv_u; omega
  have hex_k : ∀ k ∈ Finset.Ico 1 N, ∃ m : ℕ, 0 < m ∧
      ∀ (Ω : Type) [Field Ω], ((m : Ω) ≠ 0) →
        ∀ x : FactorVar k N D → Ω,
          ∃ j i : ℕ, MvPolynomial.eval₂ (Int.castRingHom Ω) x
            (factorEquation g k N D j i) ≠ 0 := fun k hk ↦
    exists_nat_pos_no_factor_of_deg k N D (hno_k k hk)
  choose m hm_pos hm_no using hex_k
  let B : ℕ := ∏ k ∈ (Finset.Ico 1 N).attach, m k.1 k.2
  have hB_pos : 0 < B := Finset.prod_pos fun k _ ↦ hm_pos k.1 k.2
  refine ⟨B, hB_pos, fun p hp_fact hpB ↦ ?_⟩
  let Ω := AlgebraicClosure (ZMod p)
  have hgΩ_monic : (mapIntBivariate Ω g).Monic := mapIntBivariate_monic Ω hg_monic
  have hgΩ_deg : (mapIntBivariate Ω g).natDegree = N := natDegree_mapIntBivariate Ω hg_monic
  have hM_Ω : ∀ j, ((mapIntBivariate Ω g).coeff j).natDegree ≤ M := fun j ↦ by
    by_cases hj : j ≤ N
    · rw [mapIntBivariate, coeff_map, Polynomial.coe_mapRingHom]
      exact natDegree_map_le.trans
        (Finset.le_sup (f := fun j ↦ (g.coeff j).natDegree)
          (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)))
    · rw [coeff_eq_zero_of_natDegree_lt (by omega), natDegree_zero]
      exact Nat.zero_le _
  rw [irreducible_iff]
  refine ⟨?_, fun a b hab ↦ ?_⟩
  · intro hu
    have h0 := natDegree_eq_zero_of_isUnit hu
    rw [hgΩ_deg] at h0
    omega
  · have ha_ne : a ≠ 0 := fun h0 ↦ hgΩ_monic.ne_zero (by rw [hab, h0, zero_mul])
    have hb_ne : b ≠ 0 := fun h0 ↦ hgΩ_monic.ne_zero (by rw [hab, h0, mul_zero])
    have hdeg_sum : a.natDegree + b.natDegree = N := by
      rw [← natDegree_mul ha_ne hb_ne, ← hab, hgΩ_deg]
    have hlc : a.leadingCoeff * b.leadingCoeff = 1 := by
      rw [← leadingCoeff_mul, ← hab, hgΩ_monic.leadingCoeff]
    have ha_lc_unit : IsUnit a.leadingCoeff := isUnit_iff_exists_inv.mpr ⟨_, hlc⟩
    have hb_lc_unit : IsUnit b.leadingCoeff := isUnit_iff_exists_inv'.mpr ⟨_, hlc⟩
    by_cases ha0 : a.natDegree = 0
    · left
      rw [eq_C_of_natDegree_eq_zero ha0]
      exact isUnit_C.mpr (by simpa [leadingCoeff, ha0] using ha_lc_unit)
    · by_cases hb0 : b.natDegree = 0
      · right
        rw [eq_C_of_natDegree_eq_zero hb0]
        exact isUnit_C.mpr (by simpa [leadingCoeff, hb0] using hb_lc_unit)
      · exfalso
        -- Normalize `a` and `b` by their unit leading coefficients to monic factors `u, v`.
        let uUnit : (Ω[X])ˣ := ha_lc_unit.unit
        let u : Ω[X][X] := C ((uUnit⁻¹ : (Ω[X])ˣ) : Ω[X]) * a
        let v : Ω[X][X] := C (uUnit : Ω[X]) * b
        have huv : mapIntBivariate Ω g = u * v := by
          simp only [u, v]
          calc mapIntBivariate Ω g = a * b := hab
            _ = C (((uUnit⁻¹ : (Ω[X])ˣ) : Ω[X]) * (uUnit : Ω[X])) * (a * b) := by simp
            _ = (C ((uUnit⁻¹ : (Ω[X])ˣ) : Ω[X]) * a) * (C (uUnit : Ω[X]) * b) := by
                rw [map_mul]; ring
        have hu_monic : u.Monic := by
          rw [Monic, leadingCoeff_mul, leadingCoeff_C, show a.leadingCoeff = (uUnit : Ω[X]) from
            (IsUnit.unit_spec ha_lc_unit).symm, Units.inv_mul]
        have hv_monic : v.Monic := by
          rw [Monic, leadingCoeff_mul, leadingCoeff_C, IsUnit.unit_spec, hlc]
        have hu_deg : u.natDegree = a.natDegree := by
          rw [natDegree_C_mul (Units.ne_zero _)]
        have hv_deg : v.natDegree = N - u.natDegree := by
          have := hu_monic.natDegree_mul hv_monic
          rw [← huv, hgΩ_deg] at this; omega
        set k : ℕ := u.natDegree
        have hk_mem : k ∈ Finset.Ico 1 N := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
        have hu_tdeg : ∀ j, (u.coeff j).natDegree ≤ D := fun j ↦
          (natDegree_coeff_dvd_le_of_monic hgΩ_monic hu_monic hv_monic huv hM_Ω j).trans
            (Nat.mul_le_mul_right M (by omega))
        have hv_tdeg : ∀ j, (v.coeff j).natDegree ≤ D := fun j ↦
          (natDegree_coeff_dvd_le_of_monic hgΩ_monic hv_monic hu_monic
            (by rw [huv, mul_comm]) hM_Ω j).trans
            (Nat.mul_le_mul_right M (by omega))
        -- Evaluate the equations at the coefficients of `u` and `v`.
        let x : FactorVar k N D → Ω := fun s ↦
          match s with
          | Sum.inl (j, i) => (u.coeff j.1).coeff i.1
          | Sum.inr (j, i) => (v.coeff j.1).coeff i.1
        have hmk_ne : ((m k hk_mem : ℕ) : Ω) ≠ 0 := by
          intro h0
          have hZMod0 : ((m k hk_mem : ℕ) : ZMod p) = 0 := by
            apply (algebraMap (ZMod p) Ω).injective
            simpa only [map_natCast, map_zero] using h0
          have hp_dvd_m : p ∣ m k hk_mem := (ZMod.natCast_eq_zero_iff _ _).mp hZMod0
          have hm_dvd_B : m k hk_mem ∣ B :=
            Finset.dvd_prod_of_mem (fun r : {r // r ∈ Finset.Ico 1 N} ↦ m r.1 r.2)
              (Finset.mem_attach _ ⟨k, hk_mem⟩)
          exact hpB (dvd_trans hp_dvd_m hm_dvd_B)
        obtain ⟨j, i, hne⟩ := hm_no k hk_mem Ω hmk_ne x
        rw [eval₂_factorEquation, eval_genericLeftFactor, eval_genericRightFactor] at hne
        have hu_eq : X ^ k + ∑ j' : Fin k,
            C (∑ i' : Fin (D + 1), C (x (Sum.inl (j', i'))) * X ^ i'.1) * X ^ j'.1 = u := by
          apply AddMonoidAlgebra.ext
          apply Finsupp.ext
          intro j'
          simp only [coeff_add, coeff_X_pow, finsetSum_coeff, coeff_C_mul]
          by_cases hj' : j' < k
          · have h1 : (if j' = k then (1 : Ω[X]) else 0) = 0 := by
              have : j' ≠ k := by omega
              simp [this]
            rw [h1, zero_add]
            rw [Finset.sum_eq_single ⟨j', hj'⟩]
            · simp only [↓reduceIte, mul_one]
              apply AddMonoidAlgebra.ext
              apply Finsupp.ext
              intro i'
              simp only [finsetSum_coeff, coeff_C_mul, coeff_X_pow]
              by_cases hi' : i' < D + 1
              · rw [Finset.sum_eq_single ⟨i', hi'⟩]
                · simp [x]
                · intro b _ hbne
                  have : i' ≠ b.1 := fun h ↦ hbne (Fin.ext h.symm)
                  simp [this]
                · intro h; exact absurd (Finset.mem_univ _) h
              · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hu_tdeg j') (by omega))]
                refine Finset.sum_eq_zero fun b _ ↦ ?_
                have : i' ≠ b.1 := by omega
                simp [this]
            · intro b _ hbne
              have : j' ≠ b.1 := fun h ↦ hbne (Fin.ext h.symm)
              simp [this]
            · intro h; exact absurd (Finset.mem_univ _) h
          · have hsum_eq : ∑ b : Fin k,
                (∑ i'' : Fin (D + 1), C (x (Sum.inl (b, i''))) * X ^ i''.1) *
                  (if j' = b.1 then 1 else 0) = 0 :=
              Finset.sum_eq_zero fun b _ ↦ by
                have : j' ≠ b.1 := by omega
                simp [this]
            rw [hsum_eq, add_zero]
            by_cases hjeq : j' = k
            · subst hjeq
              simp only [↓reduceIte]
              exact hu_monic.coeff_natDegree.symm
            · simp only [hjeq, ↓reduceIte]
              exact (coeff_eq_zero_of_natDegree_lt (by omega)).symm
        have hv_eq : X ^ (N - k) + ∑ j' : Fin (N - k),
            C (∑ i' : Fin (D + 1), C (x (Sum.inr (j', i'))) * X ^ i'.1) * X ^ j'.1 = v := by
          apply AddMonoidAlgebra.ext
          apply Finsupp.ext
          intro j'
          simp only [coeff_add, coeff_X_pow, finsetSum_coeff, coeff_C_mul]
          by_cases hj' : j' < N - k
          · have h1 : (if j' = N - k then (1 : Ω[X]) else 0) = 0 := by
              have : j' ≠ N - k := by omega
              simp [this]
            rw [h1, zero_add]
            rw [Finset.sum_eq_single ⟨j', hj'⟩]
            · simp only [↓reduceIte, mul_one]
              apply AddMonoidAlgebra.ext
              apply Finsupp.ext
              intro i'
              simp only [finsetSum_coeff, coeff_C_mul, coeff_X_pow]
              by_cases hi' : i' < D + 1
              · rw [Finset.sum_eq_single ⟨i', hi'⟩]
                · simp [x]
                · intro b _ hbne
                  have : i' ≠ b.1 := fun h ↦ hbne (Fin.ext h.symm)
                  simp [this]
                · intro h; exact absurd (Finset.mem_univ _) h
              · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hv_tdeg j') (by omega))]
                refine Finset.sum_eq_zero fun b _ ↦ ?_
                have : i' ≠ b.1 := by omega
                simp [this]
            · intro b _ hbne
              have : j' ≠ b.1 := fun h ↦ hbne (Fin.ext h.symm)
              simp [this]
            · intro h; exact absurd (Finset.mem_univ _) h
          · have hsum_eq : ∑ b : Fin (N - k),
                (∑ i'' : Fin (D + 1), C (x (Sum.inr (b, i''))) * X ^ i''.1) *
                  (if j' = b.1 then 1 else 0) = 0 :=
              Finset.sum_eq_zero fun b _ ↦ by
                have : j' ≠ b.1 := by omega
                simp [this]
            rw [hsum_eq, add_zero]
            by_cases hjeq : j' = N - k
            · subst hjeq
              simp only [↓reduceIte]
              rw [← hv_deg]
              exact hv_monic.coeff_natDegree.symm
            · simp only [hjeq, ↓reduceIte]
              exact (coeff_eq_zero_of_natDegree_lt (by rw [hv_deg]; omega)).symm
        rw [hu_eq, hv_eq, ← huv, sub_self, coeff_zero, coeff_zero] at hne
        exact hne rfl

end BertiniNoether

/-! ### 4. Exact Constant Field from Absolute Irreducibility -/

section ExactConstants

/-- Map `RatFunc k →+* RatFunc Ω` induced by a field homomorphism `k →+* Ω`. -/
private noncomputable def ratFuncMap {k Ω : Type*} [Field k] [Field Ω] (φ : k →+* Ω) :
    RatFunc k →+* RatFunc Ω :=
  IsLocalization.lift (M := nonZeroDivisors k[X])
    (g := (algebraMap Ω[X] (RatFunc Ω)).comp (Polynomial.mapRingHom φ))
    (fun ⟨q, hq⟩ ↦ by
      rw [isUnit_iff_ne_zero]
      have hq0 : q ≠ 0 := nonZeroDivisors.ne_zero hq
      have hmap0 : q.map φ ≠ 0 := by
        intro h0
        exact hq0 (Polynomial.map_injective φ φ.injective (h0.trans (Polynomial.map_zero φ).symm))
      exact RatFunc.algebraMap_ne_zero hmap0)

private lemma ratFuncMap_algebraMap {k Ω : Type*} [Field k] [Field Ω] (φ : k →+* Ω) (p : k[X]) :
    ratFuncMap φ (algebraMap k[X] (RatFunc k) p) = algebraMap Ω[X] (RatFunc Ω) (p.map φ) := by
  simp [ratFuncMap]

/-- If a monic bivariate polynomial `h : k[X][X]` is irreducible in `(AlgebraicClosure k)[X][X]`,
then `h` is also irreducible in `k[X][X]` and in `(RatFunc k)[X]`. -/
theorem irreducible_bivariateToRatFunc_of_irreducible_algClosure {k : Type*} [Field k]
    {h : k[X][X]} (hh_monic : h.Monic)
    (hh_irr : Irreducible (h.map (Polynomial.mapRingHom (algebraMap k (AlgebraicClosure k))))) :
    Irreducible (bivariateToRatFunc h) := by
  have hirr_k : Irreducible h := by
    let φ := Polynomial.mapRingHom (algebraMap k (AlgebraicClosure k))
    have hφ_inj : Function.Injective φ :=
      Polynomial.map_injective _ (algebraMap k (AlgebraicClosure k)).injective
    rw [irreducible_iff]
    refine ⟨fun hu ↦ hh_irr.not_isUnit (hu.map (Polynomial.mapRingHom φ)), fun a b hab ↦ ?_⟩
    have hmap : h.map φ = a.map φ * b.map φ := by rw [hab, Polynomial.map_mul]
    rcases hh_irr.isUnit_or_isUnit hmap with ha | hb
    · left
      have ha0 : a.natDegree = 0 := by
        have h1 := natDegree_eq_zero_of_isUnit ha
        rwa [natDegree_map_eq_of_injective hφ_inj] at h1
      have hlc : a.leadingCoeff * b.leadingCoeff = 1 := by
        rw [← leadingCoeff_mul, ← hab, hh_monic.leadingCoeff]
      rw [eq_C_of_natDegree_eq_zero ha0]
      exact isUnit_C.mpr (by simpa [leadingCoeff, ha0] using isUnit_iff_exists_inv.mpr ⟨_, hlc⟩)
    · right
      have hb0 : b.natDegree = 0 := by
        have h1 := natDegree_eq_zero_of_isUnit hb
        rwa [natDegree_map_eq_of_injective hφ_inj] at h1
      have hlc : a.leadingCoeff * b.leadingCoeff = 1 := by
        rw [← leadingCoeff_mul, ← hab, hh_monic.leadingCoeff]
      rw [eq_C_of_natDegree_eq_zero hb0]
      exact isUnit_C.mpr (by simpa [leadingCoeff, hb0] using isUnit_iff_exists_inv'.mpr ⟨_, hlc⟩)
  exact (hh_monic.irreducible_iff_irreducible_map_fraction_map (K := RatFunc k)).mp hirr_k

/-- **Exact constant field from absolute irreducibility**: if `h : k[X][X]` is monic and its
image in `(AlgebraicClosure k)[X][X]` is irreducible, then `k` is integrally closed in
`AdjoinRoot (bivariateToRatFunc h)`. -/
theorem isIntegrallyClosedIn_adjoinRoot_of_irreducible_algClosure {k : Type*} [Field k]
    {h : k[X][X]} (hh_monic : h.Monic)
    (hh_irr : Irreducible (h.map (Polynomial.mapRingHom (algebraMap k (AlgebraicClosure k))))) :
    IsIntegrallyClosedIn k (AdjoinRoot (bivariateToRatFunc h)) := by
  let Ω := AlgebraicClosure k
  let hF : (RatFunc k)[X] := bivariateToRatFunc h
  have hhF_irr : Irreducible hF :=
    irreducible_bivariateToRatFunc_of_irreducible_algClosure hh_monic hh_irr
  have hhF_monic : hF.Monic := bivariateToRatFunc_monic hh_monic
  have _ : Fact (Irreducible hF) := ⟨hhF_irr⟩
  let E := AdjoinRoot hF
  have hhΩ_irr : Irreducible (bivariateToRatFunc
      (h.map (Polynomial.mapRingHom (algebraMap k Ω)))) :=
    ((hh_monic.map _).irreducible_iff_irreducible_map_fraction_map (K := RatFunc Ω)).mp hh_irr
  rw [isIntegrallyClosedIn_iff]
  refine ⟨(algebraMap k E).injective, fun {α} hα ↦ ?_⟩
  -- Embed `k(α) →ₐ[k] Ω`, and compare `[k(α)(t) : k(t)] = [k(α) : k]`.
  let μ : k[X] := minpoly k α
  have hμ_monic : μ.Monic := minpoly.monic hα
  have hμ_irr : Irreducible μ := minpoly.irreducible hα
  by_contra hnot
  have hμ_deg : 2 ≤ μ.natDegree := by
    have hpos : 0 < μ.natDegree := minpoly.natDegree_pos hα
    by_contra hlt
    have h1 : μ.natDegree = 1 := by omega
    have hlin := eq_X_add_C_of_natDegree_le_one h1.le
    have hcoeff1 : μ.coeff 1 = 1 := by rw [← h1]; exact hμ_monic.coeff_natDegree
    rw [hcoeff1, C_1, one_mul] at hlin
    have haeval : Polynomial.aeval α μ = 0 := minpoly.aeval k α
    rw [hlin, map_add, aeval_X, aeval_C] at haeval
    exact hnot ⟨-μ.coeff 0, by rw [map_neg]; exact (eq_neg_of_add_eq_zero_left haeval).symm⟩
  -- Build a `k`-algebra map `k⟮α⟯ →ₐ[k] Ω`.
  let Fα := IntermediateField.adjoin k ({α} : Set E)
  have _ : FiniteDimensional k Fα :=
    IntermediateField.adjoin.finiteDimensional hα
  have _ : Algebra.IsAlgebraic k Fα := Algebra.IsAlgebraic.of_finite k Fα
  let σ : Fα →ₐ[k] Ω := IsAlgClosed.lift
  let Kα := IntermediateField.adjoin (RatFunc k) ({α} : Set E)
  have _ : IsScalarTower k (RatFunc k) E := IsScalarTower.of_algebraMap_eq' rfl
  have hα_K_int : IsIntegral (RatFunc k) α := hα.tower_top
  have hμ_rat_irr : Irreducible (μ.map (algebraMap k (RatFunc k))) := by
    have hμ_kt : Irreducible (μ.map (Polynomial.C : k →+* k[X])) := by
      rw [irreducible_iff]
      refine ⟨fun hu ↦ hμ_irr.not_isUnit (by
        have h0 := natDegree_eq_zero_of_isUnit hu
        rw [natDegree_map_eq_of_injective Polynomial.C_injective] at h0
        omega), fun a b hab ↦ ?_⟩
      have hlc : a.leadingCoeff * b.leadingCoeff = 1 := by
        rw [← leadingCoeff_mul, ← hab, (hμ_monic.map _).leadingCoeff]
      have ha_u : IsUnit a.leadingCoeff := isUnit_iff_exists_inv.mpr ⟨_, hlc⟩
      let uUnit : (k[X])ˣ := ha_u.unit
      let a' : k[X][X] := C ((uUnit⁻¹ : (k[X])ˣ) : k[X]) * a
      let b' : k[X][X] := C (uUnit : k[X]) * b
      have ha'_mon : a'.Monic := by
        rw [Monic, leadingCoeff_mul, leadingCoeff_C, show a.leadingCoeff = (uUnit : k[X]) from
          (IsUnit.unit_spec ha_u).symm, Units.inv_mul]
      have hb'_mon : b'.Monic := by
        rw [Monic, leadingCoeff_mul, leadingCoeff_C, IsUnit.unit_spec, hlc]
      have hab' : μ.map (Polynomial.C : k →+* k[X]) = a' * b' := by
        simp only [a', b']
        calc μ.map (Polynomial.C : k →+* k[X]) = a * b := hab
          _ = C (((uUnit⁻¹ : (k[X])ˣ) : k[X]) * (uUnit : k[X])) * (a * b) := by simp
          _ = (C ((uUnit⁻¹ : (k[X])ˣ) : k[X]) * a) * (C (uUnit : k[X]) * b) := by
              rw [map_mul]; ring
      -- Evaluate `hab'` at `t = 0`: `μ = a'(0) * b'(0)` in `k[Z]`.
      have hev : μ = a'.map (evalRingHom 0) * b'.map (evalRingHom 0) := by
        have h1 := congrArg (Polynomial.map (evalRingHom (0 : k))) hab'
        rw [Polynomial.map_mul, Polynomial.map_map] at h1
        have hcomp : (evalRingHom (0 : k)).comp Polynomial.C = RingHom.id k := by ext; simp
        rwa [hcomp, Polynomial.map_id] at h1
      rcases hμ_irr.isUnit_or_isUnit hev with hu' | hv'
      · left
        have hdeg0 : a'.natDegree = 0 := by
          have := natDegree_eq_zero_of_isUnit hu'
          rwa [ha'_mon.natDegree_map] at this
        have ha0 : a.natDegree = 0 := by
          rwa [natDegree_C_mul (Units.ne_zero _)] at hdeg0
        rw [eq_C_of_natDegree_eq_zero ha0]
        exact isUnit_C.mpr (by simpa [leadingCoeff, ha0] using ha_u)
      · right
        have hdeg0 : b'.natDegree = 0 := by
          have := natDegree_eq_zero_of_isUnit hv'
          rwa [hb'_mon.natDegree_map] at this
        have hb0 : b.natDegree = 0 := by
          rwa [natDegree_C_mul (Units.ne_zero _)] at hdeg0
        rw [eq_C_of_natDegree_eq_zero hb0]
        exact isUnit_C.mpr (by simpa [leadingCoeff, hb0] using isUnit_iff_exists_inv'.mpr ⟨_, hlc⟩)
    have hmap_eq : μ.map (algebraMap k (RatFunc k)) =
        (μ.map (Polynomial.C : k →+* k[X])).map (algebraMap k[X] (RatFunc k)) := by
      rw [Polynomial.map_map]
      rfl
    rw [hmap_eq]
    exact ((hμ_monic.map _).irreducible_iff_irreducible_map_fraction_map (K := RatFunc k)).mp hμ_kt
  have hmin_K : minpoly (RatFunc k) α = μ.map (algebraMap k (RatFunc k)) := by
    have hdvd : minpoly (RatFunc k) α ∣ μ.map (algebraMap k (RatFunc k)) :=
      minpoly.dvd (RatFunc k) α (by
        rw [aeval_map_algebraMap]
        exact minpoly.aeval k α)
    symm
    refine eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hα_K_int) (hμ_monic.map _) hdvd ?_
    rcases hμ_rat_irr.dvd_iff.mp hdvd with hu | ⟨u, hu⟩
    · exfalso
      exact (minpoly.irreducible hα_K_int).not_isUnit hu
    · have hu0 : (u : (RatFunc k)[X]).natDegree = 0 := natDegree_eq_zero_of_isUnit u.isUnit
      have hdeg := congrArg Polynomial.natDegree hu
      rw [natDegree_mul (hμ_monic.map _).ne_zero (Units.ne_zero u), hu0, add_zero] at hdeg
      exact hdeg.le
  have hKα_rank : Module.finrank (RatFunc k) Kα = μ.natDegree := by
    rw [IntermediateField.adjoin.finrank hα_K_int, hmin_K,
      (hμ_monic.natDegree_map (algebraMap k (RatFunc k)))]
  -- Embed `Kα →+* RatFunc Ω` sending `RatFunc k` via `ratFuncMap (algebraMap k Ω)` and `α ↦ σ α`.
  let ι_rf : RatFunc k →+* RatFunc Ω := ratFuncMap (algebraMap k Ω)
  let σ_α : RatFunc Ω :=
    algebraMap Ω (RatFunc Ω) (σ ⟨α, IntermediateField.mem_adjoin_simple_self k α⟩)
  have hμ_σα : Polynomial.eval₂ ι_rf σ_α (minpoly (RatFunc k) α) = 0 := by
    rw [hmin_K, eval₂_map]
    have hcomp : ι_rf.comp (algebraMap k (RatFunc k)) =
        (algebraMap Ω (RatFunc Ω)).comp (algebraMap k Ω) := by
      ext c
      simp only [RingHom.comp_apply, ι_rf]
      change ratFuncMap (algebraMap k Ω) (algebraMap k[X] (RatFunc k) (C c)) = _
      rw [ratFuncMap_algebraMap, Polynomial.map_C, RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C]
    rw [hcomp, ← eval₂_map]
    have hmap_eval : Polynomial.eval₂ (algebraMap Ω (RatFunc Ω)) σ_α
        (μ.map (algebraMap k Ω)) =
        algebraMap Ω (RatFunc Ω)
          (Polynomial.aeval (σ ⟨α, IntermediateField.mem_adjoin_simple_self k α⟩) μ) := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_map, ← Polynomial.hom_eval₂]
    rw [hmap_eval]
    have h0 : Polynomial.aeval (σ ⟨α, IntermediateField.mem_adjoin_simple_self k α⟩) μ = 0 := by
      have haeval_sub :
          Polynomial.aeval (⟨α, IntermediateField.mem_adjoin_simple_self k α⟩ : Fα) μ = 0 := by
        apply Subtype.ext
        change (Fα.val : Fα →ₐ[k] E) (Polynomial.aeval ⟨α, _⟩ μ) = 0
        rw [← Polynomial.aeval_algHom_apply]
        exact minpoly.aeval k α
      have hσ0 := congrArg σ haeval_sub
      rwa [← Polynomial.aeval_algHom_apply, map_zero] at hσ0
    rw [h0, map_zero]
  -- Construct `ψKα : Kα →+* RatFunc Ω` via `AdjoinRoot.lift` and `adjoinRootEquivAdjoin`.
  have _ : Fact (Irreducible (minpoly (RatFunc k) α)) := ⟨minpoly.irreducible hα_K_int⟩
  let eqvKα : AdjoinRoot (minpoly (RatFunc k) α) ≃ₐ[RatFunc k] Kα :=
    IntermediateField.adjoinRootEquivAdjoin (RatFunc k) hα_K_int
  let ψKα : Kα →+* RatFunc Ω := (AdjoinRoot.lift ι_rf σ_α hμ_σα).comp eqvKα.symm.toRingHom
  have hψKα_rf : ∀ r : RatFunc k, ψKα (algebraMap (RatFunc k) Kα r) = ι_rf r := fun r ↦ by
    change AdjoinRoot.lift ι_rf σ_α hμ_σα (eqvKα.symm (algebraMap (RatFunc k) Kα r)) = ι_rf r
    rw [AlgEquiv.commutes]
    exact AdjoinRoot.lift_of _
  -- Now consider `minpoly Kα (AdjoinRoot.root hF)`: it divides `hF.map (algebraMap (RatFunc k) Kα)`
  -- and has degree `≤ [E : Kα] = [E : RatFunc k] / [Kα : RatFunc k] < hF.natDegree`.
  let y : E := AdjoinRoot.root hF
  have hy_int : IsIntegral Kα y := by
    have hE_fin : FiniteDimensional (RatFunc k) E :=
      (AdjoinRoot.powerBasis' hhF_monic).finite
    have _ : FiniteDimensional Kα E := FiniteDimensional.right (RatFunc k) Kα E
    exact Algebra.IsIntegral.isIntegral y
  have hdeg_lt : (minpoly Kα y).natDegree < hF.natDegree := by
    have hE_fin : FiniteDimensional (RatFunc k) E :=
      (AdjoinRoot.powerBasis' hhF_monic).finite
    have _ : FiniteDimensional Kα E := FiniteDimensional.right (RatFunc k) Kα E
    have hE_rank : Module.finrank (RatFunc k) E = hF.natDegree := by
      change Module.finrank (RatFunc k) (AdjoinRoot hF) = hF.natDegree
      rw [(AdjoinRoot.powerBasis' hhF_monic).finrank, AdjoinRoot.powerBasis'_dim]
    have hmul := Module.finrank_mul_finrank (RatFunc k) Kα E
    rw [hE_rank, hKα_rank] at hmul
    have hle : (minpoly Kα y).natDegree ≤ Module.finrank Kα E := by
      rw [← IntermediateField.adjoin.finrank hy_int]
      exact Submodule.finrank_le (IntermediateField.adjoin Kα ({y} : Set E)).toSubmodule
    have hpos : 0 < Module.finrank Kα E := Module.finrank_pos
    nlinarith
  have hdvd_Kα : minpoly Kα y ∣ hF.map (algebraMap (RatFunc k) Kα) := by
    refine minpoly.dvd Kα y ?_
    rw [aeval_map_algebraMap]
    exact AdjoinRoot.aeval_eq hF ▸ AdjoinRoot.mk_self
  have hdvd_Ω : (minpoly Kα y).map ψKα ∣
      bivariateToRatFunc (h.map (Polynomial.mapRingHom (algebraMap k Ω))) := by
    have h1 := Polynomial.map_dvd ψKα hdvd_Kα
    rw [Polynomial.map_map] at h1
    have hcomp : hF.map (ψKα.comp (algebraMap (RatFunc k) Kα)) =
        bivariateToRatFunc (h.map (Polynomial.mapRingHom (algebraMap k Ω))) := by
      have hring : ψKα.comp (algebraMap (RatFunc k) Kα) = ι_rf := by
        ext r; exact hψKα_rf r
      rw [hring]
      simp only [hF, bivariateToRatFunc, Polynomial.map_map]
      congr 1
      apply Polynomial.ringHom_ext'
      · ext c
        simp only [RingHom.comp_apply, Polynomial.coe_mapRingHom, Polynomial.map_C, ι_rf]
        simpa using ratFuncMap_algebraMap (algebraMap k Ω) (C c)
      · simp only [RingHom.comp_apply, Polynomial.coe_mapRingHom, Polynomial.map_X, ι_rf]
        simpa using ratFuncMap_algebraMap (algebraMap k Ω) X
    rwa [hcomp] at h1
  rcases hhΩ_irr.dvd_iff.mp hdvd_Ω with hu | ⟨u, hu⟩
  · have h0 := natDegree_eq_zero_of_isUnit hu
    rw [(minpoly.monic hy_int).natDegree_map] at h0
    exact (minpoly.natDegree_pos hy_int).ne' h0
  · have hu0 : (u : (RatFunc Ω)[X]).natDegree = 0 := natDegree_eq_zero_of_isUnit u.isUnit
    have heq := congrArg Polynomial.natDegree hu
    rw [natDegree_mul (bivariateToRatFunc_monic (hh_monic.map _)).ne_zero (Units.ne_zero u),
      hu0, add_zero, (minpoly.monic hy_int).natDegree_map,
      natDegree_bivariateToRatFunc (hh_monic.map _), hh_monic.natDegree_map,
      ← natDegree_bivariateToRatFunc hh_monic] at heq
    exact hdeg_lt.ne heq.symm

end ExactConstants

end PaperLib
