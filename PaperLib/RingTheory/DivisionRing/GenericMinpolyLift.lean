module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Monic
public import Mathlib.FieldTheory.Minpoly.Field
public import Mathlib.RingTheory.Algebraic.Basic

import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.RingTheory.UniqueFactorizationDomain.Basic

/-!
# Generic Minimal Polynomials and Hensel–Weierstrass Lifting over Division Algebras

Let `K` be an infinite field and `D` an algebraic division `K`-algebra. Given `x, y : D` whose
affine line `{x + c • y | c ∈ K}` has maximal minimal-polynomial degree `m`, we construct a monic
polynomial `F ∈ K[T][Y]` of degree `m` annihilating `x + T • y ∈ D[T]` whose specialization at
`T = 0` is a power `(minpoly K x) ^ e` and whose specialization at every `c ∈ K` away from a
nonzero discriminant polynomial `Δ ∈ K[T]` equals `minpoly K (x + c • y)`.

The construction works uniformly in all characteristics by combining:
1. Determinant minors of the `K[T]`-coordinate matrix of `1, z, ..., z ^ m` for `z = x + T • y`,
   producing an annihilating polynomial `H ∈ K[T][Y]` together with an adjugate divisibility bound
   on monic low-degree polynomials divisible by `p ^ n` in `D[T]`;
2. Weierstrass–Hensel factorization modulo powers of an irreducible factor `p ∈ K[T]` of the
   leading coefficient of `H`, forcing `H` to be monic up to a unit;
3. Hensel lifting of coprime monic factorizations modulo `T ^ n`, forcing `F(0, Y)` to be a pure
   power of the irreducible polynomial `minpoly K x`.

## Main results

In `namespace PaperLib.RingTheory.DivisionRing`:
- `exists_weierstrass_factorization_mod_pow`: Weierstrass–Hensel factorization modulo `p ^ n` in
  `R[X]` for any commutative ring `R`.
- `exists_hensel_coprime_lift_mod_X_pow`: Hensel lifting of coprime monic factorizations in
  `K[X][X]` modulo `X ^ n`.
- `exists_generic_minpoly_of_degree_le`: existence of a monic generic minimal polynomial
  `F : K[X][X]` of degree `m` along `x + T • y` with `F(0, Y) = (minpoly K x) ^ e` and
  `F(c, Y) = minpoly K (x + c • y)` whenever `Δ.eval c ≠ 0`.

## References

- S. A. Amitsur, *Algebras over infinite fields*, Proc. Amer. Math. Soc. **7** (1956), 35–48.
  DOI: 10.1090/S0002-9939-1956-0075933-2.
- I. D. Chipchakov, *On the classification of central division algebras of linearly bounded degree
  over global fields and local fields*, J. Algebra **160** (1993), no. 2, 342–379.
  DOI: 10.1006/jabr.1993.1191.

## Tags

division ring, minimal polynomial, generic polynomial, Hensel lifting, Weierstrass preparation
-/

public section

open Polynomial
open scoped Matrix

universe u v

namespace PaperLib.RingTheory.DivisionRing

private lemma poly_ext {R : Type*} [Semiring R] {p q : R[X]}
    (h : ∀ n : ℕ, p.coeff n = q.coeff n) : p = q := by
  ext n; exact h n

private lemma coeff_finset_sum {R : Type*} [Semiring R] {ι : Type*} (s : Finset ι)
    (f : ι → R[X]) (n : ℕ) : (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha _ => simp [Finset.sum_insert ha]

private lemma eval_finset_sum {R : Type*} [CommSemiring R] {ι : Type*} (s : Finset ι)
    (f : ι → R[X]) (c : R) : (∑ i ∈ s, f i).eval c = ∑ i ∈ s, (f i).eval c := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma coeff_sum_C_mul_X_pow {R : Type*} [Semiring R] (s : Finset ℕ) (a : ℕ → R) (n : ℕ) :
    (∑ i ∈ s, C (a i) * X ^ i).coeff n = if n ∈ s then a n else 0 := by
  classical
  rw [coeff_finset_sum]
  split_ifs with hn
  · rw [Finset.sum_eq_single n]
    · simp
    · intro i _ hin; simp [hin.symm]
    · intro hmem; exact absurd hn hmem
  · refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hne : n ≠ i := fun h ↦ hn (h ▸ hi)
    simp [hne]

private lemma coeff_sum_fin_C_mul_X_pow {R : Type*} [Semiring R] {m : ℕ} (a : Fin m → R) (n : ℕ) :
    (∑ i : Fin m, C (a i) * X ^ i.1).coeff n = if hn : n < m then a ⟨n, hn⟩ else 0 := by
  rw [coeff_finset_sum]
  split_ifs with hn
  · rw [Finset.sum_eq_single ⟨n, hn⟩]
    · simp
    · intro i _ hin
      have hne : n ≠ i.1 := fun h ↦ hin (Fin.ext h.symm)
      simp [hne]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hne : n ≠ i.1 := by omega
    simp [hne]

private lemma eq_of_monic_dvd_monic_of_natDegree_eq {R : Type*} [CommRing R] [IsDomain R]
    {p q : R[X]} (hp : p.Monic) (hq : q.Monic) (hdvd : p ∣ q) (hdeg : p.natDegree = q.natDegree) :
    q = p := by
  obtain ⟨r, hr⟩ := hdvd
  have hr_monic : r.Monic := by
    have hlc := congr_arg Polynomial.leadingCoeff hr
    rw [hq.leadingCoeff, Polynomial.leadingCoeff_mul, hp.leadingCoeff, one_mul] at hlc
    exact hlc.symm
  have hr_deg0 : r.natDegree = 0 := by
    have hmul := hr ▸ hp.natDegree_mul' hr_monic.ne_zero
    omega
  rw [hr, Polynomial.eq_one_of_monic_natDegree_zero hr_monic hr_deg0, mul_one]

private lemma degree_C_mul_lt {R : Type*} [CommRing R] {c : R} {S : R[X]} {d : WithBot ℕ}
    (hS : S.degree < d) : (C c * S).degree < d := by
  rcases eq_or_ne c 0 with rfl | hc
  · rw [map_zero, zero_mul, Polynomial.degree_zero]; exact lt_of_le_of_lt bot_le hS
  · refine (Polynomial.degree_mul_le (C c) S).trans_lt ?_
    rwa [Polynomial.degree_C hc, zero_add]

private lemma commute_map_algebraMap_poly {K : Type u} {D : Type v} [Field K] [DivisionRing D]
    [Algebra K D] (f : K[X]) (u : D[X]) :
    Commute (f.map (algebraMap K D)) u := by
  induction f using Polynomial.induction_on' with
  | add f₁ f₂ h₁ h₂ => rw [Polynomial.map_add]; exact h₁.add_left h₂
  | monomial n a =>
    rw [Polynomial.map_monomial, ← Polynomial.C_mul_X_pow_eq_monomial]
    refine Commute.mul_left ?_ ((Polynomial.commute_X u).pow_left n)
    refine poly_ext fun k ↦ ?_
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_mul_C]
    exact Algebra.commutes a (u.coeff k)

private noncomputable def evalInPoly (K : Type u) {D : Type v} [Field K] [DivisionRing D]
    [Algebra K D] (z : D[X]) : K[X][X] →+* D[X] where
  toFun F := F.eval₂ (Polynomial.mapRingHom (algebraMap K D)) z
  map_one' := Polynomial.eval₂_one _ _
  map_mul' _ G := Polynomial.eval₂_mul_noncomm _ _ fun k ↦
    commute_map_algebraMap_poly (G.coeff k) z
  map_zero' := Polynomial.eval₂_zero _ _
  map_add' _ _ := Polynomial.eval₂_add _ _

private lemma evalInPoly_C (K : Type u) {D : Type v} [Field K] [DivisionRing D] [Algebra K D]
    (z : D[X]) (f : K[X]) : evalInPoly K z (C f) = f.map (algebraMap K D) := Polynomial.eval₂_C _ _

private lemma evalInPoly_X (K : Type u) {D : Type v} [Field K] [DivisionRing D] [Algebra K D]
    (z : D[X]) : evalInPoly K z X = z := Polynomial.eval₂_X _ _

private noncomputable def evalKPoly {K : Type u} {D : Type v} [Field K] [DivisionRing D]
    [Algebra K D] (c : K) : D[X] →+* D where
  toFun p := p.eval₂ (RingHom.id D) (algebraMap K D c)
  map_one' := Polynomial.eval₂_one _ _
  map_mul' _ q := Polynomial.eval₂_mul_noncomm _ _ fun k ↦ (Algebra.commutes c (q.coeff k)).symm
  map_zero' := Polynomial.eval₂_zero _ _
  map_add' _ _ := Polynomial.eval₂_add _ _

private lemma evalKPoly_C {K : Type u} {D : Type v} [Field K] [DivisionRing D] [Algebra K D]
    (c : K) (d : D) : evalKPoly (K := K) c (C d) = d := Polynomial.eval₂_C _ _

private lemma evalKPoly_X {K : Type u} {D : Type v} [Field K] [DivisionRing D] [Algebra K D]
    (c : K) : evalKPoly (D := D) c X = algebraMap K D c := Polynomial.eval₂_X _ _

private lemma evalKPoly_map_algebraMap {K : Type u} {D : Type v} [Field K] [DivisionRing D]
    [Algebra K D] (c : K) (f : K[X]) :
    evalKPoly (K := K) c (f.map (algebraMap K D)) = algebraMap K D (f.eval c) := by
  induction f using Polynomial.induction_on' with
  | add f₁ f₂ h₁ h₂ => simp only [Polynomial.map_add, map_add, Polynomial.eval_add, h₁, h₂]
  | monomial n a =>
    rw [Polynomial.map_monomial, ← Polynomial.C_mul_X_pow_eq_monomial,
      ← Polynomial.C_mul_X_pow_eq_monomial]
    simp only [map_mul, map_pow, evalKPoly_C, evalKPoly_X, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_pow]

private lemma evalKPoly_evalInPoly {K : Type u} {D : Type v} [Field K] [DivisionRing D]
    [Algebra K D] (x y : D) (c : K) (F : K[X][X]) :
    evalKPoly (K := K) c (evalInPoly K (C x + X * C y) F) =
      aeval (x + c • y) (F.map (evalRingHom c)) := by
  have hz : evalKPoly (K := K) c (C x + X * C y) = x + c • y := by
    simp only [map_add, map_mul, evalKPoly_C, evalKPoly_X, Algebra.smul_def]
  induction F using Polynomial.induction_on' with
  | add F₁ F₂ h₁ h₂ => simp only [map_add, Polynomial.map_add, h₁, h₂]
  | monomial n f =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial]
    simp only [map_mul, map_pow, evalInPoly_C, evalInPoly_X, evalKPoly_map_algebraMap, hz,
      Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X, Polynomial.map_pow,
      coe_evalRingHom, aeval_C, aeval_X]

private noncomputable def mapLinearPoly {K : Type u} {D : Type v} [Field K] [DivisionRing D]
    [Algebra K D] (L : D →ₗ[K] K) (u : D[X]) : K[X] :=
  ∑ i ∈ Finset.range (u.natDegree + 1), C (L (u.coeff i)) * X ^ i

private lemma coeff_mapLinearPoly {K : Type u} {D : Type v} [Field K] [DivisionRing D]
    [Algebra K D] (L : D →ₗ[K] K) (u : D[X]) (n : ℕ) :
    (mapLinearPoly L u).coeff n = L (u.coeff n) := by
  rw [mapLinearPoly, coeff_sum_C_mul_X_pow]
  split_ifs with hn
  · rfl
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [Finset.mem_range] at hn; omega), map_zero]

private lemma mapLinearPoly_C {K : Type u} {D : Type v} [Field K] [DivisionRing D] [Algebra K D]
    (L : D →ₗ[K] K) (d : D) : mapLinearPoly L (C d) = C (L d) :=
  poly_ext fun n ↦ by rw [coeff_mapLinearPoly]; rcases n with _ | n <;> simp

private lemma mapLinearPoly_sum {K : Type u} {D : Type v} [Field K] [DivisionRing D] [Algebra K D]
    {ι : Type*} (s : Finset ι) (L : D →ₗ[K] K) (u : ι → D[X]) :
    mapLinearPoly L (∑ i ∈ s, u i) = ∑ i ∈ s, mapLinearPoly L (u i) :=
  poly_ext fun n ↦ by simp only [coeff_mapLinearPoly, coeff_finset_sum, map_sum]

private lemma mapLinearPoly_map_mul {K : Type u} {D : Type v} [Field K] [DivisionRing D]
    [Algebra K D] (L : D →ₗ[K] K) (f : K[X]) (u : D[X]) :
    mapLinearPoly L (f.map (algebraMap K D) * u) = f * mapLinearPoly L u := by
  refine poly_ext fun n ↦ ?_
  rw [coeff_mapLinearPoly, Polynomial.coeff_mul, Polynomial.coeff_mul, map_sum]
  refine Finset.sum_congr rfl fun ij _ ↦ ?_
  rw [Polynomial.coeff_map, ← Algebra.smul_def, map_smul, smul_eq_mul, coeff_mapLinearPoly]

private lemma C_dvd_iff_forall_dvd_coeff {R : Type*} [CommRing R] (p : R) (P : R[X]) :
    C p ∣ P ↔ ∀ k : ℕ, p ∣ P.coeff k := by
  constructor
  · rintro ⟨Q, rfl⟩ k; rw [Polynomial.coeff_C_mul]; exact dvd_mul_right p _
  · intro h; choose q hq using h
    refine ⟨∑ k ∈ Finset.range (P.natDegree + 1), C (q k) * X ^ k, poly_ext fun k ↦ ?_⟩
    rw [Polynomial.coeff_C_mul, coeff_sum_C_mul_X_pow]
    split_ifs with hk
    · exact hq k
    · rw [mul_zero, Polynomial.coeff_eq_zero_of_natDegree_lt
        (by rw [Finset.mem_range] at hk; omega)]

private lemma monic_add_of_degree_lt {R : Type*} [CommRing R] {G S : R[X]}
    (hG : G.Monic) (hS : S.degree < G.degree) :
    (G + S).Monic ∧ (G + S).natDegree = G.natDegree := by
  have hdeg : (G + S).natDegree = G.natDegree := Polynomial.natDegree_add_eq_left_of_degree_lt hS
  refine ⟨?_, hdeg⟩
  rw [Polynomial.Monic.def, Polynomial.leadingCoeff, hdeg, Polynomial.coeff_add,
    Polynomial.coeff_eq_zero_of_degree_lt (lt_of_lt_of_le hS Polynomial.degree_le_natDegree),
    add_zero]
  exact hG.leadingCoeff

private lemma X_pow_dvd_iff_forall_coeff_eq_zero {R : Type*} [Ring R] (k : ℕ) (w : R[X]) :
    X ^ k ∣ w ↔ ∀ i < k, w.coeff i = 0 := by
  constructor
  · rintro ⟨q, rfl⟩ i hi
    rw [Polynomial.coeff_X_pow_mul', ite_eq_right_iff.mpr fun hle ↦ absurd hle (not_le_of_gt hi)]
  · intro hw
    refine ⟨∑ i ∈ Finset.range (w.natDegree + 1 - k), C (w.coeff (i + k)) * X ^ i,
      poly_ext fun j ↦ ?_⟩
    rw [Polynomial.coeff_X_pow_mul']
    split_ifs with hj
    · rw [coeff_sum_C_mul_X_pow]
      split_ifs with hjlt
      · rw [Nat.sub_add_cancel hj]
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [Finset.mem_range] at hjlt; omega)]
    · exact hw j (lt_of_not_ge hj)

private lemma X_pow_dvd_or_of_X_pow_two_mul_dvd {R : Type*} [Ring R] [NoZeroDivisors R]
    {u v : R[X]} {N : ℕ} (h : X ^ (2 * N) ∣ u * v) : X ^ N ∣ u ∨ X ^ N ∣ v := by
  classical
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨hu, hv⟩
  rw [X_pow_dvd_iff_forall_coeff_eq_zero] at hu hv h
  push Not at hu hv
  let i₀ := Nat.find hu
  let j₀ := Nat.find hv
  have hi₀ : i₀ < N ∧ u.coeff i₀ ≠ 0 := Nat.find_spec hu
  have hj₀ : j₀ < N ∧ v.coeff j₀ ≠ 0 := Nat.find_spec hv
  have hzero := h (i₀ + j₀) (by omega)
  rw [Polynomial.coeff_mul, Finset.sum_eq_single (i₀, j₀)] at hzero
  · exact mul_ne_zero hi₀.2 hj₀.2 hzero
  · rintro ⟨a, b⟩ hab hne
    rw [Finset.mem_antidiagonal] at hab
    rcases lt_trichotomy a i₀ with ha | rfl | ha
    · have ha0 : u.coeff a = 0 := by
        by_contra hane; exact Nat.find_min hu ha ⟨by omega, hane⟩
      rw [ha0, zero_mul]
    · have hb : b = j₀ := by omega
      subst hb; exact absurd rfl hne
    · have hb : b < j₀ := by omega
      have hb0 : v.coeff b = 0 := by
        by_contra hbne; exact Nat.find_min hv hb ⟨by omega, hbne⟩
      rw [hb0, mul_zero]
  · intro hmem
    exact absurd (Finset.mem_antidiagonal.mpr (rfl : i₀ + j₀ = i₀ + j₀)) hmem

/-- **Weierstrass–Hensel factorization modulo powers**: if `p : R` divides every coefficient of
`H : R[X]` above degree `r` and `H.coeff r` is coprime to `p` (`u₀ * H.coeff r + v₀ * p = 1`),
then for every `n ≥ 1` there exist `U G : R[X]` with `G` monic of degree `r`,
`C p ∣ U - C (H.coeff r)`, and `C (p ^ n) ∣ H - U * G`. -/
theorem exists_weierstrass_factorization_mod_pow {R : Type*} [CommRing R] [Nontrivial R]
    (p : R) (H : R[X]) (r : ℕ) (u₀ v₀ : R)
    (hcoeff : ∀ k > r, p ∣ H.coeff k) (hbez : u₀ * H.coeff r + v₀ * p = 1) :
    ∀ n ≥ 1, ∃ U G : R[X],
      G.Monic ∧ G.natDegree = r ∧ C p ∣ U - C (H.coeff r) ∧ C (p ^ n) ∣ H - U * G := by
  intro n hn
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · let G₁ : R[X] := X ^ r + ∑ k ∈ Finset.range r, C (u₀ * H.coeff k) * X ^ k
      have hG₁_sum_deg :
          (∑ k ∈ Finset.range r, C (u₀ * H.coeff k) * X ^ k).degree < (X ^ r : R[X]).degree := by
        rw [Polynomial.degree_X_pow]
        refine (Polynomial.degree_sum_le _ _).trans_lt ?_
        exact (Finset.sup_lt_iff (WithBot.bot_lt_coe r)).mpr fun k hk ↦
          (Polynomial.degree_C_mul_X_pow_le _ _).trans_lt (Nat.cast_lt.mpr (Finset.mem_range.mp hk))
      have hG₁ := monic_add_of_degree_lt (Polynomial.monic_X_pow r) hG₁_sum_deg
      rw [Polynomial.natDegree_X_pow] at hG₁
      refine ⟨C (H.coeff r), G₁, hG₁.1, hG₁.2, by simp, ?_⟩
      rw [pow_one, C_dvd_iff_forall_dvd_coeff]
      intro k
      rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_add,
        Polynomial.coeff_X_pow, coeff_sum_C_mul_X_pow]
      split_ifs with hkr hklt hklt'
      · exact absurd (Finset.mem_range.mp hklt) (by omega)
      · rw [hkr, add_zero, mul_one, sub_self]; exact dvd_zero p
      · have h1 : H.coeff k - H.coeff r * (0 + u₀ * H.coeff k) = p * (v₀ * H.coeff k) := by
          calc H.coeff k - H.coeff r * (0 + u₀ * H.coeff k)
              = (1 - u₀ * H.coeff r) * H.coeff k := by ring
            _ = (v₀ * p) * H.coeff k := by rw [← hbez]; ring
            _ = p * (v₀ * H.coeff k) := by ring
        rw [h1]; exact dvd_mul_right p _
      · rw [add_zero, mul_zero, sub_zero]
        exact hcoeff k (by rw [Finset.mem_range] at hklt'; omega)
    · obtain ⟨U, G, hGm, hGd, hU, ⟨E, hE⟩⟩ := ih hn_pos
      let Q : R[X] := (C u₀ * E) /ₘ G
      let S : R[X] := (C u₀ * E) %ₘ G
      have hdiv : S + G * Q = C u₀ * E := Polynomial.modByMonic_add_div (C u₀ * E) G
      have hG' := monic_add_of_degree_lt hGm
        (degree_C_mul_lt (c := p ^ n) (Polynomial.degree_modByMonic_lt (C u₀ * E) hGm))
      rw [hGd] at hG'
      have hU' : C p ∣ U + C (p ^ n) * (C (H.coeff r) * Q) - C (H.coeff r) := by
        rw [show U + C (p ^ n) * (C (H.coeff r) * Q) - C (H.coeff r) =
          (U - C (H.coeff r)) + C (p ^ n) * (C (H.coeff r) * Q) by ring]
        rcases dvd_pow_self p (by omega : n ≠ 0) with ⟨t, ht⟩
        exact dvd_add hU ⟨C t * (C (H.coeff r) * Q), by rw [ht, map_mul]; ring⟩
      have h_rem : C p ∣ E - (C (H.coeff r) * Q * G + U * S) := by
        have hbe : C u₀ * C (H.coeff r) + C (v₀ * p) = (1 : R[X]) := by
          rw [← map_mul, ← map_add, hbez, map_one]
        have h_id : E - (C (H.coeff r) * Q * G + U * S) =
            C (v₀ * p) * E - (U - C (H.coeff r)) * S := by
          calc E - (C (H.coeff r) * Q * G + U * S)
              = (C u₀ * C (H.coeff r) + C (v₀ * p)) * E -
                  (C (H.coeff r) * Q * G + U * S) := by rw [hbe, one_mul]
            _ = C (v₀ * p) * E + C (H.coeff r) * (C u₀ * E - (S + G * Q)) -
                  (U - C (H.coeff r)) * S := by ring
            _ = C (v₀ * p) * E - (U - C (H.coeff r)) * S := by
                rw [hdiv, sub_self, mul_zero, add_zero]
        rw [h_id]
        exact dvd_sub ⟨C v₀ * E, by rw [map_mul]; ring⟩ (dvd_mul_of_dvd_left hU S)
      rcases h_rem with ⟨W, hW⟩
      rcases pow_dvd_pow p (by omega : n + 1 ≤ 2 * n) with ⟨t, ht⟩
      refine ⟨U + C (p ^ n) * (C (H.coeff r) * Q), G + C (p ^ n) * S, hG'.1, hG'.2, hU', ?_⟩
      have h_main : H - (U + C (p ^ n) * (C (H.coeff r) * Q)) * (G + C (p ^ n) * S) =
          C (p ^ (n + 1)) * W - C (p ^ (2 * n)) * (C (H.coeff r) * Q * S) := by
        calc H - (U + C (p ^ n) * (C (H.coeff r) * Q)) * (G + C (p ^ n) * S)
            = (H - U * G) - C (p ^ n) * (C (H.coeff r) * Q * G + U * S) -
                C (p ^ n * p ^ n) * (C (H.coeff r) * Q * S) := by rw [map_mul]; ring
          _ = C (p ^ n) * (E - (C (H.coeff r) * Q * G + U * S)) -
                C (p ^ (2 * n)) * (C (H.coeff r) * Q * S) := by
              rw [hE, ← pow_add, show n + n = 2 * n by omega]; ring
          _ = C (p ^ (n + 1)) * W - C (p ^ (2 * n)) * (C (H.coeff r) * Q * S) := by
              rw [hW, pow_succ', map_mul]; ring
      rw [h_main]
      exact dvd_sub (dvd_mul_right _ W) (dvd_mul_of_dvd_left ⟨C t, by rw [ht, map_mul]⟩ _)

private lemma C_X_dvd_iff_map_eval_zero {K : Type u} [Field K] (P : K[X][X]) :
    C (X : K[X]) ∣ P ↔ P.map (evalRingHom 0) = 0 := by
  rw [C_dvd_iff_forall_dvd_coeff]
  constructor
  · intro h
    refine poly_ext fun k ↦ ?_
    rw [Polynomial.coeff_map, Polynomial.coeff_zero, coe_evalRingHom,
      ← Polynomial.coeff_zero_eq_eval_zero]
    exact Polynomial.X_dvd_iff.mp (h k)
  · intro h k
    have hk := congr_arg (fun p : K[X] ↦ p.coeff k) h
    rw [Polynomial.coeff_map, Polynomial.coeff_zero, coe_evalRingHom,
      ← Polynomial.coeff_zero_eq_eval_zero] at hk
    exact Polynomial.X_dvd_iff.mpr hk

/-- **Hensel lifting of coprime monic factorizations**: if `F : K[X][X]` is monic and reduces at
`T = 0` to `g₁ * g₂` with `g₁, g₂ : K[X]` monic and coprime, then for every `n ≥ 1` there exist
monic lifts `G₁, G₂ : K[X][X]` matching degrees and reductions at `0` with
`C (X ^ n) ∣ F - G₁ * G₂`. -/
theorem exists_hensel_coprime_lift_mod_X_pow {K : Type u} [Field K]
    (F : K[X][X]) (hFm : F.Monic) {g₁ g₂ : K[X]} (hg₁ : g₁.Monic) (hg₂ : g₂.Monic)
    (hcop : IsCoprime g₁ g₂) (hF0 : F.map (evalRingHom 0) = g₁ * g₂) :
    ∀ n ≥ 1, ∃ G₁ G₂ : K[X][X],
      G₁.Monic ∧ G₂.Monic ∧ G₁.natDegree = g₁.natDegree ∧ G₂.natDegree = g₂.natDegree ∧
      G₁.map (evalRingHom 0) = g₁ ∧ G₂.map (evalRingHom 0) = g₂ ∧ C (X ^ n) ∣ F - G₁ * G₂ := by
  intro n hn
  have mapC_eval0 : ∀ p : K[X], (p.map C).map (evalRingHom 0) = p := fun p ↦
    poly_ext fun k ↦ by simp [Polynomial.coeff_map]
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · refine ⟨g₁.map C, g₂.map C, hg₁.map C, hg₂.map C, hg₁.natDegree_map C, hg₂.natDegree_map C,
        mapC_eval0 g₁, mapC_eval0 g₂, ?_⟩
      rw [pow_one, C_X_dvd_iff_map_eval_zero, Polynomial.map_sub, Polynomial.map_mul, hF0,
        mapC_eval0, mapC_eval0, sub_self]
    · obtain ⟨G₁, G₂, hG₁m, hG₂m, hG₁d, hG₂d, hG₁0, hG₂0, ⟨E, hE⟩⟩ := ih hn_pos
      obtain ⟨a, b, hab⟩ := hcop
      let e₀ : K[X] := E.map (evalRingHom 0)
      let r₂ : K[X] := (a * e₀) %ₘ g₂
      let q : K[X] := (a * e₀) /ₘ g₂
      let r₁ : K[X] := b * e₀ + g₁ * q
      have hdiv : r₂ + g₂ * q = a * e₀ := Polynomial.modByMonic_add_div (a * e₀) g₂
      have hr₂_deg : r₂.degree < g₂.degree := Polynomial.degree_modByMonic_lt _ hg₂
      have he₀_eq : g₁ * r₂ + r₁ * g₂ = e₀ := by
        calc g₁ * r₂ + (b * e₀ + g₁ * q) * g₂
            = g₁ * (r₂ + g₂ * q) + b * g₂ * e₀ := by ring
          _ = (a * g₁ + b * g₂) * e₀ := by rw [hdiv]; ring
          _ = e₀ := by rw [hab, one_mul]
      have hFm_deg : F.natDegree = g₁.natDegree + g₂.natDegree := by
        rw [← hFm.natDegree_map (evalRingHom 0), hF0, hg₁.natDegree_mul' hg₂.ne_zero]
      have hG₁₂_deg : (G₁ * G₂).natDegree = g₁.natDegree + g₂.natDegree := by
        rw [hG₁m.natDegree_mul' hG₂m.ne_zero, hG₁d, hG₂d]
      have hE_deg : E.degree < ((g₁.natDegree + g₂.natDegree : ℕ) : WithBot ℕ) := by
        rw [Polynomial.degree_lt_iff_coeff_zero]
        intro k hk
        have hsub : (F - G₁ * G₂).coeff k = 0 := by
          rcases hk.eq_or_lt with rfl | hklt
          · rw [Polynomial.coeff_sub, ← hFm_deg, ← Polynomial.leadingCoeff, hFm.leadingCoeff,
              hFm_deg, ← hG₁₂_deg, ← Polynomial.leadingCoeff, (hG₁m.mul hG₂m).leadingCoeff,
              sub_self]
          · rw [Polynomial.coeff_sub,
              Polynomial.coeff_eq_zero_of_natDegree_lt (hFm_deg ▸ hklt),
              Polynomial.coeff_eq_zero_of_natDegree_lt (hG₁₂_deg ▸ hklt), sub_zero]
        rw [hE, Polynomial.coeff_C_mul] at hsub
        exact (mul_eq_zero.mp hsub).resolve_left (pow_ne_zero n Polynomial.X_ne_zero)
      have he₀_deg : e₀.degree < ((g₁.natDegree + g₂.natDegree : ℕ) : WithBot ℕ) := by
        rw [Polynomial.degree_lt_iff_coeff_zero] at hE_deg ⊢
        intro k hk; simp [e₀, Polynomial.coeff_map, hE_deg k hk]
      have hr₁_deg : r₁.degree < g₁.degree := by
        have hprod_lt : (r₁ * g₂).degree < ((g₁.natDegree + g₂.natDegree : ℕ) : WithBot ℕ) := by
          rw [show r₁ * g₂ = e₀ - g₁ * r₂ by rw [← he₀_eq]; ring]
          refine (Polynomial.degree_sub_le _ _).trans_lt (max_lt he₀_deg ?_)
          rcases eq_or_ne r₂ 0 with hr₂0 | hr₂ne
          · rw [hr₂0, mul_zero, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
          · rw [Polynomial.degree_mul, Polynomial.degree_eq_natDegree hg₁.ne_zero,
              Polynomial.degree_eq_natDegree hr₂ne, ← Nat.cast_add, Nat.cast_lt]
            rw [Polynomial.degree_eq_natDegree hr₂ne,
              Polynomial.degree_eq_natDegree hg₂.ne_zero, Nat.cast_lt] at hr₂_deg
            omega
        rw [Polynomial.degree_mul, Polynomial.degree_eq_natDegree hg₂.ne_zero] at hprod_lt
        rw [Polynomial.degree_eq_natDegree hg₁.ne_zero]
        rcases eq_or_ne r₁ 0 with hr₁0 | hr₁_ne
        · rw [hr₁0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
        · rw [Polynomial.degree_eq_natDegree hr₁_ne, ← Nat.cast_add, Nat.cast_lt] at hprod_lt
          rw [Polynomial.degree_eq_natDegree hr₁_ne, Nat.cast_lt]; omega
      let ΔG₁ : K[X][X] := r₁.map C
      let ΔG₂ : K[X][X] := r₂.map C
      have hΔG₁_deg : (C (X ^ n) * ΔG₁).degree < G₁.degree := degree_C_mul_lt <| by
        rw [Polynomial.degree_eq_natDegree hG₁m.ne_zero, hG₁d,
          ← Polynomial.degree_eq_natDegree hg₁.ne_zero]
        exact Polynomial.degree_map_le.trans_lt hr₁_deg
      have hΔG₂_deg : (C (X ^ n) * ΔG₂).degree < G₂.degree := degree_C_mul_lt <| by
        rw [Polynomial.degree_eq_natDegree hG₂m.ne_zero, hG₂d,
          ← Polynomial.degree_eq_natDegree hg₂.ne_zero]
        exact Polynomial.degree_map_le.trans_lt hr₂_deg
      have hG₁' := monic_add_of_degree_lt hG₁m hΔG₁_deg
      have hG₂' := monic_add_of_degree_lt hG₂m hΔG₂_deg
      have hCXn_eval : (C ((X : K[X]) ^ n)).map (evalRingHom 0) = 0 := by
        rw [Polynomial.map_C, coe_evalRingHom, Polynomial.eval_pow, Polynomial.eval_X,
          zero_pow hn_pos.ne', map_zero]
      have h_rem : C (X : K[X]) ∣ E - (G₁ * ΔG₂ + ΔG₁ * G₂) := by
        rw [C_X_dvd_iff_map_eval_zero, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul,
          Polynomial.map_mul, hG₁0, hG₂0, mapC_eval0, mapC_eval0]
        exact sub_eq_zero.mpr he₀_eq.symm
      rcases h_rem with ⟨W, hW⟩
      rcases pow_dvd_pow (X : K[X]) (by omega : n + 1 ≤ 2 * n) with ⟨t, ht⟩
      refine ⟨G₁ + C (X ^ n) * ΔG₁, G₂ + C (X ^ n) * ΔG₂, hG₁'.1, hG₂'.1, hG₁'.2.trans hG₁d,
        hG₂'.2.trans hG₂d, ?_, ?_, ?_⟩
      · rw [Polynomial.map_add, Polynomial.map_mul, hCXn_eval, zero_mul, add_zero, hG₁0]
      · rw [Polynomial.map_add, Polynomial.map_mul, hCXn_eval, zero_mul, add_zero, hG₂0]
      · have h_main : F - (G₁ + C (X ^ n) * ΔG₁) * (G₂ + C (X ^ n) * ΔG₂) =
            C (X ^ (n + 1)) * W - C (X ^ (2 * n)) * (ΔG₁ * ΔG₂) := by
          calc F - (G₁ + C (X ^ n) * ΔG₁) * (G₂ + C (X ^ n) * ΔG₂)
              = (F - G₁ * G₂) - C (X ^ n) * (G₁ * ΔG₂ + ΔG₁ * G₂) -
                  C (X ^ n * X ^ n) * (ΔG₁ * ΔG₂) := by rw [map_mul]; ring
            _ = C (X ^ n) * (E - (G₁ * ΔG₂ + ΔG₁ * G₂)) - C (X ^ (2 * n)) * (ΔG₁ * ΔG₂) := by
                rw [hE, ← pow_add, show n + n = 2 * n by omega]; ring
            _ = C (X ^ (n + 1)) * W - C (X ^ (2 * n)) * (ΔG₁ * ΔG₂) := by
                rw [hW, pow_succ', map_mul]; ring
        rw [h_main]
        exact dvd_sub (dvd_mul_right _ W) (dvd_mul_of_dvd_left ⟨C t, by rw [ht, map_mul]⟩ _)

private lemma exists_col_submatrix_det_ne_zero {K : Type u} [Field K] {m N : ℕ}
    (B : Matrix (Fin m) (Fin N) K)
    (hli : ∀ v : Fin m → K, (∀ j : Fin N, ∑ i : Fin m, v i * B i j = 0) → v = 0) :
    ∃ col : Fin m → Fin N, (B.submatrix id col).det ≠ 0 := by
  let r : Fin N → (Fin m → K) := fun j i ↦ B i j
  let S : Submodule K (Fin m → K) := Submodule.span K (Set.range r)
  have hS_top : S = ⊤ := by
    by_contra hne
    have hfin_lt : Module.finrank K S < Module.finrank K (Fin m → K) := by
      simpa using Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hne)
    let L : (Fin m → K) →ₗ[K] Module.Dual K S :=
      { toFun := fun v ↦
          { toFun := fun s ↦ ∑ i : Fin m, v i * s.1 i
            map_add' := fun _ _ ↦ by simp [mul_add, Finset.sum_add_distrib]
            map_smul' := fun c s ↦ by
              simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_; ring }
        map_add' := fun _ _ ↦ by ext s; simp [add_mul, Finset.sum_add_distrib]
        map_smul' := fun c v ↦ by
          ext s
          simp only [LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul,
            LinearMap.smul_apply, RingHom.id_apply]
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_; ring }
    have h_not_inj : ¬ Function.Injective L := fun hinj ↦
      absurd (Subspace.dual_finrank_eq (K := K) (V := S) ▸
        LinearMap.finrank_le_finrank_of_injective hinj) (not_le_of_gt hfin_lt)
    rw [LinearMap.ker_eq_bot.symm.not, Submodule.eq_bot_iff] at h_not_inj
    push Not at h_not_inj
    obtain ⟨v, hv_ker, hv_ne⟩ := h_not_inj
    refine hv_ne (hli v fun j ↦ ?_)
    have h0 := congr_arg (fun f : Module.Dual K S ↦ f ⟨r j, Submodule.subset_span ⟨j, rfl⟩⟩)
      (LinearMap.mem_ker.mp hv_ker)
    simpa [L, r] using h0
  obtain ⟨b, hb_sub, hb_span, hb_li⟩ := exists_linearIndependent K (Set.range r)
  let _ : Fintype b := ((Set.finite_range r).subset hb_sub).fintype
  have hcard : Fintype.card b = m := by
    have hfr := Module.finrank_eq_card_basis (Module.Basis.span hb_li)
    have hspan_top : Submodule.span K (Set.range (Subtype.val : b → Fin m → K)) = ⊤ := by
      simpa using hb_span.trans hS_top
    rw [hspan_top, finrank_top, Module.finrank_fin_fun] at hfr
    exact hfr.symm
  let e : Fin m ≃ b := (Fintype.equivFinOfCardEq hcard).symm
  choose col hcol using fun k : Fin m ↦ hb_sub (e k).2
  have hli_col : LinearIndependent K (r ∘ col) := by
    have he_eq : (r ∘ col) = (Subtype.val : b → Fin m → K) ∘ e := by
      ext k i; exact congr_fun (hcol k) i
    rw [he_eq]; exact hb_li.comp e e.injective
  refine ⟨col, fun hdet ↦ ?_⟩
  obtain ⟨v, hv_ne, hmul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hsum : ∑ k : Fin m, v k • (r ∘ col) k = 0 := by
    ext i; simpa [r, Matrix.mulVec, dotProduct, mul_comm] using congr_fun hmul i
  exact hv_ne (funext (Fintype.linearIndependent_iff.mp hli_col v hsum))

private lemma exists_poly_relation_and_adjugate {K : Type u} {D : Type v}
    [Field K] [Infinite K] [DivisionRing D] [Algebra K D] [Algebra.IsAlgebraic K D]
    (x y : D) (m : ℕ)
    (hm_le : ∀ c : K, (minpoly K (x + c • y)).natDegree ≤ m)
    (hc₀ : ∃ c₀ : K, (minpoly K (x + c₀ • y)).natDegree = m) :
    ∃ (h_tilde : Fin (m + 1) → K[X]) (Δ : K[X]),
      Δ ≠ 0 ∧ h_tilde (Fin.last m) = Δ ∧
      (∑ k : Fin (m + 1), (h_tilde k).map (algebraMap K D) * (C x + X * C y) ^ k.1 = 0) ∧
      (∀ (p : K[X]) (n : ℕ) (G : K[X][X]), G.Monic → G.natDegree < m →
        (p ^ n).map (algebraMap K D) ∣ evalInPoly K (C x + X * C y) G → p ^ n ∣ Δ) ∧
      (∀ c : K, Δ.eval c ≠ 0 → (minpoly K (x + c • y)).natDegree = m) := by
  classical
  obtain ⟨c₀, hc₀_deg⟩ := hc₀
  have hm_pos : 0 < m :=
    hc₀_deg ▸ minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral (R := K) (x + c₀ • y))
  let z : D[X] := C x + X * C y
  have hz_deg : ∀ k : ℕ, (z ^ k).natDegree ≤ k := fun k ↦ by
    refine Polynomial.natDegree_pow_le.trans ?_
    have hz1 : z.natDegree ≤ 1 := (Polynomial.natDegree_add_le _ _).trans <|
      max_le (by simp) ((Polynomial.natDegree_mul_le).trans (by simp))
    exact (Nat.mul_le_mul_left k hz1).trans_eq (mul_one k)
  let S_gen : Set D := {d : D | ∃ k ≤ m, ∃ i ≤ k, d = (z ^ k).coeff i}
  have hS_fin : S_gen.Finite := by
    refine (Set.finite_range fun p : Fin (m + 1) × Fin (m + 1) ↦ (z ^ p.1.1).coeff p.2.1).subset ?_
    rintro d ⟨k, hk, i, hi, rfl⟩; exact ⟨(⟨k, by omega⟩, ⟨i, by omega⟩), rfl⟩
  let W : Submodule K D := Submodule.span K S_gen
  have : Module.Finite K W := Module.Finite.iff_fg.mpr (Submodule.fg_span hS_fin)
  let N : ℕ := Module.finrank K W
  let b : Module.Basis (Fin N) K W := Module.finBasis K W
  obtain ⟨W', hcomp⟩ := Submodule.exists_isCompl W
  let projW : D →ₗ[K] W := Submodule.projectionOnto W W' hcomp
  let coord : Fin N → (D →ₗ[K] K) := fun j₀ ↦ (b.coord j₀).comp projW
  have hcoord_basis : ∀ j j₀ : Fin N, coord j₀ (b j : D) = if j = j₀ then 1 else 0 := fun j j₀ ↦ by
    have hproj : projW (b j : D) = b j := Submodule.projectionOnto_apply_left hcomp (b j)
    simp only [coord, LinearMap.coe_comp, Function.comp_apply, hproj, Module.Basis.coord_apply,
      Module.Basis.repr_self, Finsupp.single_apply]
  have hW_expand : ∀ d ∈ W, d = ∑ j : Fin N, coord j d • (b j : D) := fun d hd ↦ by
    have hproj : projW d = ⟨d, hd⟩ := Submodule.projectionOnto_apply_left hcomp ⟨d, hd⟩
    have hb := congr_arg Subtype.val (b.sum_repr ⟨d, hd⟩)
    simpa only [Submodule.coe_sum, SetLike.val_smul, coord, LinearMap.coe_comp,
      Function.comp_apply, hproj, Module.Basis.coord_apply] using hb.symm
  let M : Matrix (Fin (m + 1)) (Fin N) K[X] := fun k j ↦
    ∑ i ∈ Finset.range (k.1 + 1), C (coord j ((z ^ k.1).coeff i)) * X ^ i
  have hz_pow_eq : ∀ k : Fin (m + 1),
      z ^ k.1 = ∑ j : Fin N, (M k j).map (algebraMap K D) * C (b j : D) := fun k ↦ by
    have hsum : z ^ k.1 = ∑ i ∈ Finset.range (k.1 + 1), C ((z ^ k.1).coeff i) * X ^ i := by
      apply poly_ext; intro n
      rw [coeff_sum_C_mul_X_pow]
      split_ifs with hn
      · rfl
      · exact Polynomial.coeff_eq_zero_of_natDegree_lt
          ((hz_deg k.1).trans_lt (by rw [Finset.mem_range] at hn; omega))
    calc z ^ k.1
        = ∑ i ∈ Finset.range (k.1 + 1),
            C (∑ j : Fin N, coord j ((z ^ k.1).coeff i) • (b j : D)) * X ^ i := by
          conv_lhs => rw [hsum]
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [← hW_expand _ (Submodule.subset_span ⟨k.1, Nat.le_of_lt_succ k.2, i,
            Nat.lt_succ_iff.mp (Finset.mem_range.mp hi), rfl⟩)]
      _ = ∑ i ∈ Finset.range (k.1 + 1), ∑ j : Fin N,
            C (algebraMap K D (coord j ((z ^ k.1).coeff i))) * X ^ i * C (b j : D) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [Algebra.smul_def, map_sum, map_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [mul_assoc, mul_assoc, ← Polynomial.commute_X_pow (C (b j : D))]
      _ = ∑ j : Fin N, (M k j).map (algebraMap K D) * C (b j : D) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [M, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C,
            Polynomial.map_pow, Polynomial.map_X, Finset.sum_mul]
  have hpow_eval : ∀ (c : K) (k : Fin (m + 1)),
      (x + c • y) ^ k.1 = ∑ j : Fin N, ((M k j).eval c) • (b j : D) := fun c k ↦ by
    have hzc : evalKPoly (K := K) c z = x + c • y := by
      have hcomm : y * algebraMap K D c = algebraMap K D c * y := (Algebra.commutes c y).symm
      simp [z, evalKPoly_C, evalKPoly_X, Algebra.smul_def, hcomm]
    have hk := congr_arg (evalKPoly (K := K) c) (hz_pow_eq k)
    rw [map_pow, hzc, map_sum] at hk
    refine hk.trans (Finset.sum_congr rfl fun j _ ↦ ?_)
    rw [map_mul, evalKPoly_map_algebraMap, evalKPoly_C, Algebra.smul_def]
  have hminor_zero : ∀ col : Fin (m + 1) → Fin N, (M.submatrix id col).det = 0 := fun col ↦ by
    refine Polynomial.funext fun c ↦ ?_
    rw [Polynomial.eval_zero, ← coe_evalRingHom, RingHom.map_det]
    let Mc : Matrix (Fin (m + 1)) (Fin (m + 1)) K :=
      (evalRingHom c).mapMatrix (M.submatrix id col)
    change Mc.det = 0
    rw [← Matrix.det_transpose]
    refine Matrix.exists_mulVec_eq_zero_iff.mp ?_
    let p := minpoly K (x + c • y)
    have hp_int := Algebra.IsIntegral.isIntegral (R := K) (x + c • y)
    let v : Fin (m + 1) → K := fun k ↦ p.coeff k.1
    have hv_ne : v ≠ 0 := fun hv0 ↦ by
      have h1 : p.coeff p.natDegree = 0 :=
        congr_fun hv0 ⟨p.natDegree, Nat.lt_succ_of_le (hm_le c)⟩
      exact one_ne_zero ((minpoly.monic hp_int).leadingCoeff.symm.trans h1)
    refine ⟨v, hv_ne, ?_⟩
    have hsum_zero : ∑ k : Fin (m + 1), v k • (x + c • y) ^ k.1 = 0 := by
      have hp_aeval : aeval (x + c • y) p = 0 := minpoly.aeval K _
      rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le (hm_le c)),
        ← Fin.sum_univ_eq_sum_range] at hp_aeval
      exact hp_aeval
    have hlin : ∑ j : Fin N, (∑ k : Fin (m + 1), v k * (M k j).eval c) • (b j : D) = 0 := by
      calc ∑ j : Fin N, (∑ k : Fin (m + 1), v k * (M k j).eval c) • (b j : D)
          = ∑ k : Fin (m + 1), v k • ∑ j : Fin N, ((M k j).eval c) • (b j : D) := by
            simp only [Finset.sum_smul, Finset.smul_sum, mul_smul]; exact Finset.sum_comm
        _ = ∑ k : Fin (m + 1), v k • (x + c • y) ^ k.1 :=
            Finset.sum_congr rfl fun k _ ↦ by rw [hpow_eval]
        _ = 0 := hsum_zero
    have hcoeff0 : ∀ j : Fin N, ∑ k : Fin (m + 1), v k * (M k j).eval c = 0 := fun j ↦
      Fintype.linearIndependent_iff.mp b.linearIndependent _ (Subtype.ext (by simpa using hlin)) j
    ext i; simp [Mc, Matrix.mulVec, dotProduct, mul_comm, hcoeff0 (col i)]
  let B₀ : Matrix (Fin m) (Fin N) K := fun i j ↦ (M i.castSucc j).eval c₀
  have hB₀_li : ∀ v : Fin m → K, (∀ j : Fin N, ∑ i : Fin m, v i * B₀ i j = 0) → v = 0 := by
    intro v hv
    have hsum : ∑ i : Fin m, v i • (x + c₀ • y) ^ i.1 = 0 := by
      calc ∑ i : Fin m, v i • (x + c₀ • y) ^ i.1
          = ∑ i : Fin m, v i • ∑ j : Fin N, B₀ i j • (b j : D) :=
            Finset.sum_congr rfl fun i _ ↦ by
              simpa [B₀] using congr_arg (v i • ·) (hpow_eval c₀ i.castSucc)
        _ = ∑ j : Fin N, (∑ i : Fin m, v i * B₀ i j) • (b j : D) := by
            simp only [Finset.sum_smul, Finset.smul_sum, mul_smul]; exact Finset.sum_comm
        _ = 0 := by simp [hv]
    let q : K[X] := ∑ i : Fin m, C (v i) * X ^ i.1
    have hq_aeval : aeval (x + c₀ • y) q = 0 := by simpa [q, map_sum, Algebra.smul_def] using hsum
    have hq_zero : q = 0 := by
      by_contra hq_ne
      have hle := Polynomial.natDegree_le_of_dvd (minpoly.dvd K _ hq_aeval) hq_ne
      have hq_deg : q.natDegree < m := (Polynomial.natDegree_sum_le _ _).trans_lt <|
        (Finset.sup_lt_iff hm_pos).mpr fun i _ ↦
          (Polynomial.natDegree_C_mul_X_pow_le _ _).trans_lt i.2
      omega
    ext i
    have hq_coeff := congr_arg (fun p : K[X] ↦ p.coeff i.1) hq_zero
    rw [coeff_sum_fin_C_mul_X_pow, dite_eq_left i.2, Polynomial.coeff_zero] at hq_coeff
    exact hq_coeff
  obtain ⟨col₀, hcol₀_det⟩ := exists_col_submatrix_det_ne_zero B₀ hB₀_li
  let A : Matrix (Fin m) (Fin m) K[X] := M.submatrix Fin.castSucc col₀
  let Δ : K[X] := A.det
  have hΔ_eval_c₀ : Δ.eval c₀ ≠ 0 := by
    have hA_map : (evalRingHom c₀).mapMatrix A = B₀.submatrix id col₀ := by
      ext i j; rfl
    rw [← coe_evalRingHom, RingHom.map_det, hA_map]; exact hcol₀_det
  have hΔ_ne : Δ ≠ 0 := fun h0 ↦ hΔ_eval_c₀ (by simp [h0])
  let h_tilde : Fin (m + 1) → K[X] := fun k ↦
    (-1) ^ (k.1 + m) * (M.submatrix k.succAbove col₀).det
  have hh_last : h_tilde (Fin.last m) = Δ := by
    have heq : (-1 : K[X]) ^ (m + m) = 1 := by
      rw [show m + m = 2 * m by omega, pow_mul]; norm_num
    simp [h_tilde, heq, Fin.succAbove_last, A, Δ]
  have hh_M : ∀ j : Fin N, ∑ k : Fin (m + 1), h_tilde k * M k j = 0 := fun j ↦ by
    let col_j : Fin (m + 1) → Fin N := Fin.snoc (α := fun _ ↦ Fin N) col₀ j
    have hdet0 := hminor_zero col_j
    rw [Matrix.det_succ_column _ (Fin.last m)] at hdet0
    rw [← hdet0]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hcol_last : col_j (Fin.last m) = j := by simp [col_j]
    have hsub : (M.submatrix id col_j).submatrix k.succAbove (Fin.last m).succAbove =
        M.submatrix k.succAbove col₀ := by ext i a; simp [col_j, Fin.succAbove_last]
    rw [hsub]
    simp only [h_tilde, Matrix.submatrix_apply, id_eq, hcol_last, Fin.val_last]
    ring
  have hh_z : ∑ k : Fin (m + 1), (h_tilde k).map (algebraMap K D) * z ^ k.1 = 0 := by
    calc ∑ k : Fin (m + 1), (h_tilde k).map (algebraMap K D) * z ^ k.1
        = ∑ k : Fin (m + 1), ∑ j : Fin N,
            ((h_tilde k * M k j).map (algebraMap K D)) * C (b j : D) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [hz_pow_eq k, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← mul_assoc, ← Polynomial.map_mul]
      _ = ∑ j : Fin N, (∑ k : Fin (m + 1), h_tilde k * M k j).map (algebraMap K D) *
            C (b j : D) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Polynomial.map_sum, Finset.sum_mul]
      _ = 0 := by simp [hh_M]
  refine ⟨h_tilde, Δ, hΔ_ne, hh_last, hh_z, ?_, ?_⟩
  · intro p n G hGm hGd ⟨Q, hQ⟩
    let v : Fin m → K[X] := fun k ↦ G.coeff k.1
    have hG_sum : G = ∑ k : Fin m, C (v k) * X ^ k.1 := by
      apply poly_ext; intro k
      rw [coeff_sum_fin_C_mul_X_pow]
      split_ifs with hk
      · rfl
      · exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hGd (not_lt.mp hk))
    have hevalG : evalInPoly K z G = ∑ j : Fin N,
        (∑ k : Fin m, v k * M k.castSucc j).map (algebraMap K D) * C (b j : D) := by
      calc evalInPoly K z G
          = ∑ k : Fin m, (v k).map (algebraMap K D) * z ^ k.1 := by
            conv_lhs => rw [hG_sum]
            simp only [map_sum, map_mul, map_pow, evalInPoly_C, evalInPoly_X]
        _ = ∑ k : Fin m, ∑ j : Fin N,
              ((v k * M k.castSucc j).map (algebraMap K D)) * C (b j : D) := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [← Fin.val_castSucc k, hz_pow_eq k.castSucc, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [← mul_assoc, ← Polynomial.map_mul]
        _ = ∑ j : Fin N, (∑ k : Fin m, v k * M k.castSucc j).map (algebraMap K D) *
              C (b j : D) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Polynomial.map_sum, Finset.sum_mul]
    have hdvd_row : ∀ i : Fin m, p ^ n ∣ (A.transpose *ᵥ v) i := fun i ↦ by
      let L : D →ₗ[K] K := coord (col₀ i)
      have h1 := congr_arg (mapLinearPoly L) hQ
      rw [hevalG, mapLinearPoly_sum, mapLinearPoly_map_mul] at h1
      have hleft : ∑ j : Fin N, mapLinearPoly L
          ((∑ k : Fin m, v k * M k.castSucc j).map (algebraMap K D) * C (b j : D)) =
          ∑ k : Fin m, v k * M k.castSucc (col₀ i) := by
        calc ∑ j : Fin N, mapLinearPoly L
              ((∑ k : Fin m, v k * M k.castSucc j).map (algebraMap K D) * C (b j : D))
            = ∑ j : Fin N, (∑ k : Fin m, v k * M k.castSucc j) *
                C (if j = col₀ i then (1 : K) else 0) := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [mapLinearPoly_map_mul, mapLinearPoly_C]; simp [L, hcoord_basis j (col₀ i)]
          _ = ∑ k : Fin m, v k * M k.castSucc (col₀ i) := by
              rw [Finset.sum_eq_single (col₀ i)]
              · simp
              · intro j _ hj; simp [hj]
              · intro hmem; exact absurd (Finset.mem_univ _) hmem
      rw [hleft] at h1
      have hAT : (A.transpose *ᵥ v) i = ∑ k : Fin m, v k * M k.castSucc (col₀ i) := by
        simp [A, Matrix.mulVec, dotProduct, mul_comm]
      rw [hAT, h1]; exact dvd_mul_right (p ^ n) _
    have hmul_adj : A.transpose.adjugate *ᵥ (A.transpose *ᵥ v) = Δ • v := by
      rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.det_transpose, Matrix.smul_mulVec,
        Matrix.one_mulVec]
    have hdvd_coord : p ^ n ∣ (A.transpose.adjugate *ᵥ (A.transpose *ᵥ v)) ⟨G.natDegree, hGd⟩ := by
      rw [Matrix.mulVec]
      exact Finset.dvd_sum fun i _ ↦ dvd_mul_of_dvd_right (hdvd_row i) _
    rw [hmul_adj] at hdvd_coord
    simpa [v, hGm.leadingCoeff] using hdvd_coord
  · intro c hc
    let B_c : Matrix (Fin m) (Fin N) K := fun i j ↦ (M i.castSucc j).eval c
    have hB_det : (B_c.submatrix id col₀).det ≠ 0 := by
      have hA_map : (evalRingHom c).mapMatrix A = B_c.submatrix id col₀ := by
        ext i j; rfl
      rw [← coe_evalRingHom, RingHom.map_det, hA_map] at hc; exact hc
    refine le_antisymm (hm_le c) ?_
    by_contra hlt
    have hlt' : (minpoly K (x + c • y)).natDegree < m := lt_of_not_ge hlt
    let p_c := minpoly K (x + c • y)
    have hpc_int := Algebra.IsIntegral.isIntegral (R := K) (x + c • y)
    let v : Fin m → K := fun k ↦ p_c.coeff k.1
    have hv_ne : v ≠ 0 := fun hv0 ↦ by
      have h1 : p_c.coeff p_c.natDegree = 0 := congr_fun hv0 ⟨p_c.natDegree, hlt'⟩
      exact one_ne_zero ((minpoly.monic hpc_int).leadingCoeff.symm.trans h1)
    have hsum_zero : ∑ k : Fin m, v k • (x + c • y) ^ k.1 = 0 := by
      have hpc_aeval : aeval (x + c • y) p_c = 0 := minpoly.aeval K _
      rw [Polynomial.aeval_eq_sum_range' hlt', ← Fin.sum_univ_eq_sum_range] at hpc_aeval
      exact hpc_aeval
    have hlin : ∑ j : Fin N, (∑ k : Fin m, v k * B_c k j) • (b j : D) = 0 := by
      calc ∑ j : Fin N, (∑ k : Fin m, v k * B_c k j) • (b j : D)
          = ∑ k : Fin m, v k • ∑ j : Fin N, B_c k j • (b j : D) := by
            simp only [Finset.sum_smul, Finset.smul_sum, mul_smul]; exact Finset.sum_comm
        _ = ∑ k : Fin m, v k • (x + c • y) ^ k.1 :=
            Finset.sum_congr rfl fun k _ ↦ by
              simpa [B_c] using congr_arg (v k • ·) (hpow_eval c k.castSucc).symm
        _ = 0 := hsum_zero
    have hcoeff0 : ∀ j : Fin N, ∑ k : Fin m, v k * B_c k j = 0 := fun j ↦
      Fintype.linearIndependent_iff.mp b.linearIndependent _ (Subtype.ext (by simpa using hlin)) j
    have hmul0 : (B_c.submatrix id col₀).transpose *ᵥ v = 0 := by
      ext i; simp [Matrix.mulVec, dotProduct, mul_comm, hcoeff0 (col₀ i)]
    exact hB_det ((Matrix.det_transpose (B_c.submatrix id col₀)).symm.trans
      (Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv_ne, hmul0⟩))

/-- **Generic monic annihilating polynomial along an affine line in a division algebra**:
let `K` be an infinite field and `D` an algebraic division `K`-algebra. If every element
`x + c • y` (`c : K`) has minimal-polynomial degree at most `m` and some `c₀ : K` attains
degree `m`, then there exist a monic polynomial `F : K[X][X]` of degree `m`, a nonzero
`Δ : K[X]`, and `e : ℕ` such that `F(0, Y) = (minpoly K x) ^ e` and
`F(c, Y) = minpoly K (x + c • y)` whenever `Δ.eval c ≠ 0`. -/
theorem exists_generic_minpoly_of_degree_le {K : Type u} {D : Type v}
    [Field K] [Infinite K] [DivisionRing D] [Algebra K D] [Algebra.IsAlgebraic K D]
    (x y : D) (m : ℕ)
    (hm_le : ∀ c : K, (minpoly K (x + c • y)).natDegree ≤ m)
    (hc₀ : ∃ c₀ : K, (minpoly K (x + c₀ • y)).natDegree = m) :
    ∃ (F : K[X][X]) (Δ : K[X]) (e : ℕ),
      F.Monic ∧ F.natDegree = m ∧ Δ ≠ 0 ∧
      F.map (evalRingHom 0) = (minpoly K x) ^ e ∧
      (∀ c : K, Δ.eval c ≠ 0 → F.map (evalRingHom c) = minpoly K (x + c • y)) := by
  classical
  obtain ⟨c₀, hc₀_deg⟩ := hc₀
  have hm_pos : 0 < m :=
    hc₀_deg ▸ minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral (R := K) (x + c₀ • y))
  obtain ⟨h_tilde, Δ, hΔ_ne, hh_last, hh_z, hadj, hdet_deg⟩ :=
    exists_poly_relation_and_adjugate x y m hm_le ⟨c₀, hc₀_deg⟩
  let z : D[X] := C x + X * C y
  let g : K[X] := Finset.univ.gcd h_tilde
  have hg_dvd : ∀ k : Fin (m + 1), g ∣ h_tilde k := fun k ↦ Finset.gcd_dvd (Finset.mem_univ k)
  have hg_ne : g ≠ 0 := fun hg0 ↦ by
    have h0 := hg_dvd (Fin.last m); rw [hg0, zero_dvd_iff, hh_last] at h0; exact hΔ_ne h0
  choose h hh_eq using hg_dvd
  have hh_last_ne : h (Fin.last m) ≠ 0 := fun h0 ↦ by
    have := hh_eq (Fin.last m); rw [h0, mul_zero, hh_last] at this; exact hΔ_ne this
  let H : K[X][X] := ∑ k : Fin (m + 1), C (h k) * X ^ k.1
  have hH_eval : evalInPoly K z H = 0 := by
    have hmul : g.map (algebraMap K D) * evalInPoly K z H = 0 := by
      calc g.map (algebraMap K D) * evalInPoly K z H
          = ∑ k : Fin (m + 1), (g * h k).map (algebraMap K D) * z ^ k.1 := by
            simp only [H, map_sum, map_mul, map_pow, evalInPoly_C, evalInPoly_X, Finset.mul_sum,
              Polynomial.map_mul, mul_assoc]
        _ = ∑ k : Fin (m + 1), (h_tilde k).map (algebraMap K D) * z ^ k.1 :=
            Finset.sum_congr rfl fun k _ ↦ by rw [← hh_eq k]
        _ = 0 := hh_z
    exact (mul_eq_zero.mp hmul).resolve_left
      ((Polynomial.map_ne_zero_iff (algebraMap K D).injective).mpr hg_ne)
  have hh_last_unit : IsUnit (h (Fin.last m)) := by
    by_contra hnot_unit
    obtain ⟨p, hp_irr, hp_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hnot_unit hh_last_ne
    have hp_deg : 1 ≤ p.natDegree := by
      by_contra hlt
      have hC := Polynomial.eq_C_of_natDegree_eq_zero (by omega : p.natDegree = 0)
      have hc_ne : p.coeff 0 ≠ 0 := fun h0' ↦ hp_irr.ne_zero (by rw [hC, h0', map_zero])
      exact hp_irr.not_isUnit (by rw [hC]; exact isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc_ne))
    let S_not := Finset.univ.filter fun k : Fin (m + 1) ↦ ¬ p ∣ h k
    have hS_ne : S_not.Nonempty := by
      by_contra hemp
      have hall : ∀ k : Fin (m + 1), p ∣ h k := fun k ↦ by
        by_contra hnd; exact hemp ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hnd⟩⟩
      have hdvd_g : g * p ∣ g := Finset.dvd_gcd fun k _ ↦ by
        rw [hh_eq k]; exact mul_dvd_mul_left g (hall k)
      exact hp_irr.not_isUnit (isUnit_of_dvd_one
        ((mul_dvd_mul_iff_left hg_ne).mp (by simpa using hdvd_g)))
    let r_fin := S_not.max' hS_ne
    have hr_spec := Finset.mem_filter.mp (S_not.max'_mem hS_ne)
    have hr_lt : r_fin.1 < m := lt_of_le_of_ne (Nat.le_of_lt_succ r_fin.2) fun heq ↦ by
      have hrf : S_not.max' hS_ne = Fin.last m := Fin.ext heq
      exact hr_spec.2 (by rwa [hrf])
    have hH_coeff : ∀ k : ℕ, H.coeff k = if hk : k < m + 1 then h ⟨k, hk⟩ else 0 :=
      coeff_sum_fin_C_mul_X_pow h
    have hcoeff_gt : ∀ k > r_fin.1, p ∣ H.coeff k := fun k hk ↦ by
      rw [hH_coeff]
      split_ifs with hkm
      · by_contra hnd
        exact absurd (S_not.le_max' ⟨k, hkm⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnd⟩))
          (not_le_of_gt (Fin.mk_lt_mk.mpr hk))
      · exact dvd_zero p
    have hH_r : H.coeff r_fin.1 = h r_fin := by rw [hH_coeff, dite_eq_left r_fin.2]
    obtain ⟨u₀, v₀, hbez⟩ := (hp_irr.coprime_iff_not_dvd.mpr hr_spec.2).symm
    rw [← hH_r] at hbez
    let n₀ := Δ.natDegree + 1
    obtain ⟨U, G, hGm, hGd, hU, ⟨E, hE⟩⟩ :=
      exists_weierstrass_factorization_mod_pow p H r_fin.1 u₀ v₀ hcoeff_gt hbez n₀ (by omega)
    have h1_uU : C p ∣ 1 - C u₀ * U := by
      have hbe : C u₀ * C (H.coeff r_fin.1) + C (v₀ * p) = (1 : K[X][X]) := by
        rw [← map_mul, ← map_add, hbez, map_one]
      rw [show 1 - C u₀ * U = C (v₀ * p) - C u₀ * (U - C (H.coeff r_fin.1)) by rw [← hbe]; ring]
      exact dvd_sub ⟨C v₀, by rw [map_mul]; ring⟩ (dvd_mul_of_dvd_right hU _)
    rcases h1_uU with ⟨W, hW⟩
    let pD := p.map (algebraMap K D)
    let uD := evalInPoly K z (C u₀ * U)
    let wD := evalInPoly K z W
    let gD := evalInPoly K z G
    have h_uD_eq : uD = 1 - pD * wD := by
      have h1 := congr_arg (evalInPoly K z) hW
      simp only [map_sub, map_one, map_mul, evalInPoly_C] at h1
      dsimp only [uD, pD, wD]
      rw [map_mul, evalInPoly_C, ← h1, sub_sub_cancel]
    have h_pn_uG : pD ^ n₀ ∣ uD * gD := by
      have h1 := congr_arg (evalInPoly K z) hE
      rw [map_sub, hH_eval, zero_sub, map_mul, map_mul, evalInPoly_C, Polynomial.map_pow] at h1
      have h2 : evalInPoly K z U * gD = pD ^ n₀ * (-evalInPoly K z E) := by
        rw [mul_neg, ← h1, neg_neg]
      have hcomm := commute_map_algebraMap_poly u₀ (pD ^ n₀)
      refine ⟨u₀.map (algebraMap K D) * (-evalInPoly K z E), ?_⟩
      calc uD * gD = u₀.map (algebraMap K D) * (evalInPoly K z U * gD) := by
            simp only [uD, map_mul, evalInPoly_C, mul_assoc]
        _ = pD ^ n₀ * (u₀.map (algebraMap K D) * (-evalInPoly K z E)) := by
            rw [h2, ← mul_assoc, hcomm.eq, mul_assoc]
    have h_tele : (∑ i ∈ Finset.range n₀, (pD * wD) ^ i) * uD = 1 - pD ^ n₀ * wD ^ n₀ := by
      rw [h_uD_eq, geom_sum_mul_neg, (commute_map_algebraMap_poly p wD).mul_pow]
    have hpD_gD : pD ^ n₀ ∣ gD := by
      have h1 : gD = (∑ i ∈ Finset.range n₀, (pD * wD) ^ i) * (uD * gD) +
          pD ^ n₀ * (wD ^ n₀ * gD) := by
        calc gD = ((∑ i ∈ Finset.range n₀, (pD * wD) ^ i) * uD + pD ^ n₀ * wD ^ n₀) * gD := by
              rw [h_tele, sub_add_cancel, one_mul]
          _ = _ := by rw [add_mul, mul_assoc, mul_assoc]
      rw [h1]
      rcases h_pn_uG with ⟨qD, hqD⟩
      have hcomm : Commute (∑ i ∈ Finset.range n₀, (pD * wD) ^ i) (pD ^ n₀) :=
        Commute.sum_left _ _ _ fun _ _ ↦ ((commute_map_algebraMap_poly p _).symm).pow_right n₀
      exact dvd_add ⟨(∑ i ∈ Finset.range n₀, (pD * wD) ^ i) * qD, by
        rw [hqD, ← mul_assoc, hcomm.eq, mul_assoc]⟩ (dvd_mul_right _ _)
    have hp_dvd_Δ : p ^ n₀ ∣ Δ :=
      hadj p n₀ G hGm (hGd ▸ hr_lt) (by rw [Polynomial.map_pow]; exact hpD_gD)
    have hdeg_le := Polynomial.natDegree_le_of_dvd hp_dvd_Δ hΔ_ne
    rw [Polynomial.natDegree_pow] at hdeg_le
    dsimp only [n₀] at hdeg_le
    nlinarith
  obtain ⟨u, hu⟩ := hh_last_unit
  let F : K[X][X] := C ((u⁻¹ : K[X]ˣ) : K[X]) * H
  have hF_coeff : ∀ k : ℕ,
      F.coeff k = if hk : k < m + 1 then ((u⁻¹ : K[X]ˣ) : K[X]) * h ⟨k, hk⟩ else 0 :=
    fun k ↦ by
      rw [Polynomial.coeff_C_mul, coeff_sum_fin_C_mul_X_pow]
      split_ifs <;> simp
  have hF_deg_le : F.natDegree ≤ m :=
    Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ by
      rw [hF_coeff, dite_eq_right (by omega)]
  have hF_coeff_m : F.coeff m = 1 := by
    rw [hF_coeff, dite_eq_left (Nat.lt_succ_self m),
      show (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) = Fin.last m from rfl, ← hu, Units.inv_mul]
  have hF_deg : F.natDegree = m :=
    Polynomial.natDegree_eq_of_le_of_coeff_ne_zero hF_deg_le (by rw [hF_coeff_m]; exact one_ne_zero)
  have hF_monic : F.Monic := by
    rw [Polynomial.Monic.def, Polynomial.leadingCoeff, hF_deg, hF_coeff_m]
  have hF_eval : evalInPoly K z F = 0 := by simp [F, map_mul, hH_eval]
  let F₀ : K[X] := F.map (evalRingHom 0)
  have hF₀_monic : F₀.Monic := hF_monic.map _
  have hF₀_deg : F₀.natDegree = m := (hF_monic.natDegree_map _).trans hF_deg
  have hx_int : IsIntegral K x := Algebra.IsIntegral.isIntegral (R := K) x
  have hmin_dvd : minpoly K x ∣ F₀ := minpoly.dvd K x <| by
    have h0 := congr_arg (evalKPoly (K := K) (0 : K)) hF_eval
    rw [evalKPoly_evalInPoly, zero_smul, add_zero, map_zero] at h0; exact h0
  let px := minpoly K x
  have hpx_monic : px.Monic := minpoly.monic hx_int
  have hpx_irr : Irreducible px := minpoly.irreducible hx_int
  have hpx_deg : 1 ≤ px.natDegree := minpoly.natDegree_pos hx_int
  let S_pow := (Finset.range (F₀.natDegree + 1)).filter fun e ↦ px ^ e ∣ F₀
  have hS_pow_ne : S_pow.Nonempty :=
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by simp⟩⟩
  let e := S_pow.max' hS_pow_ne
  obtain ⟨q, hq⟩ := (Finset.mem_filter.mp (S_pow.max'_mem hS_pow_ne)).2
  have he_pos : 1 ≤ e :=
    S_pow.le_max' 1 (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
      by simpa using hmin_dvd⟩)
  have hpx_ndvd_q : ¬ px ∣ q := fun ⟨r, hr⟩ ↦ by
    have hdvd_next : px ^ (e + 1) ∣ F₀ := ⟨r, by rw [hq, hr, pow_succ]; ring⟩
    have hle_deg := Polynomial.natDegree_le_of_dvd hdvd_next hF₀_monic.ne_zero
    rw [Polynomial.natDegree_pow] at hle_deg
    have := S_pow.le_max' (e + 1)
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by nlinarith), hdvd_next⟩)
    omega
  have hq_monic : q.Monic := by
    have hlc := congr_arg Polynomial.leadingCoeff hq
    rw [hF₀_monic.leadingCoeff, Polynomial.leadingCoeff_mul, (hpx_monic.pow e).leadingCoeff,
      one_mul] at hlc
    exact hlc.symm
  have hq_deg0 : q.natDegree = 0 := by
    by_contra hq_pos
    have hcop : IsCoprime (px ^ e) q := (hpx_irr.coprime_iff_not_dvd.mpr hpx_ndvd_q).pow_left
    have hdeg_sum : (px ^ e).natDegree + q.natDegree = m := by
      rw [← hF₀_deg, hq, (hpx_monic.pow e).natDegree_mul' hq_monic.ne_zero]
    have hpe_ge1 : 1 ≤ (px ^ e).natDegree := by rw [hpx_monic.natDegree_pow]; nlinarith
    let N₀ := Δ.natDegree + 1
    obtain ⟨G₁, G₂, hG₁m, hG₂m, hG₁d, hG₂d, _, _, ⟨E, hE⟩⟩ :=
      exists_hensel_coprime_lift_mod_X_pow F hF_monic (hpx_monic.pow e) hq_monic hcop hq
        (2 * N₀) (by omega)
    have h_eval_dvd : (X : D[X]) ^ (2 * N₀) ∣ evalInPoly K z G₁ * evalInPoly K z G₂ := by
      have h1 := congr_arg (evalInPoly K z) hE
      rw [map_sub, hF_eval, zero_sub, map_mul, map_mul, evalInPoly_C, Polynomial.map_pow,
        Polynomial.map_X] at h1
      exact ⟨-evalInPoly K z E, by rw [mul_neg, ← h1, neg_neg]⟩
    have hX_dvd_Δ : (X : K[X]) ^ N₀ ∣ Δ := by
      rcases X_pow_dvd_or_of_X_pow_two_mul_dvd h_eval_dvd with h1 | h2
      · exact hadj X N₀ G₁ hG₁m (by omega) (by rw [Polynomial.map_pow, Polynomial.map_X]; exact h1)
      · exact hadj X N₀ G₂ hG₂m (by omega) (by rw [Polynomial.map_pow, Polynomial.map_X]; exact h2)
    have hdeg_le := Polynomial.natDegree_le_of_dvd hX_dvd_Δ hΔ_ne
    simp [N₀] at hdeg_le
  refine ⟨F, Δ, e, hF_monic, hF_deg, hΔ_ne, ?_, ?_⟩
  · change F₀ = px ^ e
    rw [hq, Polynomial.eq_one_of_monic_natDegree_zero hq_monic hq_deg0, mul_one]
  · intro c hc
    have hFc_aeval : aeval (x + c • y) (F.map (evalRingHom c)) = 0 := by
      have h1 := congr_arg (evalKPoly (K := K) c) hF_eval
      rw [evalKPoly_evalInPoly, map_zero] at h1; exact h1
    exact eq_of_monic_dvd_monic_of_natDegree_eq
      (minpoly.monic (Algebra.IsIntegral.isIntegral (R := K) (x + c • y)))
      (hF_monic.map _) (minpoly.dvd K _ hFc_aeval)
      ((hdet_deg c hc).trans ((hF_monic.natDegree_map _).trans hF_deg).symm)

end PaperLib.RingTheory.DivisionRing
