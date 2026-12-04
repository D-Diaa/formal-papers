/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.Variety.AffineBezout

import TauCeti.RingTheory.KrullDimension.FiniteType

/-!
# Dimension and Degree Bounds for Rational Map Images

Irreducibility, affine dimension upper bounds, and projective-closure degree upper bounds for the
Zariski closures of single- and multi-denominator rational map images `K^d ⇢ K^n` over an infinite
field `K`, together with a sharpness witness on the affine parabola `(t, t²)`, proved under
standard Lean axioms.

## Main definitions

* `AlgebraicGeometry.singleDenomRationalMap`: single-denominator rational map
  `x ↦ (N_i(x) / G(x))_{i < n}` from `K^d` to `K^n`.
* `AlgebraicGeometry.singleDenomDomain`: principal open regularity domain `{x ∈ K^d | G(x) ≠ 0}`.
* `AlgebraicGeometry.singleDenomPullback`: `K`-algebra pullback
  `K[X₀, …, X_{n-1}] →ₐ[K] Frac(K[T₀, …, T_{d-1}])` sending `X i ↦ N i / G`.

## Main results

* `AlgebraicGeometry.nonempty_singleDenomDomain`: nonemptiness of `singleDenomDomain G` for `G ≠ 0`
  over an infinite field `K`.
* `AlgebraicGeometry.ker_singleDenomPullback_eq_vanishingIdeal`: the kernel of
  `singleDenomPullback N G` equals the vanishing ideal of the rational map image.
* `AlgebraicGeometry.isIrreducible_zariskiClosure_singleDenomRationalMap`: the Zariski closure of
  the image is a nonempty irreducible affine variety.
* `AlgebraicGeometry.varietyDim_zariskiClosure_singleDenomRationalMap_le`: dimension bound
  `varietyDim K V ≤ d`.
* `AlgebraicGeometry.varietyDegree_zariskiClosure_singleDenomRationalMap_le`: single-denominator
  degree bound `varietyDegree K V ≤ Δ ^ varietyDim K V`.
* `AlgebraicGeometry.singleDenom_rational_image_dim_and_degree`: combined irreducibility,
  dimension, and degree theorem for single-denominator rational map images.
* `AlgebraicGeometry.rational_image_dim_and_degree`: combined irreducibility, dimension, and degree
  theorem for multi-denominator rational map images with bound `(n * Δ) ^ varietyDim K V`.
* `AlgebraicGeometry.varietyDim_and_degree_parabola_finTwo`: sharpness witness showing the affine
  parabola `t ↦ (t, t²)` has dimension `1` and degree `2 = 2¹`.

## References

* J. Harris, *Algebraic Geometry: A First Course*, Graduate Texts in Mathematics 133, Springer,
  1992 (`doi:10.1007/978-1-4757-2189-8`).
* W. Fulton, *Intersection Theory*, Springer, 1998 (`doi:10.1007/978-1-4612-1700-8`).
* J. Heintz, *Definability and fast quantifier elimination in algebraically closed fields*,
  Theoretical Computer Science 24 (1983), 239–277 (`doi:10.1016/0304-3975(83)90002-6`).
* D. Cox, J. Little, D. O'Shea, *Ideals, Varieties, and Algorithms*, Undergraduate Texts in
  Mathematics, Springer, 2007 (`doi:10.1007/978-0-387-35651-8`).
* I. R. Shafarevich, *Basic Algebraic Geometry 1: Varieties in Projective Space*, Springer, 1994
  (`doi:10.1007/978-3-642-57908-0`).
-/

public section

open MvPolynomial TauCeti.GradedAlgebra
open scoped Cardinal DirectSum

attribute [local instance] MvPolynomial.gradedAlgebra

namespace AlgebraicGeometry

section RationalImages

universe u

variable {K : Type u} [Field K]

/-- Single-denominator rational map `x ↦ (N_i(x) / G(x))_{i < n}` from `K^d` to `K^n`. -/
noncomputable def singleDenomRationalMap {d n : ℕ} (N : Fin n → MvPolynomial (Fin d) K)
    (G : MvPolynomial (Fin d) K) (x : Fin d → K) : Fin n → K :=
  fun i ↦ MvPolynomial.aeval x (N i) / MvPolynomial.aeval x G

@[simp] theorem singleDenomRationalMap_apply {d n : ℕ} (N : Fin n → MvPolynomial (Fin d) K)
    (G : MvPolynomial (Fin d) K) (x : Fin d → K) (i : Fin n) :
    singleDenomRationalMap N G x i = MvPolynomial.aeval x (N i) / MvPolynomial.aeval x G := by
  rw [singleDenomRationalMap]

/-- Regularity domain `{x ∈ K^d | G(x) ≠ 0}` of a single-denominator rational map. -/
def singleDenomDomain {d : ℕ} (G : MvPolynomial (Fin d) K) : Set (Fin d → K) :=
  {x | MvPolynomial.aeval x G ≠ 0}

@[simp] theorem mem_singleDenomDomain_iff {d : ℕ} {G : MvPolynomial (Fin d) K} {x : Fin d → K} :
    x ∈ singleDenomDomain G ↔ MvPolynomial.aeval x G ≠ 0 :=
  Iff.rfl

/-- Over an infinite field `K`, every nonzero polynomial `G` is nonzero at some point of `K^d`. -/
theorem nonempty_singleDenomDomain [Infinite K] {d : ℕ} {G : MvPolynomial (Fin d) K}
    (hG : G ≠ 0) : (singleDenomDomain G).Nonempty := by
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty] at hemp
  have hmem : G ∈ MvPolynomial.vanishingIdeal K (Set.univ : Set (Fin d → K)) :=
    MvPolynomial.mem_vanishingIdeal_iff.mpr fun x _ ↦
      not_not.mp (Set.eq_empty_iff_forall_notMem.mp hemp x)
  rw [MvPolynomial.vanishingIdeal_univ, Submodule.mem_bot] at hmem
  exact hG hmem

/-- Pullback `K`-algebra map `K[X₀, …, X_{n-1}] →ₐ[K] Frac(K[T₀, …, T_{d-1}])`, `X i ↦ N i / G`. -/
noncomputable def singleDenomPullback {d n : ℕ} (N : Fin n → MvPolynomial (Fin d) K)
    (G : MvPolynomial (Fin d) K) :
    MvPolynomial (Fin n) K →ₐ[K] FractionRing (MvPolynomial (Fin d) K) :=
  aeval fun i ↦
    algebraMap (MvPolynomial (Fin d) K) (FractionRing (MvPolynomial (Fin d) K)) (N i) /
      algebraMap (MvPolynomial (Fin d) K) (FractionRing (MvPolynomial (Fin d) K)) G

@[simp] theorem singleDenomPullback_X {d n : ℕ} (N : Fin n → MvPolynomial (Fin d) K)
    (G : MvPolynomial (Fin d) K) (i : Fin n) :
    singleDenomPullback N G (X i) =
      algebraMap (MvPolynomial (Fin d) K) (FractionRing (MvPolynomial (Fin d) K)) (N i) /
        algebraMap (MvPolynomial (Fin d) K) (FractionRing (MvPolynomial (Fin d) K)) G := by
  rw [singleDenomPullback, aeval_X]

private lemma aeval_isHomogeneous_mul {A : Type*} [CommRing A] [Algebra K A] {N m : ℕ}
    {H : MvPolynomial (Fin N) K} (hH : H.IsHomogeneous m) (g : A) (z : Fin N → A) :
    aeval (fun k ↦ g * z k) H = g ^ m * aeval z H := by
  conv_lhs => rw [H.as_sum]
  conv_rhs => rw [H.as_sum]
  rw [map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hdeg : ∑ k : Fin N, s k = m := by
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using hH (mem_support_iff.mp hs)
  rw [aeval_monomial, aeval_monomial, Finsupp.prod_fintype _ _ (fun i ↦ pow_zero (g * z i)),
    Finsupp.prod_fintype _ _ (fun i ↦ pow_zero (z i))]
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdeg]
  ring

private lemma aeval_projHomogenize_cons_mul {A : Type*} [CommRing A] [Algebra K A] {n m : ℕ}
    {p : MvPolynomial (Fin n) K} (hp : p.totalDegree ≤ m) (g : A) (y : Fin n → A) :
    aeval (Fin.cons g (fun i ↦ g * y i)) (projHomogenize n m p) = g ^ m * aeval y p := by
  have hvec : Fin.cons g (fun i ↦ g * y i) =
      fun k ↦ g * Fin.cons (α := fun _ ↦ A) 1 y k :=
    funext fun k ↦ Fin.cases (by simp) (fun _ ↦ by simp) k
  rw [hvec, aeval_isHomogeneous_mul (isHomogeneous_projHomogenize n m p), ← Fin.insertNth_zero',
    ← TauCeti.aeval_dehomogenize, dehomogenize_zero_projHomogenize hp]

private lemma singleDenomPullback_mul_pow {d n m : ℕ} (N : Fin n → MvPolynomial (Fin d) K)
    {G : MvPolynomial (Fin d) K} (hG : G ≠ 0) {p : MvPolynomial (Fin n) K}
    (hp : p.totalDegree ≤ m) :
    (algebraMap (MvPolynomial (Fin d) K) (FractionRing (MvPolynomial (Fin d) K)) G) ^ m *
        singleDenomPullback N G p =
      algebraMap (MvPolynomial (Fin d) K) (FractionRing (MvPolynomial (Fin d) K))
        (aeval (Fin.cons G N) (projHomogenize n m p)) := by
  let F := FractionRing (MvPolynomial (Fin d) K)
  let ι := algebraMap (MvPolynomial (Fin d) K) F
  have hG_ne : ι G ≠ 0 := (map_ne_zero_iff ι (IsFractionRing.injective _ F)).mpr hG
  have hvec : Fin.cons (ι G) (fun i ↦ ι G * (ι (N i) / ι G)) = ι ∘ Fin.cons G N :=
    funext fun k ↦ Fin.cases rfl (fun i ↦ by simp [mul_div_cancel₀ _ hG_ne]) k
  rw [← aeval_algebraMap_apply F, ← hvec, aeval_projHomogenize_cons_mul hp]
  rfl

private lemma totalDegree_aeval_le {N M m Δ : ℕ} {H : MvPolynomial (Fin N) K}
    (hH : H.totalDegree ≤ m) {f : Fin N → MvPolynomial (Fin M) K}
    (hf : ∀ k, (f k).totalDegree ≤ Δ) : (aeval f H).totalDegree ≤ m * Δ := by
  conv_lhs => rw [H.as_sum]
  rw [map_sum]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun s hs ↦ ?_)
  rw [aeval_monomial, ← C_eq_algebraMap, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  have hsum : ∑ k : Fin N, s k ≤ m := by
    have hle := (le_totalDegree hs).trans hH
    rwa [Finsupp.sum_fintype _ _ fun _ ↦ rfl] at hle
  exact (MvPolynomial.totalDegree_finsetProd _ _).trans
    ((Finset.sum_le_sum fun k _ ↦ (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (hf k))).trans
      ((Finset.sum_mul _ _ _).symm.le.trans (Nat.mul_le_mul_right Δ hsum)))

/-- Over an infinite field `K`, the kernel of `singleDenomPullback N G` equals the vanishing ideal
of `singleDenomRationalMap N G '' singleDenomDomain G`. -/
theorem ker_singleDenomPullback_eq_vanishingIdeal [Infinite K] {d n : ℕ}
    (N : Fin n → MvPolynomial (Fin d) K) {G : MvPolynomial (Fin d) K} (hG : G ≠ 0) :
    RingHom.ker (singleDenomPullback N G).toRingHom =
      MvPolynomial.vanishingIdeal K (singleDenomRationalMap N G '' singleDenomDomain G) := by
  let F := FractionRing (MvPolynomial (Fin d) K)
  let ι := algebraMap (MvPolynomial (Fin d) K) F
  have hι_inj : Function.Injective ι := IsFractionRing.injective _ F
  have hG_ne : ι G ≠ 0 := (map_ne_zero_iff ι hι_inj).mpr hG
  ext p
  let m := p.totalDegree
  let q := aeval (Fin.cons G N) (projHomogenize n m p)
  have hid := singleDenomPullback_mul_pow N hG (le_refl m)
  have hker_iff : p ∈ RingHom.ker (singleDenomPullback N G).toRingHom ↔ q = 0 := by
    rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
    refine ⟨fun hp0 ↦ (injective_iff_map_eq_zero ι).mp hι_inj q ?_, fun hq0 ↦ ?_⟩
    · change ι q = 0
      rw [← hid, hp0, mul_zero]
    · have h0 : ι G ^ m * singleDenomPullback N G p = 0 := by
        rw [hid]
        change ι q = 0
        rw [hq0, map_zero]
      exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero m hG_ne)
  have hpt (x : Fin d → K) (hx : x ∈ singleDenomDomain G) :
      aeval x q = (aeval x G) ^ m * aeval (singleDenomRationalMap N G x) p := by
    have hcons : (fun k ↦ aeval x (Fin.cons (α := fun _ ↦ MvPolynomial (Fin d) K) G N k)) =
        Fin.cons (α := fun _ ↦ K) (aeval x G)
          (fun i ↦ aeval x G * singleDenomRationalMap N G x i) := by
      ext k
      refine Fin.cases rfl (fun i ↦ ?_) k
      rw [Fin.cons_succ, Fin.cons_succ, singleDenomRationalMap_apply, mul_div_cancel₀ _ hx]
    dsimp only [q]
    rw [comp_aeval_apply, hcons, aeval_projHomogenize_cons_mul (le_refl m)]
  rw [hker_iff, MvPolynomial.mem_vanishingIdeal_iff]
  refine ⟨fun hq0 y hy ↦ ?_, fun hvan ↦ ?_⟩
  · obtain ⟨x, hx, rfl⟩ := hy
    have h0 := hpt x hx
    rw [hq0, map_zero] at h0
    exact (mul_eq_zero.mp h0.symm).resolve_left (pow_ne_zero m hx)
  · have hGq : G * q ∈ MvPolynomial.vanishingIdeal K (Set.univ : Set (Fin d → K)) :=
      MvPolynomial.mem_vanishingIdeal_iff.mpr fun x _ ↦ by
        rw [map_mul]
        by_cases hx : aeval x G = 0
        · rw [hx, zero_mul]
        · rw [hpt x hx, hvan _ ⟨x, hx, rfl⟩, mul_zero, mul_zero]
    rw [MvPolynomial.vanishingIdeal_univ, Submodule.mem_bot] at hGq
    exact (mul_eq_zero.mp hGq).resolve_left hG

/-- Over an infinite field `K`, the Zariski closure of `singleDenomRationalMap N G '' U` (`G ≠ 0`)
is a nonempty Zariski-closed irreducible affine variety. -/
theorem isIrreducible_zariskiClosure_singleDenomRationalMap [Infinite K] {d n : ℕ}
    (N : Fin n → MvPolynomial (Fin d) K) {G : MvPolynomial (Fin d) K} (hG : G ≠ 0) :
    let V := MvPolynomial.zariskiClosure K (singleDenomRationalMap N G '' singleDenomDomain G)
    V.Nonempty ∧ IsAffineVariety K V ∧
      @IsIrreducible (Fin n → K) (affineZariskiTopology K (Fin n)) V := by
  intro V
  have hcl : IsAffineVariety K V := by
    rw [isAffineVariety_def]
    dsimp only [V]
    rw [MvPolynomial.zariskiClosure_apply]
    exact isClosed_affineZariski_zeroLocus _
  have hprime : (MvPolynomial.vanishingIdeal K V).IsPrime := by
    dsimp only [V]
    rw [MvPolynomial.vanishingIdeal_zariskiClosure,
      ← ker_singleDenomPullback_eq_vanishingIdeal N hG]
    exact RingHom.ker_isPrime _
  have hirr := isIrreducible_affineZariski_iff_isPrime_vanishingIdeal.mpr hprime
  exact ⟨hirr.1, hcl, hirr⟩

private lemma isTranscendenceBasis_fractionRing_mvPolynomial (d : ℕ) :
    IsTranscendenceBasis K
      (algebraMap (MvPolynomial (Fin d) K) (FractionRing (MvPolynomial (Fin d) K)) ∘
        (X : Fin d → MvPolynomial (Fin d) K)) := by
  have _ : Algebra.IsAlgebraic (MvPolynomial (Fin d) K) (FractionRing (MvPolynomial (Fin d) K)) :=
    IsLocalization.isAlgebraic (FractionRing (MvPolynomial (Fin d) K))
      (nonZeroDivisors (MvPolynomial (Fin d) K))
  exact (IsTranscendenceBasis.mvPolynomial (R := K) (ι := Fin d)).algebraMap_comp

private lemma trdeg_fractionRing_mvPolynomial (d : ℕ) :
    Algebra.trdeg K (FractionRing (MvPolynomial (Fin d) K)) = d := by
  simpa using
    (isTranscendenceBasis_fractionRing_mvPolynomial (K := K) d).lift_cardinalMk_eq_trdeg.symm

private lemma trdeg_quotient_eq_idealDim {n : ℕ} (P : Ideal (MvPolynomial (Fin n) K))
    [hP : P.IsPrime] : Algebra.trdeg K (MvPolynomial (Fin n) K ⧸ P) = idealDim P := by
  let A := MvPolynomial (Fin n) K ⧸ P
  have hkrull := ringKrullDim_quotient_eq_idealDim hP.ne_top
  rw [TauCeti.ringKrullDim_eq_toNat_trdeg (k := K) A] at hkrull
  have hnat : (Algebra.trdeg K A).toNat = idealDim P := by exact_mod_cast hkrull
  rw [← hnat, Cardinal.cast_toNat_of_lt_aleph0 (trdeg_lt_aleph0_of_finiteType (R := K) (S := A))]

private noncomputable def liftQuotientPullback {d n : ℕ} (N : Fin n → MvPolynomial (Fin d) K)
    (G : MvPolynomial (Fin d) K) (P : Ideal (MvPolynomial (Fin n) K))
    (hP : P = RingHom.ker (singleDenomPullback N G).toRingHom) :
    (MvPolynomial (Fin n) K ⧸ P) →ₐ[K] FractionRing (MvPolynomial (Fin d) K) :=
  Ideal.Quotient.liftₐ P (singleDenomPullback N G) fun _ hp ↦ RingHom.mem_ker.mp (hP ▸ hp)

private lemma injective_liftQuotientPullback {d n : ℕ} (N : Fin n → MvPolynomial (Fin d) K)
    (G : MvPolynomial (Fin d) K) (P : Ideal (MvPolynomial (Fin n) K))
    (hP : P = RingHom.ker (singleDenomPullback N G).toRingHom) :
    Function.Injective (liftQuotientPullback N G P hP) := by
  intro x y hxy
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective y
  refine Ideal.Quotient.eq.mpr (hP ▸ RingHom.mem_ker.mpr ?_)
  rw [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, map_sub, sub_eq_zero]
  exact hxy

/-- Over an infinite field `K`, the Zariski closure of `singleDenomRationalMap N G '' U` has
dimension at most `d`. -/
theorem varietyDim_zariskiClosure_singleDenomRationalMap_le [Infinite K] {d n : ℕ}
    (N : Fin n → MvPolynomial (Fin d) K) {G : MvPolynomial (Fin d) K} (hG : G ≠ 0) :
    varietyDim K
      (MvPolynomial.zariskiClosure K (singleDenomRationalMap N G '' singleDenomDomain G)) ≤ d := by
  let P := MvPolynomial.vanishingIdeal K
    (MvPolynomial.zariskiClosure K (singleDenomRationalMap N G '' singleDenomDomain G))
  have hP_eq : P = RingHom.ker (singleDenomPullback N G).toRingHom := by
    dsimp only [P]
    rw [MvPolynomial.vanishingIdeal_zariskiClosure, ker_singleDenomPullback_eq_vanishingIdeal N hG]
  have _ : P.IsPrime := hP_eq ▸ RingHom.ker_isPrime _
  have hle := trdeg_le_of_injective (liftQuotientPullback N G P hP_eq)
    (injective_liftQuotientPullback N G P hP_eq)
  rw [trdeg_quotient_eq_idealDim P, trdeg_fractionRing_mvPolynomial d] at hle
  rw [varietyDim_def]
  exact_mod_cast hle

private lemma preHilbertPoly_comp_linear (d Δ : ℕ) :
    let Q := (Polynomial.preHilbertPoly ℚ d 0).comp (Polynomial.C (Δ : ℚ) * Polynomial.X)
    Q.natDegree ≤ d ∧ (d.factorial : ℚ) * Q.coeff d = (Δ : ℚ) ^ d ∧
      ∀ m : ℕ, Q.eval (m : ℚ) = ((m * Δ + d).choose d : ℚ) := by
  intro Q
  let H₀ := Polynomial.preHilbertPoly ℚ d 0
  have hH₀_deg : H₀.natDegree = d := Polynomial.natDegree_preHilbertPoly ℚ d 0
  have hQ_deg : Q.natDegree ≤ d := Polynomial.natDegree_comp_le.trans (by
    rw [hH₀_deg]
    refine (Nat.mul_le_mul_left d ?_).trans (Nat.mul_one d).le
    simpa using Polynomial.natDegree_C_mul_X_pow_le (Δ : ℚ) 1)
  have hQ_exp : Q = ∑ k ∈ Finset.range (d + 1),
      Polynomial.C (H₀.coeff k * (Δ : ℚ) ^ k) * Polynomial.X ^ k := by
    change H₀.comp (Polynomial.C (Δ : ℚ) * Polynomial.X) = _
    conv_lhs => rw [H₀.as_sum_range' (d + 1) (hH₀_deg ▸ Nat.lt_succ_self d)]
    simp only [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.sum_comp, Polynomial.mul_comp,
      Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [mul_pow, ← Polynomial.C_pow, ← mul_assoc, ← Polynomial.C_mul]
  have hQ_coeff : (d.factorial : ℚ) * Q.coeff d = (Δ : ℚ) ^ d := by
    rw [hQ_exp, ← Polynomial.lcoeff_apply, map_sum, Finset.sum_eq_single d]
    · rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self, mul_one,
        show H₀.coeff d = (d.factorial : ℚ)⁻¹ from Polynomial.coeff_preHilbertPoly_self ℚ d 0,
        ← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)), one_mul]
    · intro k _ hkd
      rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        ite_eq_right_iff.mpr fun h ↦ absurd h.symm hkd, mul_zero]
    · exact fun hnot ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_self d)) hnot
  refine ⟨hQ_deg, hQ_coeff, fun m ↦ ?_⟩
  dsimp only [Q]
  rw [Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    mul_comm (Δ : ℚ), ← Nat.cast_mul,
    Polynomial.preHilbertPoly_eq_choose_add_sub ℚ d (Nat.zero_le _), Nat.sub_zero]

private lemma idealDegree_le_pow_of_idealDim_eq [Infinite K] {d n Δ : ℕ}
    (N : Fin n → MvPolynomial (Fin d) K) {G : MvPolynomial (Fin d) K} (hG : G ≠ 0)
    (hN : ∀ i, (N i).totalDegree ≤ Δ) (hGΔ : G.totalDegree ≤ Δ)
    (hdim : idealDim (MvPolynomial.vanishingIdeal K
      (singleDenomRationalMap N G '' singleDenomDomain G)) = d) :
    idealDegree (MvPolynomial.vanishingIdeal K
      (singleDenomRationalMap N G '' singleDenomDomain G)) ≤ Δ ^ d := by
  let P := MvPolynomial.vanishingIdeal K (singleDenomRationalMap N G '' singleDenomDomain G)
  have hP_ker : P = RingHom.ker (singleDenomPullback N G).toRingHom :=
    (ker_singleDenomPullback_eq_vanishingIdeal N hG).symm
  have _ : P.IsPrime := hP_ker ▸ RingHom.ker_isPrime _
  have hFG : ∀ k : Fin (n + 1),
      (Fin.cons (α := fun _ ↦ MvPolynomial (Fin d) K) G N k).totalDegree ≤ Δ := Fin.cases hGΔ hN
  -- Step 1: Identify homogeneous polynomials annihilated by `aeval (Fin.cons G N)` with `P^hom`.
  have haev0_iff {e : ℕ} {H : MvPolynomial (Fin (n + 1)) K} (hH : H.IsHomogeneous e) :
      aeval (Fin.cons G N) H = 0 ↔ TauCeti.dehomogenize 0 H ∈ P := by
    have hid := singleDenomPullback_mul_pow N hG
      ((TauCeti.totalDegree_dehomogenize_le 0 H).trans hH.totalDegree_le)
    rw [projHomogenize_dehomogenize_zero hH] at hid
    have hG_ne :
        algebraMap (MvPolynomial (Fin d) K) (FractionRing (MvPolynomial (Fin d) K)) G ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hG
    rw [hP_ker, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
    refine ⟨fun ha0 ↦ ?_, fun hp0 ↦ (injective_iff_map_eq_zero
      (algebraMap (MvPolynomial (Fin d) K) (FractionRing (MvPolynomial (Fin d) K)))).mp
        (IsFractionRing.injective _ _) _ (by rw [← hid, hp0, mul_zero])⟩
    rw [ha0, map_zero] at hid
    exact (mul_eq_zero.mp hid).resolve_left (pow_ne_zero e hG_ne)
  -- Step 2: Embed the `m`-th graded piece of `K[Y₀, …, Yₙ] / P^hom` into `(R_d)_{≤ mΔ}`.
  have hH_le (m : ℕ) :
      MvPolynomial.hilbertFunction (P.homogenization 0).toIdeal m ≤ (m * Δ + d).choose d := by
    let ψ : MvPolynomial (Fin (n + 1)) K →ₐ[K] MvPolynomial (Fin d) K := aeval (Fin.cons G N)
    have hker : ∀ H ∈ (P.homogenization 0).toIdeal, ψ H = 0 := fun H hH ↦ by
      rw [← sum_homogeneousComponent H, map_sum]
      exact Finset.sum_eq_zero fun e _ ↦
        (haev0_iff (homogeneousComponent_isHomogeneous e H)).mpr
          (Ideal.mem_homogenization_iff.mp hH e)
    let Θ : quotientPiece (homogeneousSubmodule (Fin (n + 1)) K)
        (P.homogenization 0).toIdeal m →ₗ[K] restrictTotalDegree (Fin d) K (m * Δ) :=
      LinearMap.codRestrict (restrictTotalDegree (Fin d) K (m * Δ))
        ((Ideal.Quotient.liftₐ (P.homogenization 0).toIdeal ψ hker).toLinearMap.comp
          (quotientPiece _ _ m).subtype) fun ⟨y, hy⟩ ↦ by
          obtain ⟨H, hHm, rfl⟩ := (mem_quotientPiece_iff _ _).mp hy
          rw [mem_restrictTotalDegree]
          exact totalDegree_aeval_le ((mem_homogeneousSubmodule m H).mp hHm).totalDegree_le hFG
    have hΘ_inj : Function.Injective Θ := by
      rw [injective_iff_map_eq_zero]
      rintro ⟨y, hy⟩ h0
      obtain ⟨H, hHm, rfl⟩ := (mem_quotientPiece_iff _ _).mp hy
      have hH_hom := (mem_homogeneousSubmodule m H).mp hHm
      exact Subtype.ext (Ideal.Quotient.eq_zero_iff_mem.mpr
        ((Ideal.mem_homogenization_iff_of_isHomogeneous hH_hom).mpr
          ((haev0_iff hH_hom).mp (congrArg Subtype.val h0))))
    have hfr := TauCeti.finrank_restrictTotalDegree (Fin d) K (m * Δ)
    rw [Fintype.card_fin] at hfr
    rw [hilbertFunction_eq_finrank_quotientPiece, ← hfr]
    exact LinearMap.finrank_le_finrank_of_injective hΘ_inj
  -- Step 3: Compare leading coefficients of the Hilbert polynomial and `m ↦ (mΔ + d).choose d`.
  obtain ⟨hPP_deg, _, hPP_lc⟩ := exists_hilbertPoly_homogenization P
  rw [hdim] at hPP_deg hPP_lc
  obtain ⟨hQ_deg, hQ_lc, hQ_ev⟩ := preHilbertPoly_comp_linear d Δ
  obtain ⟨M₀, hM₀⟩ :=
    eventually_hilbertFunction_eq_eval_idealHilbertPoly (P.homogenization 0).isHomogeneous
  have hev_le : ∀ m ≥ M₀, (idealHilbertPoly (P.homogenization 0).toIdeal).eval (m : ℚ) ≤
      ((Polynomial.preHilbertPoly ℚ d 0).comp
        (Polynomial.C (Δ : ℚ) * Polynomial.X)).eval (m : ℚ) := fun m hm ↦ by
    rw [← hM₀ m hm, hQ_ev m]
    exact_mod_cast hH_le m
  have hmul := mul_le_mul_of_nonneg_left
    (coeff_le_coeff_of_eventually_eval_le hPP_deg.le hQ_deg hev_le)
    (Nat.cast_nonneg d.factorial : (0 : ℚ) ≤ _)
  rw [hPP_lc, hQ_lc, ← Nat.cast_pow] at hmul
  exact_mod_cast hmul

private noncomputable def specCoord {d : ℕ} (j : Fin (d + 1)) (c : K) :
    MvPolynomial (Fin (d + 1)) K →ₐ[K] MvPolynomial (Fin d) K :=
  MvPolynomial.aeval (j.insertNth (α := fun _ ↦ MvPolynomial (Fin d) K) (C c) X)

private lemma totalDegree_specCoord_le {d : ℕ} (j : Fin (d + 1)) (c : K)
    (p : MvPolynomial (Fin (d + 1)) K) : (specCoord j c p).totalDegree ≤ p.totalDegree := by
  rw [specCoord, ← Nat.mul_one p.totalDegree]
  refine totalDegree_aeval_le (le_refl p.totalDegree) fun k ↦ ?_
  rcases eq_or_ne k j with rfl | hne
  · simp
  · obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hne
    simp [totalDegree_X]

private lemma aeval_specCoord {d : ℕ} (j : Fin (d + 1)) (c : K)
    (p : MvPolynomial (Fin (d + 1)) K) (y : Fin d → K) :
    aeval y (specCoord j c p) = aeval (j.insertNth c y) p := by
  rw [specCoord, comp_aeval_apply]
  refine congrArg (fun f ↦ aeval f p) (funext fun k ↦ ?_)
  rcases eq_or_ne k j with rfl | hne
  · simp
  · obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hne
    simp

private lemma eval_cleared_coeff {S F : Type*} [CommRing S] [CommRing F] [Algebra K S]
    [Algebra K F] [Algebra S F] [IsScalarTower K S F] {d : ℕ}
    (g : S) (x₀ : S) (W : Fin d → S) (y₀ : F) (w : Fin d → F)
    (hx₀ : algebraMap S F x₀ = y₀) (hw : ∀ l, algebraMap S F g * w l = algebraMap S F (W l))
    {D : ℕ} {Q : MvPolynomial (Fin (d + 1)) K} (hQ : Q.totalDegree ≤ D) :
    algebraMap S F (aeval (Fin.cons g (Fin.cons (x₀ * g) W)) (projHomogenize (d + 1) D Q)) =
      (algebraMap S F g) ^ D * aeval (Fin.cons y₀ w) Q := by
  have hvec : algebraMap S F ∘ Fin.cons g (Fin.cons (x₀ * g) W) =
      Fin.cons (α := fun _ ↦ F) (algebraMap S F g)
        (fun m ↦ algebraMap S F g * Fin.cons (α := fun _ ↦ F) y₀ w m) := by
    ext m
    refine Fin.cases rfl (fun m' ↦ Fin.cases ?_ (fun l ↦ ?_) m') m
    · simp only [Function.comp_apply, Fin.cons_zero, Fin.cons_succ, map_mul, hx₀, mul_comm]
    · simp only [Function.comp_apply, Fin.cons_succ, ← hw l]
  rw [← aeval_algebraMap_apply F, hvec, aeval_projHomogenize_cons_mul hQ]

private lemma eq_of_le_of_idealDim_le {n : ℕ} {P P' : Ideal (MvPolynomial (Fin n) K)}
    [hP : P.IsPrime] [hP' : P'.IsPrime] (hle : P ≤ P') (hdim : idealDim P ≤ idealDim P') :
    P' = P := by
  refine le_antisymm ?_ hle
  by_contra hnot
  have hdrop := TauCeti.ringKrullDim_quotient_add_one_le_of_lt
    (lt_of_le_of_ne hle fun heq ↦ hnot heq.symm.le)
  rw [ringKrullDim_quotient_eq_idealDim hP'.ne_top,
    ringKrullDim_quotient_eq_idealDim hP.ne_top] at hdrop
  have : idealDim P' + 1 ≤ idealDim P := by exact_mod_cast hdrop
  omega

private lemma isAlgebraic_of_specCoord_relation {d M D nDeg : ℕ}
    (j : Fin (d + 1)) (c : K) (k : Fin d)
    {G : MvPolynomial (Fin (d + 1)) K} (hGc_ne : specCoord j c G ≠ 0)
    (W : Fin d → MvPolynomial (Fin (d + 1)) K)
    (Q : ℕ → MvPolynomial (Fin (d + 1)) K)
    (hQ_deg : ∀ e ∈ Finset.range (nDeg + 1), (Q e).totalDegree ≤ D)
    (R : ℕ → MvPolynomial (Fin (d + 1)) K)
    (hR_def : ∀ e, R e =
      aeval (Fin.cons (G ^ M) (Fin.cons (X j * G ^ M) W)) (projHomogenize (d + 1) D (Q e)))
    (hR_rel : ∑ e ∈ Finset.range (nDeg + 1), R e * X (j.succAbove k) ^ e = 0)
    (hR_lead_ne : specCoord j c (R nDeg) ≠ 0)
    (w' : Fin d → FractionRing (MvPolynomial (Fin d) K))
    (hw'_eq : ∀ l,
      algebraMap (MvPolynomial (Fin d) K) (FractionRing (MvPolynomial (Fin d) K))
          (specCoord j c G) ^ M * w' l =
        algebraMap (MvPolynomial (Fin d) K) (FractionRing (MvPolynomial (Fin d) K))
          (specCoord j c (W l))) :
    IsAlgebraic (Algebra.adjoin K (Set.range w'))
      (algebraMap (MvPolynomial (Fin d) K) (FractionRing (MvPolynomial (Fin d) K)) (X k)) := by
  let S' := MvPolynomial (Fin d) K
  let F' := FractionRing S'
  let ιS' := algebraMap S' F'
  have hιS'_inj : Function.Injective ιS' := IsFractionRing.injective S' F'
  let G' : S' := specCoord j c G
  have hG'_ne : ιS' G' ≠ 0 := (map_ne_zero_iff ιS' hιS'_inj).mpr hGc_ne
  let A'₀ := Algebra.adjoin K (Set.range w')
  let y' : Fin (d + 1) → F' := Fin.cons (algebraMap K F' c) w'
  have hy'_mem (m : Fin (d + 1)) : y' m ∈ A'₀ :=
    Fin.cases (A'₀.algebraMap_mem c) (fun l ↦ Algebra.subset_adjoin ⟨l, rfl⟩) m
  let coeffA' (e : ℕ) : A'₀ := aeval (fun m ↦ (⟨y' m, hy'_mem m⟩ : A'₀)) (Q e)
  have hRkc_F' (e : ℕ) (he : e ∈ Finset.range (nDeg + 1)) :
      ιS' (specCoord j c (R e)) = (ιS' G' ^ M) ^ D * (coeffA' e : F') := by
    have hcomm : specCoord j c (R e) = aeval (Fin.cons (G' ^ M) (Fin.cons (C c * G' ^ M)
        (fun l ↦ specCoord j c (W l)))) (projHomogenize (d + 1) D (Q e)) := by
      rw [hR_def e, comp_aeval_apply]
      refine congrArg (fun f ↦ aeval f _) (funext fun m ↦ Fin.cases (by simp [G'])
        (fun m' ↦ Fin.cases ?_ (fun _ ↦ rfl) m') m)
      rw [Fin.cons_succ, Fin.cons_zero, Fin.cons_succ, Fin.cons_zero, map_mul, map_pow]
      exact congrArg (· * _) (by simp [specCoord])
    have h := eval_cleared_coeff (K := K) (G' ^ M) (C c) (fun l ↦ specCoord j c (W l))
      (algebraMap K F' c) w' (by rw [C_eq_algebraMap, ← IsScalarTower.algebraMap_apply])
      (fun l ↦ by rw [map_pow]; exact hw'_eq l) (hQ_deg e he)
    rw [hcomm, h, map_pow,
      show (coeffA' e : F') = aeval y' (Q e) from comp_aeval_apply _ A'₀.val (Q e)]
  let P'k : Polynomial A'₀ := ∑ e ∈ Finset.range (nDeg + 1), Polynomial.monomial e (coeffA' e)
  have hP'k_ne : P'k ≠ 0 := fun h0 ↦ by
    have hc0 : coeffA' nDeg = 0 := by
      have h := congrArg (Polynomial.lcoeff A'₀ nDeg) h0
      rw [map_zero] at h
      dsimp only [P'k] at h
      rw [map_sum, Finset.sum_eq_single nDeg] at h
      · simpa [Polynomial.lcoeff_apply] using h
      · intro e _ he
        simp [Polynomial.lcoeff_apply, Polynomial.coeff_monomial, he]
      · exact fun hn ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) hn
    have he := hRkc_F' nDeg (Finset.mem_range.mpr (Nat.lt_succ_self _))
    rw [hc0, ZeroMemClass.coe_zero, mul_zero] at he
    exact hR_lead_ne ((injective_iff_map_eq_zero ιS').mp hιS'_inj _ he)
  have hP'k_eval : Polynomial.aeval (ιS' (X k)) P'k = 0 := by
    have hrel' : ιS' (specCoord j c
        (∑ e ∈ Finset.range (nDeg + 1), R e * X (j.succAbove k) ^ e)) = 0 := by
      rw [hR_rel, map_zero, map_zero]
    simp only [map_sum, map_mul, map_pow,
      show specCoord j c (X (j.succAbove k)) = X k by simp [specCoord]] at hrel'
    have hmul0 : (ιS' G' ^ M) ^ D * Polynomial.aeval (ιS' (X k)) P'k = 0 := by
      dsimp only [P'k]
      rw [map_sum, Finset.mul_sum, ← hrel']
      refine Finset.sum_congr rfl fun e he ↦ ?_
      rw [Polynomial.aeval_monomial]
      change (ιS' G' ^ M) ^ D * ((coeffA' e : F') * (ιS' (X k)) ^ e) = _
      rw [← mul_assoc, ← hRkc_F' e he]
    exact (mul_eq_zero.mp hmul0).resolve_left (pow_ne_zero _ (pow_ne_zero M hG'_ne))
  exact ⟨P'k, hP'k_ne, hP'k_eval⟩

private lemma exists_specialization_vanishingIdeal_eq [Infinite K] {d n : ℕ}
    (N : Fin n → MvPolynomial (Fin (d + 1)) K) {G : MvPolynomial (Fin (d + 1)) K} (hG : G ≠ 0)
    (hlt : idealDim (MvPolynomial.vanishingIdeal K
      (singleDenomRationalMap N G '' singleDenomDomain G)) < d + 1) :
    ∃ (j : Fin (d + 1)) (c : K), specCoord j c G ≠ 0 ∧
      MvPolynomial.vanishingIdeal K
        (singleDenomRationalMap (fun i ↦ specCoord j c (N i)) (specCoord j c G) ''
          singleDenomDomain (specCoord j c G)) =
      MvPolynomial.vanishingIdeal K (singleDenomRationalMap N G '' singleDenomDomain G) := by
  classical
  -- Step 1: Extend a transcendence basis `s₀` of `K[X]/P` to a transcendence basis `u` of `F`
  -- containing a coordinate `t j ∉ s₀`, and index `u \ {t j}` by `w : Fin d → F`.
  let S := MvPolynomial (Fin (d + 1)) K
  let F := FractionRing S
  let ιS := algebraMap S F
  have hιS_inj : Function.Injective ιS := IsFractionRing.injective S F
  let P := MvPolynomial.vanishingIdeal K (singleDenomRationalMap N G '' singleDenomDomain G)
  have hP_ker : P = RingHom.ker (singleDenomPullback N G).toRingHom :=
    (ker_singleDenomPullback_eq_vanishingIdeal N hG).symm
  have _ : P.IsPrime := hP_ker ▸ RingHom.ker_isPrime _
  let A := MvPolynomial (Fin n) K ⧸ P
  let r := idealDim P
  let ιA := liftQuotientPullback N G P hP_ker
  have hιA_inj := injective_liftQuotientPullback N G P hP_ker
  obtain ⟨B₀, hB₀⟩ := exists_isTranscendenceBasis (R := K) (A := A)
  have hB₀_card : #B₀ = (r : Cardinal.{u}) :=
    hB₀.cardinalMk_eq_trdeg.trans (trdeg_quotient_eq_idealDim P)
  let s₀ : Set F := ιA '' B₀
  have hs₀_card : #s₀ = (r : Cardinal.{u}) := (Cardinal.mk_image_eq hιA_inj).trans hB₀_card
  have hs₀_ind : AlgebraicIndepOn K id s₀ := show AlgebraicIndependent K ((↑) : s₀ → F) from
    (hB₀.1.map' hιA_inj).to_subtype_range'
      ((Set.range_comp (⇑ιA) Subtype.val).trans (congrArg (⇑ιA '' ·) Subtype.range_coe))
  let t : Fin (d + 1) → F := fun m ↦ ιS (X m)
  have ht_tb : IsTranscendenceBasis K t := isTranscendenceBasis_fractionRing_mvPolynomial (d + 1)
  have _ : Algebra.IsAlgebraic (Algebra.adjoin K (s₀ ∪ Set.range t)) F :=
    ht_tb.isAlgebraic_iff.mpr fun m ↦ isAlgebraic_algebraMap
      (⟨t m, Algebra.subset_adjoin (Set.mem_union_right _ ⟨m, rfl⟩)⟩ :
        Algebra.adjoin K (s₀ ∪ Set.range t))
  obtain ⟨u, hs₀u, hu_sub, hu⟩ := exists_isTranscendenceBasis_between (R := K) (A := F) s₀
    (s₀ ∪ Set.range t) Set.subset_union_left hs₀_ind
  have hu_card : #u = ((d + 1 : ℕ) : Cardinal.{u}) :=
    hu.cardinalMk_eq_trdeg.trans (trdeg_fractionRing_mvPolynomial (d + 1))
  have hfin_u : u.Finite :=
    Cardinal.lt_aleph0_iff_set_finite.mp (hu_card ▸ Cardinal.natCast_lt_aleph0)
  have hnot_sub : ¬(u ⊆ s₀) := fun hsub ↦ by
    have hle := Cardinal.mk_le_mk_of_subset hsub
    rw [hu_card, hs₀_card, Nat.cast_le] at hle
    dsimp only [r, P] at hle
    omega
  obtain ⟨y₀, hy₀u, hy₀s⟩ := Set.not_subset.mp hnot_sub
  obtain ⟨j, rfl⟩ : ∃ j : Fin (d + 1), t j = y₀ := (hu_sub hy₀u).resolve_left hy₀s
  let U'_fin := hfin_u.toFinset.erase (t j)
  have hU'_card : U'_fin.card = d := by
    have h : #((hfin_u.toFinset : Finset F) : Set F) = (hfin_u.toFinset.card : Cardinal.{u}) :=
      Cardinal.mk_coe_finset
    rw [Set.Finite.coe_toFinset, hu_card, Nat.cast_inj] at h
    rw [Finset.card_erase_of_mem (hfin_u.mem_toFinset.mpr hy₀u), ← h]
    rfl
  let eU' : Fin d ≃ U'_fin := ((Finset.equivFin U'_fin).trans (finCongr hU'_card)).symm
  let w : Fin d → F := fun l ↦ (eU' l).1
  have hw_cons_inj : Function.Injective (Fin.cons (t j) w) := fun a b hab ↦ by
    rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨l, rfl⟩ <;>
      rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨l', rfl⟩
    · rfl
    · exact absurd hab.symm (Finset.mem_erase.mp (eU' l').2).1
    · exact absurd hab (Finset.mem_erase.mp (eU' l).2).1
    · exact congrArg Fin.succ (eU'.injective (Subtype.ext hab))
  have hw_cons_rng : Set.range (Fin.cons (t j) w) = u := by
    ext z
    simp only [Set.mem_range]
    refine ⟨fun ⟨a, ha⟩ ↦ ha ▸ ?_, fun hzu ↦ ?_⟩
    · exact Fin.cases hy₀u (fun l ↦ hfin_u.mem_toFinset.mp (Finset.erase_subset _ _ (eU' l).2)) a
    · by_cases hzj : z = t j
      · exact ⟨0, hzj.symm⟩
      · exact ⟨(eU'.symm ⟨z, Finset.mem_erase.mpr ⟨hzj, hfin_u.mem_toFinset.mpr hzu⟩⟩).succ,
          by simp [w]⟩
  have hcons_tb : IsTranscendenceBasis K (Fin.cons (t j) w) :=
    (isTranscendenceBasis_subtype_range hw_cons_inj).mp
      (hu.to_subtype_range' (Subtype.range_coe.trans hw_cons_rng.symm))
  -- Step 2: Clear denominators of `w` by a common power `G ^ M`.
  have hex_p (l : Fin d) (hl : w l ∈ s₀) : ∃ p : MvPolynomial (Fin n) K,
      singleDenomPullback N G p = w l := by
    obtain ⟨b, _, hb⟩ := hl
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective b
    exact ⟨p, hb⟩
  have hex_k (l : Fin d) (hl : w l ∉ s₀) : ∃ k : Fin d, t (j.succAbove k) = w l := by
    have hwu : w l ∈ u := hfin_u.mem_toFinset.mp (Finset.erase_subset _ _ (eU' l).2)
    obtain ⟨m, hm⟩ := (hu_sub hwu).resolve_left hl
    have hmj : m ≠ j := fun h ↦ (Finset.mem_erase.mp (eU' l).2).1 (hm.symm.trans (congrArg t h))
    obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hmj
    exact ⟨k, hm⟩
  let deg (l : Fin d) : ℕ :=
    if hl : w l ∈ s₀ then (Classical.choose (hex_p l hl)).totalDegree else 0
  let num (l : Fin d) : S := if hl : w l ∈ s₀ then
    aeval (Fin.cons G N) (projHomogenize n (deg l) (Classical.choose (hex_p l hl)))
    else X (j.succAbove (Classical.choose (hex_k l hl)))
  let M : ℕ := Finset.univ.sup deg
  let W (l : Fin d) : S := G ^ (M - deg l) * num l
  have hW_eq (l : Fin d) : ιS G ^ M * w l = ιS (W l) := by
    have hpow : ιS G ^ M = ιS G ^ (M - deg l) * ιS G ^ deg l := by
      rw [← pow_add, Nat.sub_add_cancel (Finset.le_sup (Finset.mem_univ l))]
    rw [hpow, mul_assoc]
    dsimp only [W]
    rw [map_mul, map_pow]
    congr 1
    by_cases hl : w l ∈ s₀
    · have hdeg_eq : deg l = (Classical.choose (hex_p l hl)).totalDegree := by
        simp only [deg, hl, ↓reduceDIte]
      have hnum_eq : num l = aeval (Fin.cons G N)
          (projHomogenize n (deg l) (Classical.choose (hex_p l hl))) := by
        simp only [num, hl, ↓reduceDIte]
      rw [← Classical.choose_spec (hex_p l hl), hnum_eq]
      exact singleDenomPullback_mul_pow N hG hdeg_eq.ge
    · simp only [deg, num, hl, ↓reduceDIte, pow_zero, one_mul]
      exact (Classical.choose_spec (hex_k l hl)).symm
  -- Step 3: Clear denominators of algebraic relations for each `X (j.succAbove k)`
  -- over `K[t j, w]`.
  let A₀ := Algebra.adjoin K (Set.range (Fin.cons (t j) w))
  have halg_k (k : Fin d) : IsAlgebraic A₀ (t (j.succAbove k)) :=
    hcons_tb.isAlgebraic.isAlgebraic (t (j.succAbove k))
  let Pk (k : Fin d) : Polynomial A₀ := Classical.choose (halg_k k)
  have hPk (k : Fin d) : Pk k ≠ 0 ∧ Polynomial.aeval (t (j.succAbove k)) (Pk k) = 0 :=
    Classical.choose_spec (halg_k k)
  let Qk (k : Fin d) (e : ℕ) : MvPolynomial (Fin (d + 1)) K := hcons_tb.1.repr ((Pk k).coeff e)
  let Dk (k : Fin d) : ℕ :=
    (Finset.range ((Pk k).natDegree + 1)).sup fun e ↦ (Qk k e).totalDegree
  let Rk (k : Fin d) (e : ℕ) : S :=
    aeval (Fin.cons (G ^ M) (Fin.cons (X j * G ^ M) W)) (projHomogenize (d + 1) (Dk k) (Qk k e))
  have hG_ne : ιS G ≠ 0 := (map_ne_zero_iff ιS hιS_inj).mpr hG
  have hRk_eq (k : Fin d) (e : ℕ) (he : e ∈ Finset.range ((Pk k).natDegree + 1)) :
      ιS (Rk k e) = (ιS G ^ M) ^ Dk k * ((Pk k).coeff e : F) := by
    have h := eval_cleared_coeff (K := K) (G ^ M) (X j) W (t j) w rfl
      (fun l ↦ by rw [map_pow]; exact hW_eq l)
      (Finset.le_sup (f := fun e ↦ (Qk k e).totalDegree) he)
    dsimp only [Rk]
    rwa [map_pow, hcons_tb.1.aeval_repr] at h
  have hRk_lead_ne (k : Fin d) : Rk k (Pk k).natDegree ≠ 0 := fun h0 ↦ by
    have he := hRk_eq k (Pk k).natDegree (Finset.mem_range.mpr (Nat.lt_succ_self _))
    rw [h0, map_zero] at he
    exact (mul_eq_zero.mp he.symm).elim (pow_ne_zero _ (pow_ne_zero M hG_ne))
      (Subtype.coe_ne_coe.mpr (Polynomial.leadingCoeff_ne_zero.mpr (hPk k).1))
  have hRk_rel (k : Fin d) :
      ∑ e ∈ Finset.range ((Pk k).natDegree + 1), Rk k e * X (j.succAbove k) ^ e = 0 := by
    refine (injective_iff_map_eq_zero ιS).mp hιS_inj _ ?_
    rw [map_sum]
    have hsum_F : ∑ e ∈ Finset.range ((Pk k).natDegree + 1),
        ((Pk k).coeff e : F) * t (j.succAbove k) ^ e = 0 := by
      have haev := (hPk k).2
      conv_lhs at haev => rw [(Pk k).as_sum_range' ((Pk k).natDegree + 1) (Nat.lt_succ_self _)]
      rw [map_sum] at haev
      simpa [Polynomial.aeval_monomial, Algebra.smul_def] using haev
    calc ∑ e ∈ Finset.range ((Pk k).natDegree + 1), ιS (Rk k e * X (j.succAbove k) ^ e)
        = (ιS G ^ M) ^ Dk k * ∑ e ∈ Finset.range ((Pk k).natDegree + 1),
            ((Pk k).coeff e : F) * t (j.succAbove k) ^ e := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun e he ↦ ?_
          rw [map_mul, map_pow, hRk_eq k e he, mul_assoc]
      _ = 0 := by rw [hsum_F, mul_zero]
  -- Step 4: Specialize `X j ↦ c` avoiding zeros of `G` and the leading coefficients `Rk`.
  obtain ⟨xStar, hxStar⟩ := nonempty_singleDenomDomain
    (mul_ne_zero hG (Finset.prod_ne_zero_iff.mpr fun k _ ↦ hRk_lead_ne k))
  let c := xStar j
  have hev_ne :
      aeval (j.removeNth xStar) (specCoord j c (G * ∏ k, Rk k (Pk k).natDegree)) ≠ 0 := by
    rw [aeval_specCoord, Fin.insertNth_removeNth, Function.update_eq_self]
    exact hxStar
  rw [map_mul, map_prod, map_mul, map_prod] at hev_ne
  have hGc_ne : specCoord j c G ≠ 0 := fun h0 ↦ hev_ne (by simp [h0])
  have hRkc_ne (k : Fin d) : specCoord j c (Rk k (Pk k).natDegree) ≠ 0 := fun h0 ↦ hev_ne <|
    mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ k) (by simp [h0]))
  refine ⟨j, c, hGc_ne, ?_⟩
  -- Step 5: Show the specialized transcendence basis keeps `idealDim P' ≥ r`, forcing `P' = P`.
  let S' := MvPolynomial (Fin d) K
  let F' := FractionRing S'
  let ιS' := algebraMap S' F'
  let N' : Fin n → S' := fun i ↦ specCoord j c (N i)
  let G' : S' := specCoord j c G
  let P' := MvPolynomial.vanishingIdeal K (singleDenomRationalMap N' G' '' singleDenomDomain G')
  have hP'_ker : P' = RingHom.ker (singleDenomPullback N' G').toRingHom :=
    (ker_singleDenomPullback_eq_vanishingIdeal N' hGc_ne).symm
  have _ : P'.IsPrime := hP'_ker ▸ RingHom.ker_isPrime _
  have hP_le_P' : P ≤ P' := MvPolynomial.vanishingIdeal_anti_mono <| by
    rintro _ ⟨y, hy, rfl⟩
    refine ⟨j.insertNth c y, by rwa [mem_singleDenomDomain_iff, ← aeval_specCoord], ?_⟩
    ext i
    simp [singleDenomRationalMap_apply, N', G', aeval_specCoord]
  let t' : Fin d → F' := fun k ↦ ιS' (X k)
  let w' : Fin d → F' := fun l ↦
    if hl : w l ∈ s₀ then singleDenomPullback N' G' (Classical.choose (hex_p l hl))
    else t' (Classical.choose (hex_k l hl))
  have hw'_eq (l : Fin d) : ιS' G' ^ M * w' l = ιS' (specCoord j c (W l)) := by
    have hpow : ιS' G' ^ M = ιS' G' ^ (M - deg l) * ιS' G' ^ deg l := by
      rw [← pow_add, Nat.sub_add_cancel (Finset.le_sup (Finset.mem_univ l))]
    rw [hpow, mul_assoc]
    dsimp only [W]
    rw [map_mul, map_pow, map_mul, map_pow]
    congr 1
    by_cases hl : w l ∈ s₀
    · have hdeg_eq : deg l = (Classical.choose (hex_p l hl)).totalDegree := by
        simp only [deg, hl, ↓reduceDIte]
      simp only [w', num, hl, ↓reduceDIte]
      rw [singleDenomPullback_mul_pow N' hGc_ne hdeg_eq.ge, comp_aeval_apply]
      exact congrArg (fun f ↦ ιS' (aeval f _)) (funext fun m ↦ Fin.cases rfl (fun _ ↦ rfl) m)
    · simp only [w', deg, num, hl, ↓reduceDIte, pow_zero, one_mul, specCoord, aeval_X,
        Fin.insertNth_apply_succAbove]
      rfl
  have ht'_tb : IsTranscendenceBasis K t' := isTranscendenceBasis_fractionRing_mvPolynomial d
  have _ : Algebra.IsAlgebraic (Algebra.adjoin K (Set.range w')) F' :=
    ht'_tb.isAlgebraic_iff.mpr fun k ↦
      isAlgebraic_of_specCoord_relation j c k hGc_ne W (Qk k)
        (fun _ he ↦ Finset.le_sup (f := fun e ↦ (Qk k e).totalDegree) he)
        (Rk k) (fun _ ↦ rfl) (hRk_rel k) (hRkc_ne k) w' hw'_eq
  have hw'_tb : IsTranscendenceBasis K w' :=
    Algebra.IsAlgebraic.isTranscendenceBasis_of_lift_le_trdeg_of_finite (R := K) (A := F')
      (x := w') (by
        change _ ≤ Cardinal.lift.{0} (Algebra.trdeg K F')
        rw [trdeg_fractionRing_mvPolynomial d]
        simp)
  let idx_b (b : B₀) : Fin d := eU'.symm ⟨ιA b, Finset.mem_erase.mpr
    ⟨fun h ↦ hy₀s (h ▸ ⟨b, b.2, rfl⟩), hfin_u.mem_toFinset.mpr (hs₀u ⟨b, b.2, rfl⟩)⟩⟩
  have hidx_inj : Function.Injective idx_b := fun _ _ h ↦
    Subtype.ext (hιA_inj (congrArg Subtype.val (eU'.symm.injective h)))
  have hmem_idx (b : B₀) : w (idx_b b) ∈ s₀ := by
    simp only [w, idx_b, Equiv.apply_symm_apply]
    exact ⟨b, b.2, rfl⟩
  let p_sub (b : B₀) : MvPolynomial (Fin n) K := Classical.choose (hex_p (idx_b b) (hmem_idx b))
  have hind_Q' : AlgebraicIndependent K (fun b : B₀ ↦ Ideal.Quotient.mk P' (p_sub b)) := by
    refine AlgebraicIndependent.of_comp (liftQuotientPullback N' G' P' hP'_ker) ?_
    have hfn : (liftQuotientPullback N' G' P' hP'_ker ∘
        fun b : B₀ ↦ Ideal.Quotient.mk P' (p_sub b)) = w' ∘ idx_b := funext fun b ↦ by
      simp only [Function.comp_apply, w', p_sub, hmem_idx b, ↓reduceDIte]
      rfl
    rw [hfn]
    exact hw'_tb.1.comp idx_b hidx_inj
  have hr_le : idealDim P ≤ idealDim P' := by
    simpa [r, hB₀_card, trdeg_quotient_eq_idealDim P'] using hind_Q'.lift_cardinalMk_le_trdeg
  exact eq_of_le_of_idealDim_le hP_le_P' hr_le

/-- **Single-Denominator Rational Image Degree Bound**: over an infinite field `K`, the Zariski
closure `V` of `singleDenomRationalMap N G '' singleDenomDomain G` satisfies
`varietyDegree K V ≤ Δ ^ varietyDim K V`. -/
theorem varietyDegree_zariskiClosure_singleDenomRationalMap_le [Infinite K] {d n Δ : ℕ}
    (N : Fin n → MvPolynomial (Fin d) K) {G : MvPolynomial (Fin d) K} (hG : G ≠ 0)
    (hN : ∀ i, (N i).totalDegree ≤ Δ) (hGΔ : G.totalDegree ≤ Δ) :
    let V := MvPolynomial.zariskiClosure K (singleDenomRationalMap N G '' singleDenomDomain G)
    varietyDegree K V ≤ Δ ^ varietyDim K V := by
  induction d with
  | zero =>
    intro V
    obtain ⟨_, _, hirr⟩ := isIrreducible_zariskiClosure_singleDenomRationalMap N hG
    have h0 := Nat.eq_zero_of_le_zero (varietyDim_zariskiClosure_singleDenomRationalMap_le N hG)
    rw [varietyDegree_of_isIrreducible hirr, h0, MvPolynomial.vanishingIdeal_zariskiClosure]
    exact idealDegree_le_pow_of_idealDim_eq N hG hN hGΔ
      (by rwa [← MvPolynomial.vanishingIdeal_zariskiClosure (k := K), ← varietyDim_def])
  | succ d ih =>
    intro V
    obtain ⟨_, _, hirr⟩ := isIrreducible_zariskiClosure_singleDenomRationalMap N hG
    rcases eq_or_lt_of_le (varietyDim_zariskiClosure_singleDenomRationalMap_le N hG) with heq | hlt
    · rw [varietyDegree_of_isIrreducible hirr, heq, MvPolynomial.vanishingIdeal_zariskiClosure]
      exact idealDegree_le_pow_of_idealDim_eq N hG hN hGΔ
        (by rwa [← MvPolynomial.vanishingIdeal_zariskiClosure (k := K), ← varietyDim_def])
    · obtain ⟨j, c, hGc_ne, hvan_eq⟩ := exists_specialization_vanishingIdeal_eq N hG
        (by rwa [← MvPolynomial.vanishingIdeal_zariskiClosure (k := K), ← varietyDim_def])
      have hV_eq : V = MvPolynomial.zariskiClosure K
          (singleDenomRationalMap (fun i ↦ specCoord j c (N i)) (specCoord j c G) ''
            singleDenomDomain (specCoord j c G)) := by
        dsimp only [V]
        rw [MvPolynomial.zariskiClosure_apply, MvPolynomial.zariskiClosure_apply, hvan_eq]
      rw [hV_eq]
      exact ih _ hGc_ne (fun i ↦ (totalDegree_specCoord_le j c (N i)).trans (hN i))
        ((totalDegree_specCoord_le j c G).trans hGΔ)

/-- Combined irreducibility, dimension, and degree theorem for single-denominator rational map
images over an infinite field `K`. -/
theorem singleDenom_rational_image_dim_and_degree [Infinite K] {d n Δ : ℕ}
    (N : Fin n → MvPolynomial (Fin d) K) {G : MvPolynomial (Fin d) K} (hG : G ≠ 0)
    (hN : ∀ i, (N i).totalDegree ≤ Δ) (hGΔ : G.totalDegree ≤ Δ) :
    let V := MvPolynomial.zariskiClosure K ((fun x i ↦ aeval x (N i) / aeval x G) ''
      {x : Fin d → K | aeval x G ≠ 0})
    V.Nonempty ∧ IsAffineVariety K V ∧
      @IsIrreducible (Fin n → K) (affineZariskiTopology K (Fin n)) V ∧
      varietyDim K V ≤ d ∧ varietyDegree K V ≤ Δ ^ varietyDim K V ∧
      (1 ≤ Δ → varietyDegree K V ≤ Δ ^ d) := by
  intro V
  have hV_def : V = MvPolynomial.zariskiClosure K
    (singleDenomRationalMap N G '' singleDenomDomain G) := rfl
  obtain ⟨hne, hcl, hirr⟩ := isIrreducible_zariskiClosure_singleDenomRationalMap N hG
  have hdim := varietyDim_zariskiClosure_singleDenomRationalMap_le N hG
  have hdeg := varietyDegree_zariskiClosure_singleDenomRationalMap_le N hG hN hGΔ
  rw [← hV_def] at hne hcl hirr hdim hdeg
  exact ⟨hne, hcl, hirr, hdim, hdeg, fun hΔ ↦ hdeg.trans (Nat.pow_le_pow_right hΔ hdim)⟩

/-- **Multi-Denominator Rational Image Dimension and Degree Theorem**: over an infinite field `K`,
the Zariski closure `V` of `(x ↦ (N_i(x) / G_i(x))_i) '' {x | ∏_i G_i(x) ≠ 0}` is nonempty,
Zariski-closed, and Zariski-irreducible with `varietyDim K V ≤ d` and
`varietyDegree K V ≤ (n * Δ) ^ varietyDim K V` (and `≤ (n * Δ) ^ d` when `1 ≤ n` and `1 ≤ Δ`). -/
theorem rational_image_dim_and_degree [Infinite K] {d n Δ : ℕ}
    (N G : Fin n → MvPolynomial (Fin d) K) (hG : ∀ i, G i ≠ 0)
    (hN : ∀ i, (N i).totalDegree ≤ Δ) (hGΔ : ∀ i, (G i).totalDegree ≤ Δ) :
    let V := MvPolynomial.zariskiClosure K ((fun x i ↦ aeval x (N i) / aeval x (G i)) ''
      {x : Fin d → K | ∏ i : Fin n, aeval x (G i) ≠ 0})
    V.Nonempty ∧ IsAffineVariety K V ∧
      @IsIrreducible (Fin n → K) (affineZariskiTopology K (Fin n)) V ∧
      varietyDim K V ≤ d ∧ varietyDegree K V ≤ (n * Δ) ^ varietyDim K V ∧
      (1 ≤ n → 1 ≤ Δ → varietyDegree K V ≤ (n * Δ) ^ d) := by
  rcases eq_or_lt_of_le (Nat.zero_le n) with rfl | hn_pos
  · intro V
    have hV_univ : V = Set.univ := by
      have himg : ((fun x (i : Fin 0) ↦ aeval x (N i) / aeval x (G i)) ''
          {x : Fin d → K | ∏ i : Fin 0, aeval x (G i) ≠ 0}) = Set.univ := by
        ext y
        simp only [Finset.univ_eq_empty, Finset.prod_empty, ne_eq, one_ne_zero,
          not_false_eq_true, Set.ofPred_true, Set.image_univ, Set.mem_range, Set.mem_univ, iff_true]
        exact ⟨(0 : Fin d → K), Subsingleton.elim _ y⟩
      dsimp only [V]
      rw [himg, MvPolynomial.zariskiClosure_univ]
    have hcl : IsAffineVariety K V :=
      (isAffineVariety_def V).mpr (hV_univ ▸ @isClosed_univ _ (affineZariskiTopology K (Fin 0)))
    have hirr : @IsIrreducible (Fin 0 → K) (affineZariskiTopology K (Fin 0)) V := by
      rw [hV_univ]
      simpa using isIrreducible_affineZariski_submodule (⊤ : Submodule K (Fin 0 → K))
    rw [show varietyDim K V = 0 by rw [hV_univ, varietyDim_univ],
      show varietyDegree K V = 1 by rw [hV_univ, varietyDegree_univ]]
    exact ⟨hirr.1, hcl, hirr, by omega, by simp, fun h1 _ ↦ by omega⟩
  · intro V
    let G_prod : MvPolynomial (Fin d) K := ∏ j : Fin n, G j
    let N' : Fin n → MvPolynomial (Fin d) K := fun i ↦ N i * ∏ j ∈ Finset.univ.erase i, G j
    have hGp_ne : G_prod ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ ↦ hG j
    have hGp_deg : G_prod.totalDegree ≤ n * Δ := (MvPolynomial.totalDegree_finsetProd _ _).trans
      ((Finset.sum_le_sum fun j _ ↦ hGΔ j).trans (by simp))
    have hN'_deg (i : Fin n) : (N' i).totalDegree ≤ n * Δ := by
      refine (totalDegree_mul _ _).trans ?_
      have her : (∏ j ∈ Finset.univ.erase i, G j).totalDegree ≤ (n - 1) * Δ :=
        (MvPolynomial.totalDegree_finsetProd _ _).trans
          ((Finset.sum_le_sum fun j _ ↦ hGΔ j).trans
            (by rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ i),
              Finset.card_fin]))
      calc (N i).totalDegree + (∏ j ∈ Finset.univ.erase i, G j).totalDegree
          ≤ Δ + (n - 1) * Δ := Nat.add_le_add (hN i) her
        _ = n * Δ := by
          cases n with
          | zero => omega
          | succ n =>
            simp [Nat.succ_mul]
            ring
    have himg_eq : ((fun x i ↦ aeval x (N i) / aeval x (G i)) ''
        {x : Fin d → K | ∏ i : Fin n, aeval x (G i) ≠ 0}) =
        ((fun x i ↦ aeval x (N' i) / aeval x G_prod) '' {x : Fin d → K | aeval x G_prod ≠ 0}) := by
      rw [show {x : Fin d → K | ∏ i : Fin n, aeval x (G i) ≠ 0} =
          {x : Fin d → K | aeval x G_prod ≠ 0} by ext x; simp [G_prod, map_prod]]
      refine Set.image_congr fun x hx ↦ funext fun i ↦ ?_
      have hx_prod : ∏ j : Fin n, aeval x (G j) ≠ 0 := by simpa [G_prod, map_prod] using hx
      have her_ne : ∏ j ∈ Finset.univ.erase i, aeval x (G j) ≠ 0 := fun h0 ↦
        hx_prod (by rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), h0, mul_zero])
      dsimp only [N', G_prod]
      rw [map_mul, map_prod, map_prod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
        mul_div_mul_right _ _ her_ne]
    have hV_eq : V = MvPolynomial.zariskiClosure K ((fun x i ↦ aeval x (N' i) / aeval x G_prod) ''
        {x : Fin d → K | aeval x G_prod ≠ 0}) := by
      dsimp only [V]
      rw [himg_eq]
    obtain ⟨hne, hcl, hirr, hdim, hdeg, hdeg_d⟩ :=
      singleDenom_rational_image_dim_and_degree N' hGp_ne hN'_deg hGp_deg
    rw [← hV_eq] at hne hcl hirr hdim hdeg hdeg_d
    exact ⟨hne, hcl, hirr, hdim, hdeg, fun hn1 hΔ1 ↦ hdeg_d (Nat.mul_pos hn1 hΔ1)⟩

/-- Sharpness witness for `singleDenom_rational_image_dim_and_degree`: the affine parabola
`t ↦ (t, t²)` from `K¹` to `K²` over an algebraically closed field `K` has Zariski closure of
dimension `1` and degree `2 = 2¹`. -/
theorem varietyDim_and_degree_parabola_finTwo [IsAlgClosed K] :
    let V := MvPolynomial.zariskiClosure K ((fun (x : Fin 1 → K) (i : Fin 2) ↦
      aeval x ((X 0 : MvPolynomial (Fin 1) K) ^ ((i : ℕ) + 1)) /
        aeval x (1 : MvPolynomial (Fin 1) K)) ''
      {x : Fin 1 → K | aeval x (1 : MvPolynomial (Fin 1) K) ≠ 0})
    varietyDim K V = 1 ∧ varietyDegree K V = 2 := by
  intro V
  let q_par : MvPolynomial (Fin 2) K := X 1 - X 0 ^ 2
  let N : Fin 2 → MvPolynomial (Fin 1) K := fun i ↦ (X 0 : MvPolynomial (Fin 1) K) ^ ((i : ℕ) + 1)
  have hV_N : V = MvPolynomial.zariskiClosure K
    ((fun x i ↦ aeval x (N i) / aeval x (1 : MvPolynomial (Fin 1) K)) ''
      {x : Fin 1 → K | aeval x (1 : MvPolynomial (Fin 1) K) ≠ 0}) := rfl
  have hN_deg : ∀ i : Fin 2, (N i).totalDegree ≤ 2 := fun i ↦
    (totalDegree_pow (X 0) _).trans (by rw [totalDegree_X]; omega)
  obtain ⟨_, hcl, hirr, hdim_le, _, hdeg_le⟩ := singleDenom_rational_image_dim_and_degree N
    (one_ne_zero : (1 : MvPolynomial (Fin 1) K) ≠ 0) hN_deg (by simp)
  rw [← hV_N] at hcl hirr hdim_le hdeg_le
  have hdeg_le2 : varietyDegree K V ≤ 2 := by simpa using hdeg_le (by omega)
  have hV_eq : V = MvPolynomial.zeroLocus K (Ideal.span {q_par}) := by
    have himg : ((fun (x : Fin 1 → K) (i : Fin 2) ↦
        aeval x (N i) / aeval x (1 : MvPolynomial (Fin 1) K)) ''
          {x : Fin 1 → K | aeval x (1 : MvPolynomial (Fin 1) K) ≠ 0}) =
        MvPolynomial.zeroLocus K (Ideal.span {q_par}) := by
      ext y
      simp only [N, q_par, map_one, ne_eq, one_ne_zero, not_false_eq_true, Set.ofPred_true,
        Set.image_univ, Set.mem_range, MvPolynomial.zeroLocus_span, Set.mem_singleton_iff,
        forall_eq, map_sub, map_pow, aeval_X, div_one, sub_eq_zero]
      exact ⟨fun ⟨x, hx⟩ ↦ by rw [← hx]; simp,
        fun hy ↦ ⟨fun _ ↦ y 0, by ext i; fin_cases i <;> [simp; simpa using hy.symm]⟩⟩
    rw [hV_N, himg, MvPolynomial.zariskiClosure_zeroLocus]
  have hp0 : (![0, 0] : Fin 2 → K) ∈ V := by rw [hV_eq, MvPolynomial.zeroLocus_span]; simp [q_par]
  have hp1 : (![1, 1] : Fin 2 → K) ∈ V := by rw [hV_eq, MvPolynomial.zeroLocus_span]; simp [q_par]
  have hp01_ne : (![0, 0] : Fin 2 → K) ≠ ![1, 1] := fun h ↦ zero_ne_one (congrFun h 0)
  have hdim_pos : 1 ≤ varietyDim K V := by
    by_contra hd0
    obtain ⟨x, hx⟩ := exists_eq_singleton_of_varietyDim_eq_zero hcl hirr (by omega)
    exact hp01_ne ((Set.mem_singleton_iff.mp (hx ▸ hp0)).trans
      (Set.mem_singleton_iff.mp (hx ▸ hp1)).symm)
  have hdim_eq : varietyDim K V = 1 := le_antisymm hdim_le hdim_pos
  let ℓ : MvPolynomial (Fin 2) K := X 1 - X 0
  let Z := {x : Fin 2 → K | aeval x ℓ = 0} ∩ V
  have hp0Z : (![0, 0] : Fin 2 → K) ∈ Z := ⟨by simp [ℓ], hp0⟩
  have hp1Z : (![1, 1] : Fin 2 → K) ∈ Z := ⟨by simp [ℓ], hp1⟩
  obtain ⟨c, _, hc⟩ := ((Set.infinite_univ : (Set.univ : Set K).Infinite).sdiff
    (Set.Finite.insert (0 : K) (Set.finite_singleton 1))).nonempty
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hc
  have hZ_proper : Z ≠ V := fun heq ↦ by
    have hpcV : (![c, c ^ 2] : Fin 2 → K) ∈ V := by
      rw [hV_eq, MvPolynomial.zeroLocus_span]
      simp [q_par]
    have hpc0 : aeval (![c, c ^ 2] : Fin 2 → K) ℓ = 0 := (heq ▸ hpcV).1
    have hmul : c * (c - 1) = 0 := by
      have : c ^ 2 - c = 0 := by simpa [ℓ] using hpc0
      linear_combination this
    exact (mul_eq_zero.mp hmul).elim hc.1 fun h ↦ hc.2 (sub_eq_zero.mp h)
  have hℓ_deg : ℓ.totalDegree ≤ 1 := by
    rw [show ℓ = X 1 + C (-1) * X 0 by simp [ℓ, sub_eq_add_neg]]
    exact (totalDegree_add _ _).trans (max_le (totalDegree_X 1).le
      ((totalDegree_mul _ _).trans (by rw [totalDegree_C, zero_add, totalDegree_X])))
  obtain ⟨hfin, hW_prop, _, hcard_le⟩ := dvir_hyperplane_slice hcl hirr hdim_pos hℓ_deg
    ⟨![0, 0], hp0Z⟩ hZ_proper
  have hZ_cl : IsAffineVariety K Z := (isAffineVariety_def Z).mpr <| by
    rw [show Z = MvPolynomial.zeroLocus K (Ideal.span {ℓ} ⊔ Ideal.span {q_par}) by
      rw [MvPolynomial.zeroLocus_sup, MvPolynomial.zeroLocus_span, ← hV_eq]; ext; simp [Z]]
    exact isClosed_affineZariski_zeroLocus _
  have hZ_cov := (finite_affineZariskiIrreducibleComponents_of_isAffineVariety hZ_cl).2.2
  have hge2 : 2 ≤ varietyDegree K V := by
    by_contra hlt2
    obtain ⟨W₀, hW₀, hp0W⟩ := Set.mem_iUnion₂.mp (hZ_cov ▸ hp0Z)
    obtain ⟨W₁, hW₁, hp1W⟩ := Set.mem_iUnion₂.mp (hZ_cov ▸ hp1Z)
    have hW₀1 : W₀ = W₁ := Finset.card_le_one.mp (hcard_le.trans (by omega))
      W₀ (hfin.mem_toFinset.mpr hW₀) W₁ (hfin.mem_toFinset.mpr hW₁)
    obtain ⟨hW₀_cl, hW₀_irr, hW₀_dim⟩ := hW_prop W₀ hW₀
    obtain ⟨z, rfl⟩ := exists_eq_singleton_of_varietyDim_eq_zero hW₀_cl hW₀_irr
      (by rw [hW₀_dim, hdim_eq])
    exact hp01_ne ((Set.mem_singleton_iff.mp hp0W).trans
      (Set.mem_singleton_iff.mp (hW₀1 ▸ hp1W)).symm)
  exact ⟨hdim_eq, le_antisymm hdeg_le2 hge2⟩

end RationalImages

end AlgebraicGeometry
