module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.KrullDimension.Zero
import TauCeti.RingTheory.FiniteType.PointSeparation
import TauCeti.RingTheory.KrullDimension.FiniteType

/-!
# Cone Elimination and Coordinate-Change Helpers for Projective Varieties

This module provides the commutative-algebra infrastructure supporting the algebraic linear section
theorem (`AlgebraicGeometry.exists_linear_section_avoiding_homogeneous`) for homogeneous prime
ideals $I \subset K[X_0, \dots, X_k]$ over an algebraically closed field $K$:

- `AlgebraicGeometry.eq_of_le_prime_of_ringKrullDim_quotient_eq_one`: two primes $P \le Q$ of
  $K[X_0, \dots, X_k]$ whose quotients both have Krull dimension $1$ are equal.
- `AlgebraicGeometry.exists_dim_le_of_homogeneous_prime_linear_indep`: every homogeneous prime
  $I \subset K[X_0, \dots, X_k]$ with $I_1 = 0$ has $\dim(K[X_0, \dots, X_k] / I) = r + 1$ for
  some $r \le k$.
- `AlgebraicGeometry.ringKrullDim_quotient_ne_one_of_pos`: if $k \ge 1$ and $I_1 = 0$, then
  $\dim(K[X_0, \dots, X_k] / I) \ne 1$.
- `AlgebraicGeometry.exists_nonConeVertex_of_ne_bot`: if $I \ne \perp$, $I_1 = 0$, and $H \notin I$,
  there exists a non-cone-vertex $v \in V(I) \setminus V(H)$.
- `AlgebraicGeometry.exists_coordChange_to_e0`: explicit graded $K$-algebra automorphism dual to a
  $K$-linear equivalence sending $e_0 \mapsto v$.
- `AlgebraicGeometry.ringKrullDim_eq_of_elim_poly`: algebraic-extension Krull-dimension equality
  when a polynomial relation in $X_0$ over $K[X_1, \dots, X_k]$ has leading coefficient outside
  $P \cap K[X_1, \dots, X_k]$.
- `AlgebraicGeometry.exists_elim_relation`: eliminating $X_0$ from a homogeneous prime $I$ with a
  non-cone-vertex at $e_0$.
- `AlgebraicGeometry.exists_lift_point_of_leading_ne_zero`: lifting a point $w' \in V(I')$ where
  the leading coefficient is nonzero to a point $(\alpha, w') \in V(I)$.
-/

public section

open MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

universe u

namespace AlgebraicGeometry

section BasicHomogeneousHelpers

variable {K : Type u} [Field K]

/-- Evaluating a homogeneous polynomial of degree `m` at homogeneous linear forms preserves
homogeneity of degree `m`. -/
theorem isHomogeneous_aeval_linear {k : ℕ}
    (g : Fin (k + 1) → MvPolynomial (Fin (k + 1)) K) (hg : ∀ i, (g i).IsHomogeneous 1)
    {m : ℕ} {p : MvPolynomial (Fin (k + 1)) K} (hp : p.IsHomogeneous m) :
    (MvPolynomial.aeval g p).IsHomogeneous m := by
  classical
  rw [p.as_sum, map_sum]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun d hd ↦ ?_
  have hd_deg : ∑ i ∈ d.support, d i = m := by
    have h := hp (MvPolynomial.mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum] using h
  rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.aeval_C, Finsupp.prod, map_prod]
  have hprod : (∏ i ∈ d.support,
      MvPolynomial.aeval (R := K) g (MvPolynomial.X (R := K) i ^ d i)).IsHomogeneous
      (∑ i ∈ d.support, d i) := by
    refine MvPolynomial.IsHomogeneous.prod d.support _ (fun i ↦ d i) fun i _ ↦ ?_
    rw [map_pow, MvPolynomial.aeval_X]
    simpa [one_mul] using (hg i).pow (d i)
  rw [hd_deg] at hprod
  simpa [zero_add, MvPolynomial.algebraMap_eq] using
    (MvPolynomial.isHomogeneous_C (Fin (k + 1)) (p.coeff d)).mul hprod

/-- Evaluating a homogeneous degree-`m` polynomial at `(v i) * X 0` gives
`C (eval v p) * X 0 ^ m`. -/
theorem aeval_smul_X_zero_of_isHomogeneous {k : ℕ} (v : Fin (k + 1) → K)
    {m : ℕ} {p : MvPolynomial (Fin (k + 1)) K} (hp : p.IsHomogeneous m) :
    MvPolynomial.aeval (fun i ↦ MvPolynomial.C (v i) * MvPolynomial.X (0 : Fin (k + 1))) p =
      MvPolynomial.C (MvPolynomial.eval v p) * MvPolynomial.X (0 : Fin (k + 1)) ^ m := by
  classical
  rw [p.as_sum, map_sum, map_sum, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hd_deg : ∑ i ∈ d.support, d i = m := by
    have h := hp (MvPolynomial.mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum] using h
  rw [MvPolynomial.monomial_eq, map_mul, map_mul, MvPolynomial.aeval_C, MvPolynomial.eval_C,
    MvPolynomial.algebraMap_eq, Finsupp.prod, map_prod, map_prod, map_mul, mul_assoc]
  congr 1
  have hprod : ∏ i ∈ d.support,
      MvPolynomial.aeval (R := K)
        (fun j ↦ MvPolynomial.C (v j) * MvPolynomial.X (0 : Fin (k + 1)))
        (MvPolynomial.X (R := K) i ^ d i) =
      (∏ i ∈ d.support, MvPolynomial.C (v i ^ d i)) *
        MvPolynomial.X (0 : Fin (k + 1)) ^ (∑ i ∈ d.support, d i) := by
    simp only [map_pow, MvPolynomial.aeval_X, mul_pow, Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum, map_pow]
  rw [hprod, hd_deg, map_prod]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp [map_pow]

/-- Every element of a homogeneous prime ideal vanishes at `0`. -/
private lemma eval_zero_of_mem_homogeneous_prime {k : ℕ}
    (I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (k + 1)) K))
    [I.toIdeal.IsPrime] {f : MvPolynomial (Fin (k + 1)) K} (hf : f ∈ I.toIdeal) :
    MvPolynomial.eval (0 : Fin (k + 1) → K) f = 0 := by
  have h0 : MvPolynomial.homogeneousComponent 0 f ∈ I.toIdeal :=
    MvPolynomial.homogeneousComponent_mem_of_mem I.is_homogeneous' hf 0
  rw [MvPolynomial.homogeneousComponent_zero] at h0
  by_contra hne
  have hev0 : MvPolynomial.eval (0 : Fin (k + 1) → K) f = f.coeff 0 := by
    rw [← MvPolynomial.constantCoeff_eq, MvPolynomial.eval_zero]
  rw [hev0] at hne
  have h1 : (1 : MvPolynomial (Fin (k + 1)) K) ∈ I.toIdeal := by
    have hmul := I.toIdeal.mul_mem_left (MvPolynomial.C (f.coeff 0)⁻¹) h0
    rwa [← map_mul, inv_mul_cancel₀ hne, map_one] at hmul
  exact Ideal.IsPrime.ne_top inferInstance (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)

/-- Degree-`m` homogeneous component of `H * Q` when `H` is homogeneous of degree `dH`. -/
private lemma homogeneousComponent_mul_of_isHomogeneous {σ : Type*} {dH : ℕ}
    {H Q : MvPolynomial σ K} (hH : H.IsHomogeneous dH) (m : ℕ) :
    MvPolynomial.homogeneousComponent m (H * Q) =
      if dH ≤ m then H * MvPolynomial.homogeneousComponent (m - dH) Q else 0 := by
  classical
  have hQ := MvPolynomial.sum_homogeneousComponent Q
  conv_lhs => rw [← hQ, Finset.mul_sum, map_sum]
  by_cases hm : dH ≤ m
  · simp only [hm, ↓reduceIte]
    have hterm : ∀ i ∈ Finset.range (Q.totalDegree + 1),
        MvPolynomial.homogeneousComponent m (H * MvPolynomial.homogeneousComponent i Q) =
          if m = dH + i then H * MvPolynomial.homogeneousComponent i Q else 0 := by
      intro i _
      exact MvPolynomial.homogeneousComponent_of_mem
        (hH.mul (MvPolynomial.homogeneousComponent_isHomogeneous i Q))
    rw [Finset.sum_congr rfl hterm]
    by_cases hlt : m - dH < Q.totalDegree + 1
    · rw [Finset.sum_eq_single (m - dH)]
      · split_ifs <;> [rfl; omega]
      · intro i _ hne
        have hne' : m ≠ dH + i := by omega
        simp only [hne', ↓reduceIte]
      · intro hnot
        exact (hnot (Finset.mem_range.mpr hlt)).elim
    · rw [Finset.sum_eq_zero]
      · rw [MvPolynomial.homogeneousComponent_eq_zero _ _ (by omega), mul_zero]
      · intro i hi
        have hi' := Finset.mem_range.mp hi
        have hne' : m ≠ dH + i := by omega
        simp only [hne', ↓reduceIte]
  · simp only [hm, ↓reduceIte]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [MvPolynomial.homogeneousComponent_of_mem
      (hH.mul (MvPolynomial.homogeneousComponent_isHomogeneous i Q))]
    have hne' : m ≠ dH + i := by omega
    simp only [hne', ↓reduceIte]

/-- Two prime ideals `P ≤ Q` in `K[X_0, ..., X_k]` whose quotients both have Krull dimension `1`
must be equal. -/
theorem eq_of_le_prime_of_ringKrullDim_quotient_eq_one {k : ℕ}
    {P Q : Ideal (MvPolynomial (Fin (k + 1)) K)} [P.IsPrime] [Q.IsPrime]
    (hPQ : P ≤ Q)
    (hP : ringKrullDim (MvPolynomial (Fin (k + 1)) K ⧸ P) = (1 : WithBot ℕ∞))
    (hQ : ringKrullDim (MvPolynomial (Fin (k + 1)) K ⧸ Q) = (1 : WithBot ℕ∞)) :
    P = Q := by
  have hdimP := Ideal.height_add_ringKrullDim_quotient_of_finiteType K P
  have hdimQ := Ideal.height_add_ringKrullDim_quotient_of_finiteType K Q
  have hfull : ringKrullDim (MvPolynomial (Fin (k + 1)) K) = ((k + 1 : ℕ) : WithBot ℕ∞) := by
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
      ringKrullDim_eq_zero_of_field, zero_add, Nat.card_fin]
  have extract_ht : ∀ {J : Ideal (MvPolynomial (Fin (k + 1)) K)},
      (J.height : WithBot ℕ∞) + 1 = ((k + 1 : ℕ) : WithBot ℕ∞) → J.height = k := by
    intro J hJ
    cases hval : J.height with
    | top =>
      rw [hval] at hJ
      have htop : (⊤ : ℕ∞) + 1 = ((k + 1 : ℕ) : ℕ∞) := by exact_mod_cast hJ
      rw [top_add] at htop
      exact absurd htop (ENat.top_ne_natCast (k + 1))
    | coe m =>
      rw [hval] at hJ
      have hm : m + 1 = k + 1 := by exact_mod_cast hJ
      exact_mod_cast (by omega : m = k)
  rw [hP, hfull] at hdimP
  rw [hQ, hfull] at hdimQ
  have hhtP : P.height = k := extract_ht hdimP
  have hhtQ : Q.height = k := extract_ht hdimQ
  have _ : P.FiniteHeight :=
    P.finiteHeight_iff.mpr (Or.inr (by rw [hhtP]; exact ENat.natCast_ne_top k))
  exact P.eq_of_le_of_height_le hPQ (by rw [hhtP, hhtQ])

/-- Every element of `K[X_0, ..., X_k] / P` belongs to the subalgebra generated by `X_0` over
`K[X_1, ..., X_k] / (P ∩ K[X_1, ..., X_k])`. -/
private lemma mk_mem_adjoin_X_zero {k : ℕ} (P : Ideal (MvPolynomial (Fin (k + 1)) K))
    (f : MvPolynomial (Fin (k + 1)) K) :
    let ι : MvPolynomial (Fin k) K →ₐ[K] MvPolynomial (Fin (k + 1)) K :=
      MvPolynomial.rename Fin.succ
    let P' : Ideal (MvPolynomial (Fin k) K) := P.comap ι.toRingHom
    let mapR : (MvPolynomial (Fin k) K ⧸ P') →ₐ[K] (MvPolynomial (Fin (k + 1)) K ⧸ P) :=
      Ideal.Quotient.liftₐ P' ((Ideal.Quotient.mkₐ K P).comp ι) (fun a ha ↦ by
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (show ι a ∈ P from ha))
    let _ : Algebra (MvPolynomial (Fin k) K ⧸ P') (MvPolynomial (Fin (k + 1)) K ⧸ P) :=
      mapR.toRingHom.toAlgebra
    Ideal.Quotient.mk P f ∈
      Algebra.adjoin (MvPolynomial (Fin k) K ⧸ P') ({Ideal.Quotient.mk P (MvPolynomial.X 0)} :
        Set (MvPolynomial (Fin (k + 1)) K ⧸ P)) := by
  intro ι P' mapR _
  induction f using MvPolynomial.induction_on with
  | C a =>
    have hC : Ideal.Quotient.mk P (MvPolynomial.C a) =
        algebraMap (MvPolynomial (Fin k) K ⧸ P') (MvPolynomial (Fin (k + 1)) K ⧸ P)
          (Ideal.Quotient.mk P' (MvPolynomial.C a)) := by
      change Ideal.Quotient.mk P (MvPolynomial.C a) = Ideal.Quotient.mk P (ι (MvPolynomial.C a))
      rw [MvPolynomial.rename_C]
    rw [hC]
    exact Subalgebra.algebraMap_mem _ _
  | add p q hp hq => rw [map_add]; exact Subalgebra.add_mem _ hp hq
  | mul_X p i hp =>
    rw [map_mul]
    refine Subalgebra.mul_mem _ hp ?_
    refine Fin.cases (Algebra.subset_adjoin rfl) (fun j ↦ ?_) i
    have hX : Ideal.Quotient.mk P (MvPolynomial.X j.succ) =
        algebraMap (MvPolynomial (Fin k) K ⧸ P') (MvPolynomial (Fin (k + 1)) K ⧸ P)
          (Ideal.Quotient.mk P' (MvPolynomial.X j)) := by
      change Ideal.Quotient.mk P (MvPolynomial.X j.succ) =
        Ideal.Quotient.mk P (ι (MvPolynomial.X j))
      rw [MvPolynomial.rename_X]
    rw [hX]
    exact Subalgebra.algebraMap_mem _ _

/-- If a prime ideal `P` of `K[X_0, ..., X_k]` contains a polynomial in `X_0` over
`K[X_1, ..., X_k]` whose leading coefficient lies outside `P' = P ∩ K[X_1, ..., X_k]`, then
`K[X_0, ..., X_k] / P` and `K[X_1, ..., X_k] / P'` have the same Krull dimension. -/
theorem ringKrullDim_eq_of_elim_poly {k : ℕ}
    (P : Ideal (MvPolynomial (Fin (k + 1)) K)) [P.IsPrime]
    {d₀ : ℕ} (c : ℕ → MvPolynomial (Fin k) K)
    (hP_mem : (∑ j ∈ Finset.range (d₀ + 1),
      MvPolynomial.rename Fin.succ (c j) * MvPolynomial.X 0 ^ j) ∈ P)
    (hcd₀ : c d₀ ∉ P.comap (MvPolynomial.rename (R := K) Fin.succ).toRingHom) :
    ringKrullDim (MvPolynomial (Fin k) K ⧸
        P.comap (MvPolynomial.rename (R := K) Fin.succ).toRingHom) =
      ringKrullDim (MvPolynomial (Fin (k + 1)) K ⧸ P) := by
  let ι : MvPolynomial (Fin k) K →ₐ[K] MvPolynomial (Fin (k + 1)) K :=
    MvPolynomial.rename Fin.succ
  let P' : Ideal (MvPolynomial (Fin k) K) := P.comap ι.toRingHom
  let R' := MvPolynomial (Fin k) K ⧸ P'
  let R := MvPolynomial (Fin (k + 1)) K ⧸ P
  have _ : P'.IsPrime := Ideal.IsPrime.comap ι.toRingHom
  have _ : IsDomain R' := Ideal.Quotient.isDomain P'
  have _ : IsDomain R := Ideal.Quotient.isDomain P
  let mapR : R' →ₐ[K] R :=
    Ideal.Quotient.liftₐ P' ((Ideal.Quotient.mkₐ K P).comp ι) (fun a ha ↦
      Ideal.Quotient.eq_zero_iff_mem.mpr (show ι a ∈ P from ha))
  have hmapR_inj : Function.Injective mapR := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    change Ideal.Quotient.mk P (ι p) = 0 at hx
    have hp : ι p ∈ P := Ideal.Quotient.eq_zero_iff_mem.mp hx
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hp
  let _ : Algebra R' R := mapR.toRingHom.toAlgebra
  have _ : IsScalarTower K R' R := IsScalarTower.of_algebraMap_eq fun r ↦ by
    change Ideal.Quotient.mk P (MvPolynomial.C r) = Ideal.Quotient.mk P (ι (MvPolynomial.C r))
    rw [MvPolynomial.rename_C]
  have _ : FaithfulSMul R' R := (faithfulSMul_iff_algebraMap_injective R' R).mpr hmapR_inj
  let x0 : R := Ideal.Quotient.mk P (MvPolynomial.X 0)
  have hx0_alg : IsAlgebraic R' x0 := by
    let poly : Polynomial R' :=
      ∑ j ∈ Finset.range (d₀ + 1), Polynomial.C (Ideal.Quotient.mk P' (c j)) * Polynomial.X ^ j
    have hpoly_ne : poly ≠ 0 := by
      intro h0
      have hcoeff := congrArg (fun q : Polynomial R' ↦ q.coeff d₀) h0
      rw [Polynomial.coeff_zero, ← Polynomial.lcoeff_apply, map_sum] at hcoeff
      simp only [Polynomial.lcoeff_apply] at hcoeff
      rw [Finset.sum_eq_single d₀] at hcoeff
      · simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ↓reduceIte, mul_one] at hcoeff
        exact hcd₀ (Ideal.Quotient.eq_zero_iff_mem.mp hcoeff)
      · intro j _ hne
        simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hne.symm]
      · intro hnot
        exact (hnot (Finset.mem_range.mpr (Nat.lt_succ_self d₀))).elim
    refine ⟨poly, hpoly_ne, ?_⟩
    rw [map_sum]
    have hterm : ∀ j ∈ Finset.range (d₀ + 1),
        Polynomial.aeval x0 (Polynomial.C (Ideal.Quotient.mk P' (c j)) * Polynomial.X ^ j) =
          Ideal.Quotient.mk P (ι (c j) * MvPolynomial.X 0 ^ j) := by
      intro j _
      simp only [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
      rfl
    rw [Finset.sum_congr rfl hterm, ← map_sum]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hP_mem
  have _ : Algebra.IsAlgebraic R' R := by
    constructor
    intro y
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective y
    refine Algebra.adjoin_induction (fun z hz ↦ ?_) (fun r ↦ isAlgebraic_algebraMap r)
      (fun _ _ _ _ hx hy ↦ hx.add hy) (fun _ _ _ _ hx hy ↦ hx.mul hy) (mk_mem_adjoin_X_zero P f)
    rw [Set.mem_singleton_iff.mp hz]
    exact hx0_alg
  exact TauCeti.ringKrullDim_eq_of_isAlgebraic K R' R

end BasicHomogeneousHelpers

section DimensionAndCone

variable {K : Type u} [Field K] [IsAlgClosed K]

/-- Every homogeneous prime ideal `I ⊂ K[X_0, ..., X_k]` containing no nonzero linear forms has
quotient Krull dimension `r + 1` for some `r ≤ k`. -/
theorem exists_dim_le_of_homogeneous_prime_linear_indep {k : ℕ}
    (I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (k + 1)) K))
    [I.toIdeal.IsPrime]
    (hI1 : ∀ p ∈ MvPolynomial.homogeneousSubmodule (Fin (k + 1)) K 1, p ∈ I.toIdeal → p = 0) :
    ∃ r : ℕ, r ≤ k ∧
      ringKrullDim (MvPolynomial (Fin (k + 1)) K ⧸ I.toIdeal) = ((r + 1 : ℕ) : WithBot ℕ∞) := by
  let A := MvPolynomial (Fin (k + 1)) K ⧸ I.toIdeal
  have _ : IsDomain A := Ideal.Quotient.isDomain I.toIdeal
  have hdim_nat : ringKrullDim A = ((Algebra.trdeg K A).toNat : WithBot ℕ∞) :=
    TauCeti.ringKrullDim_eq_toNat_trdeg K A
  set m := (Algebra.trdeg K A).toNat
  have hle_full : ringKrullDim A ≤ ((k + 1 : ℕ) : WithBot ℕ∞) := by
    have h1 := ringKrullDim_le_of_surjective (Ideal.Quotient.mk I.toIdeal)
      Ideal.Quotient.mk_surjective
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field,
      zero_add, Nat.card_fin] at h1
    exact h1
  rw [hdim_nat] at hle_full
  have hm_le : m ≤ k + 1 := by exact_mod_cast hle_full
  have hm_pos : 1 ≤ m := by
    by_contra hm0
    have hm_eq : m = 0 := by omega
    rw [hm_eq, Nat.cast_zero] at hdim_nat
    have hX0_ne : Ideal.Quotient.mk I.toIdeal (MvPolynomial.X (0 : Fin (k + 1))) ≠ 0 := by
      intro h0
      have hmem : MvPolynomial.X (0 : Fin (k + 1)) ∈ I.toIdeal :=
        Ideal.Quotient.eq_zero_iff_mem.mp h0
      exact MvPolynomial.X_ne_zero (0 : Fin (k + 1)) (hI1 _ (MvPolynomial.isHomogeneous_X K 0) hmem)
    have _ : Ring.KrullDimLE 0 A := ringKrullDimZero_iff_ringKrullDim_eq_zero.mpr hdim_nat
    have hmax : I.toIdeal.IsMaximal := by
      rw [Ideal.Quotient.maximal_ideal_iff_isField_quotient]
      exact Ring.KrullDimLE.isField_of_isDomain
    let _ : Field A := Ideal.Quotient.field I.toIdeal
    have _ : Module.Finite K A := finite_of_finite_type_of_isJacobsonRing K A
    let eK : A →ₐ[K] K := IsAlgClosed.lift
    let c : K := eK (Ideal.Quotient.mk I.toIdeal (MvPolynomial.X (0 : Fin (k + 1))))
    have hsub : MvPolynomial.X (0 : Fin (k + 1)) - MvPolynomial.C c ∈ I.toIdeal := by
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      apply eK.injective
      have hC : Ideal.Quotient.mk I.toIdeal (MvPolynomial.C c) = algebraMap K A c := rfl
      rw [map_sub, hC, map_sub, map_zero]
      change eK (Ideal.Quotient.mk I.toIdeal (MvPolynomial.X (0 : Fin (k + 1)))) -
        eK (algebraMap K A c) = 0
      rw [eK.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_self]
    have h1 := MvPolynomial.homogeneousComponent_mem_of_mem I.is_homogeneous' hsub 1
    rw [map_sub, MvPolynomial.homogeneousComponent_eq_self (MvPolynomial.isHomogeneous_X K 0),
      MvPolynomial.homogeneousComponent_of_mem (MvPolynomial.isHomogeneous_C (Fin (k + 1)) c)] at h1
    simp only [Nat.one_ne_zero, ↓reduceIte, sub_zero] at h1
    exact hX0_ne (Ideal.Quotient.eq_zero_iff_mem.mpr h1)
  refine ⟨m - 1, by omega, ?_⟩
  rw [hdim_nat]
  congr 1
  omega

/-- If `I ⊂ K[X_0, ..., X_k]` is a homogeneous prime with `I_1 = 0` and `k ≥ 1`, then
`ringKrullDim (K[X] / I) ≠ 1`. -/
theorem ringKrullDim_quotient_ne_one_of_pos {k : ℕ} (hk : 1 ≤ k)
    (I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (k + 1)) K))
    [I.toIdeal.IsPrime]
    (hI1 : ∀ p ∈ MvPolynomial.homogeneousSubmodule (Fin (k + 1)) K 1, p ∈ I.toIdeal → p = 0) :
    ringKrullDim (MvPolynomial (Fin (k + 1)) K ⧸ I.toIdeal) ≠ (1 : WithBot ℕ∞) := by
  intro hdim1
  classical
  let A := MvPolynomial (Fin (k + 1)) K ⧸ I.toIdeal
  have _ : IsDomain A := Ideal.Quotient.isDomain I.toIdeal
  let i0 : Fin (k + 1) := ⟨0, by omega⟩
  let i1 : Fin (k + 1) := ⟨1, by omega⟩
  have hi01 : i0 ≠ i1 := fun h ↦ by have := congrArg Fin.val h; simp [i0, i1] at this
  let x0 : A := Ideal.Quotient.mk I.toIdeal (MvPolynomial.X i0)
  let x1 : A := Ideal.Quotient.mk I.toIdeal (MvPolynomial.X i1)
  have hx0_ne : x0 ≠ 0 := fun h ↦ MvPolynomial.X_ne_zero i0
    (hI1 _ (MvPolynomial.isHomogeneous_X K i0) (Ideal.Quotient.eq_zero_iff_mem.mp h))
  let S := Localization.Away x0
  have hle_nzd := powers_le_nonZeroDivisors_of_noZeroDivisors hx0_ne
  have _ : IsDomain S := IsLocalization.isDomain_localization hle_nzd
  have _ : Algebra.FiniteType K S := by
    have _ : Algebra.FiniteType A S := IsLocalization.finiteType_of_monoid_fg
      (Submonoid.powers x0) S
    exact Algebra.FiniteType.trans (R := K) (S := A) (A := S) inferInstance inferInstance
  have hdimS : ringKrullDim S = (1 : WithBot ℕ∞) := by
    rw [TauCeti.ringKrullDim_localization_away K hx0_ne S, hdim1]
  let t : S := IsLocalization.mk' (M := Submonoid.powers x0) S x1 ⟨x0, ⟨1, pow_one x0⟩⟩
  let u0 : S := algebraMap A S x0
  have hu0_ne : u0 ≠ 0 := fun h0 ↦
    hx0_ne (IsLocalization.injective S hle_nzd (by simpa [u0] using h0))
  have ht_mul : t * u0 = algebraMap A S x1 :=
    IsLocalization.mk'_spec (M := Submonoid.powers x0) S x1 ⟨x0, ⟨1, pow_one x0⟩⟩
  let φ : MvPolynomial (Fin 2) K →ₐ[K] S := MvPolynomial.aeval ![u0, t]
  have hnot_inj : ¬ Function.Injective φ := by
    intro hinj
    let B := φ.range
    let eB : MvPolynomial (Fin 2) K ≃ₐ[K] B := AlgEquiv.ofInjective φ hinj
    have _ : Algebra.FiniteType K B := Algebra.FiniteType.equiv
      (inferInstance : Algebra.FiniteType K (MvPolynomial (Fin 2) K)) eB
    have _ : IsDomain B := eB.symm.injective.isDomain eB.symm.toRingHom
    have _ : FaithfulSMul B S :=
      (faithfulSMul_iff_algebraMap_injective B S).mpr Subtype.val_injective
    have hdimB : ringKrullDim B = (2 : WithBot ℕ∞) := by
      rw [← ringKrullDim_eq_of_ringEquiv eB.toRingEquiv,
        MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
        ringKrullDim_eq_zero_of_field, zero_add, Nat.card_fin]
      norm_cast
    have htrB : (Algebra.trdeg K B).toNat = 2 := by
      have h := TauCeti.ringKrullDim_eq_toNat_trdeg K B
      rw [hdimB] at h
      exact_mod_cast h.symm
    have htrS : (Algebra.trdeg K S).toNat = 1 := by
      have h := TauCeti.ringKrullDim_eq_toNat_trdeg K S
      rw [hdimS] at h
      exact_mod_cast h.symm
    have hadd := lift_trdeg_add_eq K B S
    have hS_fin : Algebra.trdeg K S < Cardinal.aleph0 :=
      trdeg_lt_aleph0_of_finiteType (R := K) (S := S)
    have hle_tr : Algebra.trdeg K B ≤ Algebra.trdeg K S := by
      have h1 : Cardinal.lift.{u} (Algebra.trdeg K B) ≤ Cardinal.lift.{u} (Algebra.trdeg K S) := by
        rw [← hadd]
        exact le_self_add
      exact Cardinal.lift_le.mp h1
    have hle_nat : (Algebra.trdeg K B).toNat ≤ (Algebra.trdeg K S).toNat :=
      Cardinal.toNat_le_toNat hle_tr hS_fin
    omega
  obtain ⟨F, hF_ne, hF_ker⟩ : ∃ F : MvPolynomial (Fin 2) K, F ≠ 0 ∧ φ F = 0 := by
    by_contra hall
    push Not at hall
    exact hnot_inj ((injective_iff_map_eq_zero φ).mpr fun F hF ↦
      by_contra fun hne ↦ hall F hne hF)
  let M : ℕ := F.totalDegree
  have hd1_le : ∀ d ∈ F.support, d 1 ≤ M := by
    intro d hd
    by_cases h0 : d 1 = 0
    · omega
    · exact le_trans (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
        (Finsupp.mem_support_iff.mpr h0)) (MvPolynomial.le_totalDegree hd)
  let G : MvPolynomial (Fin (k + 1)) K :=
    ∑ d ∈ F.support, MvPolynomial.C (F.coeff d) *
      MvPolynomial.X i0 ^ (d 0 + M - d 1) * MvPolynomial.X i1 ^ (d 1)
  have hG_mem : G ∈ I.toIdeal := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    apply IsLocalization.injective S hle_nzd
    rw [map_zero]
    have hterm : ∀ d ∈ F.support,
        (algebraMap A S) (Ideal.Quotient.mk I.toIdeal (MvPolynomial.C (F.coeff d) *
          MvPolynomial.X i0 ^ (d 0 + M - d 1) * MvPolynomial.X i1 ^ (d 1))) =
        algebraMap K S (F.coeff d) * u0 ^ d 0 * t ^ d 1 * u0 ^ M := by
      intro d hd
      have h1 := hd1_le d hd
      simp only [map_mul, map_pow]
      have hC : (algebraMap A S) (Ideal.Quotient.mk I.toIdeal (MvPolynomial.C (F.coeff d))) =
          algebraMap K S (F.coeff d) := rfl
      rw [hC, show (algebraMap A S) (Ideal.Quotient.mk I.toIdeal (MvPolynomial.X i0)) = u0 from rfl,
        show (algebraMap A S) (Ideal.Quotient.mk I.toIdeal (MvPolynomial.X i1)) =
          algebraMap A S x1 from rfl, ← ht_mul, mul_pow]
      have hexp : d 0 + M - d 1 + d 1 = d 0 + M := by omega
      calc
        algebraMap K S (F.coeff d) * u0 ^ (d 0 + M - d 1) * (t ^ d 1 * u0 ^ d 1)
            = algebraMap K S (F.coeff d) * (u0 ^ (d 0 + M - d 1) * u0 ^ d 1) * t ^ d 1 := by ring
        _ = algebraMap K S (F.coeff d) * u0 ^ (d 0 + M) * t ^ d 1 := by rw [← pow_add, hexp]
        _ = algebraMap K S (F.coeff d) * u0 ^ d 0 * t ^ d 1 * u0 ^ M := by rw [pow_add]; ring
    rw [map_sum, map_sum, Finset.sum_congr rfl hterm, ← Finset.sum_mul]
    have hF_eval : ∑ d ∈ F.support, algebraMap K S (F.coeff d) * u0 ^ d 0 * t ^ d 1 = 0 := by
      have h := hF_ker
      rw [F.as_sum, map_sum] at h
      convert h using 2 with d _
      rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.aeval_C, Finsupp.prod_of_support_subset
        d (Finset.subset_univ d.support) (fun i n ↦ MvPolynomial.X i ^ n) (fun _ _ ↦ pow_zero _),
        Fin.prod_univ_two, map_mul, map_pow, map_pow, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
      simp [mul_assoc]
    rw [hF_eval, zero_mul]
  obtain ⟨d₀, hd₀⟩ : F.support.Nonempty := MvPolynomial.support_nonempty.mpr hF_ne
  let deg0 : ℕ := d₀ 0 + M
  have hcomp_mem : MvPolynomial.homogeneousComponent deg0 G ∈ I.toIdeal :=
    MvPolynomial.homogeneousComponent_mem_of_mem I.is_homogeneous' hG_mem deg0
  let p : Polynomial K :=
    ∑ d ∈ F.support with d 0 = d₀ 0, Polynomial.C (F.coeff d) * Polynomial.X ^ d 1
  have hp_ne : p ≠ 0 := by
    intro hp0
    have hcoeff := congrArg (fun q : Polynomial K ↦ q.coeff (d₀ 1)) hp0
    rw [Polynomial.coeff_zero, ← Polynomial.lcoeff_apply, map_sum] at hcoeff
    simp only [Polynomial.lcoeff_apply] at hcoeff
    have hsum : ∑ d ∈ F.support with d 0 = d₀ 0,
        (Polynomial.C (F.coeff d) * Polynomial.X ^ d 1).coeff (d₀ 1) = F.coeff d₀ := by
      rw [Finset.sum_eq_single d₀]
      · simp
      · intro d hd hne
        have hd0_eq : d 0 = d₀ 0 := (Finset.mem_filter.mp hd).2
        have hd1_ne : d 1 ≠ d₀ 1 := fun h1 ↦ hne (by ext i; fin_cases i; exacts [hd0_eq, h1])
        simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hd1_ne.symm]
      · intro hnot
        exact (hnot (Finset.mem_filter.mpr ⟨hd₀, rfl⟩)).elim
    rw [hsum] at hcoeff
    exact MvPolynomial.mem_support_iff.mp hd₀ hcoeff
  have hp_root : Polynomial.aeval t p = 0 := by
    have hG_comp : MvPolynomial.homogeneousComponent deg0 G =
        ∑ d ∈ F.support with d 0 = d₀ 0, MvPolynomial.C (F.coeff d) *
          MvPolynomial.X i0 ^ (d 0 + M - d 1) * MvPolynomial.X i1 ^ (d 1) := by
      rw [map_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      have h1 := hd1_le d hd
      have hhom : (MvPolynomial.C (F.coeff d) * MvPolynomial.X i0 ^ (d 0 + M - d 1) *
          MvPolynomial.X i1 ^ (d 1)).IsHomogeneous (d 0 + M) := by
        have h1' := (MvPolynomial.isHomogeneous_C (Fin (k + 1)) (F.coeff d)).mul
          ((MvPolynomial.isHomogeneous_X K i0).pow (d 0 + M - d 1))
        have h2' := h1'.mul ((MvPolynomial.isHomogeneous_X K i1).pow (d 1))
        have hdeg : 0 + 1 * (d 0 + M - d 1) + 1 * d 1 = d 0 + M := by omega
        rwa [hdeg] at h2'
      rw [MvPolynomial.homogeneousComponent_of_mem hhom]
      have hiff : deg0 = d 0 + M ↔ d 0 = d₀ 0 := by omega
      simp [hiff]
    rw [hG_comp] at hcomp_mem
    have hzeroS : (algebraMap A S) (Ideal.Quotient.mk I.toIdeal (∑ d ∈ F.support with d 0 = d₀ 0,
        MvPolynomial.C (F.coeff d) * MvPolynomial.X i0 ^ (d 0 + M - d 1) *
          MvPolynomial.X i1 ^ (d 1))) = 0 := by
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hcomp_mem, map_zero]
    have hrew : (algebraMap A S) (Ideal.Quotient.mk I.toIdeal (∑ d ∈ F.support with d 0 = d₀ 0,
        MvPolynomial.C (F.coeff d) * MvPolynomial.X i0 ^ (d 0 + M - d 1) *
          MvPolynomial.X i1 ^ (d 1))) = Polynomial.aeval t p * u0 ^ (d₀ 0 + M) := by
      rw [map_sum, map_sum, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      have hd_mem : d ∈ F.support := (Finset.mem_filter.mp hd).1
      have hd0_eq : d 0 = d₀ 0 := (Finset.mem_filter.mp hd).2
      have h1 := hd1_le d hd_mem
      simp only [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
      have hC : (algebraMap A S) (Ideal.Quotient.mk I.toIdeal (MvPolynomial.C (F.coeff d))) =
          algebraMap K S (F.coeff d) := rfl
      rw [hC, show (algebraMap A S) (Ideal.Quotient.mk I.toIdeal (MvPolynomial.X i0)) = u0 from rfl,
        show (algebraMap A S) (Ideal.Quotient.mk I.toIdeal (MvPolynomial.X i1)) =
          algebraMap A S x1 from rfl, ← ht_mul, mul_pow, hd0_eq]
      have hexp : d₀ 0 + M - d 1 + d 1 = d₀ 0 + M := by omega
      calc
        algebraMap K S (F.coeff d) * u0 ^ (d₀ 0 + M - d 1) * (t ^ d 1 * u0 ^ d 1)
            = algebraMap K S (F.coeff d) * t ^ d 1 * (u0 ^ (d₀ 0 + M - d 1) * u0 ^ d 1) := by ring
        _ = algebraMap K S (F.coeff d) * t ^ d 1 * u0 ^ (d₀ 0 + M) := by rw [← pow_add, hexp]
    rw [hrew] at hzeroS
    exact (mul_eq_zero.mp hzeroS).resolve_right (pow_ne_zero _ hu0_ne)
  -- Since `K` is algebraically closed and `p ≠ 0`, `p` splits, so `t ∈ K`.
  have hprod := (IsAlgClosed.splits p).eq_prod_roots
  have hmap := congrArg (Polynomial.aeval t) hprod
  rw [hp_root, map_mul, Polynomial.aeval_C, map_multiset_prod] at hmap
  have hlc : algebraMap K S p.leadingCoeff ≠ 0 := fun h0 ↦
    Polynomial.leadingCoeff_ne_zero.mpr hp_ne
      ((algebraMap K S).injective (by rwa [map_zero]))
  have hprod0 : (Multiset.map (Polynomial.aeval t)
      (p.roots.map fun a ↦ Polynomial.X - Polynomial.C a)).prod = 0 :=
    (mul_eq_zero.mp hmap.symm).resolve_left hlc
  have h0mem := Multiset.prod_eq_zero_iff.mp hprod0
  simp only [Multiset.mem_map] at h0mem
  obtain ⟨_, ⟨c, _, rfl⟩, hq0⟩ := h0mem
  simp only [map_sub, Polynomial.aeval_X, Polynomial.aeval_C, sub_eq_zero] at hq0
  have hx1_eq : x1 = algebraMap K A c * x0 := by
    apply IsLocalization.injective S hle_nzd
    rw [← ht_mul, hq0, map_mul]
    rfl
  have hmem : MvPolynomial.X i1 - MvPolynomial.C c * MvPolynomial.X i0 ∈ I.toIdeal := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul]
    exact sub_eq_zero.mpr hx1_eq
  have hhom : (MvPolynomial.X i1 - MvPolynomial.C c * MvPolynomial.X i0 :
      MvPolynomial (Fin (k + 1)) K).IsHomogeneous 1 := by
    refine (MvPolynomial.isHomogeneous_X K i1).sub ?_
    simpa [zero_add] using (MvPolynomial.isHomogeneous_C (Fin (k + 1)) c).mul
      (MvPolynomial.isHomogeneous_X K i0)
  have hzero := hI1 _ hhom hmem
  have hcoeff := congrArg (fun f : MvPolynomial (Fin (k + 1)) K ↦ f.coeff (Finsupp.single i1 1))
    hzero
  simp [MvPolynomial.coeff_X, Finsupp.single_eq_single_iff, hi01] at hcoeff

/-- Pick `m ≤ k + 1` linearly independent vectors in `V(I) \ V(H)` when `I_1 = 0` and `H ∉ I`. -/
private lemma exists_linearIndependent_vanishing_avoiding {k : ℕ}
    (I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (k + 1)) K))
    [I.toIdeal.IsPrime]
    (hI1 : ∀ p ∈ MvPolynomial.homogeneousSubmodule (Fin (k + 1)) K 1, p ∈ I.toIdeal → p = 0)
    {H : MvPolynomial (Fin (k + 1)) K} (hHI : H ∉ I.toIdeal) :
    ∀ m : ℕ, m ≤ k + 1 →
      ∃ u : Fin m → (Fin (k + 1) → K),
        LinearIndependent K u ∧
        (∀ i, ∀ f ∈ I.toIdeal, MvPolynomial.eval (u i) f = 0) ∧
        (∀ i, MvPolynomial.eval (u i) H ≠ 0) := by
  intro m
  induction m with
  | zero =>
    intro _
    exact ⟨Fin.elim0, linearIndependent_empty_type, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
  | succ m ih =>
    intro hm
    obtain ⟨u, hu_li, hu_I, hu_H⟩ := ih (by omega)
    let W : Submodule K (Fin (k + 1) → K) := Submodule.span K (Set.range u)
    have hW_lt : W < ⊤ := by
      have hfin : Module.finrank K W = m := by
        rw [finrank_span_eq_card hu_li, Fintype.card_fin]
      have htop : Module.finrank K (Fin (k + 1) → K) = k + 1 := Module.finrank_fin_fun K
      exact lt_top_iff_ne_top.mpr fun heq ↦ by rw [heq, finrank_top, htop] at hfin; omega
    obtain ⟨w, hw_not⟩ : ∃ w : Fin (k + 1) → K, w ∉ W := by
      by_contra hall
      push Not at hall
      exact hW_lt.ne (eq_top_iff.mpr fun x _ ↦ hall x)
    obtain ⟨lf, hlf_W, hlf_w⟩ : ∃ lf : (Fin (k + 1) → K) →ₗ[K] K,
        (∀ x ∈ W, lf x = 0) ∧ lf w ≠ 0 := by
      obtain ⟨lf, hlf_w, hlf_W⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hw_not inferInstance
      refine ⟨lf, fun x hx ↦ ?_, hlf_w⟩
      have hmem : lf x ∈ W.map lf := Submodule.mem_map_of_mem hx
      rwa [hlf_W, Submodule.mem_bot] at hmem
    let L : MvPolynomial (Fin (k + 1)) K :=
      ∑ i : Fin (k + 1), MvPolynomial.C (lf (Pi.single i 1)) * MvPolynomial.X i
    have hL_eval : ∀ x : Fin (k + 1) → K, MvPolynomial.eval x L = lf x := by
      intro x
      simp only [L, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
      have hx : x = ∑ i : Fin (k + 1), x i • Pi.single i (1 : K) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      conv_rhs => rw [hx, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, smul_eq_mul, mul_comm]
    have hL_hom : L.IsHomogeneous 1 :=
      MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ ↦ by
        simpa [zero_add] using (MvPolynomial.isHomogeneous_C (Fin (k + 1))
          (lf (Pi.single i 1))).mul (MvPolynomial.isHomogeneous_X K i)
    have hL_ne : L ≠ 0 := fun h0 ↦
      hlf_w (by simpa [hL_eval] using congrArg (MvPolynomial.eval w) h0)
    have hL_notI : L ∉ I.toIdeal := fun hmem ↦ hL_ne (hI1 L hL_hom hmem)
    have hLH_not_rad : L * H ∉ I.toIdeal.radical := by
      rw [Ideal.IsPrime.radical inferInstance]
      exact fun hmem ↦ (Ideal.IsPrime.mem_or_mem inferInstance hmem).elim hL_notI hHI
    obtain ⟨ev, hI_ker, hev_ne⟩ :=
      TauCeti.exists_algHom_apply_ne_zero_of_notMem_radical (k := K) (K := K) I.toIdeal hLH_not_rad
    let v : Fin (k + 1) → K := fun i ↦ ev (MvPolynomial.X i)
    have hev_eq : ∀ f : MvPolynomial (Fin (k + 1)) K, MvPolynomial.eval v f = ev f := by
      have h : (MvPolynomial.aeval v : MvPolynomial (Fin (k + 1)) K →ₐ[K] K) = ev :=
        MvPolynomial.algHom_ext fun i ↦ by simp [v]
      intro f
      exact congrArg (fun g : MvPolynomial (Fin (k + 1)) K →ₐ[K] K ↦ g f) h
    have hv_I : ∀ f ∈ I.toIdeal, MvPolynomial.eval v f = 0 := fun f hf ↦ by
      rw [hev_eq]; exact RingHom.mem_ker.mp (hI_ker hf)
    have hv_L : MvPolynomial.eval v L ≠ 0 := by
      rw [hev_eq]; intro h0; rw [map_mul, h0, zero_mul] at hev_ne; exact hev_ne rfl
    have hv_H : MvPolynomial.eval v H ≠ 0 := by
      rw [hev_eq]; intro h0; rw [map_mul, h0, mul_zero] at hev_ne; exact hev_ne rfl
    have hv_notW : v ∉ W := fun hvW ↦ hv_L (by rw [hL_eval, hlf_W v hvW])
    refine ⟨Fin.cons v u, hu_li.finCons hv_notW,
      fun i ↦ Fin.cases hv_I hu_I i, fun i ↦ Fin.cases hv_H hu_H i⟩

/-- Find a non-cone-vertex `v ∈ V(I) \ V(H)` whenever `I ≠ ⊥`, `I_1 = 0`, `H ∉ I`. -/
theorem exists_nonConeVertex_of_ne_bot {k : ℕ}
    (I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (k + 1)) K))
    [I.toIdeal.IsPrime]
    (hI1 : ∀ p ∈ MvPolynomial.homogeneousSubmodule (Fin (k + 1)) K 1, p ∈ I.toIdeal → p = 0)
    (hI_ne : I.toIdeal ≠ ⊥)
    {H : MvPolynomial (Fin (k + 1)) K} (hHI : H ∉ I.toIdeal) :
    ∃ (v w₀ : Fin (k + 1) → K) (t₀ : K) (G : MvPolynomial (Fin (k + 1)) K),
      v ≠ 0 ∧ (∀ f ∈ I.toIdeal, MvPolynomial.eval v f = 0) ∧ MvPolynomial.eval v H ≠ 0 ∧
      (∀ f ∈ I.toIdeal, MvPolynomial.eval w₀ f = 0) ∧
      G ∈ I.toIdeal ∧ MvPolynomial.eval (w₀ + t₀ • v) G ≠ 0 := by
  classical
  obtain ⟨u, hu_li, hu_I, hu_H⟩ :=
    exists_linearIndependent_vanishing_avoiding I hI1 hHI (k + 1) le_rfl
  obtain ⟨F, hF_mem, hF_ne⟩ : ∃ F ∈ I.toIdeal, F ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hI_ne (le_bot_iff.mp fun f hf ↦ hall f hf)
  obtain ⟨evy, hevy_ne⟩ :=
    TauCeti.exists_algHom_apply_ne_zero_of_ne_zero (k := K) (K := K) hF_ne
  let y : Fin (k + 1) → K := fun i ↦ evy (MvPolynomial.X i)
  have hy_F : MvPolynomial.eval y F ≠ 0 := by
    have h : (MvPolynomial.aeval y : MvPolynomial (Fin (k + 1)) K →ₐ[K] K) = evy :=
      MvPolynomial.algHom_ext fun i ↦ by simp [y]
    simpa [← congrArg (fun g : MvPolynomial (Fin (k + 1)) K →ₐ[K] K ↦ g F) h] using hevy_ne
  let b : Module.Basis (Fin (k + 1)) K (Fin (k + 1) → K) :=
    basisOfLinearIndependentOfCardEqFinrank hu_li (by simp)
  let t : Fin (k + 1) → K := fun i ↦ b.repr y i
  have hy_sum : ∑ i : Fin (k + 1), t i • u i = y := by simpa [b, t] using b.sum_repr y
  let w : ℕ → (Fin (k + 1) → K) :=
    fun m ↦ ∑ i : Fin (k + 1), if i.1 < m then t i • u i else 0
  have hw0 : ∀ f ∈ I.toIdeal, MvPolynomial.eval (w 0) f = 0 := fun f hf ↦ by
    rw [show w 0 = 0 by simp [w]]
    exact eval_zero_of_mem_homogeneous_prime I hf
  have hwk : ¬ (∀ f ∈ I.toIdeal, MvPolynomial.eval (w (k + 1)) f = 0) := by
    intro h
    have hwk_eq : w (k + 1) = y := by
      rw [← hy_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by simp [i.2]
    rw [hwk_eq] at h
    exact hy_F (h F hF_mem)
  have hex : ∃ m < k + 1, (∀ f ∈ I.toIdeal, MvPolynomial.eval (w m) f = 0) ∧
      ¬ (∀ f ∈ I.toIdeal, MvPolynomial.eval (w (m + 1)) f = 0) := by
    by_contra hall
    push Not at hall
    have hind : ∀ m ≤ k + 1, ∀ f ∈ I.toIdeal, MvPolynomial.eval (w m) f = 0 := by
      intro m
      induction m with
      | zero => intro _; exact hw0
      | succ m ihm => intro hm; exact hall m hm (ihm (by omega))
    exact hwk (hind (k + 1) le_rfl)
  obtain ⟨m, hm_lt, hwm_I, hwm1_not⟩ := hex
  push Not at hwm1_not
  obtain ⟨G, hG_mem, hG_ne⟩ := hwm1_not
  let idx : Fin (k + 1) := ⟨m, hm_lt⟩
  have hw_step : w (m + 1) = w m + t idx • u idx := by
    have hterm : ∀ i : Fin (k + 1),
        (if i.1 < m + 1 then t i • u i else 0) =
          (if i.1 < m then t i • u i else 0) + (if i = idx then t i • u i else 0) := by
      intro i
      by_cases hlt : i.1 < m
      · have hne : i ≠ idx := fun h ↦ by subst h; exact lt_irrefl m hlt
        simp [hlt, Nat.lt_succ_of_lt hlt, hne]
      · by_cases heq : i = idx
        · subst heq; simp [idx]
        · have hne_val : i.1 ≠ m := fun h ↦ heq (Fin.ext h)
          have hnot : ¬ i.1 < m + 1 := by omega
          simp [hlt, heq, hnot]
    simp only [w, hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [hw_step] at hG_ne
  exact ⟨u idx, w m, t idx, G, hu_li.ne_zero idx, hu_I idx, hu_H idx, hwm_I, hG_mem, hG_ne⟩

end DimensionAndCone

section CoordChangeAndElim

variable {K : Type u} [Field K]

/-- Explicit graded `K`-algebra automorphism of `K[X_0, ..., X_k]` dual to a `K`-linear
equivalence sending `e_0` to `v`, for any `v ≠ 0`. -/
theorem exists_coordChange_to_e0 {k : ℕ} (v : Fin (k + 1) → K) (hv : v ≠ 0) :
    ∃ (Ψ : MvPolynomial (Fin (k + 1)) K ≃ₐ[K] MvPolynomial (Fin (k + 1)) K)
      (S : (Fin (k + 1) → K) ≃ₗ[K] (Fin (k + 1) → K)),
      (∀ x f, MvPolynomial.eval x (Ψ f) = MvPolynomial.eval (S x) f) ∧
      (∀ m f, f.IsHomogeneous m → (Ψ f).IsHomogeneous m) ∧
      (∀ m f, f.IsHomogeneous m → (Ψ.symm f).IsHomogeneous m) ∧
      S (Pi.single 0 1) = v := by
  classical
  have hi₀_ex : ∃ i₀ : Fin (k + 1), v i₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hv (funext hall)
  obtain ⟨i₀, hi₀⟩ := hi₀_ex
  let σ : Equiv.Perm (Fin (k + 1)) := Equiv.swap 0 i₀
  let v' : Fin (k + 1) → K := v ∘ σ
  have hv'0 : v' 0 ≠ 0 := by simpa [v', σ] using hi₀
  let gFwd : Fin (k + 1) → MvPolynomial (Fin (k + 1)) K :=
    Fin.cases (MvPolynomial.C (v' 0) * MvPolynomial.X 0)
      (fun j ↦ MvPolynomial.C (v' j.succ) * MvPolynomial.X 0 + MvPolynomial.X j.succ)
  let gInv : Fin (k + 1) → MvPolynomial (Fin (k + 1)) K :=
    Fin.cases (MvPolynomial.C (v' 0)⁻¹ * MvPolynomial.X 0)
      (fun j ↦ MvPolynomial.X j.succ - MvPolynomial.C (v' j.succ * (v' 0)⁻¹) * MvPolynomial.X 0)
  have hFwd_hom : ∀ i, (gFwd i).IsHomogeneous 1 := fun i ↦ by
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simpa [gFwd, zero_add] using
        (MvPolynomial.isHomogeneous_C (Fin (k + 1)) (v' 0)).mul (MvPolynomial.isHomogeneous_X K 0)
    · refine MvPolynomial.IsHomogeneous.add ?_ (MvPolynomial.isHomogeneous_X K j.succ)
      simpa [zero_add] using (MvPolynomial.isHomogeneous_C (Fin (k + 1)) (v' j.succ)).mul
        (MvPolynomial.isHomogeneous_X K 0)
  have hInv_hom : ∀ i, (gInv i).IsHomogeneous 1 := fun i ↦ by
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simpa [gInv, zero_add] using
        (MvPolynomial.isHomogeneous_C (Fin (k + 1)) (v' 0)⁻¹).mul
          (MvPolynomial.isHomogeneous_X K 0)
    · refine (MvPolynomial.isHomogeneous_X K j.succ).sub ?_
      simpa [zero_add] using
        (MvPolynomial.isHomogeneous_C (Fin (k + 1)) (v' j.succ * (v' 0)⁻¹)).mul
          (MvPolynomial.isHomogeneous_X K 0)
  let φFwd : MvPolynomial (Fin (k + 1)) K →ₐ[K] MvPolynomial (Fin (k + 1)) K :=
    MvPolynomial.aeval gFwd
  let φInv : MvPolynomial (Fin (k + 1)) K →ₐ[K] MvPolynomial (Fin (k + 1)) K :=
    MvPolynomial.aeval gInv
  have hleft : φInv.comp φFwd = AlgHom.id K _ := by
    apply MvPolynomial.algHom_ext
    intro i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simp only [AlgHom.comp_apply, AlgHom.id_apply, φFwd, φInv, MvPolynomial.aeval_X]
      dsimp only [gFwd]
      rw [Fin.cases_zero, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
        MvPolynomial.algebraMap_eq]
      dsimp only [gInv]
      rw [Fin.cases_zero, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hv'0, map_one, one_mul]
    · simp only [AlgHom.comp_apply, AlgHom.id_apply, φFwd, φInv, MvPolynomial.aeval_X, gFwd,
        Fin.cases_succ, map_add, map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
        gInv, Fin.cases_zero]
      ring
  have hright : φFwd.comp φInv = AlgHom.id K _ := by
    apply MvPolynomial.algHom_ext
    intro i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simp only [AlgHom.comp_apply, AlgHom.id_apply, φFwd, φInv, MvPolynomial.aeval_X]
      dsimp only [gInv]
      rw [Fin.cases_zero, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
        MvPolynomial.algebraMap_eq]
      dsimp only [gFwd]
      rw [Fin.cases_zero, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hv'0, map_one, one_mul]
    · simp only [AlgHom.comp_apply, AlgHom.id_apply, φFwd, φInv, MvPolynomial.aeval_X, gInv,
        Fin.cases_succ, map_sub, map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
        gFwd, Fin.cases_zero]
      rw [mul_assoc (MvPolynomial.C (v' j.succ)), ← mul_assoc (MvPolynomial.C (v' 0)⁻¹),
        ← map_mul, inv_mul_cancel₀ hv'0, map_one, one_mul]
      ring
  let Φ : MvPolynomial (Fin (k + 1)) K ≃ₐ[K] MvPolynomial (Fin (k + 1)) K :=
    AlgEquiv.ofAlgHom φFwd φInv hright hleft
  let Ψ : MvPolynomial (Fin (k + 1)) K ≃ₐ[K] MvPolynomial (Fin (k + 1)) K :=
    (MvPolynomial.renameEquiv K σ).trans Φ
  let Tfun : (Fin (k + 1) → K) → (Fin (k + 1) → K) := fun x ↦
    Fin.cases (v' 0 * x 0) (fun j ↦ v' j.succ * x 0 + x j.succ)
  let TinvFun : (Fin (k + 1) → K) → (Fin (k + 1) → K) := fun y ↦
    Fin.cases ((v' 0)⁻¹ * y 0) (fun j ↦ y j.succ - v' j.succ * (v' 0)⁻¹ * y 0)
  let T : (Fin (k + 1) → K) ≃ₗ[K] (Fin (k + 1) → K) :=
    { toFun := Tfun
      invFun := TinvFun
      map_add' := fun x y ↦ by
        ext i; refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp [Tfun] <;> ring
      map_smul' := fun c x ↦ by
        ext i; refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp [Tfun] <;> ring
      left_inv := fun x ↦ by
        ext i
        refine Fin.cases ?_ (fun j ↦ ?_) i
        · simp [Tfun, TinvFun, inv_mul_cancel_left₀ hv'0]
        · simp only [Tfun, TinvFun, Fin.cases_succ, Fin.cases_zero]
          have h1 : v' j.succ * (v' 0)⁻¹ * (v' 0 * x 0) = v' j.succ * x 0 := by
            rw [mul_assoc, ← mul_assoc (v' 0)⁻¹, inv_mul_cancel₀ hv'0, one_mul]
          rw [h1]; ring
      right_inv := fun y ↦ by
        ext i
        refine Fin.cases ?_ (fun j ↦ ?_) i
        · simp [Tfun, TinvFun, mul_inv_cancel_left₀ hv'0]
        · simp only [Tfun, TinvFun, Fin.cases_succ, Fin.cases_zero]
          have h1 : v' j.succ * ((v' 0)⁻¹ * y 0) = v' j.succ * (v' 0)⁻¹ * y 0 := by ring
          rw [h1]; ring }
  let S : (Fin (k + 1) → K) ≃ₗ[K] (Fin (k + 1) → K) := T.trans (LinearEquiv.funCongrLeft K K σ)
  refine ⟨Ψ, S, ?_, ?_, ?_, ?_⟩
  · intro x f
    have hΦ : ∀ g, MvPolynomial.eval x (Φ g) = MvPolynomial.eval (T x) g := by
      intro g
      have heq : (MvPolynomial.aeval x).comp Φ.toAlgHom = MvPolynomial.aeval (T x) := by
        apply MvPolynomial.algHom_ext
        intro i
        refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp [Φ, φFwd, gFwd, T, Tfun]
      exact congrArg (fun h : MvPolynomial (Fin (k + 1)) K →ₐ[K] K ↦ h g) heq
    change MvPolynomial.eval x (Φ (MvPolynomial.rename σ f)) = MvPolynomial.eval (T x ∘ σ) f
    rw [hΦ, MvPolynomial.eval_rename]
  · intro m f hf
    change (φFwd (MvPolynomial.rename σ f)).IsHomogeneous m
    exact isHomogeneous_aeval_linear gFwd hFwd_hom
      (MvPolynomial.IsHomogeneous.rename_isHomogeneous hf)
  · intro m f hf
    change (MvPolynomial.rename σ.symm (φInv f)).IsHomogeneous m
    exact MvPolynomial.IsHomogeneous.rename_isHomogeneous
      (isHomogeneous_aeval_linear gInv hInv_hom hf)
  · ext i
    change Tfun (Pi.single 0 1) (σ i) = v i
    have hT0 : Tfun (Pi.single 0 1) = v' := by
      ext j; refine Fin.cases ?_ (fun j' ↦ ?_) j <;> simp [Tfun]
    rw [hT0]; simp [v', σ]

/-- Eliminating `X 0` from a homogeneous prime `I` with a non-cone-vertex at `e_0` yields a
polynomial relation in `X 0` with leading coefficient outside `I' = I ∩ K[X_1, ..., X_k]`, equality
of quotient Krull dimensions, and a homogeneous constant-term relation `ι(a₀) + H * Q ∈ I` with
`a₀ ∉ I'`. -/
theorem exists_elim_relation {k : ℕ}
    (I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (k + 1)) K))
    [I.toIdeal.IsPrime]
    {H : MvPolynomial (Fin (k + 1)) K} {dH : ℕ} (hH_hom : H.IsHomogeneous dH) (hHI : H ∉ I.toIdeal)
    {w₀ : Fin (k + 1) → K} {t₀ : K} {G : MvPolynomial (Fin (k + 1)) K}
    (hw₀ : ∀ f ∈ I.toIdeal, MvPolynomial.eval w₀ f = 0)
    (hG_mem : G ∈ I.toIdeal)
    (hG_ne : MvPolynomial.eval (w₀ + t₀ • Pi.single 0 1) G ≠ 0) :
    let ι : MvPolynomial (Fin k) K →ₐ[K] MvPolynomial (Fin (k + 1)) K :=
      MvPolynomial.rename Fin.succ
    let I' : Ideal (MvPolynomial (Fin k) K) := I.toIdeal.comap ι.toRingHom
    ∃ (d₀ : ℕ) (c : ℕ → MvPolynomial (Fin k) K) (d_c : ℕ) (a₀ : MvPolynomial (Fin k) K)
      (d_a : ℕ) (Q : MvPolynomial (Fin (k + 1)) K),
      1 ≤ d₀ ∧
      (∑ j ∈ Finset.range (d₀ + 1), ι (c j) * MvPolynomial.X 0 ^ j) ∈ I.toIdeal ∧
      (c d₀).IsHomogeneous d_c ∧ c d₀ ∉ I' ∧
      ringKrullDim (MvPolynomial (Fin k) K ⧸ I') =
        ringKrullDim (MvPolynomial (Fin (k + 1)) K ⧸ I.toIdeal) ∧
      a₀.IsHomogeneous d_a ∧ a₀ ∉ I' ∧ ι a₀ + H * Q ∈ I.toIdeal := by
  classical
  intro ι I'
  have hG_hom_ex : ∃ (D : ℕ) (G₀ : MvPolynomial (Fin (k + 1)) K),
      G₀.IsHomogeneous D ∧ G₀ ∈ I.toIdeal ∧
      MvPolynomial.eval (w₀ + t₀ • Pi.single 0 1) G₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    have hsum := congrArg (MvPolynomial.eval (w₀ + t₀ • Pi.single 0 1))
      (MvPolynomial.sum_homogeneousComponent G)
    rw [map_sum] at hsum
    have hzero : ∑ m ∈ Finset.range (G.totalDegree + 1),
        MvPolynomial.eval (w₀ + t₀ • Pi.single 0 1) (MvPolynomial.homogeneousComponent m G) = 0 :=
      Finset.sum_eq_zero fun m _ ↦
        hall m (MvPolynomial.homogeneousComponent m G)
          (MvPolynomial.homogeneousComponent_isHomogeneous m G)
          (MvPolynomial.homogeneousComponent_mem_of_mem I.is_homogeneous' hG_mem m)
    rw [hzero] at hsum
    exact hG_ne hsum.symm
  obtain ⟨D, G₀, hG₀_hom, hG₀_mem, hG₀_ne⟩ := hG_hom_ex
  let e := MvPolynomial.finSuccEquiv K k
  let c : ℕ → MvPolynomial (Fin k) K := fun j ↦ (e G₀).coeff j
  have hG₀_expand : G₀ = ∑ j ∈ Finset.range ((e G₀).natDegree + 1),
      ι (c j) * MvPolynomial.X 0 ^ j := by
    apply e.injective
    rw [map_sum]
    conv_lhs => rw [(e G₀).as_sum_range_C_mul_X_pow]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_mul, map_pow, MvPolynomial.finSuccEquiv_X_zero]
    congr 1
    have hι : e (ι (c j)) = Polynomial.C (c j) := by
      have h : (e.toAlgHom.comp ι : MvPolynomial (Fin k) K →ₐ[K]
          Polynomial (MvPolynomial (Fin k) K)) = Polynomial.CAlgHom := by
        apply MvPolynomial.algHom_ext
        intro i
        simp [e, ι, MvPolynomial.finSuccEquiv_X_succ]
      exact congrArg (fun f : MvPolynomial (Fin k) K →ₐ[K] _ ↦ f (c j)) h
    exact hι.symm
  have hc_hom : ∀ j, (c j).IsHomogeneous (D - j) := by
    intro j m hm
    have hcoeff : ((e G₀).coeff j).coeff m = G₀.coeff (Finsupp.cons j m) :=
      MvPolynomial.finSuccEquiv_coeff_coeff m G₀ j
    have hm' : G₀.coeff (Finsupp.cons j m) ≠ 0 := by rwa [← hcoeff]
    have hdeg := hG₀_hom hm'
    have hcons : Finsupp.weight (1 : Fin (k + 1) → ℕ) (Finsupp.cons j m) =
        j + Finsupp.weight (1 : Fin k → ℕ) m := by
      simp only [Finsupp.weight_apply, Pi.one_apply, smul_eq_mul, mul_one]
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Finsupp.sum_fintype _ _ (fun _ ↦ rfl),
        Fin.sum_univ_succ]
      simp only [Finsupp.cons_zero, Finsupp.cons_succ]
    rw [hcons] at hdeg
    omega
  have hex_pos : ∃ j ∈ Finset.range ((e G₀).natDegree + 1), 1 ≤ j ∧ c j ∉ I' := by
    by_contra hall
    push Not at hall
    have hnot0 : c 0 ∈ I' := by
      have hsum_pos : ∑ j ∈ Finset.Ico 1 ((e G₀).natDegree + 1),
          ι (c j) * MvPolynomial.X 0 ^ j ∈ I.toIdeal := by
        refine Ideal.sum_mem _ fun j hj ↦ ?_
        have hj' := Finset.mem_Ico.mp hj
        exact I.toIdeal.mul_mem_right _ (hall j (Finset.mem_range.mpr hj'.2) hj'.1)
      have hsplit : G₀ = ι (c 0) + ∑ j ∈ Finset.Ico 1 ((e G₀).natDegree + 1),
          ι (c j) * MvPolynomial.X 0 ^ j := by
        conv_lhs => rw [hG₀_expand]
        rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos _)]
        simp
      have hc0 : ι (c 0) = G₀ - ∑ j ∈ Finset.Ico 1 ((e G₀).natDegree + 1),
          ι (c j) * MvPolynomial.X 0 ^ j := eq_sub_of_add_eq hsplit.symm
      change ι (c 0) ∈ I.toIdeal
      rw [hc0]
      exact I.toIdeal.sub_mem hG₀_mem hsum_pos
    have hall_j : ∀ j ∈ Finset.range ((e G₀).natDegree + 1), c j ∈ I' := fun j hj ↦ by
      rcases j with _ | j
      · exact hnot0
      · exact hall (j + 1) hj (Nat.succ_pos j)
    apply hG₀_ne
    rw [hG₀_expand, map_sum]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [map_mul]
    have hι_eval : MvPolynomial.eval (w₀ + t₀ • Pi.single 0 1) (ι (c j)) =
        MvPolynomial.eval w₀ (ι (c j)) := by
      simp only [ι, MvPolynomial.eval_rename]
      have hfun : (w₀ + t₀ • Pi.single 0 (1 : K)) ∘ Fin.succ = w₀ ∘ Fin.succ := by
        ext i; simp
      rw [hfun]
    rw [hι_eval, hw₀ (ι (c j)) (hall_j j hj), zero_mul]
  let S_nz := (Finset.range ((e G₀).natDegree + 1)).filter (fun j ↦ c j ∉ I')
  have hS_ne : S_nz.Nonempty := by
    obtain ⟨j, hj, _, hnot⟩ := hex_pos
    exact ⟨j, Finset.mem_filter.mpr ⟨hj, hnot⟩⟩
  let d₀ : ℕ := S_nz.max' hS_ne
  have hd₀_mem : d₀ ∈ S_nz := Finset.max'_mem S_nz hS_ne
  have hd₀_lt : d₀ < (e G₀).natDegree + 1 := Finset.mem_range.mp (Finset.mem_filter.mp hd₀_mem).1
  have hd₀_notI' : c d₀ ∉ I' := (Finset.mem_filter.mp hd₀_mem).2
  have hd₀_pos : 1 ≤ d₀ := by
    obtain ⟨j, hj, hj1, hnot⟩ := hex_pos
    exact le_trans hj1 (Finset.le_max' S_nz j (Finset.mem_filter.mpr ⟨hj, hnot⟩))
  have htail_mem : ∀ j ∈ Finset.Ico (d₀ + 1) ((e G₀).natDegree + 1), c j ∈ I' := by
    intro j hj
    have hj' := Finset.mem_Ico.mp hj
    by_contra hnot
    have hle := Finset.le_max' S_nz j (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj'.2, hnot⟩)
    omega
  have hP_mem : (∑ j ∈ Finset.range (d₀ + 1), ι (c j) * MvPolynomial.X 0 ^ j) ∈ I.toIdeal := by
    have hsplit : G₀ = (∑ j ∈ Finset.range (d₀ + 1), ι (c j) * MvPolynomial.X 0 ^ j) +
        ∑ j ∈ Finset.Ico (d₀ + 1) ((e G₀).natDegree + 1), ι (c j) * MvPolynomial.X 0 ^ j := by
      conv_lhs => rw [hG₀_expand]
      rw [Finset.sum_range_add_sum_Ico _ (by omega)]
    have hsub : (∑ j ∈ Finset.range (d₀ + 1), ι (c j) * MvPolynomial.X 0 ^ j) =
        G₀ - ∑ j ∈ Finset.Ico (d₀ + 1) ((e G₀).natDegree + 1), ι (c j) * MvPolynomial.X 0 ^ j :=
      eq_sub_of_add_eq hsplit.symm
    rw [hsub]
    refine I.toIdeal.sub_mem hG₀_mem (Ideal.sum_mem _ fun j hj ↦ ?_)
    exact I.toIdeal.mul_mem_right _ (htail_mem j hj)
  have hdim_eq : ringKrullDim (MvPolynomial (Fin k) K ⧸ I') =
      ringKrullDim (MvPolynomial (Fin (k + 1)) K ⧸ I.toIdeal) :=
    ringKrullDim_eq_of_elim_poly I.toIdeal c hP_mem hd₀_notI'
  -- Extract homogeneous `a₀ ∉ I'` with `ι a₀ + H * Q ∈ I`.
  let R' := MvPolynomial (Fin k) K ⧸ I'
  let R := MvPolynomial (Fin (k + 1)) K ⧸ I.toIdeal
  have _ : I'.IsPrime := Ideal.IsPrime.comap ι.toRingHom
  have _ : IsDomain R' := Ideal.Quotient.isDomain I'
  have _ : IsDomain R := Ideal.Quotient.isDomain I.toIdeal
  let mapR : R' →ₐ[K] R :=
    Ideal.Quotient.liftₐ I' ((Ideal.Quotient.mkₐ K I.toIdeal).comp ι) (fun a ha ↦
      Ideal.Quotient.eq_zero_iff_mem.mpr (show ι a ∈ I.toIdeal from ha))
  let _ : Algebra R' R := mapR.toRingHom.toAlgebra
  let x0 : R := Ideal.Quotient.mk I.toIdeal (MvPolynomial.X 0)
  have hx0_alg : IsAlgebraic R' x0 := by
    let poly : Polynomial R' :=
      ∑ j ∈ Finset.range (d₀ + 1), Polynomial.C (Ideal.Quotient.mk I' (c j)) * Polynomial.X ^ j
    have hpoly_ne : poly ≠ 0 := by
      intro h0
      have hcoeff := congrArg (fun q : Polynomial R' ↦ q.coeff d₀) h0
      rw [Polynomial.coeff_zero, ← Polynomial.lcoeff_apply, map_sum] at hcoeff
      simp only [Polynomial.lcoeff_apply] at hcoeff
      rw [Finset.sum_eq_single d₀] at hcoeff
      · simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ↓reduceIte, mul_one] at hcoeff
        exact hd₀_notI' (Ideal.Quotient.eq_zero_iff_mem.mp hcoeff)
      · intro j _ hne; simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hne.symm]
      · intro hnot; exact (hnot (Finset.mem_range.mpr (Nat.lt_succ_self d₀))).elim
    refine ⟨poly, hpoly_ne, ?_⟩
    rw [map_sum]
    have hterm : ∀ j ∈ Finset.range (d₀ + 1),
        Polynomial.aeval x0 (Polynomial.C (Ideal.Quotient.mk I' (c j)) * Polynomial.X ^ j) =
          Ideal.Quotient.mk I.toIdeal (ι (c j) * MvPolynomial.X 0 ^ j) := by
      intro j _; simp only [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]; rfl
    rw [Finset.sum_congr rfl hterm, ← map_sum]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hP_mem
  have hh_alg : IsAlgebraic R' (Ideal.Quotient.mk I.toIdeal H) := by
    refine Algebra.adjoin_induction (fun z hz ↦ ?_) (fun r ↦ isAlgebraic_algebraMap r)
      (fun _ _ _ _ hx hy ↦ hx.add hy) (fun _ _ _ _ hx hy ↦ hx.mul hy)
      (mk_mem_adjoin_X_zero I.toIdeal H)
    rw [Set.mem_singleton_iff.mp hz]; exact hx0_alg
  let h : R := Ideal.Quotient.mk I.toIdeal H
  have hh_ne : h ≠ 0 := fun h0 ↦ hHI (Ideal.Quotient.eq_zero_iff_mem.mp h0)
  obtain ⟨q0, hq0_ne, hq0_eval⟩ := hh_alg
  have hsupp_ne : q0.support.Nonempty := Polynomial.support_nonempty.mpr hq0_ne
  let m_min : ℕ := q0.support.min' hsupp_ne
  have hm_min_mem : m_min ∈ q0.support := Finset.min'_mem _ hsupp_ne
  let q1 : Polynomial R' :=
    ∑ j ∈ q0.support, Polynomial.C (q0.coeff j) * Polynomial.X ^ (j - m_min)
  have hq0_eq : q0 = Polynomial.X ^ m_min * q1 := by
    rw [Finset.mul_sum]
    conv_lhs => rw [q0.as_sum_support_C_mul_X_pow]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hle : m_min ≤ j := Finset.min'_le _ j hj
    have hexp : m_min + (j - m_min) = j := by omega
    rw [mul_left_comm, ← pow_add, hexp]
  have hq1_eval : Polynomial.aeval h q1 = 0 := by
    rw [hq0_eq, map_mul, map_pow, Polynomial.aeval_X] at hq0_eval
    exact (mul_eq_zero.mp hq0_eval).resolve_left (pow_ne_zero m_min hh_ne)
  have hq1_c0 : q1.coeff 0 ≠ 0 := by
    rw [← Polynomial.lcoeff_apply, map_sum]
    simp only [Polynomial.lcoeff_apply]
    rw [Finset.sum_eq_single m_min]
    · simp only [Nat.sub_self, pow_zero, mul_one, Polynomial.coeff_C_zero]
      exact Polynomial.mem_support_iff.mp hm_min_mem
    · intro j hj hne
      have hle : m_min ≤ j := Finset.min'_le _ j hj
      have hpos : j - m_min ≠ 0 := by omega
      simp [Polynomial.coeff_X_pow, hpos.symm]
    · intro hnot; exact (hnot hm_min_mem).elim
  have hq1_split : q1 = Polynomial.C (q1.coeff 0) + Polynomial.X * q1.divX := by
    conv_lhs => rw [← Polynomial.X_mul_divX_add q1]
    rw [add_comm]
  rw [hq1_split, map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X] at hq1_eval
  obtain ⟨b₀, hb₀⟩ := Ideal.Quotient.mk_surjective (q1.coeff 0)
  obtain ⟨Q₀, hQ₀⟩ := Ideal.Quotient.mk_surjective (Polynomial.aeval h q1.divX)
  have hb₀_notI' : b₀ ∉ I' := fun hmem ↦
    hq1_c0 (by rw [← hb₀]; exact Ideal.Quotient.eq_zero_iff_mem.mpr hmem)
  have hrel0 : ι b₀ + H * Q₀ ∈ I.toIdeal := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_add, map_mul]
    have h1 : Ideal.Quotient.mk I.toIdeal (ι b₀) = algebraMap R' R (q1.coeff 0) := by
      rw [← hb₀]; rfl
    rw [h1, hQ₀]
    exact hq1_eval
  have hI'_hom : I'.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin k) K) := by
    intro d p hp
    have hdec : (DirectSum.decompose (MvPolynomial.homogeneousSubmodule (Fin k) K) p d :
        MvPolynomial (Fin k) K) = MvPolynomial.homogeneousComponent d p :=
      MvPolynomial.decomposition.decompose'_apply p d
    change ι ((DirectSum.decompose (MvPolynomial.homogeneousSubmodule (Fin k) K) p d :
      MvPolynomial (Fin k) K)) ∈ I.toIdeal
    rw [hdec, MvPolynomial.rename_homogeneousComponent]
    exact MvPolynomial.homogeneousComponent_mem_of_mem I.is_homogeneous' hp d
  have hex_da : ∃ d_a : ℕ, MvPolynomial.homogeneousComponent d_a b₀ ∉ I' := by
    by_contra hall
    push Not at hall
    exact hb₀_notI' ((MvPolynomial.mem_iff_homogeneousComponent_mem hI'_hom b₀).mpr hall)
  obtain ⟨d_a, hda_notI'⟩ := hex_da
  have hcomp_rel := MvPolynomial.homogeneousComponent_mem_of_mem I.is_homogeneous' hrel0 d_a
  rw [map_add, ← MvPolynomial.rename_homogeneousComponent,
    homogeneousComponent_mul_of_isHomogeneous hH_hom d_a] at hcomp_rel
  have hdH_le : dH ≤ d_a := by
    by_contra hlt
    simp only [hlt, ↓reduceIte, add_zero] at hcomp_rel
    exact hda_notI' hcomp_rel
  simp only [hdH_le, ↓reduceIte] at hcomp_rel
  exact ⟨d₀, c, D - d₀, MvPolynomial.homogeneousComponent d_a b₀, d_a,
    MvPolynomial.homogeneousComponent (d_a - dH) Q₀, hd₀_pos, hP_mem, hc_hom d₀, hd₀_notI',
    hdim_eq, MvPolynomial.homogeneousComponent_isHomogeneous d_a b₀, hda_notI', hcomp_rel⟩

/-- Lift a point `w' ∈ V(I')` where the leading coefficient `c d₀` is nonzero to a point
`Fin.cons α w' ∈ V(I)`. -/
theorem exists_lift_point_of_leading_ne_zero [IsAlgClosed K] {k : ℕ}
    (I : HomogeneousIdeal (MvPolynomial.homogeneousSubmodule (Fin (k + 1)) K))
    [I.toIdeal.IsPrime]
    {d₀ : ℕ} (_hd₀ : 1 ≤ d₀) (c : ℕ → MvPolynomial (Fin k) K)
    (hP_mem : (∑ j ∈ Finset.range (d₀ + 1),
      MvPolynomial.rename Fin.succ (c j) * MvPolynomial.X 0 ^ j) ∈ I.toIdeal)
    {w' : Fin k → K}
    (hw'_I' : ∀ g ∈ I.toIdeal.comap (MvPolynomial.rename (R := K) Fin.succ).toRingHom,
      MvPolynomial.eval w' g = 0)
    (hw'_cd : MvPolynomial.eval w' (c d₀) ≠ 0) :
    ∃ α : K, ∀ f ∈ I.toIdeal, MvPolynomial.eval (Fin.cons α w') f = 0 := by
  classical
  let ι : MvPolynomial (Fin k) K →ₐ[K] MvPolynomial (Fin (k + 1)) K :=
    MvPolynomial.rename Fin.succ
  let I' : Ideal (MvPolynomial (Fin k) K) := I.toIdeal.comap ι.toRingHom
  let R' := MvPolynomial (Fin k) K ⧸ I'
  let R := MvPolynomial (Fin (k + 1)) K ⧸ I.toIdeal
  have _ : I'.IsPrime := Ideal.IsPrime.comap ι.toRingHom
  have _ : IsDomain R' := Ideal.Quotient.isDomain I'
  have _ : IsDomain R := Ideal.Quotient.isDomain I.toIdeal
  let mapR : R' →ₐ[K] R :=
    Ideal.Quotient.liftₐ I' ((Ideal.Quotient.mkₐ K I.toIdeal).comp ι) (fun a ha ↦
      Ideal.Quotient.eq_zero_iff_mem.mpr (show ι a ∈ I.toIdeal from ha))
  have hmapR_inj : Function.Injective mapR := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    change Ideal.Quotient.mk I.toIdeal (ι p) = 0 at hx
    have hp : ι p ∈ I.toIdeal := Ideal.Quotient.eq_zero_iff_mem.mp hx
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hp
  let f' : R' := Ideal.Quotient.mk I' (c d₀)
  have hf'_ne : f' ≠ 0 := fun h0 ↦
    hw'_cd (hw'_I' (c d₀) (Ideal.Quotient.eq_zero_iff_mem.mp h0))
  let f : R := mapR f'
  have hf_ne : f ≠ 0 := fun h0 ↦ hf'_ne (hmapR_inj (by rw [map_zero]; exact h0))
  let S' := Localization.Away f'
  let S := Localization.Away f
  have hle' := powers_le_nonZeroDivisors_of_noZeroDivisors hf'_ne
  have hle := powers_le_nonZeroDivisors_of_noZeroDivisors hf_ne
  have _ : IsDomain S' := IsLocalization.isDomain_localization hle'
  have _ : IsDomain S := IsLocalization.isDomain_localization hle
  have hmap_mem : Submonoid.powers f' ≤ Submonoid.comap mapR.toRingHom (Submonoid.powers f) := by
    rintro _ ⟨m, rfl⟩; exact ⟨m, (map_pow mapR.toRingHom f' m).symm⟩
  let mapS : S' →+* S := IsLocalization.map S mapR.toRingHom hmap_mem
  have hmapS_inj : Function.Injective mapS := by
    intro x y hxy
    obtain ⟨⟨rx, sx⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers f') x
    obtain ⟨⟨ry, sy⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers f') y
    simp only [mapS, IsLocalization.map_mk'] at hxy
    rw [IsLocalization.mk'_eq_iff_eq] at hxy ⊢
    have h1 : mapR (sy.1 * rx) = mapR (sx.1 * ry) := by
      simpa [map_mul] using IsLocalization.injective S hle hxy
    exact congrArg (algebraMap R' S') (hmapR_inj h1)
  let _ : Algebra S' S := mapS.toAlgebra
  have _ : FaithfulSMul S' S := (faithfulSMul_iff_algebraMap_injective S' S).mpr hmapS_inj
  have _ : IsScalarTower K S' S := IsScalarTower.of_algebraMap_eq fun r ↦ by
    change algebraMap R S (algebraMap K R r) = mapS (algebraMap R' S' (algebraMap K R' r))
    rw [IsLocalization.map_eq]; congr 1; exact (mapR.commutes r).symm
  have _ : Algebra.FiniteType K S := by
    have _ : Algebra.FiniteType R S := IsLocalization.finiteType_of_monoid_fg
      (Submonoid.powers f) S
    exact Algebra.FiniteType.trans (R := K) (S := R) (A := S) inferInstance inferInstance
  let x0S : S := algebraMap R S (Ideal.Quotient.mk I.toIdeal (MvPolynomial.X 0))
  have hx0_int : IsIntegral S' x0S := by
    let invF' : S' := IsLocalization.Away.invSelf f'
    have hinvF'_mul : invF' * algebraMap R' S' f' = 1 := by
      simp [invF', IsLocalization.Away.invSelf]
    let monicP : Polynomial S' := Polynomial.X ^ d₀ +
      ∑ j ∈ Finset.range d₀, Polynomial.C (invF' * algebraMap R' S' (Ideal.Quotient.mk I' (c j))) *
        Polynomial.X ^ j
    have hmonic : monicP.Monic := by
      refine Polynomial.monic_X_pow_add ?_
      refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
      refine (Finset.sup_lt_iff (show (⊥ : WithBot ℕ) < (d₀ : WithBot ℕ) by simp)).mpr fun j hj ↦ ?_
      exact lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le _ _)
        (by exact_mod_cast Finset.mem_range.mp hj)
    refine ⟨monicP, hmonic, ?_⟩
    rw [← Polynomial.coe_eval₂RingHom, map_add, map_sum]
    simp only [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X_pow]
    have hmul_f : algebraMap S' S (algebraMap R' S' f') *
        (x0S ^ d₀ + ∑ j ∈ Finset.range d₀,
          Polynomial.eval₂ (algebraMap S' S) x0S
            (Polynomial.C (invF' * algebraMap R' S' (Ideal.Quotient.mk I' (c j))) *
              Polynomial.X ^ j)) = 0 := by
      rw [mul_add, Finset.mul_sum]
      have hterm : ∀ j ∈ Finset.range d₀,
          algebraMap S' S (algebraMap R' S' f') *
            Polynomial.eval₂ (algebraMap S' S) x0S
              (Polynomial.C (invF' * algebraMap R' S' (Ideal.Quotient.mk I' (c j))) *
                Polynomial.X ^ j) =
            algebraMap R S (Ideal.Quotient.mk I.toIdeal (ι (c j) * MvPolynomial.X 0 ^ j)) := by
        intro j _
        rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow, ← mul_assoc,
          ← map_mul, ← mul_assoc, mul_comm (algebraMap R' S' f'), hinvF'_mul, one_mul]
        change mapS (algebraMap R' S' (Ideal.Quotient.mk I' (c j))) * x0S ^ j = _
        rw [IsLocalization.map_eq, map_mul, map_pow, map_mul, map_pow]
        rfl
      rw [Finset.sum_congr rfl hterm]
      have htop : algebraMap S' S (algebraMap R' S' f') * x0S ^ d₀ =
          algebraMap R S (Ideal.Quotient.mk I.toIdeal (ι (c d₀) * MvPolynomial.X 0 ^ d₀)) := by
        change mapS (algebraMap R' S' f') * x0S ^ d₀ = _
        rw [IsLocalization.map_eq, map_mul, map_pow, map_mul, map_pow]
        rfl
      rw [htop, add_comm, ← Finset.sum_range_succ, ← map_sum, ← map_sum,
        Ideal.Quotient.eq_zero_iff_mem.mpr hP_mem, map_zero]
    have hfS_ne : algebraMap S' S (algebraMap R' S' f') ≠ 0 := by
      change mapS (algebraMap R' S' f') ≠ 0
      rw [IsLocalization.map_eq]
      exact fun h0 ↦ hf_ne (IsLocalization.injective S hle (by rwa [map_zero]))
    exact (mul_eq_zero.mp hmul_f).resolve_left hfS_ne
  have _ : Algebra.IsIntegral S' S := by
    constructor
    intro z
    obtain ⟨⟨r, s⟩, hz⟩ := IsLocalization.mk'_surjective (Submonoid.powers f) z
    rw [← hz]; dsimp only
    obtain ⟨m, hm⟩ := s.2
    let s' : Submonoid.powers f' := ⟨f' ^ m, ⟨m, rfl⟩⟩
    have hinv_mem : IsLocalization.mk' (M := Submonoid.powers f) S (1 : R) s =
        algebraMap S' S (IsLocalization.mk' (M := Submonoid.powers f') S' (1 : R') s') := by
      change _ = mapS (IsLocalization.mk' (M := Submonoid.powers f') S' (1 : R') s')
      rw [IsLocalization.map_mk']
      congr 1
      · exact (map_one mapR.toRingHom).symm
      · exact Subtype.ext (by
          change (s : R) = mapR (f' ^ m)
          rw [map_pow]
          exact hm.symm)
    have hz_eq : IsLocalization.mk' (M := Submonoid.powers f) S r s =
        algebraMap R S r * algebraMap S' S
          (IsLocalization.mk' (M := Submonoid.powers f') S' (1 : R') s') := by
      rw [← hinv_mem]
      symm
      rw [IsLocalization.eq_mk'_iff_mul_eq (M := Submonoid.powers f), mul_assoc,
        IsLocalization.mk'_spec (M := Submonoid.powers f), map_one, mul_one]
    rw [hz_eq]
    refine IsIntegral.mul ?_ isIntegral_algebraMap
    clear hz hz_eq
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective r
    induction g using MvPolynomial.induction_on with
    | C a =>
      have : algebraMap R S (Ideal.Quotient.mk I.toIdeal (MvPolynomial.C a)) =
          algebraMap S' S (algebraMap R' S' (Ideal.Quotient.mk I' (MvPolynomial.C a))) := by
        change _ = mapS (algebraMap R' S' _)
        rw [IsLocalization.map_eq]
        exact congrArg (algebraMap R S ∘ Ideal.Quotient.mk I.toIdeal)
          (MvPolynomial.rename_C Fin.succ a).symm
      rw [this]; exact isIntegral_algebraMap
    | add p q hp hq => rw [map_add, map_add]; exact hp.add hq
    | mul_X p i hp =>
      rw [map_mul, map_mul]
      refine hp.mul ?_
      refine Fin.cases hx0_int (fun j ↦ ?_) i
      have : algebraMap R S (Ideal.Quotient.mk I.toIdeal (MvPolynomial.X j.succ)) =
          algebraMap S' S (algebraMap R' S' (Ideal.Quotient.mk I' (MvPolynomial.X j))) := by
        change _ = mapS (algebraMap R' S' _)
        rw [IsLocalization.map_eq]
        exact congrArg (algebraMap R S ∘ Ideal.Quotient.mk I.toIdeal)
          (MvPolynomial.rename_X Fin.succ j).symm
      rw [this]; exact isIntegral_algebraMap
  let evR' : R' →ₐ[K] K := Ideal.Quotient.liftₐ I' (MvPolynomial.aeval w') (fun g hg ↦ hw'_I' g hg)
  have hevR'_f' : IsUnit (evR' f') := isUnit_iff_ne_zero.mpr hw'_cd
  let evS' : S' →+* K := IsLocalization.Away.lift f' hevR'_f'
  have hevS'_alg : ∀ c : K, evS' (algebraMap K S' c) = c := fun c ↦ by
    rw [IsScalarTower.algebraMap_apply K R' S', IsLocalization.Away.lift_eq]
    exact evR'.commutes c
  let m' : Ideal S' := RingHom.ker evS'
  have hm'_max : m'.IsMaximal := by
    rw [Ideal.Quotient.maximal_ideal_iff_isField_quotient]
    have hsurj : Function.Surjective evS' := fun c ↦ ⟨algebraMap K S' c, hevS'_alg c⟩
    exact (RingHom.quotientKerEquivOfSurjective hsurj).toMulEquiv.isField (Field.toIsField K)
  obtain ⟨M, hM_max, hM_lies⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := S) m'
  let _ : Field (S ⧸ M) := Ideal.Quotient.field M
  have _ : Module.Finite K (S ⧸ M) := finite_of_finite_type_of_isJacobsonRing K (S ⧸ M)
  let liftK : S ⧸ M →ₐ[K] K := IsAlgClosed.lift
  let evFull : MvPolynomial (Fin (k + 1)) K →ₐ[K] K :=
    liftK.comp ((Ideal.Quotient.mkₐ K M).comp
      ((IsScalarTower.toAlgHom K R S).comp (Ideal.Quotient.mkₐ K I.toIdeal)))
  refine ⟨evFull (MvPolynomial.X 0), fun g hg ↦ ?_⟩
  have hev_eq : MvPolynomial.aeval (Fin.cons (evFull (MvPolynomial.X 0)) w') = evFull := by
    apply MvPolynomial.algHom_ext
    intro i
    refine Fin.cases (by simp) (fun j ↦ ?_) i
    simp only [MvPolynomial.aeval_X, Fin.cons_succ]
    have hdiff_m' : algebraMap R' S' (Ideal.Quotient.mk I' (MvPolynomial.X j)) -
        algebraMap K S' (w' j) ∈ m' := by
      change evS' (algebraMap R' S' (Ideal.Quotient.mk I' (MvPolynomial.X j)) -
        algebraMap K S' (w' j)) = 0
      have hevX : evR'.toRingHom (Ideal.Quotient.mk I' (MvPolynomial.X j)) = w' j :=
        MvPolynomial.aeval_X w' j
      rw [map_sub, IsLocalization.Away.lift_eq, hevS'_alg, hevX, sub_self]
    have hdiff_M : algebraMap S' S
        (algebraMap R' S' (Ideal.Quotient.mk I' (MvPolynomial.X j)) -
          algebraMap K S' (w' j)) ∈ M := by
      have hunder : m' = M.under S' := hM_lies.over
      rw [hunder] at hdiff_m'; exact hdiff_m'
    have hzero : liftK (Ideal.Quotient.mk M (algebraMap S' S
        (algebraMap R' S' (Ideal.Quotient.mk I' (MvPolynomial.X j)) -
          algebraMap K S' (w' j)))) = 0 := by
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hdiff_M, map_zero]
    rw [map_sub, map_sub, map_sub] at hzero
    have h1 : liftK (Ideal.Quotient.mk M
        (algebraMap S' S (algebraMap R' S' (Ideal.Quotient.mk I' (MvPolynomial.X j))))) =
        evFull (MvPolynomial.X j.succ) := by
      change liftK (Ideal.Quotient.mk M (mapS (algebraMap R' S' _))) = _
      rw [IsLocalization.map_eq]
      have hmapX : mapR (Ideal.Quotient.mk I' (MvPolynomial.X j)) =
          Ideal.Quotient.mk I.toIdeal (MvPolynomial.X j.succ) := by
        change Ideal.Quotient.mk I.toIdeal (ι (MvPolynomial.X j)) = _
        rw [MvPolynomial.rename_X]
      change liftK (Ideal.Quotient.mk M (algebraMap R S (mapR _))) =
        liftK (Ideal.Quotient.mk M (algebraMap R S (Ideal.Quotient.mk I.toIdeal _)))
      rw [hmapX]
    have h2 : liftK (Ideal.Quotient.mk M (algebraMap S' S (algebraMap K S' (w' j)))) = w' j := by
      have hsc : algebraMap S' S (algebraMap K S' (w' j)) = algebraMap K S (w' j) :=
        (IsScalarTower.algebraMap_apply K S' S (w' j)).symm
      rw [hsc]
      have hmk : Ideal.Quotient.mk M (algebraMap K S (w' j)) = algebraMap K (S ⧸ M) (w' j) := rfl
      rw [hmk, liftK.commutes]
      rfl
    rw [h1, h2, sub_eq_zero] at hzero
    exact hzero.symm
  have hg0 : evFull g = 0 := by
    change liftK (Ideal.Quotient.mk M (algebraMap R S (Ideal.Quotient.mk I.toIdeal g))) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hg, map_zero, map_zero, map_zero]
  simpa [← congrArg (fun φ : MvPolynomial (Fin (k + 1)) K →ₐ[K] K ↦ φ g) hev_eq] using hg0

end CoordChangeAndElim

end AlgebraicGeometry
