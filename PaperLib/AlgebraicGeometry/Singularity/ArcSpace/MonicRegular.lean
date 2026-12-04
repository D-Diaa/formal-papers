/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.Regular.RegularSequence

import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.Polynomial.Quotient
import TauCeti.RingTheory.MvPolynomial.RegularSequence

/-!
# Monic Polynomials, Mod-$p^n$ Regularity, and Regular Sequences

This module develops scalar regularity and regular-sequence permanence for univariate and
multivariate polynomial rings, quotients of Noetherian rings by regular sequences, and mod-$p^n$
regular elements (`PaperLib.AlgebraicGeometry.IsPRegularElem`) under standard Lean axioms,
supporting arithmetic $p$-jet spaces.

## Main definitions

- `PaperLib.AlgebraicGeometry.IsPRegularElem`: mod-$p^n$ regularity predicate for an element of a
  commutative ring.

## Main results

- `PaperLib.AlgebraicGeometry.isSMulRegular_mvPolynomial_C`,
  `PaperLib.AlgebraicGeometry.isSMulRegular_mvPolynomial_natCast`,
  `PaperLib.AlgebraicGeometry.isRegular_C_of_isRegular`,
  `PaperLib.AlgebraicGeometry.C_mem_nonZeroDivisors_of_mem_nonZeroDivisors`: scalar regularity and
  non-zero-divisor permanence for constant univariate and multivariate polynomials.
- `PaperLib.AlgebraicGeometry.isWeaklyRegular_append_singleton_of_cons`,
  `PaperLib.AlgebraicGeometry.isSMulRegular_quotient_of_isWeaklyRegular_append`,
  `PaperLib.AlgebraicGeometry.isSMulRegular_quotient_of_isWeaklyRegular_cons_of_mem_jacobson`,
  `PaperLib.AlgebraicGeometry.isSMulRegular_quotient_of_isWeaklyRegular_cons_of_isAdicComplete`,
  `PaperLib.AlgebraicGeometry.isSMulRegular_quotient_of_isRegular_cons_of_isAdicComplete`,
  `PaperLib.AlgebraicGeometry.isSMulRegular_quotient_of_isWeaklyRegular_cons_of_isLocalRing`,
  `PaperLib.AlgebraicGeometry.isSMulRegular_quotient_of_isRegular_cons_of_isLocalRing`: Jacobson
  sequence rotation and scalar regularity of $p$ on quotients by (weakly) regular sequences.
- `PaperLib.AlgebraicGeometry.isPRegularElem_def`,
  `PaperLib.AlgebraicGeometry.isPRegularElem_iff`,
  `PaperLib.AlgebraicGeometry.isPRegularElem_one`,
  `PaperLib.AlgebraicGeometry.IsPRegularElem.mul`,
  `PaperLib.AlgebraicGeometry.IsPRegularElem.succ`,
  `PaperLib.AlgebraicGeometry.IsPRegularElem.succ_of_mem_nonZeroDivisors`,
  `PaperLib.AlgebraicGeometry.isPRegularElem_of_mem_nonZeroDivisors_quotient`,
  `PaperLib.AlgebraicGeometry.isSMulRegular_quotient_of_isPRegularElem`,
  `PaperLib.AlgebraicGeometry.IsPRegularElem.of_ringEquiv`,
  `PaperLib.AlgebraicGeometry.isPRegularElem_ringEquiv_iff`,
  `PaperLib.AlgebraicGeometry.isPRegularElem_of_monic`,
  `PaperLib.AlgebraicGeometry.isPRegularElem_mvPolynomial_X`: mod-$p^n$ regularity properties,
  inductive lifting, quotient $p$-torsion-freeness, and monic/indeterminate instances.
- `PaperLib.AlgebraicGeometry.isRegular_X_cons_map_C`,
  `PaperLib.AlgebraicGeometry.isRegular_X_singleton`,
  `PaperLib.AlgebraicGeometry.isRegular_cons_natCast_mvPolynomial_X_of_nodup`: regular sequences of
  univariate and multivariate indeterminates.
- `PaperLib.AlgebraicGeometry.isPRegularElem_X_int`,
  `PaperLib.AlgebraicGeometry.isPRegularElem_X_mvPolynomial_int`,
  `PaperLib.AlgebraicGeometry.not_isPRegularElem_zero_int`,
  `PaperLib.AlgebraicGeometry.isRegular_X_pair_mvPolynomial_int`,
  `PaperLib.AlgebraicGeometry.isRegular_cons_p_X_pair_mvPolynomial_int`,
  `PaperLib.AlgebraicGeometry.not_isRegular_dup`,
  `PaperLib.AlgebraicGeometry.not_isRegular_X_dup_mvPolynomial_int`: positive and negative
  non-vacuity witnesses.

## References

* W. Bruns and J. Herzog, *Cohen-Macaulay Rings*, Cambridge University Press, 1998, Ch. 1,
  DOI `10.1017/cbo9780511608681`.
* H. Matsumura, *Commutative Ring Theory*, Cambridge University Press, 1986, Section 16 (esp.
  Theorem 16.3), DOI `10.1017/cbo9781139171762`.
* A. Buium, *Arithmetic Differential Equations*, American Mathematical Society, 2005, Ch. 3,
  DOI `10.1090/surv/118`.

## Tags

regular sequence, monic polynomial, mod-$p^n$ regularity, Jacobson radical, Noetherian ring
-/

public section

namespace PaperLib.AlgebraicGeometry

open scoped Pointwise
open Polynomial

section PolynomialConstantRegular

/-- Scalar regularity of $a \in A$ lifts along `MvPolynomial.C` to `MvPolynomial σ A`. -/
theorem isSMulRegular_mvPolynomial_C {A σ : Type*} [CommSemiring A] {a : A}
    (ha : IsSMulRegular A a) : IsSMulRegular (MvPolynomial σ A) (MvPolynomial.C (σ := σ) a) := by
  intro f g hfg
  ext m
  have hm := congr_arg (fun P : MvPolynomial σ A ↦ P.coeff m) hfg
  simp only [smul_eq_mul, MvPolynomial.coeff_C_mul] at hm
  exact ha hm

/-- Scalar regularity of $(p : A)$ lifts to $(p : \mathrm{MvPolynomial}\,\sigma\,A)$. -/
theorem isSMulRegular_mvPolynomial_natCast {p : ℕ} {A σ : Type*} [CommSemiring A]
    (hp : IsSMulRegular A (p : A)) :
    IsSMulRegular (MvPolynomial σ A) (p : MvPolynomial σ A) := by
  rw [← MvPolynomial.C_eq_natCast]
  exact isSMulRegular_mvPolynomial_C hp

/-- Every regular element $b \in B$ of a semiring remains regular as `Polynomial.C b` in $B[X]$. -/
theorem isRegular_C_of_isRegular {B : Type*} [Semiring B] {b : B} (hb : IsRegular b) :
    IsRegular (Polynomial.C b) := by
  refine ⟨fun f g hfg ↦ ?_, fun f g hfg ↦ ?_⟩
  · ext n
    have hn := congr_arg (fun P : B[X] ↦ P.coeff n) hfg
    simp only [coeff_C_mul] at hn
    exact hb.left hn
  · ext n
    have hn := congr_arg (fun P : B[X] ↦ P.coeff n) hfg
    simp only [coeff_mul_C] at hn
    exact hb.right hn

/-- Every non-zero-divisor $b \in B$ of a semiring remains a non-zero-divisor in $B[X]$. -/
theorem C_mem_nonZeroDivisors_of_mem_nonZeroDivisors {B : Type*} [Semiring B] {b : B}
    (hb : b ∈ nonZeroDivisors B) : Polynomial.C b ∈ nonZeroDivisors B[X] := by
  refine mem_nonZeroDivisors_iff.mpr ⟨fun f hf ↦ ?_, fun f hf ↦ ?_⟩
  · ext n
    have hn := congr_arg (fun P : B[X] ↦ P.coeff n) hf
    simp only [coeff_C_mul, coeff_zero] at hn
    exact (mem_nonZeroDivisors_iff.mp hb).1 (f.coeff n) hn
  · ext n
    have hn := congr_arg (fun P : B[X] ↦ P.coeff n) hf
    simp only [coeff_mul_C, coeff_zero] at hn
    exact (mem_nonZeroDivisors_iff.mp hb).2 (f.coeff n) hn

end PolynomialConstantRegular

section QuotientSMulRegular

variable {B : Type*} [CommRing B]

/-- If `bs ++ [(p : B)]` is weakly regular on $B$, then $p$ is regular on `B ⧸ Ideal.ofList bs`. -/
theorem isSMulRegular_quotient_of_isWeaklyRegular_append (p : ℕ) (bs : List B)
    (hreg : RingTheory.Sequence.IsWeaklyRegular B (bs ++ [(p : B)])) :
    IsSMulRegular (B ⧸ Ideal.ofList bs) (p : B ⧸ Ideal.ofList bs) := by
  rw [RingTheory.Sequence.isWeaklyRegular_append_iff,
    RingTheory.Sequence.isWeaklyRegular_singleton_iff, Ideal.smul_eq_mul, Ideal.mul_top] at hreg
  intro x y hxy
  exact hreg.2 (by
    simpa only [smul_eq_mul, Algebra.smul_def, Ideal.Quotient.algebraMap_eq, map_natCast] using hxy)

/-- Over a commutative ring $B$, if $x \in \mathrm{jacobson}(\bot)$ and `x :: bs` is weakly regular
on a Noetherian $B$-module $N$, then `bs ++ [x]` is weakly regular on $N$. -/
theorem isWeaklyRegular_append_singleton_of_cons {x : B}
    (hx : x ∈ (⊥ : Ideal B).jacobson) (bs : List B) {N : Type*} [AddCommGroup N] [Module B N]
    [IsNoetherian B N] (h : RingTheory.Sequence.IsWeaklyRegular N (x :: bs)) :
    RingTheory.Sequence.IsWeaklyRegular N (bs ++ [x]) := by
  induction bs generalizing N with
  | nil => exact h
  | cons b bs ih =>
    have hsplit : x :: b :: bs = [x, b] ++ bs := rfl
    rw [hsplit, RingTheory.Sequence.isWeaklyRegular_append_iff] at h
    have hba : RingTheory.Sequence.IsWeaklyRegular N [b, x] := by
      let h1 := h.1
      let K : Submodule B N := (LinearMap.lsmul B N b).ker
      have h2 : K = x • K → K = ⊥ := fun h' ↦
        Submodule.eq_bot_of_eq_pointwise_smul_of_mem_jacobson_annihilator
          (IsNoetherian.noetherian _) h' (Ideal.jacobson_mono bot_le hx)
      rw [RingTheory.Sequence.isWeaklyRegular_cons_iff,
        RingTheory.Sequence.isWeaklyRegular_singleton_iff] at h1 ⊢
      obtain ⟨ha, hb⟩ := h1
      rw [← _root_.isSMulRegular_iff_ker_lsmul_eq_bot] at h2
      have hle : K ≤ x • K := by
        refine le_of_eq_of_le ?_ <| _root_.smul_top_inf_eq_smul_of_isSMulRegular_on_quot <|
          ha.of_injective _ <| LinearMap.ker_eq_bot.mp <|
            Submodule.ker_liftQ_eq_bot' K (LinearMap.lsmul B N b) rfl
        rw [← (_root_.isSMulRegular_on_quot_iff_lsmul_comap_eq _ _).mp hb]
        exact (inf_eq_right.mpr (LinearMap.ker_le_comap _)).symm
      specialize h2 (le_antisymm hle (Submodule.smul_le_self_of_tower x K))
      rwa [ha.isSMulRegular_on_quot_iff_smul_top_inf_eq_smul, inf_comm, smul_comm,
        ← h2.isSMulRegular_on_quot_iff_smul_top_inf_eq_smul, and_iff_left hb]
    have heq : Ideal.ofList [x, b] = Ideal.ofList [b, x] :=
      congrArg Ideal.span <| Set.ext fun _ ↦ (List.Perm.swap b x []).mem_iff
    have hquot :
        RingTheory.Sequence.IsWeaklyRegular (N ⧸ (Ideal.ofList [b, x] • ⊤ : Submodule B N)) bs :=
      ((Submodule.quotEquivOfEq _ _ (congrArg₂ _ heq rfl)).isWeaklyRegular_congr bs).mp h.2
    have hbx_bs : RingTheory.Sequence.IsWeaklyRegular N (b :: x :: bs) :=
      (RingTheory.Sequence.isWeaklyRegular_append_iff N [b, x] bs).mpr ⟨hba, hquot⟩
    rw [RingTheory.Sequence.isWeaklyRegular_cons_iff] at hbx_bs
    rw [List.cons_append, RingTheory.Sequence.isWeaklyRegular_cons_iff]
    exact ⟨hbx_bs.1, ih hbx_bs.2⟩

/-- Over a Noetherian ring $B$, if `(p : B) :: bs` is weakly regular and `(p : B)` lies in
`jacobson ⊥`, then $p$ is regular on `B ⧸ Ideal.ofList bs`. -/
theorem isSMulRegular_quotient_of_isWeaklyRegular_cons_of_mem_jacobson
    [IsNoetherianRing B] (p : ℕ) (bs : List B) (hp_jac : (p : B) ∈ (⊥ : Ideal B).jacobson)
    (hreg : RingTheory.Sequence.IsWeaklyRegular B ((p : B) :: bs)) :
    IsSMulRegular (B ⧸ Ideal.ofList bs) (p : B ⧸ Ideal.ofList bs) :=
  isSMulRegular_quotient_of_isWeaklyRegular_append p bs
    (isWeaklyRegular_append_singleton_of_cons hp_jac bs hreg)

/-- Over a Noetherian $(p)$-adically complete ring $B$, if `(p : B) :: bs` is weakly regular on $B$,
then $p$ is regular on `B ⧸ Ideal.ofList bs`. -/
theorem isSMulRegular_quotient_of_isWeaklyRegular_cons_of_isAdicComplete
    [IsNoetherianRing B] (p : ℕ) [IsAdicComplete (Ideal.span {(p : B)}) B] (bs : List B)
    (hreg : RingTheory.Sequence.IsWeaklyRegular B ((p : B) :: bs)) :
    IsSMulRegular (B ⧸ Ideal.ofList bs) (p : B ⧸ Ideal.ofList bs) := by
  have hp_jac : (p : B) ∈ (⊥ : Ideal B).jacobson := by
    rw [Ideal.jacobson_bot]
    exact IsAdicComplete.le_jacobson (Ideal.span {(p : B)}) (Ideal.subset_span rfl)
  exact isSMulRegular_quotient_of_isWeaklyRegular_cons_of_mem_jacobson p bs hp_jac hreg

/-- Over a Noetherian $(p)$-adically complete ring $B$, if `(p : B) :: bs` is a regular sequence on
$B$, then $p$ is regular on `B ⧸ Ideal.ofList bs`. -/
theorem isSMulRegular_quotient_of_isRegular_cons_of_isAdicComplete
    [IsNoetherianRing B] (p : ℕ) [IsAdicComplete (Ideal.span {(p : B)}) B] (bs : List B)
    (hreg : RingTheory.Sequence.IsRegular B ((p : B) :: bs)) :
    IsSMulRegular (B ⧸ Ideal.ofList bs) (p : B ⧸ Ideal.ofList bs) :=
  isSMulRegular_quotient_of_isWeaklyRegular_cons_of_isAdicComplete p bs hreg.toIsWeaklyRegular

/-- Over a Noetherian local ring $B$ with $(p : B)$ in the maximal ideal, if `(p : B) :: bs` is
weakly regular on $B$, then $p$ is regular on `B ⧸ Ideal.ofList bs`. -/
theorem isSMulRegular_quotient_of_isWeaklyRegular_cons_of_isLocalRing
    [IsNoetherianRing B] [IsLocalRing B] (p : ℕ) (bs : List B)
    (hp_max : (p : B) ∈ IsLocalRing.maximalIdeal B)
    (hreg : RingTheory.Sequence.IsWeaklyRegular B ((p : B) :: bs)) :
    IsSMulRegular (B ⧸ Ideal.ofList bs) (p : B ⧸ Ideal.ofList bs) :=
  isSMulRegular_quotient_of_isWeaklyRegular_cons_of_mem_jacobson p bs
    (IsLocalRing.maximalIdeal_le_jacobson ⊥ hp_max) hreg

/-- Over a Noetherian local ring $B$, if `(p : B) :: bs` is a regular sequence on $B$, then $p$ is
regular on `B ⧸ Ideal.ofList bs`. -/
theorem isSMulRegular_quotient_of_isRegular_cons_of_isLocalRing
    [IsNoetherianRing B] [IsLocalRing B] (p : ℕ) (bs : List B)
    (hreg : RingTheory.Sequence.IsRegular B ((p : B) :: bs)) :
    IsSMulRegular (B ⧸ Ideal.ofList bs) (p : B ⧸ Ideal.ofList bs) :=
  isSMulRegular_quotient_of_isWeaklyRegular_append p bs
    (IsLocalRing.isRegular_of_perm hreg
      (List.perm_append_singleton (p : B) bs).symm).toIsWeaklyRegular

end QuotientSMulRegular

section PRegularElem

/-- Mod-$p^n$ regularity of $b \in A$: for every $n \in \mathbb{N}$ and $x \in A$,
$b x \in (p^n)$ implies $x \in (p^n)$. -/
@[expose] def IsPRegularElem (p : ℕ) {A : Type*} [CommRing A] (b : A) : Prop :=
  ∀ n : ℕ, ∀ x : A, b * x ∈ Ideal.span {(p : A) ^ n} → x ∈ Ideal.span {(p : A) ^ n}

/-- Definitional equality for `PaperLib.AlgebraicGeometry.IsPRegularElem`. -/
theorem isPRegularElem_def (p : ℕ) {A : Type*} [CommRing A] (b : A) :
    IsPRegularElem p b =
      (∀ n : ℕ, ∀ x : A, b * x ∈ Ideal.span {(p : A) ^ n} → x ∈ Ideal.span {(p : A) ^ n}) := rfl

/-- Unfolding equivalence for `PaperLib.AlgebraicGeometry.IsPRegularElem`. -/
@[grind =]
theorem isPRegularElem_iff (p : ℕ) {A : Type*} [CommRing A] (b : A) :
    IsPRegularElem p b ↔
      ∀ n : ℕ, ∀ x : A, b * x ∈ Ideal.span {(p : A) ^ n} → x ∈ Ideal.span {(p : A) ^ n} :=
  Iff.rfl

/-- The multiplicative identity $1 \in A$ satisfies
`PaperLib.AlgebraicGeometry.IsPRegularElem`. -/
theorem isPRegularElem_one (p : ℕ) {A : Type*} [CommRing A] : IsPRegularElem p (1 : A) :=
  fun _ _ hx ↦ by simpa using hx

/-- `PaperLib.AlgebraicGeometry.IsPRegularElem` is closed under multiplication. -/
theorem IsPRegularElem.mul {p : ℕ} {A : Type*} [CommRing A] {a b : A}
    (ha : IsPRegularElem p a) (hb : IsPRegularElem p b) : IsPRegularElem p (a * b) :=
  fun n x hx ↦ hb n x (ha n (b * x) (mul_assoc a b x ▸ hx))

/-- Inductive step for `PaperLib.AlgebraicGeometry.IsPRegularElem` along powers of $p$ on a ring
where multiplication by $(p : A)$ is regular. -/
theorem IsPRegularElem.succ {p : ℕ} {A : Type*} [CommRing A] (htf : IsSMulRegular A (p : A))
    {b : A} (hb : ∀ x : A, b * x ∈ Ideal.span {(p : A)} → x ∈ Ideal.span {(p : A)}) {n : ℕ}
    (hn : ∀ x : A, b * x ∈ Ideal.span {(p : A) ^ n} → x ∈ Ideal.span {(p : A) ^ n})
    (x : A) (hx : b * x ∈ Ideal.span {(p : A) ^ (n + 1)}) :
    x ∈ Ideal.span {(p : A) ^ (n + 1)} := by
  have hx_n : b * x ∈ Ideal.span {(p : A) ^ n} := by
    rw [Ideal.mem_span_singleton] at hx ⊢
    rcases hx with ⟨c, hc⟩
    exact ⟨(p : A) * c, by rw [hc, pow_succ]; ring⟩
  have hx_mem := hn x hx_n
  rw [Ideal.mem_span_singleton] at hx_mem hx ⊢
  rcases hx_mem with ⟨y, rfl⟩
  rcases hx with ⟨z, hz⟩
  have hby : ((p : A) ^ n) • (b * y) = ((p : A) ^ n) • ((p : A) * z) := by
    simp only [smul_eq_mul]
    calc (p : A) ^ n * (b * y) = b * ((p : A) ^ n * y) := by ring
      _ = (p : A) ^ (n + 1) * z := hz
      _ = (p : A) ^ n * ((p : A) * z) := by rw [pow_succ]; ring
  have hy_mem : y ∈ Ideal.span {(p : A)} :=
    hb y (Ideal.mem_span_singleton.mpr ⟨z, (htf.pow n) hby⟩)
  rcases Ideal.mem_span_singleton.mp hy_mem with ⟨w, rfl⟩
  exact ⟨w, by rw [pow_succ]; ring⟩

/-- Variant of `PaperLib.AlgebraicGeometry.IsPRegularElem.succ` from a mod-$p$
non-zero-divisor. -/
theorem IsPRegularElem.succ_of_mem_nonZeroDivisors {p : ℕ} {A : Type*} [CommRing A]
    (htf : IsSMulRegular A (p : A)) {b : A}
    (hb : Ideal.Quotient.mk (Ideal.span {(p : A)}) b ∈
      nonZeroDivisors (A ⧸ Ideal.span {(p : A)}))
    {n : ℕ} (hn : ∀ x : A, b * x ∈ Ideal.span {(p : A) ^ n} → x ∈ Ideal.span {(p : A) ^ n})
    (x : A) (hx : b * x ∈ Ideal.span {(p : A) ^ (n + 1)}) :
    x ∈ Ideal.span {(p : A) ^ (n + 1)} := by
  refine IsPRegularElem.succ htf (fun y hy ↦ ?_) hn x hx
  rw [← Ideal.Quotient.eq_zero_iff_mem] at hy ⊢
  rw [map_mul] at hy
  exact mem_nonZeroDivisors_iff_left.mp hb _ hy

/-- If $(p : A)$ is scalar-regular on $A$ and the residue class of $b$ modulo $(p)$ is a
non-zero-divisor in $A / (p)$, then $b$ satisfies `PaperLib.AlgebraicGeometry.IsPRegularElem`. -/
theorem isPRegularElem_of_mem_nonZeroDivisors_quotient {p : ℕ} {A : Type*} [CommRing A]
    (htf : IsSMulRegular A (p : A)) {b : A}
    (hb : Ideal.Quotient.mk (Ideal.span {(p : A)}) b ∈
      nonZeroDivisors (A ⧸ Ideal.span {(p : A)})) : IsPRegularElem p b := by
  intro n
  induction n with
  | zero =>
    intro x _
    rw [pow_zero, Ideal.span_singleton_one]
    exact Submodule.mem_top
  | succ n ih => exact IsPRegularElem.succ_of_mem_nonZeroDivisors htf hb ih

/-- If $(p : A)$ is scalar-regular on $A$ and `IsPRegularElem p b` holds, then $p$ is scalar-regular
on $A / (b)$. -/
theorem isSMulRegular_quotient_of_isPRegularElem {p : ℕ} {A : Type*} [CommRing A]
    (htf : IsSMulRegular A (p : A)) {b : A} (hreg : IsPRegularElem p b) :
    IsSMulRegular (A ⧸ Ideal.span {b}) (p : A ⧸ Ideal.span {b}) := by
  refine isSMulRegular_iff_right_eq_zero_of_smul.mpr fun q hq ↦ ?_
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
  have hmem : (p : A) * x ∈ Ideal.span {b} := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul, map_natCast, ← smul_eq_mul]
    exact hq
  rcases Ideal.mem_span_singleton.mp hmem with ⟨y, hy⟩
  have hby : b * y ∈ Ideal.span {(p : A) ^ 1} := by
    rw [pow_one, Ideal.mem_span_singleton]
    exact ⟨x, hy.symm⟩
  have hy_mem := hreg 1 y hby
  rw [pow_one, Ideal.mem_span_singleton] at hy_mem
  rcases hy_mem with ⟨z, rfl⟩
  have hpx : (p : A) • x = (p : A) • (b * z) := by
    simp only [smul_eq_mul]; rw [hy]; ring
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  exact ⟨z, htf hpx⟩

/-- `PaperLib.AlgebraicGeometry.IsPRegularElem` transfers along any ring isomorphism
$e : A \simeq_{+\ast} C$. -/
theorem IsPRegularElem.of_ringEquiv {p : ℕ} {A C : Type*} [CommRing A] [CommRing C]
    (e : A ≃+* C) {b : A} (hreg : IsPRegularElem p b) : IsPRegularElem p (e b) := by
  intro n x hx
  rw [Ideal.mem_span_singleton] at hx ⊢
  rcases hx with ⟨c, hc⟩
  have hmem : b * e.symm x ∈ Ideal.span {(p : A) ^ n} := by
    rw [Ideal.mem_span_singleton]
    refine ⟨e.symm c, e.injective ?_⟩
    simp only [map_mul, map_pow, map_natCast, RingEquiv.apply_symm_apply, hc]
  rcases Ideal.mem_span_singleton.mp (hreg n (e.symm x) hmem) with ⟨d, hd⟩
  refine ⟨e d, ?_⟩
  simpa only [map_mul, map_pow, map_natCast, RingEquiv.apply_symm_apply] using congr_arg e hd

/-- Equivalence form of ring-isomorphism invariance for
`PaperLib.AlgebraicGeometry.IsPRegularElem`. -/
theorem isPRegularElem_ringEquiv_iff {p : ℕ} {A C : Type*} [CommRing A] [CommRing C]
    (e : A ≃+* C) {b : A} : IsPRegularElem p (e b) ↔ IsPRegularElem p b :=
  ⟨fun h ↦ e.symm_apply_apply b ▸ h.of_ringEquiv e.symm, IsPRegularElem.of_ringEquiv e⟩

/-- Every monic polynomial $f \in B[X]$ over a commutative ring satisfies `IsPRegularElem`. -/
theorem isPRegularElem_of_monic {B : Type*} [CommRing B] (p : ℕ) {f : B[X]} (hf : f.Monic) :
    IsPRegularElem p f := by
  intro n g hfg
  let I : Ideal B := Ideal.span {(p : B) ^ n}
  let π : B →+* B ⧸ I := Ideal.Quotient.mk I
  rcases Ideal.mem_span_singleton.mp hfg with ⟨q, hq⟩
  have hmap : (f.map π) * (g.map π) = 0 := by
    rw [← Polynomial.map_mul, hq, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_natCast]
    have hp0 : (p : (B ⧸ I)[X]) ^ n = 0 := by
      rw [← Polynomial.C_eq_natCast, ← Polynomial.C_pow]
      exact Polynomial.C_eq_zero.mpr (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl))
    rw [hp0, zero_mul]
  have hg_map : g.map π = 0 := (hf.map π).isRegular.left (by simpa only [mul_zero] using hmap)
  rw [g.as_sum_range]
  refine Ideal.sum_mem _ fun k _ ↦ ?_
  have hk : π (g.coeff k) = 0 := by
    simpa only [Polynomial.coeff_map, Polynomial.coeff_zero] using
      congr_arg (fun P : (B ⧸ I)[X] ↦ P.coeff k) hg_map
  rcases Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hk) with ⟨c, hc⟩
  rw [Ideal.mem_span_singleton]
  refine ⟨Polynomial.monomial k c, ?_⟩
  rw [hc, ← Polynomial.C_mul_monomial, Polynomial.C_pow, Polynomial.C_eq_natCast]

/-- Every coordinate indeterminate `MvPolynomial.X s` over a commutative ring $R$ satisfies
`PaperLib.AlgebraicGeometry.IsPRegularElem`. -/
theorem isPRegularElem_mvPolynomial_X (p : ℕ) (R : Type*) [CommRing R] {σ : Type*} (s : σ) :
    IsPRegularElem p (MvPolynomial.X s : MvPolynomial σ R) := by
  classical
  let sub := {t : σ // t ≠ s}
  let ev : Option sub ≃ σ := Equiv.optionSubtypeNe s
  let eAlg : (MvPolynomial sub R)[X] ≃ₐ[R] MvPolynomial σ R :=
    (MvPolynomial.optionEquivLeft R sub).symm.trans (MvPolynomial.renameEquiv R ev)
  have heX : eAlg Polynomial.X = MvPolynomial.X s := by
    simp only [eAlg, ev, AlgEquiv.trans_apply, MvPolynomial.optionEquivLeft_symm_X,
      MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X]
    rw [Equiv.optionSubtypeNe_none]
  rw [← heX]
  exact IsPRegularElem.of_ringEquiv eAlg.toRingEquiv (isPRegularElem_of_monic p Polynomial.monic_X)

end PRegularElem

section IndeterminateRegularSequences

/-- Prepending `Polynomial.X` to `bs.map Polynomial.C` preserves regularity of sequences. -/
theorem isRegular_X_cons_map_C {B : Type*} [CommRing B] {bs : List B}
    (hbs : RingTheory.Sequence.IsRegular B bs) :
    RingTheory.Sequence.IsRegular B[X] ((Polynomial.X : B[X]) :: bs.map Polynomial.C) := by
  refine RingTheory.Sequence.IsRegular.cons' Polynomial.monic_X.isRegular.left ?_
  have hker : RingHom.ker (Polynomial.evalRingHom (0 : B)) =
      Ideal.span {(Polynomial.X : B[X])} := by
    ext f
    rw [RingHom.mem_ker, Polynomial.coe_evalRingHom, ← Polynomial.coeff_zero_eq_eval_zero,
      Ideal.mem_span_singleton, Polynomial.X_dvd_iff]
  have hsurj : Function.Surjective (Polynomial.evalRingHom (0 : B)) := fun b ↦
    ⟨Polynomial.C b, by simp only [Polynomial.coe_evalRingHom, Polynomial.eval_C]⟩
  have hsmul : ((Polynomial.X : B[X]) • (⊤ : Ideal B[X])) =
      RingHom.ker (Polynomial.evalRingHom (0 : B)) := by
    rw [← Submodule.ideal_span_singleton_smul, smul_eq_mul, Ideal.mul_top, hker]
  let e : QuotSMulTop (Polynomial.X : B[X]) B[X] ≃+ B :=
    (Submodule.quotEquivOfEq _ _ hsmul).toAddEquiv.trans
      (RingHom.quotientKerEquivOfSurjective hsurj).toAddEquiv
  have he : ∀ P : B[X], e (Submodule.Quotient.mk P) = P.eval 0 := fun _ ↦ rfl
  rw [List.map_map]
  refine (e.isRegular_congr ?_).mpr hbs
  rw [List.forall₂_map_left_iff, List.forall₂_same]
  intro b _ q
  obtain ⟨P, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  have hq : Ideal.Quotient.mk (Ideal.span {(Polynomial.X : B[X])}) (Polynomial.C b) •
      (Submodule.Quotient.mk P : QuotSMulTop (Polynomial.X : B[X]) B[X]) =
      Submodule.Quotient.mk (Polynomial.C b * P) := rfl
  rw [Function.comp_apply, hq, he, he, Polynomial.eval_mul, Polynomial.eval_C, smul_eq_mul]

/-- Over a nontrivial commutative ring $B$, `[Polynomial.X]` is a regular sequence on $B[X]$. -/
theorem isRegular_X_singleton (B : Type*) [CommRing B] [Nontrivial B] :
    RingTheory.Sequence.IsRegular B[X] [(Polynomial.X : B[X])] :=
  isRegular_X_cons_map_C (RingTheory.Sequence.IsRegular.nil _ _)

/-- Over a commutative ring $R$ with $(p : R)$ scalar-regular and $R / (p)$ nontrivial, prepending
$p$ to a duplicate-free list of `MvPolynomial.X` yields a regular sequence on `MvPolynomial σ R`. -/
theorem isRegular_cons_natCast_mvPolynomial_X_of_nodup (p : ℕ) {R : Type*} [CommRing R]
    (htf : IsSMulRegular R (p : R)) [Nontrivial (R ⧸ Ideal.span {(p : R)})]
    {σ : Type*} {xs : List σ} (hxs : xs.Nodup) :
    RingTheory.Sequence.IsRegular (MvPolynomial σ R)
      ((p : MvPolynomial σ R) :: xs.map (MvPolynomial.X (R := R))) := by
  refine RingTheory.Sequence.IsRegular.cons' (isSMulRegular_mvPolynomial_natCast htf) ?_
  have hmap_span : Ideal.map (MvPolynomial.C (σ := σ)) (Ideal.span {(p : R)}) =
      Ideal.span {(p : MvPolynomial σ R)} := by
    rw [Ideal.map_span, Set.image_singleton, MvPolynomial.C_eq_natCast]
  have hsmul : ((p : MvPolynomial σ R) • (⊤ : Ideal (MvPolynomial σ R))) =
      Ideal.map (MvPolynomial.C (σ := σ)) (Ideal.span {(p : R)}) := by
    rw [← Submodule.ideal_span_singleton_smul, smul_eq_mul, Ideal.mul_top, hmap_span]
  let eAlg := MvPolynomial.quotientEquivQuotientMvPolynomial (σ := σ) (Ideal.span {(p : R)})
  let e : QuotSMulTop (p : MvPolynomial σ R) (MvPolynomial σ R) ≃+
      MvPolynomial σ (R ⧸ Ideal.span {(p : R)}) :=
    (Submodule.quotEquivOfEq _ _ hsmul).toAddEquiv.trans eAlg.symm.toRingEquiv.toAddEquiv
  have h1 : ∀ f : MvPolynomial σ R,
      e (Submodule.Quotient.mk f) = eAlg.symm (Ideal.Quotient.mk _ f) := fun _ ↦ rfl
  have he : ∀ f : MvPolynomial σ R,
      e (Submodule.Quotient.mk f) =
        MvPolynomial.map (Ideal.Quotient.mk (Ideal.span {(p : R)})) f :=
    fun f ↦ by
      rw [h1 f, AlgEquiv.symm_apply_eq]
      induction f using MvPolynomial.induction_on with
      | C a => simp [eAlg, MvPolynomial.quotientEquivQuotientMvPolynomial]
      | add g h ihg ihh => rw [map_add, map_add, map_add, ihg, ihh]
      | mul_X g s ihg =>
        rw [map_mul, map_mul, map_mul, ihg]
        simp [eAlg, MvPolynomial.quotientEquivQuotientMvPolynomial]
  rw [List.map_map]
  refine (e.isRegular_congr ?_).mpr
    (MvPolynomial.isRegular_map_X (R := R ⧸ Ideal.span {(p : R)}) xs hxs)
  rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
  intro s _ q
  obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  have hq : Ideal.Quotient.mk (Ideal.span {(p : MvPolynomial σ R)}) (MvPolynomial.X s) •
      (Submodule.Quotient.mk f : QuotSMulTop (p : MvPolynomial σ R) (MvPolynomial σ R)) =
      Submodule.Quotient.mk (MvPolynomial.X s * f) := rfl
  rw [Function.comp_apply, hq, he, he, map_mul, MvPolynomial.map_X, smul_eq_mul]

end IndeterminateRegularSequences

section Witnesses

/-- Positive non-vacuity witness: $X \in \mathbb{Z}[X]$ satisfies `IsPRegularElem`. -/
theorem isPRegularElem_X_int (p : ℕ) : IsPRegularElem p (Polynomial.X : ℤ[X]) :=
  isPRegularElem_of_monic p Polynomial.monic_X

/-- Positive non-vacuity witness: every jet variable $X_{(k, i)}$ over $\mathbb{Z}$ satisfies
`PaperLib.AlgebraicGeometry.IsPRegularElem`. -/
theorem isPRegularElem_X_mvPolynomial_int (p n : ℕ) (ki : Fin (n + 1) × Fin 2) :
    IsPRegularElem p (MvPolynomial.X ki : MvPolynomial (Fin (n + 1) × Fin 2) ℤ) :=
  isPRegularElem_mvPolynomial_X p ℤ ki

/-- Negative non-tautology witness: for prime $p$, $0 \in \mathbb{Z}$ fails `IsPRegularElem`. -/
theorem not_isPRegularElem_zero_int (p : ℕ) [Fact p.Prime] : ¬ IsPRegularElem p (0 : ℤ) := by
  have hp : p.Prime := Fact.out
  intro h
  have h1 : (1 : ℤ) ∈ Ideal.span {(p : ℤ) ^ 1} := h 1 1 (by rw [zero_mul]; exact Ideal.zero_mem _)
  rw [pow_one, Ideal.mem_span_singleton] at h1
  exact hp.ne_one (Nat.dvd_one.mp (Int.natCast_dvd_natCast.mp h1))

/-- Positive regular-sequence witness: $[X_{(0, 0)}, X_{(0, 1)}]$ is regular over $\mathbb{Z}$. -/
theorem isRegular_X_pair_mvPolynomial_int (n : ℕ) :
    RingTheory.Sequence.IsRegular (MvPolynomial (Fin (n + 1) × Fin 2) ℤ)
      ([((0 : Fin (n + 1)), (0 : Fin 2)), ((0 : Fin (n + 1)), (1 : Fin 2))].map
        (MvPolynomial.X (R := ℤ))) :=
  MvPolynomial.isRegular_map_X _ (by simp)

/-- Positive regular-sequence witness: $[p, X_{(0, 0)}, X_{(0, 1)}]$ is regular over $\mathbb{Z}$
for every prime $p$. -/
theorem isRegular_cons_p_X_pair_mvPolynomial_int (p : ℕ) [Fact p.Prime] (n : ℕ) :
    RingTheory.Sequence.IsRegular (MvPolynomial (Fin (n + 1) × Fin 2) ℤ)
      ((p : MvPolynomial (Fin (n + 1) × Fin 2) ℤ) ::
        [((0 : Fin (n + 1)), (0 : Fin 2)), ((0 : Fin (n + 1)), (1 : Fin 2))].map
          (MvPolynomial.X (R := ℤ))) := by
  have hp : p.Prime := Fact.out
  have htf : IsSMulRegular ℤ (p : ℤ) := fun _ _ h ↦
    mul_left_cancel₀ (Nat.cast_ne_zero.mpr hp.ne_zero) h
  have : Nontrivial (ℤ ⧸ Ideal.span {(p : ℤ)}) := by
    refine Ideal.Quotient.nontrivial_iff.mpr fun htop ↦ ?_
    have h1 : (1 : ℤ) ∈ Ideal.span {(p : ℤ)} := htop ▸ Submodule.mem_top
    rw [Ideal.mem_span_singleton] at h1
    exact hp.ne_one (Nat.dvd_one.mp (Int.natCast_dvd_natCast.mp h1))
  exact isRegular_cons_natCast_mvPolynomial_X_of_nodup p htf (by simp)

/-- Over any commutative ring $R$, no repeated pair `[r, r]` forms a regular sequence on $R$. -/
theorem not_isRegular_dup {R : Type*} [CommRing R] (r : R) :
    ¬ RingTheory.Sequence.IsRegular R [r, r] := by
  intro h
  have hcons := (RingTheory.Sequence.isRegular_cons_iff R r [r]).mp h
  have hcons2 := (RingTheory.Sequence.isRegular_cons_iff (QuotSMulTop r R) r []).mp hcons.2
  have h0 : r • (Submodule.Quotient.mk 1 : QuotSMulTop r R) =
      r • (0 : QuotSMulTop r R) := by
    rw [smul_zero, ← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one,
      Submodule.Quotient.mk_eq_zero, ← Submodule.ideal_span_singleton_smul, smul_eq_mul,
      Ideal.mul_top]
    exact Ideal.subset_span rfl
  have h1 := hcons2.1 h0
  rw [Submodule.Quotient.mk_eq_zero, ← Submodule.ideal_span_singleton_smul, smul_eq_mul,
    Ideal.mul_top] at h1
  apply h.top_ne_smul
  rw [eq_comm, Ideal.eq_top_iff_one, smul_eq_mul, Ideal.mul_top, Ideal.ofList_cons]
  exact Ideal.mem_sup_left h1

/-- Negative regular-sequence witness: $[X_{(0, 0)}, X_{(0, 0)}]$ is not regular over $\mathbb{Z}$.
-/
theorem not_isRegular_X_dup_mvPolynomial_int (n : ℕ) :
    ¬ RingTheory.Sequence.IsRegular (MvPolynomial (Fin (n + 1) × Fin 2) ℤ)
      ([((0 : Fin (n + 1)), (0 : Fin 2)), ((0 : Fin (n + 1)), (0 : Fin 2))].map
        (MvPolynomial.X (R := ℤ))) :=
  not_isRegular_dup (MvPolynomial.X (R := ℤ) ((0 : Fin (n + 1)), (0 : Fin 2)))

end Witnesses

end PaperLib.AlgebraicGeometry
