/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.AffineSpace.ProjectionFibers

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Ideal.Height
import Mathlib.RingTheory.UniqueFactorizationDomain.Basic
import TauCeti.RingTheory.Nullstellensatz

/-!
# Quantitative Projection Fiber Bounds and Separating Equations

This module establishes two classical quantitative degree bounds of Heintz in affine algebraic
geometry over an algebraically closed field of characteristic zero. All results are proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Quantitative generic projection fiber bounds**: for any linear map `L : K^n → K^r` and
   variety `X ⊆ K^n` of dimension at most `r`, there exists a nonzero polynomial
   `W ∈ K[Y₁, ..., Y_r]` of degree at most `(n + 1) * affineSetDegree K X` outside whose zero
   locus every fiber `X ∩ {x | L x = y}` is finite of cardinality at most `affineSetDegree K X`
   (and similarly a nonconstant `W` of degree at most `(n + 1) * affineSetDegree K X + 1` when
   `1 ≤ r`).
2. **Heintz's degree bound for separating equations**: for any Zariski-closed set `X ⊆ K^n` and
   point `z₀ ∉ X`, there exists `f ∈ vanishingIdeal K X` with `f(z₀) ≠ 0` and
   `f.totalDegree ≤ affineSetDegree K X`.

## Main results

* `PaperLib.AlgebraicGeometry.AffineSpace.exists_poly_finite_ncard_linear_fiber_le_of_isPrime`:
  generic linear projection fiber bound for prime ideals.
* `PaperLib.AlgebraicGeometry.AffineSpace.exists_poly_finite_ncard_linear_fiber_le`:
  generic linear projection fiber bound for arbitrary subsets of `K^n`.
* `PaperLib.AlgebraicGeometry.AffineSpace.exists_nonconst_poly_finite_ncard_linear_fiber_le`:
  nonconstant auxiliary hypersurface bound when `1 ≤ r`.
* `PaperLib.AlgebraicGeometry.AffineSpace.exists_mem_prime_totalDegree_le_eval_ne_zero`:
  Heintz separating equation for prime ideals.
* `PaperLib.AlgebraicGeometry.AffineSpace.exists_mem_vanishingIdeal_totalDegree_le_eval_ne_zero`:
  Heintz separating equation for arbitrary Zariski-closed sets.

## References

* J. Heintz, *Definability and fast quantifier elimination in algebraically closed fields*
  (1983), Theoretical Computer Science 24(3), 239--277.
* [D. Eisenbud, *Commutative algebra*][Eisenbud1995] (1995), Graduate Texts in Mathematics 150,
  Springer, ISBN 978-0-387-94268-1, doi:10.1007/978-1-4612-5350-1.
* [R. Hartshorne, *Algebraic geometry*][har77] (1977), Graduate Texts in Mathematics 52,
  Springer-Verlag, New York-Heidelberg, ISBN 0-387-90244-9, MR463157.
* [M. F. Atiyah and I. G. Macdonald, *Introduction to commutative algebra*][atiyah-macdonald]
  (1969), Addison-Wesley Publishing Co., MR242802.

## Tags

affine algebraic geometry, geometric degree, linear projection, fiber bound, separating equation
-/

public section

open MvPolynomial Ideal
open scoped nonZeroDivisors

namespace PaperLib.AlgebraicGeometry.AffineSpace

section FiberBounds

variable {K : Type*} [Field K]

/-! ### Auxiliary Polynomial, Linear Pullback, and Dimension Helpers -/

private theorem totalDegree_aeval_le_of_forall_le_one {σ τ : Type*}
    (g : σ → MvPolynomial τ K) (hg : ∀ i, (g i).totalDegree ≤ 1) (f : MvPolynomial σ K) :
    (MvPolynomial.aeval g f).totalDegree ≤ f.totalDegree := by
  classical
  conv_lhs => rw [f.as_sum]
  rw [map_sum]
  refine MvPolynomial.totalDegree_finsetSum_le fun m hm ↦ ?_
  rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add, Finsupp.prod]
  refine (MvPolynomial.totalDegree_finsetProd m.support _).trans ?_
  refine (Finset.sum_le_sum fun i _ ↦ (MvPolynomial.totalDegree_pow _ _).trans ?_).trans
    (MvPolynomial.le_totalDegree hm)
  simpa using Nat.mul_le_mul_left (m i) (hg i)

private theorem totalDegree_coeff_finSuccEquiv_le {r : ℕ} (H : MvPolynomial (Fin (r + 1)) K)
    (k : ℕ) : ((MvPolynomial.finSuccEquiv K r H).coeff k).totalDegree ≤ H.totalDegree := by
  by_cases hk : (MvPolynomial.finSuccEquiv K r H).coeff k = 0
  · simp [hk]
  · have h := MvPolynomial.totalDegree_coeff_finSuccEquiv_add_le H k hk
    omega

private noncomputable def linearPullback {m n : ℕ} (A : Matrix (Fin m) (Fin n) K) :
    MvPolynomial (Fin m) K →ₐ[K] MvPolynomial (Fin n) K :=
  MvPolynomial.aeval fun i : Fin m ↦ ∑ j : Fin n, C (A i j) * X j

private theorem eval_linearPullback {m n : ℕ} (A : Matrix (Fin m) (Fin n) K) (x : Fin n → K)
    (H : MvPolynomial (Fin m) K) :
    eval x (linearPullback A H) = eval (A.mulVec x) H := by
  have hhom : (MvPolynomial.aeval x).comp (linearPullback A) = MvPolynomial.aeval (A.mulVec x) := by
    apply MvPolynomial.algHom_ext; intro i
    simp [linearPullback, Matrix.mulVec, dotProduct, mul_comm]
  simpa [MvPolynomial.aeval_eq_eval] using DFunLike.congr_fun hhom H

private theorem totalDegree_linearPullback_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) K)
    (H : MvPolynomial (Fin m) K) :
    (linearPullback A H).totalDegree ≤ H.totalDegree := by
  refine totalDegree_aeval_le_of_forall_le_one _ (fun i ↦ ?_) H
  exact MvPolynomial.totalDegree_finsetSum_le fun _ _ ↦
    (MvPolynomial.totalDegree_mul _ _).trans (by simp)

private theorem linearPullback_comp {m k n : ℕ} (B : Matrix (Fin k) (Fin n) K)
    (A : Matrix (Fin m) (Fin k) K) :
    (linearPullback B).comp (linearPullback A) = linearPullback (A * B) := by
  apply MvPolynomial.algHom_ext; intro i
  simp only [AlgHom.comp_apply, linearPullback, MvPolynomial.aeval_X, map_sum, map_mul,
    MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, Finset.mul_sum]
  calc ∑ l : Fin k, ∑ j : Fin n, C (A i l) * (C (B l j) * X j)
      = ∑ j : Fin n, ∑ l : Fin k, C (A i l * B l j) * X j := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
          rw [map_mul, mul_assoc]
    _ = ∑ j : Fin n, C ((A * B) i j) * X j :=
        Finset.sum_congr rfl fun _ _ ↦ by rw [← Finset.sum_mul, ← map_sum, Matrix.mul_apply]

private theorem injective_linearPullback_of_gl {r : ℕ}
    (M : Matrix.GeneralLinearGroup (Fin r) K) :
    Function.Injective (linearPullback M.val) := by
  have hcomp : (linearPullback M⁻¹.val).comp (linearPullback M.val) = AlgHom.id K _ := by
    rw [linearPullback_comp]
    apply MvPolynomial.algHom_ext; intro i
    simp [linearPullback, Matrix.one_apply]
  intro a b hab
  have h1 := congrArg (linearPullback M⁻¹.val) hab
  rwa [← AlgHom.comp_apply, ← AlgHom.comp_apply, hcomp] at h1

private theorem exists_eval_ne_zero [Infinite K] {σ : Type*} {f : MvPolynomial σ K}
    (hf : f ≠ 0) : ∃ v : σ → K, eval v f ≠ 0 := by
  by_contra hall
  push Not at hall
  exact hf (MvPolynomial.funext fun v ↦ by rw [hall v, map_zero])

private theorem injective_quotientMk_comp_rename_of_comap_eq_bot {d m : ℕ}
    {R : Ideal (MvPolynomial (Fin m) K)} {ι : Fin d → Fin m}
    (hbot : R.comap (MvPolynomial.rename ι).toRingHom = ⊥) :
    Function.Injective ((Ideal.Quotient.mkₐ K R).comp (MvPolynomial.rename ι)) := by
  rw [RingHom.injective_iff_ker_eq_bot, RingHom.ker_eq_bot_iff_eq_zero]
  intro q hq
  change Ideal.Quotient.mk R (MvPolynomial.rename ι q) = 0 at hq
  rw [Ideal.Quotient.eq_zero_iff_mem] at hq
  change q ∈ R.comap (MvPolynomial.rename ι).toRingHom at hq
  rwa [hbot] at hq

private theorem height_eq_one_of_primeComponentDim_eq {d : ℕ}
    (R : Ideal (MvPolynomial (Fin (d + 1)) K)) [R.IsPrime]
    (hdim : primeComponentDim R = d) : R.height = 1 := by
  have hsum := height_add_primeComponentDim R
  rw [hdim] at hsum
  cases hh : R.height with
  | top =>
    rw [hh, top_add] at hsum
    exact absurd hsum WithTop.top_ne_coe
  | coe h =>
    rw [hh] at hsum
    have heq : h + d = d + 1 := Nat.cast_injective (by simpa [Nat.cast_add] using hsum)
    exact congrArg Nat.cast (by omega : h = 1)

private theorem primeComponentDim_lt_of_ne_bot {m : ℕ}
    (Q : Ideal (MvPolynomial (Fin m) K)) [Q.IsPrime] (hQ0 : Q ≠ ⊥) :
    primeComponentDim Q < m := by
  have hQ_ne0 : Q.height ≠ 0 := by
    rw [ne_eq, Ideal.height_eq_zero_iff_eq_bot]
    exact hQ0
  have hsum := height_add_primeComponentDim Q
  have hge1 : 1 ≤ Q.height := Order.one_le_iff_ne_zero.mpr hQ_ne0
  cases hh : Q.height with
  | top =>
    rw [hh, top_add] at hsum
    exact absurd hsum WithTop.top_ne_coe
  | coe h =>
    rw [hh] at hsum hge1
    have hm1 : 1 ≤ h := by exact_mod_cast hge1
    have heq : h + primeComponentDim Q = m :=
      Nat.cast_injective (by simpa [Nat.cast_add] using hsum)
    omega

private theorem primeComponentDim_eq_of_comap_linear_injective {m d : ℕ}
    (J : Ideal (MvPolynomial (Fin m) K)) [J.IsPrime] (hJ : primeComponentDim J = d)
    (A : Matrix (Fin (d + 1)) (Fin m) K) {ι : Fin d → Fin (d + 1)}
    (hinj : Function.Injective ((Ideal.Quotient.mkₐ K
      (J.comap (linearPullback A).toRingHom)).comp (MvPolynomial.rename ι))) :
    let R := J.comap (linearPullback A).toRingHom
    have : R.IsPrime := Ideal.comap_isPrime (linearPullback A).toRingHom J
    primeComponentDim R = d ∧ R.height = 1 ∧
      ∃ H : MvPolynomial (Fin (d + 1)) K, Irreducible H ∧ R = Ideal.span {H} := by
  classical
  dsimp only
  let R := J.comap (linearPullback A).toRingHom
  have hR : R.IsPrime := Ideal.comap_isPrime (linearPullback A).toRingHom J
  have hdim_ge : d ≤ primeComponentDim R := by
    have htr : Algebra.trdeg K (MvPolynomial (Fin d) K) ≤
        Algebra.trdeg K (MvPolynomial (Fin (d + 1)) K ⧸ R) :=
      trdeg_le_of_injective _ hinj
    have hkr := TauCeti.ringKrullDim_eq_toNat_trdeg K (MvPolynomial (Fin (d + 1)) K ⧸ R)
    have htr_R : Algebra.trdeg K (MvPolynomial (Fin (d + 1)) K ⧸ R) < Cardinal.aleph0 := by
      have : Algebra.FiniteType K (MvPolynomial (Fin (d + 1)) K ⧸ R) :=
        Algebra.FiniteType.of_surjective _ (Ideal.Quotient.mkₐ_surjective K R)
      exact trdeg_lt_aleph0_of_finiteType
    have htr_K : Algebra.trdeg K (MvPolynomial (Fin d) K) = d := by
      have hkr' := TauCeti.ringKrullDim_eq_toNat_trdeg K (MvPolynomial (Fin d) K)
      rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field,
        zero_add, Nat.card_eq_fintype_card, Fintype.card_fin] at hkr'
      have hlt' : Algebra.trdeg K (MvPolynomial (Fin d) K) < Cardinal.aleph0 :=
        trdeg_lt_aleph0_of_finiteType
      have hd_eq : d = (Algebra.trdeg K (MvPolynomial (Fin d) K)).toNat := by
        exact_mod_cast hkr'
      have hcast := (Cardinal.cast_toNat_of_lt_aleph0 hlt').symm
      rwa [← hd_eq] at hcast
    rw [htr_K] at htr
    have hto : d ≤ (Algebra.trdeg K (MvPolynomial (Fin (d + 1)) K ⧸ R)).toNat :=
      calc d = (d : Cardinal).toNat := (Cardinal.toNat_natCast d).symm
        _ ≤ (Algebra.trdeg K (MvPolynomial (Fin (d + 1)) K ⧸ R)).toNat :=
          Cardinal.toNat_le_toNat htr htr_R
    have hdim_eq := primeComponentDim_eq_of_ringKrullDim_eq hkr
    rwa [← hdim_eq] at hto
  have hdim_le : primeComponentDim R ≤ d := by
    have h := primeComponentDim_comap_linear_le J A
    change primeComponentDim R ≤ primeComponentDim J at h
    rwa [hJ] at h
  have hdimR : primeComponentDim R = d := le_antisymm hdim_le hdim_ge
  have hhtR : R.height = 1 := height_eq_one_of_primeComponentDim_eq R hdimR
  obtain ⟨x, hxR, hx0⟩ :=
    Submodule.exists_mem_ne_zero_of_ne_bot (Ideal.ne_bot_of_height_eq_one hhtR)
  have hfac_mem : (UniqueFactorizationMonoid.factors x).prod ∈ R := by
    obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.factors_prod hx0
    rw [← hu] at hxR
    simpa [mul_assoc] using R.mul_mem_right (↑u⁻¹ : MvPolynomial (Fin (d + 1)) K) hxR
  obtain ⟨F, hFM, hFR⟩ := (hR.multiset_prod_mem_iff_exists_mem _).mp hfac_mem
  have hF_irr : Irreducible F := UniqueFactorizationMonoid.irreducible_of_factor F hFM
  have hFP : R = Ideal.span {F} :=
    Ideal.eq_span_singleton_of_height_eq_one hhtR hFR
      (UniqueFactorizationMonoid.irreducible_iff_prime.mp hF_irr)
  exact ⟨hdimR, hhtR, F, hF_irr, hFP⟩

/-! ### Quantitative Generic Projection Fiber Bounds -/

private theorem exists_poly_finite_ncard_linear_fiber_le_of_comap_eq_bot
    [IsAlgClosed K] [CharZero K]
    {n r : ℕ} (P : Ideal (MvPolynomial (Fin n) K)) [hP : P.IsPrime]
    (hdim : primeComponentDim P ≤ r) (L : Matrix (Fin r) (Fin n) K)
    (hQ0 : P.comap (linearPullback L).toRingHom = ⊥) :
    ∃ W : MvPolynomial (Fin r) K, W ≠ 0 ∧
      W.totalDegree ≤ (n + 1) * affineGeometricDegree P (primeComponentDim P) ∧
      ∀ y : Fin r → K, eval y W ≠ 0 →
        (MvPolynomial.zeroLocus K P ∩ {x : Fin n → K | L.mulVec x = y}).Finite ∧
        (MvPolynomial.zeroLocus K P ∩ {x : Fin n → K | L.mulVec x = y}).ncard ≤
          affineGeometricDegree P (primeComponentDim P) := by
  classical
  let Q := P.comap (linearPullback L).toRingHom
  have hQ : Q.IsPrime := Ideal.comap_isPrime (linearPullback L).toRingHom P
  -- Step 1: Since `Q = ⊥`, `P` has dimension `r` and each coordinate yields an irreducible
  -- relation `H j` on `(x j, L x)` of degree at most `affineGeometricDegree P r`.
  have hdimQ : primeComponentDim Q = r := by
    change primeComponentDim (P.comap (linearPullback L).toRingHom) = r
    rw [hQ0]
    refine primeComponentDim_eq_of_ringKrullDim_eq ?_
    rw [ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot _),
      MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field,
      zero_add, Nat.card_eq_fintype_card, Fintype.card_fin]
  have hdimP_eq : primeComponentDim P = r := by
    have hle : primeComponentDim Q ≤ primeComponentDim P := primeComponentDim_comap_linear_le P L
    rw [hdimQ] at hle
    exact le_antisymm hdim hle
  let adjMat : Fin n → Matrix (Fin (r + 1)) (Fin n) K := fun j ↦
    Matrix.of fun i l ↦ Fin.cases (Pi.single j (1 : K)) (fun i₀ ↦ L i₀) i l
  have hcomp : ∀ j : Fin n, ∃ H : MvPolynomial (Fin (r + 1)) K, Irreducible H ∧
      P.comap (linearPullback (adjMat j)).toRingHom = Ideal.span {H} ∧
      H.totalDegree ≤ affineGeometricDegree P r := fun j ↦ by
    let φ := linearPullback (adjMat j)
    let R := P.comap φ.toRingHom
    have hR : R.IsPrime := Ideal.comap_isPrime φ.toRingHom P
    have hR_succ : R.comap (MvPolynomial.rename Fin.succ).toRingHom = ⊥ := by
      rw [← hQ0, Ideal.comap_comap]
      congr 1
      refine RingHom.ext fun p ↦ ?_
      have halg : φ.comp (MvPolynomial.rename Fin.succ) = linearPullback L := by
        apply MvPolynomial.algHom_ext; intro i
        simp [φ, linearPullback, adjMat]
      exact congrArg (fun f : MvPolynomial (Fin r) K →ₐ[K] MvPolynomial (Fin n) K ↦ f p) halg
    have hinj_emb : Function.Injective ((Ideal.Quotient.mkₐ K R).comp
        (MvPolynomial.rename Fin.succ)) :=
      injective_quotientMk_comp_rename_of_comap_eq_bot hR_succ
    obtain ⟨_, _, H, hH_irr, hH_span⟩ :=
      primeComponentDim_eq_of_comap_linear_injective P hdimP_eq (adjMat j) hinj_emb
    exact ⟨H, hH_irr, hH_span,
      totalDegree_le_affineGeometricDegree_of_comap_eq_span P hdimP_eq (adjMat j) hH_irr hH_span⟩
  choose H hH_irr hH_span hH_deg using hcomp
  -- Step 2: Take the product `W` of the leading coefficients of `H j` as polynomials in `T₀`.
  let p : Fin n → Polynomial (MvPolynomial (Fin r) K) :=
    fun j ↦ MvPolynomial.finSuccEquiv K r (H j)
  let c : Fin n → MvPolynomial (Fin r) K := fun j ↦ (p j).leadingCoeff
  have hp_ne : ∀ j : Fin n, p j ≠ 0 := fun j ↦
    (MvPolynomial.finSuccEquiv K r).map_ne_zero_iff.mpr (hH_irr j).ne_zero
  have hc_ne : ∀ j : Fin n, c j ≠ 0 := fun j ↦
    Polynomial.leadingCoeff_ne_zero.mpr (hp_ne j)
  have hc_deg : ∀ j : Fin n, (c j).totalDegree ≤ affineGeometricDegree P r := fun j ↦
    (totalDegree_coeff_finSuccEquiv_le (H j) (p j).natDegree).trans (hH_deg j)
  let W : MvPolynomial (Fin r) K := ∏ j : Fin n, c j
  have hW_ne : W ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ ↦ hc_ne j
  have hW_deg : W.totalDegree ≤ (n + 1) * affineGeometricDegree P (primeComponentDim P) := by
    rw [hdimP_eq]
    refine (MvPolynomial.totalDegree_finsetProd Finset.univ c).trans ?_
    calc ∑ j : Fin n, (c j).totalDegree
        ≤ ∑ _j : Fin n, affineGeometricDegree P r := Finset.sum_le_sum fun j _ ↦ hc_deg j
      _ = n * affineGeometricDegree P r := by simp
      _ ≤ (n + 1) * affineGeometricDegree P r := Nat.mul_le_mul_right _ (Nat.le_succ n)
  -- Step 3: Outside `V(W)`, every fiber coordinate is trapped among roots of a nonzero polynomial.
  refine ⟨W, hW_ne, hW_deg, fun y hy ↦ ?_⟩
  have hcy : ∀ j : Fin n, eval y (c j) ≠ 0 := fun j h0 ↦ hy <| by
    change eval y (∏ l : Fin n, c l) = 0
    rw [map_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ j) h0
  let q : Fin n → Polynomial K := fun j ↦ (p j).map (eval y)
  have hq_ne : ∀ j : Fin n, q j ≠ 0 := fun j h0 ↦ hcy j <| by
    have hc0 := congrArg (fun f : Polynomial K ↦ f.coeff (p j).natDegree) h0
    rw [Polynomial.coeff_map, Polynomial.coeff_zero] at hc0
    exact hc0
  have hsub : MvPolynomial.zeroLocus K P ∩ {x : Fin n → K | L.mulVec x = y} ⊆
      Set.pi Set.univ fun j : Fin n ↦ ((q j).roots.toFinset : Set K) := by
    rintro x ⟨hxP, hxL⟩ j _
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots (hq_ne j), Polynomial.IsRoot]
    change Polynomial.eval (x j) (Polynomial.map (eval y) (p j)) = 0
    have hH_mem : H j ∈ P.comap (linearPullback (adjMat j)).toRingHom := by
      rw [hH_span j]
      exact Ideal.mem_span_singleton_self (H j)
    have h0 : eval x (linearPullback (adjMat j) (H j)) = 0 := by
      simpa [MvPolynomial.aeval_eq_eval] using hxP (linearPullback (adjMat j) (H j)) hH_mem
    have hmul_eq : (adjMat j).mulVec x = Fin.cons (x j) y := by
      ext i
      cases i using Fin.cases with
      | zero => simp [adjMat, Matrix.mulVec, dotProduct, Pi.single_apply]
      | succ k => simpa [adjMat, Matrix.mulVec, dotProduct] using congrFun hxL k
    have hmv : eval (Fin.cons (x j) y) (H j) =
        Polynomial.eval (x j) (Polynomial.map (eval y) (p j)) := by
      simpa [p] using MvPolynomial.eval_eq_eval_mv_eval' y (x j) (H j)
    rw [← hmv, ← hmul_eq, ← eval_linearPullback (adjMat j) x (H j), h0]
  have hfin : (MvPolynomial.zeroLocus K P ∩ {x : Fin n → K | L.mulVec x = y}).Finite :=
    (Set.Finite.pi fun _ ↦ Finset.finite_toSet _).subset hsub
  refine ⟨hfin, ?_⟩
  rw [hdimP_eq]
  exact linearSection_ncard_le_affineGeometricDegree P hP.isRadical
    (hdimP_eq ▸ isPureDimensional_primeComponentDim P) L y hfin

private theorem exists_poly_finite_ncard_linear_fiber_le_of_comap_ne_bot
    [IsAlgClosed K] [CharZero K]
    {n r : ℕ} (P : Ideal (MvPolynomial (Fin n) K)) [hP : P.IsPrime]
    (L : Matrix (Fin r) (Fin n) K)
    (hQ_ne0 : P.comap (linearPullback L).toRingHom ≠ ⊥) :
    ∃ W : MvPolynomial (Fin r) K, W ≠ 0 ∧
      W.totalDegree ≤ (n + 1) * affineGeometricDegree P (primeComponentDim P) ∧
      ∀ y : Fin r → K, eval y W ≠ 0 →
        (MvPolynomial.zeroLocus K P ∩ {x : Fin n → K | L.mulVec x = y}).Finite ∧
        (MvPolynomial.zeroLocus K P ∩ {x : Fin n → K | L.mulVec x = y}).ncard ≤
          affineGeometricDegree P (primeComponentDim P) := by
  classical
  let ι := linearPullback L
  let Q := P.comap ι.toRingHom
  have hQ : Q.IsPrime := Ideal.comap_isPrime ι.toRingHom P
  let s := primeComponentDim Q
  have hs_lt : s < r := primeComponentDim_lt_of_ne_bot Q hQ_ne0
  have hs1 : s + 1 ≤ r := hs_lt
  -- Step 1: Apply Linear Noether Normalization to `Q` to isolate an irreducible `H` in `s + 1`
  -- linear coordinates and pull it back to a nonzero `W ∈ Q` of bounded degree.
  obtain ⟨M_Q, hMQ_inj, _⟩ := exists_gl_linearProj_isIntegral Q
  let L_Q : Matrix (Fin s) (Fin r) K := Matrix.of fun i j ↦ M_Q.val (Fin.castLE hs_lt.le i) j
  let A_Q : Matrix (Fin (s + 1)) (Fin r) K := Matrix.of fun i j ↦ M_Q.val (Fin.castLE hs1 i) j
  let φ_Q := linearPullback A_Q
  let R := Q.comap φ_Q.toRingHom
  have hR : R.IsPrime := Ideal.comap_isPrime φ_Q.toRingHom Q
  have hR_bot : R.comap (MvPolynomial.rename Fin.castSucc).toRingHom = ⊥ := by
    rw [eq_bot_iff]; intro p hp
    change MvPolynomial.rename Fin.castSucc p ∈ R at hp
    have hcomp : ((Ideal.Quotient.mkₐ K Q).comp φ_Q).comp
        (MvPolynomial.rename Fin.castSucc) = linearProj Q L_Q := by
      apply MvPolynomial.algHom_ext; intro i
      simp [φ_Q, linearPullback, L_Q, A_Q, linearProj_X]
    have hp0 : linearProj Q L_Q p = 0 := by
      rw [← hcomp]
      exact (Ideal.Quotient.eq_zero_iff_mem).mpr hp
    exact Ideal.mem_bot.mpr (hMQ_inj (hp0.trans (map_zero _).symm))
  have hinj_emb : Function.Injective ((Ideal.Quotient.mkₐ K R).comp
      (MvPolynomial.rename Fin.castSucc)) :=
    injective_quotientMk_comp_rename_of_comap_eq_bot hR_bot
  obtain ⟨_, _, H, hH_irr, hH_span⟩ :=
    primeComponentDim_eq_of_comap_linear_injective Q rfl A_Q hinj_emb
  have hH_deg : H.totalDegree ≤ affineGeometricDegree P (primeComponentDim P) :=
    (totalDegree_le_affineGeometricDegree_of_comap_eq_span Q rfl A_Q hH_irr hH_span).trans
      (affineGeometricDegree_comap_linear_le P L)
  let W : MvPolynomial (Fin r) K := φ_Q H
  have hW_mem : W ∈ Q := by
    change H ∈ Q.comap φ_Q.toRingHom
    rw [hH_span]
    exact Ideal.mem_span_singleton_self H
  have hW_ne : W ≠ 0 := by
    have hφQ_eq : φ_Q = (linearPullback M_Q.val).comp (MvPolynomial.rename (Fin.castLE hs1)) := by
      apply MvPolynomial.algHom_ext; intro i
      simp [φ_Q, linearPullback, A_Q]
    change φ_Q H ≠ 0
    rw [hφQ_eq, AlgHom.comp_apply]
    intro h0
    exact hH_irr.ne_zero (MvPolynomial.rename_injective _ (Fin.castLE_injective hs1)
      (injective_linearPullback_of_gl M_Q (h0.trans (map_zero _).symm)))
  have hW_deg : W.totalDegree ≤ (n + 1) * affineGeometricDegree P (primeComponentDim P) :=
    (totalDegree_linearPullback_le A_Q H).trans
      (hH_deg.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos n)))
  -- Step 2: Every fiber over `y` with `W(y) ≠ 0` is empty because `ι W ∈ P`.
  refine ⟨W, hW_ne, hW_deg, fun y hy ↦ ?_⟩
  have hemp : MvPolynomial.zeroLocus K P ∩ {x : Fin n → K | L.mulVec x = y} = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro x ⟨hxP, hxL⟩
    have h0 : eval x (ι W) = 0 := by
      simpa [MvPolynomial.aeval_eq_eval] using hxP (ι W) hW_mem
    have hι_eval : eval x (ι W) = eval y W := by
      change eval x (linearPullback L W) = eval y W
      rw [eval_linearPullback, hxL]
    exact hy (hι_eval ▸ h0)
  rw [hemp]
  exact ⟨Set.finite_empty, by simp⟩

/-- For any prime ideal `P ⊆ K[X₁, ..., X_n]` of dimension at most `r` and any linear map
`L : K^n → K^r`, there exists a nonzero polynomial `W ∈ K[Y₁, ..., Y_r]` of degree at most
`(n + 1) * affineGeometricDegree P (primeComponentDim P)` such that every fiber
`V(P) ∩ {x | L x = y}` with `W(y) ≠ 0` is finite of cardinality at most
`affineGeometricDegree P (primeComponentDim P)`. -/
theorem exists_poly_finite_ncard_linear_fiber_le_of_isPrime [IsAlgClosed K] [CharZero K]
    {n r : ℕ} (P : Ideal (MvPolynomial (Fin n) K)) [hP : P.IsPrime]
    (hdim : primeComponentDim P ≤ r) (L : Matrix (Fin r) (Fin n) K) :
    ∃ W : MvPolynomial (Fin r) K, W ≠ 0 ∧
      W.totalDegree ≤ (n + 1) * affineGeometricDegree P (primeComponentDim P) ∧
      ∀ y : Fin r → K, eval y W ≠ 0 →
        (MvPolynomial.zeroLocus K P ∩ {x : Fin n → K | L.mulVec x = y}).Finite ∧
        (MvPolynomial.zeroLocus K P ∩ {x : Fin n → K | L.mulVec x = y}).ncard ≤
          affineGeometricDegree P (primeComponentDim P) := by
  by_cases hQ0 : P.comap (linearPullback L).toRingHom = ⊥
  · exact exists_poly_finite_ncard_linear_fiber_le_of_comap_eq_bot P hdim L hQ0
  · exact exists_poly_finite_ncard_linear_fiber_le_of_comap_ne_bot P L hQ0

/-- For any subset `X ⊆ K^n` of dimension at most `r` and any linear map `L : K^n → K^r`,
there exists a nonzero polynomial `W ∈ K[Y₁, ..., Y_r]` of degree at most
`(n + 1) * affineSetDegree K X` such that every fiber `X ∩ {x | L x = y}` with `W(y) ≠ 0`
is finite of cardinality at most `affineSetDegree K X`. -/
theorem exists_poly_finite_ncard_linear_fiber_le [IsAlgClosed K] [CharZero K]
    {n r : ℕ} (X : Set (Fin n → K)) (hdim : affineSetDim K X ≤ (r : ℕ))
    (L : Matrix (Fin r) (Fin n) K) :
    ∃ W : MvPolynomial (Fin r) K, W ≠ 0 ∧
      W.totalDegree ≤ (n + 1) * affineSetDegree K X ∧
      ∀ y : Fin r → K, eval y W ≠ 0 →
        (X ∩ {x : Fin n → K | L.mulVec x = y}).Finite ∧
        (X ∩ {x : Fin n → K | L.mulVec x = y}).ncard ≤ affineSetDegree K X := by
  classical
  let I := MvPolynomial.vanishingIdeal K X
  let S := I.finite_minimalPrimes_of_isNoetherianRing.toFinset
  have hcomp_dim : ∀ P : S, primeComponentDim P.1 ≤ r := fun P ↦ by
    have hPm := I.finite_minimalPrimes_of_isNoetherianRing.mem_toFinset.mp P.2
    have : P.1.IsPrime := hPm.1.1
    have hle1 : affineSetDim K (MvPolynomial.zeroLocus K P.1) ≤ affineSetDim K X := by
      have hsup : S.sup (fun Q ↦ affineSetDim K (MvPolynomial.zeroLocus K Q)) =
          affineSetDim K X := (affineSetDim_eq_sup_minimalPrimes X).symm
      exact hsup ▸ Finset.le_sup (f := fun Q ↦ affineSetDim K (MvPolynomial.zeroLocus K Q)) P.2
    have hle2 : (primeComponentDim P.1 : WithBot ℕ∞) ≤ (r : ℕ) := by
      rw [← ringKrullDim_quotient_eq_primeComponentDim P.1, ← affineSetDim_zeroLocus P.1]
      exact hle1.trans hdim
    exact_mod_cast WithBot.coe_le_coe.mp hle2
  have hex_P : ∀ P : S, ∃ W : MvPolynomial (Fin r) K, W ≠ 0 ∧
      W.totalDegree ≤ (n + 1) * affineGeometricDegree P.1 (primeComponentDim P.1) ∧
      ∀ y : Fin r → K, eval y W ≠ 0 →
        (MvPolynomial.zeroLocus K P.1 ∩ {x : Fin n → K | L.mulVec x = y}).Finite ∧
        (MvPolynomial.zeroLocus K P.1 ∩ {x : Fin n → K | L.mulVec x = y}).ncard ≤
          affineGeometricDegree P.1 (primeComponentDim P.1) := fun P ↦ by
    have hPm := I.finite_minimalPrimes_of_isNoetherianRing.mem_toFinset.mp P.2
    have : P.1.IsPrime := hPm.1.1
    exact exists_poly_finite_ncard_linear_fiber_le_of_isPrime P.1 (hcomp_dim P) L
  choose WP hWP_ne hWP_deg hWP_fib using hex_P
  let W : MvPolynomial (Fin r) K := ∏ P : S, WP P
  have hW_ne : W ≠ 0 := Finset.prod_ne_zero_iff.mpr fun P _ ↦ hWP_ne P
  have hdeg_sum : affineSetDegree K X =
      ∑ P : S, affineGeometricDegree P.1 (primeComponentDim P.1) := by
    rw [affineSetDegree_def, affineCumulativeDegree_eq_sum_minimalPrimes]
    exact (Finset.sum_coe_sort S _).symm
  have hW_deg : W.totalDegree ≤ (n + 1) * affineSetDegree K X := by
    rw [hdeg_sum, Finset.mul_sum]
    exact (MvPolynomial.totalDegree_finsetProd Finset.univ WP).trans
      (Finset.sum_le_sum fun P _ ↦ hWP_deg P)
  refine ⟨W, hW_ne, hW_deg, fun y hy ↦ ?_⟩
  have hyP : ∀ P : S, eval y (WP P) ≠ 0 := fun P h0 ↦ hy <| by
    change eval y (∏ Q : S, WP Q) = 0
    rw [map_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ P) h0
  have hX_sub : X ∩ {x : Fin n → K | L.mulVec x = y} ⊆
      ⋃ P : S, MvPolynomial.zeroLocus K P.1 ∩ {x : Fin n → K | L.mulVec x = y} := by
    rintro x ⟨hxX, hxL⟩
    have hxcl : x ∈ MvPolynomial.zeroLocus K I := by
      change x ∈ MvPolynomial.zeroLocus K (MvPolynomial.vanishingIdeal K X)
      rw [← MvPolynomial.zariskiClosure_apply (k := K) (K := K)]
      exact (MvPolynomial.zariskiClosure K).le_closure X hxX
    rw [zeroLocus_eq_biUnion_minimalPrimes] at hxcl
    rcases Set.mem_iUnion₂.mp hxcl with ⟨P, hPS, hxP⟩
    exact Set.mem_iUnion.mpr ⟨⟨P, hPS⟩, hxP, hxL⟩
  have hU_fin : (⋃ P : S, MvPolynomial.zeroLocus K P.1 ∩ {x : Fin n → K | L.mulVec x = y}).Finite :=
    Set.finite_iUnion fun P ↦ (hWP_fib P y (hyP P)).1
  refine ⟨hU_fin.subset hX_sub, (Set.ncard_le_ncard hX_sub hU_fin).trans ?_⟩
  have hncard_union : (⋃ P : S, MvPolynomial.zeroLocus K P.1 ∩
        {x : Fin n → K | L.mulVec x = y}).ncard ≤
      ∑ P : S, (MvPolynomial.zeroLocus K P.1 ∩ {x : Fin n → K | L.mulVec x = y}).ncard :=
    Set.ncard_iUnion_le_of_fintype _
  have hle_deg : ∑ P : S, (MvPolynomial.zeroLocus K P.1 ∩ {x : Fin n → K | L.mulVec x = y}).ncard ≤
      affineSetDegree K X := by
    rw [hdeg_sum]
    exact Finset.sum_le_sum fun P _ ↦ (hWP_fib P y (hyP P)).2
  exact hncard_union.trans hle_deg

/-- When `1 ≤ r`, there exists a *nonconstant* polynomial `W ∈ K[Y₁, ..., Y_r]` of degree at
most `(n + 1) * affineSetDegree K X + 1` outside whose zero locus all fibers
`X ∩ {x | L x = y}` are finite of cardinality at most `affineSetDegree K X`. -/
theorem exists_nonconst_poly_finite_ncard_linear_fiber_le [IsAlgClosed K] [CharZero K]
    {n r : ℕ} (hr : 1 ≤ r) (X : Set (Fin n → K)) (hdim : affineSetDim K X ≤ (r : ℕ))
    (L : Matrix (Fin r) (Fin n) K) :
    ∃ W : MvPolynomial (Fin r) K,
      W ∉ Set.range (C : K → MvPolynomial (Fin r) K) ∧
      W.totalDegree ≤ (n + 1) * affineSetDegree K X + 1 ∧
      ∀ y : Fin r → K, eval y W ≠ 0 →
        (X ∩ {x : Fin n → K | L.mulVec x = y}).Finite ∧
        (X ∩ {x : Fin n → K | L.mulVec x = y}).ncard ≤ affineSetDegree K X := by
  obtain ⟨W₀, hW₀_ne, hW₀_deg, hW₀_fib⟩ := exists_poly_finite_ncard_linear_fiber_le X hdim L
  let i₀ : Fin r := ⟨0, hr⟩
  let W : MvPolynomial (Fin r) K := (MvPolynomial.X i₀ : MvPolynomial (Fin r) K) * W₀
  have hW_nconst : W ∉ Set.range (C : K → MvPolynomial (Fin r) K) := by
    rintro ⟨c, hc⟩
    have hdeg_le : 1 ≤ W.totalDegree := by
      have hmul : ((MvPolynomial.X i₀ : MvPolynomial (Fin r) K) * W₀).totalDegree =
          (MvPolynomial.X i₀ : MvPolynomial (Fin r) K).totalDegree + W₀.totalDegree :=
        MvPolynomial.totalDegree_mul_of_isDomain (MvPolynomial.X_ne_zero i₀) hW₀_ne
      change ((MvPolynomial.X i₀ : MvPolynomial (Fin r) K) * W₀).totalDegree ≥ 1
      rw [hmul, MvPolynomial.totalDegree_X]
      omega
    rw [← hc, MvPolynomial.totalDegree_C] at hdeg_le
    omega
  have hW_deg : W.totalDegree ≤ (n + 1) * affineSetDegree K X + 1 := by
    refine (MvPolynomial.totalDegree_mul (MvPolynomial.X i₀) W₀).trans ?_
    rw [MvPolynomial.totalDegree_X]
    omega
  refine ⟨W, hW_nconst, hW_deg, fun y hy ↦ ?_⟩
  rw [map_mul] at hy
  exact hW₀_fib y (right_ne_zero_of_mul hy)

/-! ### Heintz's Separating Equation Degree Bounds -/

private theorem finite_zeroLocus_inter_linear_fiber_of_isIntegral {n r : ℕ}
    (P : Ideal (MvPolynomial (Fin n) K))
    (L : Matrix (Fin r) (Fin n) K) (h_int : (linearProj P L).toRingHom.IsIntegral) :
    (MvPolynomial.zeroLocus K P ∩ {x : Fin n → K | L.mulVec x = 0}).Finite := by
  classical
  let φ := linearProj P L
  let S₀ : Set (Fin n → K) := MvPolynomial.zeroLocus K P ∩ {x : Fin n → K | L.mulVec x = 0}
  have hfin_coord : ∀ j : Fin n, ∃ qj : Polynomial K, qj ≠ 0 ∧
      ∀ x ∈ S₀, qj.eval (x j) = 0 := fun j ↦ by
    obtain ⟨pj, hpj_monic, hpj_eval⟩ := h_int (Ideal.Quotient.mk P (X j))
    let qj : Polynomial K := pj.map (eval (0 : Fin r → K))
    have hqj_monic : qj.Monic := hpj_monic.map _
    refine ⟨qj, hqj_monic.ne_zero, fun x ⟨hxP, hxL⟩ ↦ ?_⟩
    have hcomp_ev : (evalQuot hxP).toRingHom.comp φ.toRingHom = eval (0 : Fin r → K) := by
      apply MvPolynomial.ringHom_ext (fun a ↦ ?_) (fun i ↦ ?_)
      · change evalQuot hxP (φ (C a)) = eval 0 (C a)
        rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, AlgHom.commutes]
        simp [MvPolynomial.algebraMap_eq]
      · change evalQuot hxP (linearProj P L (X i)) = eval (0 : Fin r → K) (X i)
        rw [linearProj_X, evalQuot_mk, eval_X, map_sum]
        have hLi : ∑ l : Fin n, L i l * x l = 0 := by
          simpa [Matrix.mulVec, dotProduct] using congrFun hxL i
        simpa [mul_comm] using hLi
    have hroot : (evalQuot hxP).toRingHom
        (Polynomial.eval₂ φ.toRingHom (Ideal.Quotient.mk P (X j)) pj) =
        (evalQuot hxP).toRingHom 0 := congrArg (evalQuot hxP) hpj_eval
    rw [Polynomial.hom_eval₂ (f := φ.toRingHom) (g := (evalQuot hxP).toRingHom) pj,
      hcomp_ev, map_zero] at hroot
    have hev_eq : (evalQuot hxP).toRingHom (Ideal.Quotient.mk P (X j)) = x j := by
      change evalQuot hxP (Ideal.Quotient.mk P (X j)) = x j
      rw [evalQuot_mk, eval_X]
    rw [hev_eq] at hroot
    simpa [qj, Polynomial.eval_map, Polynomial.eval₂_at_apply] using hroot
  choose qj hqj_ne hqj_ev using hfin_coord
  have hsub : S₀ ⊆ Set.pi Set.univ fun j : Fin n ↦ ((qj j).roots.toFinset : Set K) := by
    rintro x hxS j _
    exact Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr
      ((Polynomial.mem_roots (hqj_ne j)).mpr (hqj_ev j x hxS)))
  exact (Set.Finite.pi fun _ ↦ Finset.finite_toSet _).subset hsub

private theorem exists_dotProduct_ne_zero_of_finite [Infinite K] {n : ℕ} (hn : 1 ≤ n)
    {S₀ : Set (Fin n → K)} (hS₀_fin : S₀.Finite) (h0 : (0 : Fin n → K) ∉ S₀) :
    ∃ v : Fin n → K, ∀ x ∈ S₀, (∑ j : Fin n, v j * x j) ≠ 0 := by
  classical
  by_cases hne : S₀.Nonempty
  · let g : MvPolynomial (Fin n) K :=
      ∏ x ∈ hS₀_fin.toFinset, ∑ j : Fin n, C (x j) * X j
    have hg_ne : g ≠ 0 := Finset.prod_ne_zero_iff.mpr fun x hx ↦ by
      have hxS : x ∈ S₀ := hS₀_fin.mem_toFinset.mp hx
      have hx_ne : x ≠ 0 := fun h0' ↦ h0 (h0' ▸ hxS)
      obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin n, x j₀ ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hx_ne (funext hall)
      intro hsum0
      have hc := congrArg (fun p : MvPolynomial (Fin n) K ↦ p.coeff (Finsupp.single j₀ 1)) hsum0
      have hc_val : (∑ j : Fin n, C (x j) * X j).coeff (Finsupp.single j₀ 1) = x j₀ := by
        rw [MvPolynomial.coeff_sum, Finset.sum_eq_single j₀]
        · simp
        · intro j _ hj
          rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
          rw [ite_eq_right_iff.mpr fun h ↦
            absurd ((Finsupp.single_left_inj (by decide : 1 ≠ 0)).mp h) hj]
          simp
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hc_val] at hc
      exact hj₀ (by simpa using hc)
    obtain ⟨v, hv⟩ := exists_eval_ne_zero hg_ne
    refine ⟨v, fun x hxS hsum0 ↦ hv ?_⟩
    change eval v (∏ y ∈ hS₀_fin.toFinset, ∑ j : Fin n, C (y j) * X j) = 0
    rw [map_prod]
    refine Finset.prod_eq_zero (hS₀_fin.mem_toFinset.mpr hxS) ?_
    simpa [mul_comm] using hsum0
  · exact ⟨Pi.single ⟨0, hn⟩ 1, fun x hxS ↦ absurd ⟨x, hxS⟩ hne⟩

private theorem exists_mem_prime_totalDegree_le_eval_ne_zero_at_zero [IsAlgClosed K] [CharZero K]
    {n : ℕ} (P : Ideal (MvPolynomial (Fin n) K)) [hP : P.IsPrime]
    (h0 : (0 : Fin n → K) ∉ MvPolynomial.zeroLocus K P) :
    ∃ f ∈ P,
      f.totalDegree ≤ affineGeometricDegree P (primeComponentDim P) ∧
      eval (0 : Fin n → K) f ≠ 0 := by
  classical
  have hP_ne_bot : P ≠ ⊥ := fun hbot ↦ h0 (by simp [hbot])
  let r := primeComponentDim P
  have hr_lt : r < n := primeComponentDim_lt_of_ne_bot P hP_ne_bot
  have hn_pos : 1 ≤ n := by omega
  -- Step 1: Apply Linear Noether Normalization to `P`, making the zero-fiber `S₀` finite,
  -- and choose a linear form `v` avoiding `S₀`.
  obtain ⟨M_P, hMP_inj, hMP_int⟩ := exists_gl_linearProj_isIntegral P
  let L : Matrix (Fin r) (Fin n) K := Matrix.of fun i j ↦ M_P.val (Fin.castLE hr_lt.le i) j
  let S₀ : Set (Fin n → K) := MvPolynomial.zeroLocus K P ∩ {x : Fin n → K | L.mulVec x = 0}
  have hS₀_fin : S₀.Finite := finite_zeroLocus_inter_linear_fiber_of_isIntegral P L hMP_int
  obtain ⟨v, hv_ne⟩ := exists_dotProduct_ne_zero_of_finite hn_pos hS₀_fin fun hx ↦ h0 hx.1
  -- Step 2: Pull back `P` along `A = (v, L)` to obtain an irreducible hypersurface `H`
  -- of bounded degree and lift `f := φ H ∈ P`.
  let A : Matrix (Fin (r + 1)) (Fin n) K :=
    Matrix.of fun i j ↦ Fin.cases v (fun i₀ ↦ L i₀) i j
  let φ := linearPullback A
  let R := P.comap φ.toRingHom
  have hR : R.IsPrime := Ideal.comap_isPrime φ.toRingHom P
  have hR_bot : R.comap (MvPolynomial.rename Fin.succ).toRingHom = ⊥ := by
    rw [eq_bot_iff]
    intro q hq
    have hcomp : φ.comp (MvPolynomial.rename Fin.succ) = linearPullback L := by
      apply MvPolynomial.algHom_ext; intro i
      simp [φ, linearPullback, A]
    have hq' : linearPullback L q ∈ P := by
      have hmem : φ (MvPolynomial.rename Fin.succ q) ∈ P := hq
      rwa [← AlgHom.comp_apply, hcomp] at hmem
    have hlin : (Ideal.Quotient.mkₐ K P).comp (linearPullback L) = linearProj P L := by
      apply MvPolynomial.algHom_ext; intro i
      simp [linearPullback, linearProj_X]
    have hqP : linearProj P L q = 0 := by
      rw [← hlin, AlgHom.comp_apply]
      exact (Ideal.Quotient.eq_zero_iff_mem).mpr hq'
    exact Ideal.mem_bot.mpr (hMP_inj (hqP.trans (map_zero _).symm))
  have hinj_emb : Function.Injective ((Ideal.Quotient.mkₐ K R).comp
      (MvPolynomial.rename Fin.succ)) :=
    injective_quotientMk_comp_rename_of_comap_eq_bot hR_bot
  obtain ⟨_, _, H, hH_irr, hH_span⟩ :=
    primeComponentDim_eq_of_comap_linear_injective P rfl A hinj_emb
  have hH_deg : H.totalDegree ≤ affineGeometricDegree P r :=
    totalDegree_le_affineGeometricDegree_of_comap_eq_span P rfl A hH_irr hH_span
  let f : MvPolynomial (Fin n) K := φ H
  have hf_mem : f ∈ P := by
    change H ∈ P.comap φ.toRingHom
    rw [hH_span]
    exact Ideal.mem_span_singleton_self H
  have hf_deg : f.totalDegree ≤ affineGeometricDegree P r :=
    (totalDegree_linearPullback_le A H).trans hH_deg
  -- Step 3: If `f(0) = 0`, Going-Up + Nullstellensatz would produce `x ∈ S₀` with `v · x = 0`.
  have hf_eval0 : eval (0 : Fin n → K) f ≠ 0 := by
    intro hf0
    have hH0 : eval (0 : Fin (r + 1) → K) H = 0 := by
      rw [← Matrix.mulVec_zero A, ← eval_linearPullback]
      exact hf0
    let m₀ : Ideal (MvPolynomial (Fin (r + 1)) K) := pointVanishingIdeal (0 : Fin (r + 1) → K)
    have hR_le_m₀ : R ≤ m₀ := by
      change P.comap φ.toRingHom ≤ m₀
      rw [hH_span, Ideal.span_singleton_le_iff_mem, mem_pointVanishingIdeal_iff]
      exact hH0
    let A_R := MvPolynomial (Fin (r + 1)) K ⧸ R
    let A_P := MvPolynomial (Fin n) K ⧸ P
    let ψ : A_R →ₐ[K] A_P := Ideal.quotientMapₐ P φ le_rfl
    have hψ_inj : Function.Injective ψ :=
      Ideal.quotientMap_injective' (I := P) (f := φ.toRingHom) (H := le_rfl) le_rfl
    have hψ_int : ψ.toRingHom.IsIntegral := by
      have hcomp : ψ.toRingHom.comp
          ((Ideal.Quotient.mk R).comp (MvPolynomial.rename Fin.succ).toRingHom) =
          (linearProj P L).toRingHom := by
        apply MvPolynomial.ringHom_ext (fun a ↦ ?_) (fun i ↦ ?_)
        · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
          rw [MvPolynomial.rename_C]
          have hCA : Ideal.Quotient.mk R (C a) = algebraMap K A_R a := by
            rw [← MvPolynomial.algebraMap_eq, Ideal.Quotient.mk_algebraMap]
          have hCK : (C a : MvPolynomial (Fin r) K) = algebraMap K (MvPolynomial (Fin r) K) a :=
            rfl
          rw [hCA, AlgHom.commutes, hCK, AlgHom.commutes]
        · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
            MvPolynomial.rename_X, linearProj_X]
          change Ideal.Quotient.mk P (φ (X i.succ)) = Ideal.Quotient.mk P _
          simp only [φ, linearPullback, A, MvPolynomial.aeval_X, Matrix.of_apply, Fin.cases_succ]
      exact RingHom.IsIntegral.tower_top
        ((Ideal.Quotient.mk R).comp (MvPolynomial.rename Fin.succ).toRingHom)
        ψ.toRingHom (hcomp.symm ▸ hMP_int)
    algebraize [ψ.toRingHom]
    have : Algebra.IsIntegral A_R A_P := ⟨hψ_int⟩
    let m₀' : Ideal A_R := m₀.map (Ideal.Quotient.mk R)
    have hm₀'_prime : m₀'.IsPrime :=
      Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
        (by rw [Ideal.mk_ker]; exact hR_le_m₀)
    have hker_le : RingHom.ker (algebraMap A_R A_P) ≤ m₀' := by
      have hker0 : RingHom.ker (algebraMap A_R A_P) = ⊥ :=
        (RingHom.injective_iff_ker_eq_bot _).mp hψ_inj
      rw [hker0]
      exact bot_le
    obtain ⟨Q', hQ'_prime, hQ'_under⟩ :=
      Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain m₀' hker_le
    let Q : Ideal (MvPolynomial (Fin n) K) := Q'.comap (Ideal.Quotient.mk P)
    have hQ_prime : Q.IsPrime := Ideal.comap_isPrime _ Q'
    have hP_le_Q : P ≤ Q := fun p hp ↦ by
      change Ideal.Quotient.mk P p ∈ Q'
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hp]
      exact Q'.zero_mem
    have hQ_comap : Q.comap φ.toRingHom = m₀ := by
      ext q
      have hq1 : q ∈ Q.comap φ.toRingHom ↔ Ideal.Quotient.mk R q ∈ Q'.under A_R := by
        change Ideal.Quotient.mk P (φ q) ∈ Q' ↔ ψ (Ideal.Quotient.mk R q) ∈ Q'
        rfl
      rw [hq1, hQ'_under]
      change Ideal.Quotient.mk R q ∈ m₀.map (Ideal.Quotient.mk R) ↔ q ∈ m₀
      rw [Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective]
      constructor
      · rintro ⟨w, hw, hweq⟩
        have hsub : q - w ∈ R := by
          rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, hweq, sub_self]
        simpa using m₀.add_mem (hR_le_m₀ hsub) hw
      · intro hq; exact ⟨q, hq, rfl⟩
    have hQ_nonempty : (MvPolynomial.zeroLocus K Q).Nonempty := by
      rw [Set.nonempty_iff_ne_empty, ne_eq, MvPolynomial.zeroLocus_eq_empty_iff]
      exact hQ_prime.ne_top
    obtain ⟨x, hxQ⟩ := hQ_nonempty
    have hxP : x ∈ MvPolynomial.zeroLocus K P := MvPolynomial.zeroLocus_anti_mono hP_le_Q hxQ
    have hx_m₀ : ∀ q ∈ m₀, eval x (φ q) = 0 := fun q hq ↦ by
      have hqQ : φ q ∈ Q := by
        change q ∈ Q.comap φ.toRingHom
        rw [hQ_comap]
        exact hq
      simpa [MvPolynomial.aeval_eq_eval] using hxQ (φ q) hqQ
    have hxL : L.mulVec x = 0 := by
      ext i
      have hmem : X i.succ ∈ m₀ := by simp [m₀, mem_pointVanishingIdeal_iff]
      have h0' := hx_m₀ (X i.succ) hmem
      change eval x (linearPullback A (X i.succ)) = 0 at h0'
      rw [eval_linearPullback, eval_X] at h0'
      simpa [Matrix.mulVec, dotProduct, A, mul_comm] using h0'
    have hxv : (∑ j : Fin n, v j * x j) = 0 := by
      have hmem : X 0 ∈ m₀ := by simp [m₀, mem_pointVanishingIdeal_iff]
      have h0' := hx_m₀ (X 0) hmem
      change eval x (linearPullback A (X 0)) = 0 at h0'
      rw [eval_linearPullback, eval_X] at h0'
      simpa [Matrix.mulVec, dotProduct, A] using h0'
    exact hv_ne x ⟨hxP, hxL⟩ hxv
  exact ⟨f, hf_mem, hf_deg, hf_eval0⟩

/-- **Heintz Separating Equation for Primes**: for any prime `P ⊆ K[X₁, ..., X_n]` and point
`z₀ ∉ V(P)`, there exists `f ∈ P` with
`f.totalDegree ≤ affineGeometricDegree P (primeComponentDim P)` and `f(z₀) ≠ 0`. -/
theorem exists_mem_prime_totalDegree_le_eval_ne_zero [IsAlgClosed K] [CharZero K]
    {n : ℕ} (P : Ideal (MvPolynomial (Fin n) K)) [hP : P.IsPrime]
    {z₀ : Fin n → K} (hz₀ : z₀ ∉ MvPolynomial.zeroLocus K P) :
    ∃ f ∈ P,
      f.totalDegree ≤ affineGeometricDegree P (primeComponentDim P) ∧
      eval z₀ f ≠ 0 := by
  let J := P.map (transCoordEquiv z₀).toRingHom
  have hJ : J.IsPrime := Ideal.map_isPrime_of_equiv (transCoordEquiv z₀).toRingEquiv
  have h0J : (0 : Fin n → K) ∉ MvPolynomial.zeroLocus K J := by
    rw [zeroLocus_map_transCoordEquiv]
    simpa using hz₀
  obtain ⟨g, hgJ, hg_deg, hg0⟩ := exists_mem_prime_totalDegree_le_eval_ne_zero_at_zero J h0J
  have hdimJ : primeComponentDim J = primeComponentDim P := by
    refine primeComponentDim_eq_of_ringKrullDim_eq ?_
    rw [ringKrullDim_eq_of_ringEquiv
      (Ideal.quotientEquiv P J (transCoordEquiv z₀).toRingEquiv rfl).symm]
    exact ringKrullDim_quotient_eq_primeComponentDim P
  have hdegJ : affineGeometricDegree J (primeComponentDim J) =
      affineGeometricDegree P (primeComponentDim P) := by
    rw [hdimJ]
    exact affineGeometricDegree_map_transCoordEquiv P hP.isRadical
      (isPureDimensional_primeComponentDim P) z₀
  refine ⟨transCoordEquiv (-z₀) g, ?_, ?_, ?_⟩
  · obtain ⟨f, hfP, hfg⟩ :=
      (Ideal.mem_map_iff_of_surjective _ (transCoordEquiv z₀).surjective).mp hgJ
    have hsym : transCoordEquiv (-z₀) g = f := by
      rw [← transCoordEquiv_symm, ← hfg, AlgEquiv.symm_apply_apply]
    rwa [hsym]
  · rw [totalDegree_transCoordEquiv, ← hdegJ]
    exact hg_deg
  · simpa using hg0

/-- **Heintz Separating Equation for Zariski-Closed Sets**: for any Zariski-closed `X ⊆ K^n` and
point `z₀ ∉ X`, there exists `f ∈ vanishingIdeal K X` with `f.totalDegree ≤ affineSetDegree K X`
and `f(z₀) ≠ 0`. -/
theorem exists_mem_vanishingIdeal_totalDegree_le_eval_ne_zero [IsAlgClosed K] [CharZero K]
    {n : ℕ} {X : Set (Fin n → K)} (hX_closed : (MvPolynomial.zariskiClosure K).IsClosed X)
    {z₀ : Fin n → K} (hz₀ : z₀ ∉ X) :
    ∃ f ∈ MvPolynomial.vanishingIdeal K X,
      f.totalDegree ≤ affineSetDegree K X ∧ eval z₀ f ≠ 0 := by
  classical
  let I := MvPolynomial.vanishingIdeal K X
  let S := I.finite_minimalPrimes_of_isNoetherianRing.toFinset
  have hX_union : X = ⋃ P ∈ S, MvPolynomial.zeroLocus K P :=
    eq_biUnion_zeroLocus_minimalPrimes_of_isClosed hX_closed
  have hex_P : ∀ P : S, ∃ f : MvPolynomial (Fin n) K, f ∈ P.1 ∧
      f.totalDegree ≤ affineGeometricDegree P.1 (primeComponentDim P.1) ∧ eval z₀ f ≠ 0 :=
    fun P ↦ by
      have hPm := I.finite_minimalPrimes_of_isNoetherianRing.mem_toFinset.mp P.2
      have : P.1.IsPrime := hPm.1.1
      have hzP : z₀ ∉ MvPolynomial.zeroLocus K P.1 := fun hz ↦ hz₀ <| by
        rw [hX_union]
        exact Set.mem_iUnion₂.mpr ⟨P.1, P.2, hz⟩
      exact exists_mem_prime_totalDegree_le_eval_ne_zero P.1 hzP
  choose fP hfP_mem hfP_deg hfP_ev using hex_P
  let f : MvPolynomial (Fin n) K := ∏ P : S, fP P
  have hf_mem : f ∈ MvPolynomial.vanishingIdeal K X := by
    rw [MvPolynomial.mem_vanishingIdeal_iff]
    intro x hx
    rw [hX_union] at hx
    rcases Set.mem_iUnion₂.mp hx with ⟨P, hPS, hxP⟩
    have hx0 : eval x (fP ⟨P, hPS⟩) = 0 := by
      simpa [MvPolynomial.aeval_eq_eval] using hxP (fP ⟨P, hPS⟩) (hfP_mem ⟨P, hPS⟩)
    change eval x (∏ Q : S, fP Q) = 0
    rw [map_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ (⟨P, hPS⟩ : S)) hx0
  have hdeg_sum : affineSetDegree K X =
      ∑ P : S, affineGeometricDegree P.1 (primeComponentDim P.1) := by
    rw [affineSetDegree_def, affineCumulativeDegree_eq_sum_minimalPrimes]
    exact (Finset.sum_coe_sort S _).symm
  have hf_deg : f.totalDegree ≤ affineSetDegree K X := by
    rw [hdeg_sum]
    exact (MvPolynomial.totalDegree_finsetProd Finset.univ fP).trans
      (Finset.sum_le_sum fun P _ ↦ hfP_deg P)
  have hf_ev : eval z₀ f ≠ 0 := by
    change eval z₀ (∏ P : S, fP P) ≠ 0
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun P _ ↦ hfP_ev P
  exact ⟨f, hf_mem, hf_deg, hf_ev⟩

end FiberBounds

end PaperLib.AlgebraicGeometry.AffineSpace
