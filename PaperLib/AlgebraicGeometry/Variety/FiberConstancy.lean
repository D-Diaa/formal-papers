/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.Variety.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.FieldTheory.PurelyInseparable.PerfectClosure
public import Mathlib.LinearAlgebra.SymmetricAlgebra.Basic

import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis
import TauCeti.AlgebraicGeometry.AffineScheme

/-!
# Fiber Constancy and Purely Inseparable Rational Descent

For a dominant morphism $\varphi : X \to Y$ of affine varieties over an algebraically closed field
$K$ of exponential characteristic $p$ (Borel, *Linear Algebraic Groups*, §AG.18.2; Humphreys,
*Linear Algebraic Groups*, §4.6), a regular function $h \in \Gamma(X, \mathcal{O}_X)$ that is
constant along every $K$-rational point fiber of $\varphi$ descends up to a $p^\alpha$-th power to a
rational function pulled back from $Y$: its germ in $K(X)$ lies in the relative perfect closure of
$\varphi^*(K(Y))$ inside $K(X)$, and therefore lies in $\varphi^*(K(Y))$ itself when
$\mathrm{char}(K) = 0$. All results are proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

This module develops the theorem in five layers:

1. **Field-theoretic nilpotent tensor-difference criterion**: over any field extension $E / F$ and
   $x \in E$, $x \in \mathrm{perfectClosure}(F, E)$ if and only if
   $x \otimes 1 - 1 \otimes x \in E \otimes_F E$ is nilpotent (and $x \in F$ when
   $\mathrm{char}(F) = 0$).
2. **Affine algebra-homomorphism level**: `AlgHom.IsFiberConstant`, its algebraic stability API
   (including equivalence of $h$ and $h^{p^n}$ in exponential characteristic $p$), the
   Nullstellensatz equivalence `f.IsFiberConstant h ↔ IsNilpotent (h ⊗ₜ[B] 1 - 1 ⊗ₜ[B] h)` in
   $A \otimes_B A$, and Borel's rational descent `f b₂ * h ^ (p ^ α) = f b₁` ($b_2 \ne 0$) for
   injective homomorphisms of integral domains with $A$ finitely generated over $K$.
3. **Multivariate polynomial and dual symmetric-algebra specializations**: rational presentations
   `MvPolynomial.aeval φ P₂ * h ^ (p ^ α) = MvPolynomial.aeval φ P₁` ($P_2(\varphi) \ne 0$) for
   arbitrary target index types $\tau$ on `MvPolynomial σ K` (`[Finite σ]`) and on
   `SymmetricAlgebra K (Module.Dual K V)` (`[Module.Finite K V]`).
4. **Scheme-theoretic `IsAffineVarietyOver` level**: generic-germ descent into
   `perfectClosure (φ.functionFieldAlgHom K).fieldRange X.functionField` (and into
   `Set.range (φ.functionFieldAlgHom K)` in characteristic zero) along dominant $K$-morphisms of
   affine varieties.
5. **Non-vacuity and sharpness witnesses**: positive and negative coordinate projection witnesses
   over `AlgebraicClosure ℚ`, necessity of the $p^\alpha$ Frobenius exponent via $X \mapsto X^2$
   over `AlgebraicClosure (ZMod 2)`, and necessity of `[IsAlgClosed K]` via $X \mapsto X^3$ over
   `ℚ`.

## Main definitions

* `AlgHom.IsFiberConstant`: predicate that an element `h : A` takes equal values at every pair of
  `K`-algebra homomorphisms `x, y : A →ₐ[K] K` lying in the same fiber (`x.comp f = y.comp f`) of
  a `K`-algebra homomorphism `f : B →ₐ[K] A`.

## Main results

* `IntermediateField.mem_perfectClosure_iff_isNilpotent_tmul_sub`,
  `IntermediateField.mem_perfectClosure_iff_exists_pos_tmul_sub_pow_eq_zero`,
  `IntermediateField.perfectClosure_eq_bot_of_charZero`,
  `IntermediateField.mem_perfectClosure_iff_mem_range_algebraMap`,
  `IntermediateField.mem_range_algebraMap_iff_isNilpotent_tmul_sub`,
  `IntermediateField.mem_range_algebraMap_iff_exists_pos_tmul_sub_pow_eq_zero`: nilpotent
  tensor-difference characterization of the relative perfect closure (and field membership in
  characteristic zero).
* `Algebra.FiniteType.tensorProductOver`, `AlgHom.isFiberConstant_def`,
  `AlgHom.isFiberConstant_iff`, `AlgHom.isFiberConstant_zero`, `AlgHom.isFiberConstant_one`,
  `AlgHom.isFiberConstant_algebraMap`, `AlgHom.isFiberConstant_apply`,
  `AlgHom.IsFiberConstant.add`, `AlgHom.IsFiberConstant.mul`, `AlgHom.IsFiberConstant.pow`,
  `AlgHom.IsFiberConstant.smul`, `AlgHom.IsFiberConstant.neg`, `AlgHom.isFiberConstant_neg_iff`,
  `AlgHom.IsFiberConstant.sub`, `AlgHom.isFiberConstant_pow_expChar_pow_iff`: algebraic stability
  and Frobenius invariance of pointwise fiber constancy.
* `AlgHom.isFiberConstant_toAlgHom_iff_isNilpotent_tmul_sub`,
  `AlgHom.isFiberConstant_iff_isNilpotent_tmul_sub`,
  `AlgHom.mem_perfectClosure_fractionRing_of_isFiberConstant`,
  `AlgHom.mem_range_fractionRing_of_isFiberConstant`,
  `AlgHom.exists_mul_pow_expChar_pow_eq_of_isFiberConstant`,
  `AlgHom.exists_mul_eq_of_isFiberConstant`: Nullstellensatz tensor-difference equivalence and
  domain-level purely inseparable / characteristic-zero rational descent.
* `MvPolynomial.exists_aeval_mul_pow_expChar_pow_eq_of_eval_eq_on_fibers`,
  `MvPolynomial.exists_aeval_mul_eq_of_eval_eq_on_fibers`,
  `SymmetricAlgebra.exists_aeval_mul_pow_expChar_pow_eq_of_lift_dualEval_eq`,
  `SymmetricAlgebra.exists_aeval_mul_eq_of_lift_dualEval_eq`: polynomial-map and dual
  symmetric-algebra specializations.
* `AlgebraicGeometry.Scheme.germToFunctionField_mem_perfectClosure_of_appTop_eq`,
  `AlgebraicGeometry.Scheme.germToFunctionField_mem_range_of_appTop_eq`: dominant morphism
  descent on `IsAffineVarietyOver`.
* `AlgHom.isFiberConstant_X_zero_algClosure_rat`, `AlgHom.exists_mul_eq_X_zero_algClosure_rat`,
  `AlgHom.not_isFiberConstant_X_one_algClosure_rat`,
  `AlgHom.inseparable_frobenius_sharpness_algClosure_zmod_two`,
  `AlgHom.nonAlgClosed_cube_sharpness_rat`: positive and sharpness witnesses.

## References

* A. Borel, *Linear Algebraic Groups*, 2nd ed., Graduate Texts in Mathematics **126**,
  Springer, 1991 (§AG.18.2), `doi:10.1007/978-1-4612-0941-6`.
* J. E. Humphreys, *Linear Algebraic Groups*, Graduate Texts in Mathematics **21**,
  Springer, 1975 (§4.6), `doi:10.1007/978-1-4684-9443-3`.
* T. A. Springer, *Linear Algebraic Groups*, 2nd ed., Birkhäuser, 1998,
  `doi:10.1007/978-0-8176-4840-4`.
* R. Hartshorne, *Algebraic Geometry*, Graduate Texts in Mathematics **52**,
  Springer, 1977, `doi:10.1007/978-1-4757-3849-0`.

## Tags

algebraic geometry, affine variety, fiber constancy, purely inseparable descent, perfect closure,
Nullstellensatz
-/

public section

open scoped TensorProduct Polynomial
open IntermediateField

/-! ### 1. Nilpotent tensor-difference criterion for the relative perfect closure -/

namespace IntermediateField

section PerfectClosureTensor

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

private lemma linearIndependent_pow_of_not_isIntegral {x : E} (hx : ¬ IsIntegral F x) (N : ℕ) :
    LinearIndependent F (fun i : Fin (N + 1) ↦ x ^ (i : ℕ)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  let Q : F[X] := ∑ i : Fin (N + 1), Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)
  have haeval : Polynomial.aeval x Q = 0 := by
    simpa [Q, map_sum, Polynomial.aeval_C, Algebra.smul_def] using hc
  have hQ0 : Q = 0 := by
    by_contra hQ
    exact hx (IsAlgebraic.isIntegral ⟨Q, hQ, haeval⟩)
  intro i
  have hcoeff := congrArg (Polynomial.lcoeff F (i : ℕ)) hQ0
  simp only [Q, map_sum, Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    mul_boole, ← Fin.ext_iff, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    Polynomial.coeff_zero] at hcoeff
  exact hcoeff

private lemma isIntegral_of_tmul_sub_pow_eq_zero {x : E} {N : ℕ}
    (hpow : (x ⊗ₜ[F] (1 : E) - (1 : E) ⊗ₜ[F] x) ^ N = 0) : IsIntegral F x := by
  by_contra hx
  have hv := linearIndependent_pow_of_not_isIntegral hx N
  let emb : Fin (N + 1) → Fin (N + 1) × Fin (N + 1) := fun m ↦ (m, ⟨N - m, by omega⟩)
  have hemb : Function.Injective emb := fun a b hab ↦ congrArg Prod.fst hab
  have hw : LinearIndependent F
      (fun m : Fin (N + 1) ↦ (x ^ (m : ℕ)) ⊗ₜ[F] (x ^ (N - (m : ℕ)))) :=
    (hv.tmul_of_flat_left hv).comp emb hemb
  have hexp : (x ⊗ₜ[F] (1 : E) - (1 : E) ⊗ₜ[F] x) ^ N =
      ∑ m : Fin (N + 1),
        ((-1 : F) ^ ((m : ℕ) + N) * (N.choose (m : ℕ) : F)) •
          ((x ^ (m : ℕ)) ⊗ₜ[F] (x ^ (N - (m : ℕ)))) := by
    rw [sub_pow, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_pow, one_pow, one_pow,
      mul_assoc ((-1 : E ⊗[F] E) ^ ((m : ℕ) + N)), Algebra.TensorProduct.tmul_mul_tmul,
      mul_one, one_mul, Algebra.smul_def, map_mul, map_pow, map_neg, map_one, map_natCast]
    ring
  rw [hexp] at hpow
  have hlast := Fintype.linearIndependent_iff.mp hw
    (fun m ↦ (-1 : F) ^ ((m : ℕ) + N) * (N.choose (m : ℕ) : F)) hpow (Fin.last N)
  have heven : Even (N + N) := ⟨N, rfl⟩
  simp [Fin.val_last, heven.neg_one_pow] at hlast

private lemma minpoly_map_dvd_X_sub_C_pow_of_tmul_sub_pow_eq_zero {x : E} (hx : IsIntegral F x)
    {N : ℕ} (hpow : (x ⊗ₜ[F] (1 : E) - (1 : E) ⊗ₜ[F] x) ^ N = 0) :
    (minpoly F x).map (algebraMap F E) ∣ (Polynomial.X - Polynomial.C x) ^ N := by
  -- Step 1: Descend nilpotency from `E ⊗[F] E` to `E ⊗[F] F⟮x⟯` via flatness of `E` over `F`.
  let L : IntermediateField F E := F⟮x⟯
  let P : F[X] := minpoly F x
  let Q : E[X] := P.map (algebraMap F E)
  let ι : E ⊗[F] L →ₐ[F] E ⊗[F] E := Algebra.TensorProduct.map (AlgHom.id F E) L.val
  have hι_inj : Function.Injective ι :=
    Module.Flat.lTensor_preserves_injective_linearMap L.val.toLinearMap L.val.injective
  let z : E ⊗[F] L := x ⊗ₜ[F] (1 : L) - (1 : E) ⊗ₜ[F] AdjoinSimple.gen F x
  have hz_map : ι z = x ⊗ₜ[F] (1 : E) - (1 : E) ⊗ₜ[F] x := by
    simp [ι, z, AdjoinSimple.coe_gen]
  have hz_pow : z ^ N = 0 := hι_inj <| by
    change ι.toRingHom (z ^ N) = ι.toRingHom 0
    rw [map_pow, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, hz_map, hpow, map_zero]
  -- Step 2: Evaluate `z` in `AdjoinRoot Q` via `E ⊗[F] L →ₐ[F] AdjoinRoot Q`.
  let ψ₁ : E →ₐ[F] AdjoinRoot Q := IsScalarTower.toAlgHom F E (AdjoinRoot Q)
  have hrootQ : Polynomial.eval₂ (RingHomClass.toRingHom (Algebra.ofId F (AdjoinRoot Q)))
      (AdjoinRoot.root Q) (minpoly F x) = 0 := by
    change Polynomial.eval₂ (algebraMap F (AdjoinRoot Q)) (AdjoinRoot.root Q) P = 0
    rw [IsScalarTower.algebraMap_eq F E (AdjoinRoot Q),
      AdjoinRoot.algebraMap_eq, ← Polynomial.eval₂_map]
    exact AdjoinRoot.eval₂_root Q
  let ψ₂ : L →ₐ[F] AdjoinRoot Q :=
    (AdjoinRoot.liftAlgHom (minpoly F x) (Algebra.ofId F (AdjoinRoot Q))
      (AdjoinRoot.root Q) hrootQ).comp (adjoinRootEquivAdjoin F hx).symm.toAlgHom
  let ψ : E ⊗[F] L →ₐ[F] AdjoinRoot Q := Algebra.TensorProduct.productMap ψ₁ ψ₂
  have hψz : ψ z = -AdjoinRoot.mk Q (Polynomial.X - Polynomial.C x) := by
    have hgen : ψ₂ (AdjoinSimple.gen F x) = AdjoinRoot.root Q := by
      change AdjoinRoot.liftAlgHom (minpoly F x) (Algebra.ofId F (AdjoinRoot Q))
        (AdjoinRoot.root Q) hrootQ
        ((adjoinRootEquivAdjoin F hx).symm (AdjoinSimple.gen F x)) = AdjoinRoot.root Q
      rw [adjoinRootEquivAdjoin_symm_apply_gen, AdjoinRoot.liftAlgHom_root]
    change Algebra.TensorProduct.productMap ψ₁ ψ₂ z = _
    rw [map_sub, Algebra.TensorProduct.productMap_apply_tmul,
      Algebra.TensorProduct.productMap_apply_tmul, map_one, map_one, mul_one, one_mul, hgen]
    change AdjoinRoot.of Q x - AdjoinRoot.root Q = _
    rw [← AdjoinRoot.mk_C, ← AdjoinRoot.mk_X, ← map_sub, ← neg_sub, map_neg]
  -- Step 3: Conclude `Q ∣ (X - C x) ^ N` from `AdjoinRoot.mk Q ((X - C x) ^ N) = 0`.
  have hmk0 : AdjoinRoot.mk Q ((Polynomial.X - Polynomial.C x) ^ N) = 0 := by
    have h0 : (ψ z) ^ N = 0 := by
      change (ψ.toRingHom z) ^ N = 0
      rw [← map_pow, hz_pow, map_zero]
    rw [hψz, neg_pow, ← map_pow] at h0
    have hunit : IsUnit ((-1 : AdjoinRoot Q) ^ N) := (IsUnit.neg isUnit_one).pow N
    exact hunit.mul_right_eq_zero.mp h0
  exact AdjoinRoot.mk_eq_zero.mp hmk0

/-- **Nilpotent tensor-difference criterion for the relative perfect closure** (positive-exponent
form): for any field extension `E / F` and `x : E`, `x ∈ perfectClosure F E` if and only if there
exists `N > 0` with `(x ⊗ₜ[F] 1 - 1 ⊗ₜ[F] x) ^ N = 0` in `E ⊗[F] E`. -/
theorem mem_perfectClosure_iff_exists_pos_tmul_sub_pow_eq_zero {x : E} :
    x ∈ perfectClosure F E ↔ ∃ N > 0, (x ⊗ₜ[F] (1 : E) - (1 : E) ⊗ₜ[F] x) ^ N = 0 := by
  refine ⟨fun hx ↦ ?_, fun ⟨N, hN, hpow⟩ ↦ ?_⟩
  · -- Forward direction: if `x ^ q ^ n = c ∈ F`, Frobenius annihilates `(x ⊗ 1 - 1 ⊗ x) ^ q ^ n`.
    obtain ⟨n, c, hc⟩ := mem_perfectClosure_iff.mp hx
    let q := ringExpChar F
    have hq_pos : 0 < q ^ n := expChar_pow_pos F q n
    refine ⟨q ^ n, hq_pos, ?_⟩
    nontriviality E ⊗[F] E
    have : ExpChar (E ⊗[F] E) q :=
      expChar_of_injective_ringHom (algebraMap F (E ⊗[F] E)).injective q
    rw [sub_pow_expChar_pow]
    simp [q, Algebra.TensorProduct.tmul_pow, ← hc, Algebra.algebraMap_eq_smul_one,
      TensorProduct.smul_tmul]
  · -- Reverse direction: `(minpoly F x).map (algebraMap F E) ∣ (X - C x) ^ N` forces `sepDeg = 1`.
    have hx : IsIntegral F x := isIntegral_of_tmul_sub_pow_eq_zero hpow
    have hdvd := minpoly_map_dvd_X_sub_C_pow_of_tmul_sub_pow_eq_zero hx hpow
    have hne : ((Polynomial.X - Polynomial.C x) ^ N : E[X]) ≠ 0 :=
      ((Polynomial.monic_X_sub_C x).pow N).ne_zero
    have hle := Polynomial.natSepDegree_le_of_dvd
      ((minpoly F x).map (algebraMap F E)) ((Polynomial.X - Polynomial.C x) ^ N) hdvd hne
    rw [Polynomial.natSepDegree_map, Polynomial.natSepDegree_X_sub_C_pow] at hle
    simp only [hN.ne', ↓reduceIte] at hle
    have hpos : (minpoly F x).natSepDegree ≠ 0 :=
      (Polynomial.natSepDegree_ne_zero_iff _).mpr (minpoly.natDegree_pos hx).ne'
    exact mem_perfectClosure_iff_natSepDegree_eq_one.mpr (by omega)

/-- **Nilpotent tensor-difference criterion for the relative perfect closure**: for any field
extension `E / F` and `x : E`, `x ∈ perfectClosure F E` if and only if
`x ⊗ₜ[F] 1 - 1 ⊗ₜ[F] x` is nilpotent in `E ⊗[F] E`. -/
theorem mem_perfectClosure_iff_isNilpotent_tmul_sub {x : E} :
    x ∈ perfectClosure F E ↔ IsNilpotent (x ⊗ₜ[F] (1 : E) - (1 : E) ⊗ₜ[F] x) := by
  rw [mem_perfectClosure_iff_exists_pos_tmul_sub_pow_eq_zero]
  refine ⟨fun ⟨N, _, hN⟩ ↦ ⟨N, hN⟩, fun ⟨k, hk⟩ ↦ ⟨k + 1, Nat.succ_pos k, ?_⟩⟩
  rw [pow_succ, hk, zero_mul]

variable (F E) in
/-- Over a field `F` of characteristic zero, the relative perfect closure `perfectClosure F E` of
`F` in any field extension `E` (algebraic or transcendental) equals `⊥`. -/
theorem perfectClosure_eq_bot_of_charZero [CharZero F] : perfectClosure F E = ⊥ := by
  ext x
  rw [mem_perfectClosure_iff_pow_mem 1, IntermediateField.mem_bot]
  simp

/-- Over a field `F` of characteristic zero, membership in `perfectClosure F E` is equivalent to
membership in `Set.range (algebraMap F E)`. -/
theorem mem_perfectClosure_iff_mem_range_algebraMap [CharZero F] {x : E} :
    x ∈ perfectClosure F E ↔ x ∈ Set.range (algebraMap F E) := by
  rw [perfectClosure_eq_bot_of_charZero F E, IntermediateField.mem_bot]

/-- Over a field `F` of characteristic zero, `x : E` lies in `Set.range (algebraMap F E)` if and
only if `x ⊗ₜ[F] 1 - 1 ⊗ₜ[F] x` is nilpotent in `E ⊗[F] E`. -/
theorem mem_range_algebraMap_iff_isNilpotent_tmul_sub [CharZero F] {x : E} :
    x ∈ Set.range (algebraMap F E) ↔ IsNilpotent (x ⊗ₜ[F] (1 : E) - (1 : E) ⊗ₜ[F] x) := by
  rw [← mem_perfectClosure_iff_mem_range_algebraMap, mem_perfectClosure_iff_isNilpotent_tmul_sub]

/-- Over a field `F` of characteristic zero, `x : E` lies in `Set.range (algebraMap F E)` if and
only if `(x ⊗ₜ[F] 1 - 1 ⊗ₜ[F] x) ^ N = 0` in `E ⊗[F] E` for some `N > 0`. -/
theorem mem_range_algebraMap_iff_exists_pos_tmul_sub_pow_eq_zero [CharZero F] {x : E} :
    x ∈ Set.range (algebraMap F E) ↔
      ∃ N > 0, (x ⊗ₜ[F] (1 : E) - (1 : E) ⊗ₜ[F] x) ^ N = 0 := by
  rw [← mem_perfectClosure_iff_mem_range_algebraMap,
    mem_perfectClosure_iff_exists_pos_tmul_sub_pow_eq_zero]

end PerfectClosureTensor

end IntermediateField

/-! ### 2. Pointwise fiber constancy, Nullstellensatz equivalence, and domain descent -/

namespace Algebra.FiniteType

/-- If `A` and `C` are finite-type `K`-algebras equipped with compatible `B`-algebra structures for
a commutative `K`-algebra `B`, then `A ⊗[B] C` is of finite type over `K`. -/
theorem tensorProductOver (K B A C : Type*) [CommSemiring K] [CommSemiring B] [Algebra K B]
    [Semiring A] [Algebra K A] [Algebra B A] [IsScalarTower K B A]
    [Semiring C] [Algebra K C] [Algebra B C] [IsScalarTower K B C]
    [hA : Algebra.FiniteType K A] [hC : Algebra.FiniteType K C] :
    Algebra.FiniteType K (A ⊗[B] C) := by
  classical
  obtain ⟨s, hs⟩ := hA.out
  obtain ⟨t, ht⟩ := hC.out
  have hscalar : IsScalarTower K B (A ⊗[B] C) := IsScalarTower.of_algebraMap_eq fun c ↦ by
    rw [Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.algebraMap_apply,
      IsScalarTower.algebraMap_apply K B A]
  let iL : A →ₐ[K] A ⊗[B] C := Algebra.TensorProduct.includeLeft
  let iR : C →ₐ[K] A ⊗[B] C :=
    (Algebra.TensorProduct.includeRight : C →ₐ[B] A ⊗[B] C).restrictScalars K
  let S : Finset (A ⊗[B] C) := s.image iL ∪ t.image iR
  refine ⟨⟨S, eq_top_iff.mpr ?_⟩⟩
  have hL : (⊤ : Subalgebra K A).map iL ≤ Algebra.adjoin K (S : Set (A ⊗[B] C)) := by
    rw [← hs, AlgHom.map_adjoin]
    exact Algebra.adjoin_mono (by simp [S])
  have hR : (⊤ : Subalgebra K C).map iR ≤ Algebra.adjoin K (S : Set (A ⊗[B] C)) := by
    rw [← ht, AlgHom.map_adjoin]
    exact Algebra.adjoin_mono (by simp [S])
  intro z
  induction z using TensorProduct.inductionOn with
  | tmul a c =>
    have ha := hL (Subalgebra.mem_map.mpr ⟨a, Algebra.mem_top, rfl⟩)
    have hc := hR (Subalgebra.mem_map.mpr ⟨c, Algebra.mem_top, rfl⟩)
    simpa [iL, iR, Algebra.TensorProduct.includeLeft_apply,
      Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.tmul_mul_tmul] using
      mul_mem ha hc
  | add u v hu hv => exact add_mem hu hv

end Algebra.FiniteType

namespace AlgHom

section BasicAPI

variable {K B A : Type*} [CommSemiring K] [Semiring B] [Algebra K B] [Semiring A] [Algebra K A]

/-- An element `h : A` is *fiber-constant* along a `K`-algebra homomorphism `f : B →ₐ[K] A` if
every pair of `K`-algebra homomorphisms `x, y : A →ₐ[K] K` lying in the same fiber of `f`
(`x.comp f = y.comp f`) take the same value at `h` (`x h = y h`). -/
@[expose] def IsFiberConstant (f : B →ₐ[K] A) (h : A) : Prop :=
  ∀ x y : A →ₐ[K] K, x.comp f = y.comp f → x h = y h

/-- Definitional unfolding of `AlgHom.IsFiberConstant`. -/
theorem isFiberConstant_def (f : B →ₐ[K] A) (h : A) :
    f.IsFiberConstant h = (∀ x y : A →ₐ[K] K, x.comp f = y.comp f → x h = y h) := rfl

/-- Characterization of `AlgHom.IsFiberConstant` by agreement on `K`-valued fibers. -/
@[grind =]
theorem isFiberConstant_iff (f : B →ₐ[K] A) (h : A) :
    f.IsFiberConstant h ↔ ∀ x y : A →ₐ[K] K, x.comp f = y.comp f → x h = y h := Iff.rfl

/-- `0 : A` is fiber-constant along every `K`-algebra homomorphism `f`. -/
@[simp]
theorem isFiberConstant_zero (f : B →ₐ[K] A) : f.IsFiberConstant 0 :=
  fun x y _ ↦ by simp

/-- `1 : A` is fiber-constant along every `K`-algebra homomorphism `f`. -/
@[simp]
theorem isFiberConstant_one (f : B →ₐ[K] A) : f.IsFiberConstant 1 :=
  fun x y _ ↦ by simp

/-- Every scalar `algebraMap K A c` is fiber-constant along `f`. -/
@[simp]
theorem isFiberConstant_algebraMap (f : B →ₐ[K] A) (c : K) :
    f.IsFiberConstant (algebraMap K A c) :=
  fun x y _ ↦ by simp

/-- Every element `f b` in the image of `f` is fiber-constant along `f`. -/
@[simp]
theorem isFiberConstant_apply (f : B →ₐ[K] A) (b : B) : f.IsFiberConstant (f b) :=
  fun _ _ hxy ↦ DFunLike.congr_fun hxy b

/-- Fiber-constant elements along `f` are closed under addition. -/
theorem IsFiberConstant.add {f : B →ₐ[K] A} {h₁ h₂ : A}
    (hh₁ : f.IsFiberConstant h₁) (hh₂ : f.IsFiberConstant h₂) :
    f.IsFiberConstant (h₁ + h₂) :=
  fun x y hxy ↦ by rw [map_add, map_add, hh₁ x y hxy, hh₂ x y hxy]

/-- Fiber-constant elements along `f` are closed under multiplication. -/
theorem IsFiberConstant.mul {f : B →ₐ[K] A} {h₁ h₂ : A}
    (hh₁ : f.IsFiberConstant h₁) (hh₂ : f.IsFiberConstant h₂) :
    f.IsFiberConstant (h₁ * h₂) :=
  fun x y hxy ↦ by rw [map_mul, map_mul, hh₁ x y hxy, hh₂ x y hxy]

/-- Fiber-constant elements along `f` are closed under natural-number powers. -/
theorem IsFiberConstant.pow {f : B →ₐ[K] A} {h : A}
    (hh : f.IsFiberConstant h) (n : ℕ) : f.IsFiberConstant (h ^ n) :=
  fun x y hxy ↦ by rw [map_pow, map_pow, hh x y hxy]

/-- Fiber-constant elements along `f` are closed under `K`-scalar multiplication. -/
theorem IsFiberConstant.smul {f : B →ₐ[K] A} (c : K) {h : A}
    (hh : f.IsFiberConstant h) : f.IsFiberConstant (c • h) :=
  fun x y hxy ↦ by rw [map_smul, map_smul, hh x y hxy]

end BasicAPI

section RingAPI

variable {K B A : Type*} [CommSemiring K] [Semiring B] [Algebra K B] [Ring A] [Algebra K A]

/-- Fiber-constant elements along `f` are closed under negation. -/
theorem IsFiberConstant.neg {f : B →ₐ[K] A} {h : A} (hh : f.IsFiberConstant h) :
    f.IsFiberConstant (-h) := by
  intro x y hxy
  have hx : x (-h) + x h = 0 := by rw [← map_add, neg_add_cancel, map_zero]
  have hy : y (-h) + y h = 0 := by rw [← map_add, neg_add_cancel, map_zero]
  calc
    x (-h) = x (-h) + (y h + y (-h)) := by rw [add_comm (y h), hy, add_zero]
    _ = (x (-h) + x h) + y (-h) := by rw [hh x y hxy, add_assoc]
    _ = y (-h) := by rw [hx, zero_add]

/-- Negation preserves and reflects `AlgHom.IsFiberConstant`. -/
@[simp]
theorem isFiberConstant_neg_iff {f : B →ₐ[K] A} {h : A} :
    f.IsFiberConstant (-h) ↔ f.IsFiberConstant h :=
  ⟨fun hh ↦ neg_neg h ▸ hh.neg, IsFiberConstant.neg⟩

/-- Fiber-constant elements along `f` are closed under subtraction. -/
theorem IsFiberConstant.sub {f : B →ₐ[K] A} {h₁ h₂ : A}
    (hh₁ : f.IsFiberConstant h₁) (hh₂ : f.IsFiberConstant h₂) :
    f.IsFiberConstant (h₁ - h₂) := by
  rw [sub_eq_add_neg]
  exact hh₁.add hh₂.neg

end RingAPI

section ExpCharAPI

private lemma pow_expChar_pow_injective (K : Type*) [Field K] (p : ℕ) [ExpChar K p] (m : ℕ)
    {a b : K} (hab : a ^ p ^ m = b ^ p ^ m) : a = b := by
  induction m with
  | zero => simpa only [pow_zero, pow_one] using hab
  | succ m ih =>
    exact ih (frobenius_inj K p (by simpa only [frobenius_def, ← pow_mul, ← pow_succ] using hab))

variable {K B A : Type*} [Field K] [Semiring B] [Algebra K B] [Semiring A] [Algebra K A]

/-- Over a field `K` of exponential characteristic `p`, `h ^ (p ^ n)` is fiber-constant along `f`
if and only if `h` is fiber-constant along `f`. -/
@[simp]
theorem isFiberConstant_pow_expChar_pow_iff (p : ℕ) [ExpChar K p] (f : B →ₐ[K] A) (h : A)
    (n : ℕ) : f.IsFiberConstant (h ^ p ^ n) ↔ f.IsFiberConstant h :=
  ⟨fun hh x y hxy ↦
      pow_expChar_pow_injective K p n (by simpa only [map_pow] using hh x y hxy),
    fun hh ↦ hh.pow (p ^ n)⟩

end ExpCharAPI

section NullstellensatzAndDescent

/-- **Nullstellensatz tensor-difference equivalence** (scalar-tower form): over an algebraically
closed field `K`, for any commutative `K`-algebra `B`, finite-type commutative `K`-algebra `A`
equipped with a compatible `B`-algebra structure, and `h : A`, `h` is fiber-constant along
`IsScalarTower.toAlgHom K B A` if and only if `h ⊗ₜ[B] 1 - 1 ⊗ₜ[B] h` is nilpotent in `A ⊗[B] A`. -/
theorem isFiberConstant_toAlgHom_iff_isNilpotent_tmul_sub
    {K B A : Type*} [Field K] [IsAlgClosed K] [CommRing B] [Algebra K B]
    [CommRing A] [Algebra K A] [Algebra B A] [IsScalarTower K B A] [Algebra.FiniteType K A]
    (h : A) :
    (IsScalarTower.toAlgHom K B A).IsFiberConstant h ↔
      IsNilpotent (h ⊗ₜ[B] (1 : A) - (1 : A) ⊗ₜ[B] h) := by
  -- Step 1: Identify nilpotency of `h ⊗ₜ 1 - 1 ⊗ₜ h` with vanishing on `A ⊗[B] A →ₐ[K] K`.
  have : Algebra.FiniteType K (A ⊗[B] A) := Algebra.FiniteType.tensorProductOver K B A A
  have hscalar : IsScalarTower K B (A ⊗[B] A) := IsScalarTower.of_algebraMap_eq fun c ↦ by
    rw [Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.algebraMap_apply,
      IsScalarTower.algebraMap_apply K B A]
  let iL : A →ₐ[K] A ⊗[B] A := Algebra.TensorProduct.includeLeft
  let iR : A →ₐ[K] A ⊗[B] A :=
    (Algebra.TensorProduct.includeRight : A →ₐ[B] A ⊗[B] A).restrictScalars K
  rw [← TauCeti.forall_algHom_apply_eq_zero_iff_isNilpotent (k := K) (K := K),
    isFiberConstant_iff]
  refine ⟨fun hh φ ↦ ?_, fun hφ x y hxy ↦ ?_⟩
  · -- Step 2: Pull back `φ : A ⊗[B] A →ₐ[K] K` along the two factor inclusions `iL, iR`.
    have hcomp : (φ.comp iL).comp (IsScalarTower.toAlgHom K B A) =
        (φ.comp iR).comp (IsScalarTower.toAlgHom K B A) := by
      ext b
      simp only [AlgHom.comp_apply, IsScalarTower.toAlgHom_apply, iL, iR,
        Algebra.TensorProduct.includeLeft_apply, AlgHom.restrictScalars_apply,
        Algebra.TensorProduct.includeRight_apply]
      rw [Algebra.TensorProduct.tmul_one_eq_one_tmul]
    have heq := hh (φ.comp iL) (φ.comp iR) hcomp
    simpa [iL, iR, map_sub] using sub_eq_zero.mpr heq
  · -- Step 3: Lift fiberwise `x, y : A →ₐ[K] K` to a single homomorphism `A ⊗[B] A →ₐ[K] K`.
    let _ : Algebra B K := (x.comp (IsScalarTower.toAlgHom K B A)).toRingHom.toAlgebra
    let x' : A →ₐ[B] K := { x with commutes' := fun _ ↦ rfl }
    let y' : A →ₐ[B] K := { y with commutes' := fun b ↦ (DFunLike.congr_fun hxy b).symm }
    have htowerK : IsScalarTower K B K := IsScalarTower.of_algebraMap_eq fun c ↦ by
      change c = x (algebraMap B A (algebraMap K B c))
      rw [← IsScalarTower.algebraMap_apply K B A, x.commutes, Algebra.algebraMap_self,
        RingHom.id_apply]
    let φ : A ⊗[B] A →ₐ[K] K := (Algebra.TensorProduct.productMap x' y').restrictScalars K
    have h0 := hφ φ
    simpa [φ, x', y', sub_eq_zero] using h0

/-- **Nullstellensatz tensor-difference equivalence**: over an algebraically closed field `K`, for
any commutative `K`-algebra `B`, finite-type commutative `K`-algebra `A`, `f : B →ₐ[K] A`, and
`h : A`, equipping `A` with `f.toRingHom.toAlgebra` identifies `f.IsFiberConstant h` with
nilpotency of `h ⊗ₜ[B] 1 - 1 ⊗ₜ[B] h` in `A ⊗[B] A`. -/
theorem isFiberConstant_iff_isNilpotent_tmul_sub
    {K B A : Type*} [Field K] [IsAlgClosed K] [CommRing B] [Algebra K B]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A] (f : B →ₐ[K] A) (h : A) :
    let _ : Algebra B A := f.toRingHom.toAlgebra
    f.IsFiberConstant h ↔ IsNilpotent (h ⊗ₜ[B] (1 : A) - (1 : A) ⊗ₜ[B] h) := by
  let _ : Algebra B A := f.toRingHom.toAlgebra
  have : IsScalarTower K B A := IsScalarTower.of_algebraMap_eq' f.comp_algebraMap.symm
  have hf : IsScalarTower.toAlgHom K B A = f := AlgHom.ext fun _ ↦ rfl
  simpa only [hf] using isFiberConstant_toAlgHom_iff_isNilpotent_tmul_sub (K := K) (B := B) h

section CanonicalFractionRing

attribute [local instance] FractionRing.liftAlgebra

/-- **Borel's purely inseparable rational descent** (`FractionRing` / `perfectClosure` form): over
an algebraically closed field `K`, if `B ⊆ A` is a domain extension (`[NoZeroSMulDivisors B A]`)
with `A` of finite type over `K` and `h : A` is fiber-constant along `IsScalarTower.toAlgHom K B A`,
then `algebraMap A (FractionRing A) h` lies in
`perfectClosure (FractionRing B) (FractionRing A)`. -/
theorem mem_perfectClosure_fractionRing_of_isFiberConstant
    {K B A : Type*} [Field K] [IsAlgClosed K] [CommRing B] [IsDomain B] [Algebra K B]
    [CommRing A] [IsDomain A] [Algebra K A] [Algebra B A] [IsScalarTower K B A]
    [NoZeroSMulDivisors B A] [Algebra.FiniteType K A] {h : A}
    (hh : (IsScalarTower.toAlgHom K B A).IsFiberConstant h) :
    algebraMap A (FractionRing A) h ∈ perfectClosure (FractionRing B) (FractionRing A) := by
  -- Step 1: Obtain nilpotency of `h ⊗ₜ[B] 1 - 1 ⊗ₜ[B] h` in `A ⊗[B] A` by the Nullstellensatz.
  have hnil := (isFiberConstant_toAlgHom_iff_isNilpotent_tmul_sub (K := K) (B := B) h).mp hh
  let F := FractionRing B
  let E := FractionRing A
  -- Step 2: Push nilpotency forward along `A ⊗[B] A →ₐ[B] E ⊗[F] E` and apply the field criterion.
  have hscalar : IsScalarTower B F (E ⊗[F] E) :=
    IsScalarTower.of_algebraMap_eq (R := B) (S := F) (A := E ⊗[F] E) fun b ↦ by
      change algebraMap B E b ⊗ₜ[F] (1 : E) = algebraMap F E (algebraMap B F b) ⊗ₜ[F] (1 : E)
      congr 1
      exact IsScalarTower.algebraMap_apply (R := B) (S := F) (A := E) b
  let jL : A →ₐ[B] E ⊗[F] E :=
    (Algebra.TensorProduct.includeLeft : E →ₐ[F] E ⊗[F] E).restrictScalars B |>.comp
      (IsScalarTower.toAlgHom B A E)
  let jR : A →ₐ[B] E ⊗[F] E :=
    (Algebra.TensorProduct.includeRight : E →ₐ[F] E ⊗[F] E).restrictScalars B |>.comp
      (IsScalarTower.toAlgHom B A E)
  let μ : A ⊗[B] A →ₐ[B] E ⊗[F] E := Algebra.TensorProduct.productMap jL jR
  have hμ : μ (h ⊗ₜ[B] (1 : A) - (1 : A) ⊗ₜ[B] h) =
      algebraMap A E h ⊗ₜ[F] (1 : E) - (1 : E) ⊗ₜ[F] algebraMap A E h := by
    simp [μ, jL, jR]
  exact mem_perfectClosure_iff_isNilpotent_tmul_sub.mpr (hμ ▸ hnil.map μ.toRingHom)

/-- **Borel's rational descent in characteristic zero** (`FractionRing` form): over an
algebraically closed field `K` of characteristic zero, if `B ⊆ A` is a domain extension with `A` of
finite type over `K` and `h : A` is fiber-constant along `IsScalarTower.toAlgHom K B A`, then
`algebraMap A (FractionRing A) h ∈ Set.range (algebraMap (FractionRing B) (FractionRing A))`. -/
theorem mem_range_fractionRing_of_isFiberConstant
    {K B A : Type*} [Field K] [IsAlgClosed K] [CharZero K] [CommRing B] [IsDomain B] [Algebra K B]
    [CommRing A] [IsDomain A] [Algebra K A] [Algebra B A] [IsScalarTower K B A]
    [NoZeroSMulDivisors B A] [Algebra.FiniteType K A] {h : A}
    (hh : (IsScalarTower.toAlgHom K B A).IsFiberConstant h) :
    algebraMap A (FractionRing A) h ∈
      Set.range (algebraMap (FractionRing B) (FractionRing A)) := by
  have hexpB : ExpChar B 1 := expChar_of_injective_algebraMap (algebraMap K B).injective 1
  have : ExpChar (FractionRing B) 1 :=
    expChar_of_injective_algebraMap (IsFractionRing.injective B (FractionRing B)) 1
  have : CharZero (FractionRing B) := charZero_of_expChar_one' (FractionRing B)
  exact mem_perfectClosure_iff_mem_range_algebraMap.mp
    (mem_perfectClosure_fractionRing_of_isFiberConstant hh)

/-- **Borel's purely inseparable rational descent** (`[ExpChar K p]` domain form): over an
algebraically closed field `K` of exponential characteristic `p`, if `f : B →ₐ[K] A` is an
injective `K`-algebra homomorphism of integral domains with `A` of finite type over `K` and `h : A`
is fiber-constant along `f`, then `f b₂ * h ^ (p ^ α) = f b₁` for some `α : ℕ` and `b₁, b₂ : B`
with `b₂ ≠ 0`. -/
theorem exists_mul_pow_expChar_pow_eq_of_isFiberConstant
    {K B A : Type*} [Field K] [IsAlgClosed K] (p : ℕ) [ExpChar K p]
    [CommRing B] [IsDomain B] [Algebra K B]
    [CommRing A] [IsDomain A] [Algebra K A] [Algebra.FiniteType K A]
    {f : B →ₐ[K] A} (hf : Function.Injective f) {h : A} (hh : f.IsFiberConstant h) :
    ∃ (α : ℕ) (b₁ b₂ : B), b₂ ≠ 0 ∧ f b₂ * h ^ p ^ α = f b₁ := by
  -- Step 1: Equip `A` with the `B`-algebra structure induced by `f` and descend to fraction fields.
  let _ : Algebra B A := f.toRingHom.toAlgebra
  have : IsScalarTower K B A := IsScalarTower.of_algebraMap_eq' f.comp_algebraMap.symm
  have : NoZeroSMulDivisors B A :=
    ⟨fun {c x} hcx ↦ (mul_eq_zero.mp (Algebra.smul_def c x ▸ hcx)).imp_left
      fun hc0 ↦ (map_eq_zero_iff f hf).mp hc0⟩
  have hf_eq : IsScalarTower.toAlgHom K B A = f := AlgHom.ext fun _ ↦ rfl
  have hmem := mem_perfectClosure_fractionRing_of_isFiberConstant (hf_eq.symm ▸ hh)
  have hexpB : ExpChar B p := expChar_of_injective_algebraMap (algebraMap K B).injective p
  have : ExpChar (FractionRing B) p :=
    expChar_of_injective_algebraMap (IsFractionRing.injective B (FractionRing B)) p
  -- Step 2: Write `h ^ (p ^ α) = b₁ / b₂` in `FractionRing B` and clear denominators in `A`.
  obtain ⟨α, r, hr⟩ := (mem_perfectClosure_iff_pow_mem p).mp hmem
  obtain ⟨⟨b₁, b₂, hb₂⟩, hsurj⟩ := IsLocalization.surj (nonZeroDivisors B) r
  dsimp only at hsurj
  refine ⟨α, b₁, b₂, nonZeroDivisors.ne_zero hb₂, ?_⟩
  apply IsFractionRing.injective A (FractionRing A)
  have hmap := congrArg (algebraMap (FractionRing B) (FractionRing A)) hsurj
  rw [map_mul, hr, ← IsScalarTower.algebraMap_apply B (FractionRing B) (FractionRing A),
    ← IsScalarTower.algebraMap_apply B (FractionRing B) (FractionRing A),
    IsScalarTower.algebraMap_apply B A (FractionRing A),
    IsScalarTower.algebraMap_apply B A (FractionRing A)] at hmap
  rw [map_mul, map_pow, mul_comm]
  exact hmap

/-- **Borel's rational descent in characteristic zero** (domain form): over an algebraically closed
field `K` of characteristic zero, if `f : B →ₐ[K] A` is an injective `K`-algebra homomorphism of
integral domains with `A` of finite type over `K` and `h : A` is fiber-constant along `f`, then
`f b₂ * h = f b₁` for some `b₁, b₂ : B` with `b₂ ≠ 0`. -/
theorem exists_mul_eq_of_isFiberConstant
    {K B A : Type*} [Field K] [IsAlgClosed K] [CharZero K]
    [CommRing B] [IsDomain B] [Algebra K B]
    [CommRing A] [IsDomain A] [Algebra K A] [Algebra.FiniteType K A]
    {f : B →ₐ[K] A} (hf : Function.Injective f) {h : A} (hh : f.IsFiberConstant h) :
    ∃ b₁ b₂ : B, b₂ ≠ 0 ∧ f b₂ * h = f b₁ := by
  obtain ⟨α, b₁, b₂, hb₂, heq⟩ :=
    exists_mul_pow_expChar_pow_eq_of_isFiberConstant 1 hf hh
  rw [one_pow, pow_one] at heq
  exact ⟨b₁, b₂, hb₂, heq⟩

end CanonicalFractionRing

end NullstellensatzAndDescent

end AlgHom

/-! ### 3. Multivariate polynomial and dual symmetric-algebra specializations -/

namespace MvPolynomial

/-- **Fiber constancy and purely inseparable rational presentation for polynomial maps**
(`[ExpChar K p]`): over an algebraically closed field `K` of exponential characteristic `p`, if
`σ` is finite, `τ` is arbitrary, and `h : MvPolynomial σ K` is constant along the `K`-point fibers
of `φ : τ → MvPolynomial σ K`, then `aeval φ P₂ * h ^ (p ^ α) = aeval φ P₁` for some `α : ℕ` and
`P₁, P₂ : MvPolynomial τ K` with `aeval φ P₂ ≠ 0`. -/
theorem exists_aeval_mul_pow_expChar_pow_eq_of_eval_eq_on_fibers
    {K σ τ : Type*} [Field K] [IsAlgClosed K] (p : ℕ) [ExpChar K p] [Finite σ]
    (φ : τ → MvPolynomial σ K) (h : MvPolynomial σ K)
    (hh : ∀ v w : σ → K,
      (∀ j : τ, eval v (φ j) = eval w (φ j)) → eval v h = eval w h) :
    ∃ (α : ℕ) (P₁ P₂ : MvPolynomial τ K),
      aeval φ P₂ ≠ 0 ∧ aeval φ P₂ * h ^ p ^ α = aeval φ P₁ := by
  let B : Subalgebra K (MvPolynomial σ K) := (aeval φ).range
  have hfc : B.val.IsFiberConstant h := fun x y hxy ↦ by
    let v : σ → K := fun i ↦ x (X i)
    let w : σ → K := fun i ↦ y (X i)
    have hx : x = aeval v := algHom_ext fun i ↦ by simp [v]
    have hy : y = aeval w := algHom_ext fun i ↦ by simp [w]
    have hvw : ∀ j : τ, eval v (φ j) = eval w (φ j) := fun j ↦ by
      have hj := DFunLike.congr_fun hxy ⟨φ j, ⟨X j, aeval_X φ j⟩⟩
      simpa [hx, hy, aeval_eq_eval] using hj
    simpa [hx, hy, aeval_eq_eval] using hh v w hvw
  obtain ⟨α, ⟨_, ⟨P₁, rfl⟩⟩, ⟨_, ⟨P₂, rfl⟩⟩, hb₂, heq⟩ :=
    AlgHom.exists_mul_pow_expChar_pow_eq_of_isFiberConstant p Subtype.val_injective hfc
  exact ⟨α, P₁, P₂, fun h0 ↦ hb₂ (Subtype.ext h0), heq⟩

/-- **Fiber constancy and rational presentation for polynomial maps in characteristic zero**: over
an algebraically closed field `K` of characteristic zero, if `σ` is finite, `τ` is arbitrary, and
`h : MvPolynomial σ K` is constant along the `K`-point fibers of `φ : τ → MvPolynomial σ K`, then
`aeval φ P₂ * h = aeval φ P₁` for some `P₁, P₂ : MvPolynomial τ K` with `aeval φ P₂ ≠ 0`. -/
theorem exists_aeval_mul_eq_of_eval_eq_on_fibers
    {K σ τ : Type*} [Field K] [IsAlgClosed K] [CharZero K] [Finite σ]
    (φ : τ → MvPolynomial σ K) (h : MvPolynomial σ K)
    (hh : ∀ v w : σ → K,
      (∀ j : τ, eval v (φ j) = eval w (φ j)) → eval v h = eval w h) :
    ∃ P₁ P₂ : MvPolynomial τ K, aeval φ P₂ ≠ 0 ∧ aeval φ P₂ * h = aeval φ P₁ := by
  obtain ⟨α, P₁, P₂, hP₂, heq⟩ :=
    exists_aeval_mul_pow_expChar_pow_eq_of_eval_eq_on_fibers 1 φ h hh
  rw [one_pow, pow_one] at heq
  exact ⟨P₁, P₂, hP₂, heq⟩

end MvPolynomial

namespace SymmetricAlgebra

/-- **Fiber constancy and purely inseparable rational presentation on `Sym_K(V*)`**
(`[ExpChar K p]`): over an algebraically closed field `K` of exponential characteristic `p`, for a
finite-dimensional `K`-vector space `V`, an arbitrary index type `τ`, a family
`φ : τ → SymmetricAlgebra K (Module.Dual K V)`, and `h : SymmetricAlgebra K (Module.Dual K V)`
constant along fibers of `v ↦ (lift (Dual.eval K V v) (φ j))_j`, there exist `α : ℕ` and
`P₁, P₂ : MvPolynomial τ K` with `MvPolynomial.aeval φ P₂ ≠ 0` and
`MvPolynomial.aeval φ P₂ * h ^ (p ^ α) = MvPolynomial.aeval φ P₁`. -/
theorem exists_aeval_mul_pow_expChar_pow_eq_of_lift_dualEval_eq
    {K V τ : Type*} [Field K] [IsAlgClosed K] (p : ℕ) [ExpChar K p]
    [AddCommGroup V] [Module K V] [Module.Finite K V]
    (φ : τ → SymmetricAlgebra K (Module.Dual K V))
    (h : SymmetricAlgebra K (Module.Dual K V))
    (hh : ∀ v w : V,
      (∀ j : τ, lift (Module.Dual.eval K V v) (φ j) = lift (Module.Dual.eval K V w) (φ j)) →
        lift (Module.Dual.eval K V v) h = lift (Module.Dual.eval K V w) h) :
    ∃ (α : ℕ) (P₁ P₂ : MvPolynomial τ K),
      MvPolynomial.aeval φ P₂ ≠ 0 ∧
        MvPolynomial.aeval φ P₂ * h ^ p ^ α = MvPolynomial.aeval φ P₁ := by
  let b := Module.finBasis K (Module.Dual K V)
  have : Algebra.FiniteType K (SymmetricAlgebra K (Module.Dual K V)) :=
    Algebra.FiniteType.of_surjective (equivMvPolynomial b).symm.toAlgHom
      (equivMvPolynomial b).symm.surjective
  let B : Subalgebra K (SymmetricAlgebra K (Module.Dual K V)) := (MvPolynomial.aeval φ).range
  have hfc : B.val.IsFiberConstant h := fun x y hxy ↦ by
    let v : V := (Module.evalEquiv K V).symm (lift.symm x)
    let w : V := (Module.evalEquiv K V).symm (lift.symm y)
    have hx : x = lift (Module.Dual.eval K V v) := by
      change x = lift (Module.evalEquiv K V ((Module.evalEquiv K V).symm (lift.symm x)))
      rw [LinearEquiv.apply_symm_apply, Equiv.apply_symm_apply]
    have hy : y = lift (Module.Dual.eval K V w) := by
      change y = lift (Module.evalEquiv K V ((Module.evalEquiv K V).symm (lift.symm y)))
      rw [LinearEquiv.apply_symm_apply, Equiv.apply_symm_apply]
    have hvw : ∀ j : τ,
        lift (Module.Dual.eval K V v) (φ j) = lift (Module.Dual.eval K V w) (φ j) := fun j ↦ by
      have hj := DFunLike.congr_fun hxy ⟨φ j, ⟨MvPolynomial.X j, MvPolynomial.aeval_X φ j⟩⟩
      simpa [hx, hy] using hj
    simpa [hx, hy] using hh v w hvw
  obtain ⟨α, ⟨_, ⟨P₁, rfl⟩⟩, ⟨_, ⟨P₂, rfl⟩⟩, hb₂, heq⟩ :=
    AlgHom.exists_mul_pow_expChar_pow_eq_of_isFiberConstant p Subtype.val_injective hfc
  exact ⟨α, P₁, P₂, fun h0 ↦ hb₂ (Subtype.ext h0), heq⟩

/-- **Fiber constancy and rational presentation on `Sym_K(V*)` in characteristic zero**: over an
algebraically closed field `K` of characteristic zero, for a finite-dimensional `K`-vector space
`V`, an arbitrary index type `τ`, `φ : τ → SymmetricAlgebra K (Module.Dual K V)`, and
`h : SymmetricAlgebra K (Module.Dual K V)` constant along fibers of dual-evaluation lifts, there
exist `P₁, P₂ : MvPolynomial τ K` with `MvPolynomial.aeval φ P₂ ≠ 0` and
`MvPolynomial.aeval φ P₂ * h = MvPolynomial.aeval φ P₁`. -/
theorem exists_aeval_mul_eq_of_lift_dualEval_eq
    {K V τ : Type*} [Field K] [IsAlgClosed K] [CharZero K]
    [AddCommGroup V] [Module K V] [Module.Finite K V]
    (φ : τ → SymmetricAlgebra K (Module.Dual K V))
    (h : SymmetricAlgebra K (Module.Dual K V))
    (hh : ∀ v w : V,
      (∀ j : τ, lift (Module.Dual.eval K V v) (φ j) = lift (Module.Dual.eval K V w) (φ j)) →
        lift (Module.Dual.eval K V v) h = lift (Module.Dual.eval K V w) h) :
    ∃ P₁ P₂ : MvPolynomial τ K,
      MvPolynomial.aeval φ P₂ ≠ 0 ∧ MvPolynomial.aeval φ P₂ * h = MvPolynomial.aeval φ P₁ := by
  obtain ⟨α, P₁, P₂, hP₂, heq⟩ :=
    exists_aeval_mul_pow_expChar_pow_eq_of_lift_dualEval_eq 1 φ h hh
  rw [one_pow, pow_one] at heq
  exact ⟨P₁, P₂, hP₂, heq⟩

end SymmetricAlgebra

/-! ### 4. Scheme-theoretic `IsAffineVarietyOver` rational descent -/

namespace AlgebraicGeometry.Scheme

open CategoryTheory

universe u

section AffineVarietyFiberConstancy

private lemma isoSpec_inv_comp_over_aux (K : Type u) [Field K] (Z : Scheme.{u})
    [Scheme.Over Z (Spec (.of K))] [IsAffine Z] :
    let _ : Algebra K Γ(Z, ⊤) := (Scheme.Modules.baseRingToGlobalSections K Z).toAlgebra
    Z.isoSpec.inv ≫ (Z ↘ Spec (.of K)) =
      Spec.map (CommRingCat.ofHom (algebraMap K Γ(Z, ⊤))) := by
  let _ : Algebra K Γ(Z, ⊤) := (Scheme.Modules.baseRingToGlobalSections K Z).toAlgebra
  have hring : CommRingCat.ofHom (algebraMap K Γ(Z, ⊤)) =
      (Scheme.ΓSpecIso (.of K)).inv ≫ (Z ↘ Spec (.of K)).appTop := by
    ext c
    exact Scheme.Modules.baseRingToGlobalSections_apply K Z c
  have hbase : Z ↘ Spec (.of K) = Z.isoSpec.hom ≫
      Spec.map (CommRingCat.ofHom (algebraMap K Γ(Z, ⊤))) := by
    rw [hring, Spec.map_comp, ← Category.assoc, Scheme.isoSpec_hom, ← Scheme.toSpecΓ_naturality,
      ← SpecMap_ΓSpecIso_hom, Category.assoc, ← Spec.map_comp, Iso.inv_hom_id, Spec.map_id,
      Category.comp_id]
  rw [hbase, Iso.inv_hom_id_assoc]

variable (K : Type u) [Field K] [IsAlgClosed K] {X Y : Scheme.{u}}
  [Scheme.Over X (Spec (.of K))] [Scheme.Over Y (Spec (.of K))]
  [hX : IsAffineVarietyOver (X := X) K] [hY : IsAffineVarietyOver (X := Y) K]

/-- **Scheme-theoretic purely inseparable rational descent for affine varieties**: over an
algebraically closed field `K`, let `φ : X ⟶ Y` be a dominant `K`-morphism between affine varieties
over `K`, and let `h : Γ(X, ⊤)` agree on every pair of `K`-rational sections `x, y : Spec K ⟶ X`
in the same fiber of `φ` (`x ≫ φ = y ≫ φ`). Then `X.germToFunctionField ⊤ h` lies in the relative
perfect closure `perfectClosure (φ.functionFieldAlgHom K).fieldRange X.functionField`. -/
theorem germToFunctionField_mem_perfectClosure_of_appTop_eq
    (φ : X ⟶ Y) [IsDominant φ] [Hom.IsOver φ (Spec (.of K))] (h : Γ(X, ⊤))
    (hh : ∀ x y : Spec (.of K) ⟶ X,
      x ≫ (X ↘ Spec (.of K)) = 𝟙 (Spec (.of K)) →
      y ≫ (X ↘ Spec (.of K)) = 𝟙 (Spec (.of K)) →
      x ≫ φ = y ≫ φ → x.appTop h = y.appTop h) :
    have : IsIntegral X := hX.toIsIntegral
    have : IsIntegral Y := hY.toIsIntegral
    have : Nonempty (⊤ : X.Opens) := ⟨⟨genericPoint X, trivial⟩⟩
    X.germToFunctionField ⊤ h ∈
      perfectClosure (φ.functionFieldAlgHom K).fieldRange X.functionField := by
  -- Step 1: Equip `Γ(X, ⊤)` and `Γ(Y, ⊤)` with their `K`-algebra and finite-type domain API.
  let _ : IsIntegral X := hX.toIsIntegral
  let _ : IsIntegral Y := hY.toIsIntegral
  have : IsAffine X := hX.toIsAffine
  have : IsAffine Y := hY.toIsAffine
  have : LocallyOfFiniteType (X ↘ Spec (.of K)) := hX.toLocallyOfFiniteType
  let _ : Nonempty (⊤ : X.Opens) := ⟨⟨genericPoint X, trivial⟩⟩
  let _ : Nonempty (⊤ : Y.Opens) := ⟨⟨genericPoint Y, trivial⟩⟩
  change X.germToFunctionField ⊤ h ∈
    perfectClosure (φ.functionFieldAlgHom K).fieldRange X.functionField
  let _ : Algebra K Γ(X, ⊤) := (Scheme.Modules.baseRingToGlobalSections K X).toAlgebra
  let _ : Algebra K Γ(Y, ⊤) := (Scheme.Modules.baseRingToGlobalSections K Y).toAlgebra
  have hdomX : IsDomain Γ(X, ⊤) :=
    (X.germToFunctionField_injective ⊤).isDomain (X.germToFunctionField ⊤).hom
  have hdomY : IsDomain Γ(Y, ⊤) :=
    (Y.germToFunctionField_injective ⊤).isDomain (Y.germToFunctionField ⊤).hom
  have hXspec := isoSpec_inv_comp_over_aux K X
  have hftX : Algebra.FiniteType K Γ(X, ⊤) := by
    have hLFT : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap K Γ(X, ⊤)))) := by
      rw [← hXspec]
      infer_instance
    rwa [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType), CommRingCat.hom_ofHom,
      RingHom.finiteType_algebraMap] at hLFT
  -- Step 2: Translate section fiber constancy on `X ⟶ Y` into `f.IsFiberConstant h` for `φ.appTop`.
  let f : Γ(Y, ⊤) →ₐ[K] Γ(X, ⊤) :=
    { φ.appTop.hom with
      commutes' := fun c ↦ by
        change φ.appTop (Scheme.Modules.baseRingToGlobalSections K Y c) =
          Scheme.Modules.baseRingToGlobalSections K X c
        rw [Scheme.Modules.baseRingToGlobalSections_apply,
          Scheme.Modules.baseRingToGlobalSections_apply, ← CommRingCat.comp_apply,
          ← Scheme.Hom.comp_appTop, comp_over φ (Spec (.of K))] }
  have hf_inj : Function.Injective f := by
    have hinj := φ.appLE_injective_of_isDominant ⊤ (φ ⁻¹ᵁ ⊤) le_rfl
    rwa [Scheme.Hom.appLE_eq_app] at hinj
  have hfc : f.IsFiberConstant h := fun u v huv ↦ by
    let x : Spec (.of K) ⟶ X := Spec.map (CommRingCat.ofHom u.toRingHom) ≫ X.isoSpec.inv
    let y : Spec (.of K) ⟶ X := Spec.map (CommRingCat.ofHom v.toRingHom) ≫ X.isoSpec.inv
    have hx_sec : x ≫ (X ↘ Spec (.of K)) = 𝟙 (Spec (.of K)) := by
      rw [Category.assoc, hXspec, ← Spec.map_comp, ← Spec.map_id]
      congr 1; ext c; exact u.commutes c
    have hy_sec : y ≫ (X ↘ Spec (.of K)) = 𝟙 (Spec (.of K)) := by
      rw [Category.assoc, hXspec, ← Spec.map_comp, ← Spec.map_id]
      congr 1; ext c; exact v.commutes c
    have hφ_nat : X.isoSpec.inv ≫ φ = Spec.map φ.appTop ≫ Y.isoSpec.inv := by
      rw [← cancel_mono Y.isoSpec.hom, Category.assoc, Category.assoc, Iso.inv_hom_id,
        Category.comp_id, Scheme.isoSpec_hom, Scheme.toSpecΓ_naturality,
        ← Scheme.isoSpec_hom, Iso.inv_hom_id_assoc]
    have hxy_φ : x ≫ φ = y ≫ φ := by
      have hf_ring : φ.appTop ≫ CommRingCat.ofHom u.toRingHom =
          φ.appTop ≫ CommRingCat.ofHom v.toRingHom := by
        ext b
        exact DFunLike.congr_fun huv b
      simp only [x, y, Category.assoc, hφ_nat, ← Spec.map_comp_assoc, hf_ring]
    have happ := hh x y hx_sec hy_sec hxy_φ
    have eval_sec : ∀ w : Γ(X, ⊤) →ₐ[K] K,
        (Scheme.ΓSpecIso (.of K)).hom
          ((Spec.map (CommRingCat.ofHom w.toRingHom) ≫ X.isoSpec.inv).appTop h) = w h := fun w ↦ by
      rw [Scheme.Hom.comp_appTop, Scheme.isoSpec_inv_appTop, ← CommRingCat.comp_apply,
        ← Scheme.ΓSpecIso_inv_naturality, Category.assoc,
        Iso.inv_hom_id, Category.comp_id]
      rfl
    exact (eval_sec u).symm.trans ((congrArg (Scheme.ΓSpecIso (.of K)).hom happ).trans (eval_sec v))
  -- Step 3: Apply domain rational descent to `f` and push the relation to `X.functionField`.
  let p := ringExpChar K
  obtain ⟨α, b₁, b₂, hb₂, heq⟩ :=
    AlgHom.exists_mul_pow_expChar_pow_eq_of_isFiberConstant p hf_inj hfc
  have hgf : ∀ b : Γ(Y, ⊤),
      X.germToFunctionField ⊤ (φ.appTop b) =
        φ.functionFieldAlgHom K (Y.germToFunctionField ⊤ b) := fun b ↦ by
    rw [Hom.functionFieldAlgHom_apply, ← CommRingCat.comp_apply, ← CommRingCat.comp_apply,
      φ.germToFunctionField_functionFieldMap ⊤]
    rfl
  have hy₂ : Y.germToFunctionField ⊤ b₂ ≠ 0 :=
    (map_ne_zero_iff _ (Y.germToFunctionField_injective ⊤)).mpr hb₂
  have hφy₂ : φ.functionFieldAlgHom K (Y.germToFunctionField ⊤ b₂) ≠ 0 :=
    (map_ne_zero_iff _ (φ.functionFieldAlgHom K).injective).mpr hy₂
  have hgerm_eq := congrArg (X.germToFunctionField ⊤) heq
  rw [map_mul, map_pow] at hgerm_eq
  change X.germToFunctionField ⊤ (φ.appTop b₂) * (X.germToFunctionField ⊤ h) ^ p ^ α =
    X.germToFunctionField ⊤ (φ.appTop b₁) at hgerm_eq
  rw [hgf b₁, hgf b₂] at hgerm_eq
  let q : Y.functionField := Y.germToFunctionField ⊤ b₁ / Y.germToFunctionField ⊤ b₂
  have hdiv : (X.germToFunctionField ⊤ h) ^ p ^ α = φ.functionFieldAlgHom K q := by
    rw [map_div₀, eq_div_iff hφy₂, mul_comm]
    exact hgerm_eq
  have : ExpChar (φ.functionFieldAlgHom K).fieldRange p :=
    expChar_of_injective_algebraMap (algebraMap K (φ.functionFieldAlgHom K).fieldRange).injective p
  exact (mem_perfectClosure_iff_pow_mem p).mpr
    ⟨α, ⟨φ.functionFieldAlgHom K q, ⟨q, rfl⟩⟩, hdiv.symm⟩

/-- **Scheme-theoretic rational descent for affine varieties in characteristic zero**: over an
algebraically closed field `K` of characteristic zero, if `φ : X ⟶ Y` is a dominant `K`-morphism
between affine varieties over `K` and `h : Γ(X, ⊤)` is constant along `K`-rational point fibers of
`φ`, then `X.germToFunctionField ⊤ h` lies in `Set.range (φ.functionFieldAlgHom K)`. -/
theorem germToFunctionField_mem_range_of_appTop_eq [CharZero K]
    (φ : X ⟶ Y) [IsDominant φ] [Hom.IsOver φ (Spec (.of K))] (h : Γ(X, ⊤))
    (hh : ∀ x y : Spec (.of K) ⟶ X,
      x ≫ (X ↘ Spec (.of K)) = 𝟙 (Spec (.of K)) →
      y ≫ (X ↘ Spec (.of K)) = 𝟙 (Spec (.of K)) →
      x ≫ φ = y ≫ φ → x.appTop h = y.appTop h) :
    have : IsIntegral X := hX.toIsIntegral
    have : IsIntegral Y := hY.toIsIntegral
    have : Nonempty (⊤ : X.Opens) := ⟨⟨genericPoint X, trivial⟩⟩
    X.germToFunctionField ⊤ h ∈ Set.range (φ.functionFieldAlgHom K) := by
  let _ : IsIntegral X := hX.toIsIntegral
  let _ : IsIntegral Y := hY.toIsIntegral
  let _ : Nonempty (⊤ : X.Opens) := ⟨⟨genericPoint X, trivial⟩⟩
  change X.germToFunctionField ⊤ h ∈ Set.range (φ.functionFieldAlgHom K)
  have hmem := germToFunctionField_mem_perfectClosure_of_appTop_eq K φ h hh
  have : ExpChar (φ.functionFieldAlgHom K).fieldRange 1 :=
    expChar_of_injective_algebraMap (algebraMap K (φ.functionFieldAlgHom K).fieldRange).injective 1
  have : CharZero (φ.functionFieldAlgHom K).fieldRange :=
    charZero_of_expChar_one' (φ.functionFieldAlgHom K).fieldRange
  obtain ⟨⟨_, ⟨z, rfl⟩⟩, hz⟩ := mem_perfectClosure_iff_mem_range_algebraMap.mp hmem
  exact ⟨z, hz⟩

end AffineVarietyFiberConstancy

end AlgebraicGeometry.Scheme

/-! ### 5. Non-vacuity and sharpness witnesses -/

namespace AlgHom

section Witnesses

private lemma not_exists_expand_mul_X_eq (K : Type*) [Field K] {k : ℕ} (hk : 2 ≤ k) :
    let f : K[X] →ₐ[K] K[X] := Polynomial.aeval (Polynomial.X ^ k)
    ¬ ∃ b₁ b₂ : K[X], b₂ ≠ 0 ∧ f b₂ * Polynomial.X = f b₁ := by
  intro f ⟨b₁, b₂, hb₂, heq⟩
  have hf_expand : f = Polynomial.expand K k :=
    Polynomial.algHom_ext (by simp [f, Polynomial.expand_X])
  have hf_inj : Function.Injective f := hf_expand ▸ Polynomial.expand_injective (by omega)
  rw [hf_expand] at heq
  have hexp_b₂ : Polynomial.expand K k b₂ ≠ 0 :=
    fun h0 ↦ hb₂ ((map_eq_zero_iff f hf_inj).mp (hf_expand.symm ▸ h0))
  have hdeg := congrArg Polynomial.natDegree heq
  rw [Polynomial.natDegree_mul hexp_b₂ Polynomial.X_ne_zero, Polynomial.natDegree_expand,
    Polynomial.natDegree_expand, Polynomial.natDegree_X] at hdeg
  have hmod := congrArg (· % k) hdeg
  rw [Nat.mul_add_mod_self_right, Nat.mul_mod_left, Nat.mod_eq_of_lt hk] at hmod
  exact Nat.one_ne_zero hmod

/-- Over `K = AlgebraicClosure ℚ`, along the first-coordinate inclusion
`Polynomial.aeval (MvPolynomial.X 0) : K[X] →ₐ[K] MvPolynomial (Fin 2) K`, the coordinate
`MvPolynomial.X 0` is fiber-constant. -/
theorem isFiberConstant_X_zero_algClosure_rat :
    let K := AlgebraicClosure ℚ
    (Polynomial.aeval (R := K)
      (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) K)).IsFiberConstant
      (MvPolynomial.X 0) := by
  intro K
  simpa using isFiberConstant_apply
    (Polynomial.aeval (R := K) (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) K)) Polynomial.X

/-- Over `K = AlgebraicClosure ℚ` (characteristic zero, nontrivial coordinate ring), rational
descent produces nonzero polynomials `b₁, b₂ : K[X]` certifying `MvPolynomial.X 0` along the
first-coordinate projection `K[X] →ₐ[K] MvPolynomial (Fin 2) K`. -/
theorem exists_mul_eq_X_zero_algClosure_rat :
    let K := AlgebraicClosure ℚ
    let f : K[X] →ₐ[K] MvPolynomial (Fin 2) K := Polynomial.aeval (MvPolynomial.X 0)
    Nontrivial (MvPolynomial (Fin 2) K) ∧
      ∃ b₁ b₂ : K[X], b₂ ≠ 0 ∧ f b₂ * MvPolynomial.X 0 = f b₁ := by
  intro K f
  let g : MvPolynomial (Fin 2) K →ₐ[K] K[X] := MvPolynomial.aeval ![Polynomial.X, 0]
  have hgf : Function.LeftInverse g f := fun p ↦ by
    simpa using DFunLike.congr_fun (Polynomial.algHom_ext (by simp [g, f]) :
      g.comp f = AlgHom.id K K[X]) p
  exact ⟨inferInstance,
    exists_mul_eq_of_isFiberConstant hgf.injective isFiberConstant_X_zero_algClosure_rat⟩

/-- Over `K = AlgebraicClosure ℚ`, the second coordinate `MvPolynomial.X 1` is *not* fiber-constant
along the first-coordinate inclusion `K[X] →ₐ[K] MvPolynomial (Fin 2) K`. -/
theorem not_isFiberConstant_X_one_algClosure_rat :
    let K := AlgebraicClosure ℚ
    ¬ (Polynomial.aeval (R := K)
        (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) K)).IsFiberConstant
        (MvPolynomial.X 1) := by
  intro K hfc
  let x : MvPolynomial (Fin 2) K →ₐ[K] K := MvPolynomial.aeval ![0, 0]
  let y : MvPolynomial (Fin 2) K →ₐ[K] K := MvPolynomial.aeval ![0, 1]
  have hxy : x.comp (Polynomial.aeval (R := K) (MvPolynomial.X 0)) =
      y.comp (Polynomial.aeval (R := K) (MvPolynomial.X 0)) := by
    apply Polynomial.algHom_ext
    simp [x, y]
  have heq := hfc x y hxy
  simp [x, y] at heq

/-- **Characteristic-`p` sharpness of the `p ^ α` exponent**: over `K = AlgebraicClosure (ZMod 2)`
(`p = 2`), the `K`-algebra map `f = Polynomial.aeval (X ^ 2) : K[X] →ₐ[K] K[X]` is injective and
`Polynomial.X` is `f`-fiber-constant with `X ^ 2 = f X`, yet no `b₁, b₂ : K[X]` with `b₂ ≠ 0`
satisfy `f b₂ * X = f b₁`. -/
theorem inseparable_frobenius_sharpness_algClosure_zmod_two :
    let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let K := AlgebraicClosure (ZMod 2)
    let f : K[X] →ₐ[K] K[X] := Polynomial.aeval (Polynomial.X ^ 2)
    Nontrivial K[X] ∧
      Function.Injective f ∧
      f.IsFiberConstant Polynomial.X ∧
      (Polynomial.X : K[X]) ^ 2 = f Polynomial.X ∧
      ¬ ∃ b₁ b₂ : K[X], b₂ ≠ 0 ∧ f b₂ * Polynomial.X = f b₁ := by
  intro hfact K f
  have hchar : CharP K 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) K).injective 2
  have hexp : ExpChar K 2 := ExpChar.prime Nat.prime_two
  have hf_expand : f = Polynomial.expand K 2 :=
    Polynomial.algHom_ext (by simp [f, Polynomial.expand_X])
  have hf_inj : Function.Injective f := hf_expand ▸ Polynomial.expand_injective (by positivity)
  have hfc : f.IsFiberConstant Polynomial.X := fun x y hxy ↦ by
    have hsq : (x Polynomial.X) ^ 2 = (y Polynomial.X) ^ 2 := by
      simpa [f] using DFunLike.congr_fun hxy Polynomial.X
    exact frobenius_inj K 2 (by simpa [frobenius_def] using hsq)
  exact ⟨inferInstance, hf_inj, hfc, by simp [f], not_exists_expand_mul_X_eq K (by decide)⟩

/-- **Sharpness of `[IsAlgClosed K]` in characteristic zero**: over `ℚ`, the endomorphism
`f = Polynomial.aeval (X ^ 3) : ℚ[X] →ₐ[ℚ] ℚ[X]` is injective and `Polynomial.X` is
`f`-fiber-constant on `ℚ`-rational points, yet no `b₁, b₂ : ℚ[X]` with `b₂ ≠ 0` satisfy
`f b₂ * X = f b₁`. -/
theorem nonAlgClosed_cube_sharpness_rat :
    let f : ℚ[X] →ₐ[ℚ] ℚ[X] := Polynomial.aeval (Polynomial.X ^ 3)
    Nontrivial ℚ[X] ∧
      Function.Injective f ∧
      f.IsFiberConstant Polynomial.X ∧
      ¬ ∃ b₁ b₂ : ℚ[X], b₂ ≠ 0 ∧ f b₂ * Polynomial.X = f b₁ := by
  intro f
  have hf_expand : f = Polynomial.expand ℚ 3 :=
    Polynomial.algHom_ext (by simp [f, Polynomial.expand_X])
  have hf_inj : Function.Injective f := hf_expand ▸ Polynomial.expand_injective (by positivity)
  have hfc : f.IsFiberConstant Polynomial.X := fun x y hxy ↦ by
    have hcube : (x Polynomial.X) ^ 3 = (y Polynomial.X) ^ 3 := by
      simpa [f] using DFunLike.congr_fun hxy Polynomial.X
    exact (Odd.strictMono_pow (by decide : Odd 3)).injective hcube
  exact ⟨inferInstance, hf_inj, hfc, not_exists_expand_mul_X_eq ℚ (by decide)⟩

end Witnesses

end AlgHom
