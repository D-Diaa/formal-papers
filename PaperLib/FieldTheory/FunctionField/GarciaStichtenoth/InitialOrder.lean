/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import PaperLib.FieldTheory.FunctionField.GarciaStichtenoth.Defs
public import PaperLib.RingTheory.IntegralClosure.RoundTwo

import Mathlib.FieldTheory.Separable
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.Trace.Basic
import PaperLib.FieldTheory.ArtinSchreier.CompanionTrace
import PaperLib.LinearAlgebra.Determinant.BlockTriangular

/-!
# Algebraic Initial-Order Lifting for the Second Garcia–Stichtenoth Tower

This module develops the pure algebraic initial-order infrastructure over `E[X]` for the second
recursive tower of Garcia and Stichtenoth (1996):

1. the canonical `RatFunc E`- and `E[X]`-algebra bridge on a level-`m` tower `IsGSTower E Q m x`
   mapping `X ↦ x 0`, together with finite dimensionality, degree `[K : RatFunc E] = Q ^ m`, and
   separability over `RatFunc E` when `|E| = Q ^ 2` (`1 < Q`);
2. the pure-monomial polynomial denominator recurrence `p_0 = X ^ (Q - 1) + 1`, `e_0 = X ^ Q`,
   `p_{k + 1} = p_k ^ 2 * e_k`, `e_{k + 1} = (p_k ^ (Q - 1) * e_k) ^ Q`, with degree bounds
   `deg(p_k) ≤ Q ^ (2 * k + 1)` and `deg(e_k) ≤ Q ^ (2 * k + 2)` (`2 ≤ Q`), divisibility into
   powers of `X ^ Q + X`, and monicity (`1 < Q`);
3. opaque-base one-step Artin–Schreier order lifting (`gsStepTensor` and `gsOneStep_orderBasis`),
   combining companion-matrix traces (`trace_pow_artinSchreier_eq`) and block upper-triangular
   determinants (`det_block_upperTriangular_const_diag`) to prove the exact discriminant formula
   `discPoly T₁ = ± p ^ ((Q - 1) * Q * D) * (discPoly T₀) ^ Q`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.FieldTheory.gsRatFuncAlgHom`, `PaperLib.FieldTheory.gsPolyAlgHom`: canonical
  `RatFunc E →ₐ[E] K` and `E[X] →ₐ[E] K` embeddings mapping `X ↦ x 0`.
* `PaperLib.FieldTheory.gsRatFuncAlgebra`, `PaperLib.FieldTheory.gsPolyAlgebra`: induced
  `RatFunc E`- and `E[X]`-algebra structures on `K`.
* `PaperLib.FieldTheory.gsDenomPair`, `PaperLib.FieldTheory.gsDenomP`,
  `PaperLib.FieldTheory.gsDenomE`: pure-monomial denominator recurrence `(p_k, e_k)`.
* `PaperLib.FieldTheory.gsStepTensor`: lifted multiplication tensor for one Artin–Schreier step.

## Main results

* `PaperLib.FieldTheory.gsTower_finiteDimensional_and_separable`: `K / RatFunc E` is
  finite-dimensional of degree `Q ^ m` and separable.
* `PaperLib.FieldTheory.natDegree_gsDenom_le`,
  `PaperLib.FieldTheory.gsDenom_dvd_pow_X_pow_Q_add_X`, `PaperLib.FieldTheory.gsDenom_monic`:
  degree bounds, divisibility into `(X ^ Q + X) ^ M`, and monicity of `(p_k, e_k)`.
* `PaperLib.FieldTheory.gsOneStep_orderBasis`: opaque-base one-step Artin–Schreier order lifting
  and exact block-triangular discriminant identity.

## References

* Arnaldo Garcia and Henning Stichtenoth, *On the asymptotic behaviour of some towers of function
  fields over finite fields*, J. Number Theory 61 (1996), no. 2, 248–273,
  `doi:10.1006/jnth.1996.0147`.
* Kenneth W. Shum, Ilia Aleshnikov, P. Vijay Kumar, Henning Stichtenoth, and Vinay Deolalikar,
  *A low-complexity algorithm for the construction of algebraic-geometric codes better than the
  Gilbert–Varshamov bound*, IEEE Trans. Inform. Theory 47 (2001), no. 6, 2225–2241,
  `doi:10.1109/18.945244`.
-/

public section

open Polynomial
open PaperLib.RingTheory
open scoped IntermediateField BigOperators

namespace PaperLib.FieldTheory

/-! ### 1. Canonical `E[X]` and `RatFunc E` Algebra Bridge for `IsGSTower` -/

section TowerAlgebraBridge

private theorem aeval_injective_of_transcendental {E K : Type*} [Field E] [Field K] [Algebra E K]
    {a : K} (ha : Transcendental E a) :
    Function.Injective (Polynomial.aeval (R := E) a) := by
  rw [injective_iff_map_eq_zero]
  intro p hp
  by_contra hp0
  exact ha ⟨p, hp0, hp⟩

/-- Canonical `E`-algebra embedding `RatFunc E →ₐ[E] K` mapping `RatFunc.X ↦ x 0`. -/
noncomputable def gsRatFuncAlgHom {E K : Type*} [Field E] [Field K] [Algebra E K]
    {Q m : ℕ} {x : Fin (m + 1) → K} (h : IsGSTower E Q m x) : RatFunc E →ₐ[E] K :=
  IsFractionRing.liftAlgHom (aeval_injective_of_transcendental h.transcendental_zero)

private theorem gsRatFuncAlgHom_algebraMap {E K : Type*} [Field E] [Field K] [Algebra E K]
    {Q m : ℕ} {x : Fin (m + 1) → K} (h : IsGSTower E Q m x) (p : E[X]) :
    gsRatFuncAlgHom h (algebraMap E[X] (RatFunc E) p) = aeval (x 0) p := by
  change IsFractionRing.liftAlgHom (aeval_injective_of_transcendental h.transcendental_zero)
    (algebraMap E[X] (RatFunc E) p) = aeval (x 0) p
  rw [IsFractionRing.liftAlgHom_apply, IsFractionRing.lift_algebraMap]
  rfl

/-- Canonical `E`-algebra embedding `E[X] →ₐ[E] K` mapping `X ↦ x 0`. -/
noncomputable def gsPolyAlgHom {E K : Type*} [Field E] [Field K] [Algebra E K]
    {Q m : ℕ} {x : Fin (m + 1) → K} (h : IsGSTower E Q m x) : E[X] →ₐ[E] K :=
  (gsRatFuncAlgHom h).comp (IsScalarTower.toAlgHom E E[X] (RatFunc E))

/-- `gsRatFuncAlgHom h` sends `RatFunc.X` to the base coordinate `x 0`. -/
@[simp]
theorem gsRatFuncAlgHom_X {E K : Type*} [Field E] [Field K] [Algebra E K]
    {Q m : ℕ} {x : Fin (m + 1) → K} (h : IsGSTower E Q m x) :
    gsRatFuncAlgHom h RatFunc.X = x 0 := by
  rw [← RatFunc.algebraMap_X, gsRatFuncAlgHom_algebraMap, Polynomial.aeval_X]

/-- `gsPolyAlgHom h` sends `X` to the base coordinate `x 0`. -/
@[simp]
theorem gsPolyAlgHom_X {E K : Type*} [Field E] [Field K] [Algebra E K]
    {Q m : ℕ} {x : Fin (m + 1) → K} (h : IsGSTower E Q m x) :
    gsPolyAlgHom h X = x 0 := by
  change gsRatFuncAlgHom h (algebraMap E[X] (RatFunc E) X) = x 0
  rw [RatFunc.algebraMap_X, gsRatFuncAlgHom_X]

/-- `gsPolyAlgHom h` coincides with polynomial evaluation `aeval (x 0)`. -/
theorem gsPolyAlgHom_eq_aeval {E K : Type*} [Field E] [Field K] [Algebra E K]
    {Q m : ℕ} {x : Fin (m + 1) → K} (h : IsGSTower E Q m x) (p : E[X]) :
    gsPolyAlgHom h p = aeval (x 0) p :=
  gsRatFuncAlgHom_algebraMap h p

/-- Induced `RatFunc E`-algebra structure on `K` via `gsRatFuncAlgHom h`. -/
@[instance_reducible]
noncomputable def gsRatFuncAlgebra {E K : Type*} [Field E] [Field K] [Algebra E K]
    {Q m : ℕ} {x : Fin (m + 1) → K} (h : IsGSTower E Q m x) : Algebra (RatFunc E) K :=
  (gsRatFuncAlgHom h).toAlgebra

/-- Induced `E[X]`-algebra structure on `K` via `gsPolyAlgHom h`. -/
@[instance_reducible]
noncomputable def gsPolyAlgebra {E K : Type*} [Field E] [Field K] [Algebra E K]
    {Q m : ℕ} {x : Fin (m + 1) → K} (h : IsGSTower E Q m x) : Algebra E[X] K :=
  (gsPolyAlgHom h).toAlgebra

/-- The `algebraMap` of `gsRatFuncAlgebra h` is `gsRatFuncAlgHom h`. -/
theorem gsRatFuncAlgebra_algebraMap {E K : Type*} [Field E] [Field K] [Algebra E K]
    {Q m : ℕ} {x : Fin (m + 1) → K} (h : IsGSTower E Q m x) (r : RatFunc E) :
    (let _ := gsRatFuncAlgebra h; algebraMap (RatFunc E) K r) = gsRatFuncAlgHom h r := by rfl

/-- The `algebraMap` of `gsPolyAlgebra h` is `gsPolyAlgHom h`. -/
theorem gsPolyAlgebra_algebraMap {E K : Type*} [Field E] [Field K] [Algebra E K]
    {Q m : ℕ} {x : Fin (m + 1) → K} (h : IsGSTower E Q m x) (p : E[X]) :
    (let _ := gsPolyAlgebra h; algebraMap E[X] K p) = gsPolyAlgHom h p := by rfl

/-- The algebra structures `gsPolyAlgebra h` and `gsRatFuncAlgebra h` form compatible scalar
towers with `E`, `E[X]`, and `RatFunc E`. -/
theorem gsIsScalarTower_poly_ratFunc {E K : Type*} [Field E] [Field K] [Algebra E K]
    {Q m : ℕ} {x : Fin (m + 1) → K} (h : IsGSTower E Q m x) :
    let _ := gsRatFuncAlgebra h
    let _ := gsPolyAlgebra h
    IsScalarTower E E[X] K ∧ IsScalarTower E[X] (RatFunc E) K ∧ IsScalarTower E (RatFunc E) K := by
  let _ := gsRatFuncAlgebra h
  let _ := gsPolyAlgebra h
  refine ⟨IsScalarTower.of_algebraMap_eq fun c ↦ ((gsPolyAlgHom h).commutes c).symm,
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl,
    IsScalarTower.of_algebraMap_eq fun c ↦ ((gsRatFuncAlgHom h).commutes c).symm⟩

private theorem aeval_mem_adjoin_simple {E K : Type*} [Field E] [Field K] [Algebra E K]
    (a : K) (p : E[X]) : aeval a p ∈ E⟮a⟯ := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add]
    exact add_mem hp hq
  | monomial n c =>
    rw [aeval_monomial]
    exact mul_mem (IntermediateField.algebraMap_mem E⟮a⟯ c)
      (pow_mem (IntermediateField.mem_adjoin_simple_self E a) n)

private theorem gsRatFuncAlgHom_fieldRange {E K : Type*} [Field E] [Field K] [Algebra E K]
    {Q m : ℕ} {x : Fin (m + 1) → K} (h : IsGSTower E Q m x) :
    (gsRatFuncAlgHom h).fieldRange = E⟮x 0⟯ := by
  apply le_antisymm
  · rintro _ ⟨r, rfl⟩
    obtain ⟨p, q, _, rfl⟩ := IsFractionRing.div_surjective (A := E[X]) r
    change gsRatFuncAlgHom h (algebraMap E[X] (RatFunc E) p /
      algebraMap E[X] (RatFunc E) q) ∈ E⟮x 0⟯
    rw [map_div₀, gsRatFuncAlgHom_algebraMap, gsRatFuncAlgHom_algebraMap]
    exact div_mem (aeval_mem_adjoin_simple (x 0) p) (aeval_mem_adjoin_simple (x 0) q)
  · rw [IntermediateField.adjoin_le_iff]
    rintro y hy
    rcases Set.mem_singleton_iff.mp hy with rfl
    exact ⟨RatFunc.X, gsRatFuncAlgHom_X h⟩

/-- Under `gsRatFuncAlgebra h`, a level-`m` Garcia–Stichtenoth tower over a quadratic finite field
`E` (`|E| = Q ^ 2`, `1 < Q`) is finite-dimensional of degree `Q ^ m` and separable over
`RatFunc E`. -/
theorem gsTower_finiteDimensional_and_separable {E K : Type*} [Field E] [Fintype E]
    [Field K] [Algebra E K] {Q m : ℕ} (hQ : 1 < Q) (hcard : Fintype.card E = Q ^ 2)
    {x : Fin (m + 1) → K} (h : IsGSTower E Q m x) :
    let _ := gsRatFuncAlgebra h
    FiniteDimensional (RatFunc E) K ∧
    Module.finrank (RatFunc E) K = Q ^ m ∧
    Algebra.IsSeparable (RatFunc E) K := by
  let _ := gsRatFuncAlgebra h
  let e : RatFunc E ≃ₐ[E] E⟮x 0⟯ :=
    (AlgEquiv.ofInjectiveField (gsRatFuncAlgHom h)).trans
      (IntermediateField.equivOfEq (gsRatFuncAlgHom_fieldRange h))
  have hfd : FiniteDimensional E⟮x 0⟯ K := h.finiteDimensional_adjoin_zero hQ hcard
  have hsep : Algebra.IsSeparable E⟮x 0⟯ K := h.isSeparable_adjoin_zero hQ hcard
  have hfin : Module.finrank E⟮x 0⟯ K = Q ^ m := h.finrank_adjoin_zero hQ hcard
  have hcompat : ∀ r : RatFunc E, algebraMap (RatFunc E) K r = algebraMap E⟮x 0⟯ K (e r) :=
    fun _ ↦ rfl
  let b := Module.finBasis E⟮x 0⟯ K
  have hli : LinearIndependent (RatFunc E) b := by
    refine Fintype.linearIndependent_iff.mpr fun g hg ↦ ?_
    have hg' : ∑ i, e (g i) • b i = 0 := by
      convert hg using 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Algebra.smul_def, Algebra.smul_def, hcompat]
    intro i
    exact e.injective ((Fintype.linearIndependent_iff.mp b.linearIndependent _ hg' i).trans
      (map_zero e).symm)
  have hsp : Submodule.span (RatFunc E) (Set.range b) = ⊤ := by
    rw [eq_top_iff]
    intro z _
    have hz : z ∈ Submodule.span E⟮x 0⟯ (Set.range b) := by
      rw [b.span_eq]
      trivial
    rw [Submodule.mem_span_range_iff_exists_fun] at hz ⊢
    obtain ⟨c, hc⟩ := hz
    refine ⟨fun i ↦ e.symm (c i), ?_⟩
    rw [← hc]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Algebra.smul_def, Algebra.smul_def, hcompat, e.apply_symm_apply]
  let b_rf : Module.Basis (Fin (Module.finrank E⟮x 0⟯ K)) (RatFunc E) K :=
    Module.Basis.mk hli hsp.ge
  have hfd_rf : FiniteDimensional (RatFunc E) K := Module.Finite.of_basis b_rf
  have hfin_rf : Module.finrank (RatFunc E) K = Q ^ m := by
    rw [Module.finrank_eq_card_basis b_rf, Fintype.card_fin, hfin]
  have hsep_rf : Algebra.IsSeparable (RatFunc E) K := by
    refine ⟨fun z ↦ ?_⟩
    have hz_sep : IsSeparable E⟮x 0⟯ z := @Algebra.IsSeparable.isSeparable E⟮x 0⟯ K _ _ _ hsep z
    have hmin_map : (minpoly (RatFunc E) z).map e.toRingHom = minpoly E⟮x 0⟯ z := by
      have hint : IsIntegral (RatFunc E) z := IsIntegral.of_finite (RatFunc E) z
      have hroot : aeval z ((minpoly (RatFunc E) z).map e.toRingHom) = 0 := by
        have hcomp :
            (aeval z : E⟮x 0⟯[X] →ₐ[E⟮x 0⟯] K).toRingHom.comp (Polynomial.mapRingHom e.toRingHom) =
              (aeval z : (RatFunc E)[X] →ₐ[RatFunc E] K).toRingHom := by
          ext p
          · change aeval z (Polynomial.map e.toRingHom (C p)) = aeval z (C p)
            rw [Polynomial.map_C, Polynomial.aeval_C, Polynomial.aeval_C]
            rfl
          · simp
        have hval := congrArg (fun f ↦ f (minpoly (RatFunc E) z)) hcomp
        simpa [minpoly.aeval] using hval
      have hirr : Irreducible ((minpoly (RatFunc E) z).map e.toRingHom) :=
        (MulEquiv.irreducible_iff (Polynomial.mapEquiv e.toRingEquiv).toMulEquiv).mpr
          (minpoly.irreducible hint)
      exact minpoly.eq_of_irreducible_of_monic hirr hroot ((minpoly.monic hint).map _)
    change (minpoly (RatFunc E) z).Separable
    have hsep_map : ((minpoly (RatFunc E) z).map e.toRingHom).Separable := by
      rw [hmin_map]
      exact hz_sep
    exact (Polynomial.separable_map e.toRingHom).mp hsep_map
  exact ⟨hfd_rf, hfin_rf, hsep_rf⟩

end TowerAlgebraBridge

/-! ### 2. Pure-Monomial Denominator Recurrence -/

section DenominatorRecurrence

/-- Polynomial denominators `(p_k, e_k)` of the initial order:
`p_0 = X ^ (Q - 1) + 1`, `e_0 = X ^ Q`, `p_{k + 1} = p_k ^ 2 * e_k`,
`e_{k + 1} = (p_k ^ (Q - 1) * e_k) ^ Q`. -/
@[expose]
noncomputable def gsDenomPair (E : Type*) [CommRing E] (Q : ℕ) : ℕ → E[X] × E[X]
  | 0 => (X ^ (Q - 1) + 1, X ^ Q)
  | k + 1 =>
    let pe := gsDenomPair E Q k
    (pe.fst ^ 2 * pe.snd, (pe.fst ^ (Q - 1) * pe.snd) ^ Q)

/-- Primary denominator `p_k ∈ E[X]` scaling `x_{k + 1}` to `u_{k + 1} = p_k(x_0) * x_{k + 1}`. -/
@[expose]
noncomputable def gsDenomP (E : Type*) [CommRing E] (Q k : ℕ) : E[X] :=
  (gsDenomPair E Q k).fst

/-- Dual denominator `e_k ∈ E[X]` from the denominator recurrence `(p_k, e_k)`. -/
@[expose]
noncomputable def gsDenomE (E : Type*) [CommRing E] (Q k : ℕ) : E[X] :=
  (gsDenomPair E Q k).snd

/-- Base case `gsDenomP E Q 0 = X ^ (Q - 1) + 1`. -/
@[simp]
theorem gsDenomP_zero (E : Type*) [CommRing E] (Q : ℕ) :
    gsDenomP E Q 0 = X ^ (Q - 1) + 1 := rfl

/-- Base case `gsDenomE E Q 0 = X ^ Q`. -/
@[simp]
theorem gsDenomE_zero (E : Type*) [CommRing E] (Q : ℕ) :
    gsDenomE E Q 0 = X ^ Q := rfl

/-- Recurrence step `gsDenomP E Q (k + 1) = gsDenomP E Q k ^ 2 * gsDenomE E Q k`. -/
@[simp]
theorem gsDenomP_succ (E : Type*) [CommRing E] (Q k : ℕ) :
    gsDenomP E Q (k + 1) = gsDenomP E Q k ^ 2 * gsDenomE E Q k := rfl

/-- Recurrence step `gsDenomE E Q (k + 1) = (gsDenomP E Q k ^ (Q - 1) * gsDenomE E Q k) ^ Q`. -/
@[simp]
theorem gsDenomE_succ (E : Type*) [CommRing E] (Q k : ℕ) :
    gsDenomE E Q (k + 1) = (gsDenomP E Q k ^ (Q - 1) * gsDenomE E Q k) ^ Q := rfl

/-- Degree bounds `deg(p_k) ≤ Q ^ (2 * k + 1)` and `deg(e_k) ≤ Q ^ (2 * k + 2)` for every
nontrivial commutative ring `E` and `2 ≤ Q`. -/
theorem natDegree_gsDenom_le {E : Type*} [CommRing E] [Nontrivial E] {Q : ℕ} (hQ : 2 ≤ Q) :
    ∀ k : ℕ, (gsDenomP E Q k).natDegree ≤ Q ^ (2 * k + 1) ∧
      (gsDenomE E Q k).natDegree ≤ Q ^ (2 * k + 2)
  | 0 => by
    refine ⟨?_, ?_⟩
    · rw [gsDenomP_zero]
      have h1 : (X ^ (Q - 1) + (1 : E[X])).natDegree ≤
          max (X ^ (Q - 1) : E[X]).natDegree (1 : E[X]).natDegree :=
        Polynomial.natDegree_add_le _ _
      simp only [Polynomial.natDegree_X_pow, Polynomial.natDegree_one] at h1
      simp only [mul_zero, zero_add, pow_one]
      omega
    · rw [gsDenomE_zero, Polynomial.natDegree_X_pow]
      have hsq : Q ≤ Q * Q := Nat.le_mul_self Q
      simpa [sq] using hsq
  | k + 1 => by
    obtain ⟨hp, he⟩ := natDegree_gsDenom_le (E := E) hQ k
    refine ⟨?_, ?_⟩
    · rw [gsDenomP_succ]
      have h1 : (gsDenomP E Q k ^ 2 * gsDenomE E Q k).natDegree ≤
          2 * (gsDenomP E Q k).natDegree + (gsDenomE E Q k).natDegree := by
        calc _ ≤ (gsDenomP E Q k ^ 2).natDegree + (gsDenomE E Q k).natDegree :=
              Polynomial.natDegree_mul_le
          _ ≤ 2 * (gsDenomP E Q k).natDegree + (gsDenomE E Q k).natDegree :=
              Nat.add_le_add_right Polynomial.natDegree_pow_le _
      have hpow : Q ^ (2 * k + 2) = Q * Q ^ (2 * k + 1) := by rw [pow_succ']
      have hpow2 : Q ^ (2 * (k + 1) + 1) = Q * Q * Q ^ (2 * k + 1) := by
        rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, pow_add]
        ring
      have hQ2 : Q + 2 ≤ Q * Q := by nlinarith
      calc _ ≤ 2 * Q ^ (2 * k + 1) + Q ^ (2 * k + 2) := by omega
        _ = (Q + 2) * Q ^ (2 * k + 1) := by rw [hpow]; ring
        _ ≤ Q * Q * Q ^ (2 * k + 1) := Nat.mul_le_mul_right _ hQ2
        _ = Q ^ (2 * (k + 1) + 1) := hpow2.symm
    · rw [gsDenomE_succ]
      have h1 : ((gsDenomP E Q k ^ (Q - 1) * gsDenomE E Q k) ^ Q).natDegree ≤
          Q * ((Q - 1) * (gsDenomP E Q k).natDegree + (gsDenomE E Q k).natDegree) := by
        calc _ ≤ Q * (gsDenomP E Q k ^ (Q - 1) * gsDenomE E Q k).natDegree :=
              Polynomial.natDegree_pow_le
          _ ≤ Q * ((gsDenomP E Q k ^ (Q - 1)).natDegree + (gsDenomE E Q k).natDegree) :=
              Nat.mul_le_mul_left Q Polynomial.natDegree_mul_le
          _ ≤ Q * ((Q - 1) * (gsDenomP E Q k).natDegree + (gsDenomE E Q k).natDegree) :=
              Nat.mul_le_mul_left Q (Nat.add_le_add_right Polynomial.natDegree_pow_le _)
      have hpow : Q ^ (2 * k + 2) = Q * Q ^ (2 * k + 1) := by rw [pow_succ']
      have hpow2 : Q ^ (2 * (k + 1) + 2) = Q * Q * Q ^ (2 * k + 2) := by
        rw [show 2 * (k + 1) + 2 = (2 * k + 2) + 2 by omega, pow_add]
        ring
      have hinner : (Q - 1) * Q ^ (2 * k + 1) + Q ^ (2 * k + 2) ≤ (2 * Q - 1) * Q ^ (2 * k + 1) :=
        by
        rw [hpow]
        have h1Q : 1 ≤ Q := by omega
        have h12Q : 1 ≤ 2 * Q := by omega
        zify [h1Q, h12Q]
        ring_nf
        exact le_rfl
      have h2Q : 2 * Q - 1 ≤ Q * Q := by
        have hmul : 2 * Q ≤ Q * Q := by nlinarith
        omega
      calc ((gsDenomP E Q k ^ (Q - 1) * gsDenomE E Q k) ^ Q).natDegree
          ≤ Q * ((Q - 1) * (gsDenomP E Q k).natDegree + (gsDenomE E Q k).natDegree) := h1
        _ ≤ Q * ((Q - 1) * Q ^ (2 * k + 1) + Q ^ (2 * k + 2)) :=
            Nat.mul_le_mul_left Q (Nat.add_le_add (Nat.mul_le_mul_left _ hp) he)
        _ ≤ Q * ((2 * Q - 1) * Q ^ (2 * k + 1)) := Nat.mul_le_mul_left Q hinner
        _ = (2 * Q - 1) * Q ^ (2 * k + 2) := by rw [hpow]; ring
        _ ≤ Q * Q * Q ^ (2 * k + 2) := Nat.mul_le_mul_right _ h2Q
        _ = Q ^ (2 * (k + 1) + 2) := hpow2.symm

/-- Both `gsDenomP E Q k` and `gsDenomE E Q k` divide a power of `X ^ Q + X` whenever `1 < Q`. -/
theorem gsDenom_dvd_pow_X_pow_Q_add_X {E : Type*} [CommRing E] {Q : ℕ} (hQ : 1 < Q) :
    ∀ k : ℕ, (∃ M : ℕ, gsDenomP E Q k ∣ (X ^ Q + X) ^ M) ∧
      (∃ M : ℕ, gsDenomE E Q k ∣ (X ^ Q + X) ^ M)
  | 0 => by
    have hQ1 : Q = (Q - 1) + 1 := by omega
    have hXQ : (X : E[X]) ^ Q = X ^ (Q - 1) * X := by rw [← pow_succ, ← hQ1]
    have hfac : (X ^ Q + X : E[X]) = X * (X ^ (Q - 1) + 1) := by rw [hXQ]; ring
    refine ⟨⟨1, by rw [pow_one, gsDenomP_zero, hfac]; exact dvd_mul_left _ _⟩,
      ⟨Q, by rw [gsDenomE_zero, hfac, mul_pow]; exact dvd_mul_right _ _⟩⟩
  | k + 1 => by
    obtain ⟨⟨Mp, hMp⟩, ⟨Me, hMe⟩⟩ := gsDenom_dvd_pow_X_pow_Q_add_X (E := E) hQ k
    refine ⟨⟨2 * Mp + Me, ?_⟩, ⟨Q * ((Q - 1) * Mp + Me), ?_⟩⟩
    · rw [gsDenomP_succ, pow_add, mul_comm 2 Mp, pow_mul]
      exact mul_dvd_mul (pow_dvd_pow_of_dvd hMp 2) hMe
    · rw [gsDenomE_succ, mul_comm Q, pow_mul]
      refine pow_dvd_pow_of_dvd ?_ Q
      rw [pow_add, mul_comm (Q - 1), pow_mul]
      exact mul_dvd_mul (pow_dvd_pow_of_dvd hMp (Q - 1)) hMe

/-- Both `gsDenomP E Q k` and `gsDenomE E Q k` are monic polynomials whenever `1 < Q`. -/
theorem gsDenom_monic {E : Type*} [CommRing E] {Q : ℕ} (hQ : 1 < Q) :
    ∀ k : ℕ, (gsDenomP E Q k).Monic ∧ (gsDenomE E Q k).Monic
  | 0 => by
    refine ⟨?_, by rw [gsDenomE_zero]; exact Polynomial.monic_X_pow Q⟩
    rw [gsDenomP_zero]
    by_cases hnt : Nontrivial E
    · exact Polynomial.monic_X_pow_add (by
        rw [Polynomial.degree_one]
        exact_mod_cast (by omega : 0 < Q - 1))
    · rw [not_nontrivial_iff_subsingleton] at hnt
      exact Subsingleton.elim _ _
  | k + 1 => by
    obtain ⟨hp, he⟩ := gsDenom_monic (E := E) hQ k
    exact ⟨(hp.pow 2).mul he, ((hp.pow (Q - 1)).mul he).pow Q⟩

end DenominatorRecurrence

/-! ### 3. Opaque-Base One-Step Artin–Schreier Order Lifting -/

section OneStepLifting

/-- Explicit one-step multiplication tensor lifting `T₀` along
`u ^ Q + p ^ (Q - 1) * u = p ^ (Q - 1) * g₀`. Indices in `Fin (Q * D)` encode `(q, α)` as
`q * D + α`. -/
@[expose]
noncomputable def gsStepTensor {E : Type*} [CommRing E] {Q D : ℕ}
    (T₀ : Fin D → Fin D → Fin D → E[X]) (p : E[X]) (g₀ : Fin D → E[X]) :
    Fin (Q * D) → Fin (Q * D) → Fin (Q * D) → E[X] :=
  fun i j k ↦
    if hD : D = 0 then 0
    else
      have hDpos : 0 < D := Nat.pos_of_ne_zero hD
      let qi := i.val / D
      let α : Fin D := ⟨i.val % D, Nat.mod_lt _ hDpos⟩
      let qj := j.val / D
      let β : Fin D := ⟨j.val % D, Nat.mod_lt _ hDpos⟩
      let qk := k.val / D
      let γ : Fin D := ⟨k.val % D, Nat.mod_lt _ hDpos⟩
      if qi + qj < Q then
        if qk = qi + qj then T₀ α β γ else 0
      else
        let r := qi + qj - Q
        if qk = r + 1 then -(p ^ (Q - 1)) * T₀ α β γ
        else if qk = r then
          p ^ (Q - 1) * ∑ δ : Fin D, ∑ η : Fin D, g₀ δ * T₀ α β η * T₀ δ η γ
        else 0

/-- Explicit formula for `gsStepTensor` when `0 < D`. -/
theorem gsStepTensor_apply_of_pos {E : Type*} [CommRing E] {Q D : ℕ} (hDpos : 0 < D)
    (T₀ : Fin D → Fin D → Fin D → E[X]) (p : E[X]) (g₀ : Fin D → E[X])
    (i j k : Fin (Q * D)) :
    gsStepTensor (Q := Q) T₀ p g₀ i j k =
      let α : Fin D := ⟨i.val % D, Nat.mod_lt _ hDpos⟩
      let β : Fin D := ⟨j.val % D, Nat.mod_lt _ hDpos⟩
      let γ : Fin D := ⟨k.val % D, Nat.mod_lt _ hDpos⟩
      if i.val / D + j.val / D < Q then
        if k.val / D = i.val / D + j.val / D then T₀ α β γ else 0
      else if k.val / D = i.val / D + j.val / D - Q + 1 then -(p ^ (Q - 1)) * T₀ α β γ
      else if k.val / D = i.val / D + j.val / D - Q then
        p ^ (Q - 1) * ∑ δ : Fin D, ∑ η : Fin D, g₀ δ * T₀ α β η * T₀ δ η γ
      else 0 := by
  simp [gsStepTensor, hDpos.ne']

/-- **Opaque-base one-step order lifting:** given an order basis `(v₀, T₀)` of `F₀ / E(X)` and an
Artin–Schreier generator `u ∈ K` of degree `Q` over `F₀` satisfying
`u ^ Q + p ^ (Q - 1) * u = p ^ (Q - 1) * ∑ g₀(δ) v₀(δ)`, the product basis
`v₁(q * D + α) = u ^ q * v₀(α)` is an `E[X]`-order basis with multiplication tensor
`gsStepTensor T₀ p g₀` and exact discriminant identity
`discPoly T₁ = ± p ^ ((Q - 1) * (Q * D)) * (discPoly T₀) ^ Q`. -/
theorem gsOneStep_orderBasis {E F₀ K : Type*} [Field E] [Fintype E] [Field F₀] [Field K]
    [Algebra E F₀] [Algebra E[X] F₀] [Algebra E[X] K]
    [Algebra (RatFunc E) F₀] [Algebra (RatFunc E) K] [Algebra F₀ K]
    [IsScalarTower E[X] (RatFunc E) F₀] [IsScalarTower E[X] (RatFunc E) K]
    [IsScalarTower (RatFunc E) F₀ K] [IsScalarTower E[X] F₀ K]
    [FiniteDimensional F₀ K]
    {Q D : ℕ} (hQ : 1 < Q) (hcard : Fintype.card E = Q ^ 2) (hD : 0 < D)
    {v₀ : Fin D → F₀} {T₀ : Fin D → Fin D → Fin D → E[X]}
    (h₀ : IsOrderBasis (E := E) v₀ T₀)
    (hfin : Module.finrank F₀ K = Q)
    {p : E[X]} {g₀ : Fin D → E[X]} {u : K}
    (hgen : F₀⟮u⟯ = ⊤)
    (hu : u ^ Q + algebraMap E[X] K (p ^ (Q - 1)) * u =
      algebraMap E[X] K (p ^ (Q - 1)) *
        ∑ δ : Fin D, algebraMap E[X] K (g₀ δ) * algebraMap F₀ K (v₀ δ)) :
    let v₁ : Fin (Q * D) → K := fun idx ↦
      u ^ (idx.val / D) * algebraMap F₀ K (v₀ ⟨idx.val % D, Nat.mod_lt _ hD⟩)
    let T₁ := gsStepTensor (Q := Q) T₀ p g₀
    IsOrderBasis (E := E) v₁ T₁ ∧
    (∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      discPoly T₁ = (ε : E[X]) * p ^ ((Q - 1) * (Q * D)) * (discPoly T₀) ^ Q) := by
  intro v₁ T₁
  have : FiniteDimensional (RatFunc E) F₀ := Module.Finite.of_basis h₀.ratFuncBasis
  have : FiniteDimensional (RatFunc E) K := Module.Finite.trans F₀ K
  -- Step 1: Relative power basis `{1, u, ..., u ^ (Q - 1)}` of `K / F₀`.
  have hu_int_F₀ : IsIntegral F₀ u := IsIntegral.of_finite F₀ u
  have hmin_deg : (minpoly F₀ u).natDegree = Q := by
    rw [← IntermediateField.adjoin.finrank hu_int_F₀, hgen,
      IntermediateField.topEquiv.toLinearEquiv.finrank_eq, hfin]
  let pb0 : PowerBasis F₀ F₀⟮u⟯ := IntermediateField.adjoin.powerBasis hu_int_F₀
  let eTop : F₀⟮u⟯ ≃ₐ[F₀] K := (IntermediateField.equivOfEq hgen).trans IntermediateField.topEquiv
  let pb : PowerBasis F₀ K := pb0.map eTop
  have hpb_dim : pb.dim = Q := by
    change (minpoly F₀ u).natDegree = Q
    exact hmin_deg
  have hpb_gen : pb.gen = u := by
    change eTop (IntermediateField.AdjoinSimple.gen F₀ u) = u
    rfl
  let b : Module.Basis (Fin Q) F₀ K := pb.basis.reindex (finCongr hpb_dim)
  have hb_eq : ∀ q : Fin Q, b q = u ^ q.val := fun q ↦ by
    simp [b, hpb_gen]
  -- Step 2: Product index bijection `eIdx : Fin (Q * D) ≃ Fin Q × Fin D` and `E(X)`-basis `v₁`.
  let eIdx : Fin (Q * D) ≃ Fin Q × Fin D :=
    { toFun := fun idx ↦ (⟨idx.val / D, Nat.div_lt_of_lt_mul (mul_comm Q D ▸ idx.isLt)⟩,
        ⟨idx.val % D, Nat.mod_lt _ hD⟩)
      invFun := fun pair ↦ ⟨pair.fst.val * D + pair.snd.val, by
        have h1 := pair.fst.isLt
        have h2 := pair.snd.isLt
        calc pair.fst.val * D + pair.snd.val < pair.fst.val * D + D := by omega
          _ = (pair.fst.val + 1) * D := by ring
          _ ≤ Q * D := Nat.mul_le_mul_right D h1⟩
      left_inv := fun idx ↦ Fin.ext (by
        dsimp only
        rw [mul_comm, Nat.div_add_mod])
      right_inv := fun ⟨q, α⟩ ↦ by
        ext
        · dsimp only
          rw [mul_comm q.val D, Nat.mul_add_div hD, Nat.div_eq_of_lt α.isLt, add_zero]
        · dsimp only
          rw [mul_comm q.val D, Nat.mul_add_mod, Nat.mod_eq_of_lt α.isLt] }
  let bProd : Module.Basis (Fin Q × Fin D) (RatFunc E) K :=
    (h₀.ratFuncBasis.smulTower b).reindex (Equiv.prodComm (Fin D) (Fin Q))
  have hbProd_eq : ∀ pair : Fin Q × Fin D,
      bProd pair = u ^ pair.fst.val * algebraMap F₀ K (v₀ pair.snd) := by
    intro ⟨q, α⟩
    simp only [bProd, Module.Basis.reindex_apply, Equiv.prodComm_symm, Equiv.prodComm_apply,
      Prod.swap_prod_mk, Module.Basis.smulTower_apply, IsOrderBasis.ratFuncBasis_apply, hb_eq,
      Algebra.smul_def, mul_comm]
  have hv₁_eq_bProd : ∀ idx : Fin (Q * D), v₁ idx = bProd (eIdx idx) := fun idx ↦ by
    rw [hbProd_eq]
    rfl
  have hli₁ : LinearIndependent (RatFunc E) v₁ := by
    have hli_prod := (bProd.reindex eIdx.symm).linearIndependent
    convert hli_prod using 1
    funext idx
    simp only [hv₁_eq_bProd, Module.Basis.reindex_apply, Equiv.symm_symm]
  have hsp₁ : Submodule.span (RatFunc E) (Set.range v₁) = ⊤ := by
    have hrange : Set.range v₁ = Set.range (bProd.reindex eIdx.symm) := by
      ext z
      simp only [Set.mem_range, hv₁_eq_bProd, Module.Basis.reindex_apply, Equiv.symm_symm]
    rw [hrange]
    exact (bProd.reindex eIdx.symm).span_eq
  -- Step 3: Integrality of `u` and `v₁` over `E[X]`.
  have hu_int : u ∈ integralClosure E[X] K := by
    let g_val : K := ∑ δ : Fin D, algebraMap E[X] K (g₀ δ) * algebraMap F₀ K (v₀ δ)
    have hg_int : g_val ∈ integralClosure E[X] K :=
      Subalgebra.sum_mem _ fun δ _ ↦
        mul_mem (algebraMap_mem _ (g₀ δ))
          (IsIntegral.map (IsScalarTower.toAlgHom E[X] F₀ K) (h₀.mem_integralClosure δ))
    let Aint := integralClosure E[X] K
    let f : Aint[X] :=
      X ^ Q + (C ⟨algebraMap E[X] K (p ^ (Q - 1)), algebraMap_mem Aint _⟩ * X -
        C ⟨algebraMap E[X] K (p ^ (Q - 1)) * g_val, mul_mem (algebraMap_mem Aint _) hg_int⟩)
    have hf_mon : f.Monic := by
      refine Polynomial.monic_X_pow_add ?_
      refine (Polynomial.degree_sub_le _ _).trans_lt (max_lt ?_ ?_)
      · exact (Polynomial.degree_C_mul_X_le _).trans_lt (by exact_mod_cast hQ)
      · exact Polynomial.degree_C_le.trans_lt (by exact_mod_cast (by omega : 0 < Q))
    have hf_root : Polynomial.aeval u f = 0 := by
      simp only [f, map_sub, map_add, map_pow, map_mul, Polynomial.aeval_X, Polynomial.aeval_C]
      have hcoe : ∀ y : Aint, algebraMap Aint K y = (y : K) := fun _ ↦ rfl
      simp only [hcoe, ← map_pow]
      linear_combination hu
    have hu_over_int : IsIntegral Aint u := ⟨f, hf_mon, hf_root⟩
    have : Algebra.IsIntegral E[X] Aint :=
      ⟨fun y ↦ (isIntegral_algHom_iff Aint.val Subtype.val_injective).mp
        (show IsIntegral E[X] (y : K) from y.property)⟩
    exact isIntegral_trans u hu_over_int
  have hv₁_int : ∀ idx : Fin (Q * D), v₁ idx ∈ integralClosure E[X] K := fun idx ↦
    mul_mem (pow_mem hu_int _)
      (IsIntegral.map (IsScalarTower.toAlgHom E[X] F₀ K) (h₀.mem_integralClosure _))
  -- Step 4: Exact multiplication table `v₁ i * v₁ j = ∑ k, T₁ i j k * v₁ k`.
  have hmul₁ : ∀ i j : Fin (Q * D),
      v₁ i * v₁ j = ∑ k : Fin (Q * D), algebraMap E[X] K (T₁ i j k) * v₁ k := by
    intro i j
    set qi := i.val / D
    set α : Fin D := ⟨i.val % D, Nat.mod_lt _ hD⟩
    set qj := j.val / D
    set β : Fin D := ⟨j.val % D, Nat.mod_lt _ hD⟩
    have hqi : qi < Q := Nat.div_lt_of_lt_mul (mul_comm Q D ▸ i.isLt)
    have hqj : qj < Q := Nat.div_lt_of_lt_mul (mul_comm Q D ▸ j.isLt)
    have hsum_e : ∑ k : Fin (Q * D), algebraMap E[X] K (T₁ i j k) * v₁ k =
        ∑ qk : Fin Q, ∑ γ : Fin D,
          algebraMap E[X] K (T₁ i j (eIdx.symm (qk, γ))) *
            (u ^ qk.val * algebraMap F₀ K (v₀ γ)) := by
      rw [← Fintype.sum_prod_type']
      refine Fintype.sum_equiv eIdx
        (fun k ↦ algebraMap E[X] K (T₁ i j k) * v₁ k)
        (fun pair ↦ algebraMap E[X] K (T₁ i j (eIdx.symm pair)) *
          (u ^ pair.fst.val * algebraMap F₀ K (v₀ pair.snd))) fun k ↦ ?_
      rw [eIdx.symm_apply_apply]
      rfl
    rw [hsum_e]
    have hT₁_at : ∀ (qk : Fin Q) (γ : Fin D),
        T₁ i j (eIdx.symm (qk, γ)) =
          if qi + qj < Q then
            if qk.val = qi + qj then T₀ α β γ else 0
          else
            let r := qi + qj - Q
            if qk.val = r + 1 then -(p ^ (Q - 1)) * T₀ α β γ
            else if qk.val = r then
              p ^ (Q - 1) * ∑ δ : Fin D, ∑ η : Fin D, g₀ δ * T₀ α β η * T₀ δ η γ
            else 0 := by
      intro qk γ
      have hdiv : (eIdx.symm (qk, γ)).val / D = qk.val :=
        congrArg Fin.val (congrArg Prod.fst (eIdx.apply_symm_apply (qk, γ)))
      have hmod : (⟨(eIdx.symm (qk, γ)).val % D, Nat.mod_lt _ hD⟩ : Fin D) = γ :=
        congrArg Prod.snd (eIdx.apply_symm_apply (qk, γ))
      simp only [T₁, gsStepTensor, hD.ne', ↓reduceDIte, hdiv, hmod]
      rfl
    have hv0_mul : algebraMap F₀ K (v₀ α) * algebraMap F₀ K (v₀ β) =
        ∑ γ : Fin D, algebraMap E[X] K (T₀ α β γ) * algebraMap F₀ K (v₀ γ) := by
      rw [← map_mul, h₀.mul_eq α β, map_sum]
      refine Finset.sum_congr rfl fun γ _ ↦ by
        rw [map_mul, ← IsScalarTower.algebraMap_apply E[X] F₀ K]
    have hlhs : v₁ i * v₁ j = u ^ (qi + qj) * (algebraMap F₀ K (v₀ α) * algebraMap F₀ K (v₀ β)) :=
      by dsimp only [v₁]; rw [pow_add]; ring
    rw [hlhs]
    by_cases hlt : qi + qj < Q
    · rw [hv0_mul, Finset.mul_sum]
      symm
      rw [Finset.sum_eq_single ⟨qi + qj, hlt⟩]
      · refine Finset.sum_congr rfl fun γ _ ↦ ?_
        rw [hT₁_at, ite_eq_left hlt, ite_eq_left rfl]
        ring
      · intro qk _ hne
        refine Finset.sum_eq_zero fun γ _ ↦ ?_
        rw [hT₁_at, ite_eq_left hlt, ite_eq_right (fun hEq ↦ hne (Fin.ext hEq)), map_zero,
          zero_mul]
      · intro hnot
        exact absurd (Finset.mem_univ _) hnot
    · set r := qi + qj - Q
      have hr1 : r + 1 < Q := by omega
      have hr0 : r < Q := by omega
      have huQ : u ^ Q = -(algebraMap E[X] K (p ^ (Q - 1))) * u +
          algebraMap E[X] K (p ^ (Q - 1)) *
            ∑ δ : Fin D, algebraMap E[X] K (g₀ δ) * algebraMap F₀ K (v₀ δ) := by
        linear_combination hu
      have hu_exp : u ^ (qi + qj) = u ^ Q * u ^ r := by
        rw [← pow_add, show Q + r = qi + qj by omega]
      have hterm_g : (∑ δ : Fin D, algebraMap E[X] K (g₀ δ) * algebraMap F₀ K (v₀ δ)) *
          (algebraMap F₀ K (v₀ α) * algebraMap F₀ K (v₀ β)) =
          ∑ γ : Fin D, algebraMap E[X] K
            (∑ δ : Fin D, ∑ η : Fin D, g₀ δ * T₀ α β η * T₀ δ η γ) * algebraMap F₀ K (v₀ γ) := by
        rw [hv0_mul, Finset.sum_mul]
        calc ∑ δ : Fin D, (algebraMap E[X] K (g₀ δ) * algebraMap F₀ K (v₀ δ)) *
                ∑ η : Fin D, algebraMap E[X] K (T₀ α β η) * algebraMap F₀ K (v₀ η)
            = ∑ δ : Fin D, ∑ η : Fin D, ∑ γ : Fin D,
                algebraMap E[X] K (g₀ δ * T₀ α β η * T₀ δ η γ) * algebraMap F₀ K (v₀ γ) := by
              refine Finset.sum_congr rfl fun δ _ ↦ ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun η _ ↦ ?_
              have hprod : (algebraMap E[X] K (g₀ δ) * algebraMap F₀ K (v₀ δ)) *
                  (algebraMap E[X] K (T₀ α β η) * algebraMap F₀ K (v₀ η)) =
                  algebraMap E[X] K (g₀ δ * T₀ α β η) *
                    (algebraMap F₀ K (v₀ δ) * algebraMap F₀ K (v₀ η)) := by rw [map_mul]; ring
              rw [hprod, ← map_mul, h₀.mul_eq δ η, map_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun γ _ ↦ by
                rw [map_mul (algebraMap F₀ K), ← IsScalarTower.algebraMap_apply E[X] F₀ K,
                  map_mul, map_mul, map_mul]
                ring
          _ = ∑ γ : Fin D, ∑ δ : Fin D, ∑ η : Fin D,
                algebraMap E[X] K (g₀ δ * T₀ α β η * T₀ δ η γ) * algebraMap F₀ K (v₀ γ) := by
              conv_lhs => arg 2; ext δ; rw [Finset.sum_comm]
              rw [Finset.sum_comm]
          _ = _ := by
              refine Finset.sum_congr rfl fun γ _ ↦ ?_
              simp_rw [map_sum, Finset.sum_mul]
      have hlhs2 : u ^ (qi + qj) * (algebraMap F₀ K (v₀ α) * algebraMap F₀ K (v₀ β)) =
          (∑ γ : Fin D, algebraMap E[X] K (-(p ^ (Q - 1)) * T₀ α β γ) *
              (u ^ (r + 1) * algebraMap F₀ K (v₀ γ))) +
          (∑ γ : Fin D, algebraMap E[X] K
              (p ^ (Q - 1) * ∑ δ : Fin D, ∑ η : Fin D, g₀ δ * T₀ α β η * T₀ δ η γ) *
              (u ^ r * algebraMap F₀ K (v₀ γ))) := by
        rw [hu_exp, huQ, add_mul, add_mul]
        congr 1
        · rw [hv0_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun γ _ ↦ by
            rw [map_mul, map_neg, pow_succ']
            ring
        · have hrearr :
              (algebraMap E[X] K (p ^ (Q - 1)) *
                ∑ δ : Fin D, algebraMap E[X] K (g₀ δ) * algebraMap F₀ K (v₀ δ)) * u ^ r *
                (algebraMap F₀ K (v₀ α) * algebraMap F₀ K (v₀ β)) =
                algebraMap E[X] K (p ^ (Q - 1)) * u ^ r *
                  ((∑ δ : Fin D, algebraMap E[X] K (g₀ δ) * algebraMap F₀ K (v₀ δ)) *
                    (algebraMap F₀ K (v₀ α) * algebraMap F₀ K (v₀ β))) := by ring
          rw [hrearr, hterm_g, Finset.mul_sum]
          refine Finset.sum_congr rfl fun γ _ ↦ by rw [map_mul]; ring
      rw [hlhs2]
      symm
      have hne_r : (⟨r + 1, hr1⟩ : Fin Q) ≠ ⟨r, hr0⟩ := by
        intro hEq
        have hval := congrArg Fin.val hEq
        dsimp at hval
        omega
      have hsum_two : ∀ f : Fin Q → K,
          (∀ qk : Fin Q, qk ≠ ⟨r + 1, hr1⟩ → qk ≠ ⟨r, hr0⟩ → f qk = 0) →
          ∑ qk : Fin Q, f qk = f ⟨r + 1, hr1⟩ + f ⟨r, hr0⟩ := by
        intro f hf
        rw [← Finset.sum_subset (show ({⟨r + 1, hr1⟩, ⟨r, hr0⟩} : Finset (Fin Q)) ⊆ Finset.univ
            from Finset.subset_univ _)]
        · rw [Finset.sum_pair hne_r]
        · intro qk _ hnot
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
          exact hf qk hnot.1 hnot.2
      rw [hsum_two]
      · congr 1
        · refine Finset.sum_congr rfl fun γ _ ↦ ?_
          rw [hT₁_at, ite_eq_right hlt, ite_eq_left rfl]
        · refine Finset.sum_congr rfl fun γ _ ↦ ?_
          rw [hT₁_at, ite_eq_right hlt, ite_eq_right (by omega : r ≠ r + 1), ite_eq_left rfl]
      · intro qk h1 h2
        refine Finset.sum_eq_zero fun γ _ ↦ ?_
        have h1' : qk.val ≠ r + 1 := fun hEq ↦ h1 (Fin.ext hEq)
        have h2' : qk.val ≠ r := fun hEq ↦ h2 (Fin.ext hEq)
        rw [hT₁_at, ite_eq_right hlt, ite_eq_right h1', ite_eq_right h2', map_zero, zero_mul]
  -- Step 5: `1 ∈ span E[X] (range v₁)`.
  have h1_mem₁ : (1 : K) ∈ Submodule.span E[X] (Set.range v₁) := by
    obtain ⟨c, hc⟩ := h₀.mem_orderSubalgebra_iff_exists_poly.mp (one_mem h₀.orderSubalgebra)
    have hcK := congrArg (algebraMap F₀ K) hc
    rw [map_one, map_sum] at hcK
    rw [hcK]
    let zQ : Fin Q := ⟨0, by omega⟩
    refine Submodule.sum_mem _ fun α _ ↦ ?_
    have hv_idx : v₁ (eIdx.symm (zQ, α)) = algebraMap F₀ K (v₀ α) := by
      rw [hv₁_eq_bProd, eIdx.apply_symm_apply, hbProd_eq]
      simp [zQ]
    rw [map_mul, ← IsScalarTower.algebraMap_apply E[X] F₀ K, ← hv_idx, ← Algebra.smul_def]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨eIdx.symm (zQ, α), rfl⟩)
  have hbasis₁ : IsOrderBasis (E := E) v₁ T₁ := ⟨hli₁, hsp₁, hv₁_int, hmul₁, h1_mem₁⟩
  -- Step 6: Block upper-triangular discriminant identity via companion traces.
  refine ⟨hbasis₁, ?_⟩
  have hQ_zero : (Q : F₀) = 0 := by
    obtain ⟨ℓ, k, _, hk, hchar, hQ_eq⟩ := exists_prime_pow_of_card_eq_sq hQ hcard
    have hQE : (Q : E) = 0 := by
      rw [hQ_eq, Nat.cast_pow, CharP.cast_eq_zero E ℓ, zero_pow hk.ne']
    rw [← map_natCast (algebraMap E F₀) Q, hQE, map_zero]
  let G₁ : Matrix (Fin (Q * D)) (Fin (Q * D)) (RatFunc E) :=
    Matrix.of fun i j ↦ Algebra.trace (RatFunc E) K (v₁ i * v₁ j)
  let G₀ : Matrix (Fin D) (Fin D) (RatFunc E) :=
    Matrix.of fun α β ↦ Algebra.trace (RatFunc E) F₀ (v₀ α * v₀ β)
  have hG₁_det : algebraMap E[X] (RatFunc E) (discPoly T₁) = G₁.det := by
    rw [map_discPoly]
    congr 1
    ext i j
    exact (hbasis₁.trace_mul_eq_gramPoly i j).symm
  have hG₀_det : algebraMap E[X] (RatFunc E) (discPoly T₀) = G₀.det := by
    rw [map_discPoly]
    congr 1
    ext α β
    exact (h₀.trace_mul_eq_gramPoly α β).symm
  let M : Matrix (Fin Q × Fin D) (Fin Q × Fin D) (RatFunc E) := Matrix.reindex eIdx eIdx G₁
  let revRow : Equiv.Perm (Fin Q × Fin D) := Equiv.prodCongr (Fin.revPerm (n := Q)) (Equiv.refl _)
  let M' : Matrix (Fin Q × Fin D) (Fin Q × Fin D) (RatFunc E) := M.submatrix revRow id
  have hdet_M : G₁.det = M.det := (Matrix.det_reindex_self eIdx G₁).symm
  have hdet_M' : M'.det = (Equiv.Perm.sign revRow : RatFunc E) * M.det :=
    Matrix.det_permute revRow M
  have hu_F₀ : u ^ Q = (-(algebraMap E[X] F₀ (p ^ (Q - 1)))) • u +
      algebraMap F₀ K (algebraMap E[X] F₀ (p ^ (Q - 1)) *
        ∑ δ : Fin D, algebraMap E[X] F₀ (g₀ δ) * v₀ δ) := by
    rw [Algebra.smul_def, map_neg, ← IsScalarTower.algebraMap_apply E[X] F₀ K,
      map_mul, ← IsScalarTower.algebraMap_apply E[X] F₀ K, map_sum]
    have hsum_eq : ∑ δ : Fin D, algebraMap F₀ K (algebraMap E[X] F₀ (g₀ δ) * v₀ δ) =
        ∑ δ : Fin D, algebraMap E[X] K (g₀ δ) * algebraMap F₀ K (v₀ δ) :=
      Finset.sum_congr rfl fun δ _ ↦ by
        rw [map_mul, ← IsScalarTower.algebraMap_apply E[X] F₀ K]
    rw [hsum_eq]
    linear_combination hu
  have hM_entry : ∀ (qi qj : Fin Q) (α β : Fin D),
      M (qi, α) (qj, β) = Algebra.trace (RatFunc E) F₀
        (v₀ α * v₀ β * Algebra.trace F₀ K (u ^ (qi.val + qj.val))) := by
    intro qi qj α β
    simp only [M, Matrix.reindex_apply, Matrix.submatrix_apply, G₁, Matrix.of_apply,
      hv₁_eq_bProd, eIdx.apply_symm_apply, hbProd_eq]
    rw [← Algebra.trace_trace (R := RatFunc E) (S := F₀) (T := K)]
    congr 1
    have hmul_eq : u ^ qi.val * algebraMap F₀ K (v₀ α) * (u ^ qj.val * algebraMap F₀ K (v₀ β)) =
        (v₀ α * v₀ β) • u ^ (qi.val + qj.val) := by
      rw [Algebra.smul_def, map_mul, pow_add]
      ring
    rw [hmul_eq, map_smul, smul_eq_mul]
  have hM'_upper : ∀ (i j : Fin Q) (α β : Fin D), j < i → M' (i, α) (j, β) = 0 := by
    intro i j α β hij
    change M (i.rev, α) (j, β) = 0
    rw [hM_entry]
    have hlt : i.rev.val + j.val < Q - 1 := by
      simp only [Fin.val_rev]
      omega
    rw [PaperLib.FieldTheory.trace_pow_artinSchreier_eq hQ hQ_zero hu_F₀ b hb_eq
        (i.rev.val + j.val) (by omega),
      ite_eq_right (by omega), mul_zero, map_zero]
  let a_rf : RatFunc E := algebraMap E[X] (RatFunc E) (p ^ (Q - 1))
  have hM'_diag : ∀ (i : Fin Q) (α β : Fin D), M' (i, α) (i, β) = (a_rf • G₀) α β := by
    intro i α β
    change M (i.rev, α) (i, β) = a_rf * G₀ α β
    rw [hM_entry]
    have heq : i.rev.val + i.val = Q - 1 := by
      simp only [Fin.val_rev]
      omega
    rw [PaperLib.FieldTheory.trace_pow_artinSchreier_eq hQ hQ_zero hu_F₀ b hb_eq
        (i.rev.val + i.val) (by omega),
      ite_eq_left heq]
    have hsmul : v₀ α * v₀ β * algebraMap E[X] F₀ (p ^ (Q - 1)) = a_rf • (v₀ α * v₀ β) := by
      rw [Algebra.smul_def, ← IsScalarTower.algebraMap_apply E[X] (RatFunc E) F₀]
      ring
    rw [hsmul, map_smul, smul_eq_mul]
    rfl
  have hdet_M'_eq : M'.det = (a_rf • G₀).det ^ Q :=
    PaperLib.Matrix.det_block_upperTriangular_const_diag (a_rf • G₀) Q M' hM'_upper hM'_diag
  have hdet_aG₀ : (a_rf • G₀).det = a_rf ^ D * G₀.det := by
    rw [Matrix.det_smul, Fintype.card_fin]
  let ε : ℤ := (Equiv.Perm.sign revRow : ℤ)
  have hε_pm : ε = 1 ∨ ε = -1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign revRow) with h1 | h1 <;> simp [ε, h1]
  have hε_sq : (ε : RatFunc E) * (ε : RatFunc E) = 1 := by
    rcases hε_pm with h1 | h1 <;> simp [h1]
  refine ⟨ε, hε_pm, FaithfulSMul.algebraMap_injective E[X] (RatFunc E) ?_⟩
  rw [hG₁_det, hdet_M, map_mul, map_mul, map_intCast, map_pow, map_pow, hG₀_det]
  have hsign_eq : (Equiv.Perm.sign revRow : RatFunc E) = (ε : RatFunc E) := rfl
  have hM_solve : M.det = (ε : RatFunc E) * M'.det := by
    rw [hdet_M', hsign_eq, ← mul_assoc, hε_sq, one_mul]
  rw [hM_solve, hdet_M'_eq, hdet_aG₀, mul_pow, ← pow_mul]
  have ha_pow : a_rf ^ (D * Q) = algebraMap E[X] (RatFunc E) p ^ ((Q - 1) * (Q * D)) := by
    simp only [a_rf, map_pow, ← pow_mul]
    congr 1
    ring
  rw [ha_pow]
  ring

end OneStepLifting

end PaperLib.FieldTheory
