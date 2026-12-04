/-
Copyright (c) 2026 Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers contributors
-/
module

public import Mathlib.LinearAlgebra.PiTensorProduct.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import PaperLib.AlgebraicGeometry.Cohomology.Etale.ProjLinePoincare
public import PaperLib.AlgebraicGeometry.Cohomology.Etale.TestRingAcyclicity
public import PaperLib.AlgebraicGeometry.Cohomology.Etale.CurveFrobeniusTrace
public import PaperLib.AlgebraicGeometry.Cohomology.Etale.CurveTatePurity
public import PaperLib.AlgebraicGeometry.Cohomology.Etale.EllAdicKunneth
public import PaperLib.AlgebraicGeometry.Cohomology.Etale.PoincareCupAlgebra
public import PaperLib.AlgebraicGeometry.Cohomology.Etale.SchemeLefschetzTransfer

import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.RingTheory.RingHom.Etale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Foundations for the Hard-Lefschetz-Free Weil I Étale Reduction Core

Under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), this module provides the
purity-predicate bridges, Noetherian-free charted fiber-product permanence, and Künneth
tensor-power injectivity underlying Deligne's 1974 *Weil I* reduction on
`PaperLib.ArithmeticGeometry.ellAdicCohom`:

1. **Purity-predicate bridges & charpoly transfer calculus (§1)**: exact equivalences between
   `IsPureOfWeight`, `IsPureWeightEnd`, `IsIotaPunctuallyPure`, and `IsEndPureOfWeight`; exact
   Frobenius power descent (`isPureOfWeight_charpoly_pow_iff`), arithmetic/geometric Frobenius
   inversion (`isPureOfWeight_charpoly_inv_iff`), short-exact-sequence stability
   (`isPureOfWeight_charpoly_of_shortExact`), and subquotient / lift-independence / `q = 1` /
   isomorphism transfer on `ellAdicCohom.galoisAction`
   (`isPureOfWeight_of_ellAdicCohom_subquotient_charpoly`).
2. **Noetherian-free charted fiber products (§2)**: constructs `etaleChartProd` over an arbitrary
   commutative ring `k` (without `[IsNoetherianRing k]`), proves `isCharted_specOver`,
   `isCharted_fiberProdOver`, `isCharted_fiberPowOver`, projective embedding permanence
   (`hasProjEmbedding_fiberProdOver`, `hasProjEmbedding_fiberPowOver`), and relative smoothness
   permanence (`smoothOfRelativeDimension_fiberProdOver`, `smoothOfRelativeDimension_fiberPowOver`).
3. **Künneth power injectivity & `2k → ∞` tensor-power trick (§3)**: constructs the
   Galois-equivariant Künneth tensor-power morphism `ellAdicKunnethFiberPowPos`, proves its
   injectivity (`ellAdicKunneth_fiberPowPos_injective`), fiber-power purity descent
   (`isPureOfWeight_ellAdicCohom_of_fiberPowPos`), and Deligne's `2k → ∞` crude-bound-to-sharp
   upper-bound trick (`norm_le_of_forall_even_fiberPow_crudeBound`).

## References

* P. Deligne, *La conjecture de Weil : I*, Publ. Math. IHÉS **43** (1974), 273–307, §§2, 7,
  doi:10.1007/BF02684373.
* M. Artin, A. Grothendieck, and J.-L. Verdier (eds.), *Théorie des topos et cohomologie étale des
  schémas (SGA 4), Tome 3*, LNM **305**, Springer (1973), Exposés XVII–XVIII,
  doi:10.1007/BFb0070714.
* P. Deligne (ed.), *Cohomologie étale (SGA 4½)*, LNM **569**, Springer (1977),
  doi:10.1007/BFb0091516.
* J. S. Milne, *Étale Cohomology*, Princeton Math. Ser. **33**, Princeton Univ. Press (1980),
  Ch. VI, ISBN 978-0-691-08238-7.
-/

public section
noncomputable section

open CategoryTheory Limits Opposite Polynomial Matrix Module TensorProduct AlgebraicGeometry
open PaperLib PaperLib.AlgebraicGeometry.Cohomology.Etale
open PaperLib.AlgebraicGeometry.Cohomology.Etale.SchemeLefschetzTransfer
open TauCeti.AlgebraicGeometry
open scoped BigOperators TensorProduct LinearAlgebra.Projectivization Topology

namespace PaperLib.AlgebraicGeometry.Cohomology.Etale.EtaleWeilBase

/-! ## Section 1: Purity-Predicate Bridges and Subquotient / Frobenius Charpoly Calculus -/

section PurityBridges

/-- Base-change compatibility of characteristic polynomials under `algebraMap K ℂ`. -/
theorem charpoly_baseChange_eq_map {K V : Type*} [Field K] [Algebra K ℂ] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] (F : Module.End K V) :
    (F.baseChange ℂ).charpoly = F.charpoly.map (algebraMap K ℂ) := by
  let b := Module.finBasis K V
  let bC := b.baseChange ℂ
  rw [← LinearMap.charpoly_toMatrix _ bC, ← LinearMap.charpoly_toMatrix _ b]
  have hmat : LinearMap.toMatrix bC bC (F.baseChange ℂ) =
      (LinearMap.toMatrix b b F).map (algebraMap K ℂ) := by
    ext i j
    rw [LinearMap.toMatrix_apply, Basis.baseChange_apply, LinearMap.baseChange_tmul,
      Basis.baseChange_repr_tmul, Matrix.map_apply, LinearMap.toMatrix_apply,
      Algebra.smul_def, mul_one]
  rw [hmat, Matrix.charpoly_map]

private lemma exists_complex_eigenvector_of_isRoot_charpoly {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] (F : Module.End K V) (ι : K →+* ℂ)
    {α : ℂ} (hα : (F.charpoly.map ι).IsRoot α) :
    let b := Module.finBasis K V
    let B : Matrix (Fin (Module.finrank K V)) (Fin (Module.finrank K V)) ℂ :=
      (LinearMap.toMatrixAlgEquiv b F).map ι
    ∃ v : Fin (Module.finrank K V) → ℂ, v ≠ 0 ∧ B.mulVec v = α • v := by
  let b := Module.finBasis K V; let n := Module.finrank K V
  let M : Matrix (Fin n) (Fin n) K := LinearMap.toMatrixAlgEquiv b F; let B := M.map ι
  have hdet : (Matrix.scalar (Fin n) α - B).det = 0 := by
    rw [Polynomial.IsRoot.def, (LinearMap.charpoly_toMatrix F b).symm,
      show LinearMap.toMatrix b b F = M from rfl, ← Matrix.charpoly_map M ι,
      Matrix.eval_charpoly] at hα
    simpa [B, Matrix.charmatrix] using hα
  obtain ⟨v, hv_ne, hv_eq⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  exact ⟨v, hv_ne,
    (sub_eq_zero.mp (by simpa [Matrix.sub_mulVec, Matrix.scalar_apply] using hv_eq)).symm⟩

/-- Exact equivalence between `IsPureOfWeight` and `IsPureWeightPoly` for integer weights. -/
theorem isPureOfWeight_iff_isPureWeightPoly {K : Type*} [CommRing K] {q : ℕ} {w : ℤ}
    {P : K[X]} {ι : K →+* ℂ} :
    IsPureOfWeight q (w : ℝ) (P.map ι) ↔ IsPureWeightPoly q w P ι := by
  rw [isPureOfWeight_iff_norm_sq_eq]
  exact forall₂_congr fun _ _ ↦ by simp only [Real.rpow_intCast]

/-- Exact equivalence between `IsPureOfWeight` on `F.charpoly.map ι` and `IsPureWeightEnd`. -/
theorem isPureOfWeight_charpoly_iff_isPureWeightEnd {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] {q : ℕ} {w : ℤ} (F : Module.End K V) (ι : K →+* ℂ) :
    IsPureOfWeight q (w : ℝ) (F.charpoly.map ι) ↔ IsPureWeightEnd q w F ι :=
  isPureOfWeight_iff_isPureWeightPoly

/-- Equivalence between `IsPureOfWeight` on `F.charpoly.map (algebraMap K ℂ)` and
`IsIotaPunctuallyPure` on the complex base change `F.baseChange ℂ`. -/
theorem isPureOfWeight_charpoly_iff_isIotaPunctuallyPure {K V : Type*} [Field K] [Algebra K ℂ]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] {q : ℕ} {w : ℤ} (F : Module.End K V) :
    IsPureOfWeight q (w : ℝ) (F.charpoly.map (algebraMap K ℂ)) ↔
      Module.End.IsIotaPunctuallyPure (RingHom.id ℂ) q 1 w (F.baseChange ℂ) := by
  have hcp := charpoly_baseChange_eq_map F
  constructor
  · intro hp α hα
    have hrt : (F.charpoly.map (algebraMap K ℂ)).IsRoot α := by
      rw [← hcp]; exact (Module.End.hasEigenvalue_iff_isRoot_charpoly _ α).mp hα
    simpa [RingHom.id_apply, mul_one] using hp α hrt
  · intro hp α hα
    have heig : Module.End.HasEigenvalue (F.baseChange ℂ) α :=
      (Module.End.hasEigenvalue_iff_isRoot_charpoly _ α).mpr (hcp.symm ▸ hα)
    simpa [RingHom.id_apply, mul_one] using hp α heig

/-- Any finite-dimensional `ℚ_[ℓ]`-endomorphism satisfying `IsEndPureOfWeight q w F` satisfies
`IsPureOfWeight q w` on `F.charpoly.map ι` for every `ι : ℚ_[ℓ] →+* ℂ`. -/
theorem isPureOfWeight_of_isEndPureOfWeight {ℓ : ℕ} [Fact ℓ.Prime] {V : Type*} [AddCommGroup V]
    [Module ℚ_[ℓ] V] [FiniteDimensional ℚ_[ℓ] V] {q : ℕ} {w : ℤ} {F : Module.End ℚ_[ℓ] V}
    (hF : IsEndPureOfWeight q w F) (ι : ℚ_[ℓ] →+* ℂ) :
    IsPureOfWeight q (w : ℝ) (F.charpoly.map ι) := by
  obtain ⟨P, hPpure, hPann⟩ := hF
  intro α hα
  let _ : Algebra ℚ_[ℓ] ℂ := ι.toAlgebra
  have hcp : (F.baseChange ℂ).charpoly = F.charpoly.map ι := charpoly_baseChange_eq_map F
  obtain ⟨v, hv_mem, hv_ne⟩ :=
    ((Module.End.hasEigenvalue_iff_isRoot_charpoly (F.baseChange ℂ) α).mpr
      (hcp.symm ▸ hα)).exists_hasEigenvector
  have hv_eig : (F.baseChange ℂ) v = α • v := Module.End.mem_eigenspace_iff.mp hv_mem
  let bcHom : Module.End ℚ_[ℓ] V →+* Module.End ℂ (ℂ ⊗[ℚ_[ℓ]] V) :=
    { toFun := fun g ↦ g.baseChange ℂ, map_one' := LinearMap.baseChange_id
      map_mul' := fun g₁ g₂ ↦ LinearMap.restrictScalars_injective ℚ_[ℓ] <|
        TensorProduct.ext' fun c x ↦ by
          change (g₁.comp g₂).baseChange ℂ (c ⊗ₜ[ℚ_[ℓ]] x) = _
          simp [LinearMap.baseChange_tmul]
      map_zero' := LinearMap.restrictScalars_injective ℚ_[ℓ] <|
        TensorProduct.ext' fun _ _ ↦ by simp
      map_add' := fun _ _ ↦ LinearMap.restrictScalars_injective ℚ_[ℓ] <|
        TensorProduct.ext' fun _ _ ↦ by simp [LinearMap.baseChange_tmul] }
  have hPannC : Polynomial.aeval (F.baseChange ℂ) (P.map (algebraMap ℚ ℂ)) = 0 := by
    have hrat : (algebraMap ℂ (Module.End ℂ (ℂ ⊗[ℚ_[ℓ]] V))).comp (algebraMap ℚ ℂ) =
        bcHom.comp ((algebraMap ℚ_[ℓ] (Module.End ℚ_[ℓ] V)).comp (algebraMap ℚ ℚ_[ℓ])) :=
      RingHom.ext_rat _ _
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, hrat,
      show F.baseChange ℂ = bcHom F from rfl, ← Polynomial.hom_eval₂ P _ bcHom F,
      ← Polynomial.eval₂_map, ← Polynomial.aeval_def, hPann, map_zero]
  have heval_v : (P.map (algebraMap ℚ ℂ)).eval α • v = 0 := by
    have h0 : Polynomial.aeval (F.baseChange ℂ) (P.map (algebraMap ℚ ℂ)) v = 0 := by
      rw [hPannC, LinearMap.zero_apply]
    have hact : ∀ Q : ℂ[X], Polynomial.aeval (F.baseChange ℂ) Q v = Q.eval α • v := fun Q ↦ by
      induction Q using Polynomial.induction_on' with
      | add p₁ p₂ hp₁ hp₂ =>
        rw [map_add, LinearMap.add_apply, hp₁, hp₂, Polynomial.eval_add, add_smul]
      | monomial n a =>
        rw [Polynomial.aeval_monomial, Polynomial.eval_monomial, Algebra.algebraMap_eq_smul_one]
        have hpow : ∀ m : ℕ, ((F.baseChange ℂ) ^ m) v = (α ^ m) • v := fun m ↦ by
          induction m with
          | zero => simp
          | succ m ih =>
            rw [pow_succ', mul_apply_eq_comp, ih, map_smul, hv_eig, smul_smul, ← pow_succ]
        rw [mul_apply_eq_comp, LinearMap.smul_apply, one_apply_eq_self, hpow n, smul_smul]
    rwa [hact] at h0
  have hrtP : Polynomial.aeval α P = 0 := by
    rw [Polynomial.aeval_def, ← Polynomial.eval_map]
    exact (smul_eq_zero.mp heval_v).resolve_right hv_ne
  exact hPpure.2.2 α hrtP

/-- On any subsingleton space, every endomorphism has charpoly `1` and is pure of any weight. -/
theorem isPureOfWeight_charpoly_of_subsingleton {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] [Subsingleton V] (q : ℕ) (w : ℝ)
    (F : Module.End K V) (ι : K →+* ℂ) :
    IsPureOfWeight q w (F.charpoly.map ι) := by
  have hcp : F.charpoly = 1 := by
    let b := Module.finBasis K V
    have h0 : Module.finrank K V = 0 := Module.finrank_zero_of_subsingleton
    rw [← LinearMap.charpoly_toMatrix F b, Matrix.charpoly]
    have _ : IsEmpty (Fin (Module.finrank K V)) := h0 ▸ Fin.isEmpty
    exact Matrix.det_isEmpty
  rw [hcp, Polynomial.map_one]
  exact isPureOfWeight_one q w

/-- The identity endomorphism is pure of weight `0` for every `q : ℕ`. -/
theorem isPureOfWeight_charpoly_id_zero {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] (q : ℕ) (ι : K →+* ℂ) :
    IsPureOfWeight q 0 ((LinearMap.id : Module.End K V).charpoly.map ι) := by
  intro α hα
  let b := Module.finBasis K V
  have hcp : (LinearMap.id : Module.End K V).charpoly = (X - 1) ^ Module.finrank K V := by
    rw [← LinearMap.charpoly_toMatrix _ b, LinearMap.toMatrix_id, Matrix.charpoly_one,
      Fintype.card_fin]
  rw [hcp, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_one,
    Polynomial.IsRoot, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_one, pow_eq_zero_iff', sub_eq_zero] at hα
  rw [hα.1, norm_one, zero_div, Real.rpow_zero]

/-- At `q = 1`, the identity endomorphism is pure of every weight `w : ℝ`. -/
theorem isPureOfWeight_charpoly_id_of_q_eq_one {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] (w : ℝ) (ι : K →+* ℂ) :
    IsPureOfWeight 1 w ((LinearMap.id : Module.End K V).charpoly.map ι) := by
  intro α hα
  simpa using isPureOfWeight_charpoly_id_zero (V := V) 1 ι α hα

/-- Any finite-order endomorphism (`F ^ k = 1` with `0 < k`) is pure of weight `0`. -/
theorem isPureOfWeight_charpoly_of_pow_eq_one {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] {F : Module.End K V} {k : ℕ} (hk : 0 < k)
    (hpow : F ^ k = 1) (q : ℕ) (ι : K →+* ℂ) :
    IsPureOfWeight q 0 (F.charpoly.map ι) := by
  intro α hα
  let b := Module.finBasis K V; let M := LinearMap.toMatrixAlgEquiv b F; let B := M.map ι
  obtain ⟨v, hv_ne, hBv⟩ := exists_complex_eigenvector_of_isRoot_charpoly F ι hα
  have hBpow : B ^ k = 1 := by
    have hMpow : M ^ k = 1 := by rw [← map_pow, hpow, map_one]
    have h1 := congrArg (Matrix.map · ι) hMpow
    rwa [Matrix.map_pow, Matrix.map_one ι (map_zero ι) (map_one ι)] at h1
  have hBkv : ∀ m : ℕ, (B ^ m).mulVec v = (α ^ m) • v := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hBv, smul_smul,
        pow_succ', mul_comm]
  have hαk : α ^ k = 1 := by
    have h1 := hBkv k; rw [hBpow, Matrix.one_mulVec] at h1
    have hsub : (α ^ k - 1) • v = 0 := by rw [sub_smul, one_smul, ← h1, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hv_ne)
  have hnormk : ‖α‖ ^ k = 1 := by rw [← norm_pow, hαk, norm_one]
  have hnorm : ‖α‖ = 1 := by
    rcases lt_trichotomy ‖α‖ 1 with hlt | heq | hgt
    · exact absurd hnormk (ne_of_lt (pow_lt_one₀ (norm_nonneg α) hlt hk.ne'))
    · exact heq
    · exact absurd hnormk (ne_of_gt (one_lt_pow₀ hgt hk.ne'))
  rw [hnorm, zero_div, Real.rpow_zero]

/-- Exact Frobenius power descent for `IsPureOfWeight`: for `1 ≤ q` and `1 ≤ r`, `F ^ r` is pure
of weight `w` relative to `q ^ r` iff `F` is pure of weight `w` relative to `q`. -/
theorem isPureOfWeight_charpoly_pow_iff {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] (ι : K →+* ℂ) {q r : ℕ} (hq : 1 ≤ q) (hr : 1 ≤ r)
    {w : ℝ} (F : Module.End K V) :
    IsPureOfWeight (q ^ r) w ((F ^ r).charpoly.map ι) ↔
      IsPureOfWeight q w (F.charpoly.map ι) := by
  refine ⟨fun hpow α hα ↦ ?_, fun hpure ↦ (isPureOfWeight_charpoly_pow ι hq F hpure r).2⟩
  let b := Module.finBasis K V; let M := LinearMap.toMatrixAlgEquiv b F; let B := M.map ι
  obtain ⟨v, hv_ne, hBv⟩ := exists_complex_eigenvector_of_isRoot_charpoly F ι hα
  have hBrv : ∀ m : ℕ, (B ^ m).mulVec v = (α ^ m) • v := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hBv, smul_smul,
        pow_succ', mul_comm]
  have hBr_eq : (LinearMap.toMatrix b b (F ^ r)).map ι = B ^ r := by
    have hM : LinearMap.toMatrix b b (F ^ r) = M ^ r := map_pow (LinearMap.toMatrixAlgEquiv b) F r
    rw [hM, Matrix.map_pow]
  have hrt : ((F ^ r).charpoly.map ι).IsRoot (α ^ r) := by
    rw [Polynomial.IsRoot.def, ← LinearMap.charpoly_toMatrix (F ^ r) b, ← Matrix.charpoly_map,
      hBr_eq, Matrix.eval_charpoly]
    exact Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv_ne, by
      simpa [Matrix.charmatrix, Matrix.sub_mulVec, Matrix.scalar_apply] using
        sub_eq_zero.mpr (hBrv r).symm⟩
  have hn := hpow (α ^ r) hrt; have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  rw [norm_pow, Nat.cast_pow, ← Real.rpow_natCast (q : ℝ), ← Real.rpow_mul hq_pos.le,
    mul_comm (r : ℝ), Real.rpow_mul hq_pos.le, Real.rpow_natCast] at hn
  exact (pow_left_inj₀ (norm_nonneg α) (Real.rpow_nonneg hq_pos.le _) (by omega)).mp hn

/-- Exact weight negation under linear automorphism inversion (arithmetic vs geometric Frobenius):
for `e : V ≃ₗ[K] V` and `1 ≤ q`, `e.symm` is pure of weight `-w` iff `e` is pure of weight `w`. -/
theorem isPureOfWeight_charpoly_inv_iff {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] (ι : K →+* ℂ) {q : ℕ} (hq : 1 ≤ q) {w : ℝ}
    (e : V ≃ₗ[K] V) :
    IsPureOfWeight q (-w) (e.symm.toLinearMap.charpoly.map ι) ↔
      IsPureOfWeight q w (e.toLinearMap.charpoly.map ι) := by
  have hdir : ∀ (e₀ : V ≃ₗ[K] V) (w₀ : ℝ),
      IsPureOfWeight q w₀ (e₀.toLinearMap.charpoly.map ι) →
      IsPureOfWeight q (-w₀) (e₀.symm.toLinearMap.charpoly.map ι) := fun e₀ w₀ hp α hα ↦ by
    let b := Module.finBasis K V; let M := LinearMap.toMatrixAlgEquiv b e₀.toLinearMap
    let N := LinearMap.toMatrixAlgEquiv b e₀.symm.toLinearMap; let B := M.map ι; let C := N.map ι
    obtain ⟨v, hv_ne, hCv⟩ := exists_complex_eigenvector_of_isRoot_charpoly e₀.symm.toLinearMap ι hα
    have hBC : B * C = 1 := by
      have hMN : M * N = 1 := by
        rw [← map_mul, show e₀.toLinearMap * e₀.symm.toLinearMap = 1 from
          LinearMap.ext fun x ↦ e₀.apply_symm_apply x, map_one]
      have h1 := congrArg (Matrix.map · ι) hMN
      rwa [Matrix.map_mul, Matrix.map_one ι (map_zero ι) (map_one ι)] at h1
    have hBav : B.mulVec (α • v) = v := by rw [← hCv, Matrix.mulVec_mulVec, hBC, Matrix.one_mulVec]
    have hα_ne : α ≠ 0 := fun h0 ↦ by
      rw [h0, zero_smul, Matrix.mulVec_zero] at hBav; exact hv_ne hBav.symm
    have hBv : B.mulVec v = α⁻¹ • v := by
      rw [Matrix.mulVec_smul] at hBav
      have h1 := congrArg (α⁻¹ • ·) hBav; rwa [smul_smul, inv_mul_cancel₀ hα_ne, one_smul] at h1
    have hrt : (e₀.toLinearMap.charpoly.map ι).IsRoot α⁻¹ := by
      rw [Polynomial.IsRoot.def, ← LinearMap.charpoly_toMatrix e₀.toLinearMap b,
        show LinearMap.toMatrix b b e₀.toLinearMap = M from rfl, ← Matrix.charpoly_map M ι,
        Matrix.eval_charpoly]
      exact Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv_ne, by
        simpa [B, Matrix.charmatrix, Matrix.sub_mulVec, Matrix.scalar_apply] using
          sub_eq_zero.mpr hBv.symm⟩
    have hn := hp α⁻¹ hrt; rw [norm_inv] at hn
    have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
    rw [show ‖α‖ = ((q : ℝ) ^ (w₀ / 2))⁻¹ by rw [← hn, inv_inv], ← Real.rpow_neg hq_pos.le, neg_div]
  exact ⟨fun h ↦ by simpa [neg_neg] using hdir e.symm (-w) h, hdir e w⟩


end PurityBridges

/-! ## Section 2: Noetherian-Free Charted Fiber Products and Permanence -/

section ChartedFiberProducts

private lemma etale_tensorProduct_map_right {k C P A : Type} [CommRing k] [CommRing C] [CommRing P]
    [CommRing A] [Algebra k C] [Algebra k P] [Algebra k A] [Algebra P A] [IsScalarTower k P A]
    [Algebra.Etale P A] :
    (Algebra.TensorProduct.map (AlgHom.id k C) (IsScalarTower.toAlgHom k P A)).toRingHom.Etale := by
  let baseHom : C ⊗[k] P →ₐ[k] C ⊗[k] A :=
    Algebra.TensorProduct.map (AlgHom.id k C) (IsScalarTower.toAlgHom k P A)
  let _ : Algebra P (C ⊗[k] P) :=
    (Algebra.TensorProduct.includeRight (R := k) (A := C) (B := P)).toRingHom.toAlgebra
  have _ : IsScalarTower k P (C ⊗[k] P) := IsScalarTower.of_algebraMap_eq fun r ↦ by
    change (algebraMap k C r) ⊗ₜ[k] (1 : P) = (1 : C) ⊗ₜ[k] algebraMap k P r
    rw [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul, ← Algebra.algebraMap_eq_smul_one]
  let _ : Algebra P (C ⊗[k] A) :=
    ((Algebra.TensorProduct.includeRight (R := k) (A := C) (B := A)).toRingHom.comp
      (algebraMap P A)).toAlgebra
  let _ : Algebra (C ⊗[k] P) (C ⊗[k] A) := baseHom.toRingHom.toAlgebra
  have _ : IsScalarTower P (C ⊗[k] P) (C ⊗[k] A) := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let fwd : (C ⊗[k] P) ⊗[P] A →ₐ[C ⊗[k] P] C ⊗[k] A :=
    Algebra.TensorProduct.lift (Algebra.ofId (C ⊗[k] P) (C ⊗[k] A))
      { toRingHom := (Algebra.TensorProduct.includeRight (R := k) (A := C) (B := A)).toRingHom
        commutes' := fun _ ↦ rfl } fun _ _ ↦ Commute.all _ _
  let bwdLeft : C →ₐ[k] (C ⊗[k] P) ⊗[P] A :=
    { toRingHom := (Algebra.TensorProduct.includeLeftRingHom (R := P) (A := C ⊗[k] P)
        (B := A)).comp (Algebra.TensorProduct.includeLeftRingHom (R := k) (A := C) (B := P))
      commutes' := fun r ↦ by
        change ((algebraMap k C r) ⊗ₜ[k] (1 : P)) ⊗ₜ[P] (1 : A) = _
        rw [IsScalarTower.algebraMap_apply k P ((C ⊗[k] P) ⊗[P] A) r,
          Algebra.TensorProduct.algebraMap_apply,
          Algebra.algebraMap_eq_smul_one (R := k) (A := C), TensorProduct.smul_tmul,
          ← Algebra.algebraMap_eq_smul_one (R := k) (A := P)]; rfl }
  let bwdRight : A →ₐ[k] (C ⊗[k] P) ⊗[P] A :=
    { toRingHom := (Algebra.TensorProduct.includeRight (R := P) (A := C ⊗[k] P) (B := A)).toRingHom
      commutes' := fun r ↦ by
        change (1 : C ⊗[k] P) ⊗ₜ[P] algebraMap k A r = _
        rw [IsScalarTower.algebraMap_apply k P A r,
          IsScalarTower.algebraMap_apply k P ((C ⊗[k] P) ⊗[P] A) r,
          Algebra.TensorProduct.algebraMap_apply,
          Algebra.algebraMap_eq_smul_one (R := P) (A := A), TensorProduct.tmul_smul,
          Algebra.algebraMap_eq_smul_one (R := P) (A := C ⊗[k] P), TensorProduct.smul_tmul'] }
  let bwd : C ⊗[k] A →ₐ[k] (C ⊗[k] P) ⊗[P] A :=
    Algebra.TensorProduct.lift bwdLeft bwdRight fun _ _ ↦ Commute.all _ _
  have hleft : Function.LeftInverse bwd.toRingHom fwd.toRingHom := fun z ↦
    TensorProduct.inductionOn z (fun w a ↦
      TensorProduct.inductionOn w (fun c p ↦ by
        change bwd (fwd ((c ⊗ₜ[k] p) ⊗ₜ[P] a)) = (c ⊗ₜ[k] p) ⊗ₜ[P] a
        have hfwd : fwd ((c ⊗ₜ[k] p) ⊗ₜ[P] a) = c ⊗ₜ[k] (algebraMap P A p * a) := by
          rw [show fwd ((c ⊗ₜ[k] p) ⊗ₜ[P] a) = baseHom (c ⊗ₜ[k] p) * ((1 : C) ⊗ₜ[k] a) from
            Algebra.TensorProduct.lift_tmul _ _ _ (c ⊗ₜ[k] p) a]
          change (c ⊗ₜ[k] algebraMap P A p) * ((1 : C) ⊗ₜ[k] a) = _
          rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one]
        rw [hfwd, show bwd (c ⊗ₜ[k] (algebraMap P A p * a)) =
          bwdLeft c * bwdRight (algebraMap P A p * a) from
          Algebra.TensorProduct.lift_tmul bwdLeft bwdRight _ c _]
        change ((c ⊗ₜ[k] (1 : P)) ⊗ₜ[P] (1 : A)) * ((1 : C ⊗[k] P) ⊗ₜ[P] _) = _
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, ← Algebra.smul_def,
          TensorProduct.tmul_smul, TensorProduct.smul_tmul', Algebra.smul_def]
        change ((1 : C) ⊗ₜ[k] p * (c ⊗ₜ[k] (1 : P))) ⊗ₜ[P] a = _
        rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one])
      (fun _ _ h₁ h₂ ↦ by rw [TensorProduct.add_tmul, map_add, map_add, h₁, h₂]))
    fun _ _ h₁ h₂ ↦ by rw [map_add, map_add, h₁, h₂]
  have hright : Function.RightInverse bwd.toRingHom fwd.toRingHom := fun z ↦
    TensorProduct.inductionOn z (fun c a ↦ by
      change fwd (bwd (c ⊗ₜ[k] a)) = c ⊗ₜ[k] a
      rw [show bwd (c ⊗ₜ[k] a) = bwdLeft c * bwdRight a from
        Algebra.TensorProduct.lift_tmul bwdLeft bwdRight _ c a, map_mul]
      have hl : fwd (bwdLeft c) = c ⊗ₜ[k] (1 : A) := by
        change fwd ((c ⊗ₜ[k] (1 : P)) ⊗ₜ[P] (1 : A)) = _; rw [Algebra.TensorProduct.lift_tmul]
        change baseHom (c ⊗ₜ[k] (1 : P)) * ((1 : C) ⊗ₜ[k] (1 : A)) = _; simp [baseHom]
      have hr : fwd (bwdRight a) = (1 : C) ⊗ₜ[k] a := by
        change fwd ((1 : C ⊗[k] P) ⊗ₜ[P] a) = _; rw [Algebra.TensorProduct.lift_tmul]
        change baseHom ((1 : C) ⊗ₜ[k] (1 : P)) * ((1 : C) ⊗ₜ[k] a) = _; simp [baseHom]
      rw [hl, hr, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul])
    fun _ _ h₁ h₂ ↦ by rw [map_add, map_add, h₁, h₂]
  have hcomp_base : fwd.toRingHom.comp (algebraMap (C ⊗[k] P) ((C ⊗[k] P) ⊗[P] A)) =
      baseHom.toRingHom := RingHom.ext fun w ↦ by
    change fwd (w ⊗ₜ[P] (1 : A)) = baseHom w
    dsimp only [fwd]; rw [Algebra.TensorProduct.lift_tmul, _root_.map_one, mul_one]; rfl
  have _ : Algebra.Etale (C ⊗[k] P) ((C ⊗[k] P) ⊗[P] A) := inferInstance
  exact hcomp_base ▸ RingHom.Etale.stableUnderComposition _ _
    ((RingHom.etale_algebraMap (R := C ⊗[k] P) (S := (C ⊗[k] P) ⊗[P] A)).mpr inferInstance)
    (RingHom.Etale.of_bijective ⟨hleft.injective, hright.surjective⟩)


private def subfunctorPreimageIso {C : Type*} [Category C] {F G : C ⥤ Type 1}
    (e : F ≅ G) (S : Subfunctor G) : (S.preimage e.hom).toFunctor ≅ S.toFunctor :=
  NatIso.ofComponents (fun A ↦ Equiv.toIso
    { toFun := fun ⟨z, hz⟩ ↦ ⟨e.hom.app A z, hz⟩
      invFun := fun ⟨p, hp⟩ ↦ ⟨e.inv.app A p, by
        have hid := ConcreteCategory.congr_hom (e.inv_hom_id_app A) p
        simp only [CategoryTheory.comp_apply, CategoryTheory.id_apply] at hid
        change e.hom.app A (e.inv.app A p) ∈ S.obj A; rwa [hid]⟩
      left_inv := fun ⟨z, _⟩ ↦ Subtype.ext <| by
        simpa only [CategoryTheory.comp_apply, CategoryTheory.id_apply] using
          ConcreteCategory.congr_hom (e.hom_inv_id_app A) z
      right_inv := fun ⟨p, _⟩ ↦ Subtype.ext <| by
        simpa only [CategoryTheory.comp_apply, CategoryTheory.id_apply] using
          ConcreteCategory.congr_hom (e.inv_hom_id_app A) p })
    fun {A B} φ ↦ ConcreteCategory.hom_ext _ _ fun ⟨z, _⟩ ↦ Subtype.ext <| by
      simp only [CategoryTheory.comp_apply]
      exact NatTrans.naturality_apply e.hom φ z


end ChartedFiberProducts

/-! ## Section 3: Künneth Power Injectivity and Deligne's `2k → ∞` Tensor-Power Trick -/

section KunnethPowerInjectivity


private lemma fin_update_zero_succ {α : Type*} {k : ℕ} [DecidableEq (Fin (k + 2))]
    (v : Fin (k + 2) → α) (u : α) :
    (fun t : Fin (k + 1) ↦ Function.update v 0 u t.succ) = fun t ↦ v t.succ :=
  funext fun t ↦ Function.update_of_ne (Fin.succ_ne_zero t) u v

private lemma fin_update_succ_zero {α : Type*} {k : ℕ} [DecidableEq (Fin (k + 2))]
    (v : Fin (k + 2) → α) (m : Fin (k + 1)) (u : α) : Function.update v m.succ u 0 = v 0 :=
  Function.update_of_ne (Fin.succ_ne_zero m).symm u v

private lemma fin_update_succ_succ {α : Type*} {k : ℕ} [DecidableEq (Fin (k + 2))]
    [DecidableEq (Fin (k + 1))] (v : Fin (k + 2) → α) (m : Fin (k + 1)) (u : α) :
    (fun t : Fin (k + 1) ↦ Function.update v m.succ u t.succ) =
      Function.update (fun t : Fin (k + 1) ↦ v t.succ) m u :=
  funext fun t ↦ by
    by_cases htm : t = m
    · subst htm; simp
    · simp [htm, Fin.succ_inj.not.mpr htm]


private lemma tmul_ne_zero_complex {V₁ V₂ : Type*} [AddCommGroup V₁] [Module ℂ V₁]
    [AddCommGroup V₂] [Module ℂ V₂] {v : V₁} {w : V₂} (hv : v ≠ 0) (hw : w ≠ 0) :
    v ⊗ₜ[ℂ] w ≠ 0 := by
  let b₁ := Module.Free.chooseBasis ℂ V₁; let b₂ := Module.Free.chooseBasis ℂ V₂
  obtain ⟨i, hi⟩ : ∃ i, b₁.repr v i ≠ 0 := by
    by_contra! h; exact hv (b₁.repr.injective (Finsupp.ext fun i ↦ by simpa using h i))
  obtain ⟨j, hj⟩ : ∃ j, b₂.repr w j ≠ 0 := by
    by_contra! h; exact hw (b₂.repr.injective (Finsupp.ext fun j ↦ by simpa using h j))
  let φ : (V₁ ⊗[ℂ] V₂) →ₗ[ℂ] ℂ := TensorProduct.lift (LinearMap.mk₂ ℂ
    (fun x y ↦ b₁.repr x i * b₂.repr y j) (fun _ _ _ ↦ by simp [add_mul])
    (fun _ _ _ ↦ by simp [mul_assoc]) (fun _ _ _ ↦ by simp [mul_add])
    (fun _ _ _ ↦ by simp [mul_left_comm]))
  intro h0; exact mul_ne_zero hi hj (show φ (v ⊗ₜ[ℂ] w) = 0 by rw [h0, map_zero])


end KunnethPowerInjectivity

end PaperLib.AlgebraicGeometry.Cohomology.Etale.EtaleWeilBase
