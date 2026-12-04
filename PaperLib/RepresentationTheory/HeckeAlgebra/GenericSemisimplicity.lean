/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.QuantumGroup.UqGl.LeviSubalgebra
public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Algebra.Algebra.Subalgebra.Centralizer
public import Mathlib.RingTheory.Algebraic.Defs
public import Mathlib.RingTheory.SimpleModule.Basic
public import TauCeti.Algebra.TypeAHeckeAlgebra.Jimbo

import PaperLib.Algebra.Algebra.TypeAHeckeAlgebra.Basic
import PaperLib.RepresentationTheory.HeckeAlgebra.QuantumSchurAlgebra
import TauCeti.Algebra.TypeAHeckeAlgebra.GroupAlgebra
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.RingTheory.SimpleModule.WedderburnArtin
import TauCeti.Algebra.MonoidAlgebra.Trace
import TauCeti.RepresentationTheory.Symmetric.TensorAction.GeneralLinear
import TauCeti.RingTheory.Semisimple.DoubleCentralizer
import TauCeti.RingTheory.Semisimple.Trace.Form

/-!
# Generic Semisimplicity of Type-A Hecke Algebras and Quantum Schur–Weyl Duality

Proves generic semisimplicity of `TauCeti.TypeAHeckeAlgebra F q r` and the quantum Schur–Weyl
double centralizer theorem for `QuantumGroup.UqGl.stdRepTensor` and
`TauCeti.TypeAHeckeAlgebra.jimbo` over any characteristic-zero field `F` with `q : Fˣ`
transcendental over `ℚ`, together with a non-semisimplicity witness at `q^2 = -1`, entirely under
standard Lean axioms.
-/

public section

namespace HeckeAlgebra

universe u

open scoped DirectSum LaurentPolynomial Matrix TensorProduct
open MulOpposite TauCeti TauCeti.TypeAHeckeAlgebra PaperLib.TypeAHeckeAlgebra QuantumGroup.UqGl

/-! ### 1. Transcendental parameter lemmas and Laurent specialization -/

/-- If `q : Fˣ` is transcendental over `ℚ`, then so is `q⁻¹`. -/
theorem transcendental_inv {F : Type u} [Field F] [CharZero F] {q : Fˣ}
    (hq : Transcendental ℚ (q : F)) : Transcendental ℚ ((q⁻¹ : Fˣ) : F) :=
  fun h ↦ hq (IsAlgebraic.inv_iff.mp (by simpa using h))

/-- Distinct nonnegative powers of a transcendental unit `q : Fˣ` are distinct. -/
theorem pow_sub_pow_ne_zero_of_transcendental {F : Type u} [Field F] [CharZero F] {q : Fˣ}
    (hq : Transcendental ℚ (q : F)) {j k : ℕ} (hkj : k ≠ j) :
    (q : F) ^ k - (q : F) ^ j ≠ 0 := by
  intro h; apply hq
  refine ⟨Polynomial.X ^ k - Polynomial.X ^ j, fun hp ↦ ?_, by simpa [map_sub, map_pow] using h⟩
  have hc := congrArg (fun p : Polynomial ℚ ↦ p.coeff k) hp
  simp [Polynomial.coeff_X_pow, hkj] at hc

/-- For a transcendental unit `q : Fˣ`, the quantum parameter denominator `q - q⁻¹` is nonzero. -/
theorem sub_inv_ne_zero_of_transcendental {F : Type u} [Field F] [CharZero F] {q : Fˣ}
    (hq : Transcendental ℚ (q : F)) : (q : F) - (q : F)⁻¹ ≠ 0 := by
  intro h
  have h2 : (q : F) ^ 2 - (q : F) ^ 0 = 0 := by
    have hmul := congrArg ((q : F) * ·) h
    simp only [mul_sub, mul_zero, mul_inv_cancel₀ q.ne_zero] at hmul; simpa [sq] using hmul
  exact pow_sub_pow_ne_zero_of_transcendental hq (by decide : (2 : ℕ) ≠ 0) h2

private noncomputable def laurentU : (LaurentPolynomial ℚ)ˣ :=
  Units.mk (LaurentPolynomial.T 1) (LaurentPolynomial.T (-1))
    (by rw [← LaurentPolynomial.T_add]; simp) (by rw [← LaurentPolynomial.T_add]; simp)

private noncomputable def ev1 : LaurentPolynomial ℚ →+* ℚ :=
  LaurentPolynomial.eval₂ (RingHom.id ℚ) (1 : ℚˣ)

private noncomputable def evq {F : Type u} [Field F] [CharZero F] (q : Fˣ) :
    LaurentPolynomial ℚ →+* F := LaurentPolynomial.eval₂ (algebraMap ℚ F) q

private lemma units_map_ev1_laurentU :
    Units.map (ev1 : LaurentPolynomial ℚ →* ℚ) laurentU = (1 : ℚˣ) := by
  ext; change ev1 (LaurentPolynomial.T 1) = 1; simp [ev1, LaurentPolynomial.eval₂_T]

private lemma units_map_evq_laurentU {F : Type u} [Field F] [CharZero F] (q : Fˣ) :
    Units.map (evq q : LaurentPolynomial ℚ →* F) laurentU = q := by
  ext; change evq q (LaurentPolynomial.T 1) = (q : F); simp [evq, LaurentPolynomial.eval₂_T]

private lemma evq_injective {F : Type u} [Field F] [CharZero F] {q : Fˣ}
    (hq : Transcendental ℚ (q : F)) : Function.Injective (evq q) := by
  rw [injective_iff_map_eq_zero]; intro p hp
  obtain ⟨m, f, hf⟩ := LaurentPolynomial.exists_T_pow p
  have hfev : Polynomial.aeval (q : F) f = 0 := by
    rw [Polynomial.aeval_def, ← LaurentPolynomial.eval₂_toLaurent (f := algebraMap ℚ F) (x := q)]
    change evq q (Polynomial.toLaurent f) = 0; rw [hf, map_mul, hp, zero_mul]
  have hf0 : f = 0 := by_contra fun hne ↦ hq ⟨f, hne, hfev⟩
  simpa only [mul_assoc, ← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero,
    mul_one, zero_mul] using congrArg (· * LaurentPolynomial.T (-(m : ℤ)))
      (show p * LaurentPolynomial.T (m : ℤ) = 0 by rw [← hf, hf0, map_zero])

private lemma finsupp_sum_apply {α β M : Type*} [AddCommMonoid M]
    (s : Finset α) (f : α → β →₀ M) (b : β) : (∑ a ∈ s, f a) b = ∑ a ∈ s, f a b := by
  classical induction s using Finset.induction with
  | empty => simp | insert a s ha _ => simp [Finset.sum_insert ha]

/-! ### 2. Generic semisimplicity of the type-A Hecke algebra -/

private lemma trace_lmul_mapRingHom {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    {u : Rˣ} {q : Sˣ} (hq : Units.map (φ : R →* S) u = q) (r : ℕ) (x : TypeAHeckeAlgebra R u r) :
    φ (LinearMap.trace R (TypeAHeckeAlgebra R u r) (Algebra.lmul R _ x)) =
      LinearMap.trace S (TypeAHeckeAlgebra S q r)
        (Algebra.lmul S _ (congrParam hq (mapRingHom φ x))) := by
  subst hq; let cs := permCoxeterSystem r
  let bR := basisTw u cs; let bS := basisTw (Units.map (φ : R →* S) u) cs
  rw [LinearMap.trace_eq_matrix_trace R bR, LinearMap.trace_eq_matrix_trace S bS]
  simp only [Matrix.trace, Matrix.diag, map_sum, congrParam_refl]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [LinearMap.toMatrix_apply, LinearMap.toMatrix_apply]
  change φ ((bR.repr (x * bR w)) w) = (bS.repr (mapRingHom φ x * bS w)) w
  have hexp : mapRingHom φ x * bS w =
      ∑ v : Equiv.Perm (Fin r), φ ((bR.repr (x * bR w)) v) • bS v := by
    have h := congrArg (mapRingHom φ) (bR.sum_repr (x * bR w)).symm
    rw [map_mul, coe_basisTw, mapRingHom_Tw, ← coe_basisTw, map_sum] at h
    exact h.trans (Finset.sum_congr rfl fun v _ ↦ by
      rw [mapRingHom_smul, coe_basisTw, coe_basisTw, mapRingHom_Tw])
  rw [hexp, map_sum, finsupp_sum_apply]
  simp [Finsupp.single_apply]

private lemma map_gramMatrix_regularTraceForm {S : Type*} [CommRing S]
    (φ : LaurentPolynomial ℚ →+* S) {q : Sˣ}
    (hq : Units.map (φ : LaurentPolynomial ℚ →* S) laurentU = q) (r : ℕ) :
    (LinearMap.BilinForm.toMatrix (basisTw laurentU (permCoxeterSystem r))
      (Algebra.regularTraceForm (LaurentPolynomial ℚ) (TypeAHeckeAlgebra _ laurentU r))).map φ =
      LinearMap.BilinForm.toMatrix (basisTw q (permCoxeterSystem r))
        (Algebra.regularTraceForm S (TypeAHeckeAlgebra S q r)) := by
  ext w₁ w₂
  simp only [Matrix.map_apply, LinearMap.BilinForm.toMatrix_apply, Algebra.regularTraceForm_apply]
  rw [trace_lmul_mapRingHom φ hq r]; subst hq; simp [coe_basisTw, map_mul, mapRingHom_Tw]

private lemma nondegenerate_regularTraceForm_algEquiv {K A B : Type*} [Field K]
    [Ring A] [Algebra K A] [Ring B] [Algebra K B]
    (e : A ≃ₐ[K] B) (hB : (Algebra.regularTraceForm K B).Nondegenerate) :
    (Algebra.regularTraceForm K A).Nondegenerate := by
  have hcongr : LinearMap.BilinForm.congr e.symm.toLinearEquiv (Algebra.regularTraceForm K B) =
      Algebra.regularTraceForm K A := LinearMap.ext₂ fun x y ↦ by
    simp only [LinearMap.BilinForm.congr_apply, AlgEquiv.toLinearEquiv_symm, LinearEquiv.symm_symm,
      AlgEquiv.coe_toLinearEquiv, Algebra.regularTraceForm_apply]
    rw [show Algebra.lmul K B (e x * e y) = e.toLinearEquiv.conj (Algebra.lmul K A (x * y)) from
      LinearMap.ext fun z ↦ by simp [LinearEquiv.conj_apply], LinearMap.trace_conj']
  rw [← hcongr]; exact hB.congr e.symm.toLinearEquiv

/-- The type-A Iwahori–Hecke algebra `H_q(S_r)` is semisimple whenever `q` is transcendental
over `ℚ`. -/
theorem isSemisimpleRing_typeAHeckeAlgebra_of_transcendental
    {F : Type u} [Field F] [CharZero F] {q : Fˣ}
    (hq : Transcendental ℚ (q : F)) (r : ℕ) :
    IsSemisimpleRing (TauCeti.TypeAHeckeAlgebra F q r) := by
  let cs := permCoxeterSystem r
  let G := LinearMap.BilinForm.toMatrix (basisTw laurentU cs)
    (Algebra.regularTraceForm (LaurentPolynomial ℚ) (TypeAHeckeAlgebra _ laurentU r))
  have h1_nondeg : (Algebra.regularTraceForm ℚ (TypeAHeckeAlgebra ℚ (1 : ℚˣ) r)).Nondegenerate := by
    have : NeZero (Nat.card (Equiv.Perm (Fin r)) : ℚ) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
    exact nondegenerate_regularTraceForm_algEquiv
      (groupAlgebraEquiv cs (rfl : (1 : ℚˣ) = (1 : ℚˣ)⁻¹))
      MonoidAlgebra.nondegenerate_regularTraceForm
  have hG1_det : (G.map ev1).det ≠ 0 := by
    rw [map_gramMatrix_regularTraceForm ev1 units_map_ev1_laurentU r]
    exact (LinearMap.BilinForm.nondegenerate_iff_det_ne_zero (basisTw (1 : ℚˣ) cs)).mp h1_nondeg
  have hG_det : G.det ≠ 0 := fun h0 ↦ hG1_det <| by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, h0, map_zero]
  have hGq_det : (G.map (evq q)).det ≠ 0 := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact fun h0 ↦ hG_det ((injective_iff_map_eq_zero (evq q)).mp (evq_injective hq) _ h0)
  have hq_nondeg : (Algebra.regularTraceForm F (TypeAHeckeAlgebra F q r)).Nondegenerate := by
    rw [LinearMap.BilinForm.nondegenerate_iff_det_ne_zero (basisTw q cs)]
    rwa [← map_gramMatrix_regularTraceForm (evq q) (units_map_evq_laurentU q) r]
  have : Module.Finite F (TypeAHeckeAlgebra F q r) := Module.Finite.of_basis (basisTw q cs)
  exact TauCeti.isSemisimpleRing_of_nondegenerate_regularTraceForm hq_nondeg

/-- The opposite algebra `(H_q(S_r))ᵐᵒᵖ` is semisimple whenever `q` is transcendental over `ℚ`. -/
theorem isSemisimpleRing_typeAHeckeAlgebra_op_of_transcendental
    {F : Type u} [Field F] [CharZero F] {q : Fˣ}
    (hq : Transcendental ℚ (q : F)) (r : ℕ) :
    IsSemisimpleRing (TauCeti.TypeAHeckeAlgebra F q r)ᵐᵒᵖ :=
  isSemisimpleRing_mulOpposite_iff.mpr (isSemisimpleRing_typeAHeckeAlgebra_of_transcendental hq r)

/-! ### 3. Dimension of the Jimbo centralizer via the quantum Schur basis -/

private lemma reverseOp_smul_eq_jimbo (F : Type*) [CommRing F] (q : Fˣ) (n r : ℕ)
    (h : TypeAHeckeAlgebra F q r) (v : (Fin r → Fin n) →₀ F) :
    reverseOpEquiv q r h • v = jimbo (Fin n) q h v := by
  let φ₁ : TypeAHeckeAlgebra F q r →ₐ[F] Module.End F ((Fin r → Fin n) →₀ F) :=
    (Algebra.lsmul F F ((Fin r → Fin n) →₀ F)).comp (reverseOpEquiv q r).toAlgHom
  have hEq : φ₁ = jimbo (Fin n) q := TypeAHeckeAlgebra.hom_ext fun i ↦ LinearMap.ext fun v ↦ by
    change reverseOpEquiv q r (T q i) • v = jimbo (Fin n) q (T q i) v
    rw [reverseOpEquiv_def, reverseOp_T]; exact op_T_smul_tensorSpace F q n r i v
  exact LinearMap.congr_fun (AlgHom.congr_fun hEq h) v

private lemma finrank_centralizer_jimbo (F : Type*) [Field F] (q : Fˣ) (n r : ℕ) :
    Module.finrank F (Subalgebra.centralizer F (Set.range (jimbo (Fin n) q (n := r)))) =
      Nat.card (Σ p : WeakComposition n r × WeakComposition n r, DoubleCosetRep p.1 p.2) := by
  let e := tensorSpaceEquivDirectSumPermutation F q n r; let eF := e.restrictScalars F
  let eqv : Subalgebra.centralizer F (Set.range (jimbo (Fin n) q (n := r))) ≃ₗ[F]
      QuantumSchurAlgebra F q n r :=
    { toFun := fun f ↦
        { toFun := fun x ↦ e (f.1 (e.symm x)), map_add' := fun _ _ ↦ by simp
          map_smul' := fun a x ↦ by
            simp only [RingHom.id_apply]; obtain ⟨h, rfl⟩ := (reverseOpEquiv q r).surjective a
            have hc := (LinearMap.congr_fun (f.2 (jimbo (Fin n) q h) ⟨h, rfl⟩) (e.symm x)).symm
            simp only [mul_apply_eq_comp] at hc
            rw [map_smul, reverseOp_smul_eq_jimbo, hc, ← reverseOp_smul_eq_jimbo, map_smul] }
      invFun := fun g ↦
        ⟨{ toFun := fun v ↦ e.symm (g (e v)), map_add' := fun _ _ ↦ by simp
           map_smul' := fun c v ↦ by
             change eF.symm (g (eF (c • v))) = c • eF.symm (g (eF v))
             rw [map_smul, ← algebraMap_smul (TypeAHeckeAlgebra F q r)ᵐᵒᵖ, map_smul,
               algebraMap_smul, map_smul] }, by
          rw [Subalgebra.mem_centralizer_iff]; rintro _ ⟨h, rfl⟩; refine LinearMap.ext fun v ↦ ?_
          simp only [mul_apply_eq_comp, LinearMap.coe_mk, AddHom.coe_mk]
          rw [← reverseOp_smul_eq_jimbo, ← reverseOp_smul_eq_jimbo, map_smul, map_smul, map_smul]⟩
      left_inv := fun _ ↦ Subtype.ext <| LinearMap.ext fun _ ↦ by simp
      right_inv := fun _ ↦ LinearMap.ext fun _ ↦ by simp
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp
      map_smul' := fun c f ↦ LinearMap.ext fun x ↦ by
        change eF (c • f.1 (eF.symm x)) = c • eF (f.1 (eF.symm x)); rw [map_smul] }
  rw [eqv.finrank_eq]; exact Module.finrank_eq_nat_card_basis (quantumSchurBasis F q n r)

/-! ### 4. Deformed generators over `ℚ[T;T⁻¹]` and classical `gl_n(ℚ)` surjectivity at `q = 1` -/

private def countLetter {n r : ℕ} (j : Fin n) (w : Fin r → Fin n) : ℕ :=
  (Finset.univ.filter fun s : Fin r ↦ w s = j).card

private noncomputable def chevalleyOp {S : Type*} [CommRing S] {n r : ℕ} (src dst : Fin n)
    (wt : Fin r → Fin r → (Fin r → Fin n) → S) : Module.End S ((Fin r → Fin n) →₀ S) :=
  Finsupp.lsum S fun w ↦ LinearMap.toSpanSingleton S _ <|
    ∑ s : Fin r, if w s = src then (∏ k : Fin r, wt k s w) •
      Finsupp.single (Function.update w s dst) 1 else 0

private noncomputable def genE {S : Type*} [CommRing S] (t : Sˣ) {n r : ℕ} (i : Fin (n - 1)) :
    Module.End S ((Fin r → Fin n) →₀ S) :=
  chevalleyOp ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩ fun k s w ↦
    if k < s then (if (w k : ℕ) = (i : ℕ) + 1 then (t : S)
      else if (w k : ℕ) = (i : ℕ) then ((t⁻¹ : Sˣ) : S) else 1) else 1

private noncomputable def genF {S : Type*} [CommRing S] (t : Sˣ) {n r : ℕ} (i : Fin (n - 1)) :
    Module.End S ((Fin r → Fin n) →₀ S) :=
  chevalleyOp ⟨i.val + 1, by omega⟩ ⟨i.val, by omega⟩ fun k s w ↦
    if s < k then (if (w k : ℕ) = (i : ℕ) + 1 then ((t⁻¹ : Sˣ) : S)
      else if (w k : ℕ) = (i : ℕ) then (t : S) else 1) else 1

private noncomputable def genD {S : Type*} [CommRing S] (t : Sˣ) {n r : ℕ} (j : Fin n) :
    Module.End S ((Fin r → Fin n) →₀ S) :=
  Finsupp.lsum S fun w ↦ LinearMap.toSpanSingleton S _ <|
    (∑ k ∈ Finset.range (countLetter j w), (t : S) ^ k) • Finsupp.single w 1

private noncomputable def toMat (S : Type*) [CommRing S] (n r : ℕ) :
    Module.End S ((Fin r → Fin n) →₀ S) ≃ₐ[S] Matrix (Fin r → Fin n) (Fin r → Fin n) S :=
  LinearMap.toMatrixAlgEquiv Finsupp.basisSingleOne

private lemma toMat_apply {S : Type*} [CommRing S] {n r : ℕ}
    (f : Module.End S ((Fin r → Fin n) →₀ S)) (v w : Fin r → Fin n) :
    toMat S n r f v w = f (Finsupp.single w 1) v := by
  simp [toMat, LinearMap.toMatrixAlgEquiv_apply, Finsupp.basisSingleOne_repr,
    Finsupp.coe_basisSingleOne]

private lemma mapMatrix_toMat_chevalleyOp {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    {n r : ℕ} (src dst : Fin n) (wtR : Fin r → Fin r → (Fin r → Fin n) → R)
    (wtS : Fin r → Fin r → (Fin r → Fin n) → S) (hwt : ∀ k s w, φ (wtR k s w) = wtS k s w) :
    φ.mapMatrix (toMat R n r (chevalleyOp src dst wtR)) =
      toMat S n r (chevalleyOp src dst wtS) := by
  ext v w
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, toMat_apply, chevalleyOp,
    Finsupp.lsum_single, LinearMap.toSpanSingleton_apply, one_smul, finsupp_sum_apply, map_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  split_ifs with hws
  · simp only [Finsupp.smul_apply, smul_eq_mul, map_mul, map_prod, Finsupp.single_apply, hwt]
    congr 1; split_ifs <;> simp
  · simp

private lemma mapMatrix_toMat_genD {S : Type*} [CommRing S] (φ : LaurentPolynomial ℚ →+* S)
    {t : Sˣ} (ht : Units.map (φ : LaurentPolynomial ℚ →* S) laurentU = t)
    {n r : ℕ} (j : Fin n) :
    φ.mapMatrix (toMat _ n r (genD laurentU j)) = toMat S n r (genD t j) := by
  subst ht; ext v w
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, toMat_apply, genD, Finsupp.lsum_single,
    LinearMap.toSpanSingleton_apply, one_smul, Finsupp.smul_apply, smul_eq_mul, map_mul, map_sum,
    map_pow, Finsupp.single_apply]
  congr 1; split_ifs <;> simp

private lemma genD_mem_range_stdRepTensor {F : Type u} [Field F] [CharZero F] {q : Fˣ}
    (hq : Transcendental ℚ (q : F)) {n r : ℕ} (j : Fin n) :
    genD q (n := n) (r := r) j ∈
      (stdRepTensor F (sub_inv_ne_zero_of_transcendental hq) n r).range := by
  refine ⟨((q : F) - 1)⁻¹ • (d (q : F) j - 1), Finsupp.lhom_ext' fun w ↦ LinearMap.ext_ring ?_⟩
  have hq1 : (q : F) - 1 ≠ 0 := by
    simpa using pow_sub_pow_ne_zero_of_transcendental hq (by decide : (1 : ℕ) ≠ 0)
  change stdRepTensor F _ n r (((q : F) - 1)⁻¹ • (d (q : F) j - 1)) (Finsupp.single w 1) =
    genD q j (Finsupp.single w 1)
  rw [map_smul, map_sub, map_one, LinearMap.smul_apply, LinearMap.sub_apply, one_apply_eq_self,
    stdRepTensor_d_single]
  have hprod : (∏ s : Fin r, if w s = j then (q : F) else 1) = (q : F) ^ countLetter j w := by
    rw [← Finset.prod_filter, Finset.prod_const]; rfl
  simp only [genD, Finsupp.lsum_single, LinearMap.toSpanSingleton_apply, one_smul]
  rw [hprod]; nth_rw 2 [← one_smul F (Finsupp.single w 1)]; rw [← sub_smul, smul_smul]
  congr 1; rw [inv_mul_eq_iff_eq_mul₀ hq1, mul_comm, geom_sum_mul]

private noncomputable def slotE {n r : ℕ} (a b : Fin n) (s : Fin r) :
    Module.End ℚ ((Fin r → Fin n) →₀ ℚ) :=
  Finsupp.lsum ℚ fun w ↦ LinearMap.toSpanSingleton ℚ _ <|
    if w s = b then Finsupp.single (Function.update w s a) 1 else 0

private lemma slotE_single {n r : ℕ} (a b : Fin n) (s : Fin r) (w : Fin r → Fin n) :
    slotE a b s (Finsupp.single w 1) =
      if w s = b then Finsupp.single (Function.update w s a) 1 else 0 := by simp [slotE]

private lemma slotE_mul_self {n r : ℕ} {a b : Fin n} (hab : a ≠ b) (s : Fin r) :
    slotE (r := r) a b s * slotE a b s = 0 :=
  Finsupp.lhom_ext' fun w ↦ LinearMap.ext_ring <| by
    change slotE a b s (slotE a b s (Finsupp.single w 1)) = 0
    rw [slotE_single]; split_ifs <;> simp [slotE_single, hab]

private lemma commute_slotE_of_ne {n r : ℕ} {a b c d : Fin n} {s t : Fin r} (hst : s ≠ t) :
    Commute (slotE (r := r) a b s) (slotE c d t) :=
  Finsupp.lhom_ext' fun w ↦ LinearMap.ext_ring <| by
    change slotE a b s (slotE c d t (Finsupp.single w 1)) =
      slotE c d t (slotE a b s (Finsupp.single w 1))
    rw [slotE_single, slotE_single]
    by_cases hwt : w t = d <;> by_cases hws : w s = b <;>
      simp [hwt, hws, slotE_single, Function.update_of_ne hst,
        Function.update_of_ne hst.symm, Function.update_comm hst]

private noncomputable def derivE {n r : ℕ} (a b : Fin n) :
    Module.End ℚ ((Fin r → Fin n) →₀ ℚ) := ∑ s : Fin r, slotE a b s

private lemma derivE_single {n r : ℕ} (a b : Fin n) (w : Fin r → Fin n) :
    derivE a b (Finsupp.single w 1) =
      ∑ s : Fin r, if w s = b then Finsupp.single (Function.update w s a) 1 else 0 := by
  simp [derivE, LinearMap.sum_apply, slotE_single]

private lemma derivE_commutator {n r : ℕ} {a b c : Fin n} (hab : a ≠ b) :
    derivE (r := r) a c * derivE c b - derivE c b * derivE a c = derivE a b := by
  have hdiag : ∀ s : Fin r,
      slotE (r := r) a c s * slotE c b s - slotE c b s * slotE a c s = slotE a b s := fun s ↦
    Finsupp.lhom_ext' fun w ↦ LinearMap.ext_ring <| by
      change slotE a c s (slotE c b s (Finsupp.single w 1)) -
          slotE c b s (slotE a c s (Finsupp.single w 1)) = slotE a b s (Finsupp.single w 1)
      rw [slotE_single, slotE_single, slotE_single]
      split_ifs <;> simp [slotE_single, hab]
  simp only [derivE, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm (f := fun x i ↦ slotE (r := r) c b i * slotE a c x),
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single s]
  · exact hdiag s
  · intro t _ hts; exact sub_eq_zero.mpr (commute_slotE_of_ne hts).eq
  · intro hs; exact (hs (Finset.mem_univ s)).elim

private lemma derivE_mem_classicalAlg {n r : ℕ}
    (A : Subalgebra ℚ (Module.End ℚ ((Fin r → Fin n) →₀ ℚ)))
    (hE : ∀ i : Fin (n - 1), genE (1 : ℚˣ) (n := n) (r := r) i ∈ A)
    (hF : ∀ i : Fin (n - 1), genF (1 : ℚˣ) (n := n) (r := r) i ∈ A)
    {a b : Fin n} (hab : a ≠ b) : derivE (r := r) a b ∈ A := by
  have hche : ∀ (src dst : Fin n) (wt : Fin r → Fin r → (Fin r → Fin n) → ℚ),
      (∀ k s w, wt k s w = 1) → chevalleyOp src dst wt = derivE dst src := fun src dst wt hwt ↦
    Finsupp.lhom_ext' fun w ↦ LinearMap.ext_ring <| by simp [chevalleyOp, derivE_single, hwt]
  have hadj_up : ∀ x y : Fin n, x.val = y.val + 1 → derivE (r := r) x y ∈ A := fun x y h ↦ by
    have hx := x.isLt; have hmem := hE ⟨y.val, by omega⟩
    rw [genE, hche _ _ _ (fun _ _ _ ↦ by split_ifs <;> rfl)] at hmem
    simpa [show (⟨y.val + 1, by omega⟩ : Fin n) = x from Fin.ext h.symm] using hmem
  have hadj_dn : ∀ x y : Fin n, y.val = x.val + 1 → derivE (r := r) x y ∈ A := fun x y h ↦ by
    have hy := y.isLt; have hmem := hF ⟨x.val, by omega⟩
    rw [genF, hche _ _ _ (fun _ _ _ ↦ by split_ifs <;> rfl)] at hmem
    simpa [show (⟨x.val + 1, by omega⟩ : Fin n) = y from Fin.ext h.symm] using hmem
  have hup : ∀ d : ℕ, ∀ x y : Fin n, x.val = y.val + (d + 1) → derivE (r := r) x y ∈ A := fun d ↦ by
    induction d with
    | zero => exact hadj_up
    | succ d ih =>
      intro x y h; have hx := x.isLt; let c : Fin n := ⟨y.val + (d + 1), by omega⟩
      rw [← derivE_commutator (c := c) (Fin.ne_of_val_ne (by omega))]
      exact A.sub_mem (A.mul_mem (hadj_up x c (by simp [c]; omega)) (ih c y (by simp [c])))
        (A.mul_mem (ih c y (by simp [c])) (hadj_up x c (by simp [c]; omega)))
  have hdn : ∀ d : ℕ, ∀ x y : Fin n, y.val = x.val + (d + 1) → derivE (r := r) x y ∈ A := fun d ↦ by
    induction d with
    | zero => exact hadj_dn
    | succ d ih =>
      intro x y h; have hy := y.isLt; let c : Fin n := ⟨x.val + (d + 1), by omega⟩
      rw [← derivE_commutator (c := c) (Fin.ne_of_val_ne (by omega))]
      exact A.sub_mem (A.mul_mem (ih x c (by simp [c])) (hadj_dn c y (by simp [c]; omega)))
        (A.mul_mem (hadj_dn c y (by simp [c]; omega)) (ih x c (by simp [c])))
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with hlt | hgt
  · exact hdn (b.val - a.val - 1) a b (by omega)
  · exact hup (a.val - b.val - 1) a b (by omega)

private lemma exp_add_of_nilpotent {A : Type*} [Ring A] [Algebra ℚ A]
    {x y : A} (hc : Commute x y) (hy : y * y = 0) {m : ℕ} (hx : x ^ (m + 1) = 0) (c : ℚ) :
    (x + y) ^ (m + 2) = 0 ∧
      (∑ k ∈ Finset.range (m + 2), (c ^ k / (k.factorial : ℚ)) • (x + y) ^ k) =
        (1 + c • y) * (∑ k ∈ Finset.range (m + 1), (c ^ k / (k.factorial : ℚ)) • x ^ k) := by
  have hpow : ∀ k : ℕ, (x + y) ^ (k + 1) = x ^ (k + 1) + ((k + 1 : ℕ) : ℚ) • (x ^ k * y) := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ih, mul_add, add_mul, add_mul, ← pow_succ, smul_mul_assoc, smul_mul_assoc,
        mul_assoc (x ^ k) y x, ← hc.eq, ← mul_assoc (x ^ k) x y, ← pow_succ, mul_assoc (x ^ k) y y,
        hy, mul_zero, smul_zero, add_zero, add_assoc]
      congr 1; nth_rw 2 [← one_smul ℚ (x ^ (k + 1) * y)]; rw [← add_smul]
      congr 1; push_cast; ring
  refine ⟨by rw [hpow (m + 1), pow_succ, hx, zero_mul, zero_mul, smul_zero, add_zero], ?_⟩
  rw [Finset.sum_range_succ', pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_zero,
    one_smul]
  have hterm : ∀ k ∈ Finset.range (m + 1),
      (c ^ (k + 1) / ((k + 1).factorial : ℚ)) • (x + y) ^ (k + 1) =
        (c ^ (k + 1) / ((k + 1).factorial : ℚ)) • x ^ (k + 1) +
          (c • y) * ((c ^ k / (k.factorial : ℚ)) • x ^ k) := fun k _ ↦ by
    rw [hpow k, smul_add, smul_smul, mul_smul_comm, smul_mul_assoc, smul_smul, (hc.pow_left k).eq]
    congr 2; rw [Nat.factorial_succ, pow_succ]
    have : ((k + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    have : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    push_cast; field_simp
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum,
    add_right_comm _ _ (1 : A),
    show (∑ k ∈ Finset.range (m + 1), (c ^ (k + 1) / ((k + 1).factorial : ℚ)) • x ^ (k + 1)) + 1 =
      ∑ k ∈ Finset.range (m + 1), (c ^ k / (k.factorial : ℚ)) • x ^ k by
      rw [Finset.sum_range_succ, hx, smul_zero, add_zero,
        Finset.sum_range_succ' (fun k ↦ (c ^ k / (k.factorial : ℚ)) • x ^ k) m]; simp,
    add_mul, one_mul]

private noncomputable def tensorMat {n r : ℕ} (M : Matrix (Fin n) (Fin n) ℚ) :
    Module.End ℚ ((Fin r → Fin n) →₀ ℚ) :=
  (TauCeti.tensorPowerBasis ℚ n r).repr.conj (PiTensorProduct.map fun _ : Fin r ↦ M.mulVecLin)

private lemma tensorMat_mul {n r : ℕ} (M N : Matrix (Fin n) (Fin n) ℚ) :
    tensorMat (r := r) (M * N) = tensorMat M * tensorMat N := by
  change (TauCeti.tensorPowerBasis ℚ n r).repr.conjAlgEquiv ℚ _ =
    (TauCeti.tensorPowerBasis ℚ n r).repr.conjAlgEquiv ℚ _ *
    (TauCeti.tensorPowerBasis ℚ n r).repr.conjAlgEquiv ℚ _
  rw [← map_mul]; congr 1
  change PiTensorProduct.map _ = (PiTensorProduct.map _) ∘ₗ (PiTensorProduct.map _)
  rw [← PiTensorProduct.map_comp]; congr 1; ext s v i; simp [Matrix.mulVecLin_mul]

private lemma tensorMat_transvection_mem {n r : ℕ}
    (A : Subalgebra ℚ (Module.End ℚ ((Fin r → Fin n) →₀ ℚ)))
    (hE : ∀ i : Fin (n - 1), genE (1 : ℚˣ) (n := n) (r := r) i ∈ A)
    (hF : ∀ i : Fin (n - 1), genF (1 : ℚˣ) (n := n) (r := r) i ∈ A)
    (t : Matrix.TransvectionStruct (Fin n) ℚ) : tensorMat (r := r) t.toMatrix ∈ A := by
  let slotM (s : Fin r) : Module.End ℚ ((Fin r → Fin n) →₀ ℚ) :=
    (TauCeti.tensorPowerBasis ℚ n r).repr.conj
      (PiTensorProduct.map (Function.update (fun _ : Fin r ↦ LinearMap.id) s t.toMatrix.mulVecLin))
  have hslot : ∀ s : Fin r, slotM s = 1 + t.c • slotE t.i t.j s := fun s ↦
    Finsupp.lhom_ext' fun w ↦ LinearMap.ext_ring <| by
      change slotM s (Finsupp.single w 1) = (1 + t.c • slotE t.i t.j s) (Finsupp.single w 1)
      have hvec : t.toMatrix.mulVecLin (Pi.single (w s) 1) =
          Pi.single (w s) 1 + if w s = t.j then t.c • Pi.single t.i 1 else 0 := by
        ext k; simp only [Matrix.mulVecLin_apply, Matrix.mulVec_single, Pi.add_apply,
          Matrix.TransvectionStruct.toMatrix, Matrix.transvection, Matrix.single]
        by_cases hw : w s = t.j <;> by_cases hk : k = t.i <;>
          simp [hw, hk, Pi.single_apply, Matrix.one_apply, eq_comm]
      have hfun : (fun k : Fin r ↦ Function.update (fun _ : Fin r ↦ LinearMap.id) s
            t.toMatrix.mulVecLin k (Pi.single (w k) 1)) =
          Function.update (fun k ↦ Pi.single (w k) 1) s
            (Pi.single (w s) 1 + if w s = t.j then t.c • Pi.single t.i 1 else 0) := by
        ext k; by_cases hk : k = s; · subst hk; simp [hvec]
        · simp [Function.update_of_ne hk]
      simp only [slotM, LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
        Module.Basis.repr_symm_single_one, TauCeti.tensorPowerBasis_apply,
        PiTensorProduct.map_tprod]
      rw [hfun, MultilinearMap.map_update_add, Function.update_eq_self, map_add,
        ← TauCeti.tensorPowerBasis_apply, Module.Basis.repr_self, LinearMap.add_apply,
        one_apply_eq_self, LinearMap.smul_apply, slotE_single]
      congr 1; by_cases hw : w s = t.j
      · simp only [hw, ↓reduceIte, MultilinearMap.map_update_smul, map_smul]
        rw [show Function.update (fun k : Fin r ↦ (Pi.single (w k) (1 : ℚ) : Fin n → ℚ)) s
            (Pi.single t.i (1 : ℚ)) = fun k ↦ (Pi.single (Function.update w s t.i k) 1 : Fin n → ℚ)
          from funext fun k ↦ by by_cases hk : k = s; · subst hk; simp
                                 · simp [Function.update_of_ne hk],
          ← TauCeti.tensorPowerBasis_apply, Module.Basis.repr_self, RingHom.id_apply]
      · simp [hw]
  have hL : ∀ L : List (Fin r), L.Nodup →
      (L.map fun s ↦ slotE (r := r) t.i t.j s).sum ^ (L.length + 1) = 0 ∧
      (TauCeti.tensorPowerBasis ℚ n r).repr.conj
        (PiTensorProduct.map fun s ↦ if s ∈ L then t.toMatrix.mulVecLin else LinearMap.id) =
        ∑ k ∈ Finset.range (L.length + 1),
          (t.c ^ k / (k.factorial : ℚ)) • (L.map fun s ↦ slotE (r := r) t.i t.j s).sum ^ k := by
    intro L hL; induction L with
    | nil =>
      refine ⟨by simp, ?_⟩
      change (TauCeti.tensorPowerBasis ℚ n r).repr.conj (PiTensorProduct.map fun _ ↦ LinearMap.id) =
        ∑ k ∈ Finset.range 1, _
      rw [PiTensorProduct.map_id]; exact LinearMap.ext fun x ↦ by simp [LinearEquiv.conj_apply]
    | cons a L ih =>
      rw [List.nodup_cons] at hL; obtain ⟨ih0, ih1⟩ := ih hL.2
      have hcomm : ∀ M : List (Fin r), a ∉ M →
          Commute (M.map fun s ↦ slotE (r := r) t.i t.j s).sum (slotE t.i t.j a) := fun M ↦ by
        induction M with
        | nil => intro _; simp [Commute.zero_left]
        | cons b M ihM =>
          intro hnot; exact (commute_slotE_of_ne (s := b) (t := a) fun h ↦
            hnot (h ▸ List.mem_cons_self ..)).add_left (ihM fun h ↦ hnot (List.mem_cons_of_mem _ h))
      have hstep := exp_add_of_nilpotent (hcomm L hL.1) (slotE_mul_self t.hij a) ih0 t.c
      have hmul : (TauCeti.tensorPowerBasis ℚ n r).repr.conj
          (PiTensorProduct.map fun s ↦ if s ∈ a :: L then t.toMatrix.mulVecLin else LinearMap.id) =
          slotM a * (TauCeti.tensorPowerBasis ℚ n r).repr.conj
            (PiTensorProduct.map fun s ↦ if s ∈ L then t.toMatrix.mulVecLin else LinearMap.id) := by
        change (TauCeti.tensorPowerBasis ℚ n r).repr.conjAlgEquiv ℚ _ =
          (TauCeti.tensorPowerBasis ℚ n r).repr.conjAlgEquiv ℚ _ *
          (TauCeti.tensorPowerBasis ℚ n r).repr.conjAlgEquiv ℚ _
        rw [← map_mul]; congr 1
        change PiTensorProduct.map _ = (PiTensorProduct.map _) ∘ₗ (PiTensorProduct.map _)
        rw [← PiTensorProduct.map_comp]; congr 1; ext s v i
        by_cases hsa : s = a; · subst hsa; simp [hL.1]
        · simp [hsa]
      rw [List.map_cons, List.sum_cons, add_comm (slotE t.i t.j a), List.length_cons, hmul,
        hslot a, ih1]; exact ⟨hstep.1, hstep.2.symm⟩
  have huniv := (hL (List.finRange r) (List.nodup_finRange r)).2
  simp only [List.length_finRange, show ((List.finRange r).map fun s ↦ slotE (r := r) t.i t.j s).sum
    = derivE t.i t.j by simp [derivE, Fin.sum_univ_def], List.mem_finRange, ↓reduceIte] at huniv
  change (TauCeti.tensorPowerBasis ℚ n r).repr.conj _ ∈ A; rw [huniv]
  exact A.sum_mem fun k _ ↦ A.smul_mem (A.pow_mem (derivE_mem_classicalAlg A hE hF t.hij) k) _

private lemma tensorMat_diagonal_mem {n r : ℕ}
    (A : Subalgebra ℚ (Module.End ℚ ((Fin r → Fin n) →₀ ℚ)))
    (hD : ∀ j : Fin n, genD (1 : ℚˣ) (n := n) (r := r) j ∈ A)
    (D : Fin n → ℚ) : tensorMat (r := r) (Matrix.diagonal D) ∈ A := by
  let filt (m : ℕ) : List ℕ := (List.range (r + 1)).filter (· ≠ m)
  let P (j : Fin n) : Module.End ℚ ((Fin r → Fin n) →₀ ℚ) :=
    ∑ m ∈ Finset.range (r + 1), (D j) ^ m •
      ((filt m).map fun (k : ℕ) ↦ ((m : ℚ) - (k : ℚ))⁻¹ • (genD (1 : ℚˣ) j - (k : ℚ) • 1)).prod
  have hP_eval : ∀ (j : Fin n) (w : Fin r → Fin n),
      P j (Finsupp.single w (1 : ℚ)) = (D j ^ countLetter j w) • Finsupp.single w (1 : ℚ) := by
    intro j w
    have hle : countLetter j w ≤ r := by
      simpa [countLetter] using Finset.card_filter_le Finset.univ (fun s : Fin r ↦ w s = j)
    have hgenD1 : genD (1 : ℚˣ) j (Finsupp.single w (1 : ℚ)) =
        (countLetter j w : ℚ) • Finsupp.single w (1 : ℚ) := by simp [genD]
    have hprod_eval : ∀ (m : ℕ) (L : List ℕ),
        (L.map fun (k : ℕ) ↦ ((m : ℚ) - (k : ℚ))⁻¹ • (genD (1 : ℚˣ) j - (k : ℚ) • 1)).prod
          (Finsupp.single w (1 : ℚ)) =
        (L.map fun (k : ℕ) ↦ ((m : ℚ) - (k : ℚ))⁻¹ * ((countLetter j w : ℚ) - (k : ℚ))).prod •
          Finsupp.single w (1 : ℚ) := fun m L ↦ by
      induction L with
      | nil => simp
      | cons k L ih =>
        simp only [List.map_cons, List.prod_cons, mul_apply_eq_comp, ih, map_smul,
          LinearMap.smul_apply, LinearMap.sub_apply, hgenD1, one_apply_eq_self, ← sub_smul,
          smul_smul]; rw [mul_comm]
    simp only [P, LinearMap.sum_apply, LinearMap.smul_apply, hprod_eval, smul_smul]
    rw [Finset.sum_eq_single (countLetter j w)]
    · rw [List.prod_eq_one fun x hx ↦ by
        rcases List.mem_map.mp hx with ⟨k, hk, rfl⟩
        simp only [filt, List.mem_filter, decide_eq_true_eq] at hk
        exact inv_mul_cancel₀ (sub_ne_zero.mpr (Nat.cast_injective.ne (Ne.symm hk.2))), mul_one]
    · intro m _ hne
      rw [List.prod_eq_zero (List.mem_map.mpr ⟨countLetter j w, List.mem_filter.mpr
        ⟨List.mem_range.mpr (Nat.lt_succ_of_le hle), by simpa using hne.symm⟩, by simp⟩),
        mul_zero, zero_smul]
    · intro hnot; exact (hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))).elim
  have hprod_P : ∀ (L : List (Fin n)) (w : Fin r → Fin n), (L.map P).prod (Finsupp.single w (1 : ℚ))
      = (L.map fun j ↦ D j ^ countLetter j w).prod • Finsupp.single w (1 : ℚ) := fun L w ↦ by
    induction L with
    | nil => simp
    | cons j L ih =>
      simp only [List.map_cons, List.prod_cons, mul_apply_eq_comp, ih, map_smul, hP_eval,
        smul_smul]; rw [mul_comm]
  suffices hEq : tensorMat (r := r) (Matrix.diagonal D) = ((List.finRange n).map P).prod by
    rw [hEq]; refine A.list_prod_mem fun x hx ↦ ?_
    rcases List.mem_map.mp hx with ⟨j, _, rfl⟩
    exact A.sum_mem fun m _ ↦ A.smul_mem (A.list_prod_mem fun y hy ↦ by
      rcases List.mem_map.mp hy with ⟨k, _, rfl⟩
      exact A.smul_mem (A.sub_mem (hD j) (A.smul_mem A.one_mem _)) _) _
  refine Finsupp.lhom_ext' fun w ↦ LinearMap.ext_ring ?_
  change tensorMat (r := r) (Matrix.diagonal D) (Finsupp.single w (1 : ℚ)) =
    ((List.finRange n).map P).prod (Finsupp.single w (1 : ℚ))
  simp only [tensorMat, LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    Module.Basis.repr_symm_single_one, Matrix.piTensorProductMap_tensorPowerBasis, map_sum,
    map_smul, Module.Basis.repr_self, Matrix.kroneckerPower_apply, hprod_P]
  rw [Finset.sum_eq_single w]
  · congr 1
    have hfib : (∏ s : Fin r, D (w s)) = ∏ j : Fin n, D j ^ countLetter j w := by
      rw [← Finset.prod_fiberwise_of_maps_to (g := w) (fun _ _ ↦ Finset.mem_univ _)]
      exact Finset.prod_congr rfl fun j _ ↦ by
        rw [Finset.prod_congr rfl fun s hs ↦ by rw [(Finset.mem_filter.mp hs).2], Finset.prod_const]
        rfl
    simpa [Matrix.diagonal_apply, Fin.prod_univ_def] using hfib
  · intro v _ hvw; obtain ⟨s, hs⟩ := Function.ne_iff.mp hvw
    rw [Finset.prod_eq_zero (Finset.mem_univ s) (by simp [hs]), zero_smul]
  · intro hw; exact (hw (Finset.mem_univ w)).elim

private lemma centralizer_jimbo_one_le_classicalAlg (n r : ℕ) :
    Subalgebra.centralizer ℚ (Set.range (jimbo (Fin n) (1 : ℚˣ) (n := r))) ≤
      Algebra.adjoin ℚ (Set.range (genE (1 : ℚˣ) (n := n) (r := r)) ∪
        Set.range (genF (1 : ℚˣ) (n := n) (r := r)) ∪
        Set.range (genD (1 : ℚˣ) (n := n) (r := r))) := by
  let A := Algebra.adjoin ℚ (Set.range (genE (1 : ℚˣ) (n := n) (r := r)) ∪
    Set.range (genF (1 : ℚˣ) (n := n) (r := r)) ∪ Set.range (genD (1 : ℚˣ) (n := n) (r := r)))
  have hMat : ∀ M : Matrix (Fin n) (Fin n) ℚ, tensorMat (r := r) M ∈ A := fun M ↦
    Matrix.diagonal_transvection_induction (fun X ↦ tensorMat (r := r) X ∈ A) M
      (fun D _ ↦ tensorMat_diagonal_mem A (fun j ↦ Algebra.subset_adjoin (Or.inr ⟨j, rfl⟩)) D)
      (fun t ↦ tensorMat_transvection_mem A
        (fun i ↦ Algebra.subset_adjoin (Or.inl (Or.inl ⟨i, rfl⟩)))
        (fun i ↦ Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, rfl⟩))) t)
      (fun X Y hX hY ↦ by rw [tensorMat_mul]; exact A.mul_mem hX hY)
  let e : ((Fin r → Fin n) →₀ ℚ) ≃ₗ[ℚ] (⨂[ℚ] _ : Fin r, Fin n → ℚ) :=
    (TauCeti.tensorPowerBasis ℚ n r).repr.symm
  let heq1 := groupAlgebraEquiv (R := ℚ) (permCoxeterSystem r) (rfl : (1 : ℚˣ) = (1 : ℚˣ)⁻¹)
  have hconj_jimbo : ((e.conjAlgEquiv ℚ).toAlgHom.comp (jimbo (Fin n) (1 : ℚˣ) (n := r))) =
      (TauCeti.permTensorActionAlgHom ℚ n r).comp heq1.toAlgHom := by
    apply TypeAHeckeAlgebra.hom_ext; intro i; apply (TauCeti.tensorPowerBasis ℚ n r).ext; intro w
    change e (jimbo (Fin n) (1 : ℚˣ) (T (1 : ℚˣ) i) (e.symm (TauCeti.tensorPowerBasis ℚ n r w))) =
      TauCeti.permTensorActionAlgHom ℚ n r
        (heq1 (T (1 : ℚˣ) i)) (TauCeti.tensorPowerBasis ℚ n r w)
    rw [show e.symm (TauCeti.tensorPowerBasis ℚ n r w) = Finsupp.single w 1 from
        (TauCeti.tensorPowerBasis ℚ n r).repr_self w, jimbo_T,
      KnotTheory.jimboGenerator_one_apply_single,
      (TauCeti.tensorPowerBasis ℚ n r).repr_symm_single_one,
      groupAlgebraEquiv_T, permCoxeterSystem_simple,
      TauCeti.permTensorActionAlgHom_single_tensorPowerBasis,
      one_smul]; congr 1; ext j; rw [BraidGroup.transposition_eq_swap]; simp
  intro f hf
  have : NeZero (r.factorial : ℚ) := ⟨Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)⟩
  have hf' : e.conj f ∈
      Subalgebra.centralizer ℚ (Set.range (TauCeti.permTensorActionAlgHom ℚ n r)) := by
    rw [Subalgebra.mem_centralizer_iff]; rintro _ ⟨a, rfl⟩
    obtain ⟨h, rfl⟩ := heq1.surjective a
    have hch : (e.conjAlgEquiv ℚ) (jimbo (Fin n) (1 : ℚˣ) h) =
        TauCeti.permTensorActionAlgHom ℚ n r (heq1 h) :=
      AlgHom.congr_fun hconj_jimbo h
    change TauCeti.permTensorActionAlgHom ℚ n r _ * e.conjAlgEquiv ℚ f =
      e.conjAlgEquiv ℚ f * TauCeti.permTensorActionAlgHom ℚ n r _
    rw [← hch, ← map_mul, ← map_mul]
    exact congrArg (e.conjAlgEquiv ℚ) (hf (jimbo (Fin n) (1 : ℚˣ) h) ⟨h, rfl⟩)
  rw [TauCeti.centralizer_range_permTensorActionAlgHom_eq_range_tensorPowerRep_asAlgebraHom] at hf'
  have hspan : (Submodule.span ℚ (Set.range fun g : (Fin n → ℚ) →ₗ[ℚ] (Fin n → ℚ) ↦
      PiTensorProduct.map fun _ : Fin r ↦ g)).map (e.symm.conj : Module.End ℚ _ →ₗ[ℚ] _) ≤
      A.toSubmodule := by
    rw [Submodule.map_span_le]; rintro _ ⟨g, rfl⟩
    rw [← Matrix.toLin'_toMatrix' g]; exact hMat (LinearMap.toMatrix' g)
  rw [← TauCeti.toSubmodule_range_tensorPowerRep_asAlgebraHom_eq_span_range_map_const] at hspan
  simpa [e] using hspan (Submodule.mem_map_of_mem hf')

/-! ### 5. Quantum Schur–Weyl double centralizer -/

private noncomputable def mapMatAlgHom {K : Type*} [Field K] [CharZero K]
    (φ : LaurentPolynomial ℚ →+* K) (hC : ∀ a, φ (LaurentPolynomial.C a) = algebraMap ℚ K a)
    (n r : ℕ) : Matrix (Fin r → Fin n) (Fin r → Fin n) (LaurentPolynomial ℚ) →ₐ[ℚ]
      Matrix (Fin r → Fin n) (Fin r → Fin n) K :=
  { φ.mapMatrix with
    commutes' := fun a ↦ by
      ext v w
      simp only [RingHom.toMonoidHom_eq_coe, OneHom.toFun_eq_coe, MonoidHom.toOneHom_coe,
        MonoidHom.coe_ofClass, RingHom.mapMatrix_apply, Matrix.map_apply,
        Algebra.algebraMap_eq_smul_one, Matrix.smul_apply, Matrix.one_apply, smul_ite, smul_zero,
        LaurentPolynomial.smul_eq_C_mul, mul_one]
      split_ifs <;> simp [hC] }

private noncomputable def ev1Mat (n r : ℕ) :=
  mapMatAlgHom ev1 (fun a ↦ by simp [ev1, LaurentPolynomial.eval₂_C]) n r

private noncomputable def evqMat {F : Type u} [Field F] [CharZero F] (q : Fˣ) (n r : ℕ) :=
  mapMatAlgHom (evq q) (fun a ↦ by simp [evq, LaurentPolynomial.eval₂_C]) n r

private lemma exists_det_ne_zero_submatrix {ι : Type*} [Finite ι]
    {D : ℕ} {v : Fin D → Matrix ι ι ℚ} (hv : LinearIndependent ℚ v) :
    ∃ σ : Fin D → ι × ι, (Matrix.of fun k l : Fin D ↦ v k (σ l).1 (σ l).2).det ≠ 0 := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  let M : Matrix (Fin D) (ι × ι) ℚ := Matrix.of fun k p ↦ v k p.1 p.2
  have hinj : Function.Injective Mᵀ.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro c hc
    refine funext (Fintype.linearIndependent_iff.mp hv c <| Matrix.ext fun i j ↦ ?_)
    have hp := congrFun hc (i, j)
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      Pi.zero_apply] at hp
    rw [Matrix.sum_apply]; simpa [M, mul_comm] using hp
  have hsurj : LinearMap.range M.mulVecLin = ⊤ := Submodule.eq_top_of_finrank_eq (by
    rw [← Matrix.rank, ← Matrix.rank_transpose, Matrix.rank, LinearMap.finrank_range_of_inj hinj,
      Module.finrank_fin_fun])
  have hspan : Submodule.span ℚ (Set.range fun p : ι × ι ↦ fun k : Fin D ↦ M k p) = ⊤ := by
    rw [← hsurj]; refine le_antisymm (Submodule.span_le.mpr ?_) ?_
    · rintro _ ⟨p, rfl⟩
      exact ⟨Pi.single p 1, funext fun k ↦ by simp [Matrix.mulVec, dotProduct, Pi.single_apply]⟩
    · rintro _ ⟨x, rfl⟩
      rw [show M.mulVecLin x = ∑ p : ι × ι, x p • fun k ↦ M k p from
        funext fun k ↦ by simp [Matrix.mulVec, dotProduct, mul_comm]]
      exact Submodule.sum_mem _ fun p _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, rfl⟩)
  obtain ⟨t, ht_sub, ht_span, ht_li⟩ :=
    exists_linearIndependent ℚ (Set.range fun p : ι × ι ↦ fun k : Fin D ↦ M k p)
  let b : Module.Basis t ℚ (Fin D → ℚ) :=
    Module.Basis.mk ht_li (by rw [hspan] at ht_span; simpa [Subtype.range_coe] using ht_span.ge)
  have : Finite t := Set.Finite.to_subtype ((Set.finite_range _).subset ht_sub)
  have : Fintype t := Fintype.ofFinite t
  let e : Fin D ≃ t := (Fintype.equivFinOfCardEq
    (by rw [← Module.finrank_eq_card_basis b, Module.finrank_fin_fun])).symm
  have hchoose : ∀ l : Fin D, ∃ p : ι × ι, (fun k : Fin D ↦ M k p) = (e l).1 :=
    fun l ↦ ht_sub (e l).2
  let σ : Fin D → ι × ι := fun l ↦ Classical.choose (hchoose l)
  refine ⟨σ, ?_⟩
  let N : Matrix (Fin D) (Fin D) ℚ := Matrix.of fun k l ↦ v k (σ l).1 (σ l).2
  have hN_col : ∀ k l, N k l = b (e l) k := fun k l ↦ by
    simpa [N, M, σ, b, Module.Basis.mk_apply] using congrFun (Classical.choose_spec (hchoose l)) k
  have hN_inj : Function.Injective N.mulVec := by
    change Function.Injective N.mulVecLin
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro c hc
    refine funext (Fintype.linearIndependent_iff.mp (b.linearIndependent.comp e e.injective) c <|
      funext fun k ↦ ?_)
    have hk := congrFun hc k
    simpa [Matrix.mulVec, dotProduct, Finset.sum_apply, hN_col, mul_comm] using hk
  exact ((Matrix.isUnit_iff_isUnit_det N).mp (Matrix.mulVec_injective_iff_isUnit.mp hN_inj)).ne_zero

private lemma finrank_le_of_laurent_deformation {F : Type u} [Field F] [CharZero F] {q : Fˣ}
    (hq : Transcendental ℚ (q : F)) {n r D : ℕ}
    {A : Subalgebra ℚ (Matrix (Fin r → Fin n) (Fin r → Fin n) (LaurentPolynomial ℚ))}
    {B : Subalgebra F (Matrix (Fin r → Fin n) (Fin r → Fin n) F)}
    (hAB : A.map (evqMat q n r) ≤ B.restrictScalars ℚ)
    (hD : D ≤ Module.finrank ℚ (A.map (ev1Mat n r))) : D ≤ Module.finrank F B := by
  let b := Module.finBasis ℚ (A.map (ev1Mat n r))
  let y : Fin D → A.map (ev1Mat n r) := fun k ↦ b (Fin.castLE hD k)
  have hy_li : LinearIndependent ℚ (fun k ↦ (y k).1) :=
    (b.linearIndependent.comp (Fin.castLE hD) (Fin.castLE_injective hD)).map'
      (Subalgebra.val _).toLinearMap (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
  have hX_ex : ∀ k : Fin D, ∃ X ∈ A, ev1Mat n r X = (y k).1 := fun k ↦ (y k).2
  let X : Fin D → Matrix (Fin r → Fin n) (Fin r → Fin n) (LaurentPolynomial ℚ) :=
    fun k ↦ Classical.choose (hX_ex k)
  obtain ⟨σ, hσ⟩ := exists_det_ne_zero_submatrix hy_li
  let NR : Matrix (Fin D) (Fin D) (LaurentPolynomial ℚ) :=
    Matrix.of fun k l ↦ X k (σ l).1 (σ l).2
  have hNR_ev1 : NR.map ev1 = Matrix.of fun k l ↦ (y k).1 (σ l).1 (σ l).2 := by
    ext k l; exact congrFun (congrFun (Classical.choose_spec (hX_ex k)).2 (σ l).1) (σ l).2
  have hNR_det : NR.det ≠ 0 := fun h0 ↦ hσ <| by
    rw [← hNR_ev1, ← RingHom.mapMatrix_apply, ← RingHom.map_det, h0, map_zero]
  have hNq_det : (NR.map (evq q)).det ≠ 0 := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact fun h0 ↦ hNR_det ((injective_iff_map_eq_zero (evq q)).mp (evq_injective hq) _ h0)
  let z : Fin D → B :=
    fun k ↦ ⟨evqMat q n r (X k), hAB ⟨X k, (Classical.choose_spec (hX_ex k)).1, rfl⟩⟩
  have hz_li : LinearIndependent F z := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    have hvec : Matrix.vecMul c (NR.map (evq q)) = 0 := by
      ext l
      have hval := congrFun (congrFun (congrArg (Subalgebra.val B).toLinearMap hc) (σ l).1) (σ l).2
      rw [map_sum, map_zero, Matrix.sum_apply] at hval
      simpa [z, NR, evqMat, mapMatAlgHom, Matrix.vecMul, dotProduct] using hval
    have hc0 : c = 0 := by
      calc c = Matrix.vecMul c 1 := by simp
        _ = Matrix.vecMul c ((NR.map (evq q)) * (NR.map (evq q))⁻¹) := by
              rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hNq_det)]
        _ = 0 := by rw [← Matrix.vecMul_vecMul, hvec]; simp
    exact fun k ↦ congrFun hc0 k
  simpa using hz_li.fintype_card_le_finrank

private lemma mapMatrix_toMat_genE {S : Type*} [CommRing S] (φ : LaurentPolynomial ℚ →+* S)
    {t : Sˣ} (ht : Units.map (φ : LaurentPolynomial ℚ →* S) laurentU = t) {n r : ℕ}
    (i : Fin (n - 1)) : φ.mapMatrix (toMat _ n r (genE laurentU i)) = toMat S n r (genE t i) := by
  subst ht; exact mapMatrix_toMat_chevalleyOp φ _ _ _ _ fun _ _ _ ↦ by split_ifs <;> simp

private lemma mapMatrix_toMat_genF {S : Type*} [CommRing S] (φ : LaurentPolynomial ℚ →+* S)
    {t : Sˣ} (ht : Units.map (φ : LaurentPolynomial ℚ →* S) laurentU = t) {n r : ℕ}
    (i : Fin (n - 1)) : φ.mapMatrix (toMat _ n r (genF laurentU i)) = toMat S n r (genF t i) := by
  subst ht; exact mapMatrix_toMat_chevalleyOp φ _ _ _ _ fun _ _ _ ↦ by split_ifs <;> simp

/-- **Quantum Schur–Weyl duality (first centralizer theorem):** over a characteristic-zero field `F`
with a parameter `q : Fˣ` transcendental over `ℚ`, the centralizer of the Jimbo type-A Hecke
algebra action on `V^{⊗r}` equals the image of the quantum group `U_q(gl_n)`. -/
theorem centralizer_jimbo_eq_range_stdRepTensor
    {F : Type u} [Field F] [CharZero F] {q : Fˣ}
    (hq : Transcendental ℚ (q : F)) (n r : ℕ) :
    Subalgebra.centralizer F (Set.range (TauCeti.TypeAHeckeAlgebra.jimbo (Fin n) q (n := r))) =
      (QuantumGroup.UqGl.stdRepTensor F (sub_inv_ne_zero_of_transcendental hq) n r).range := by
  have hle : (stdRepTensor F (sub_inv_ne_zero_of_transcendental hq) n r).range ≤
      Subalgebra.centralizer F (Set.range (jimbo (Fin n) q (n := r))) := by
    rintro _ ⟨x, rfl⟩; rw [Subalgebra.mem_centralizer_iff]; rintro _ ⟨h, rfl⟩
    exact (commute_stdRepTensor_jimbo (sub_inv_ne_zero_of_transcendental hq) x h).symm.eq
  refine (Subalgebra.eq_of_le_of_finrank_le hle ?_).symm; rw [finrank_centralizer_jimbo F q n r]
  let A_R := Algebra.adjoin ℚ
    (Set.range (fun i : Fin (n - 1) ↦ toMat _ n r (genE laurentU i)) ∪
     Set.range (fun i : Fin (n - 1) ↦ toMat _ n r (genF laurentU i)) ∪
     Set.range (fun j : Fin n ↦ toMat _ n r (genD laurentU j)))
  let B_F := (stdRepTensor F (sub_inv_ne_zero_of_transcendental hq) n r).range.map
    (toMat F n r).toAlgHom
  have hAB : A_R.map (evqMat q n r) ≤ B_F.restrictScalars ℚ := by
    rw [AlgHom.map_adjoin, Algebra.adjoin_le_iff]
    rintro _ ⟨M, ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨j, rfl⟩), rfl⟩
    · refine ⟨genE q i, ⟨e (q : F) i, Finsupp.lhom_ext' fun w ↦ LinearMap.ext_ring ?_⟩,
        (mapMatrix_toMat_genE (evq q) (units_map_evq_laurentU q) i).symm⟩
      change stdRepTensor F _ n r (e (q : F) i) (Finsupp.single w 1) = genE q i (Finsupp.single w 1)
      simp only [genE, chevalleyOp, Finsupp.lsum_single, LinearMap.toSpanSingleton_apply, one_smul,
        stdRepTensor_e_single, Units.val_inv_eq_inv_val]
    · refine ⟨genF q i, ⟨f (q : F) i, Finsupp.lhom_ext' fun w ↦ LinearMap.ext_ring ?_⟩,
        (mapMatrix_toMat_genF (evq q) (units_map_evq_laurentU q) i).symm⟩
      change stdRepTensor F _ n r (f (q : F) i) (Finsupp.single w 1) = genF q i (Finsupp.single w 1)
      simp only [genF, chevalleyOp, Finsupp.lsum_single, LinearMap.toSpanSingleton_apply, one_smul,
        stdRepTensor_f_single, Units.val_inv_eq_inv_val]
    · exact ⟨genD q j, genD_mem_range_stdRepTensor hq j,
        (mapMatrix_toMat_genD (evq q) (units_map_evq_laurentU q) j).symm⟩
  have h1_le : (Subalgebra.centralizer ℚ (Set.range (jimbo (Fin n) (1 : ℚˣ) (n := r)))).map
      (toMat ℚ n r).toAlgHom ≤ A_R.map (ev1Mat n r) := by
    rw [show A_R.map (ev1Mat n r) =
        (Algebra.adjoin ℚ (Set.range (genE (1 : ℚˣ) (n := n) (r := r)) ∪
          Set.range (genF (1 : ℚˣ) (n := n) (r := r)) ∪
          Set.range (genD (1 : ℚˣ) (n := n) (r := r)))).map (toMat ℚ n r).toAlgHom by
      rw [AlgHom.map_adjoin, AlgHom.map_adjoin]; congr 1
      simp only [Set.image_union, ← Set.range_comp, Function.comp_def]
      rw [show (fun i ↦ ev1Mat n r (toMat _ n r (genE laurentU i))) = fun i ↦ toMat ℚ n r (genE 1 i)
            from funext fun i ↦ mapMatrix_toMat_genE ev1 units_map_ev1_laurentU i,
          show (fun i ↦ ev1Mat n r (toMat _ n r (genF laurentU i))) = fun i ↦ toMat ℚ n r (genF 1 i)
            from funext fun i ↦ mapMatrix_toMat_genF ev1 units_map_ev1_laurentU i,
          show (fun j ↦ ev1Mat n r (toMat _ n r (genD laurentU j))) = fun j ↦ toMat ℚ n r (genD 1 j)
            from funext fun j ↦ mapMatrix_toMat_genD ev1 units_map_ev1_laurentU j]; rfl]
    exact Subalgebra.map_mono (centralizer_jimbo_one_le_classicalAlg n r)
  have hD : Nat.card (Σ p : WeakComposition n r × WeakComposition n r, DoubleCosetRep p.1 p.2) ≤
      Module.finrank ℚ (A_R.map (ev1Mat n r)) := by
    rw [← finrank_centralizer_jimbo ℚ (1 : ℚˣ) n r, ← LinearEquiv.finrank_eq
      (Subalgebra.equivMapOfInjective _ (toMat ℚ n r).toAlgHom
        (toMat ℚ n r).injective).symm.toLinearEquiv]
    exact Submodule.finrank_mono (show ((Subalgebra.centralizer ℚ
      (Set.range (jimbo (Fin n) (1 : ℚˣ) (n := r)))).map (toMat ℚ n r).toAlgHom).toSubmodule ≤
      (A_R.map (ev1Mat n r)).toSubmodule from h1_le)
  rw [← LinearEquiv.finrank_eq (Subalgebra.equivMapOfInjective _ (toMat F n r).toAlgHom
    (toMat F n r).injective).symm.toLinearEquiv]
  exact finrank_le_of_laurent_deformation hq hAB hD

/-- **Quantum Schur–Weyl duality (second centralizer theorem):** over a characteristic-zero field
`F` with a parameter `q : Fˣ` transcendental over `ℚ`, the centralizer of the `U_q(gl_n)` action
on `V^{⊗r}` equals the image of the Jimbo type-A Hecke algebra action. -/
theorem centralizer_stdRepTensor_eq_range_jimbo
    {F : Type u} [Field F] [CharZero F] {q : Fˣ}
    (hq : Transcendental ℚ (q : F)) (n r : ℕ) :
    Subalgebra.centralizer F
      (Set.range (QuantumGroup.UqGl.stdRepTensor F (sub_inv_ne_zero_of_transcendental hq) n r)) =
      (TauCeti.TypeAHeckeAlgebra.jimbo (Fin n) q (n := r)).range := by
  have : IsSemisimpleRing (TypeAHeckeAlgebra F q r) :=
    isSemisimpleRing_typeAHeckeAlgebra_of_transcendental hq r
  have : Module.Finite (Module.End (jimbo (Fin n) q (n := r)).range ((Fin r → Fin n) →₀ F))
      ((Fin r → Fin n) →₀ F) := Module.Finite.of_restrictScalars_finite F _ _
  rw [show Set.range (stdRepTensor F (sub_inv_ne_zero_of_transcendental hq) n r) =
      ((stdRepTensor F (sub_inv_ne_zero_of_transcendental hq) n r).range : Set _) from rfl,
    ← centralizer_jimbo_eq_range_stdRepTensor hq n r]
  exact AlgHom.centralizer_centralizer_range (jimbo (Fin n) q (n := r))

/-! ### 6. Sharpness witness at `q^2 = -1` -/

/-- When `q^2 = -1`, the type-A Hecke algebra `H_q(S_2)` is not semisimple, since `T_0 - q` is a
nonzero nilpotent element of the commutative algebra `H_q(S_2)`. -/
theorem not_isSemisimpleRing_typeAHeckeAlgebra_two_of_sq_eq_neg_one
    {K : Type u} [Field K] {q : Kˣ} (hq : (q : K) ^ 2 = -1) :
    ¬ IsSemisimpleRing (TauCeti.TypeAHeckeAlgebra K q 2) := by
  intro hss
  let e : TypeAHeckeAlgebra K q 2 := T q 0 - algebraMap K _ (q : K)
  have hqinv : ((q⁻¹ : Kˣ) : K) = -(q : K) := by
    rw [Units.val_inv_eq_inv_val]
    exact (eq_inv_of_mul_eq_one_right (by rw [mul_neg, ← sq, hq, neg_neg])).symm
  have he2 : e * e = 0 := by
    have hquad := T_sub_algebraMap_mul_T_add_algebraMap_eq_zero (R := K) (q := q) (n := 2) 0
    rwa [hqinv, map_neg, ← sub_eq_add_neg] at hquad
  let I : Ideal (TypeAHeckeAlgebra K q 2) := Ideal.span {e}
  obtain ⟨J, hIJ⟩ := exists_isCompl I
  obtain ⟨x, hx, y, hy, hxy⟩ :=
    Submodule.mem_sup.mp (show (1 : _) ∈ I ⊔ J by rw [hIJ.sup_eq_top]; trivial)
  have hex : e * x = 0 := by
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
    rw [smul_eq_mul, ← mul_assoc, (commute_of_le_two (le_refl 2) e a).eq, mul_assoc, he2, mul_zero]
  have hey : e = e * y := by nth_rw 1 [← mul_one e]; rw [← hxy, mul_add, hex, zero_add]
  have he0 : e = 0 := by
    have hmem : e ∈ I ⊓ J := ⟨Ideal.subset_span (Set.mem_singleton e), hey ▸ J.mul_mem_left e hy⟩
    rwa [hIJ.inf_eq_bot] at hmem
  let cs := permCoxeterSystem 2
  have hrepr := congrArg (fun x ↦ (basisTw q cs).repr x (cs.simple 0)) he0
  simp only [e, map_sub, Finsupp.sub_apply, Algebra.algebraMap_eq_smul_one, map_smul,
    Finsupp.smul_apply, map_zero, Finsupp.coe_zero, Pi.zero_apply,
    show T q (0 : Fin (2 - 1)) = basisTw q cs (cs.simple 0) by rw [coe_basisTw, Tw_simple],
    show (1 : TypeAHeckeAlgebra K q 2) = basisTw q cs 1 by rw [coe_basisTw, Tw_one],
    Module.Basis.repr_self, Finsupp.single_eq_same, Finsupp.single_apply,
    (cs.simple_ne_one 0).symm, ↓reduceIte, smul_zero, sub_zero, one_ne_zero] at hrepr

end HeckeAlgebra
