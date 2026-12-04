module

public import PaperLib.RingTheory.Noncommutative.EichlerCancellationFdn.EichlerStrongApprox
public import PaperLib.RingTheory.Noncommutative.EichlerCancellationFdn.SwanLocallyFree
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Reindex
public import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
public import PaperLib.RingTheory.Noncommutative.EichlerCancellationFdn.EichlerCapstoneCore

/-!
# Eichler-Swan Cancellation Theorem for Orders (Main Capstone)

Continuation of `EichlerCapstoneCore`, proving commutative determinant lifting,
Morita column-space retractions, and the full Eichler-Swan cancellation theorems
for matrix and semisimple orders over PIDs.
-/

public section

namespace PaperLib.RingTheory.Noncommutative.EichlerCancellationFdn.EichlerCapstone

open PaperLib.RingTheory.Noncommutative.StrongApproximation
open PaperLib.RingTheory.Noncommutative.EichlerCancellationFdn.SwanLocallyFree
open PaperLib.RingTheory.Noncommutative.EichlerCancellationFdn.EichlerCapstoneCore

universe u

private noncomputable def liftLocalizationRingHom {A B : Type*} [CommRing A] [Ring B]
    (S : Submonoid A) (g : A →+* B) (hg : ∀ s : S, IsUnit (g s)) : Localization S →+* B where
  toFun z := Localization.liftOn z (fun a s => g a * ↑(hg s).unit⁻¹) (by
    intro a c b d h
    have hmul_inv : ∀ s : S, g s * ↑(hg s).unit⁻¹ = 1 := fun s => by
      have hs := (hg s).unit.mul_inv
      rwa [(hg s).unit_spec] at hs
    have hinv_mul : ∀ s : S, ↑(hg s).unit⁻¹ * g s = 1 := fun s => by
      have hs := (hg s).unit.inv_mul
      rwa [(hg s).unit_spec] at hs
    rw [Localization.r_iff_exists] at h
    rcases h with ⟨k, hk⟩
    have hgk : g k * (g d * g a) = g k * (g b * g c) := by
      simpa only [map_mul] using congrArg g hk
    have hmul : g d * g a = g b * g c := (hg k).mul_left_cancel hgk
    have hcd : Commute (g c) ↑(hg d).unit⁻¹ := by
      have hc : Commute (g c) (hg d).unit := by
        simpa only [IsUnit.unit_spec] using Commute.map (Commute.all c d.1) g
      exact hc.units_inv_right
    calc
      g a * ↑(hg b).unit⁻¹
        = ↑(hg d).unit⁻¹ * (g d * g a) * ↑(hg b).unit⁻¹ := by
            rw [← mul_assoc, hinv_mul d, one_mul]
      _ = ↑(hg d).unit⁻¹ * (g b * g c) * ↑(hg b).unit⁻¹ := by rw [hmul]
      _ = ↑(hg d).unit⁻¹ * g c * (g b * ↑(hg b).unit⁻¹) := by
            have hbc : g b * g c = g c * g b := by rw [← map_mul, ← map_mul, mul_comm]
            rw [hbc]; simp only [mul_assoc]
      _ = ↑(hg d).unit⁻¹ * g c := by rw [hmul_inv b, mul_one]
      _ = g c * ↑(hg d).unit⁻¹ := hcd.symm.eq)
  map_one' := by
    have h1 : (1 : Localization S) = Localization.mk 1 1 := by
      rw [Localization.mk_one_eq_algebraMap, map_one]
    rw [h1]
    simp only [Localization.liftOn_mk, map_one, one_mul]
    apply (hg 1).mul_left_cancel
    have hs := (hg 1).unit.mul_inv
    rw [(hg 1).unit_spec] at hs
    rw [hs, Submonoid.coe_one, map_one, mul_one]
  map_mul' x y := by
    have hmul_inv : ∀ s : S, g s * ↑(hg s).unit⁻¹ = 1 := fun s => by
      have hs := (hg s).unit.mul_inv
      rwa [(hg s).unit_spec] at hs
    induction x using Localization.ind with | _ p =>
    induction y using Localization.ind with | _ q =>
    rcases p with ⟨a, b⟩
    rcases q with ⟨c, d⟩
    rw [Localization.mk_mul]
    simp only [Localization.liftOn_mk, map_mul]
    have hcomm : Commute (g c) ↑(hg b).unit⁻¹ := by
      have hc : Commute (g c) (hg b).unit := by
        simpa only [IsUnit.unit_spec] using Commute.map (Commute.all c b.1) g
      exact hc.units_inv_right
    have hinv : (↑(hg (b * d)).unit⁻¹ : B) = ↑(hg b).unit⁻¹ * ↑(hg d).unit⁻¹ := by
      apply (hg (b * d)).mul_left_cancel
      rw [hmul_inv (b * d), Submonoid.coe_mul, mul_comm b.1 d.1, map_mul]
      calc
        1 = g d * 1 * ↑(hg d).unit⁻¹ := by rw [mul_one, hmul_inv d]
        _ = g d * (g b * ↑(hg b).unit⁻¹) * ↑(hg d).unit⁻¹ := by rw [hmul_inv b]
        _ = g d * g b * (↑(hg b).unit⁻¹ * ↑(hg d).unit⁻¹) := by simp only [mul_assoc]
    rw [hinv]
    calc
      g a * g c * (↑(hg b).unit⁻¹ * ↑(hg d).unit⁻¹)
        = g a * (g c * ↑(hg b).unit⁻¹) * ↑(hg d).unit⁻¹ := by simp only [mul_assoc]
      _ = g a * (↑(hg b).unit⁻¹ * g c) * ↑(hg d).unit⁻¹ := by rw [hcomm.eq]
      _ = g a * ↑(hg b).unit⁻¹ * (g c * ↑(hg d).unit⁻¹) := by simp only [mul_assoc]
  map_zero' := by
    have h0 : (0 : Localization S) = Localization.mk 0 1 := by
      rw [Localization.mk_one_eq_algebraMap, map_zero]
    rw [h0]
    simp only [Localization.liftOn_mk, map_zero, zero_mul]
  map_add' x y := by
    have hmul_inv : ∀ s : S, g s * ↑(hg s).unit⁻¹ = 1 := fun s => by
      have hs := (hg s).unit.mul_inv
      rwa [(hg s).unit_spec] at hs
    induction x using Localization.ind with | _ p =>
    induction y using Localization.ind with | _ q =>
    rcases p with ⟨a, b⟩
    rcases q with ⟨c, d⟩
    rw [Localization.add_mk]
    simp only [Localization.liftOn_mk, map_add, map_mul]
    have hinv₁ : (↑(hg (b * d)).unit⁻¹ : B) = ↑(hg b).unit⁻¹ * ↑(hg d).unit⁻¹ := by
      apply (hg (b * d)).mul_left_cancel
      rw [hmul_inv (b * d), Submonoid.coe_mul, mul_comm b.1 d.1, map_mul]
      calc
        1 = g d * 1 * ↑(hg d).unit⁻¹ := by rw [mul_one, hmul_inv d]
        _ = g d * (g b * ↑(hg b).unit⁻¹) * ↑(hg d).unit⁻¹ := by rw [hmul_inv b]
        _ = g d * g b * (↑(hg b).unit⁻¹ * ↑(hg d).unit⁻¹) := by simp only [mul_assoc]
    have hinv₂ : (↑(hg (b * d)).unit⁻¹ : B) = ↑(hg d).unit⁻¹ * ↑(hg b).unit⁻¹ := by
      apply (hg (b * d)).mul_left_cancel
      rw [hmul_inv (b * d), Submonoid.coe_mul, map_mul]
      calc
        1 = g b * 1 * ↑(hg b).unit⁻¹ := by rw [mul_one, hmul_inv b]
        _ = g b * (g d * ↑(hg d).unit⁻¹) * ↑(hg b).unit⁻¹ := by rw [hmul_inv d]
        _ = g b * g d * (↑(hg d).unit⁻¹ * ↑(hg b).unit⁻¹) := by simp only [mul_assoc]
    rw [add_mul, add_comm]
    congr 1
    · rw [hinv₂, ← map_mul, mul_comm d.1 a, map_mul]
      calc
        g a * g d * (↑(hg d).unit⁻¹ * ↑(hg b).unit⁻¹)
          = g a * (g d * ↑(hg d).unit⁻¹) * ↑(hg b).unit⁻¹ := by simp only [mul_assoc]
        _ = g a * 1 * ↑(hg b).unit⁻¹ := by rw [hmul_inv d]
        _ = g a * ↑(hg b).unit⁻¹ := by rw [mul_one]
    · rw [hinv₁, ← map_mul, mul_comm b.1 c, map_mul]
      calc
        g c * g b * (↑(hg b).unit⁻¹ * ↑(hg d).unit⁻¹)
          = g c * (g b * ↑(hg b).unit⁻¹) * ↑(hg d).unit⁻¹ := by simp only [mul_assoc]
        _ = g c * 1 * ↑(hg d).unit⁻¹ := by rw [hmul_inv b]
        _ = g c * ↑(hg d).unit⁻¹ := by rw [mul_one]

private lemma liftLocalizationRingHom_algebraMap {A B : Type*} [CommRing A] [Ring B]
    (S : Submonoid A) (g : A →+* B) (hg : ∀ s : S, IsUnit (g s)) (a : A) :
    liftLocalizationRingHom S g hg (algebraMap A (Localization S) a) = g a := by
  rw [← Localization.mk_one_eq_algebraMap]
  simp only [liftLocalizationRingHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    Localization.liftOn_mk]
  have h1 : (↑(hg 1).unit⁻¹ : B) = 1 := by
    apply (hg 1).mul_left_cancel
    have hs := (hg 1).unit.mul_inv
    rw [(hg 1).unit_spec] at hs
    rw [hs, Submonoid.coe_one, map_one, mul_one]
  rw [h1, mul_one]

private def finSuccSumEquiv (m : ℕ) : Fin (m + 1) ≃ Unit ⊕ Fin m where
  toFun := Fin.cases (Sum.inl ()) Sum.inr
  invFun := Sum.elim (fun _ => 0) Fin.succ
  left_inv i := Fin.cases rfl (fun _ => rfl) i
  right_inv x := by rcases x with ⟨⟩ | i <;> rfl

private lemma matrixBlockRingEquiv_apply {R : Type*} [CommRing R] {m n : ℕ}
    (M : Matrix (Fin m) (Fin m) (Matrix (Fin n) (Fin n) R)) (x y : Fin (m * n)) :
    matrixBlockRingEquiv R m n M x y =
      M (finProdFinEquiv.symm x).1 (finProdFinEquiv.symm y).1
        (finProdFinEquiv.symm x).2 (finProdFinEquiv.symm y).2 := rfl

private lemma det_matrixBlock_of_comm_of_isUnit {R C : Type*} [CommRing R] [CommRing C]
    {m n : ℕ} (f : C →+* Matrix (Fin n) (Fin n) R) (M : Matrix (Fin (m + 1)) (Fin (m + 1)) C)
    (hu : IsUnit (M 0 0))
    (ih : ∀ N : Matrix (Fin m) (Fin m) C,
      (matrixBlockRingEquiv R m n (f.mapMatrix N)).det = (f N.det).det) :
    (matrixBlockRingEquiv R (m + 1) n (f.mapMatrix M)).det = (f M.det).det := by
  let u : Cˣ := hu.unit
  have hu_eq : (u : C) = M 0 0 := hu.unit_spec
  let A : Matrix Unit Unit C := Matrix.of fun _ _ => M 0 0
  let B : Matrix Unit (Fin m) C := Matrix.of fun _ j => M 0 j.succ
  let C₁ : Matrix (Fin m) Unit C := Matrix.of fun i _ => M i.succ 0
  let D : Matrix (Fin m) (Fin m) C := Matrix.of fun i j => M i.succ j.succ
  let : Invertible A :=
    { invOf := Matrix.of fun _ _ => ↑u⁻¹
      invOf_mul_self := by
        ext ⟨⟩ ⟨⟩
        simp only [A, Matrix.mul_apply, Fintype.sum_unique, Matrix.of_apply, Matrix.one_apply_eq,
          ← hu_eq, Units.inv_mul]
      mul_invOf_self := by
        ext ⟨⟩ ⟨⟩
        simp only [A, Matrix.mul_apply, Fintype.sum_unique, Matrix.of_apply, Matrix.one_apply_eq,
          ← hu_eq, Units.mul_inv] }
  let S_C : Matrix (Fin m) (Fin m) C := D - C₁ * ⅟A * B
  have hM_blocks :
      Matrix.reindex (finSuccSumEquiv m) (finSuccSumEquiv m) M = Matrix.fromBlocks A B C₁ D := by
    ext x y
    rcases x with ⟨⟩ | i <;> rcases y with ⟨⟩ | j <;>
      simp [finSuccSumEquiv, A, B, C₁, D]
  have hM_det : M.det = M 0 0 * S_C.det := by
    rw [← Matrix.det_reindex_self (finSuccSumEquiv m) M, hM_blocks, Matrix.det_fromBlocks₁₁]
    simp only [Matrix.det_unique, A, Matrix.of_apply, S_C]
  let e_blk : Fin ((m + 1) * n) ≃ Fin n ⊕ Fin (m * n) :=
    finProdFinEquiv.symm.trans
      (((finSuccSumEquiv m).prodCongr (Equiv.refl (Fin n))).trans
        ((Equiv.sumProdDistrib Unit (Fin m) (Fin n)).trans
          ((Equiv.punitProd (Fin n)).sumCongr finProdFinEquiv)))
  have he_inl : ∀ r : Fin n, finProdFinEquiv.symm (e_blk.symm (Sum.inl r)) = (0, r) := fun r => by
    simp [e_blk, finSuccSumEquiv]
  have he_inr : ∀ p : Fin (m * n),
      finProdFinEquiv.symm (e_blk.symm (Sum.inr p)) =
        ((finProdFinEquiv.symm p).1.succ, (finProdFinEquiv.symm p).2) := fun p => by
    simp [e_blk, finSuccSumEquiv]
  let A_blk : Matrix (Fin n) (Fin n) R := f (M 0 0)
  let B_blk : Matrix (Fin n) (Fin (m * n)) R := Matrix.of fun r q =>
    let p := finProdFinEquiv.symm q
    f (M 0 p.1.succ) r p.2
  let C_blk : Matrix (Fin (m * n)) (Fin n) R := Matrix.of fun p s =>
    let q := finProdFinEquiv.symm p
    f (M q.1.succ 0) q.2 s
  let D_blk : Matrix (Fin (m * n)) (Fin (m * n)) R :=
    matrixBlockRingEquiv R m n (f.mapMatrix D)
  let : Invertible A_blk :=
    { invOf := f ↑u⁻¹
      invOf_mul_self := by
        simp only [A_blk, ← hu_eq, ← map_mul, Units.inv_mul, map_one]
      mul_invOf_self := by
        simp only [A_blk, ← hu_eq, ← map_mul, Units.mul_inv, map_one] }
  have hMB_blocks :
      Matrix.reindex e_blk e_blk (matrixBlockRingEquiv R (m + 1) n (f.mapMatrix M)) =
        Matrix.fromBlocks A_blk B_blk C_blk D_blk := by
    ext x y
    rcases x with r | p <;> rcases y with s | q <;>
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, matrixBlockRingEquiv_apply,
        he_inl, he_inr, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, RingHom.mapMatrix_apply,
        Matrix.map_apply, A_blk, B_blk, C_blk, D_blk, D, Matrix.of_apply]
  have hSchur :
      D_blk - C_blk * ⅟A_blk * B_blk = matrixBlockRingEquiv R m n (f.mapMatrix S_C) := by
    ext x y
    rw [Matrix.sub_apply, matrixBlockRingEquiv_apply, RingHom.mapMatrix_apply, Matrix.map_apply]
    have hSC_xy : S_C (finProdFinEquiv.symm x).1 (finProdFinEquiv.symm y).1 =
        M (finProdFinEquiv.symm x).1.succ (finProdFinEquiv.symm y).1.succ -
          M (finProdFinEquiv.symm x).1.succ 0 * ↑u⁻¹ * M 0 (finProdFinEquiv.symm y).1.succ := by
      simp only [S_C, Matrix.sub_apply, D, C₁, B, Matrix.mul_apply, Fintype.sum_unique,
        Matrix.of_apply]
      rfl
    rw [hSC_xy, map_sub, map_mul, map_mul, Matrix.sub_apply]
    congr 1
  rw [← Matrix.det_reindex_self e_blk, hMB_blocks, Matrix.det_fromBlocks₁₁, hSchur, ih S_C,
    hM_det, map_mul, Matrix.det_mul]

/-- Bourbaki's block-determinant identity for matrices with commuting blocks:
if `f : C →+* Matrix (Fin n) (Fin n) R` is a ring homomorphism from a commutative ring `C`,
then for any `M : Matrix (Fin m) (Fin m) C`, the determinant of the flattened `(m * n) × (m * n)`
matrix `matrixBlockRingEquiv R m n (f.mapMatrix M)` equals `(f M.det).det`. -/
lemma det_matrixBlock_of_comm {R C : Type*} [CommRing R] [CommRing C]
    (m n : ℕ) (f : C →+* Matrix (Fin n) (Fin n) R) (M : Matrix (Fin m) (Fin m) C) :
    (matrixBlockRingEquiv R m n (f.mapMatrix M)).det = (f M.det).det := by
  induction m generalizing R C with
  | zero =>
    simp [Matrix.det_isEmpty]
  | succ m ih =>
    let fX : Polynomial C →+* Matrix (Fin n) (Fin n) (Polynomial R) :=
      Polynomial.eval₂RingHom' (Polynomial.C.mapMatrix.comp f)
        ((Polynomial.X : Polynomial R) • (1 : Matrix (Fin n) (Fin n) (Polynomial R)))
        (fun c => by
          unfold Commute SemiconjBy
          rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul])
    have hfX_apply : ∀ q : Polynomial C,
        fX q = Polynomial.eval₂ (Polynomial.C.mapMatrix.comp f)
          ((Polynomial.X : Polynomial R) • (1 : Matrix (Fin n) (Fin n) (Polynomial R))) q :=
      fun _ => rfl
    let MX : Matrix (Fin (m + 1)) (Fin (m + 1)) (Polynomial C) :=
      Matrix.of fun i j =>
        if i = 0 ∧ j = 0 then Polynomial.X + Polynomial.C (M 0 0) else Polynomial.C (M i j)
    have hfX_a : fX (MX 0 0) = (- f (M 0 0)).charmatrix := by
      ext i j
      simp [MX, hfX_apply, Matrix.charmatrix, Matrix.scalar_apply, Matrix.diagonal_apply,
        Matrix.one_apply, RingHom.mapMatrix_apply, sub_eq_add_neg]
    let p : Polynomial R := (fX (MX 0 0)).det
    have hp_monic : p.Monic := by
      change (fX (MX 0 0)).det.Monic
      rw [hfX_a]
      exact Matrix.charpoly_monic (- f (M 0 0))
    have hp_reg : Submonoid.powers p ≤ nonZeroDivisors (Polynomial R) := by
      rw [Submonoid.powers_le]
      exact hp_monic.isRegular.mem_nonZeroDivisors
    let R' := Localization.Away p
    let C' := Localization.Away (MX 0 0)
    let g : Polynomial C →+* Matrix (Fin n) (Fin n) R' :=
      (algebraMap (Polynomial R) R').mapMatrix.comp fX
    have hg_unit : ∀ s : Submonoid.powers (MX 0 0), IsUnit (g s) := by
      rintro ⟨x, k, rfl⟩
      rw [map_pow]
      refine IsUnit.pow k ?_
      rw [Matrix.isUnit_iff_isUnit_det]
      change IsUnit (((algebraMap (Polynomial R) R').mapMatrix (fX (MX 0 0))).det)
      rw [← RingHom.map_det]
      exact IsLocalization.Away.algebraMap_isUnit p
    let f' : C' →+* Matrix (Fin n) (Fin n) R' :=
      liftLocalizationRingHom (Submonoid.powers (MX 0 0)) g hg_unit
    have hf'_alg : ∀ q : Polynomial C, f' (algebraMap (Polynomial C) C' q) = g q :=
      liftLocalizationRingHom_algebraMap (Submonoid.powers (MX 0 0)) g hg_unit
    let M' : Matrix (Fin (m + 1)) (Fin (m + 1)) C' :=
      MX.map (algebraMap (Polynomial C) C')
    have hM'_unit : IsUnit (M' 0 0) :=
      IsLocalization.Away.algebraMap_isUnit (MX 0 0)
    have hloc :
        (matrixBlockRingEquiv R' (m + 1) n (f'.mapMatrix M')).det = (f' M'.det).det :=
      det_matrixBlock_of_comm_of_isUnit f' M' hM'_unit (ih f')
    have hpoly :
        (matrixBlockRingEquiv (Polynomial R) (m + 1) n (fX.mapMatrix MX)).det =
          (fX MX.det).det := by
      apply IsLocalization.injective R' hp_reg
      rw [RingHom.map_det, RingHom.map_det]
      have hL : (algebraMap (Polynomial R) R').mapMatrix
          (matrixBlockRingEquiv (Polynomial R) (m + 1) n (fX.mapMatrix MX)) =
          matrixBlockRingEquiv R' (m + 1) n (f'.mapMatrix M') := by
        ext x y
        simp only [RingHom.mapMatrix_apply, Matrix.map_apply, matrixBlockRingEquiv_apply,
          M', hf'_alg, g, RingHom.coe_comp, Function.comp_apply]
      have hR : (algebraMap (Polynomial R) R').mapMatrix (fX MX.det) = f' M'.det := by
        have hdet : M'.det = algebraMap (Polynomial C) C' MX.det := by
          simp only [M', ← RingHom.mapMatrix_apply, ← RingHom.map_det]
        rw [hdet, hf'_alg]
        rfl
      rw [hL, hR, hloc]
    have heval := congrArg (Polynomial.evalRingHom 0) hpoly
    rw [RingHom.map_det, RingHom.map_det] at heval
    have hX0 : (Polynomial.evalRingHom 0).mapMatrix
        ((Polynomial.X : Polynomial R) • (1 : Matrix (Fin n) (Fin n) (Polynomial R))) = 0 := by
      ext i j
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply,
        Matrix.zero_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
      split_ifs <;> simp
    have hcomp : ∀ q : Polynomial C,
        (Polynomial.evalRingHom 0).mapMatrix (fX q) = f (Polynomial.evalRingHom 0 q) := by
      intro q
      induction q using Polynomial.induction_on' with
      | add p₁ p₂ hp₁ hp₂ => simp only [map_add, hp₁, hp₂]
      | monomial k c =>
        simp only [hfX_apply, Polynomial.eval₂_monomial, RingHom.coe_comp, Function.comp_apply,
          map_mul, map_pow, hX0, Polynomial.coe_evalRingHom, Polynomial.eval_monomial]
        cases k with
        | zero =>
          ext i j
          simp [Matrix.map_apply]
        | succ k =>
          simp only [zero_pow (Nat.succ_ne_zero k), mul_zero, map_zero]
    have hMX0 : MX.map (Polynomial.evalRingHom 0) = M := by
      ext i j
      simp only [MX, Matrix.map_apply, Matrix.of_apply]
      split_ifs with h
      · rcases h with ⟨rfl, rfl⟩
        simp
      · simp
    have hL0 : (Polynomial.evalRingHom 0).mapMatrix
        (matrixBlockRingEquiv (Polynomial R) (m + 1) n (fX.mapMatrix MX)) =
        matrixBlockRingEquiv R (m + 1) n (f.mapMatrix M) := by
      ext x y
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, matrixBlockRingEquiv_apply]
      have h1 := congrFun (congrFun
        (hcomp (MX (finProdFinEquiv.symm x).1 (finProdFinEquiv.symm y).1))
        (finProdFinEquiv.symm x).2) (finProdFinEquiv.symm y).2
      simpa only [RingHom.mapMatrix_apply, Matrix.map_apply, ← hMX0] using h1
    have hR0 : (Polynomial.evalRingHom 0).mapMatrix (fX MX.det) = f M.det := by
      rw [hcomp, RingHom.map_det]
      simp only [RingHom.mapMatrix_apply, hMX0]
    rw [← hL0, ← hR0, heval]

/-- For a commutative ring `Λ₂`, the reduced norm of any `G₂ ∈ MatGL (r + s) Λ₂` is realized
by a diagonal matrix in `MatGL r Λ₂` via `diagUnitGL r (det G₂)`. -/
lemma exists_gl_comm_same_semisimpleRankDet {R Λ₂ : Type*}
    [CommRing R] [CommRing Λ₂] {ι : Type*} (d : ι → ℕ)
    (r s : ℕ) [NeZero r]
    (j₂ : Λ₂ →+* ∀ i, Matrix (Fin (d i)) (Fin (d i)) R)
    (G₂ : MatGL (r + s) Λ₂) :
    ∃ g₂ : MatGL r Λ₂,
      semisimpleRankDet R d r (mapMatGL j₂ r g₂) =
        semisimpleRankDet R d (r + s) (mapMatGL j₂ (r + s) G₂) := by
  let u : Λ₂ˣ := ⟨G₂.val.det, G₂.inv.det,
    by rw [← Matrix.det_mul, G₂.val_inv, Matrix.det_one],
    by rw [← Matrix.det_mul, G₂.inv_val, Matrix.det_one]⟩
  let g₂ : MatGL r Λ₂ :=
    ⟨Matrix.diagonal fun k : Fin r => if k = 0 then u.val else 1,
     Matrix.diagonal fun k : Fin r => if k = 0 then u.inv else 1,
     by
       rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
       congr 1
       funext k
       split_ifs
       · exact u.val_inv
       · exact mul_one 1,
     by
       rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
       congr 1
       funext k
       split_ifs
       · exact u.inv_val
       · exact mul_one 1⟩
  have hg₂_det : g₂.val.det = G₂.val.det := by
    change (Matrix.diagonal fun k : Fin r => if k = 0 then u.val else 1).det = u.val
    simp [Matrix.det_diagonal]
  refine ⟨g₂, ?_⟩
  funext i
  apply Units.ext
  let f : Λ₂ →+* Matrix (Fin (d i)) (Fin (d i)) R := (Pi.evalRingHom _ i).comp j₂
  have h1 : (semisimpleRankDet R d r (mapMatGL j₂ r g₂) i).val =
      (matrixBlockRingEquiv R r (d i) (f.mapMatrix g₂.val)).det := rfl
  have h2 : (semisimpleRankDet R d (r + s) (mapMatGL j₂ (r + s) G₂) i).val =
      (matrixBlockRingEquiv R (r + s) (d i) (f.mapMatrix G₂.val)).det := rfl
  rw [h1, h2, det_matrixBlock_of_comm, det_matrixBlock_of_comm, hg₂_det]

/-- **Eichler-Swan Cancellation for Milnor Modules with Commutative Quotient `Λ₂`**:
Unconditional cancellation whenever `Λ₂` is commutative (e.g. a commutative conductor
quotient `Λ / I`). -/
theorem eichler_swan_cancel_milnorModule_of_comm {R Λ Λ₂ : Type*}
    [CommRing R] [IsDedekindDomain R] [Ring Λ] [CommRing Λ₂]
    {ι : Type*} (d : ι → ℕ) [∀ i, NeZero (d i)] (r s : ℕ) [NeZero r]
    (S : Finset (IsDedekindDomain.HeightOneSpectrum R))
    (e : IsDedekindDomain.HeightOneSpectrum R → ℕ) (he : ∀ p ∈ S, 0 < e p)
    (MS : MilnorSquare Λ
      (∀ i, Matrix (Fin (d i)) (Fin (d i)) R)
      Λ₂
      (∀ i, Matrix (Fin (d i)) (Fin (d i)) (R ⧸ ∏ p ∈ S, p.asIdeal ^ e p)))
    (hj₁ : MS.j₁ = semisimpleQuotHom R d (∏ p ∈ S, p.asIdeal ^ e p))
    {u v : MatGL r (∀ i, Matrix (Fin (d i)) (Fin (d i)) (R ⧸ ∏ p ∈ S, p.asIdeal ^ e p))}
    (G₁ : MatGL (r + s) (∀ i, Matrix (Fin (d i)) (Fin (d i)) R))
    (G₂ : MatGL (r + s) Λ₂)
    (hstab : blockDiagMatGL u (1 : MatGL s _) =
      mapMatGL MS.j₂ (r + s) G₂ * blockDiagMatGL v 1 * mapMatGL MS.j₁ (r + s) G₁) :
    Nonempty (MilnorModuleRank MS r u ≃ₗ[Λ] MilnorModuleRank MS r v) :=
  eichler_swan_cancel_milnorModuleRank d r s S e he MS hj₁ G₁ G₂ hstab
    (exists_gl_comm_same_semisimpleRankDet d r s MS.j₂ G₂)

/-! ### Section 5: Unconditional Eichler-Swan Cancellation for Split Maximal Orders over PIDs -/

/-- Column vector space `R^n` equipped with the standard left `M_n(R)`-module action
by matrix-vector multiplication `Matrix.mulVec`. -/
structure ColSpace (R : Type*) (n : ℕ) where
  /-- Underlying vector `Fin n → R`. -/
  toFun : Fin n → R

@[ext]
lemma ColSpace.ext {R : Type*} {n : ℕ} {x y : ColSpace R n} (h : x.toFun = y.toFun) :
    x = y := by
  cases x; cases y; congr

instance (R : Type*) [CommRing R] (n : ℕ) : AddCommGroup (ColSpace R n) where
  add x y := ⟨x.toFun + y.toFun⟩
  zero := ⟨0⟩
  neg x := ⟨-x.toFun⟩
  nsmul k x := ⟨k • x.toFun⟩
  zsmul k x := ⟨k • x.toFun⟩
  add_assoc x y z := ColSpace.ext (add_assoc x.toFun y.toFun z.toFun)
  zero_add x := ColSpace.ext (zero_add x.toFun)
  add_zero x := ColSpace.ext (add_zero x.toFun)
  neg_add_cancel x := ColSpace.ext (neg_add_cancel x.toFun)
  add_comm x y := ColSpace.ext (add_comm x.toFun y.toFun)
  nsmul_zero x := ColSpace.ext (AddMonoid.nsmul_zero x.toFun)
  nsmul_succ k x := ColSpace.ext (AddMonoid.nsmul_succ k x.toFun)
  zsmul_zero' x := ColSpace.ext (SubNegMonoid.zsmul_zero' x.toFun)
  zsmul_succ' k x := ColSpace.ext (SubNegMonoid.zsmul_succ' k x.toFun)
  zsmul_neg' k x := ColSpace.ext (SubNegMonoid.zsmul_neg' k x.toFun)

instance (R : Type*) [CommRing R] (n : ℕ) :
    Module (Matrix (Fin n) (Fin n) R) (ColSpace R n) where
  smul A x := ⟨Matrix.mulVec A x.toFun⟩
  one_smul x := ColSpace.ext (Matrix.one_mulVec x.toFun)
  mul_smul A B x := ColSpace.ext (Matrix.mulVec_mulVec x.toFun A B).symm
  smul_zero A := ColSpace.ext (Matrix.mulVec_zero A)
  smul_add A x y := ColSpace.ext (Matrix.mulVec_add A x.toFun y.toFun)
  add_smul A B x := ColSpace.ext (Matrix.add_mulVec A B x.toFun)
  zero_smul x := ColSpace.ext (Matrix.zero_mulVec x.toFun)

/-- Over a PID `R`, every retract of a finitely generated free `M_n(R)`-module is
isomorphic as a left `M_n(R)`-module to a finite direct sum `Fin m → ColSpace R n`. -/
lemma morita_free_colSpace_of_retract {R M : Type*}
    [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    (n : ℕ) [NeZero n]
    [AddCommGroup M] [Module (Matrix (Fin n) (Fin n) R) M]
    (k : ℕ)
    (ι : M →ₗ[Matrix (Fin n) (Fin n) R] (Fin k → Matrix (Fin n) (Fin n) R))
    (π : (Fin k → Matrix (Fin n) (Fin n) R) →ₗ[Matrix (Fin n) (Fin n) R] M)
    (hπ : Function.LeftInverse π ι) :
    ∃ m : ℕ, Nonempty (M ≃ₗ[Matrix (Fin n) (Fin n) R] (Fin m → ColSpace R n)) := by
  let : Module R M := Module.compHom M (algebraMap R (Matrix (Fin n) (Fin n) R))
  have hR_smul : ∀ (r : R) (x : M),
      r • x = (algebraMap R (Matrix (Fin n) (Fin n) R) r) • x := fun _ _ => rfl
  let z : Fin n := 0
  let E : Fin n → Fin n → Matrix (Fin n) (Fin n) R :=
    fun i j => Matrix.single i j (1 : R)
  have hEmul_same : ∀ i j p, E i j * E j p = E i p := by
    intro i j p
    simp [E, Matrix.single_mul_single_same]
  have hEmul_ne : ∀ i j p q, j ≠ p → E i j * E p q = 0 := by
    intro i j p q hne
    exact Matrix.single_mul_single_of_ne 1 i j p hne 1
  have hEsum : ∑ i : Fin n, E i i = 1 := by
    ext a b
    simp only [E, Matrix.sum_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single a]
    · simp [Matrix.single_apply]
    · intro i _ hia
      simp [hia]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  have hE_mul_mat : ∀ (i : Fin n) (A : Matrix (Fin n) (Fin n) R),
      E z i * A = ∑ j : Fin n, A i j • E z j := by
    intro i A
    ext a b
    simp only [E, Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single i, Finset.sum_eq_single b]
    · simp [Matrix.single_apply]
    · intro j _ hjb
      simp [hjb]
    · intro hb; exact absurd (Finset.mem_univ b) hb
    · intro p _ hpi
      simp [hpi.symm]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hsmul_mat : ∀ (r : R) (B : Matrix (Fin n) (Fin n) R) (x : M),
      (r • B) • x = r • (B • x) := by
    intro r B x
    rw [hR_smul, ← mul_smul, Algebra.smul_def]
  let M₀ : Submodule R M :=
    { carrier := {x : M | E z z • x = x}
      zero_mem' := by simp
      add_mem' := fun {x y} hx hy => by
        change E z z • (x + y) = x + y
        rw [smul_add, hx, hy]
      smul_mem' := fun r {x} hx => by
        change E z z • (r • x) = r • x
        rw [hR_smul, ← mul_smul, ← Algebra.commutes, mul_smul, hx] }
  let ιR : M →ₗ[R] (Fin k × Fin n × Fin n → R) :=
    { toFun := fun x p => ι x p.1 p.2.1 p.2.2
      map_add' := fun x y => by ext ⟨c, i, j⟩; simp
      map_smul' := fun r x => by
        ext ⟨c, i, j⟩
        simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul]
        rw [hR_smul, ι.map_smul]
        change (algebraMap R (Matrix (Fin n) (Fin n) R) r * ι x c) i j = r * ι x c i j
        rw [← Algebra.smul_def, Matrix.smul_apply, smul_eq_mul] }
  have hιR_inj : Function.Injective ιR := by
    intro x y hxy
    apply hπ.injective
    ext c i j
    exact congr_fun hxy ⟨c, i, j⟩
  let N : Submodule R (Fin k × Fin n × Fin n → R) := LinearMap.range (ιR.domRestrict M₀)
  obtain ⟨m, bN⟩ := Submodule.basisOfPid (Pi.basisFun R (Fin k × Fin n × Fin n)) N
  let eM₀N : M₀ ≃ₗ[R] N := LinearEquiv.ofInjective (ιR.domRestrict M₀) (by
    intro x y hxy
    apply Subtype.ext
    exact hιR_inj hxy)
  let e₀ : M₀ ≃ₗ[R] (Fin m → R) := eM₀N.trans bN.equivFun
  have hEz_mem : ∀ (j : Fin n) (x : M), E z j • x ∈ M₀ := by
    intro j x
    change E z z • (E z j • x) = E z j • x
    rw [← mul_smul, hEmul_same]
  let Φ : M ≃ₗ[Matrix (Fin n) (Fin n) R] (Fin m → ColSpace R n) :=
    { toFun := fun x t => ⟨fun j => e₀ ⟨E z j • x, hEz_mem j x⟩ t⟩
      invFun := fun f => ∑ j : Fin n, E j z • (e₀.symm (fun t => (f t).toFun j) : M)
      map_add' := fun x y => by
        ext t j
        have h : (⟨E z j • (x + y), hEz_mem j (x + y)⟩ : M₀) =
            ⟨E z j • x, hEz_mem j x⟩ + ⟨E z j • y, hEz_mem j y⟩ := by
          apply Subtype.ext; exact smul_add (E z j) x y
        change e₀ ⟨E z j • (x + y), hEz_mem j (x + y)⟩ t =
            e₀ ⟨E z j • x, hEz_mem j x⟩ t + e₀ ⟨E z j • y, hEz_mem j y⟩ t
        rw [h, map_add, Pi.add_apply]
      map_smul' := fun A x => by
        ext t i
        have h : (⟨E z i • (A • x), hEz_mem i (A • x)⟩ : M₀) =
            ∑ j : Fin n, A i j • (⟨E z j • x, hEz_mem j x⟩ : M₀) := by
          apply Subtype.ext
          simp only [Submodule.coe_sum, SetLike.val_smul]
          rw [← mul_smul, hE_mul_mat, Finset.sum_smul]
          refine Finset.sum_congr rfl fun j _ => ?_
          exact hsmul_mat (A i j) (E z j) x
        change e₀ ⟨E z i • (A • x), hEz_mem i (A • x)⟩ t =
            (Matrix.mulVec A (fun j => e₀ ⟨E z j • x, hEz_mem j x⟩ t)) i
        rw [h, map_sum, Finset.sum_apply]
        simp only [map_smul, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
      left_inv := fun x => by
        dsimp only
        have h1 : ∀ j : Fin n,
            (e₀.symm (fun t => e₀ ⟨E z j • x, hEz_mem j x⟩ t) : M) = E z j • x := by
          intro j
          exact congr_arg Subtype.val (e₀.symm_apply_apply ⟨E z j • x, hEz_mem j x⟩)
        simp_rw [h1, ← mul_smul, hEmul_same, ← Finset.sum_smul, hEsum, one_smul]
      right_inv := fun f => by
        ext t i
        dsimp only
        have h1 : (⟨E z i • ∑ j : Fin n, E j z • (e₀.symm (fun s => (f s).toFun j) : M),
            hEz_mem i _⟩ : M₀) = e₀.symm (fun s => (f s).toFun i) := by
          apply Subtype.ext
          dsimp only
          rw [Finset.smul_sum]
          rw [Finset.sum_eq_single i]
          · rw [← mul_smul, hEmul_same]
            exact (e₀.symm (fun s => (f s).toFun i)).2
          · intro j _ hji
            rw [← mul_smul, hEmul_ne z i j z hji.symm, zero_smul]
          · intro hi; exact absurd (Finset.mem_univ i) hi
        change e₀ ⟨E z i • ∑ j : Fin n, E j z • (e₀.symm (fun s => (f s).toFun j) : M),
            hEz_mem i _⟩ t = (f t).toFun i
        rw [h1, e₀.apply_symm_apply] }
  exact ⟨m, ⟨Φ⟩⟩

/-- Over a PID `R`, every locally free module of rank `r` over `Matrix (Fin n) (Fin n) R`
(`n ≥ 1`) is free of rank `r`. -/
lemma free_of_isLocallyFreeOfRank_matrix_pid {R M : Type*}
    [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    (n : ℕ) [NeZero n]
    [AddCommGroup M] [Module (Matrix (Fin n) (Fin n) R) M]
    {r : ℕ} (hM : IsLocallyFreeOfRank R (Matrix (Fin n) (Fin n) R) M r) :
    Nonempty (M ≃ₗ[Matrix (Fin n) (Fin n) R] (Fin r → Matrix (Fin n) (Fin n) R)) := by
  let Λ := Matrix (Fin n) (Fin n) R
  obtain ⟨k, ι, π, hπ⟩ := exists_retract_of_isLocallyFreeOfRank hM
  obtain ⟨m, ⟨eM⟩⟩ := morita_free_colSpace_of_retract n k ι π hπ
  have hm : m = r * n := by
    have hM' : IsLocallyFreeOfRank R Λ (Fin m → ColSpace R n) r :=
      isLocallyFreeOfRank_of_linearEquiv eM hM
    have hbot : (⊥ : Ideal R).IsPrime :=
      ⟨by simp, fun {a b} h => by simpa [Ideal.mem_bot] using h⟩
    obtain ⟨f, hf, φ, ψ, hψφ, hφψ⟩ := hM' ⊥ hbot
    have hf0 : f ≠ 0 := fun h => hf (h ▸ Ideal.zero_mem ⊥)
    let : Module R (Fin m → ColSpace R n) := Module.compHom _ (algebraMap R Λ)
    let : Module R (Fin r → Λ) := Module.compHom _ (algebraMap R Λ)
    have hsmul_col : ∀ (c : R) (x : Fin m → ColSpace R n) (i : Fin m) (j : Fin n),
        ((algebraMap R Λ c • x) i).toFun j = c * (x i).toFun j := by
      intro c x i j
      change Matrix.mulVec (Matrix.scalar (Fin n) c) (x i).toFun j = c * (x i).toFun j
      simp [Matrix.mulVec, dotProduct, Matrix.scalar_apply, Matrix.diagonal_apply]
    have hsmul_mat : ∀ (c : R) (y : Fin r → Λ) (i : Fin r) (a b : Fin n),
        (algebraMap R Λ c • y) i a b = c * y i a b := by
      intro c y i a b
      change (algebraMap R Λ c * y i) a b = c * y i a b
      rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
      rfl
    have hφ_inj : Function.Injective φ := by
      intro x₁ x₂ h
      have h1 : ψ (φ x₁) = ψ (φ x₂) := congrArg ψ h
      rw [hψφ, hψφ] at h1
      funext i
      ext j
      have h2 := congrArg (fun v => (v i).toFun j) h1
      rw [hsmul_col, hsmul_col] at h2
      exact mul_left_cancel₀ hf0 h2
    have hψ_inj : Function.Injective ψ := by
      intro y₁ y₂ h
      have h1 : φ (ψ y₁) = φ (ψ y₂) := congrArg φ h
      rw [hφψ, hφψ] at h1
      funext i
      ext a b
      have h2 := congrArg (fun v => v i a b) h1
      rw [hsmul_mat, hsmul_mat] at h2
      exact mul_left_cancel₀ hf0 h2
    let eCol : (Fin m → ColSpace R n) ≃ₗ[R] (Fin (m * n) → R) :=
      { toFun := fun x idx => (x (finProdFinEquiv.symm idx).1).toFun (finProdFinEquiv.symm idx).2
        invFun := fun g i => ⟨fun j => g (finProdFinEquiv (i, j))⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun c x => by
          funext idx
          exact hsmul_col c x _ _
        left_inv := fun x => by
          funext i
          ext j
          simp
        right_inv := fun g => by
          funext idx
          dsimp only
          rw [Prod.mk.eta, Equiv.apply_symm_apply] }
    let eMat : (Fin r → Λ) ≃ₗ[R] (Fin (r * n * n) → R) :=
      { toFun := fun y idx =>
          let p := finProdFinEquiv.symm idx
          let q := finProdFinEquiv.symm p.1
          y q.1 q.2 p.2
        invFun := fun g i => Matrix.of fun a b =>
          g (finProdFinEquiv (finProdFinEquiv (i, a), b))
        map_add' := fun _ _ => rfl
        map_smul' := fun c y => by
          funext idx
          exact hsmul_mat c y _ _ _
        left_inv := fun y => by
          funext i
          ext a b
          simp
        right_inv := fun g => by
          funext idx
          simp only [Matrix.of_apply]
          rw [Prod.mk.eta, Equiv.apply_symm_apply, Prod.mk.eta, Equiv.apply_symm_apply] }
    let φR : (Fin m → ColSpace R n) →ₗ[R] (Fin r → Λ) :=
      { toFun := φ
        map_add' := φ.map_add
        map_smul' := fun c x => φ.map_smul (algebraMap R Λ c) x }
    let ψR : (Fin r → Λ) →ₗ[R] (Fin m → ColSpace R n) :=
      { toFun := ψ
        map_add' := ψ.map_add
        map_smul' := fun c y => ψ.map_smul (algebraMap R Λ c) y }
    have hle1 : m * n ≤ r * n * n := by
      have h := LinearMap.finrank_le_finrank_of_injective
        (f := eMat.toLinearMap.comp (φR.comp eCol.symm.toLinearMap))
        (eMat.injective.comp (hφ_inj.comp eCol.symm.injective))
      simpa [Module.finrank_fin_fun] using h
    have hle2 : r * n * n ≤ m * n := by
      have h := LinearMap.finrank_le_finrank_of_injective
        (f := eCol.toLinearMap.comp (ψR.comp eMat.symm.toLinearMap))
        (eCol.injective.comp (hψ_inj.comp eMat.symm.injective))
      simpa [Module.finrank_fin_fun] using h
    have heq : m * n = r * n * n := le_antisymm hle1 hle2
    exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero (NeZero.ne n)) heq
  subst hm
  let eRest : (Fin (r * n) → ColSpace R n) ≃ₗ[Λ] (Fin r → Λ) :=
    { toFun := fun x a => Matrix.of fun i j => (x (finProdFinEquiv (a, j))).toFun i
      invFun := fun y idx =>
        ⟨fun i => y (finProdFinEquiv.symm idx).1 i (finProdFinEquiv.symm idx).2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun A x => by
        funext a
        ext i j
        change Matrix.mulVec A (x (finProdFinEquiv (a, j))).toFun i =
          (A * Matrix.of fun k l => (x (finProdFinEquiv (a, l))).toFun k) i j
        simp [Λ, Matrix.mulVec, dotProduct, Matrix.mul_apply]
      left_inv := fun x => by
        funext idx
        ext i
        simp only [Matrix.of_apply]
        rw [Prod.mk.eta, Equiv.apply_symm_apply]
      right_inv := fun y => by
        funext a
        ext i j
        simp }
  exact ⟨eM.trans eRest⟩

/-- **Eichler-Swan Cancellation for Matrix Orders over a PID**:
If `R` is a PID (in particular `R = ℤ`), `n ≥ 1`, and `P, Q, T` are locally free
`M_n(R)`-modules with `P × T ≃ₗ[M_n(R)] Q × T`, then `P ≃ₗ[M_n(R)] Q`. -/
theorem eichler_swan_cancel_matrix_pid {R P Q T : Type*}
    [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    (n : ℕ) [NeZero n]
    [AddCommGroup P] [Module (Matrix (Fin n) (Fin n) R) P]
    [AddCommGroup Q] [Module (Matrix (Fin n) (Fin n) R) Q]
    [AddCommGroup T] [Module (Matrix (Fin n) (Fin n) R) T]
    {r s t : ℕ}
    (hP : IsLocallyFreeOfRank R (Matrix (Fin n) (Fin n) R) P r)
    (hQ : IsLocallyFreeOfRank R (Matrix (Fin n) (Fin n) R) Q s)
    (hT : IsLocallyFreeOfRank R (Matrix (Fin n) (Fin n) R) T t)
    (e : (P × T) ≃ₗ[Matrix (Fin n) (Fin n) R] (Q × T)) :
    Nonempty (P ≃ₗ[Matrix (Fin n) (Fin n) R] Q) := by
  obtain ⟨eP⟩ := free_of_isLocallyFreeOfRank_matrix_pid n hP
  obtain ⟨eQ⟩ := free_of_isLocallyFreeOfRank_matrix_pid n hQ
  obtain ⟨eT⟩ := free_of_isLocallyFreeOfRank_matrix_pid n hT
  have e' : ((Fin r → Matrix (Fin n) (Fin n) R) × (Fin t → Matrix (Fin n) (Fin n) R)) ≃ₗ[R]
      ((Fin s → Matrix (Fin n) (Fin n) R) × (Fin t → Matrix (Fin n) (Fin n) R)) :=
    ((eP.symm.prodCongr eT.symm).trans (e.trans (eQ.prodCongr eT))).restrictScalars R
  have hfin := e'.finrank_eq
  simp only [Module.finrank_prod, Module.finrank_pi_fintype, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hfin
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero (NeZero.ne n))
  have hpos : 0 < Module.finrank R (Matrix (Fin n) (Fin n) R) := Module.finrank_pos
  have hrs : r = s := by
    have h1 : r * Module.finrank R (Matrix (Fin n) (Fin n) R) =
        s * Module.finrank R (Matrix (Fin n) (Fin n) R) := by omega
    exact Nat.eq_of_mul_eq_mul_right hpos h1
  subst hrs
  exact ⟨eP.trans eQ.symm⟩


private structure MatrixPiComponent (R : Type*) [CommRing R] {ι : Type*} [DecidableEq ι]
    (d : ι → ℕ) (M : Type*) [AddCommGroup M]
    [Module (∀ i, Matrix (Fin (d i)) (Fin (d i)) R) M] (i : ι) where
  val : M
  idem : (Pi.single i (1 : Matrix (Fin (d i)) (Fin (d i)) R) :
    ∀ j, Matrix (Fin (d j)) (Fin (d j)) R) • val = val

@[ext]
private lemma MatrixPiComponent.ext {R : Type*} [CommRing R] {ι : Type*} [DecidableEq ι]
    {d : ι → ℕ} {M : Type*} [AddCommGroup M]
    [Module (∀ i, Matrix (Fin (d i)) (Fin (d i)) R) M] {i : ι}
    {x y : MatrixPiComponent R d M i} (h : x.val = y.val) : x = y := by
  cases x; cases y; congr

private instance {R : Type*} [CommRing R] {ι : Type*} [DecidableEq ι]
    (d : ι → ℕ) (M : Type*) [AddCommGroup M]
    [Module (∀ i, Matrix (Fin (d i)) (Fin (d i)) R) M] (i : ι) :
    AddCommGroup (MatrixPiComponent R d M i) where
  add x y := ⟨x.val + y.val, by rw [smul_add, x.idem, y.idem]⟩
  zero := ⟨0, smul_zero _⟩
  neg x := ⟨-x.val, by rw [smul_neg, x.idem]⟩
  nsmul k x := ⟨k • x.val, by rw [smul_comm, x.idem]⟩
  zsmul k x := ⟨k • x.val, by rw [smul_comm, x.idem]⟩
  add_assoc x y z := MatrixPiComponent.ext (add_assoc x.val y.val z.val)
  zero_add x := MatrixPiComponent.ext (zero_add x.val)
  add_zero x := MatrixPiComponent.ext (add_zero x.val)
  neg_add_cancel x := MatrixPiComponent.ext (neg_add_cancel x.val)
  add_comm x y := MatrixPiComponent.ext (add_comm x.val y.val)
  nsmul_zero x := MatrixPiComponent.ext (AddMonoid.nsmul_zero x.val)
  nsmul_succ k x := MatrixPiComponent.ext (AddMonoid.nsmul_succ k x.val)
  zsmul_zero' x := MatrixPiComponent.ext (SubNegMonoid.zsmul_zero' x.val)
  zsmul_succ' k x := MatrixPiComponent.ext (SubNegMonoid.zsmul_succ' k x.val)
  zsmul_neg' k x := MatrixPiComponent.ext (SubNegMonoid.zsmul_neg' k x.val)

private instance {R : Type*} [CommRing R] {ι : Type*} [DecidableEq ι]
    (d : ι → ℕ) (M : Type*) [AddCommGroup M]
    [Module (∀ i, Matrix (Fin (d i)) (Fin (d i)) R) M] (i : ι) :
    Module (Matrix (Fin (d i)) (Fin (d i)) R) (MatrixPiComponent R d M i) where
  smul a x := ⟨(Pi.single i a : ∀ j, Matrix (Fin (d j)) (Fin (d j)) R) • x.val, by
    rw [← mul_smul]
    congr 1
    funext j
    simp only [Pi.mul_apply]
    by_cases h : j = i
    · subst h; simp
    · simp [Pi.single_eq_of_ne h]⟩
  one_smul x := MatrixPiComponent.ext x.idem
  mul_smul a b x := MatrixPiComponent.ext (by
    change (Pi.single i (a * b) : ∀ j, Matrix (Fin (d j)) (Fin (d j)) R) • x.val =
      (Pi.single i a : ∀ j, Matrix (Fin (d j)) (Fin (d j)) R) •
        ((Pi.single i b : ∀ j, Matrix (Fin (d j)) (Fin (d j)) R) • x.val)
    rw [← mul_smul]
    congr 1
    funext j
    simp only [Pi.mul_apply]
    by_cases h : j = i
    · subst h; simp
    · simp [Pi.single_eq_of_ne h])
  smul_zero a := MatrixPiComponent.ext (smul_zero _)
  smul_add a x y := MatrixPiComponent.ext (smul_add _ x.val y.val)
  add_smul a b x := MatrixPiComponent.ext (by
    change (Pi.single i (a + b) : ∀ j, Matrix (Fin (d j)) (Fin (d j)) R) • x.val =
      (Pi.single i a : ∀ j, Matrix (Fin (d j)) (Fin (d j)) R) • x.val +
      (Pi.single i b : ∀ j, Matrix (Fin (d j)) (Fin (d j)) R) • x.val
    rw [← add_smul]
    congr 1
    funext j
    simp only [Pi.add_apply]
    by_cases h : j = i
    · subst h; simp
    · simp [Pi.single_eq_of_ne h])
  zero_smul x := MatrixPiComponent.ext (by
    change (Pi.single i (0 : Matrix (Fin (d i)) (Fin (d i)) R) :
      ∀ j, Matrix (Fin (d j)) (Fin (d j)) R) • x.val = 0
    simp)

/-- Over a PID `R`, every locally free module of rank `r` over a finite product of matrix
rings `∏ i, M_{d_i}(R)` (`d_i ≥ 1`) is free of rank `r`. -/
lemma free_of_isLocallyFreeOfRank_semisimple_pid {R : Type*}
    [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    {ι : Type*} [Finite ι]
    (d : ι → ℕ) [∀ i, NeZero (d i)]
    {M : Type*} [AddCommGroup M] [Module (∀ i, Matrix (Fin (d i)) (Fin (d i)) R) M]
    {r : ℕ} (hM : IsLocallyFreeOfRank R (∀ i, Matrix (Fin (d i)) (Fin (d i)) R) M r) :
    Nonempty (M ≃ₗ[∀ i, Matrix (Fin (d i)) (Fin (d i)) R]
      (Fin r → ∀ i, Matrix (Fin (d i)) (Fin (d i)) R)) := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  let A : ι → Type _ := fun i => Matrix (Fin (d i)) (Fin (d i)) R
  let Λ := ∀ i, A i
  have hmul_single : ∀ (i : ι) (a : Λ),
      (Pi.single i (1 : A i) : Λ) * a = Pi.single i (a i) := by
    intro i a
    funext j
    change Pi.single i (1 : A i) j * a j = Pi.single i (a i) j
    by_cases h : j = i
    · subst h; simp
    · simp [Pi.single_eq_of_ne h]
  have hsingle_mul : ∀ (i : ι) (a : Λ),
      a * (Pi.single i (1 : A i) : Λ) = Pi.single i (a i) := by
    intro i a
    funext j
    change a j * Pi.single i (1 : A i) j = Pi.single i (a i) j
    by_cases h : j = i
    · subst h; simp
    · simp [Pi.single_eq_of_ne h]
  have hsingle_mul_single_eq : ∀ (i : ι) (a b : A i),
      (Pi.single i a : Λ) * Pi.single i b = Pi.single i (a * b) := by
    intro i a b
    funext j
    change Pi.single i a j * Pi.single i b j = Pi.single i (a * b) j
    by_cases h : j = i
    · subst h; simp
    · simp [Pi.single_eq_of_ne h]
  have hsingle_mul_single_ne : ∀ {i j : ι} (h : i ≠ j) (a : A i) (b : A j),
      (Pi.single i a : Λ) * Pi.single j b = 0 := by
    intro i j h a b
    funext k
    change Pi.single i a k * Pi.single j b k = 0
    by_cases h1 : k = i
    · subst h1; simp [Pi.single_eq_of_ne h]
    · simp [Pi.single_eq_of_ne h1]
  have hsum_single : (∑ i : ι, (Pi.single i (1 : A i) : Λ)) = 1 := by
    funext j
    simp [Finset.sum_apply]
  have hloc : ∀ i : ι,
      IsLocallyFreeOfRank R (Matrix (Fin (d i)) (Fin (d i)) R)
        (MatrixPiComponent R d M i) r := by
    intro i p hp
    obtain ⟨s, hs, f, g, hgf, hfg⟩ := hM p hp
    refine ⟨s, hs,
      { toFun := fun x k => f x.val k i
        map_add' := fun x y => by
          funext k
          change f (x.val + y.val) k i = f x.val k i + f y.val k i
          simp [map_add]
        map_smul' := fun a x => by
          funext k
          change f ((Pi.single i a : Λ) • x.val) k i = a * f x.val k i
          rw [map_smul]
          simp [Pi.smul_apply, Pi.single_eq_same] },
      { toFun := fun y => ⟨g (fun k => Pi.single i (y k)), by
          rw [← map_smul]
          congr 1
          funext k
          simp [Pi.smul_apply, hmul_single, Pi.single_eq_same]⟩
        map_add' := fun y₁ y₂ => MatrixPiComponent.ext (by
          change g (fun k => Pi.single i (y₁ k + y₂ k)) =
            g (fun k => Pi.single i (y₁ k)) + g (fun k => Pi.single i (y₂ k))
          rw [← map_add]
          congr 1
          funext k
          simp [Pi.single_add])
        map_smul' := fun a y => MatrixPiComponent.ext (by
          change g (fun k => Pi.single i (a * y k)) =
            (Pi.single i a : Λ) • g (fun k => Pi.single i (y k))
          rw [← map_smul]
          congr 1
          funext k
          simp [Pi.smul_apply, hsingle_mul_single_eq]) },
      ?_, ?_⟩
    · intro x
      apply MatrixPiComponent.ext
      have hfx : (fun k => (Pi.single i (f x.val k i) : Λ)) = f x.val := by
        have hx : (Pi.single i (1 : A i) : Λ) • f x.val = f x.val := by
          rw [← map_smul, x.idem]
        funext k
        have hkx := congr_fun hx k
        simpa [Pi.smul_apply, hmul_single] using hkx
      change g (fun k => Pi.single i (f x.val k i)) =
        (Pi.single i (algebraMap R (A i) s) : Λ) • x.val
      rw [hfx, hgf]
      have halg : (Pi.single i (algebraMap R (A i) s) : Λ) =
          algebraMap R Λ s * Pi.single i (1 : A i) := by
        rw [hsingle_mul]
        rfl
      rw [halg, mul_smul, x.idem]
    · intro y
      funext k
      change f (g (fun k => Pi.single i (y k))) k i = algebraMap R (A i) s * y k
      rw [hfg]
      change (algebraMap R Λ s i) * (Pi.single i (y k) : Λ) i = algebraMap R (A i) s * y k
      rw [Pi.single_eq_same]
      rfl
  let e : ∀ i : ι,
      MatrixPiComponent R d M i ≃ₗ[Matrix (Fin (d i)) (Fin (d i)) R]
        (Fin r → Matrix (Fin (d i)) (Fin (d i)) R) :=
    fun i => Classical.choice (free_of_isLocallyFreeOfRank_matrix_pid (d i) (hloc i))
  refine ⟨{
    toFun := fun m k i => e i ⟨(Pi.single i (1 : A i) : Λ) • m, by
      rw [← mul_smul, hsingle_mul_single_eq, one_mul]⟩ k
    map_add' := fun m₁ m₂ => by
      funext k i
      have hadd : (⟨(Pi.single i (1 : A i) : Λ) • (m₁ + m₂), by
            rw [← mul_smul, hsingle_mul_single_eq, one_mul]⟩ :
            MatrixPiComponent R d M i) =
          ⟨(Pi.single i (1 : A i) : Λ) • m₁, by
            rw [← mul_smul, hsingle_mul_single_eq, one_mul]⟩ +
          ⟨(Pi.single i (1 : A i) : Λ) • m₂, by
            rw [← mul_smul, hsingle_mul_single_eq, one_mul]⟩ :=
        MatrixPiComponent.ext (smul_add _ m₁ m₂)
      simp only [Pi.add_apply, hadd, map_add]
    map_smul' := fun a m => by
      funext k i
      have hsmul : (⟨(Pi.single i (1 : A i) : Λ) • (a • m), by
            rw [← mul_smul, hsingle_mul_single_eq, one_mul]⟩ :
            MatrixPiComponent R d M i) =
          a i • ⟨(Pi.single i (1 : A i) : Λ) • m, by
            rw [← mul_smul, hsingle_mul_single_eq, one_mul]⟩ := by
        apply MatrixPiComponent.ext
        change (Pi.single i (1 : A i) : Λ) • (a • m) =
          (Pi.single i (a i) : Λ) • ((Pi.single i (1 : A i) : Λ) • m)
        rw [← mul_smul, ← mul_smul, hmul_single, hsingle_mul_single_eq, mul_one]
      dsimp only [RingHom.id_apply]
      rw [hsmul, map_smul]
      rfl
    invFun := fun y => ∑ i : ι, ((e i).symm (fun k => y k i)).val
    left_inv := fun m => by
      have hterm : ∀ i : ι,
          ((e i).symm (fun k => e i ⟨(Pi.single i (1 : A i) : Λ) • m, by
            rw [← mul_smul, hsingle_mul_single_eq, one_mul]⟩ k)).val =
          (Pi.single i (1 : A i) : Λ) • m := by
        intro i
        exact congr_arg MatrixPiComponent.val ((e i).symm_apply_apply
          ⟨(Pi.single i (1 : A i) : Λ) • m, by
            rw [← mul_smul, hsingle_mul_single_eq, one_mul]⟩)
      simp_rw [hterm]
      rw [← Finset.sum_smul, hsum_single, one_smul]
    right_inv := fun y => by
      funext k i
      dsimp only
      have hproj : (⟨(Pi.single i (1 : A i) : Λ) •
            ∑ j : ι, ((e j).symm (fun k => y k j)).val, by
            rw [← mul_smul, hsingle_mul_single_eq, one_mul]⟩ :
            MatrixPiComponent R d M i) =
          (e i).symm (fun k => y k i) := by
        apply MatrixPiComponent.ext
        dsimp only
        rw [Finset.smul_sum, Finset.sum_eq_single i]
        · exact ((e i).symm (fun k => y k i)).idem
        · intro j _ hji
          rw [← ((e j).symm (fun k => y k j)).idem, ← mul_smul,
            hsingle_mul_single_ne hji.symm, zero_smul]
        · intro hi
          exact False.elim (hi (Finset.mem_univ i))
      rw [hproj, LinearEquiv.apply_symm_apply]
  }⟩

/-- **Eichler-Swan Cancellation for Split Semisimple Orders over a PID**:
If `R` is a PID (in particular `R = ℤ`), `ι` is finite, `d_i ≥ 1`, and `P, Q, T` are
locally free modules over `Λ = ∏ i, M_{d_i}(R)` with `P × T ≃ₗ[Λ] Q × T`, then
`P ≃ₗ[Λ] Q`. -/
theorem eichler_swan_cancel_semisimple_pid {R : Type*}
    [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    {ι : Type*} [Finite ι]
    (d : ι → ℕ) [∀ i, NeZero (d i)]
    {P Q T : Type*}
    [AddCommGroup P] [Module (∀ i, Matrix (Fin (d i)) (Fin (d i)) R) P]
    [AddCommGroup Q] [Module (∀ i, Matrix (Fin (d i)) (Fin (d i)) R) Q]
    [AddCommGroup T] [Module (∀ i, Matrix (Fin (d i)) (Fin (d i)) R) T]
    {r s t : ℕ}
    (hP : IsLocallyFreeOfRank R (∀ i, Matrix (Fin (d i)) (Fin (d i)) R) P r)
    (hQ : IsLocallyFreeOfRank R (∀ i, Matrix (Fin (d i)) (Fin (d i)) R) Q s)
    (hT : IsLocallyFreeOfRank R (∀ i, Matrix (Fin (d i)) (Fin (d i)) R) T t)
    (e : (P × T) ≃ₗ[∀ i, Matrix (Fin (d i)) (Fin (d i)) R] (Q × T)) :
    Nonempty (P ≃ₗ[∀ i, Matrix (Fin (d i)) (Fin (d i)) R] Q) := by
  obtain ⟨eP⟩ := free_of_isLocallyFreeOfRank_semisimple_pid d hP
  obtain ⟨eQ⟩ := free_of_isLocallyFreeOfRank_semisimple_pid d hQ
  obtain ⟨eT⟩ := free_of_isLocallyFreeOfRank_semisimple_pid d hT
  let Λ := ∀ i, Matrix (Fin (d i)) (Fin (d i)) R
  by_cases hι : IsEmpty ι
  · let e0 : (Fin r → Λ) ≃ₗ[Λ] (Fin s → Λ) :=
      { toFun := fun _ => 0
        invFun := fun _ => 0
        map_add' := fun _ _ => (add_zero 0).symm
        map_smul' := fun _ _ => (smul_zero _).symm
        left_inv := fun _ => Subsingleton.elim _ _
        right_inv := fun _ => Subsingleton.elim _ _ }
    exact ⟨eP.trans (e0.trans eQ.symm)⟩
  · rw [not_isEmpty_iff] at hι
    have e' : ((Fin r → Λ) × (Fin t → Λ)) ≃ₗ[Λ] ((Fin s → Λ) × (Fin t → Λ)) :=
      (eP.prodCongr eT).symm.trans (e.trans (eQ.prodCongr eT))
    have hfr := LinearEquiv.finrank_eq (e'.restrictScalars R)
    have hfin : ∀ k : ℕ, Module.finrank R (Fin k → Λ) = k * Module.finrank R Λ := fun k => by
      rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul]
    rw [Module.finrank_prod, Module.finrank_prod, hfin, hfin, hfin] at hfr
    have hpos : 0 < Module.finrank R Λ := by
      have : Fintype ι := Fintype.ofFinite ι
      rw [Module.finrank_pi_fintype]
      obtain ⟨i₀⟩ := hι
      have hi₀ : 0 < Module.finrank R (Matrix (Fin (d i₀)) (Fin (d i₀)) R) := by
        rw [Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, mul_one]
        exact Nat.mul_pos (NeZero.pos (d i₀)) (NeZero.pos (d i₀))
      exact lt_of_lt_of_le hi₀
        (Finset.single_le_sum
          (f := fun i => Module.finrank R (Matrix (Fin (d i)) (Fin (d i)) R))
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ i₀))
    have hrs : r = s := by
      have hmul : r * Module.finrank R Λ = s * Module.finrank R Λ := by omega
      exact Nat.eq_of_mul_eq_mul_right hpos hmul
    subst hrs
    exact ⟨eP.trans eQ.symm⟩

end PaperLib.RingTheory.Noncommutative.EichlerCancellationFdn.EichlerCapstone
