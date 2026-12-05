module

public import PaperLib.AlgebraicGeometry.BrillNoetherModuli.BlockHilbertMumford
public import PaperLib.AlgebraicGeometry.BrillNoetherModuli.SpecialLinearWeyl
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.Polynomial.Roots

/-!
# Linear Reductivity of Block General Linear Group Representations

Complete reducibility (`exists_invariant_complement`) for polynomial matrix representations
`BlockLinearRep` of `H = ∏_{k : Fin m} GL_{d k}` over any field `F` of characteristic `0`:

1. Dual-number differentiation (`dualDeriv`) producing a Lie algebra representation of
   `∏_{k : Fin m} sl_{d k}(F)` on `Fin N → F`, with integer-diagonalizable Cartan elements
   and finite Taylor series along one-parameter unipotent subgroups.
2. Decomposition into central-torus weight spaces, application of Weyl complete reducibility
   (`exists_lie_compl`), and lifting invariance from `∏ sl_{d k}` back to `∏ GL_{d k}` via
   diagonal matrices and transvections (`Matrix.TransvectionStruct`).

## Main declarations

In `TauCeti.AlgebraicGeometry.KempfFlag`:

* `exists_invariant_complement`: complete reducibility of any `BlockLinearRep` of
  `∏_{k : Fin m} GL_{d k}` over a characteristic-`0` field `F`.
-/

@[expose] public section

open scoped BigOperators Matrix

namespace TauCeti.AlgebraicGeometry.KempfFlag

universe u

/-! #### Step 3.4: Dual-Number Lie Action and Complete Reductivity of `BlockLinearRep` -/

private def blockUpdate1 {R : Type*} [CommRing R] {m : ℕ} {d : Fin m → ℕ}
    (k : Fin m) (g : GL (Fin (d k)) R) : ∀ j : Fin m, GL (Fin (d j)) R :=
  fun j ↦ if h : j = k then h ▸ g else 1

private lemma blockUpdate1_mul {R : Type*} [CommRing R] {m : ℕ} {d : Fin m → ℕ}
    (k : Fin m) (g₁ g₂ : GL (Fin (d k)) R) :
    blockUpdate1 k (g₁ * g₂) = fun j ↦ blockUpdate1 k g₁ j * blockUpdate1 k g₂ j := by
  funext j; by_cases h : j = k
  · subst h; simp [blockUpdate1]
  · simp [blockUpdate1, h]

private lemma blockUpdate1_one {R : Type*} [CommRing R] {m : ℕ} {d : Fin m → ℕ} (k : Fin m) :
    blockUpdate1 k (1 : GL (Fin (d k)) R) = fun _ ↦ 1 := by
  funext j; by_cases h : j = k
  · subst h; simp [blockUpdate1]
  · simp [blockUpdate1, h]

private lemma blockUpdate1_map {R S : Type*} [CommRing R] [CommRing S] {m : ℕ} {d : Fin m → ℕ}
    (φ : R →+* S) (k : Fin m) (g : GL (Fin (d k)) R) :
    (fun j ↦ Matrix.GeneralLinearGroup.map φ (blockUpdate1 k g j)) =
      blockUpdate1 k (Matrix.GeneralLinearGroup.map φ g) := by
  funext j; by_cases h : j = k
  · subst h; simp [blockUpdate1]
  · simp [blockUpdate1, h]

/-- Lightweight dual-number ring `R[ε]/(ε²)` with a single `CommRing` instance to avoid
`TrivSqZeroExt` diamond blowups under nested `Dual (Dual F)` matrix operations. -/
@[ext]
private structure Dual (R : Type*) where
  fst : R
  snd : R

private instance instCommRingDual {R : Type*} [CommRing R] : CommRing (Dual R) where
  add x y := ⟨x.fst + y.fst, x.snd + y.snd⟩
  zero := ⟨0, 0⟩
  neg x := ⟨-x.fst, -x.snd⟩
  sub x y := ⟨x.fst - y.fst, x.snd - y.snd⟩
  mul x y := ⟨x.fst * y.fst, x.fst * y.snd + x.snd * y.fst⟩
  one := ⟨1, 0⟩
  nsmul n x := ⟨n • x.fst, n • x.snd⟩
  zsmul z x := ⟨z • x.fst, z • x.snd⟩
  natCast n := ⟨n, 0⟩
  intCast z := ⟨z, 0⟩
  add_assoc a b c := Dual.ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add a := Dual.ext (zero_add _) (zero_add _)
  add_zero a := Dual.ext (add_zero _) (add_zero _)
  add_comm a b := Dual.ext (add_comm _ _) (add_comm _ _)
  neg_add_cancel a := Dual.ext (neg_add_cancel _) (neg_add_cancel _)
  sub_eq_add_neg a b := Dual.ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
  nsmul_zero a := Dual.ext (zero_smul _ _) (zero_smul _ _)
  nsmul_succ n a := Dual.ext
    (show (n + 1) • a.fst = n • a.fst + a.fst from succ_nsmul _ _)
    (show (n + 1) • a.snd = n • a.snd + a.snd from succ_nsmul _ _)
  zsmul_zero' a := Dual.ext (zero_smul _ _) (zero_smul _ _)
  zsmul_succ' n a := Dual.ext
    (show ((n.succ : ℕ) : ℤ) • a.fst = (n : ℤ) • a.fst + a.fst by
      rw [Nat.cast_succ, add_zsmul, one_zsmul])
    (show ((n.succ : ℕ) : ℤ) • a.snd = (n : ℤ) • a.snd + a.snd by
      rw [Nat.cast_succ, add_zsmul, one_zsmul])
  zsmul_neg' n a := Dual.ext
    (show Int.negSucc n • a.fst = -(((n.succ : ℕ) : ℤ) • a.fst) by
      rw [Int.negSucc_eq, neg_zsmul, Nat.cast_succ])
    (show Int.negSucc n • a.snd = -(((n.succ : ℕ) : ℤ) • a.snd) by
      rw [Int.negSucc_eq, neg_zsmul, Nat.cast_succ])
  left_distrib a b c := Dual.ext (left_distrib _ _ _)
    (show a.fst * (b.snd + c.snd) + a.snd * (b.fst + c.fst) =
        (a.fst * b.snd + a.snd * b.fst) + (a.fst * c.snd + a.snd * c.fst) by ring)
  right_distrib a b c := Dual.ext (right_distrib _ _ _)
    (show (a.fst + b.fst) * c.snd + (a.snd + b.snd) * c.fst =
        (a.fst * c.snd + a.snd * c.fst) + (b.fst * c.snd + b.snd * c.fst) by ring)
  zero_mul a := Dual.ext (zero_mul _) (show (0 : R) * a.snd + 0 * a.fst = 0 by ring)
  mul_zero a := Dual.ext (mul_zero _) (show a.fst * 0 + a.snd * 0 = 0 by ring)
  mul_assoc a b c := Dual.ext (mul_assoc _ _ _)
    (show (a.fst * b.fst) * c.snd + (a.fst * b.snd + a.snd * b.fst) * c.fst =
        a.fst * (b.fst * c.snd + b.snd * c.fst) + a.snd * (b.fst * c.fst) by ring)
  one_mul a := Dual.ext (one_mul _) (show (1 : R) * a.snd + 0 * a.fst = a.snd by ring)
  mul_one a := Dual.ext (mul_one _) (show a.fst * 0 + a.snd * 1 = a.snd by ring)
  mul_comm a b := Dual.ext (mul_comm _ _)
    (show a.fst * b.snd + a.snd * b.fst = b.fst * a.snd + b.snd * a.fst by ring)
  natCast_zero := Dual.ext Nat.cast_zero rfl
  natCast_succ n := Dual.ext (Nat.cast_succ n) (show (0 : R) = 0 + 0 by ring)
  intCast_ofNat n := Dual.ext (Int.cast_natCast n) rfl
  intCast_negSucc n := Dual.ext (Int.cast_negSucc n) (show (0 : R) = -(0 : R) by ring)

@[local simp] private lemma dual_fst_zero {R : Type*} [CommRing R] : (0 : Dual R).fst = 0 := rfl

@[local simp] private lemma dual_snd_zero {R : Type*} [CommRing R] : (0 : Dual R).snd = 0 := rfl

@[local simp] private lemma dual_fst_one {R : Type*} [CommRing R] : (1 : Dual R).fst = 1 := rfl

@[local simp] private lemma dual_snd_one {R : Type*} [CommRing R] : (1 : Dual R).snd = 0 := rfl

@[local simp] private lemma dual_fst_add {R : Type*} [CommRing R] (x y : Dual R) :
    (x + y).fst = x.fst + y.fst := rfl

@[local simp] private lemma dual_snd_add {R : Type*} [CommRing R] (x y : Dual R) :
    (x + y).snd = x.snd + y.snd := rfl

@[local simp] private lemma dual_fst_neg {R : Type*} [CommRing R] (x : Dual R) :
    (-x).fst = -x.fst := rfl

@[local simp] private lemma dual_snd_neg {R : Type*} [CommRing R] (x : Dual R) :
    (-x).snd = -x.snd := rfl

@[local simp] private lemma dual_fst_mul {R : Type*} [CommRing R] (x y : Dual R) :
    (x * y).fst = x.fst * y.fst := rfl

@[local simp] private lemma dual_snd_mul {R : Type*} [CommRing R] (x y : Dual R) :
    (x * y).snd = x.fst * y.snd + x.snd * y.fst := rfl

@[local simp] private lemma dual_fst_ite {R : Type*} (P : Prop) [Decidable P] (a b : Dual R) :
    (if P then a else b).fst = if P then a.fst else b.fst := apply_ite Dual.fst P a b

@[local simp] private lemma dual_snd_ite {R : Type*} (P : Prop) [Decidable P] (a b : Dual R) :
    (if P then a else b).snd = if P then a.snd else b.snd := apply_ite Dual.snd P a b

@[local simp] private lemma dual_fst_sum {R : Type*} [CommRing R] {ι : Type*} (S : Finset ι)
    (f : ι → Dual R) : (∑ x ∈ S, f x).fst = ∑ x ∈ S, (f x).fst := by
  classical
  induction S using Finset.induction_on with
  | empty => rfl
  | insert a S ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, dual_fst_add, ih]

@[local simp] private lemma dual_snd_sum {R : Type*} [CommRing R] {ι : Type*} (S : Finset ι)
    (f : ι → Dual R) : (∑ x ∈ S, f x).snd = ∑ x ∈ S, (f x).snd := by
  classical
  induction S using Finset.induction_on with
  | empty => rfl
  | insert a S ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, dual_snd_add, ih]

private def dualFstHom (R : Type*) [CommRing R] : Dual R →+* R where
  toFun x := x.fst
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

private def dualInlHom (R : Type*) [CommRing R] : R →+* Dual R where
  toFun r := ⟨r, 0⟩
  map_one' := rfl
  map_mul' _ _ := Dual.ext rfl (by simp [dual_snd_mul])
  map_zero' := rfl
  map_add' _ _ := Dual.ext rfl (by simp [dual_snd_add])

private def dualGL {F : Type u} [Field F] {n : ℕ} (X : Matrix (Fin n) (Fin n) F) :
    GL (Fin n) (Dual F) :=
  unipotentGL (X.map (fun r : F ↦ (⟨0, r⟩ : Dual F))) (by
    ext i j
    · simp only [Matrix.mul_apply, Matrix.zero_apply, dual_fst_sum, dual_fst_mul,
        Matrix.map_apply, zero_mul, Finset.sum_const_zero, dual_fst_zero]
    · simp only [Matrix.mul_apply, Matrix.zero_apply, dual_snd_sum, dual_snd_mul,
        Matrix.map_apply, zero_mul, mul_zero, add_zero, Finset.sum_const_zero, dual_snd_zero])

private def mkD2 {F : Type u} [Field F] {n : ℕ} (A B C : Matrix (Fin n) (Fin n) F) :
    Matrix (Fin n) (Fin n) (Dual (Dual F)) :=
  fun i j ↦ ⟨⟨if i = j then 1 else 0, A i j⟩, ⟨B i j, C i j⟩⟩

private lemma mkD2_mul {F : Type u} [Field F] {n : ℕ}
    (A₁ B₁ C₁ A₂ B₂ C₂ : Matrix (Fin n) (Fin n) F) :
    mkD2 A₁ B₁ C₁ * mkD2 A₂ B₂ C₂ =
      mkD2 (A₁ + A₂) (B₁ + B₂) (C₁ + C₂ + A₁ * B₂ + B₁ * A₂) := by
  ext i j
  · simp [Matrix.mul_apply, mkD2, mul_ite]
  · simp [Matrix.mul_apply, mkD2, mul_ite, ite_mul, Finset.sum_add_distrib, add_comm]
  · simp [Matrix.mul_apply, mkD2, mul_ite, ite_mul, Finset.sum_add_distrib, add_comm]
  · simp only [Matrix.mul_apply, Matrix.add_apply, mkD2, dual_snd_sum, dual_snd_mul, dual_snd_add,
      mul_ite, ite_mul, one_mul, mul_one, zero_mul, mul_zero, Finset.sum_add_distrib,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring

private def dualToSecond (F : Type u) [Field F] : Dual F →+* Dual (Dual F) where
  toFun x := ⟨⟨x.fst, 0⟩, ⟨x.snd, 0⟩⟩
  map_one' := rfl
  map_mul' x y := by
    ext <;> simp [dual_fst_mul, dual_snd_mul, dual_fst_add, dual_snd_add]
  map_zero' := rfl
  map_add' x y := by
    ext <;> simp [dual_fst_add, dual_snd_add]

private def dualToDiag (F : Type u) [Field F] : Dual F →+* Dual (Dual F) where
  toFun x := ⟨⟨x.fst, 0⟩, ⟨0, x.snd⟩⟩
  map_one' := rfl
  map_mul' x y := by
    ext <;> simp [dual_fst_mul, dual_snd_mul, dual_fst_add, dual_snd_add]
  map_zero' := rfl
  map_add' x y := by
    ext <;> simp [dual_fst_add, dual_snd_add]

private def scaleDual (F : Type u) [Field F] (c : F) : Dual F →+* Dual F where
  toFun x := ⟨x.fst, c * x.snd⟩
  map_one' := by ext <;> simp [dual_fst_one, dual_snd_one]
  map_mul' x y := by ext <;> simp [dual_fst_mul, dual_snd_mul]; ring
  map_zero' := by ext <;> simp [dual_fst_zero, dual_snd_zero]
  map_add' x y := by ext <;> simp [dual_fst_add, dual_snd_add]; ring

private noncomputable def shiftDualPoly (F : Type u) [Field F] :
    Polynomial F →+* Dual (Polynomial F) :=
  Polynomial.eval₂RingHom ((dualInlHom (Polynomial F)).comp Polynomial.C)
    (⟨Polynomial.X, 1⟩ : Dual (Polynomial F))

private lemma shiftDualPoly_fst_snd {F : Type u} [Field F] (p : Polynomial F) :
    (shiftDualPoly F p).fst = p ∧ (shiftDualPoly F p).snd = Polynomial.derivative p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp [map_add, dual_fst_add, dual_snd_add, hp.1, hp.2, hq.1, hq.2]
  | monomial n c =>
    have hpow : ∀ k : ℕ, (⟨Polynomial.X, 1⟩ : Dual (Polynomial F)) ^ k =
        ⟨Polynomial.X ^ k, (k : Polynomial F) * Polynomial.X ^ (k - 1)⟩ := by
      intro k; induction k with
      | zero => ext <;> simp
      | succ k ih =>
        rw [pow_succ, ih]; apply Dual.ext
        · simp [pow_succ]
        · cases k with
          | zero => simp
          | succ k =>
            simp only [dual_snd_mul, Nat.add_sub_cancel, mul_one, Nat.cast_succ, pow_succ]
            ring
    have hev : shiftDualPoly F (Polynomial.monomial n c) =
        ⟨Polynomial.C c * Polynomial.X ^ n,
          Polynomial.C c * ((n : Polynomial F) * Polynomial.X ^ (n - 1))⟩ := by
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
      have hC : shiftDualPoly F (Polynomial.C c) = ⟨Polynomial.C c, 0⟩ := by
        simp [shiftDualPoly, dualInlHom]
      have hX : shiftDualPoly F Polynomial.X = ⟨Polynomial.X, 1⟩ := by
        simp [shiftDualPoly]
      rw [hC, hX, hpow n]
      ext <;> simp [dual_fst_mul, dual_snd_mul]
    rw [hev]
    refine ⟨?_, ?_⟩
    · exact Polynomial.C_mul_X_pow_eq_monomial
    · rw [Polynomial.derivative_monomial]
      cases n with
      | zero => simp
      | succ n =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial, Nat.add_sub_cancel]
        simp only [map_mul, map_natCast]; ring

private noncomputable def dualDeriv {F : Type u} [Field F] {m N : ℕ} {d : Fin m → ℕ}
    (σ : BlockLinearRep.{u} d N) (k : Fin m) (X : Matrix (Fin (d k)) (Fin (d k)) F) :
    Matrix (Fin N) (Fin N) F :=
  fun i j ↦ (σ.eval (blockUpdate1 k (dualGL X)) i j).snd

private lemma eval_dualGL_eq {F : Type u} [Field F] {m N : ℕ} {d : Fin m → ℕ}
    (σ : BlockLinearRep.{u} d N) (k : Fin m) (X : Matrix (Fin (d k)) (Fin (d k)) F) :
    σ.eval (blockUpdate1 k (dualGL X)) =
      Matrix.of fun i j ↦ ⟨if i = j then 1 else 0, dualDeriv σ k X i j⟩ := by
  have hfst : (σ.eval (blockUpdate1 k (dualGL X))).map (dualFstHom F) = 1 := by
    rw [σ.eval_map, blockUpdate1_map]
    have h1 : Matrix.GeneralLinearGroup.map (dualFstHom F) (dualGL X) = 1 :=
      Units.ext (by
        ext p q; by_cases h : p = q <;> simp [dualGL, dualFstHom, h])
    rw [h1, blockUpdate1_one, σ.eval_one']
  ext i j
  · have h := congrFun (congrFun hfst i) j
    simpa [Matrix.one_apply, dualFstHom] using h
  · rfl

private lemma dualGL_inv {F : Type u} [Field F] {n : ℕ} (X : Matrix (Fin n) (Fin n) F) :
    (dualGL X)⁻¹ = dualGL (-X) := by
  apply Units.ext
  rw [dualGL, dualGL, unipotentGL_inv_val, unipotentGL_val]
  ext p q <;> simp [sub_eq_add_neg]

private lemma dualDeriv_add {F : Type u} [Field F] {m N : ℕ} {d : Fin m → ℕ}
    (σ : BlockLinearRep.{u} d N) (k : Fin m) (X Y : Matrix (Fin (d k)) (Fin (d k)) F) :
    dualDeriv σ k (X + Y) = dualDeriv σ k X + dualDeriv σ k Y := by
  have hmul : dualGL (X + Y) = dualGL X * dualGL Y := Units.ext (by
    ext p q <;>
      simp [dualGL, Matrix.mul_apply, Matrix.one_apply, mul_ite, ite_mul,
        Finset.sum_add_distrib, Finset.sum_ite_eq', add_comm])
  have hev := congrArg (fun g ↦ σ.eval (blockUpdate1 k g)) hmul
  rw [blockUpdate1_mul, σ.eval_mul', eval_dualGL_eq, eval_dualGL_eq, eval_dualGL_eq] at hev
  ext i j
  have hij := congrArg Dual.snd (congrFun (congrFun hev i) j)
  rw [Matrix.mul_apply] at hij
  simpa [mul_ite, ite_mul, Finset.sum_add_distrib, add_comm] using hij

private lemma dualDeriv_smul {F : Type u} [Field F] {m N : ℕ} {d : Fin m → ℕ}
    (σ : BlockLinearRep.{u} d N) (k : Fin m) (c : F) (X : Matrix (Fin (d k)) (Fin (d k)) F) :
    dualDeriv σ k (c • X) = c • dualDeriv σ k X := by
  have hmap : Matrix.GeneralLinearGroup.map (scaleDual F c) (dualGL X) = dualGL (c • X) :=
    Units.ext (by
      ext p q <;> by_cases h : p = q <;> simp [dualGL, scaleDual, h])
  ext i j
  have hij := congrArg Dual.snd
    (congrFun (congrFun (by rw [← hmap, ← blockUpdate1_map, ← σ.eval_map] :
      σ.eval (blockUpdate1 k (dualGL (c • X))) =
        (σ.eval (blockUpdate1 k (dualGL X))).map (scaleDual F c)) i) j)
  simpa [dualDeriv, scaleDual] using hij

private lemma dualDeriv_bracket {F : Type u} [Field F] {m N : ℕ} {d : Fin m → ℕ}
    (σ : BlockLinearRep.{u} d N) (k : Fin m) (X Y : Matrix (Fin (d k)) (Fin (d k)) F) :
    dualDeriv σ k (X * Y - Y * X) =
      dualDeriv σ k X * dualDeriv σ k Y - dualDeriv σ k Y * dualDeriv σ k X := by
  let ι₁ := dualInlHom (Dual F)
  let ι₂ := dualToSecond F
  let ιd := dualToDiag F
  let A₁ := Matrix.GeneralLinearGroup.map ι₁ (dualGL X)
  let A₂ := Matrix.GeneralLinearGroup.map ι₂ (dualGL Y)
  have hA₁ : A₁.val = mkD2 X 0 0 := by
    ext p q <;> by_cases h : p = q <;> simp [A₁, dualGL, ι₁, dualInlHom, mkD2, h]
  have hA₂ : A₂.val = mkD2 0 Y 0 := by
    ext p q <;> by_cases h : p = q <;> simp [A₂, dualGL, ι₂, dualToSecond, mkD2, h]
  have hA₁i_eq : A₁⁻¹ = Matrix.GeneralLinearGroup.map ι₁ (dualGL (-X)) := by
    dsimp only [A₁]; rw [← map_inv, dualGL_inv]
  have hA₂i_eq : A₂⁻¹ = Matrix.GeneralLinearGroup.map ι₂ (dualGL (-Y)) := by
    dsimp only [A₂]; rw [← map_inv, dualGL_inv]
  have hA₁i : A₁⁻¹.val = mkD2 (-X) 0 0 := by
    rw [hA₁i_eq]; ext p q <;> by_cases h : p = q <;>
      simp [dualGL, ι₁, dualInlHom, mkD2, h]
  have hA₂i : A₂⁻¹.val = mkD2 0 (-Y) 0 := by
    rw [hA₂i_eq]; ext p q <;> by_cases h : p = q <;>
      simp [dualGL, ι₂, dualToSecond, mkD2, h]
  have hcomm_gl : A₁ * A₂ * A₁⁻¹ * A₂⁻¹ =
      Matrix.GeneralLinearGroup.map ιd (dualGL (X * Y - Y * X)) := by
    apply Units.ext
    simp only [Matrix.GeneralLinearGroup.coe_mul, hA₁, hA₂, hA₁i, hA₂i, mkD2_mul]
    ext p q
    · by_cases h : p = q <;> simp [ιd, dualToDiag, dualGL, mkD2, h]
    · simp [ιd, dualToDiag, dualGL, mkD2, Matrix.one_apply]
    · simp [ιd, dualToDiag, dualGL, mkD2, Matrix.one_apply]
    · simp [ιd, dualToDiag, dualGL, mkD2, Matrix.one_apply, sub_eq_add_neg]
  have hσ₁ : σ.eval (blockUpdate1 k A₁) = mkD2 (dualDeriv σ k X) 0 0 := by
    rw [← blockUpdate1_map, ← σ.eval_map, eval_dualGL_eq]
    ext i j <;> rfl
  have hσ₂ : σ.eval (blockUpdate1 k A₂) = mkD2 0 (dualDeriv σ k Y) 0 := by
    rw [← blockUpdate1_map, ← σ.eval_map, eval_dualGL_eq]
    ext i j <;> rfl
  have hσ₁i : σ.eval (blockUpdate1 k A₁⁻¹) = mkD2 (-dualDeriv σ k X) 0 0 := by
    rw [hA₁i_eq, ← blockUpdate1_map, ← σ.eval_map, eval_dualGL_eq]
    have hneg : dualDeriv σ k (-X) = -dualDeriv σ k X := by
      simpa using dualDeriv_smul σ k (-1) X
    rw [hneg]; ext i j <;> rfl
  have hσ₂i : σ.eval (blockUpdate1 k A₂⁻¹) = mkD2 0 (-dualDeriv σ k Y) 0 := by
    rw [hA₂i_eq, ← blockUpdate1_map, ← σ.eval_map, eval_dualGL_eq]
    have hneg : dualDeriv σ k (-Y) = -dualDeriv σ k Y := by
      simpa using dualDeriv_smul σ k (-1) Y
    rw [hneg]; ext i j <;> rfl
  have hσd : σ.eval (blockUpdate1 k (Matrix.GeneralLinearGroup.map ιd (dualGL (X * Y - Y * X)))) =
      mkD2 0 0 (dualDeriv σ k (X * Y - Y * X)) := by
    rw [← blockUpdate1_map, ← σ.eval_map, eval_dualGL_eq]
    ext i j <;> rfl
  have hev := congrArg (fun g ↦ σ.eval (blockUpdate1 k g)) hcomm_gl
  rw [blockUpdate1_mul, blockUpdate1_mul, blockUpdate1_mul, σ.eval_mul', σ.eval_mul', σ.eval_mul',
    hσ₁, hσ₂, hσ₁i, hσ₂i, hσd, mkD2_mul, mkD2_mul, mkD2_mul] at hev
  ext i j
  have hij := congrArg (fun z ↦ z.snd.snd) (congrFun (congrFun hev i) j)
  simpa [mkD2, Matrix.mul_neg, Matrix.neg_mul, sub_eq_add_neg] using hij.symm

private lemma dualDeriv_comm {F : Type u} [Field F] {m N : ℕ} {d : Fin m → ℕ}
    (σ : BlockLinearRep.{u} d N) {k₁ k₂ : Fin m} (hk : k₁ ≠ k₂)
    (X : Matrix (Fin (d k₁)) (Fin (d k₁)) F) (Y : Matrix (Fin (d k₂)) (Fin (d k₂)) F) :
    dualDeriv σ k₁ X * dualDeriv σ k₂ Y = dualDeriv σ k₂ Y * dualDeriv σ k₁ X := by
  let ι₁ := dualInlHom (Dual F)
  let ι₂ := dualToSecond F
  let g₁ := blockUpdate1 k₁ (Matrix.GeneralLinearGroup.map ι₁ (dualGL X))
  let g₂ := blockUpdate1 k₂ (Matrix.GeneralLinearGroup.map ι₂ (dualGL Y))
  have hg_comm : (fun j ↦ g₁ j * g₂ j) = fun j ↦ g₂ j * g₁ j := funext fun j ↦ by
    by_cases h1 : j = k₁ <;> by_cases h2 : j = k₂
    · exact absurd (h1.symm.trans h2) hk
    · subst h1; simp [g₁, g₂, blockUpdate1, h2]
    · subst h2; simp [g₁, g₂, blockUpdate1, h1]
    · simp [g₁, g₂, blockUpdate1, h1, h2]
  have hσ₁ : σ.eval g₁ = mkD2 (dualDeriv σ k₁ X) 0 0 := by
    change σ.eval (blockUpdate1 k₁ (Matrix.GeneralLinearGroup.map ι₁ (dualGL X))) = _
    rw [← blockUpdate1_map, ← σ.eval_map, eval_dualGL_eq]
    ext i j <;> rfl
  have hσ₂ : σ.eval g₂ = mkD2 0 (dualDeriv σ k₂ Y) 0 := by
    change σ.eval (blockUpdate1 k₂ (Matrix.GeneralLinearGroup.map ι₂ (dualGL Y))) = _
    rw [← blockUpdate1_map, ← σ.eval_map, eval_dualGL_eq]
    ext i j <;> rfl
  have hev := congrArg σ.eval hg_comm
  rw [σ.eval_mul', σ.eval_mul', hσ₁, hσ₂, mkD2_mul, mkD2_mul] at hev
  ext i j
  have hij := congrArg (fun z ↦ z.snd.snd) (congrFun (congrFun hev i) j)
  simpa [mkD2] using hij

private lemma dualDeriv_diag {F : Type u} [Field F] {m N : ℕ} {d : Fin m → ℕ}
    (σ : BlockLinearRep.{u} d N) (k : Fin m) (a : Fin (d k) → F) :
    dualDeriv σ k (Matrix.diagonal a) =
      Matrix.diagonal (fun i ↦ ∑ p : Fin (d k), (σ.weight i ⟨k, p⟩ : F) * a p) := by
  let u : Fin (d k) → (Dual F)ˣ := fun p ↦
    ⟨⟨1, a p⟩, ⟨1, -a p⟩,
      by ext <;> simp [dual_fst_mul, dual_snd_mul, dual_fst_one, dual_snd_one],
      by ext <;> simp [dual_fst_mul, dual_snd_mul, dual_fst_one, dual_snd_one]⟩
  have hdiag_eq : blockUpdate1 k (dualGL (Matrix.diagonal a)) =
      fun j ↦ glDiagonal (if h : j = k then h ▸ u else fun _ ↦ 1) := by
    funext j; by_cases h : j = k
    · subst h; apply Units.ext; ext p q <;> by_cases hpq : p = q <;>
        simp [blockUpdate1, dualGL, u, hpq]
    · simp [blockUpdate1, h]
  have huz : ∀ (c : F) (z : ℤ),
      ((⟨⟨1, c⟩, ⟨1, -c⟩,
        by ext <;> simp [dual_fst_mul, dual_snd_mul, dual_fst_one, dual_snd_one],
        by ext <;> simp [dual_fst_mul, dual_snd_mul, dual_fst_one, dual_snd_one]⟩ : (Dual F)ˣ) ^ z :
          (Dual F)ˣ).val = ⟨1, (z : F) * c⟩ := by
    intro c z
    have hnat : ∀ (b : F) (n : ℕ),
        (⟨1, b⟩ : Dual F) ^ n = ⟨1, (n : F) * b⟩ := by
      intro b n; induction n with
      | zero => ext <;> simp
      | succ n ih =>
        rw [pow_succ, ih]; ext
        · simp
        · simp [Nat.cast_succ]; ring
    cases z with
    | ofNat n => simpa using hnat c n
    | negSucc n =>
      rw [zpow_negSucc]; change (⟨1, -c⟩ : Dual F) ^ (n + 1) = _
      rw [hnat (-c) (n + 1)]; ext
      · simp
      · simp; ring
  have hprod_dual : ∀ (S : Finset (Fin (d k))) (f : Fin (d k) → F),
      ∏ x ∈ S, (⟨1, f x⟩ : Dual F) = ⟨1, ∑ x ∈ S, f x⟩ := by
    intro S f; induction S using Finset.induction_on with
    | empty => ext <;> simp
    | insert x S hx ih =>
      rw [Finset.prod_insert hx, Finset.sum_insert hx, ih]
      ext <;> simp [add_comm]
  ext i j
  simp only [dualDeriv, hdiag_eq, σ.eval_diag', Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst hij; simp only [↓reduceIte]
    have hprod_eq : (∏ s : Σ j : Fin m, Fin (d j),
        ((((if h : s.1 = k then h ▸ u else fun _ ↦ 1) s.2) ^ (σ.weight i s) : (Dual F)ˣ) :
          Dual F)) =
        ∏ p : Fin (d k), (⟨1, (σ.weight i ⟨k, p⟩ : F) * a p⟩ : Dual F) := by
      rw [Fintype.prod_sigma, Finset.prod_eq_single k]
      · refine Finset.prod_congr rfl fun p _ ↦ ?_
        simp only [↓reduceDIte]; exact huz (a p) (σ.weight i ⟨k, p⟩)
      · intro j _ hjk
        refine Finset.prod_eq_one fun p _ ↦ ?_
        simp [hjk]
      · intro h; exact absurd (Finset.mem_univ k) h
    rw [hprod_eq, hprod_dual]
  · simp [hij]

private lemma dualDeriv_sum {F : Type u} [Field F] {m N : ℕ} {d : Fin m → ℕ}
    (σ : BlockLinearRep.{u} d N) (k : Fin m) {ι : Type*} (S : Finset ι)
    (f : ι → Matrix (Fin (d k)) (Fin (d k)) F) :
    dualDeriv σ k (∑ x ∈ S, f x) = ∑ x ∈ S, dualDeriv σ k (f x) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have h0 := dualDeriv_smul σ k 0 (0 : Matrix (Fin (d k)) (Fin (d k)) F)
    simpa using h0
  | insert x S hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx, dualDeriv_add, ih]

private lemma diagDiff_eq_diagonal {F : Type*} [Field F] {n : ℕ} (p q : Fin n) :
    Matrix.single p p (1 : F) - Matrix.single q q 1 =
      Matrix.diagonal
        (fun r : Fin n ↦ (if r = p then (1 : F) else 0) - if r = q then 1 else 0) := by
  ext r s
  by_cases hrs : r = s
  · subst hrs; simp [Matrix.single_apply, eq_comm]
  · have h1 : ¬ (p = r ∧ p = s) := fun ⟨a, b⟩ ↦ hrs (a.symm.trans b)
    have h2 : ¬ (q = r ∧ q = s) := fun ⟨a, b⟩ ↦ hrs (a.symm.trans b)
    simp [hrs, h1, h2]

private lemma dualDeriv_diagDiff {F : Type u} [Field F] {m N : ℕ} {d : Fin m → ℕ}
    (σ : BlockLinearRep.{u} d N) (k : Fin m) (p q : Fin (d k)) :
    dualDeriv σ k (diagDiffSl p q).1 =
      Matrix.diagonal (fun i ↦ ((σ.weight i ⟨k, p⟩ - σ.weight i ⟨k, q⟩ : ℤ) : F)) := by
  change dualDeriv σ k (Matrix.single p p 1 - Matrix.single q q 1) = _
  rw [diagDiff_eq_diagonal, dualDeriv_diag]; congr 1; ext i
  simp [mul_sub, Finset.sum_sub_distrib, Finset.sum_ite_eq']

private lemma eval_transvGL_series {F : Type u} [Field F] [CharZero F] {m N : ℕ} {d : Fin m → ℕ}
    (σ : BlockLinearRep.{u} d N) (k : Fin m) {p q : Fin (d k)} (hpq : p ≠ q) :
    ∃ D : ℕ, 1 ≤ D ∧ ∀ t : F,
      σ.eval (blockUpdate1 k (unipotentGL (t • Matrix.single p q (1 : F))
        (by simp [hpq.symm]))) =
      ∑ r ∈ Finset.range (D + 1),
        (t ^ r * ((r.factorial : F)⁻¹)) • (dualDeriv σ k (Matrix.single p q 1)) ^ r := by
  let E : Matrix (Fin (d k)) (Fin (d k)) F := Matrix.single p q 1
  have hEsq : E * E = 0 := by simp [E, hpq.symm]
  have hECsq :
      ((Polynomial.X : Polynomial F) • E.map Polynomial.C) *
        ((Polynomial.X : Polynomial F) • E.map Polynomial.C) = 0 := by
    rw [Matrix.smul_mul, Matrix.mul_smul, ← Matrix.map_mul, hEsq]
    ext r s; simp
  let trP : GL (Fin (d k)) (Polynomial F) :=
    unipotentGL ((Polynomial.X : Polynomial F) • E.map Polynomial.C) hECsq
  let M : Matrix (Fin N) (Fin N) (Polynomial F) := σ.eval (blockUpdate1 k trP)
  let A : ℕ → Matrix (Fin N) (Fin N) F := fun r i j ↦ (M i j).coeff r
  have hA0 : A 0 = 1 := by
    have hev0 : M.map (Polynomial.evalRingHom 0) = 1 := by
      rw [σ.eval_map, blockUpdate1_map]
      have h1 : Matrix.GeneralLinearGroup.map (Polynomial.evalRingHom 0) trP = 1 :=
        Units.ext (by
          ext r s; by_cases h : r = s <;>
            simp [trP, Polynomial.coe_evalRingHom, h])
      rw [h1, blockUpdate1_one, σ.eval_one']
    ext i j
    have h := congrFun (congrFun hev0 i) j
    simpa [A, Polynomial.coeff_zero_eq_eval_zero] using h
  -- ODE via `shiftDualPoly F`: `derivative (M i j) = (M * (dualDeriv σ k E).map C) i j`.
  have hODE : ∀ i j,
      Polynomial.derivative (M i j) = (M * (dualDeriv σ k E).map Polynomial.C) i j := by
    let ιC : Dual F →+* Dual (Polynomial F) :=
      { toFun := fun x ↦ ⟨Polynomial.C x.fst, Polynomial.C x.snd⟩
        map_one' := by ext <;> simp
        map_mul' := fun x y ↦ by ext <;> simp
        map_zero' := by ext <;> simp
        map_add' := fun x y ↦ by ext <;> simp }
    let ED : Matrix (Fin (d k)) (Fin (d k)) (Dual (Polynomial F)) :=
      E.map ((dualInlHom (Polynomial F)).comp Polynomial.C)
    have hEDsq : ED * ED = 0 := by
      change E.map _ * E.map _ = 0
      rw [← Matrix.map_mul, hEsq]; ext r s <;> simp
    have hsplit : Matrix.GeneralLinearGroup.map (shiftDualPoly F) trP =
        Matrix.GeneralLinearGroup.map (dualInlHom (Polynomial F)) trP *
          Matrix.GeneralLinearGroup.map ιC (dualGL E) := by
      apply Units.ext
      have hL : (Matrix.GeneralLinearGroup.map (shiftDualPoly F) trP).val =
          1 + (⟨Polynomial.X, 1⟩ : Dual (Polynomial F)) • ED := by
        have hsX : shiftDualPoly F Polynomial.X = ⟨Polynomial.X, 1⟩ := by simp [shiftDualPoly]
        have hsC : ∀ c : F, shiftDualPoly F (Polynomial.C c) = ⟨Polynomial.C c, 0⟩ := fun c ↦ by
          simp [shiftDualPoly, dualInlHom]
        ext r s <;>
          simp [trP, ED, dualInlHom, Matrix.one_apply, map_add, map_mul, hsX, hsC]
      have hR1 : (Matrix.GeneralLinearGroup.map (dualInlHom (Polynomial F)) trP).val =
          1 + (⟨Polynomial.X, 0⟩ : Dual (Polynomial F)) • ED := by
        ext r s <;> simp [trP, ED, dualInlHom, Matrix.one_apply]
      have hR2 : (Matrix.GeneralLinearGroup.map ιC (dualGL E)).val =
          1 + (⟨0, 1⟩ : Dual (Polynomial F)) • ED := by
        ext r s <;> simp [dualGL, ED, ιC, dualInlHom, Matrix.one_apply]
      rw [Matrix.GeneralLinearGroup.coe_mul, hL, hR1, hR2, mul_add, add_mul, add_mul, one_mul,
        mul_one, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul, one_mul, hEDsq, smul_zero,
        smul_zero, add_zero, add_assoc, ← add_smul]
      congr 2; ext <;> simp
    have hev := congrArg (fun g ↦ σ.eval (blockUpdate1 k g)) hsplit
    rw [blockUpdate1_mul, σ.eval_mul', ← blockUpdate1_map, ← blockUpdate1_map, ← blockUpdate1_map,
      ← σ.eval_map, ← σ.eval_map, ← σ.eval_map, eval_dualGL_eq] at hev
    intro i j
    have hij := congrArg Dual.snd (congrFun (congrFun hev i) j)
    rw [Matrix.map_apply, (shiftDualPoly_fst_snd (M i j)).2] at hij
    have hR : ((M.map (dualInlHom (Polynomial F)) *
        (Matrix.of fun a b ↦ (⟨if a = b then 1 else 0, dualDeriv σ k E a b⟩ : Dual F)).map ιC)
        i j).snd = (M * (dualDeriv σ k E).map Polynomial.C) i j := by
      simp [Matrix.mul_apply, ιC, dualInlHom]
    exact hij.trans hR
  have hAr : ∀ r : ℕ, A r = ((r.factorial : F)⁻¹) • (dualDeriv σ k E) ^ r := by
    intro r; induction r with
    | zero => simp [hA0]
    | succ r ih =>
      ext i j
      have hc := congrArg (fun f : Polynomial F ↦ f.coeff r) (hODE i j)
      rw [Polynomial.coeff_derivative] at hc
      have hmul_c : ((M * (dualDeriv σ k E).map Polynomial.C) i j).coeff r =
          (A r * dualDeriv σ k E) i j := by
        rw [Matrix.mul_apply, Matrix.mul_apply]
        simp [A, Polynomial.coeff_mul_C]
      rw [hmul_c, ih] at hc
      have hr1 : ((r + 1 : ℕ) : F) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero r)
      have hfac : ((r + 1).factorial : F) = ((r + 1 : ℕ) : F) * (r.factorial : F) := by
        rw [Nat.factorial_succ]; push_cast; rfl
      have hstep : A (r + 1) i j = ((r + 1 : ℕ) : F)⁻¹ *
          (((r.factorial : F)⁻¹ • (dualDeriv σ k E) ^ r * dualDeriv σ k E) i j) := by
        have h1 : A (r + 1) i j * ((r : F) + 1) =
            ((r.factorial : F)⁻¹ • (dualDeriv σ k E) ^ r * dualDeriv σ k E) i j := by
          simpa [A, Nat.cast_succ] using hc
        have h2 : ((r : F) + 1) ≠ 0 := by exact_mod_cast hr1
        calc A (r + 1) i j = (A (r + 1) i j * ((r : F) + 1)) * ((r : F) + 1)⁻¹ := by
              rw [mul_assoc, mul_inv_cancel₀ h2, mul_one]
          _ = ((r + 1 : ℕ) : F)⁻¹ * _ := by rw [h1, mul_comm]; push_cast; rfl
      rw [hstep, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, ← pow_succ, hfac, mul_inv,
        Matrix.smul_apply, smul_eq_mul, mul_assoc]
  let degM : Fin N × Fin N → ℕ := fun p ↦ (M p.1 p.2).natDegree
  let D : ℕ := Finset.univ.sup degM + 1
  refine ⟨D, by omega, fun t ↦ ?_⟩
  have hev_t : σ.eval (blockUpdate1 k (unipotentGL (t • E) (by simp [hEsq]))) =
      M.map (Polynomial.evalRingHom t) := by
    rw [σ.eval_map, blockUpdate1_map]
    congr 2; apply Units.ext; ext r s; by_cases h : r = s <;>
      simp [trP, E, Matrix.single_apply, apply_ite (Polynomial.eval t),
        Polynomial.coe_evalRingHom, h]
  rw [hev_t]; ext i j
  have hlt : (M i j).natDegree < D + 1 := by
    have hle : degM (i, j) ≤ Finset.univ.sup degM :=
      Finset.le_sup (f := degM) (Finset.mem_univ (i, j))
    exact Nat.lt_succ_of_le (le_trans hle (Nat.le_succ _))
  rw [Matrix.map_apply, Polynomial.coe_evalRingHom, Polynomial.eval_eq_sum_range' (n := D + 1) hlt]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have h1 : (M i j).coeff r = ((r.factorial : F)⁻¹) * ((dualDeriv σ k E) ^ r) i j := by
    simpa [A] using congrFun (congrFun (hAr r) i) j
  rw [h1]; ring

private lemma gl_inv_implies_lie_inv {F : Type u} [Field F] [CharZero F]
    {m N : ℕ} {d : Fin m → ℕ} (σ : BlockLinearRep.{u} d N)
    (W : Submodule F (Fin N → F))
    (hW : ∀ g : ∀ k, GL (Fin (d k)) F, ∀ w ∈ W, σ.eval g *ᵥ w ∈ W)
    (k : Fin m) (X : slSub F (d k)) {w : Fin N → F} (hw : w ∈ W) :
    dualDeriv σ k X.1 *ᵥ w ∈ W := by
  have hsingle_inv : ∀ (v : Fin N → F), v ∈ W → ∀ {p q : Fin (d k)} (_ : p ≠ q),
      dualDeriv σ k (Matrix.single p q 1) *ᵥ v ∈ W := by
    intro v hv p q hpq
    obtain ⟨D, hD1, hD⟩ := eval_transvGL_series (F := F) σ k hpq
    let qv : ℕ → (Fin N → F) ⧸ W := fun r ↦
      W.mkQ (((r.factorial : F)⁻¹) • ((dualDeriv σ k (Matrix.single p q 1)) ^ r *ᵥ v))
    have hpoly0 : ∀ t : F, ∑ r ∈ Finset.range (D + 1), t ^ r • qv r = 0 := fun t ↦ by
      have hmem : σ.eval (blockUpdate1 k (unipotentGL (t • Matrix.single p q (1 : F))
          (by simp [hpq.symm]))) *ᵥ v ∈ W := hW _ v hv
      rw [hD t, Matrix.sum_mulVec] at hmem
      have hq : W.mkQ (∑ r ∈ Finset.range (D + 1),
          ((t ^ r * (r.factorial : F)⁻¹) • (dualDeriv σ k (Matrix.single p q 1)) ^ r) *ᵥ v) =
          0 :=
        (Submodule.Quotient.mk_eq_zero W).mpr hmem
      rw [map_sum] at hq
      simpa only [qv, Matrix.smul_mulVec, map_smul, mul_smul] using hq
    have hqv1 : qv 1 = 0 := by
      let bQ := Module.finBasis F ((Fin N → F) ⧸ W)
      have hcoord : ∀ idx, bQ.coord idx (qv 1) = 0 := fun idx ↦ by
        let P : Polynomial F := ∑ r ∈ Finset.range (D + 1),
          Polynomial.C (bQ.coord idx (qv r)) * Polynomial.X ^ r
        have hP0 : P = 0 := Polynomial.eq_zero_of_infinite_isRoot P
          (Set.infinite_univ.mono fun t _ ↦ by
            have ht := congrArg (bQ.coord idx) (hpoly0 t)
            simp only [map_sum, map_smul, smul_eq_mul, map_zero] at ht
            change Polynomial.evalRingHom t P = 0
            rw [map_sum, ← ht]
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            simp only [map_mul, map_pow, Polynomial.coe_evalRingHom, Polynomial.eval_C,
              Polynomial.eval_X]
            ring)
        have hc1 := congrArg (fun f : Polynomial F ↦ f.coeff 1) hP0
        simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow,
          Polynomial.coeff_zero] at hc1
        have h1mem : 1 ∈ Finset.range (D + 1) := Finset.mem_range.mpr (by omega)
        simpa [Finset.sum_ite_eq', h1mem] using hc1
      exact bQ.repr.injective (Finsupp.ext fun idx ↦ by
        simpa [Module.Basis.coord_apply] using hcoord idx)
    simpa [qv, Submodule.Quotient.mk_eq_zero] using hqv1
  by_cases hdk : 2 ≤ d k
  · have hXeq := slSub_eq_span_single X.1 X.2 (by omega)
    rw [hXeq, dualDeriv_add, Matrix.add_mulVec, dualDeriv_sum, dualDeriv_sum]
    refine W.add_mem ?_ ?_
    · rw [Matrix.sum_mulVec]
      refine W.sum_mem fun p _ ↦ ?_
      rw [dualDeriv_sum, Matrix.sum_mulVec]
      refine W.sum_mem fun q hq ↦ ?_
      rw [dualDeriv_smul, Matrix.smul_mulVec]
      exact W.smul_mem _ (hsingle_inv w hw (Finset.ne_of_mem_erase hq).symm)
    · rw [Matrix.sum_mulVec]
      refine W.sum_mem fun p hp ↦ ?_
      have hp0 : p ≠ ⟨0, by omega⟩ := Finset.ne_of_mem_erase hp
      have hbr_d : Matrix.single p ⟨0, by omega⟩ (1 : F) * Matrix.single ⟨0, by omega⟩ p 1 -
          Matrix.single ⟨0, by omega⟩ p 1 * Matrix.single p ⟨0, by omega⟩ 1 =
          Matrix.single p p 1 - Matrix.single ⟨0, by omega⟩ ⟨0, by omega⟩ 1 := by
        simp [Matrix.single_mul_single_same]
      rw [dualDeriv_smul, ← hbr_d, dualDeriv_bracket,
        Matrix.smul_mulVec, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      exact W.smul_mem _ (W.sub_mem
        (hsingle_inv _ (hsingle_inv w hw hp0.symm) hp0)
        (hsingle_inv _ (hsingle_inv w hw hp0) hp0.symm))
  · have hX0 : X.1 = 0 := slSub_eq_bot_of_le_one (by omega) X.2
    have h0 : dualDeriv σ k (0 : Matrix (Fin (d k)) (Fin (d k)) F) = 0 := by
      simpa using dualDeriv_smul σ k 0 (0 : Matrix (Fin (d k)) (Fin (d k)) F)
    rw [hX0, h0, Matrix.zero_mulVec]; exact W.zero_mem

private lemma lie_and_zwt_inv_implies_gl_inv {F : Type u} [Field F] [CharZero F]
    {m N : ℕ} {d : Fin m → ℕ} (σ : BlockLinearRep.{u} d N)
    (χ : Fin m → ℤ) (Uχ : Submodule F (Fin N → F))
    (hUχ_zwt : ∀ u ∈ Uχ, ∀ i : Fin N, (fun k ↦ ∑ p : Fin (d k), σ.weight i ⟨k, p⟩) ≠ χ → u i = 0)
    (hUχ_lie : ∀ k (X : slSub F (d k)), ∀ u ∈ Uχ, dualDeriv σ k X.1 *ᵥ u ∈ Uχ)
    (g : ∀ k, GL (Fin (d k)) F) {u : Fin N → F} (hu : u ∈ Uχ) :
    σ.eval g *ᵥ u ∈ Uχ := by
  classical
  let zwt : Fin N → Fin m → ℤ := fun i k ↦ ∑ p : Fin (d k), σ.weight i ⟨k, p⟩
  have hUχ_block : ∀ (k : Fin m) (gk : GL (Fin (d k)) F),
      ∀ v ∈ Uχ, σ.eval (blockUpdate1 k gk) *ᵥ v ∈ Uχ := by
    intro k gk
    have hdiag_inv : ∀ (t : Fin (d k) → Fˣ), ∀ v ∈ Uχ,
        σ.eval (blockUpdate1 k (glDiagonal t)) *ᵥ v ∈ Uχ := by
      intro t v hv
      by_cases hdk0 : d k = 0
      · have h1 : glDiagonal t = 1 := Units.ext (by ext p; exact (hdk0 ▸ p).elim0)
        rw [h1, blockUpdate1_one, σ.eval_one', Matrix.one_mulVec]; exact hv
      · have hdk_pos : 0 < d k := Nat.pos_of_ne_zero hdk0
        have hwt_proj : ∀ (w : Fin (d k) → ℤ),
            (fun i ↦ if (fun p : Fin (d k) ↦ σ.weight i ⟨k, p⟩) = w then v i else 0) ∈ Uχ := by
          intro w
          have hstep : ∀ (T : Finset (Fin (d k))),
              (fun i ↦ if ∀ p ∈ T, σ.weight i ⟨k, p⟩ - σ.weight i ⟨k, ⟨0, hdk_pos⟩⟩ =
                w p - w ⟨0, hdk_pos⟩ then v i else 0) ∈ Uχ := by
            intro T; induction T using Finset.induction_on with
            | empty => simpa using hv
            | insert p T hp ih =>
              have hd := dualDeriv_diagDiff (F := F) σ k p ⟨0, hdk_pos⟩
              have hmem := proj_mem_of_diag_invariant
                (fun i ↦ ((σ.weight i ⟨k, p⟩ - σ.weight i ⟨k, ⟨0, hdk_pos⟩⟩ : ℤ) : F)) Uχ
                (fun x hx ↦ hd ▸ hUχ_lie k (diagDiffSl p ⟨0, hdk_pos⟩) x hx)
                ((w p - w ⟨0, hdk_pos⟩ : ℤ) : F) ih
              convert hmem using 1; ext i
              by_cases h1 :
                σ.weight i ⟨k, p⟩ - σ.weight i ⟨k, ⟨0, hdk_pos⟩⟩ = w p - w ⟨0, hdk_pos⟩
              · by_cases h2 : ∀ q ∈ T, σ.weight i ⟨k, q⟩ - σ.weight i ⟨k, ⟨0, hdk_pos⟩⟩ =
                  w q - w ⟨0, hdk_pos⟩ <;> simp [h1, h2]
              · have hne : ((σ.weight i ⟨k, p⟩ - σ.weight i ⟨k, ⟨0, hdk_pos⟩⟩ : ℤ) : F) ≠
                    ((w p - w ⟨0, hdk_pos⟩ : ℤ) : F) := fun heq ↦ h1 (Int.cast_injective heq)
                simp only [Finset.mem_insert, forall_eq_or_imp, h1, false_and, ↓reduceIte, hne]
          by_cases hsum_w : ∑ p : Fin (d k), w p = χ k
          · convert hstep Finset.univ using 1; ext i
            have hvχ : zwt i ≠ χ → v i = 0 := hUχ_zwt v hv i
            by_cases hvi : v i = 0
            · simp [hvi]
            · have hzi : zwt i = χ := by_contra fun hne ↦ hvi (hvχ hne)
              have hiff : ((fun p : Fin (d k) ↦ σ.weight i ⟨k, p⟩) = w) ↔
                  (∀ p : Fin (d k), σ.weight i ⟨k, p⟩ - σ.weight i ⟨k, ⟨0, hdk_pos⟩⟩ =
                    w p - w ⟨0, hdk_pos⟩) := by
                constructor
                · intro heq p; rw [← heq]
                · intro hall; funext p
                  have hsum_eq : ∑ q : Fin (d k), (σ.weight i ⟨k, q⟩ - w q) = 0 := by
                    rw [Finset.sum_sub_distrib, hsum_w]; exact sub_eq_zero.mpr (congrFun hzi k)
                  have hconst : ∀ q : Fin (d k), σ.weight i ⟨k, q⟩ - w q =
                      σ.weight i ⟨k, ⟨0, hdk_pos⟩⟩ - w ⟨0, hdk_pos⟩ := fun q ↦ by
                    have hq := hall q; omega
                  simp_rw [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                    nsmul_eq_mul] at hsum_eq
                  have hδ : σ.weight i ⟨k, ⟨0, hdk_pos⟩⟩ - w ⟨0, hdk_pos⟩ = 0 :=
                    (mul_eq_zero.mp hsum_eq).resolve_left (by omega)
                  have hp := hconst p; omega
              simp [hiff]
          · have hzero :
                (fun i ↦ if (fun p : Fin (d k) ↦ σ.weight i ⟨k, p⟩) = w then v i else 0) = 0 := by
              ext i; by_cases heq : (fun p : Fin (d k) ↦ σ.weight i ⟨k, p⟩) = w
              · have hzi : zwt i ≠ χ := fun h ↦ hsum_w (by
                  rw [← congrFun h k]; simp [zwt, heq])
                simp [heq, hUχ_zwt v hv i hzi]
              · simp [heq]
            rw [hzero]; exact Uχ.zero_mem
        let Wset : Finset (Fin (d k) → ℤ) := Finset.univ.image fun i p ↦ σ.weight i ⟨k, p⟩
        have hv_sum : v = ∑ w ∈ Wset,
            (fun i ↦ if (fun p : Fin (d k) ↦ σ.weight i ⟨k, p⟩) = w then v i else 0) := by
          ext i; simp only [Finset.sum_apply]
          rw [Finset.sum_eq_single (fun p : Fin (d k) ↦ σ.weight i ⟨k, p⟩)]
          · simp
          · intro w _ hw; simp [hw.symm]
          · intro h; exact absurd (Finset.mem_image_of_mem _ (Finset.mem_univ i)) h
        rw [hv_sum, Matrix.mulVec_sum]
        refine Uχ.sum_mem fun w _ ↦ ?_
        have hact_w : σ.eval (blockUpdate1 k (glDiagonal t)) *ᵥ
            (fun i ↦ if (fun p : Fin (d k) ↦ σ.weight i ⟨k, p⟩) = w then v i else 0) =
            (∏ p : Fin (d k), (((t p) ^ (w p) : Fˣ) : F)) •
              (fun i ↦ if (fun p : Fin (d k) ↦ σ.weight i ⟨k, p⟩) = w then v i else 0) := by
          have hbl : blockUpdate1 k (glDiagonal t) =
              fun j ↦ glDiagonal (if h : j = k then h ▸ t else fun _ ↦ 1) := by
            funext j; by_cases h : j = k
            · subst h; simp [blockUpdate1]
            · simp [blockUpdate1, h]
          rw [hbl, σ.eval_diag']; ext i
          simp only [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
          by_cases hw : (fun p : Fin (d k) ↦ σ.weight i ⟨k, p⟩) = w
          · simp only [hw, ↓reduceIte]; congr 1
            rw [Fintype.prod_sigma, Finset.prod_eq_single k]
            · refine Finset.prod_congr rfl fun p _ ↦ ?_
              have hwp : σ.weight i ⟨k, p⟩ = w p := congrFun hw p
              simp [hwp]
            · intro j _ hjk; exact Finset.prod_eq_one fun p _ ↦ by simp [hjk]
            · intro h; exact absurd (Finset.mem_univ k) h
          · simp [hw]
        rw [hact_w]; exact Uχ.smul_mem _ (hwt_proj w)
    have htrans_inv : ∀ (tr : Matrix.TransvectionStruct (Fin (d k)) F)
        (hdet : tr.toMatrix.det ≠ 0),
        ∀ v ∈ Uχ,
          σ.eval (blockUpdate1 k
            (Matrix.GeneralLinearGroup.mkOfDetNeZero tr.toMatrix hdet)) *ᵥ v ∈ Uχ := by
      intro tr hdet v hv
      obtain ⟨D, _, hD⟩ := eval_transvGL_series (F := F) σ k tr.hij
      have hgl_eq : Matrix.GeneralLinearGroup.mkOfDetNeZero tr.toMatrix hdet =
          unipotentGL (tr.c • Matrix.single tr.i tr.j (1 : F))
            (by simp [tr.hij.symm]) := by
        apply Units.ext; ext p q
        simp [Matrix.TransvectionStruct.toMatrix, Matrix.transvection, Matrix.single_apply]
      rw [hgl_eq, hD tr.c, Matrix.sum_mulVec]
      refine Uχ.sum_mem fun r _ ↦ ?_
      rw [Matrix.smul_mulVec]
      refine Uχ.smul_mem _ ?_
      have hpow : ∀ n : ℕ,
          (dualDeriv σ k (Matrix.single tr.i tr.j 1)) ^ n *ᵥ v ∈ Uχ := fun n ↦ by
        induction n with
        | zero => simpa using hv
        | succ n ih =>
          rw [pow_succ', ← Matrix.mulVec_mulVec]
          exact hUχ_lie k ⟨Matrix.single tr.i tr.j 1, single_mem_slSub tr.hij⟩ _ ih
      exact hpow r
    have hind := Matrix.diagonal_transvection_induction_of_det_ne_zero
      (P := fun M ↦ ∀ hM : M.det ≠ 0, ∀ v ∈ Uχ,
        σ.eval (blockUpdate1 k (Matrix.GeneralLinearGroup.mkOfDetNeZero M hM)) *ᵥ v ∈ Uχ)
      gk.val (Matrix.GeneralLinearGroup.det_ne_zero gk)
      (fun D hD hM v hv ↦ by
        have hDne : ∀ p : Fin (d k), D p ≠ 0 := fun p hp ↦ hD (by
          rw [Matrix.det_diagonal]; exact Finset.prod_eq_zero (Finset.mem_univ p) hp)
        have hgl : Matrix.GeneralLinearGroup.mkOfDetNeZero (Matrix.diagonal D) hM =
            glDiagonal (fun p ↦ Units.mk0 (D p) (hDne p)) := Units.ext rfl
        rw [hgl]; exact hdiag_inv _ v hv)
      (fun tr hM v hv ↦ htrans_inv tr hM v hv)
      (fun A B hA hB pA pB hAB v hv ↦ by
        have hgl : Matrix.GeneralLinearGroup.mkOfDetNeZero (A * B) hAB =
            Matrix.GeneralLinearGroup.mkOfDetNeZero A hA *
              Matrix.GeneralLinearGroup.mkOfDetNeZero B hB := Units.ext rfl
        rw [hgl, blockUpdate1_mul, σ.eval_mul', ← Matrix.mulVec_mulVec]
        exact pA hA _ (pB hB v hv))
      (Matrix.GeneralLinearGroup.det_ne_zero gk)
    have hgk_eq : Matrix.GeneralLinearGroup.mkOfDetNeZero gk.val
        (Matrix.GeneralLinearGroup.det_ne_zero gk) = gk := Units.ext rfl
    rwa [hgk_eq] at hind
  have hprod_g : ∀ T : Finset (Fin m),
      σ.eval (fun j ↦ if j ∈ T then g j else 1) *ᵥ u ∈ Uχ := by
    intro T; induction T using Finset.induction_on with
    | empty => simpa [σ.eval_one'] using hu
    | insert k T hk ih =>
      have hmul : (fun j ↦ if j ∈ insert k T then g j else 1) =
          fun j ↦ blockUpdate1 k (g k) j * (if j ∈ T then g j else 1) := funext fun j ↦ by
        by_cases hj : j = k
        · subst hj; simp [blockUpdate1, hk]
        · simp [blockUpdate1, hj]
      rw [hmul, σ.eval_mul', ← Matrix.mulVec_mulVec]
      exact hUχ_block k (g k) _ ih
  simpa using hprod_g Finset.univ

/-- Complete reducibility of polynomial representations of `H = ∏_{k : Fin m} GL_{d k}` in
characteristic `0`: every `H(F)`-invariant subspace `W₀ ≤ W₁` of `Fin N → F` admits an
`H(F)`-invariant complement `U ≤ W₁` with `W₀ ⊔ U = W₁` and `W₀ ⊓ U = ⊥`. -/
theorem exists_invariant_complement {F : Type u} [Field F] [CharZero F]
    {m N : ℕ} {d : Fin m → ℕ} (σ : BlockLinearRep.{u} d N)
    (W₀ W₁ : Submodule F (Fin N → F)) (hle : W₀ ≤ W₁)
    (hW₀ : ∀ g : ∀ k, GL (Fin (d k)) F, ∀ w ∈ W₀, σ.eval g *ᵥ w ∈ W₀)
    (hW₁ : ∀ g : ∀ k, GL (Fin (d k)) F, ∀ w ∈ W₁, σ.eval g *ᵥ w ∈ W₁) :
    ∃ U : Submodule F (Fin N → F), U ≤ W₁ ∧
      (∀ g : ∀ k, GL (Fin (d k)) F, ∀ u ∈ U, σ.eval g *ᵥ u ∈ U) ∧
      W₀ ⊔ U = W₁ ∧ W₀ ⊓ U = ⊥ := by
  classical
  let zwt : Fin N → Fin m → ℤ := fun i k ↦ ∑ p : Fin (d k), σ.weight i ⟨k, p⟩
  let u2 : Fˣ := Units.mk0 (2 : F) (by norm_num)
  have hu2_inj : Function.Injective (fun z : ℤ ↦ ((u2 ^ z : Fˣ) : F)) := by
    intro a b hab
    have hgt : ∀ n : ℕ, 0 < n → (2 : F) ^ n ≠ 1 := fun n hn heq ↦ by
      have hq : ((2 ^ n : ℕ) : F) = ((1 : ℕ) : F) := by simpa using heq
      have hnat : 2 ^ n = 1 := Nat.cast_injective hq
      have h2 : 2 ≤ 2 ^ n := Nat.le_self_pow hn.ne' 2
      omega
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt'
    · have hpos : 0 < (b - a).toNat := by omega
      have h1 : u2 ^ (b - a) = 1 := by
        rw [zpow_sub, mul_inv_eq_one]; exact Units.ext hab.symm
      have hpow : (u2 : F) ^ (b - a).toNat = 1 := by
        have := congrArg Units.val h1
        rw [← Int.toNat_of_nonneg (by omega : 0 ≤ b - a), zpow_natCast] at this
        simpa using this
      exact hgt _ hpos hpow
    · have hpos : 0 < (a - b).toNat := by omega
      have h1 : u2 ^ (a - b) = 1 := by
        rw [zpow_sub, mul_inv_eq_one]; exact Units.ext hab
      have hpow : (u2 : F) ^ (a - b).toNat = 1 := by
        have := congrArg Units.val h1
        rw [← Int.toNat_of_nonneg (by omega : 0 ≤ a - b), zpow_natCast] at this
        simpa using this
      exact hgt _ hpos hpow
  have hproj_Z : ∀ (W : Submodule F (Fin N → F)),
      (∀ g : ∀ k, GL (Fin (d k)) F, ∀ w ∈ W, σ.eval g *ᵥ w ∈ W) →
      ∀ (χ : Fin m → ℤ) (w : Fin N → F), w ∈ W →
        (fun i ↦ if zwt i = χ then w i else 0) ∈ W := by
    intro W hW χ w hw
    have hstep : ∀ (T : Finset (Fin m)),
        (fun i ↦ if ∀ k ∈ T, zwt i k = χ k then w i else 0) ∈ W := by
      intro T; induction T using Finset.induction_on with
      | empty => simpa using hw
      | insert k T hk ih =>
        let t : ∀ j : Fin m, Fin (d j) → Fˣ := fun j _ ↦ if j = k then u2 else 1
        have hdiag_t : σ.eval (fun j ↦ glDiagonal (t j)) =
            Matrix.diagonal (fun i ↦ ((u2 ^ (zwt i k) : Fˣ) : F)) := by
          rw [σ.eval_diag']; congr 1; ext i
          rw [Fintype.prod_sigma, Finset.prod_eq_single k]
          · have hz : ∀ S : Finset (Fin (d k)),
                ∏ p ∈ S, (((u2 ^ (σ.weight i ⟨k, p⟩) : Fˣ) : F)) =
                  ((u2 ^ (∑ p ∈ S, σ.weight i ⟨k, p⟩) : Fˣ) : F) := by
              intro S; induction S using Finset.induction_on with
              | empty => simp
              | insert a S ha ih' =>
                rw [Finset.prod_insert ha, Finset.sum_insert ha, ih', zpow_add, Units.val_mul]
            simpa [t, zwt] using hz Finset.univ
          · intro j _ hjk; exact Finset.prod_eq_one fun p _ ↦ by simp [t, hjk]
          · intro h; exact absurd (Finset.mem_univ k) h
        have hmem := proj_mem_of_diag_invariant (fun i ↦ ((u2 ^ (zwt i k) : Fˣ) : F)) W
          (fun v hv ↦ hdiag_t ▸ hW (fun j ↦ glDiagonal (t j)) v hv) ((u2 ^ (χ k) : Fˣ) : F) ih
        convert hmem using 1; ext i
        by_cases h1 : zwt i k = χ k
        · by_cases h2 : ∀ j ∈ T, zwt i j = χ j <;> simp [h1, h2]
        · have hne : ((u2 ^ (zwt i k) : Fˣ) : F) ≠ ((u2 ^ (χ k) : Fˣ) : F) :=
            fun heq ↦ h1 (hu2_inj heq)
          simp only [Finset.mem_insert, forall_eq_or_imp, h1, false_and, ↓reduceIte, hne]
    convert hstep Finset.univ using 1; ext i
    by_cases h : zwt i = χ
    · simp [h]
    · have h' : ¬ ∀ k : Fin m, zwt i k = χ k := fun hall ↦ h (funext hall)
      simp [h, h']
  let act : ∀ k : Fin m, slSub F (d k) →ₗ[F] Module.End F (Fin N → F) := fun k ↦
    { toFun := fun X ↦ (dualDeriv σ k X.1).mulVecLin
      map_add' := fun X Y ↦ by ext v i; simp [dualDeriv_add]
      map_smul' := fun c X ↦ by ext v i; simp [dualDeriv_smul] }
  have hact_br : ∀ k (X Y : slSub F (d k)),
      act k (slBracket X Y) = act k X ∘ₗ act k Y - act k Y ∘ₗ act k X := fun k X Y ↦ by
    ext v; simp [act, dualDeriv_bracket]
  have hact_comm : ∀ k₁ k₂, k₁ ≠ k₂ → ∀ (X : slSub F (d k₁)) (Y : slSub F (d k₂)),
      act k₁ X ∘ₗ act k₂ Y = act k₂ Y ∘ₗ act k₁ X := fun k₁ k₂ hk X Y ↦ by
    ext v
    simp only [act, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply, Matrix.mulVecLin_apply,
      Matrix.mulVec_mulVec]
    rw [dualDeriv_comm σ hk]
  have hact_diag : ∀ k (p q : Fin (d k)), IsIntDiag (act k (diagDiffSl p q)) := by
    intro k p q
    change IsIntDiag (F := F) (dualDeriv σ k (diagDiffSl p q).1).mulVecLin
    rw [dualDeriv_diagDiff]
    exact isIntDiag_of_diag _
  let Vχ : (Fin m → ℤ) → Submodule F (Fin N → F) := fun χ ↦
    { carrier := {v | ∀ i, zwt i ≠ χ → v i = 0}
      add_mem' := fun ha hb i hi ↦ by simp [ha i hi, hb i hi]
      zero_mem' := fun _ _ ↦ rfl
      smul_mem' := fun c _ ha i hi ↦ by simp [ha i hi] }
  have hVχ_lie : ∀ χ k (X : slSub F (d k)), ∀ v ∈ Vχ χ, act k X v ∈ Vχ χ := by
    intro χ k X v hv
    have hVχ_inv_H : ∀ (k' : Fin m) (g : GL (Fin (d k')) F),
        ∀ u ∈ Vχ χ, σ.eval (blockUpdate1 k' g) *ᵥ u ∈ Vχ χ := by
      intro k' g u hu i hi
      let j₀ : Fin m := Classical.choose (Function.ne_iff.mp hi)
      have hj₀ : zwt i j₀ ≠ χ j₀ := Classical.choose_spec (Function.ne_iff.mp hi)
      let tj : ∀ j : Fin m, Fin (d j) → Fˣ := fun j _ ↦ if j = j₀ then u2 else 1
      have hcomm_gl : (fun j ↦ glDiagonal (tj j) * blockUpdate1 k' g j) =
          fun j ↦ blockUpdate1 k' g j * glDiagonal (tj j) := funext fun j ↦ by
        apply Units.ext; ext p q
        by_cases hj : j = j₀
        · subst hj; simp [tj, Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm]
        · simp [tj, hj]
      have hdiag_tj : σ.eval (fun j ↦ glDiagonal (tj j)) =
          Matrix.diagonal (fun r ↦ ((u2 ^ (zwt r j₀) : Fˣ) : F)) := by
        rw [σ.eval_diag']; congr 1; ext r
        rw [Fintype.prod_sigma, Finset.prod_eq_single j₀]
        · have hz : ∀ S : Finset (Fin (d j₀)),
              ∏ p ∈ S, (((u2 ^ (σ.weight r ⟨j₀, p⟩) : Fˣ) : F)) =
                ((u2 ^ (∑ p ∈ S, σ.weight r ⟨j₀, p⟩) : Fˣ) : F) := by
            intro S; induction S using Finset.induction_on with
            | empty => simp
            | insert a S ha ih' =>
              rw [Finset.prod_insert ha, Finset.sum_insert ha, ih', zpow_add, Units.val_mul]
          simpa [tj, zwt] using hz Finset.univ
        · intro j _ hne; exact Finset.prod_eq_one fun p _ ↦ by simp [tj, hne]
        · intro h; exact absurd (Finset.mem_univ j₀) h
      have hact_u : σ.eval (fun j ↦ glDiagonal (tj j)) *ᵥ u = ((u2 ^ (χ j₀) : Fˣ) : F) • u := by
        rw [hdiag_tj]; ext r; simp only [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
        by_cases hr : zwt r = χ
        · rw [hr]
        · rw [hu r hr, mul_zero, mul_zero]
      have hcomm_eval := congrArg (fun gg ↦ (σ.eval gg *ᵥ u) i) hcomm_gl
      rw [σ.eval_mul', σ.eval_mul', ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hact_u,
        Matrix.mulVec_smul, hdiag_tj, Matrix.mulVec_diagonal, Pi.smul_apply,
        smul_eq_mul] at hcomm_eval
      have hne_u2 : ((u2 ^ (zwt i j₀) : Fˣ) : F) - ((u2 ^ (χ j₀) : Fˣ) : F) ≠ 0 :=
        sub_ne_zero.mpr fun heq ↦ hj₀ (hu2_inj heq)
      have hsub : (((u2 ^ (zwt i j₀) : Fˣ) : F) - ((u2 ^ (χ j₀) : Fˣ) : F)) *
          (σ.eval (blockUpdate1 k' g) *ᵥ u) i = 0 := by rw [sub_mul, hcomm_eval, sub_self]
      exact (mul_eq_zero.mp hsub).resolve_left hne_u2
    have hVχ_H : ∀ g : ∀ j, GL (Fin (d j)) F, ∀ u ∈ Vχ χ, σ.eval g *ᵥ u ∈ Vχ χ := by
      intro g u hu
      have hprod_g : ∀ T : Finset (Fin m),
          σ.eval (fun j ↦ if j ∈ T then g j else 1) *ᵥ u ∈ Vχ χ := by
        intro T; induction T using Finset.induction_on with
        | empty => simpa [σ.eval_one'] using hu
        | insert k' T hk' ih =>
          have hmul : (fun j ↦ if j ∈ insert k' T then g j else 1) =
              fun j ↦ blockUpdate1 k' (g k') j * (if j ∈ T then g j else 1) := funext fun j ↦ by
            by_cases hj : j = k'
            · subst hj; simp [blockUpdate1, hk']
            · simp [blockUpdate1, hj]
          rw [hmul, σ.eval_mul', ← Matrix.mulVec_mulVec]
          exact hVχ_inv_H k' (g k') _ ih
      simpa using hprod_g Finset.univ
    exact gl_inv_implies_lie_inv σ (Vχ χ) hVχ_H k X hv
  have hcompl_χ : ∀ χ : Fin m → ℤ, ∃ Uχ : Submodule F (Fin N → F),
      Uχ ≤ W₁ ⊓ Vχ χ ∧
      (∀ k (X : slSub F (d k)), ∀ u ∈ Uχ, act k X u ∈ Uχ) ∧
      (W₀ ⊓ Vχ χ) ⊔ Uχ = W₁ ⊓ Vχ χ ∧ (W₀ ⊓ Vχ χ) ⊓ Uχ = ⊥ := fun χ ↦
    exists_lie_compl act hact_br hact_comm hact_diag (W₀ ⊓ Vχ χ) (W₁ ⊓ Vχ χ)
      (inf_le_inf_right _ hle)
      (fun k X x ⟨hx₀, hxχ⟩ ↦ ⟨gl_inv_implies_lie_inv σ W₀ hW₀ k X hx₀, hVχ_lie χ k X x hxχ⟩)
      (fun k X x ⟨hx₁, hxχ⟩ ↦ ⟨gl_inv_implies_lie_inv σ W₁ hW₁ k X hx₁, hVχ_lie χ k X x hxχ⟩)
  let Uχ : (Fin m → ℤ) → Submodule F (Fin N → F) := fun χ ↦ Classical.choose (hcompl_χ χ)
  have hUχ_spec : ∀ χ, Uχ χ ≤ W₁ ⊓ Vχ χ ∧
      (∀ k (X : slSub F (d k)), ∀ u ∈ Uχ χ, act k X u ∈ Uχ χ) ∧
      (W₀ ⊓ Vχ χ) ⊔ Uχ χ = W₁ ⊓ Vχ χ ∧ (W₀ ⊓ Vχ χ) ⊓ Uχ χ = ⊥ :=
    fun χ ↦ Classical.choose_spec (hcompl_χ χ)
  have hUχ_H : ∀ χ (g : ∀ k, GL (Fin (d k)) F), ∀ u ∈ Uχ χ, σ.eval g *ᵥ u ∈ Uχ χ :=
    fun χ g _ hu ↦ lie_and_zwt_inv_implies_gl_inv σ χ (Uχ χ)
      (fun u hu i hi ↦ ((hUχ_spec χ).1 hu).2 i hi)
      (fun k X u hu ↦ (hUχ_spec χ).2.1 k X u hu) g hu
  let χSet : Finset (Fin m → ℤ) := Finset.univ.image zwt
  let U : Submodule F (Fin N → F) := ⨆ χ ∈ χSet, Uχ χ
  refine ⟨U, iSup₂_le fun χ _ ↦ (hUχ_spec χ).1.trans inf_le_left, ?_, ?_, ?_⟩
  · intro g u hu
    refine Submodule.iSup_induction' (motive := fun x _ ↦ σ.eval g *ᵥ x ∈ U) _
      (fun χ x hx ↦ ?_) (by simp)
      (fun x y _ _ hx hy ↦ by rw [Matrix.mulVec_add]; exact U.add_mem hx hy) hu
    refine Submodule.iSup_induction' (motive := fun y _ ↦ σ.eval g *ᵥ y ∈ U) _
      (fun hχ y hy ↦ Submodule.mem_iSup_of_mem χ (Submodule.mem_iSup_of_mem hχ (hUχ_H χ g y hy)))
      (by simp) (fun a b _ _ ha hb ↦ by rw [Matrix.mulVec_add]; exact U.add_mem ha hb) hx
  · refine le_antisymm (sup_le hle (iSup₂_le fun χ _ ↦ (hUχ_spec χ).1.trans inf_le_left))
      fun w hw ↦ ?_
    have hw_sum : w = ∑ χ ∈ χSet, (fun i ↦ if zwt i = χ then w i else 0) := by
      ext i; simp only [Finset.sum_apply]
      rw [Finset.sum_eq_single (zwt i)]
      · simp
      · intro χ _ hχ; simp [hχ.symm]
      · intro h; exact absurd (Finset.mem_image_of_mem zwt (Finset.mem_univ i)) h
    rw [hw_sum]
    refine (W₀ ⊔ U).sum_mem fun χ hχ ↦ ?_
    have hwχ : (fun i ↦ if zwt i = χ then w i else 0) ∈ W₁ ⊓ Vχ χ :=
      ⟨hproj_Z W₁ hW₁ χ w hw, fun i hi ↦ by simp [hi]⟩
    rw [← (hUχ_spec χ).2.2.1] at hwχ
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hwχ
    rw [← hab]
    exact Submodule.add_mem_sup ha.1 (Submodule.mem_iSup_of_mem χ (Submodule.mem_iSup_of_mem hχ hb))
  · rw [eq_bot_iff]; intro u hu
    obtain ⟨huW₀, huU⟩ := Submodule.mem_inf.mp hu
    have hproj_mem_Uχ : ∀ χ ∈ χSet, (fun i ↦ if zwt i = χ then u i else 0) ∈ Uχ χ := by
      intro χ hχ
      refine Submodule.iSup_induction'
        (motive := fun x _ ↦ (fun i ↦ if zwt i = χ then x i else 0) ∈ Uχ χ) _
        (fun χ' x hx ↦ Submodule.iSup_induction'
          (motive := fun y _ ↦ (fun i ↦ if zwt i = χ then y i else 0) ∈ Uχ χ) _
          (fun _ y hy ↦ by
            by_cases hEq : χ' = χ
            · subst hEq
              have heq : (fun i ↦ if zwt i = χ' then y i else 0) = y := by
                ext i; by_cases h : zwt i = χ'
                · simp [h]
                · simp [h, ((hUχ_spec χ').1 hy).2 i h]
              rwa [heq]
            · have h0 : (fun i ↦ if zwt i = χ then y i else 0) = 0 := by
                ext i; by_cases h : zwt i = χ
                · have hne : zwt i ≠ χ' := fun h' ↦ hEq (h'.symm.trans h)
                  simp [h, ((hUχ_spec χ').1 hy).2 i hne]
                · simp [h]
              rw [h0]; exact (Uχ χ).zero_mem)
          (by convert (Uχ χ).zero_mem using 1; ext i; simp)
          (fun a b _ _ ha hb ↦ by
            convert (Uχ χ).add_mem ha hb using 1
            ext i; by_cases h : zwt i = χ <;> simp [h]) hx)
        (by convert (Uχ χ).zero_mem using 1; ext i; simp)
        (fun a b _ _ ha hb ↦ by
          convert (Uχ χ).add_mem ha hb using 1
          ext i; by_cases h : zwt i = χ <;> simp [h]) huU
    rw [Submodule.mem_bot]; ext i
    have hχi : zwt i ∈ χSet := Finset.mem_image_of_mem zwt (Finset.mem_univ i)
    have hp0 : (fun j ↦ if zwt j = zwt i then u j else 0) = 0 :=
      (Submodule.mem_bot F).mp ((hUχ_spec (zwt i)).2.2.2 ▸ Submodule.mem_inf.mpr
        ⟨⟨hproj_Z W₀ hW₀ (zwt i) u huW₀, fun j hj ↦ by simp [hj]⟩, hproj_mem_Uχ (zwt i) hχi⟩)
    simpa using congrFun hp0 i

end TauCeti.AlgebraicGeometry.KempfFlag

end
