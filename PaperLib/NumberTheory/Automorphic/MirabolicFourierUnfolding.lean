module
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Group.AddChar
public import Mathlib.Algebra.Ring.TransferInstance
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.Tactic.Group
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Topology.Algebra.InfiniteSum.Group
/-! # Mirabolic Subgroups, Shalika–Piatetski-Shapiro Unfolding, and Whittaker Nonvanishing
After Shalika (1974), Piatetski-Shapiro (1979), and Goldfeld–Hundley (2011), Ch. 12 (`rIM`). -/
@[expose] public noncomputable section
namespace NumberTheory.Automorphic.MirabolicFourierUnfolding
open scoped BigOperators Matrix ENNReal ComplexConjugate
open MeasureTheory
local notation "mGL" => Matrix.GeneralLinearGroup.map
local notation "mMulAp" => Matrix.mul_apply
local notation "mOneNe" => Matrix.one_apply_ne
local notation "mOneEq" => Matrix.one_apply_eq
local notation "sEqZ" => Finset.sum_eq_zero
local notation "sCongr" => Finset.sum_congr
local notation "sEqS" => Fintype.sum_eq_single
local notation "qOut" => Quotient.out
local notation "qRmp" => QuotientGroup.rightRel_apply.mp
local notation "qRmpr" => QuotientGroup.rightRel_apply.mpr
local notation "mSTop" => MeasurableSpace.measurableSet_top
local notation "cAddM" => AddChar.map_add_eq_mul
local notation "cZero" => AddChar.map_zero_eq_one
local notation "uVMul" => Units.val_mul
local notation "mExt" => Matrix.ext
local notation "algM" => algebraMap
local notation "subLe" => Nat.sub_le
local notation "cAg" => congrArg
local notation "qLft" => Quotient.lift
local notation "cStar" => continuous_star.comp_stronglyMeasurable
local notation "mPi" => Measure.pi
local notation "mMulTr" => Matrix.mul_apply.trans
theorem dite_t {α : Sort*} {P} [Decidable P] (h : P) {t : P → α} {e : ¬P → α} : dite P t e = t h :=
  dite_eq_left_of_eq_true (eq_true h)
private theorem dite_f {α : Sort*} {P} [Decidable P] (h : ¬P) {t : P → α} {e : ¬P → α} : dite P t e
  = e h := dite_eq_right_of_eq_false (eq_false h)
private theorem ite_t {α : Sort*} {P} [Decidable P] (h : P) {t e : α} : ite P t e = t :=
  ite_eq_left_iff.mpr fun c ↦ absurd h c
private theorem ite_f {α : Sort*} {P} [Decidable P] (h : ¬P) {t e : α} : ite P t e = e :=
  ite_eq_right_iff.mpr fun c ↦ absurd c h
private theorem gl_ext {R} [Semiring R] {n} {g h : GL (Fin n) R} (H : ∀ i j, g.val i j = h.val i j)
  : g = h := Units.ext (mExt H)
private theorem sFL {M} [AddCommMonoid M] {n m} (hmn : m ≤ n) (f : Fin n → M) (hf : ∀ r : Fin n,
  ¬r.1 < m → f r = 0) : ∑ r : Fin n, f r = ∑ r : Fin m, f (Fin.castLE hmn r) := by
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (Fin.castLE hmn))) fun r _ hr ↦ hf
    r fun hlt ↦ hr (Finset.mem_image.mpr ⟨⟨r.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩),
    Finset.sum_image fun _ _ _ _ hab ↦ Fin.castLE_injective hmn hab]
theorem rIM {R} [Semiring R] {n} {A B : Matrix (Fin n) (Fin n) R} {i : Fin n}
    (hA : ∀ k, A i k = (1 : Matrix _ _ R) i k) (j : Fin n) : (A * B) i j = B i j := by
  rw [mMulAp, sEqS i (fun k hk ↦ by rw [hA k, mOneNe hk.symm, zero_mul]), hA i, mOneEq, one_mul]
theorem bMZ {R} [Semiring R] {n r} {M N : Matrix (Fin n) (Fin n) R} (hM : ∀ i j : Fin n, ¬(i.1 < r ∧
  r ≤ j.1) → M i j = 0) (hN : ∀ i j : Fin n, ¬(i.1 < r ∧ r ≤ j.1) → N i j = 0) : M * N = 0 := mExt
  fun a b ↦ mMulTr <| sEqZ fun k _ ↦ if hkr : r ≤ k.1 then (by rw [hN k b fun h ↦ not_lt_of_ge hkr
  h.1, mul_zero]) else (by rw [hM a k fun h ↦ hkr h.2, zero_mul])
theorem cMZ {R} [Semiring R] {n k} {C M : Matrix (Fin n) (Fin n) R} (hC : ∀ i r : Fin n, r.1 ≠ k → C
  i r = 0) (hM : ∀ r j : Fin n, r.1 = k → M r j = 0) : C * M = 0 := mExt fun i j ↦ mMulTr <| sEqZ
  fun r _ ↦ if hr : r.1 = k then (by rw [hM r j hr, mul_zero]) else (by rw [hC i r hr, zero_mul])
theorem sqZ {R} [Ring R] {x : R} (hx : x * x = 0) : (1 + x) * (1 - x) = 1 ∧ (1 - x) * (1 + x) = 1 :=
  ⟨(by rw [add_mul, one_mul, mul_sub, mul_one, hx, sub_zero, sub_add_cancel]), (by rw [sub_mul,
  one_mul, mul_add, mul_one, hx, add_zero, add_sub_cancel_right])⟩
private theorem one_add_m {R} [Ring R] {x y : R} (h : x * y = 0) : (1 + x) * (1 + y) = 1 + (x + y)
  := by rw [mul_add, mul_one, add_mul, one_mul, h, add_zero, add_assoc]
/-- Unipotent unit `1 + N ∈ GL_n(A)` attached to `N * N = 0`. -/
def uGL {A} [CommRing A] {n} (N : Matrix (Fin n) (Fin n) A) (hN : N * N = 0) : GL (Fin n) A := ⟨1 +
  N, 1 - N, (sqZ hN).1, (sqZ hN).2⟩
/-- Diagonal `F`-algebra image submodule inside `A`. -/
def AlgebraRange (F A : Type*) [Field F] [CommRing A] [Algebra F A] : Submodule F A :=
  LinearMap.range (Algebra.linearMap F A)
local macro:max "QFA" F:term:max A:term:max : term => `(($A ⧸ AlgebraRange $F $A))
/-- Canonical `F`-linear quotient map `A →ₗ[F] A ⧸ AlgebraRange F A`. -/
def toQ (F A : Type*) [Field F] [CommRing A] [Algebra F A] : A →ₗ[F] A ⧸ AlgebraRange F A :=
  Submodule.mkQ (AlgebraRange F A)
theorem ex_alg {F A} [Field F] [CommRing A] [Algebra F A] {x y : A} (h : toQ F A x = toQ F A y) : ∃
  c : F, y = algM F A c + x := ((Submodule.Quotient.eq _).mp h).elim fun c hc ↦ ⟨-c, (by simp only
  [map_neg, ← Algebra.linearMap_apply, hc, neg_sub, sub_add_cancel])⟩
/-- Zero-preserving section `A ⧸ AlgebraRange F A → A` sending `0 ↦ 0`. -/
def qL {F A} [Field F] [CommRing A] [Algebra F A] (q : QFA F A) : A :=
  @ite _ (q = 0) (Classical.dec _) 0 (qOut q)
private theorem lQZ {F A} [Field F] [CommRing A] [Algebra F A] : qL (0 : QFA F A) = 0 :=
  @ite_t _ _ (Classical.dec _) rfl _ _
private theorem tQL {F A} [Field F] [CommRing A] [Algebra F A] (q : QFA F A) : toQ F A (qL q) = q :=
  @dite _ (q = 0) (Classical.dec _) (fun hq ↦ by rw [hq, lQZ, map_zero]) fun hq ↦
    (cAg (toQ F A) (@ite_f _ _ (Classical.dec _) hq _ _)).trans (Quotient.out_eq q)
/-- Coordinatewise zero-preserving lift `(Fin m → QFA F A) → (Fin m → A)`. -/
def lQV {F A} [Field F] [CommRing A] [Algebra F A] {m} (q : Fin m → QFA F A) : Fin m → A := fun i ↦
  qL (q i)
private theorem lQV_zero {F A} [Field F] [CommRing A] [Algebra F A] {m} : lQV (0 : Fin m → QFA F A)
  = 0 := funext fun _ ↦ lQZ
/-- Mirabolic subgroup `P_n(A) ≤ GL_n(A)` fixing `e_{n-1}^T`. -/
def mirabolicSubgroup (A : Type*) [CommRing A] (n : ℕ) : Subgroup (GL (Fin n) A) where
  carrier := {g | ∀ i j : Fin n, i.1 + 1 = n → g.val i j = (1 : Matrix (Fin n) (Fin n) A) i j}
  one_mem' _ _ _ := rfl
  mul_mem' {g h} hg hh i j hi := (rIM (hg i · hi) j).trans (hh i j hi)
  inv_mem' {g} hg i j hi := (rIM (hg i · hi) j).symm.trans (by rw [mul_inv_cancel, Units.val_one] :
    (g * g⁻¹).val i j = (1 : Matrix (Fin n) (Fin n) A) i j)
local notation "mSub" => mirabolicSubgroup
/-- Maximal-parabolic `(r, n - r)` unipotent radical. -/
def maxParabolicUnipotent (A : Type*) [CommRing A] (n r : ℕ) : Subgroup (GL (Fin n) A) where
  carrier := {u | ∀ i j : Fin n, ¬(i.1 < r ∧ r ≤ j.1) → u.val i j = (1 : Matrix _ _ A) i j}
  one_mem' _ _ _ := rfl
  mul_mem' {u v} hu hv i j hij := if hir : r ≤ i.1 then (rIM (fun k ↦ hu i k (by omega)) j).trans
    (hv i j hij) else by rw [uVMul, mMulAp, sEqS j (fun k hkj ↦ by
    rw [hv k j (by omega), mOneNe hkj, mul_zero]), hv j j (by omega), mOneEq, mul_one, hu i j hij]
  inv_mem' {u} hu i j hij := by
    have hsq : (u.val - 1) * (u.val - 1) = 0 := bMZ (r := r) (fun a b h ↦ sub_eq_zero.mpr (hu a b
      h)) (fun a b h ↦ sub_eq_zero.mpr (hu a b h))
    have hl := cAg ((u⁻¹).val * ·) (show u.val * (1 - (u.val - 1)) = 1 by simpa using (sqZ hsq).1)
    rw [← Matrix.mul_assoc, ← uVMul, inv_mul_cancel, Units.val_one, one_mul, mul_one] at hl
    simp [← hl, hu i j hij]
theorem mU_iff {A} [CommRing A] {m} (w : GL (Fin (m + 1)) A) : (∀ a b : Fin (m + 1), b.1 + 1 ≠ m + 1
  ∨ a = b → w.val a b = (1 : Matrix _ _ A) a b) ↔ w ∈ maxParabolicUnipotent A (m + 1) m := ⟨fun hw a
  b hab ↦ hw a b (if heq : a = b then Or.inr heq else Or.inl fun hb ↦ hab ⟨Nat.lt_of_le_of_ne
  (Nat.le_of_lt_succ a.2) fun hv ↦ heq (Fin.ext (by omega)), by omega⟩), fun hw a b hab ↦ hw a b fun
  ⟨h1, h2⟩ ↦ hab.elim (fun _ ↦ by omega) fun heq ↦ absurd (heq ▸ h1) (not_lt.mpr h2)⟩
/-- Mirabolic unipotent radical `V_n(A) ≤ GL_n(A)`. -/
def mirabolicUnipotentRadical (A : Type*) [CommRing A] (n : ℕ) : Subgroup (GL (Fin n) A) where
  carrier := {v | ∀ i j : Fin n, j.1 + 1 ≠ n ∨ i = j → v.val i j = (1 : Matrix _ _ A) i j}
  one_mem' _ _ _ := rfl
  mul_mem' {u v} hu hv i j h := Nat.casesOn n (fun _ _ _ _ i _ _ ↦ absurd i.2 (Nat.not_lt_zero _))
    (fun m a b ha hb i j h ↦ (mU_iff (a * b)).mpr ((maxParabolicUnipotent A _ m).mul_mem ((mU_iff
    a).mp ha) ((mU_iff b).mp hb)) i j h) u v hu hv i j h
  inv_mem' {v} hv i j h := Nat.casesOn n (fun _ _ i _ _ ↦ absurd i.2 (Nat.not_lt_zero _)) (fun m a
    ha i j h ↦ (mU_iff a⁻¹).mpr ((maxParabolicUnipotent A _ m).inv_mem ((mU_iff a).mp ha)) i j h) v
    hv i j h
/-- Upper-unitriangular unipotent subgroup `N_n(A) ≤ GL_n(A)`. -/
def upperUnitriang (A : Type*) [CommRing A] (n : ℕ) : Subgroup (GL (Fin n) A) where
  carrier := {u | (∀ i : Fin n, u.val i i = 1) ∧ (∀ i j : Fin n, j < i → u.val i j = 0)}
  one_mem' := ⟨fun _ ↦ mOneEq _, fun _ _ hij ↦ mOneNe (ne_of_gt hij)⟩
  mul_mem' {u v} hu hv := ⟨fun i ↦ (by rw [uVMul, mMulAp, sEqS i (fun k hki ↦ (lt_or_gt_of_ne
    hki).elim (fun h ↦ by
        rw [hu.2 i k h, zero_mul]) (fun h ↦ by rw [hv.2 k i h, mul_zero])), hu.1 i, hv.1 i,
        one_mul]),
    fun i j hij ↦ mMulTr <| sEqZ fun k _ ↦ if hki : k < i then (by rw [hu.2 i k hki, zero_mul]) else
      (by rw [hv.2 k j (lt_of_lt_of_le hij (not_lt.mp hki)), mul_zero])⟩
  inv_mem' {u} hu :=
    let instInv : Invertible u.val := u.invertible
    have hup : Matrix.BlockTriangular (u⁻¹).val id := Matrix.coe_units_inv u ▸
      Matrix.blockTriangular_inv_of_blockTriangular (b := id) hu.2
    ⟨fun i ↦ by have hd := cAg (fun g : GL (Fin n) A ↦ g.val i i) (inv_mul_cancel u)
                rwa [uVMul, mMulAp, sEqS i (fun k hki ↦ (lt_or_gt_of_ne hki).elim (fun h ↦ by
                  rw [hup h, zero_mul]) (fun h ↦ by rw [hu.2 k i h, mul_zero])), hu.1 i, mul_one,
                  Units.val_one, mOneEq] at hd, hup⟩
local notation "uUGL" => upperUnitriang
theorem uU_le {A} [CommRing A] {n} {u : GL (Fin n) A} (hu : u ∈ uUGL A n) {i j : Fin n} (hij : j ≤
  i) : u.val i j = (1 : Matrix _ _ A) i j := (eq_or_lt_of_le hij).elim (fun h ↦ h ▸ (hu.1 i).trans
  (mOneEq i).symm) fun h ↦ (hu.2 i j h).trans (mOneNe (ne_of_gt h)).symm
/-- Main superdiagonal sum `∑_{j = i + 1} M_{i,j}`. -/
def superdiagTrace {A : Type*} [AddCommMonoid A] {n : ℕ} (M : Matrix (Fin n) (Fin n) A) : A := ∑ i :
  Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 = i.1 + 1), M i j
local notation "sTr" => superdiagTrace
/-- Generic unipotent character `ψ_N : N_n(A) →* Circle`. -/
def whittakerUnipotentChar {A : Type*} [CommRing A] (n : ℕ) (ψ : AddChar A Circle) : upperUnitriang
  A n →* Circle := ⟨⟨fun u ↦ ψ (sTr u.1.val), show ψ (sTr (1 : Matrix (Fin n) (Fin n) A)) = 1 by
  rw [show sTr (1 : Matrix (Fin n) (Fin n) A) = 0 from sEqZ fun i _ ↦ sEqZ fun j hj ↦ mOneNe fun h ↦
    Nat.succ_ne_self i.1 (((Finset.mem_filter.mp hj).2).symm.trans (cAg Fin.val h.symm)), cZero]⟩,
  fun u v ↦ show ψ (sTr (u.1 * v.1).val) = _ by
      rw [show sTr (u.1 * v.1).val = sTr u.1.val + sTr v.1.val by
        simp only [superdiagTrace, ← Finset.sum_add_distrib]
        refine sCongr rfl fun i _ ↦ sCongr rfl fun j hj ↦ ?_
        have hij : j.1 = i.1 + 1 := (Finset.mem_filter.mp hj).2
        rw [uVMul, mMulAp, Fintype.sum_eq_add i j (fun h ↦ Nat.succ_ne_self i.1 (hij.symm.trans (cAg
          Fin.val h.symm))) (fun k ⟨hki, hkj⟩ ↦ (lt_or_gt_of_ne hki).elim (fun h ↦ by
          rw [u.2.2 i k h, zero_mul]) fun h ↦ by
          rw [v.2.2 k j (Fin.lt_def.mpr (Nat.lt_of_le_of_ne (hij ▸ Nat.succ_le_of_lt h)
            (Fin.val_ne_of_ne hkj).symm)), mul_zero]), u.2.1 i, v.2.1 j, one_mul, mul_one,
          add_comm], cAddM]⟩
/-- Nilpotent column-`m` matrix placing `x` in rows `0..m-1`. -/
def cM {A} [Zero A] (n m : ℕ) (x : Fin m → A) : Matrix (Fin n) (Fin n) A := Matrix.of fun i j ↦ if h
  : i.1 < m ∧ j.1 = m then x ⟨i.1, h.1⟩ else 0
/-- Nilpotent block matrix placing `X (i, j)` in row `i < m` and column `m + j < k`. -/
def pM {A} [Zero A] (n m k : ℕ) (X : (Fin m × Fin (k - m)) → A) : Matrix (Fin n) (Fin n) A :=
  Matrix.of fun i j ↦ if h : i.1 < m ∧ m ≤ j.1 ∧ j.1 < k then X (⟨i.1, h.1⟩, ⟨j.1 - m, by omega⟩)
  else 0
theorem cM_sq {A} [CommRing A] {n m} (x y : Fin m → A) : cM n m x * cM n m y = 0 := cMZ (fun _ _ hr
  ↦ dite_f fun h ↦ hr h.2) (fun _ _ hr ↦ dite_f fun h ↦ ne_of_lt h.1 hr)
theorem pM_sq {A} [CommRing A] {n m k} (X : Fin m × Fin (k - m) → A) : pM n m k X * pM n m k X = 0
  := bMZ (r := m) (fun _ _ c ↦ dite_f fun h ↦ c ⟨h.1, h.2.1⟩) (fun _ _ c ↦ dite_f fun h ↦ c ⟨h.1,
  h.2.1⟩)
/-- Column unipotent shear `u^{(m)}(x) ∈ GL_n(A)`. -/
def colUnipotentShear (A : Type*) [CommRing A] (n m : ℕ) (x : Fin m → A) : GL (Fin n) A := uGL (cM n
  m x) (cM_sq x x)
local notation "cSh" => colUnipotentShear
/-- Partial parabolic block shear placing `X (i, j)` in row `i < m` and column `m + j < k`. -/
def pSh (A : Type*) [CommRing A] (n m k : ℕ) (X : (Fin m × Fin (k - m)) → A) : GL (Fin n) A := uGL
  (pM n m k X) (pM_sq X)
/-- Block-diagonal top-left matrix `diag(M, I_{n-m})`. -/
def eMat {R} [CommRing R] (n m : ℕ) (M : Matrix (Fin m) (Fin m) R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦ if a : i.1 < m then if b : j.1 < m then M ⟨i.1, a⟩ ⟨j.1, b⟩ else 0 else if i =
  j then 1 else 0
theorem cSv {A} [CommRing A] {n m} (x : Fin m → A) (i j : Fin n) : (colUnipotentShear A n m x).val i
  j = (1 : Matrix _ _ A) i j + if h : i.1 < m ∧ j.1 = m then x ⟨i.1, h.1⟩ else 0 := rfl
theorem cS_m {A} [CommRing A] {n m} (x : Fin m → A) (B : Matrix (Fin n) (Fin n) A) (i j : Fin n) :
  ((cSh A n m x).val * B) i j = B i j + if h : i.1 < m ∧ m < n then x ⟨i.1, h.1⟩ * B ⟨m, h.2⟩ j else
  0 := by
  rw [show (cSh A n m x).val = 1 + cM n m x from rfl, add_mul, Matrix.one_mul, Matrix.add_apply]
  refine cAg (B i j + ·) (mMulTr ?_)
  exact if h : i.1 < m ∧ m < n then by rw [sEqS ⟨m, h.2⟩ (fun r hrm ↦ by
    simp [cM, show ¬(i.1 < m ∧ r.1 = m) from fun hr ↦ hrm (Fin.ext hr.2)]), show cM n m x i ⟨m, h.2⟩
    = x ⟨i.1, h.1⟩ by simp [cM, h.1], dite_t h]
  else by simp [cM, h, show ∀ r : Fin n, ¬(i.1 < m ∧ r.1 = m) by omega]
private theorem m_cS {A} [CommRing A] {n m} (B : Matrix (Fin n) (Fin n) A) (x : Fin m → A) (i j :
  Fin n) : (B * (cSh A n m x).val) i j = B i j + if j.1 = m then ∑ r : Fin m, (if hr : r.1 < n then
  B i ⟨r.1, hr⟩ * x r else 0) else 0 := by
  rw [show (cSh A n m x).val = 1 + cM n m x from rfl, mul_add, Matrix.mul_one, Matrix.add_apply]
  refine cAg (B i j + ·) (mMulTr ?_)
  exact if hjm : j.1 = m then by
    have hmn : m < n := hjm ▸ j.2
    simp only [cM, Matrix.of_apply, hjm, ↓reduceIte, and_true]
    exact (sFL (le_of_lt hmn) _ fun r hr ↦ by simp [hr]).trans (sCongr rfl fun r _ ↦ by
        change B i ⟨r.1, lt_trans r.2 hmn⟩ * (if h : r.1 < m then x ⟨r.1, h⟩ else 0) = _
        rw [dite_t r.2, dite_t (lt_trans r.2 hmn)])
  else by simp [cM, hjm]
@[scoped simp] theorem colUnipotentShear_zero {A} [CommRing A] {n m} : cSh A n m 0 = 1 := gl_ext fun
  _ _ ↦ by simp [cSv]
private theorem cSh_add {A} [CommRing A] {n m} (x y : Fin m → A) : cSh A n m (x + y) = cSh A n m x *
  cSh A n m y := Units.ext <| (cAg (1 + ·) (mExt fun i j ↦ if h : i.1 < m ∧ j.1 = m then by
  simp [cM, h] else by simp [cM, h])).trans (one_add_m (cM_sq x y)).symm
theorem cS_u {A} [CommRing A] {n m} (x : Fin m → A) : cSh A n m x ∈ uUGL A n := ⟨fun i ↦ (by rw
  [cSv, mOneEq, dite_f (by omega), add_zero]), fun i j hij ↦ (by rw [cSv, mOneNe (ne_of_gt hij),
  dite_f fun h ↦ absurd (h.2 ▸ Fin.lt_def.mp hij) (not_lt_of_gt h.1), add_zero])⟩
private theorem cSh_mS {A} [CommRing A] {n m} (hmn : m < n) (x : Fin m → A) : cSh A n m x ∈ mSub A n
  := fun i j hi ↦ by
  rw [cSv, dite_f fun hc ↦ absurd (hi ▸ Nat.succ_le_of_lt hc.1) (not_le_of_gt hmn), add_zero]
theorem pS_cS {A} [CommRing A] {n m k} (hk : k = m + 1) (X : (Fin m × Fin (k - m)) → A) :
  pSh A n m k X = cSh A n m (fun i ↦ X (i, ⟨0, by omega⟩)) := by
  subst hk
  refine gl_ext fun i j ↦ cAg ((1 : Matrix _ _ A) i j + ·) ?_
  simp only [pM, cM, Matrix.of_apply]
  exact if h : i.1 < m ∧ j.1 = m then by rw [dite_t ⟨h.1, by omega, by omega⟩, dite_t h]
                                         exact cAg X (Prod.ext rfl (Fin.ext (by omega)))
  else by rw [dite_f (by omega), dite_f h]
theorem eMat_one {A} [CommRing A] (n m : ℕ) : eMat n m (1 : Matrix (Fin m) (Fin m) A) = 1 := mExt
  fun i j ↦ if hi : i.1 < m then if hj : j.1 < m then (by simp [eMat, Matrix.one_apply, hi, hj,
  Fin.ext_iff]) else (by simp [eMat, Matrix.one_apply, hi, hj, show i ≠ j from fun h ↦ hj (h ▸ hi)])
  else (by simp [eMat, Matrix.one_apply, hi])
theorem eMat_mul {A} [CommRing A] {n m} (hmn : m ≤ n) (M N : Matrix (Fin m) (Fin m) A) : eMat n m (M
  * N) = eMat n m M * eMat n m N := mExt fun i j ↦ if hi : i.1 < m then if hj : j.1 < m then (by
      rw [mMulAp, sFL hmn _ fun r hr ↦ by simp [eMat, hi, hr]]
      simp only [eMat, Matrix.of_apply, hi, hj, ↓reduceDIte, Matrix.mul_apply]
      exact sCongr rfl fun r _ ↦ by simp [r.2])
    else (by
      rw [mMulAp]
      simp only [eMat, Matrix.of_apply, hi, hj, ↓reduceDIte]
      exact (sEqZ fun r _ ↦ if hr : r.1 < m then (by simp [hr]) else (by simp [hr])).symm)
  else (by
    rw [mMulAp, sEqS i fun r hri ↦ by simp [eMat, hi, hri.symm]]
    simp [eMat, hi])
/-- Block-diagonal homomorphism `GL_m(R) →* GL_n(R)` (`γ ↦ diag(γ, I_{n-m})`) for `m ≤ n`. -/
def eGL {R} [CommRing R] {n m} (hmn : m ≤ n) : GL (Fin m) R →* GL (Fin n) R := ⟨⟨fun γ ↦ ⟨eMat n m
  γ.val, eMat n m (γ⁻¹).val, (by rw [← eMat_mul hmn, Units.mul_inv, eMat_one]), (by rw [← eMat_mul
  hmn, Units.inv_mul, eMat_one])⟩, Units.ext (eMat_one n m)⟩, fun γ₁ γ₂ ↦ Units.ext (eMat_mul hmn
  γ₁.val γ₂.val)⟩
private theorem map_cSh {R S} [CommRing R] [CommRing S] (f : R →+* S) (n m : ℕ) (x : Fin m → R) :
  mGL f (cSh R n m x) = cSh S n m (f ∘ x) := gl_ext fun i j ↦ show f ((cSh R n m x).val i j) = (cSh
  S n m (f ∘ x)).val i j by simp [cSv, Matrix.one_apply, apply_ite f, apply_dite f]
private theorem eGL_id {R} [CommRing R] {n} (γ : GL (Fin n) R) : eGL (Nat.le_refl n) γ = γ := gl_ext
  fun _ _ ↦ by simp [eGL, eMat]
private theorem eGL_trans {R} [CommRing R] {n k m} (hmk : m ≤ k) (hkn : k ≤ n) (γ : GL (Fin m) R) :
  eGL hkn (eGL hmk γ) = eGL (le_trans hmk hkn) γ := gl_ext fun i j ↦ if hi : i.1 < m then if hj :
  j.1 < m then (by simp [eGL, eMat, hi, lt_of_lt_of_le hi hmk, hj, lt_of_lt_of_le hj hmk]) else (by
  simp [eGL, eMat, hi, lt_of_lt_of_le hi hmk, hj]) else if hik : i.1 < k then if hjk : j.1 < k then
  (by simp [eGL, eMat, hi, hik, hjk, Fin.ext_iff]) else (by simp [eGL, eMat, hi, hik, hjk, show i ≠
  j from fun h ↦ hjk (h ▸ hik)]) else (by simp [eGL, eMat, hi, hik])
theorem eGL_mS {R} [CommRing R] {n m} (hmn : m < n) (γ : GL (Fin m) R) : eGL (Nat.le_of_lt hmn) γ ∈
  mSub R n := fun i j hi ↦ by simp [eGL, eMat, show ¬i.1 < m by omega, Matrix.one_apply]
/-- Subgroup `N_n(F) ≤ P_n(F)` via `upperUnitriang`. -/
def mirabolicUnipotentSubgroup (F : Type*) [Field F] (n : ℕ) : Subgroup (mirabolicSubgroup F n) :=
  (uUGL F n).comap (mSub F n).subtype
local macro:max "mRC" F:term:max m:term:max : term =>
  `(Quotient (QuotientGroup.rightRel (mSub $F $m)))
local macro:max "uMC" F:term:max m:term:max : term =>
  `(Quotient (QuotientGroup.rightRel (mirabolicUnipotentSubgroup $F $m)))
theorem mirabolicRadical_eq_maxParabolicUnipotent (A : Type*) [CommRing A] (m : ℕ) :
  mirabolicUnipotentRadical A (m + 1) = maxParabolicUnipotent A (m + 1) m := Subgroup.ext mU_iff
theorem mirabolicRadical_le_mirabolicSubgroup (A : Type*) [CommRing A] (n : ℕ) :
  mirabolicUnipotentRadical A n ≤ mSub A n := fun _ hv i j hi ↦ hv i j (if h : i = j then Or.inr h
  else Or.inl fun _ ↦ h (Fin.ext (by omega)))
theorem rRel_mS {F} [Field F] {m} (x y : GL (Fin (m + 1)) F) : QuotientGroup.rightRel (mSub F (m +
  1)) x y ↔ (fun j ↦ x.val (Fin.last m) j) = (fun j ↦ y.val (Fin.last m) j) :=
  QuotientGroup.rightRel_apply.trans ⟨fun h ↦ funext fun j ↦ (rIM (h _ · rfl) j).symm.trans (by rw
  [inv_mul_cancel_right] : ((y * x⁻¹) * x).val (Fin.last m) j = y.val (Fin.last m) j), fun h i j hi
  ↦ (Fin.ext (Nat.succ_inj.mp hi) : i = Fin.last m).symm ▸ (by rw [uVMul, mMulAp, sCongr rfl fun k _
  ↦ cAg (· * (x⁻¹).val k j) (congrFun h k).symm, ← mMulAp, ← uVMul, mul_inv_cancel, Units.val_one])⟩
/-- Bijection `P_{m+1}(F) \ GL_{m+1}(F) ≃ {c // c ≠ 0}`. -/
def mirabolicRowEquiv (F : Type*) [Field F] (m : ℕ) :
  mRC F (m + 1) ≃ {c : Fin (m + 1) → F // c ≠ 0} := Equiv.ofBijective (qLft (fun g
  : GL (Fin (m + 1)) F ↦ ⟨fun j ↦ g.val (Fin.last m) j, fun h0 ↦ zero_ne_one <| (by rw [uVMul,
  mMulAp, sEqZ fun k _ ↦ by
            rw [show g.val (Fin.last m) k = 0 from congrFun h0 k, zero_mul]] :
          (g * g⁻¹).val (Fin.last m) (Fin.last m) = 0).symm.trans
          (by rw [mul_inv_cancel, Units.val_one, mOneEq])⟩)
      fun x y hxy ↦ Subtype.ext ((rRel_mS x y).mp hxy))
    ⟨fun q₁ q₂ ↦ Quotient.inductionOn₂ q₁ q₂ fun x y hxy ↦ Quotient.sound ((rRel_mS x y).mpr (cAg
      Subtype.val hxy)), fun ⟨c, hc⟩ ↦ (Function.ne_iff.mp hc).elim fun k hck ↦ by
      let σ := Equiv.swap k (Fin.last m)
      let L : Matrix (Fin (m + 1)) (Fin (m + 1)) F := Matrix.of fun i j ↦ if i = Fin.last m then c
        (σ j) else (1 : Matrix _ _ F) i j
      have hLd : L.det ≠ 0 := (show L.IsLowerTriangular from fun i j hij ↦ by
        simp [L, ne_of_lt (lt_of_lt_of_le (show i < j from hij) (Fin.le_last j)),
          Matrix.one_apply_ne (ne_of_lt (show i < j from hij))]).det_ne_zero_iff.mpr fun i ↦ if hi :
        i = Fin.last m then (by simpa [L, Matrix.diag, hi, σ] using hck) else (by
        simp [L, Matrix.diag, hi])
      refine ⟨⟦Matrix.GeneralLinearGroup.mkOfDetNeZero L hLd * ⟨(1 : Matrix _ _ F).submatrix
        (Equiv.refl _) σ, (1 : Matrix _ _ F).submatrix σ (Equiv.refl _), (by rw
        [Matrix.submatrix_mul_equiv, Matrix.mul_one, Matrix.submatrix_one_equiv]), (by rw
        [Matrix.submatrix_mul_equiv, Matrix.mul_one, Matrix.submatrix_one_equiv])⟩⟧, Subtype.ext
        (funext fun j ↦ by
          change (L * (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) F).submatrix (Equiv.refl _) σ)
            (Fin.last m) j = c j
          rw [mMulAp, sEqS (σ j) fun r hr ↦ by
            rw [Matrix.submatrix_apply, Equiv.refl_apply, mOneNe hr, mul_zero]]
          simp [L, σ, Matrix.one_apply])⟩⟩
theorem mSub_mul {R} [CommRing R] {m} {g h : GL (Fin (m + 1)) R} (hh : h ∈ mSub R (m + 1)) (hgh : g
  * h = 1) : (Matrix.of fun i j : Fin m ↦ g.val i.castSucc j.castSucc) * (Matrix.of fun i j : Fin m
  ↦ h.val i.castSucc j.castSucc) = 1 := mExt fun i j ↦ by
    have hm : (g * h).val i.castSucc j.castSucc = (1 : Matrix _ _ R) i.castSucc j.castSucc := cAg
      (fun u : GL (Fin (m + 1)) R ↦ u.val i.castSucc j.castSucc) hgh
    rw [uVMul, mMulAp, Fin.sum_univ_castSucc, hh (Fin.last m) j.castSucc rfl, mOneNe
      (Fin.castSucc_ne_last j).symm, mul_zero, add_zero] at hm
    simpa [Matrix.mul_apply, Matrix.one_apply, Fin.castSucc_inj] using hm
/-- Top-left `GL_m(R)` block of `p ∈ mirabolicSubgroup R (m + 1)`. -/
def mTL {R} [CommRing R] {m} (p : mSub R (m + 1)) : GL (Fin m) R := ⟨Matrix.of fun i j ↦ p.1.val
  i.castSucc j.castSucc, Matrix.of fun i j ↦ (p.1⁻¹).val i.castSucc j.castSucc, mSub_mul ((mSub R (m
  + 1)).inv_mem p.2) (mul_inv_cancel p.1), mSub_mul p.2 (inv_mul_cancel p.1)⟩
theorem eGL_uU {R} [CommRing R] {n k} (hkn : k ≤ n) {u : GL (Fin k) R} (hu : u ∈ uUGL R k) : eGL hkn
  u ∈ uUGL R n := ⟨fun i ↦ if hi : i.1 < k then (by simp [eGL, eMat, hi, hu.1 ⟨i.1, hi⟩]) else
  (by simp [eGL, eMat, hi]), fun i j hij ↦ if hi : i.1 < k then if hj : j.1 < k then (by simp [eGL,
  eMat, hi, hj, hu.2 ⟨i.1, hi⟩ ⟨j.1, hj⟩ (Fin.lt_def.mpr hij)]) else (by simp [eGL, eMat, hi, hj])
  else (by simp [eGL, eMat, hi, ne_of_gt hij])⟩
/-- Coset tower step equivalence. -/
def mirabolicStepEquiv (F : Type*) [Field F] (m : ℕ) : mRC F m × uMC F m ≃ uMC F (m + 1) :=
  Equiv.ofBijective (fun pair ↦
  Quotient.liftOn pair.2 (fun η ↦ ⟦⟨eGL (Nat.le_succ m) (η.1 * qOut pair.1), eGL_mS
  (Nat.lt_succ_self m) _⟩⟧) fun η₁ η₂ hη ↦ Quotient.sound <| qRmpr <| show eGL _ _ * (eGL _ _)⁻¹ ∈
  uUGL F (m + 1) from (by
          rw [← map_inv, ← map_mul, show η₂.1 * qOut pair.1 * (η₁.1 * qOut pair.1)⁻¹ = η₂.1 * η₁.1⁻¹
            by group]
          exact eGL_uU (Nat.le_succ m) (Subgroup.mem_comap.mp (qRmp hη))))
    ⟨fun ⟨c₁, q₁⟩ ⟨c₂, q₂⟩ ↦ Quotient.inductionOn₂ q₁ q₂ fun η₁ η₂ heq ↦ by
      have hp : eGL (Nat.le_succ m) ((η₂.1 * qOut c₂) * (η₁.1 * qOut c₁)⁻¹) ∈ uUGL F (m + 1) := by
        rw [map_mul, map_inv]
        exact Subgroup.mem_comap.mp (qRmp (Quotient.exact heq))
      have hNm : (η₂.1 * qOut c₂) * (η₁.1 * qOut c₁)⁻¹ ∈ uUGL F m :=
        ⟨fun i ↦ (by
          simpa [eGL, eMat, i.2] using hp.1 i.castSucc),
         fun i j hij ↦ (by
          simpa [eGL, eMat, i.2, j.2] using
            hp.2 i.castSucc j.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hij))⟩
      obtain rfl : c₁ = c₂ := (Quotient.out_eq c₁).symm.trans <| ((Quotient.sound <| qRmpr <| (by
        group : η₂.1⁻¹ * ((η₂.1 * qOut c₂) * (η₁.1 * qOut c₁)⁻¹) * η₁.1 = qOut c₂ * (qOut c₁)⁻¹) ▸
        (mSub F m).mul_mem ((mSub F m).mul_mem ((mSub F m).inv_mem η₂.2) (fun _ _ hi ↦ uU_le hNm
        (Fin.le_iff_val_le_val.mpr (by omega)))) η₁.2).trans (Quotient.out_eq c₂))
      exact Prod.ext rfl (Quotient.sound <| qRmpr <| show η₂.1 * η₁.1⁻¹ ∈ uUGL F m from (by group :
        (η₂.1 * qOut c₁) * (η₁.1 * qOut c₁)⁻¹ = η₂.1 * η₁.1⁻¹) ▸ hNm),
     fun q ↦ Quotient.inductionOn q fun p ↦ ⟨(⟦mTL p⟧, ⟦⟨mTL p * (qOut (⟦mTL p⟧ : mRC F m))⁻¹,
       qRmp (Quotient.exact (Quotient.out_eq _))⟩⟧),
       Quotient.sound <| qRmpr <| show p.1 * (eGL (Nat.le_succ m) (mTL p * (qOut _)⁻¹ * qOut _))⁻¹ ∈
       uUGL F (m + 1) from by
            rw [inv_mul_cancel_right, show p.1 * (eGL (Nat.le_succ m) (mTL p))⁻¹ = cSh F (m + 1) m
              (fun i ↦ p.1.val i.castSucc (Fin.last m)) by
              conv_lhs => rw [show p.1 = cSh F (m + 1) m (fun i ↦ p.1.val i.castSucc (Fin.last m)) *
                eGL (Nat.le_succ m) (mTL p) from gl_ext fun i j ↦ by
                  rw [uVMul, cS_m]
                  refine Fin.lastCases (by
                    rw [dite_f (by simp), add_zero, p.2 (Fin.last m) j rfl]
                    simp [eGL, eMat, Matrix.one_apply]) (fun i₀ ↦ ?_) i
                  rw [dite_t ⟨i₀.2, Nat.lt_succ_self m⟩]
                  exact Fin.lastCases (by simp [eGL, eMat, i₀.2, Fin.last]) (fun j₀ ↦ by
                    simp [eGL, eMat, i₀.2, j₀.2, mTL, Fin.ext_iff, Nat.ne_of_gt j₀.2]) j]
              group]
            exact cS_u _⟩⟩
/-- Compact Pontryagin-dual quotient carrier data on `QFA F A`. -/
structure AdelicFourierQuotient (F A : Type*) [Field F] [CommRing A] [Algebra F A] where
  /-- Measurable space structure on `QFA F A`. -/
  measSpace : _root_.MeasurableSpace (QFA F A)
  /-- Haar measure on `QFA F A`. -/
  haar : @MeasureTheory.Measure (QFA F A) measSpace
  /-- Global additive character `A → Circle`. -/
  addChar : AddChar A Circle
local notation "AFQ" => AdelicFourierQuotient
/-- Nontriviality on `A` and triviality on `algebraMap F A` of a global character. -/
def IsGlobalChar (F : Type*) [Field F] {A : Type*} [CommRing A] [Algebra F A] (ψ : AddChar A Circle)
  : Prop := (∀ c : F, ψ (algebraMap F A c) = 1) ∧ ∃ x : A, ψ x ≠ 1
/-- Invariance and normalization axioms for an `AdelicFourierQuotient`. -/
def IsFourierQuotient {F A : Type*} [Field F] [CommRing A] [Algebra F A] (Q : AdelicFourierQuotient
  F A) : Prop := @MeasureTheory.IsProbabilityMeasure (QFA F A) Q.measSpace Q.haar ∧ (∀ q₀ : QFA F A,
  @MeasureTheory.Measure.map _ _ Q.measSpace Q.measSpace (· + q₀) Q.haar = Q.haar) ∧ (∀ a : Fˣ,
  @MeasureTheory.Measure.map _ _ Q.measSpace Q.measSpace (fun q ↦ (a : F) • q) Q.haar = Q.haar) ∧
  IsGlobalChar F Q.addChar
/-- Additive character `ψ_Q` induced on `QFA F A`. -/
def quotientAddChar {F A : Type*} [Field F] [CommRing A] [Algebra F A]
    (Q : AdelicFourierQuotient F A) : AddChar (QFA F A) Circle :=
  @dite _ (∀ c : F, Q.addChar (algebraMap F A c) = 1) (Classical.dec _)
    (fun h ↦ ⟨qLft Q.addChar fun _ _ hxy ↦ (ex_alg (F := F) (A := A) (Quotient.sound hxy)).elim
      fun c hc ↦ by rw [hc, cAddM, h c, one_mul], cZero Q.addChar,
      fun q₁ q₂ ↦ Quotient.inductionOn₂ q₁ q₂ (cAddM Q.addChar)⟩) fun _ ↦ 1
local notation "qCh" => quotientAddChar
/-- Matrix-vector action on `Fin m → M` over a semiring `R`. -/
def mAV {R M} [Semiring R] [AddCommMonoid M] [Module R M] {m} (A : Matrix (Fin m) (Fin m) R) (q :
  Fin m → M) : Fin m → M := fun i ↦ ∑ j : Fin m, A i j • q j
theorem mAV_one {R M} [Semiring R] [AddCommMonoid M] [Module R M] {m} (q : Fin m → M) :
    mAV (1 : Matrix (Fin m) (Fin m) R) q = q := funext fun i ↦ by simp [mAV, Matrix.one_apply]
theorem mAV_mul {R M} [Semiring R] [AddCommMonoid M] [Module R M] {m} (A B : Matrix (Fin m) (Fin m)
  R) (q : Fin m → M) : mAV (A * B) q = mAV A (mAV B q) := funext fun i ↦ by
    simp only [mAV, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, mul_smul]
    exact Finset.sum_comm
/-- Left `GL_n(F)`-automorphic invariance `φ(ι(γ) g) = φ(g)`. -/
def IsAutomorphicInvariant (F A : Type*) [Field F] [CommRing A] [Algebra F A] (n : ℕ) (φ : GL (Fin
  n) A → ℂ) : Prop := ∀ γ : GL (Fin n) F, ∀ g : GL (Fin n) A, φ (mGL (algM F A) γ * g) = φ g
private theorem eGL_cSh {R} [CommRing R] {n k m} (hmk : m < k) (hkn : k ≤ n) (x : Fin m → R) :
    eGL hkn (cSh R k m x) = cSh R n m x := gl_ext fun i j ↦
  if hik : i.1 < k then if hjk : j.1 < k then if hij : i = j then
    (hij ▸ by simp [eGL, eMat, hik, cSv, show ¬(i.1 < m ∧ i.1 = m) by omega])
  else (by simp [eGL, eMat, hik, hjk, cSv, Matrix.one_apply, hij, Fin.ext_iff, Fin.val_ne_of_ne
    hij])
  else (by simp [eGL, eMat, hik, hjk, cSv, Matrix.one_apply, show i ≠ j from fun h ↦ hjk (h ▸ hik),
    show ¬(i.1 < m ∧ j.1 = m) from fun hc ↦ hjk (hc.2 ▸ hmk)])
  else (by simp [eGL, eMat, hik, cSv, Matrix.one_apply, show ¬(i.1 < m ∧ j.1 = m) from fun hc ↦ hik
    (lt_trans hc.1 hmk)])
private def cEqP {F} [Field F] {m} : 0 < m → mRC F m ≃ {ξ : Fin
  m → F // ξ ≠ 0} := Nat.casesOn m (fun hm ↦ absurd hm (Nat.lt_irrefl 0)) fun m₀ _ ↦
  mirabolicRowEquiv F m₀
private theorem cEqPMk {F} [Field F] {m} : ∀ (hm : 0 < m) (γ : GL (Fin m) F), (cEqP hm ⟦γ⟧).1 = fun
  j ↦ γ.val ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩ j := Nat.casesOn m (fun hm _ ↦ absurd hm
  (Nat.lt_irrefl 0)) fun k _ g ↦ funext fun j ↦ cAg (fun r : Fin (k + 1) ↦ g.val r j) (Fin.ext rfl)
local macro:max "glM" F:term:max A:term:max : term => `(mGL (algM $F $A))
local macro:max "qSh" q:term:max : term => `(cSh _ _ _ (lQV $q))
local macro:max "qPS" X:term:max : term => `(pSh _ _ _ _ (fun p ↦ qL ($X p)))
local macro:max "cC" Q:term:max x:term:max : term => `(conj (qCh $Q $x : ℂ))
local macro:max "ιE" hmn:term:max γ:term:max : term => `(glM _ _ (eGL $hmn $γ))
local macro:max "pMS" Q:term:max ι:term:max : term =>
  `(@MeasurableSpace.pi $ι (fun _ ↦ _) (fun _ ↦ ($Q).measSpace))
local macro:max "pH" Q:term:max ι:term:max : term =>
  `(@Measure.pi $ι (fun _ ↦ _) _ (fun _ ↦ ($Q).measSpace) (fun _ ↦ ($Q).haar))
local macro:max "fH" Q:term:max m:term:max : term => `(pH $Q (Fin $m))
section CoreTheory
variable {F A : Type*} [Field F] [CommRing A] [Algebra F A]
private theorem qCh_toQ {Q : AFQ F A} (h : IsGlobalChar F Q.addChar) (x : A) : quotientAddChar Q
    (toQ F A x) = Q.addChar x :=
  cAg (fun χ : AddChar (QFA F A) Circle ↦ χ (toQ F A x)) (@dite_t _ _ (Classical.dec _) h.1 _ _)
/-- Valid adelic Fourier quotient with almost-everywhere measurable right translations. -/
def MTr (Q : AdelicFourierQuotient F A) : Prop := IsFourierQuotient Q ∧ ∀ q₀ : QFA F A,
  @AEMeasurable _ _ Q.measSpace Q.measSpace (· + q₀) Q.haar
/-- Valid adelic Fourier quotient with measurable addition, scaling, and character. -/
def MMod (Q : AdelicFourierQuotient F A) : Prop := @Measurable ((QFA F A) × (QFA F A)) (QFA F A)
  (@Prod.instMeasurableSpace _ _ Q.measSpace Q.measSpace) Q.measSpace (fun p ↦ p.1 + p.2) ∧ (∀ c :
  F, @Measurable _ _ Q.measSpace Q.measSpace (fun q ↦ c • q)) ∧ @StronglyMeasurable (QFA F A) ℂ _
  Q.measSpace (fun q ↦ (quotientAddChar Q q : ℂ)) ∧ IsFourierQuotient Q
theorem MMod.measTr {Q : AFQ F A} (hQ : MMod Q) : MTr Q :=
  let mQ : MeasurableSpace (QFA F A) := Q.measSpace
  have hp : @Measurable ((QFA F A) × (QFA F A)) (QFA F A) (@Prod.instMeasurableSpace _ _ mQ mQ) mQ
    (fun p ↦ p.1 + p.2) := hQ.1
  ⟨hQ.2.2.2, fun q₀ ↦ (hp.comp (measurable_id.prodMk (measurable_const (a := q₀)))).aemeasurable⟩
private theorem iAdR {X} [AddGroup X] [MeasurableSpace X] (μ : Measure X)
    (hmap : ∀ y : X, Measure.map (· + y) μ = μ) (haem : ∀ y : X, AEMeasurable (· + y) μ)
    (x₀ : X) (f : X → ℂ) : ∫ x, f (x + x₀) ∂μ = ∫ x, f x ∂μ :=
  @dite _ (AEStronglyMeasurable f μ) (Classical.dec _)
    (fun hfm ↦ (hmap x₀ ▸ integral_map (haem x₀) (hmap x₀ ▸ hfm)).symm) fun hfm ↦
    (integral_non_aestronglyMeasurable (f := fun x ↦ f (x + x₀)) fun hc ↦ hfm <| by
      simpa [Function.comp_def, add_assoc] using (show AEStronglyMeasurable (fun x ↦ f (x + x₀))
        (Measure.map (· + -x₀) μ) from (hmap (-x₀)).symm ▸ hc).comp_aemeasurable (haem (-x₀))).trans
      (integral_non_aestronglyMeasurable hfm).symm
theorem integral_quotientAddChar_eq_zero (Q : AFQ F A) (hQ : MTr Q) : ∫ q, (quotientAddChar Q q : ℂ)
  ∂Q.haar = 0 := hQ.1.2.2.2.2.elim fun x₀ hx₀ ↦ by
    have hs := @iAdR (QFA F A) _ Q.measSpace Q.haar hQ.1.2.1 hQ.2 (toQ F A x₀) fun q ↦ (qCh Q q : ℂ)
    rw [show (fun q ↦ (qCh Q (q + toQ F A x₀) : ℂ)) = fun q ↦ (qCh Q q : ℂ) * (Q.addChar x₀ : ℂ)
      from funext fun q ↦ by rw [cAddM, Circle.coe_mul, qCh_toQ hQ.1.2.2.2],
      integral_mul_const] at hs
    exact (mul_eq_zero.mp (by rw [mul_sub, mul_one, hs, sub_self] : (∫ q, (qCh Q q : ℂ) ∂Q.haar) *
      ((Q.addChar x₀ : ℂ) - 1) = 0)).resolve_right fun hc ↦ hx₀ (Subtype.ext (sub_eq_zero.mp hc))
private theorem iPiR (Q : AFQ F A) (hQ : MTr Q) {ι : Type*} [Fintype ι]
    (q₀ : ι → QFA F A) (f : (ι → QFA F A) → ℂ) :
    ∫ q, f (q + q₀) ∂(pH Q ι) = ∫ q, f q ∂(pH Q ι) :=
  let instMQ : MeasurableSpace (QFA F A) := Q.measSpace
  have : @IsProbabilityMeasure _ instMQ Q.haar := hQ.1.1
  show (∫ q, f (q + q₀) ∂(Measure.pi fun _ : ι ↦ Q.haar)) = ∫ q, f q ∂(Measure.pi fun _ : ι ↦
    Q.haar) from iAdR _ (fun v ↦ (Measure.pi_map_pi (hμ := fun i ↦ (hQ.1.2.1 (v i)).symm ▸
    inferInstance) (fun i ↦ hQ.2 (v i))).trans (cAg _ (funext fun i ↦ hQ.1.2.1 (v i)))) (fun v ↦
    AEMeasurable.of_eval fun i ↦ (hQ.2 (v i)).comp_quasiMeasurePreserving
    (Measure.quasiMeasurePreserving_eval (fun _ : ι ↦ Q.haar) i)) q₀ f
private theorem iEv (Q : AFQ F A) (hPr : @IsProbabilityMeasure (QFA F A) Q.measSpace Q.haar) {m} (i
  : Fin m) (g : (QFA F A) → ℂ) : ∫ q, g (q i) ∂(fH Q m) = ∫ x, g x ∂Q.haar := Nat.casesOn m (fun i ↦
  absurd i.2 (Nat.not_lt_zero _)) (fun m₀ i ↦ by
    let mQ : MeasurableSpace (QFA F A) := Q.measSpace
    have : @IsProbabilityMeasure _ mQ Q.haar := hPr
    have hc := (measurePreserving_piFinSuccAbove (fun _ : Fin (m₀ + 1) ↦ Q.haar) i).integral_comp'
      (f := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m₀ + 1) ↦ QFA F A) i) (fun p ↦ g p.1)
    change (∫ q, g (q i) ∂(fH Q (m₀ + 1))) = _ at hc
    rw [hc, integral_fun_fst]
    simp) i
private theorem mMAV {X} [AddCommMonoid X] [Module F X] [MeasurableSpace X]
    (hadd : Measurable fun p : X × X ↦ p.1 + p.2) (hsmul : ∀ c : F, Measurable fun x : X ↦ c • x)
    {m} (M : Matrix (Fin m) (Fin m) F) : Measurable (mAV M : (Fin m → X) → (Fin m → X)) :=
  have : MeasurableAdd₂ X := ⟨hadd⟩
  measurable_pi_iff.mpr fun i ↦ Finset.measurable_sum Finset.univ fun j _ ↦ (hsmul (M i j)).comp
    (measurable_pi_apply j)
theorem iMAV (Q : AFQ F A) (hQ : MMod Q) {m} (γ : GL (Fin m) F) (f : (Fin m → QFA F A) → ℂ) : ∫ q, f
  (mAV γ.val q) ∂(fH Q m) = ∫ q, f q ∂(fH Q m) := by
  let X := QFA F A
  let instMX : MeasurableSpace X := Q.measSpace
  have : @IsProbabilityMeasure _ instMX Q.haar := hQ.2.2.2.1
  have hdet (M : Matrix (Fin m) (Fin m) F) (hM : M.det ≠ 0) : MeasurePreserving (mAV M) (Measure.pi
      fun _ : Fin m ↦ Q.haar) (Measure.pi fun _ : Fin m ↦ Q.haar) :=
      Matrix.diagonal_transvection_induction_of_det_ne_zero (fun B ↦ MeasurePreserving (mAV B)
      (Measure.pi fun _ : Fin m ↦ Q.haar) (Measure.pi fun _ : Fin m ↦ Q.haar)) M hM (fun D hD ↦ by
        rw [Matrix.det_diagonal, Finset.prod_ne_zero_iff] at hD
        let u (i : Fin m) : Fˣ := Units.mk0 (D i) (hD i (Finset.mem_univ i))
        exact ⟨mMAV hQ.1 hQ.2.1 (Matrix.diagonal D), (show (mAV (Matrix.diagonal D) : (Fin m → X) →
          (Fin m → X)) = fun q i ↦ (u i : F) • q i from funext fun q ↦ funext fun i ↦ by
          simp [mAV, Matrix.diagonal_apply, u]) ▸ (Measure.pi_map_pi (hμ := fun i ↦ (hQ.2.2.2.2.2.1
          (u i)).symm ▸ inferInstance) (fun i ↦ (hQ.2.1 (u i : F)).aemeasurable)).trans (cAg _
          (funext fun i ↦ hQ.2.2.2.2.2.1 (u i)))⟩)
      (Nat.casesOn m (fun t ↦ absurd t.i.2 (Nat.not_lt_zero _)) fun m₀ t ↦ (Fin.exists_succAbove_eq
        t.hij.symm).elim fun j' hj' ↦ by
            let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m₀ + 1) ↦ X) t.i
            have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (m₀ + 1) ↦ Q.haar) t.i
            let S (p : X × (Fin m₀ → X)) : X × (Fin m₀ → X) := (p.1 + t.c • p.2 j', p.2)
            have hSm : Measurable S := (hQ.1.comp (measurable_fst.prodMk ((hQ.2.1 t.c).comp
              ((measurable_pi_apply j').comp measurable_snd)))).prodMk measurable_snd
            exact (show (mAV t.toMatrix : (Fin (m₀ + 1) → X) → (Fin (m₀ + 1) → X)) = (e.symm ∘ S) ∘
              e from funext fun q ↦ e.injective <| by
              rw [Function.comp_apply, Function.comp_apply, e.apply_symm_apply]
              have htv (k) : mAV t.toMatrix q k = q k + ∑ s, (Matrix.single t.i t.j t.c) k s • q s
                := by rw [mAV, Matrix.TransvectionStruct.toMatrix_mk, Matrix.transvection]
                      simp only [Matrix.add_apply, add_smul, Finset.sum_add_distrib]
                      exact cAg (· + _) (congrFun (mAV_one (R := F) q) k)
              exact Prod.ext (show mAV t.toMatrix q t.i = q t.i + t.c • q (t.i.succAbove j') by
                rw [htv t.i, sEqS t.j fun s hsj ↦ by
                  simp [Matrix.single, hsj.symm], Matrix.single_apply_same, hj']) (funext fun r ↦
                show mAV t.toMatrix q (t.i.succAbove r) = q (t.i.succAbove r) by
                rw [htv, sEqZ fun s _ ↦ by
                  simp [Matrix.single, (Fin.succAbove_ne t.i r).symm], add_zero])).symm ▸
              (((hmp.symm e).comp ⟨hSm, (Measure.prod_eq fun U V hU hV ↦ (by
                rw [Measure.map_apply hSm (hU.prod hV), Measure.prod_apply_symm (hSm (hU.prod hV)),
                  ← Measure.prod_prod, Measure.prod_apply_symm (hU.prod hV)]
                refine cAg _ (funext fun y ↦ ?_)
                have hm_add : Measurable (· + t.c • y j') := hQ.1.comp (measurable_id.prodMk
                  measurable_const)
                change Q.haar ((· + t.c • y j') ⁻¹' ((fun x ↦ (x, y)) ⁻¹' (U ×ˢ V))) = _
                rw [← Measure.map_apply hm_add (measurable_prodMk_right (hU.prod hV)),
                  hQ.2.2.2.2.1])).symm⟩).comp hmp))
      (fun M₁ M₂ _ _ hP₁ hP₂ ↦ (funext (mAV_mul M₁ M₂) : (mAV (M₁ * M₂) : (Fin m → X) → (Fin m → X))
        = mAV M₁ ∘ mAV M₂) ▸ hP₁.comp hP₂)
  exact (hdet γ.val (Matrix.GeneralLinearGroup.det_ne_zero γ)).integral_comp' (f := ⟨⟨mAV γ.val, mAV
    (γ⁻¹).val, fun q ↦ (by rw [← mAV_mul, Units.inv_mul, mAV_one]), fun q ↦ (by rw [← mAV_mul,
    Units.mul_inv, mAV_one])⟩, mMAV hQ.1 hQ.2.1 γ.val, mMAV hQ.1 hQ.2.1 (γ⁻¹).val⟩) f
/-- Stage-`r` partial Whittaker integral `W^{(r)}_Q(φ)`. -/
def mirabolicPartialWhittaker (Q : AdelicFourierQuotient F A) (n : ℕ) : ℕ → (GL (Fin n) A → ℂ) → GL
  (Fin n) A → ℂ
  | 0, φ, g => φ g
  | r + 1, φ, g => if hr : r + 1 < n then ∫ q : Fin (n - (r + 1)) → QFA F A,
      mirabolicPartialWhittaker Q n r φ (cSh A n (n - (r + 1)) (lQV q) * g) * conj (qCh Q (q ⟨n - (r
      + 1) - 1, by omega⟩) : ℂ) ∂(fH Q (n - (r + 1))) else mirabolicPartialWhittaker Q n r φ g
local notation "pW" => mirabolicPartialWhittaker
/-- Global mirabolic Whittaker function `𝒲_Q(φ)`. -/
def mirabolicWhittakerFun (Q : AdelicFourierQuotient F A) (n : ℕ) (φ : GL (Fin n) A → ℂ) (g : GL
  (Fin n) A) : ℂ := pW Q n (n - 1) φ g
local notation "mWF" => mirabolicWhittakerFun
theorem mirabolicWhittakerFun_le_one {n : ℕ} (hn : n ≤ 1) (Q : AdelicFourierQuotient F A) (φ : GL
  (Fin n) A → ℂ) (g : GL (Fin n) A) : mirabolicWhittakerFun Q n φ g = φ g := by
  rw [mirabolicWhittakerFun, Nat.sub_eq_zero_of_le hn, mirabolicPartialWhittaker]
theorem pW_succ_lt (Q : AFQ F A) {n r} (hr : r + 1 < n) (φ : GL (Fin n) A → ℂ) (g : GL (Fin
  n) A) : pW Q n (r + 1) φ g = ∫ q : Fin (n - (r + 1)) → QFA F A, pW Q n r φ (qSh q * g) * cC Q (q
  ⟨n - (r + 1) - 1, by omega⟩) ∂(fH Q (n - (r + 1))) := by rw [mirabolicPartialWhittaker, dite_t hr]
private theorem l_mAV {n m} (hmn : m ≤ n) (γ : GL (Fin m) F) (q : Fin m → QFA F A) : ∃ c : Fin m →
  F, cSh A n m (lQV (mAV γ.val q)) * glM F A (eGL hmn γ) = glM F A (eGL hmn γ) * glM F A (cSh F n m
  c) * cSh A n m (lQV q) := by
  let x := lQV (mAV γ.val q)
  let G := glM F A γ
  have hcm : cSh A n m x * glM F A (eGL hmn γ) = glM F A (eGL hmn γ) * cSh A n m (mAV (glM F A
    γ⁻¹).val x) := by
    refine gl_ext fun i j ↦ ?_
    rw [uVMul, uVMul, show (glM F A (eGL hmn γ)).val = eMat n m G.val from mExt fun i j ↦ by
      simp [G, eGL, eMat, apply_dite (algebraMap F A), apply_ite (algebraMap F A)], cS_m, m_cS]
    refine cAg (eMat n m G.val i j + ·) ?_
    by_cases hjm : j.1 = m
    · simp only [hjm, ↓reduceIte]
      have hm_lt : m < n := hjm ▸ j.2
      by_cases him : i.1 < m
      · rw [dite_t ⟨him, hm_lt⟩, show eMat n m G.val ⟨m, hm_lt⟩ j = 1 by
          rw [show (⟨m, hm_lt⟩ : Fin n) = j from Fin.ext hjm.symm]
          simp [eMat, hjm], mul_one]
        simp_rw [show ∀ r : Fin m, (if hr : r.1 < n then eMat n m G.val i ⟨r.1, hr⟩ * mAV (glM F A
          γ⁻¹).val x r else 0) = G.val ⟨i.1, him⟩ r • mAV (glM F A γ⁻¹).val x r from fun r ↦ by
          rw [dite_t (lt_of_lt_of_le r.2 hmn), smul_eq_mul]
          simp [eMat, him, r.2]]
        have hv := congrFun (mAV_mul G.val (glM F A γ⁻¹).val x) ⟨i.1, him⟩
        rwa [← uVMul, ← map_mul, mul_inv_cancel, map_one, Units.val_one, mAV_one] at hv
      · rw [dite_f fun hc : i.1 < m ∧ m < n ↦ him hc.1]
        exact (sEqZ fun r _ ↦ by
          have hr : r.1 < n := lt_of_lt_of_le r.2 hmn
          simp [dite_t hr, eMat, him, show i ≠ ⟨r.1, hr⟩ from fun heq ↦ him (heq ▸ r.2)]).symm
    · simp only [hjm, ↓reduceIte]
      exact if hc : i.1 < m ∧ m < n then by
        simp [dite_t hc, eMat, show (⟨m, hc.2⟩ : Fin n) ≠ j from fun heq ↦ hjm (congrArg Fin.val
        heq).symm]
      else dite_f hc
  choose c hc using fun i : Fin m ↦ ex_alg (by
    rw [tQL, show toQ F A (mAV (glM F A γ⁻¹).val x i) = ∑ j : Fin m, (γ⁻¹).val i j • mAV γ.val q j
      from (map_sum (toQ F A) _ _).trans (sCongr rfl fun j _ ↦ by
        change toQ F A (algM F A _ * qL _) = _
        rw [← Algebra.smul_def, map_smul, tQL])]
    have hm := congrFun (mAV_mul (γ⁻¹).val γ.val q) i
    rwa [← uVMul, inv_mul_cancel, Units.val_one, mAV_one] at hm :
      toQ F A (qL (q i)) = toQ F A (mAV (glM F A γ⁻¹).val x i))
  exact ⟨c, by rw [hcm, funext hc, show (fun i ↦ algM F A (c i) + qL (q i)) = (algM F A ∘ c) + lQV q
    from rfl, cSh_add, ← map_cSh, mul_assoc]⟩
theorem pW_mSub (Q : AFQ F A) (hQ : MMod Q) {n} {φ : GL (Fin n) A → ℂ} (hφ : IsAutomorphicInvariant
    F A n
  φ) : ∀ (r : ℕ) (δ : mSub F (n - r)) (g : GL (Fin n) A), pW Q n r φ (mGL (algM F A) (eGL (subLe n
  r) δ.1) * g) = pW Q n r φ g
  | 0, δ, g => by simpa [mirabolicPartialWhittaker, eGL_id] using hφ δ.1 g
  | r + 1, δ, g => by
    simp only [mirabolicPartialWhittaker]
    split_ifs with hr
    · have hml : (⟨n - (r + 1) - 1, by omega⟩ : Fin (n - (r + 1))).1 + 1 = n - (r + 1) := show (n -
        (r + 1) - 1) + 1 = _ by omega
      refine (iMAV Q hQ δ.1 _).symm.trans (cAg _ (funext fun q ↦ ?_))
      rw [show mAV δ.1.val q ⟨n - (r + 1) - 1, by omega⟩ = q ⟨n - (r + 1) - 1, by omega⟩ by
        rw [mAV, sEqS ⟨n - (r + 1) - 1, by omega⟩ (fun j hj ↦ by
        rw [δ.2 _ j hml, mOneNe hj.symm, zero_smul]), δ.2 _ _ hml, mOneEq, one_smul]]
      exact cAg (· * _) ((l_mAV (subLe n (r + 1)) δ.1 q).elim fun c hc ↦ by
        rw [← mul_assoc, hc, show ιE (subLe n (r + 1)) δ.1 * glM F A (cSh F n (n - (r + 1)) c) * qSh
          q * g = ιE (subLe n r) (eGL (by omega) δ.1 * cSh F (n - r) (n - (r + 1)) c) * (qSh q * g)
          by simp only [map_mul, eGL_trans (by omega) (Nat.sub_le n r) δ.1, eGL_cSh (by omega)
          (Nat.sub_le n r) c, mul_assoc]]
        exact pW_mSub Q hQ hφ r ⟨_, (mSub F (n - r)).mul_mem (eGL_mS (by omega) δ.1) (cSh_mS
          (by omega) c)⟩ _)
    · rw [show eGL (subLe n (r + 1)) δ.1 = 1 from gl_ext fun i j ↦ by
        simp [eGL, eMat, show ¬i.1 < n - (r + 1) by omega, Matrix.one_apply], map_one, one_mul]
private theorem pW_alg (Q : AFQ F A) (hQ : MMod Q) {n r} (hr : r + 1 ≤ n) {φ : GL (Fin n) A → ℂ} (hφ
  : IsAutomorphicInvariant F A n φ) (c : Fin (n - (r + 1)) → F) (g : GL (Fin n) A) : pW Q n r φ (cSh
  A n (n - (r + 1)) (algM F A ∘ c) * g) = pW Q n r φ g := by
  have hlt : n - (r + 1) < n - r := Nat.sub_lt_sub_left (Nat.lt_of_succ_le hr) (Nat.lt_succ_self r)
  rw [← map_cSh, ← eGL_cSh hlt (subLe n r) c]
  exact pW_mSub Q hQ hφ r ⟨cSh F (n - r) (n - (r + 1)) c, cSh_mS hlt c⟩ g
private def sTF {R} [AddCommMonoid R] {n} (s : ℕ) (M : Matrix (Fin n) (Fin n) R) : R := ∑ i : Fin n,
  if h : s ≤ i.1 ∧ i.1 + 1 < n then M i ⟨i.1 + 1, h.2⟩ else 0
private def UFr {R} [CommRing R] {n} (s : ℕ) (u : GL (Fin n) R) : Prop := u ∈ uUGL R n ∧ ∀ i j : Fin
  n, j.1 < s → u.val i j = (1 : Matrix (Fin n) (Fin n) R) i j
private theorem sTF_p {n m} (hm0 : 0 < m) (hmn : m < n) (M : Matrix (Fin n) (Fin n) A) : sTF (m - 1)
  M = M ⟨m - 1, lt_trans (Nat.sub_lt hm0 Nat.one_pos) hmn⟩ ⟨m, hmn⟩ + sTF m M := by
  have hm1 : m - 1 < n := lt_trans (Nat.sub_lt hm0 Nat.one_pos) hmn
  rw [sTF, ← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨m - 1, hm1⟩ : Fin n)), dite_t (⟨le_rfl, by
    omega⟩ : m - 1 ≤ m - 1 ∧ (m - 1) + 1 < n), show (⟨(m - 1) + 1, by omega⟩ : Fin n) = ⟨m, hmn⟩
    from Fin.ext (Nat.sub_add_cancel hm0)]
  refine cAg (M _ _ + ·) (Eq.trans ?_ (Finset.add_sum_erase Finset.univ (fun i : Fin n ↦ if h : m ≤
    i.1 ∧ i.1 + 1 < n then M i ⟨i.1 + 1, h.2⟩ else 0) (Finset.mem_univ (⟨m - 1, hm1⟩ : Fin n))))
  rw [dite_f (show ¬(m ≤ m - 1 ∧ (m - 1) + 1 < n) by omega), zero_add]
  exact sCongr rfl fun i hi ↦
    have hne : i.1 ≠ m - 1 := fun hv ↦ (Finset.mem_erase.mp hi).1 (Fin.ext hv)
    if hm : m ≤ i.1 ∧ i.1 + 1 < n then (by rw [dite_t ⟨by omega, hm.2⟩, dite_t hm])
    else (by rw [dite_f (by omega), dite_f hm])
private theorem pW_uFr (Q : AFQ F A) (hQ : MMod Q) {n} (hn : 1 ≤ n) {φ : GL (Fin n) A → ℂ} (hφ :
  IsAutomorphicInvariant F A n φ) : ∀ (r : ℕ), r < n → ∀ {u : GL (Fin n) A}, UFr (n - r) u → ∀ (g :
      GL
  (Fin n) A), pW Q n r φ (u * g) = (Q.addChar (sTF (n - 1 - r) u.val) : ℂ) * pW Q n r φ g
  | 0, _, u, hu, g => by
    rw [show sTF (n - 1 - 0) u.val = 0 from sEqZ fun i _ ↦ dite_f (by omega), show u = 1 from gl_ext
      fun i j ↦ hu.2 i j j.2, one_mul, cZero, Circle.coe_one, one_mul]
  | r + 1, hr, u, hu, g => by
    let m := n - (r + 1)
    let il : Fin m := ⟨m - 1, by omega⟩
    have hmn : m < n := by omega
    let y : Fin m → A := fun i ↦ u.val ⟨i.1, lt_trans i.2 hmn⟩ ⟨m, hmn⟩
    let q₀ : Fin m → QFA F A := fun i ↦ toQ F A (y i)
    let G (q : Fin m → QFA F A) : ℂ := pW Q n r φ (cSh A n m (lQV q) * g) * conj (qCh Q (q il) : ℂ)
    rw [pW_succ_lt Q hr, pW_succ_lt Q hr, show n - 1 - (r + 1) = m - 1 by omega]
    refine (cAg (fun f : _ → ℂ ↦ ∫ q, f q ∂(fH Q m)) (funext fun q ↦ ?_)).trans ((integral_const_mul
      _ (fun q ↦ G (q + q₀))).trans (cAg (_ * ·) (iPiR Q hQ.measTr q₀ G)))
    choose c hc using fun i : Fin m ↦ ex_alg (by rw [map_add, tQL, tQL, Pi.add_apply] : toQ F A (qL
      (q i) + y i) = toQ F A (qL ((q + q₀) i)))
    let x := (algM F A ∘ c) + lQV q
    have hp := pW_alg Q hQ (le_of_lt hr) hφ (-c) (cSh A n m x * (u * g))
    rw [← mul_assoc, ← cSh_add, show (algM F A ∘ (-c)) + x = lQV q from funext fun i ↦ by simp [x]]
      at hp
    let M : GL (Fin n) A := cSh A n m x * u
    let w : GL (Fin n) A := M * cSh A n m (-(x + y))
    have hw_up : w ∈ uUGL A n := (uUGL A n).mul_mem ((uUGL A n).mul_mem (cS_u x) hu.1) (cS_u (-(x +
      y)))
    have hMc (i j : Fin n) (hj : j.1 < m) : M.val i j = (1 : Matrix _ _ A) i j := by
      change ((cSh A n m x).val * u.val) i j = _
      rw [cS_m, hu.2 i j hj]
      exact if hc' : i.1 < m ∧ m < n then by
        rw [dite_t hc', hu.1.2 ⟨m, hc'.2⟩ j (Fin.lt_def.mpr hj), mul_zero, add_zero]
      else by rw [dite_f hc', add_zero]
    have hwc (i j : Fin n) (hj : j.1 < m + 1) : w.val i j = (1 : Matrix _ _ A) i j := if hjm : j.1 <
      m then by change (M.val * (cSh A n m (-(x + y))).val) i j = _
                simp [m_cS, Nat.ne_of_lt hjm, hMc i j hjm]
      else (Fin.ext (show j.1 = m by omega) : j = ⟨m, hmn⟩) ▸ if hi : i.1 < m then by
          change (M.val * (cSh A n m (-(x + y))).val) i ⟨m, hmn⟩ = _
          rw [m_cS, mOneNe fun h ↦ Nat.ne_of_lt hi (cAg Fin.val h), ite_t rfl, show M.val i ⟨m, hmn⟩
            = (x + y) ⟨i.1, hi⟩ by
              change ((cSh A n m x).val * u.val) i ⟨m, hmn⟩ = _
              rw [cS_m, dite_t ⟨hi, hmn⟩, hu.1.1 ⟨m, hmn⟩, mul_one, Pi.add_apply, add_comm],
            sEqS ⟨i.1, hi⟩ (fun r hr_ne ↦ by
              have hrn : r.1 < n := lt_trans r.2 hmn
              rw [dite_t hrn, hMc i ⟨r.1, hrn⟩ r.2, mOneNe (show i ≠ ⟨r.1, hrn⟩ from fun heq ↦ hr_ne
                (Fin.ext (cAg Fin.val heq).symm)), zero_mul]),
            dite_t (lt_trans hi hmn), hMc i i hi, mOneEq, one_mul, Pi.neg_apply,
            add_neg_cancel]
        else uU_le hw_up (Fin.le_iff_val_le_val.mpr (not_lt.mp hi))
    rw [hp, ← mul_assoc, show cSh A n m x * u = w * cSh A n m (x + y) by
        rw [show w = M * cSh A n m (-(x + y)) from rfl, mul_assoc, ← cSh_add, neg_add_cancel,
          colUnipotentShear_zero, mul_one],
      show x + y = lQV (q + q₀) from funext fun i ↦ (add_assoc _ _ _).trans (hc i).symm, mul_assoc]
    have hih := pW_uFr Q hQ hn hφ r (by omega) ((show m + 1 = n - r by omega) ▸ (⟨hw_up, hwc⟩ : UFr
      (m + 1) w)) (cSh A n m (lQV (q + q₀)) * g)
    rw [show n - 1 - r = m by
      omega, show sTF m w.val = sTF m u.val from sCongr rfl fun i _ ↦ if h : m ≤ i.1 ∧ i.1 + 1 < n
      then by rw [dite_t h, dite_t h]
              refine (show (M.val * (cSh A n m (-(x + y))).val) i ⟨i.1 + 1, h.2⟩ = M.val i ⟨i.1 + 1,
                h.2⟩ by rw [m_cS, ite_f (show i.1 + 1 ≠ m by omega), add_zero]).trans ?_
              change ((cSh A n m x).val * u.val) i ⟨i.1 + 1, h.2⟩ = _
              rw [cS_m, dite_f (fun hc' ↦ not_lt_of_ge h.1 hc'.1), add_zero]
      else by simp [h]] at hih
    dsimp only [G]
    change pW Q n r φ (w * (cSh A n m (lQV (q + q₀)) * g)) * conj (qCh Q (q il) : ℂ) = _
    rw [hih, show conj (qCh Q (q il) : ℂ) = (Q.addChar (y il) : ℂ) * conj (qCh Q ((q + q₀) il) : ℂ)
      by
      rw [Pi.add_apply, cAddM, qCh_toQ hQ.2.2.2.2.2.2, Circle.coe_mul, map_mul, mul_left_comm,
        Complex.mul_conj, Circle.normSq_coe, Complex.ofReal_one, mul_one],
      sTF_p (by omega) hmn u.val, cAddM, Circle.coe_mul,
      mul_mul_mul_comm, mul_comm (Q.addChar (sTF m u.val) : ℂ)]
theorem mirabolicWhittakerFun_unipotent_mul (Q : AFQ F A) {n} (hQ : 2 ≤ n → MMod Q) {φ : GL (Fin n)
  A → ℂ} (hφ : IsAutomorphicInvariant F A n φ) (u : uUGL A n) (g : GL (Fin n) A) : mWF Q n φ (u.1 *
      g) =
  (whittakerUnipotentChar n Q.addChar u : ℂ) * mWF Q n φ g := if h2 : 2 ≤ n then (by
    have hc := pW_uFr Q (hQ h2) (by omega) hφ (n - 1) (by omega) (⟨u.2, fun i j hj ↦ uU_le u.2
      (Fin.le_iff_val_le_val.mpr (by omega))⟩ : UFr (n - (n - 1)) u.1) g
    rwa [Nat.sub_self, show sTF 0 u.1.val = sTr u.1.val from sCongr rfl fun i _ ↦ if h : i.1 + 1 < n
      then (by
        rw [dite_t ⟨Nat.zero_le _, h⟩, show Finset.univ.filter (fun j : Fin n ↦ j.1 = i.1 + 1) =
          {⟨i.1 + 1, h⟩} from Finset.ext fun j ↦ by simp [Fin.ext_iff], Finset.sum_singleton])
      else (dite_f fun hc' ↦ h hc'.2).trans (sEqZ fun j hj ↦ absurd ((Finset.mem_filter.mp hj).2 ▸
        j.2) h).symm] at hc)
  else (by rw [show u = 1 from Subtype.ext <| gl_ext fun i j ↦ (Fin.ext (by omega) : i = j) ▸ (u.2.1
    i).trans (mOneEq i).symm, Subgroup.coe_one, one_mul, map_one, Circle.coe_one, one_mul])
theorem mWF_rel (Q : AFQ F A) {n} (hQ : 2 ≤ n → MMod Q) {φ : GL (Fin n) A → ℂ} (hφ :
  IsAutomorphicInvariant F A n φ) (g : GL (Fin n) A) {γ₁ γ₂ : GL (Fin n) F} (huF : γ₂ * γ₁⁻¹ ∈ uUGL
  F n) : mWF Q n φ (mGL (algM F A) γ₁ * g) = mWF Q n φ (mGL (algM F A) γ₂ * g) := if h2 : 2 ≤ n then
  by
    let uA : uUGL A n := ⟨glM F A (γ₂ * γ₁⁻¹), ⟨fun i ↦ show algM F A _ = 1 by
      rw [huF.1 i, map_one], fun i j hij ↦ show algM F A _ = 0 by rw [huF.2 i j hij, map_zero]⟩⟩
    rw [show glM F A γ₂ * g = uA.1 * (glM F A γ₁ * g) by
        rw [show uA.1 = glM F A (γ₂ * γ₁⁻¹) from rfl, ← mul_assoc, ← map_mul, inv_mul_cancel_right],
      mirabolicWhittakerFun_unipotent_mul Q hQ hφ uA,
      show whittakerUnipotentChar n Q.addChar uA = 1 from show Q.addChar (sTr (glM F A (γ₂ *
        γ₁⁻¹)).val) = 1 by
          rw [show sTr (glM F A (γ₂ * γ₁⁻¹)).val = algM F A (sTr (γ₂ * γ₁⁻¹).val) from (map_sum
            (algM F A) _ _).symm ▸ sCongr rfl fun _ _ ↦ (map_sum (algM F A) _ _).symm, (hQ
            h2).2.2.2.2.2.2.1],
      Circle.coe_one, one_mul]
  else by
    have h1 : γ₂ * γ₁⁻¹ = 1 := gl_ext fun i j ↦ (Fin.ext (by omega) : i = j) ▸ (huF.1 i).trans
      (mOneEq i).symm
    rw [eq_of_mul_inv_eq_one h1]
/-- Descent of `𝒲_Q(φ)` to `N_n(F) \ P_n(F)`. -/
def whittakerCosetTerm (Q : AFQ F A) {n} (hQ : 2 ≤ n → MMod Q) {φ : GL (Fin n) A → ℂ} (hφ :
  IsAutomorphicInvariant F A n φ) (g : GL (Fin n) A) :
  Quotient (QuotientGroup.rightRel (mirabolicUnipotentSubgroup F n)) → ℂ :=
  qLft (fun η : mSub F n ↦ mWF Q n φ (mGL (algM F A) η.1 *
  g)) fun _ _ hrel ↦ mWF_rel Q hQ hφ g (Subgroup.mem_comap.mp (qRmp hrel))
/-- Standard `(r, n - r)` parabolic constant term. -/
def pCT (Q : AFQ F A) (n r : ℕ) (φ : GL (Fin n) A → ℂ) (g : GL (Fin n) A) : ℂ := ∫ X : (Fin r × Fin
  (n - r)) → QFA F A, φ (pSh A n r n (fun p ↦ qL (X p)) * g) ∂(pH Q (Fin r × Fin (n - r)))
theorem pCT_def (Q : AFQ F A) (n r : ℕ) (φ : GL (Fin n) A → ℂ) (g : GL (Fin n) A) : pCT Q n r φ g =
  ∫ X, φ (pSh A n r n (fun p ↦ qL (X p)) * g) ∂(pH Q (Fin r × Fin (n - r))) := rfl
/-- Iterated mirabolic column-slice integral against 1D column weights `ω`. -/
def cSl (Q : AFQ F A) (n : ℕ) (ω : ℕ → QFA F A → ℂ) : ℕ → (GL (Fin n) A → ℂ) → GL (Fin n) A → ℂ
  | 0, φ, g => φ g
  | r + 1, φ, g => if hr : r + 1 < n then ∫ q : Fin (n - (r + 1)) → QFA F A, cSl Q n ω r φ (cSh A n
      (n - (r + 1)) (lQV q) * g) * ω (n - (r + 1)) (q ⟨n - (r + 1) - 1, by omega⟩) ∂(fH Q (n - (r +
      1))) else cSl Q n ω r φ g
/-- Product integrability of unipotent translates of mirabolic column slices on `(F \ A)^ι`. -/
def SlInt (Q : AFQ F A) (n : ℕ) (φ : GL (Fin n) A → ℂ) : Prop := ∀ (r : ℕ), r < n → ∀ (g : GL (Fin
  n) A) (ω : ℕ → QFA F A → ℂ), (∀ k, @StronglyMeasurable _ ℂ _ Q.measSpace (ω k)) → (∀ k x, ‖ω k x‖
  ≤ 1) → ∀ {ι : Type} [Fintype ι] {m k} (v : (ι → QFA F A) → Fin k → QFA F A) (X : (ι → QFA F A) →
  (Fin m × Fin (k - m)) → QFA F A) (ψ : (ι → QFA F A) → ℂ), (∀ i, @Measurable _ _ (pMS Q ι)
  Q.measSpace fun z ↦ v z i) → (∀ p, @Measurable _ _ (pMS Q ι) Q.measSpace fun z ↦ X z p) →
  @StronglyMeasurable _ ℂ _ (pMS Q ι) ψ → (∀ z, ‖ψ z‖ ≤ 1) → @Integrable _ _ _ _ (pMS Q ι) (fun z ↦
  cSl Q n ω r φ (cSh A n k (lQV (v z)) * (pSh A n m k (fun p ↦ qL (X z p)) * g)) * ψ z) (pH Q ι)
/-- Mirabolic cuspidality relative to `Q`. -/
def IsMirabolicCuspidal (Q : AdelicFourierQuotient F A) (n : ℕ) (φ : GL (Fin n) A → ℂ) : Prop :=
  IsAutomorphicInvariant F A n φ ∧ (∀ r : ℕ, 0 < r → r < n → ∀ g : GL (Fin n) A, pCT Q n r φ g = 0)
  ∧ (2 ≤ n → MMod Q ∧ SlInt Q n φ) ∧ ∀ (r : ℕ), r + 1 < n → ∀ (g : GL (Fin n) A) (ω : ℕ → QFA F A →
  ℂ), (∀ k, @StronglyMeasurable _ ℂ _ Q.measSpace (ω k)) → (∀ k x, ‖ω k x‖ ≤ 1) → HasSum (fun ξ :
  Fin (n - (r + 1)) → F ↦ ∫ q : Fin (n - (r + 1)) → QFA F A, cSl Q n ω r φ (cSh A n (n - (r + 1))
  (lQV q) * g) * conj (qCh Q (∑ i, ξ i • q i) : ℂ) ∂(fH Q (n - (r + 1)))) (cSl Q n ω r φ g)
local notation "MCusp" => IsMirabolicCuspidal
theorem IsMirabolicCuspidal.mMod {Q : AdelicFourierQuotient F A} {n} {φ : GL (Fin n) A → ℂ} (hφ :
  IsMirabolicCuspidal Q n φ) (h2 : 2 ≤ n) : MMod Q := (hφ.2.2.1 h2).1
private theorem iPSp {X ι₁ ι₂ ι} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
  [Fintype ι₁] [Fintype ι₂] [Fintype ι] (e : ι₁ ⊕ ι₂ ≃ ι) {Φ : (ι → X) → ℂ} (hint : Integrable Φ
  (mPi fun _ : ι ↦ μ)) : (∫ z, Φ z ∂(mPi fun _ : ι ↦ μ) = ∫ a, ∫ b, Φ (fun k ↦ Sum.elim a b (e.symm
  k)) ∂(mPi fun _ : ι₂ ↦ μ) ∂(mPi fun _ : ι₁ ↦ μ)) ∧ ∀ᵐ a ∂(mPi fun _ : ι₁ ↦ μ), Integrable (fun b ↦
  Φ (fun k ↦ Sum.elim a b (e.symm k))) (mPi fun _ : ι₂ ↦ μ) := by
  let E : ((ι₁ → X) × (ι₂ → X)) ≃ᵐ (ι → X) := (MeasurableEquiv.sumPiEquivProdPi (fun _ : ι₁ ⊕ ι₂ ↦
    X)).symm.trans (MeasurableEquiv.piCongrLeft (fun _ : ι ↦ X) e)
  have hmp : MeasurePreserving E ((mPi fun _ : ι₁ ↦ μ).prod (mPi fun _ : ι₂ ↦ μ)) (mPi fun _ : ι ↦
    μ) := (measurePreserving_piCongrLeft (fun _ : ι ↦ μ) e).comp
    (measurePreserving_sumPiEquivProdPi_symm (fun _ : ι₁ ⊕ ι₂ ↦ μ))
  have heq (a : ι₁ → X) (b : ι₂ → X) : E (a, b) = fun k ↦ Sum.elim a b (e.symm k) := funext fun k ↦
    (e.surjective k).elim fun s hs ↦ hs ▸ by
      simp only [E, MeasurableEquiv.trans_apply, MeasurableEquiv.coe_piCongrLeft,
        Equiv.piCongrLeft_apply_apply, MeasurableEquiv.coe_sumPiEquivProdPi_symm,
        e.symm_apply_apply]
      exact match s with | Sum.inl _ => rfl | Sum.inr _ => rfl
  have hiE : Integrable (fun p ↦ Φ (E p)) ((mPi fun _ : ι₁ ↦ μ).prod (mPi fun _ : ι₂ ↦ μ)) :=
    hmp.integrable_comp_of_integrable hint
  exact ⟨(hmp.integral_comp' Φ).symm.trans ((integral_prod _ hiE).trans (cAg _ (funext fun a ↦ cAg _
    (funext fun b ↦ cAg Φ (heq a b))))), hiE.prod_right_ae.mono fun a ha ↦ by
    simpa only [heq a] using ha⟩
private theorem pW_eq_cSl (Q : AFQ F A) (n : ℕ) (φ : GL (Fin n) A → ℂ) (r : ℕ) : pW Q n r φ = cSl Q
  n (fun _ x ↦ conj (qCh Q x : ℂ)) r φ := Nat.rec rfl (fun r ih ↦ funext fun g ↦ by
  simp only [mirabolicPartialWhittaker, cSl, ← ih]) r
private def spEqv {m k'} (hmk' : m < k') : Fin (k' - m) ⊕ ((Fin m × Fin (k' - m)) ⊕ Fin m) ≃ (Fin m
  × Fin (k' - m)) ⊕ Fin k' := ⟨Sum.elim (fun b ↦ Sum.inr ⟨m + b.1, Nat.add_lt_of_lt_sub' b.2⟩)
  (Sum.elim Sum.inl fun i ↦ Sum.inr ⟨i.1, lt_trans i.2 hmk'⟩), Sum.elim (Sum.inr ∘ Sum.inl) fun r ↦
  if hr : r.1 < m then Sum.inr (Sum.inr ⟨r.1, hr⟩) else Sum.inl ⟨r.1 - m, by omega⟩, Sum.rec (fun b
  ↦ by simp [show ¬(m + b.1 < m) by omega]) (Sum.rec (fun _ ↦ rfl) fun i ↦ by simp [i.2]), Sum.rec
  (fun _ ↦ rfl) fun r ↦ if hr : r.1 < m then (by simp [hr]) else (by
  simpa [hr] using cAg (Sum.inr (α := Fin m × Fin (k' - m))) (Fin.ext (Nat.add_sub_of_le (not_lt.mp
  hr))))⟩
private def caEqv {m k'} (hmk' : m < k') : (Fin m × Fin (k' - m)) ⊕ Fin m ≃ Fin m × Fin ((k' + 1) -
  m) := ⟨Sum.elim (fun p ↦ (p.1, ⟨p.2.1, lt_trans p.2.2 (Nat.sub_lt_sub_right (le_of_lt hmk')
  (Nat.lt_succ_self k'))⟩)) fun i ↦ (i, ⟨k' - m, by omega⟩), fun p ↦ if hp : p.2.1 < k' - m then
  Sum.inl (p.1, ⟨p.2.1, hp⟩) else Sum.inr p.1, Sum.rec (fun p ↦ by simp [p.2.2]) fun _ ↦ by
  simp, fun p ↦ if hp : p.2.1 < k' - m then (by simp [hp]) else by
      simp only [Sum.elim_inr, hp, ↓reduceDIte]
      have hp2 : p.2.1 < (k' + 1) - m := p.2.2
      exact Prod.ext rfl (Fin.ext (show k' - m = p.2.1 by omega))⟩
theorem mirabolicStage_zero_mode_eq_zero (Q : AFQ F A) {n r} (hr : r + 1 < n) {φ : GL (Fin
  n) A → ℂ} (hφ : MCusp Q n φ) (g : GL (Fin n) A) : ∫ q : Fin (n - (r + 1)) → QFA F A, pW Q n r φ
  (cSh A n (n - (r + 1)) (lQV q) * g) ∂(fH Q (n - (r + 1))) = 0 := by
  rcases hφ.2.2.1 (by omega) with ⟨hQ, hint⟩
  let instMQ : MeasurableSpace (QFA F A) := Q.measSpace
  have : @IsProbabilityMeasure _ instMQ Q.haar := hQ.2.2.2.1
  have hωm (_ : ℕ) : @StronglyMeasurable _ ℂ _ Q.measSpace (fun x ↦ cC Q x) := cStar hQ.2.2.1
  have hωb (_ : ℕ) (x : QFA F A) : ‖cC Q x‖ ≤ 1 := by rw [RCLike.norm_conj, Circle.norm_coe]
  let m := n - (r + 1)
  have hpZ : ∀ (d k : ℕ), d + k = n → m < k → ∀ h : GL (Fin n) A, ∫ X : (Fin m × Fin (k - m)) → QFA
    F A, pW Q n d φ (qPS X * h) ∂(pH Q _) = 0 := fun d ↦ Nat.rec (fun k hk _ h ↦ (Nat.zero_add k ▸
    hk) ▸ hφ.2.1 m (by omega) (by omega) h) (fun d ih k' hk hmd h ↦ by
        have hk' : n - (d + 1) = k' := by omega
        have hpW : ∀ g, pW Q n (d + 1) φ g = ∫ q : Fin k' → QFA F A, pW Q n d φ (qSh q * g) * cC Q
          (q ⟨k' - 1, by omega⟩) ∂(fH Q k') := hk' ▸ fun g ↦ pW_succ_lt Q (by omega) φ g
        have hintF := (pW_eq_cSl Q n φ d).symm ▸ hint d (by omega) h _ hωm hωb (ι := (Fin m × Fin
          (k' - m)) ⊕ Fin k') (fun Z r ↦ Z (Sum.inr r)) (fun Z p ↦ Z (Sum.inl p)) (fun Z ↦ cC Q (Z
          (Sum.inr ⟨k' - 1, by omega⟩))) (fun r ↦ measurable_pi_apply (Sum.inr r)) (fun p ↦
          measurable_pi_apply (Sum.inl p)) (cStar (hQ.2.2.1.comp_measurable (measurable_pi_apply
          (Sum.inr (⟨k' - 1, by omega⟩ : Fin k'))))) (fun _ ↦ hωb 0 _)
        rcases iPSp Q.haar (spEqv hmd) hintF with ⟨hsp2, hae⟩
        refine (cAg (fun f : _ → ℂ ↦ ∫ X, f X ∂_) (funext fun X ↦ hpW _)).trans (((iPSp Q.haar
          (Equiv.refl _) hintF).1.symm.trans hsp2).trans (integral_eq_zero_of_ae (hae.mono fun qb
          hqb ↦ ?_)))
        let byv (r : Fin k') : A := if hr : m ≤ r.1 then qL (qb ⟨r.1 - m, by omega⟩) else 0
        let bs : GL (Fin n) A := cSh A n k' byv
        let gX (X' : (Fin m × Fin (k' - m)) → QFA F A) : ℂ := ∫ qt : Fin m → QFA F A, pW Q n d φ
          (pSh A n m (k' + 1) (fun p ↦ qL ((Sum.elim X' qt ∘ (caEqv hmd).symm) p)) * (bs * h)) ∂(fH
          Q m)
        refine (iPSp Q.haar (Equiv.refl _) hqb).1.trans ((cAg (fun f : _ → ℂ ↦ ∫ X', f X' ∂_)
          (funext fun X' : (Fin m × Fin (k' - m)) → QFA F A ↦ show _ = gX X' * cC Q (qb ⟨k' - 1 - m,
          by omega⟩) from ?_)).trans ((integral_mul_const (cC Q (qb ⟨k' - 1 - m, by omega⟩))
          gX).trans (mul_eq_zero_of_left ?_ (cC Q (qb ⟨k' - 1 - m, by omega⟩)))))
        · let Δ (i : Fin m) : A := ∑ s : Fin k', if hs : m ≤ s.1 then qL (X' (i, ⟨s.1 - m, by
            omega⟩)) * qL (qb ⟨s.1 - m, by omega⟩) else 0
          let q₀ (i : Fin m) : QFA F A := toQ F A (Δ i)
          refine (cAg (fun f : _ → ℂ ↦ ∫ qt, f qt ∂(fH Q m)) (funext fun qt ↦ ?_)).trans
            ((integral_mul_const _ _).trans (cAg (· * _) (iPiR Q hQ.measTr (-q₀) fun qt ↦ pW Q n d φ
            (pSh A n m (k' + 1) (fun p ↦ qL ((Sum.elim X' qt ∘ (caEqv hmd).symm) p)) * (bs * h)))))
          let Z := Sum.elim qb (Sum.elim X' qt) ∘ (spEqv hmd).symm
          change pW Q n d φ (cSh A n k' (fun r ↦ qL (Z (Sum.inr r))) * (pSh A n m k' (fun p ↦ qL (Z
            (Sum.inl p))) * h)) * cC Q (Z (Sum.inr ⟨k' - 1, by omega⟩)) = _
          rw [show Z (Sum.inr ⟨k' - 1, by omega⟩) = qb ⟨k' - 1 - m, by omega⟩ from cAg (Sum.elim qb
            (Sum.elim X' qt)) (dite_f (by omega : ¬(k' - 1 < m)))]
          congr 1
          choose c hc using fun i : Fin m ↦ ex_alg (by simp [map_add, tQL, q₀] : toQ F A (qL ((qt +
            -q₀) i) + Δ i) = toQ F A (qL (qt i)))
          let ce (r : Fin k') : F := if hr : r.1 < m then c ⟨r.1, hr⟩ else 0
          let qte (i : Fin m) : A := qL ((qt + -q₀) i)
          let Xe (p : Fin m × Fin ((k' + 1) - m)) : A := qL (Sum.elim X' (qt + -q₀) ((caEqv
            hmd).symm p))
          have hCP {k} (y : Fin k' → A) (Y : (Fin m × Fin (k - m)) → A) : cM n k' y * pM n m k Y = 0
            := cMZ (fun _ _ hr ↦ dite_f fun hc' ↦ hr hc'.2) (fun _ _ hr ↦ dite_f fun hc' ↦ absurd
            (hr ▸ hc'.1) (not_lt_of_ge (le_of_lt hmd)))
          have hm : cSh A n k' (fun r ↦ qL (Z (Sum.inr r))) * pSh A n m k' (fun p ↦ qL (Z (Sum.inl
            p))) = cSh A n k' (algM F A ∘ ce) * pSh A n m (k' + 1) Xe * bs := by
            refine Units.ext ?_
            change (1 + cM n k' _) * (1 + pM n m k' _) = (1 + cM n k' _) * (1 + pM n m (k' + 1) Xe)
              * (1 + cM n k' byv)
            rw [one_add_m (hCP _ _), one_add_m (hCP _ _), mul_add, mul_one, add_mul, one_mul,
              add_mul, cM_sq, zero_add]
            simp only [add_assoc]
            have cAp {s} (v : Fin s → A) (a b : Fin n) : cM n s v a b = if h : a.1 < s ∧ b.1 = s
              then v ⟨a.1, h.1⟩ else 0 := rfl
            have pAp {s} (V : (Fin m × Fin (s - m)) → A) (a b : Fin n) : pM n m s V a b = if h : a.1
              < m ∧ m ≤ b.1 ∧ b.1 < s then V (⟨a.1, h.1⟩, ⟨b.1 - m, by omega⟩) else 0 := rfl
            refine cAg (1 + ·) (mExt fun i j ↦ ?_)
            simp only [Matrix.add_apply]
            rw [cAp, pAp, cAp, pAp, cAp]
            by_cases hjk : j.1 = k'
            · by_cases him : i.1 < m
              · rw [dite_t ⟨lt_trans him hmd, hjk⟩, dite_f (fun hc' : _ ∧ _ ∧ j.1 < k' ↦ ne_of_lt
                  hc'.2.2 hjk), add_zero, dite_t ⟨lt_trans him hmd, hjk⟩, dite_t ⟨him, hjk ▸
                  le_of_lt hmd, hjk ▸ Nat.lt_succ_self k'⟩, dite_t ⟨lt_trans him hmd, hjk⟩, show
                  (algM F A ∘ ce) ⟨i.1, lt_trans him hmd⟩ = algM F A (c ⟨i.1, him⟩) from cAg (algM F
                  A) (dite_t him), show byv ⟨i.1, lt_trans him hmd⟩ = 0 from dite_f (not_le_of_gt
                  him), zero_add, show Xe (⟨i.1, him⟩, ⟨j.1 - m, by omega⟩) = qte ⟨i.1, him⟩ from
                  cAg (fun u ↦ qL (Sum.elim X' (qt + -q₀) u)) (dite_f (by
                  omega : ¬(j.1 - m < k' - m))), show qL (Z (Sum.inr ⟨i.1, lt_trans him hmd⟩)) =
                  algM F A (c ⟨i.1, him⟩) + (qte ⟨i.1, him⟩ + Δ ⟨i.1, him⟩) from (cAg (fun u ↦ qL
                  (Sum.elim qb (Sum.elim X' qt) u)) (dite_t him)).trans (hc ⟨i.1, him⟩)]
                refine cAg (_ + ·) (cAg (_ + ·) ?_)
                rw [mMulAp, sFL (by omega : k' ≤ n) _ fun r hr ↦ by
                  simp [cM, show ¬(r.1 < k' ∧ j.1 = k') from fun hc' ↦ hr hc'.1]]
                refine (sCongr rfl fun s _ ↦ ?_).symm
                simp only [pM, cM, Matrix.of_apply, Fin.val_castLE]
                rw [dite_t (⟨s.2, hjk⟩ : s.1 < k' ∧ j.1 = k'), show (⟨s.1, s.2⟩ : Fin k') = s from
                  Fin.ext rfl]
                by_cases hs : m ≤ s.1
                · rw [dite_t ⟨him, hs, Nat.lt_succ_of_lt s.2⟩, show byv s = qL (qb ⟨s.1 - m, by
                    omega⟩) from dite_t hs, dite_t hs]
                  exact cAg (· * _) (cAg (fun u ↦ qL (Sum.elim X' (qt + -q₀) u)) (dite_t
                    (Nat.sub_lt_sub_right hs s.2)))
                · rw [show byv s = 0 from dite_f hs, mul_zero, dite_f hs]
              · rw [dite_f (fun hc' : i.1 < m ∧ _ ↦ him hc'.1), add_zero, dite_f (fun hc' : i.1 < m
                  ∧ _ ↦ him hc'.1), zero_add, show (pM n m (k' + 1) Xe * cM n k' byv) i j = 0 from
                  mMulTr <| sEqZ fun r _ ↦ by simp [pM, him], add_zero]
                exact if hik : i.1 < k' then by
                  rw [dite_t ⟨hik, hjk⟩, dite_t ⟨hik, hjk⟩, dite_t ⟨hik, hjk⟩]
                  dsimp only [Function.comp_apply, ce, byv, Z, spEqv, Equiv.coe_fn_symm_mk,
                    Sum.elim_inr]
                  rw [dite_f him, dite_f him, dite_t (not_lt.mp him), map_zero, zero_add,
                    Sum.elim_inl]
                else by rw [dite_f (fun hc' : i.1 < k' ∧ _ ↦ hik hc'.1), dite_f (fun hc' : i.1 < k'
                  ∧ _ ↦ hik hc'.1), dite_f (fun hc' : i.1 < k' ∧ _ ↦ hik hc'.1), add_zero]
            · rw [dite_f (fun hc' : _ ∧ j.1 = k' ↦ hjk hc'.2), zero_add, dite_f (fun hc' : _ ∧ j.1 =
                k' ↦ hjk hc'.2), zero_add, dite_f (fun hc' : _ ∧ j.1 = k' ↦ hjk hc'.2), zero_add,
                show (pM n m (k' + 1) Xe * cM n k' byv) i j = 0 from mMulTr <| sEqZ fun r _ ↦ by
                simp [cM, hjk], add_zero]
              by_cases hc' : i.1 < m ∧ m ≤ j.1 ∧ j.1 < k'
              · rw [dite_t hc', dite_t ⟨hc'.1, hc'.2.1, Nat.lt_succ_of_lt hc'.2.2⟩]
                dsimp only [Z, Xe, spEqv, caEqv, Equiv.coe_fn_symm_mk, Function.comp_apply,
                  Sum.elim_inl]
                rw [dite_t (Nat.sub_lt_sub_right hc'.2.1 hc'.2.2), Sum.elim_inr, Sum.elim_inl,
                  Sum.elim_inl]
              · rw [dite_f hc', dite_f (by omega)]
          rw [← mul_assoc, hm, mul_assoc, mul_assoc]
          cases hk'
          exact pW_alg Q hQ (by omega) hφ.1 ce _
        · have hintH : Integrable (fun X : (Fin m × Fin ((k' + 1) - m)) → QFA F A ↦ pW Q n d φ (qPS
            X * (bs * h))) (pH Q _) := by
            simpa only [lQV_zero, colUnipotentShear_zero, one_mul, mul_one, ← pW_eq_cSl Q n φ d]
              using hint d (by omega) (bs * h) _ hωm hωb (ι := Fin m × Fin ((k' + 1) - m)) (fun _ ↦
              0) (fun X p ↦ X p) (fun _ ↦ 1) (fun _ ↦ measurable_const) measurable_pi_apply
              stronglyMeasurable_const (fun _ ↦ by simp)
          exact (iPSp Q.haar (caEqv hmd) hintH).1.symm.trans (ih (k' + 1) (by omega) (by omega) (bs
            * h))) d
  let e : (Fin m × Fin ((n - r) - m)) ≃ Fin m := ⟨Prod.fst, fun i ↦ (i, ⟨0, by omega⟩), fun ⟨_, j⟩ ↦
    Prod.ext rfl (Fin.ext (by omega)), fun _ ↦ rfl⟩
  let mC := MeasurableEquiv.piCongrLeft (fun _ : Fin m ↦ QFA F A) e
  exact ((measurePreserving_piCongrLeft (fun _ : Fin m ↦ Q.haar) e).integral_comp' (f := mC)
    _).symm.trans <| (cAg (fun f : _ → ℂ ↦ ∫ X, f X ∂_) (funext fun X ↦ cAg (fun x ↦ pW Q n r φ (x *
    g)) ((cAg (cSh A n m) (funext fun i ↦ show qL (mC X (e (i, ⟨0, by omega⟩))) = qL (X (i, ⟨0, by
    omega⟩)) by rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply])).trans (pS_cS
    (by omega : n - r = m + 1) (fun p ↦ qL (X p))).symm))).trans (hpZ r (n - r) (by omega) (by
    omega) g)
/-- Descent of `γ ↦ W^{(r+1)}_Q(φ)(map (eGL γ) * g)` to `P_m(F) \ GL_m(F)`. -/
def whittakerStageTerm (Q : AFQ F A) (hQ : MMod Q) {n} (r : ℕ) {φ : GL (Fin n) A → ℂ} (hφ :
  IsAutomorphicInvariant F A n φ) (g : GL (Fin n) A) : mRC F (n - (r + 1)) → ℂ :=
  qLft (fun γ : GL (Fin
  (n - (r + 1))) F ↦ pW Q n (r + 1) φ (mGL (algM F A) (eGL (subLe n (r + 1)) γ) * g)) fun γ₁ γ₂ hrel
  ↦ by let δ : mSub F (n - (r + 1)) := ⟨γ₂ * γ₁⁻¹, qRmp hrel⟩
       rw [show glM F A (eGL (subLe n (r + 1)) γ₂) * g = glM F A (eGL (subLe n (r + 1)) δ.1) * (glM
         F A (eGL (subLe n (r + 1)) γ₁) * g) by
         rw [← mul_assoc, ← map_mul, ← map_mul, show δ.1 * γ₁ = γ₂ from inv_mul_cancel_right _ _],
         pW_mSub Q hQ hφ (r + 1) δ]
theorem hasSum_mirabolicStageWhittaker_step (Q : AFQ F A) {n r} (hr : r + 1 < n) {φ : GL (Fin n) A →
  ℂ} (hφ : MCusp Q n φ) (g : GL (Fin n) A) : HasSum (whittakerStageTerm Q (hφ.mMod (by omega)) r
  hφ.1 g) (pW Q n r φ g) := by
  have hQ := hφ.mMod (by omega)
  have hm : 0 < n - (r + 1) := by omega
  refine ((cEqP hm).hasSum_iff.mpr ((Subtype.val_injective (p := fun ξ : Fin (n - (r + 1)) → F ↦ ξ ≠
    0)).hasSum_iff (fun ξ hξ ↦ by
      obtain rfl : ξ = 0 := Classical.not_not.mp fun hne ↦ hξ ⟨⟨ξ, hne⟩, rfl⟩
      simpa only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, AddChar.map_zero_eq_one,
        Circle.coe_one, map_one, mul_one] using mirabolicStage_zero_mode_eq_zero Q hr hφ g)
    |>.mpr ((pW_eq_cSl Q n φ r).symm ▸ hφ.2.2.2 r hr g (fun _ x ↦ conj (qCh Q x : ℂ)) (fun _ ↦ cStar
      hQ.2.2.1) (fun _ _ ↦ by rw [RCLike.norm_conj, Circle.norm_coe])))).congr_fun
    fun c ↦ Quotient.inductionOn c fun γ ↦ ?_
  dsimp only [Function.comp_apply, whittakerStageTerm, Quotient.lift_mk]
  rw [cEqPMk hm γ, pW_succ_lt Q hr, ← iMAV Q hQ γ]
  exact cAg _ (funext fun q ↦ cAg (· * _) ((l_mAV (subLe n (r + 1)) γ q).elim fun v hv ↦ by
      rw [← mul_assoc, hv]
      simp only [mul_assoc]
      rw [← eGL_trans (by omega) (subLe n r) γ, pW_mSub Q hQ hφ.1 r ⟨eGL (by omega) γ, eGL_mS
        (by omega) γ⟩, map_cSh, pW_alg Q hQ (le_of_lt hr) hφ.1 v]))
theorem exists_mirabolic_shift_whittaker_ne_zero (Q : AdelicFourierQuotient F A) {n : ℕ} (hn : 1
  ≤ n) {φ : GL (Fin n) A → ℂ} (hφ : IsMirabolicCuspidal Q n φ) {g₀ : GL (Fin n) A} (hg₀ : φ g₀ ≠ 0)
  : ∃ η ∈ mirabolicSubgroup F n, mirabolicWhittakerFun Q n φ (Matrix.GeneralLinearGroup.map
  (algebraMap F A) η * g₀) ≠ 0 := by
  by_contra h_all
  push Not at h_all
  have hst : ∀ k : ℕ, k < n → ∀ η ∈ mSub F n, pW Q n (n - 1 - k) φ (glM F A η * g₀) = 0 := fun k ↦
    Nat.rec (fun _ η hη ↦ h_all η hη) (fun k ih hk η hη ↦ by
      let r := n - 1 - (k + 1)
      have hs := hasSum_mirabolicStageWhittaker_step Q (r := r) (by omega) hφ (glM F A η * g₀)
      rw [show whittakerStageTerm Q (hφ.mMod (by omega)) r hφ.1 (glM F A η * g₀) = 0 from funext fun
        c ↦ Quotient.inductionOn c fun γ ↦ by
          let η' : GL (Fin n) F := eGL (subLe n (r + 1)) γ * η
          dsimp only [whittakerStageTerm, Quotient.lift_mk, Pi.zero_apply]
          rw [← mul_assoc, ← map_mul, show eGL (subLe n (r + 1)) γ * η = η' from rfl, show r + 1 = n
            - 1 - k by omega]
          exact ih (by omega) η' ((mSub F n).mul_mem (eGL_mS (by omega) γ) hη)] at hs
      exact (hasSum_zero.unique hs).symm) k
  exact hg₀ (by
    simpa [Nat.sub_self, map_one, one_mul, mirabolicPartialWhittaker] using
      hst (n - 1) (Nat.sub_lt hn Nat.one_pos) 1 (mSub F n).one_mem)
theorem exists_mirabolicWhittaker_ne_zero (Q : AdelicFourierQuotient F A) {n : ℕ} (hn : 1 ≤ n) {φ :
  GL (Fin n) A → ℂ} (hφ : IsMirabolicCuspidal Q n φ) (hne : ∃ g : GL (Fin n) A, φ g ≠ 0) : ∃ g₁ : GL
  (Fin n) A, mirabolicWhittakerFun Q n φ g₁ ≠ 0 := hne.elim fun _ hg₀ ↦
  (exists_mirabolic_shift_whittaker_ne_zero Q hn hφ hg₀).elim fun _ ⟨_, hη⟩ ↦ ⟨_, hη⟩
private theorem pW_zero (Q : AFQ F A) (n r : ℕ) : ∀ g : GL (Fin n) A, pW Q n r 0 g = 0 := Nat.rec
  (fun _ ↦ rfl) (fun r ih g ↦ if hr : r + 1 < n then (by
    rw [pW_succ_lt Q hr]
    simp [ih]) else
  (dite_f hr).trans (ih g)) r
theorem mirabolicWhittakerFun_eq_zero_iff_eq_zero (Q : AdelicFourierQuotient F A) {n : ℕ} (hn : 1 ≤
  n) {φ : GL (Fin n) A → ℂ} (hφ : IsMirabolicCuspidal Q n φ) : mirabolicWhittakerFun Q n φ = 0 ↔ φ =
  0 := ⟨fun hw ↦ Classical.byContradiction fun hne ↦ (exists_mirabolicWhittaker_ne_zero Q hn hφ
  (Function.ne_iff.mp hne)).elim fun g₁ hg₁ ↦ hg₁ (congrFun hw g₁), fun h0 ↦ h0.symm ▸ funext
  (pW_zero Q n (n - 1))⟩
private def sEmb (Q : AFQ F A) {n} (hQ : 2 ≤ n → MMod Q) {φ : GL (Fin n) A → ℂ} (hφ :
  IsAutomorphicInvariant F A n φ) {k} (hkn : k ≤ n) (g : GL (Fin n) A) : uMC F k → ℂ :=
  qLft (fun η : mSub F k ↦ mWF Q n
  φ (glM F A (eGL hkn η.1) * g)) fun _ _ hrel ↦ mWF_rel Q hQ hφ g (by
    rw [← map_inv, ← map_mul]
    exact eGL_uU hkn (Subgroup.mem_comap.mp (qRmp hrel)))
private theorem uMC_1 (q : uMC F 1) : q =
  ⟦1⟧ := Quotient.inductionOn q fun η ↦ cAg Quotient.mk'' <| Subtype.ext <| gl_ext fun i j ↦ by
    have hi : i = 0 := Fin.ext (by omega)
    have hj : j = 0 := Fin.ext (by omega)
    subst hi hj
    exact η.2 0 0 rfl
private theorem hsEmb (Q : AFQ F A) {n} {φ : GL (Fin n) A → ℂ} (hφ : MCusp Q n φ) :
    ∀ (k : ℕ), 1 ≤ k → ∀ (hkn : k ≤ n) (g : GL (Fin n) A), Summable (sEmb Q hφ.mMod hφ.1 hkn g) →
      HasSum (sEmb Q hφ.mMod hφ.1 hkn g) (pW Q n (n - k) φ g) := fun k ↦
  match k with
  | 0 => fun hk1 _ _ _ ↦ absurd hk1 (Nat.not_succ_le_zero 0)
  | 1 => fun _ hkn g _ ↦
    let instUq : Unique (uMC F 1) :=
      ⟨⟨⟦1⟧⟩, uMC_1⟩
    (show sEmb Q hφ.mMod hφ.1 hkn g ⟦1⟧ = pW Q n (n - 1) φ g by
      change mWF Q n φ _ = _
      rw [Subgroup.coe_one, map_one, map_one, one_mul, mirabolicWhittakerFun]) ▸ hasSum_unique _
  | k + 2 => fun _ hkn g hs ↦ by
    let m := k + 1
    let r := n - (m + 1)
    have hr : r + 1 < n := by omega
    have hsp := (mirabolicStepEquiv F m).summable_iff.mpr hs
    have hce (c : mRC F m) (q : uMC F m) : (sEmb Q hφ.mMod hφ.1 hkn g ∘
      mirabolicStepEquiv F m) (c, q) = sEmb Q hφ.mMod hφ.1 (by omega : m ≤ n) (ιE (by omega : m ≤ n)
      (qOut c) * g) q := Quotient.inductionOn q fun η ↦ show mWF Q n φ _ = mWF Q n φ _ by
        simp only [eGL_trans (Nat.le_succ m) hkn, map_mul, mul_assoc]
    have hst : HasSum (fun c : mRC F m ↦ pW Q n (n - m) φ (ιE
      (by omega : m ≤ n) (qOut c) * g)) (pW Q n r φ g) := (show ∀ m' : ℕ, n - (r + 1) = m' → ∀ hm_le
      : m' ≤ n, HasSum (fun c : Quotient (QuotientGroup.rightRel (mSub F m')) ↦ pW Q n (n - m') φ
      (ιE hm_le (qOut c) * g)) (pW Q n r φ g) from fun m' hm' _ ↦ by
          subst hm'
          refine (hasSum_mirabolicStageWhittaker_step Q hr hφ g).congr_fun fun c ↦ ?_
          rw [← cAg (whittakerStageTerm Q (hφ.mMod (by omega)) r hφ.1 g) (Quotient.out_eq c)]
          dsimp only [whittakerStageTerm, Quotient.lift_mk]
          rw [show n - (n - (r + 1)) = r + 1 by omega]) m (by omega) (by omega)
    exact (mirabolicStepEquiv F m).hasSum_iff.mp (((hsp.hasSum.prod_fiberwise fun c ↦ by
        have hsf := hsp.prod_factor c
        simp_rw [hce c] at hsf ⊢
        exact hsEmb Q hφ m (by omega) (by omega) _ hsf).unique hst) ▸ hsp.hasSum)
theorem hasSum_whittakerCosetTerm_iff_summable (Q : AFQ F A) {n} (hn : 1 ≤ n) {φ : GL (Fin
  n) A → ℂ} (hφ : MCusp Q n φ) (g : GL (Fin n) A) : HasSum (whittakerCosetTerm Q hφ.mMod hφ.1 g) (φ
  g) ↔ Summable (whittakerCosetTerm Q hφ.mMod hφ.1 g) := (show sEmb Q hφ.mMod hφ.1 (Nat.le_refl n) g
  = whittakerCosetTerm Q hφ.mMod hφ.1 g from funext fun q ↦ Quotient.inductionOn q fun _ ↦ by
      change mWF Q n φ _ = mWF Q n φ _
      rw [eGL_id]) ▸
    ⟨HasSum.summable, fun hs ↦ by
      simpa [Nat.sub_self, mirabolicPartialWhittaker] using hsEmb Q hφ n hn (Nat.le_refl n) g hs⟩
theorem mirabolicFourier_unfolding_tsum (Q : AFQ F A) {n} (hn : 1 ≤ n) {φ : GL (Fin n) A → ℂ} (hφ :
  MCusp Q n φ) (g : GL (Fin n) A) (hs : Summable (whittakerCosetTerm Q hφ.mMod hφ.1 g)) : φ g = ∑' q
  : uMC F n, whittakerCosetTerm Q hφ.mMod
  hφ.1 g q := ((hasSum_whittakerCosetTerm_iff_summable Q hn hφ g).mpr hs).tsum_eq.symm
theorem summable_whittakerCosetTerm_of_le_two (Q : AFQ F A) {n} (hn1 : 1 ≤ n) (hn2 : n ≤ 2)
  {φ : GL (Fin n) A → ℂ} (hφ : MCusp Q n φ) (g : GL (Fin n) A) : Summable (whittakerCosetTerm Q
  hφ.mMod hφ.1 g) := by
  rcases lt_or_eq_of_le hn2 with hlt | rfl
  · obtain rfl : n = 1 := Nat.le_antisymm (Nat.le_of_lt_succ hlt) hn1
    let instUq : Unique (uMC F 1) :=
      ⟨⟨⟦1⟧⟩, uMC_1⟩
    exact Summable.of_finite
  · let e2 : mRC F 1 ≃ uMC F 2 := ⟨fun c ↦ mirabolicStepEquiv F 1 (c, ⟦1⟧), fun q ↦
      ((mirabolicStepEquiv F 1).symm q).1, fun c ↦ cAg Prod.fst ((mirabolicStepEquiv F 1).left_inv
      (c, ⟦1⟧)), fun q ↦ uMC_1 ((mirabolicStepEquiv F 1).symm q).2 ▸ (mirabolicStepEquiv F
      1).right_inv q⟩
    refine e2.summable_iff.mp ((hasSum_mirabolicStageWhittaker_step Q (n := 2) (r := 0) (by omega)
      hφ g).summable.congr fun c ↦ ?_)
    conv_lhs => rw [← Quotient.out_eq c]
    change pW Q 2 1 φ (glM F A (eGL (Nat.le_succ 1) (qOut c)) * g) = pW Q 2 1 φ (glM F A (eGL
      (Nat.le_succ 1) ((1 : mSub F 1).1 * qOut c)) * g)
    rw [Subgroup.coe_one, one_mul]
theorem mirabolicFourier_unfolding_fintype (Q : AFQ F A) {n} [Fintype (uMC F n)] (hn : 1 ≤ n)
  {φ : GL (Fin n) A → ℂ}
  (hφ : MCusp Q n φ) (g : GL (Fin n) A) : φ g = ∑ q, whittakerCosetTerm Q hφ.mMod hφ.1 g q := by
  rw [mirabolicFourier_unfolding_tsum Q hn hφ g (hasSum_fintype _).summable, tsum_fintype]
end CoreTheory
local notation "mWF" => mirabolicWhittakerFun
/-- Two-place global algebra `F × F`. -/
structure TwoPlaceAdele (F : Type*) where
  /-- First-place coordinate in `F`. -/
  fst : F
  /-- Second-place coordinate in `F`. -/
  snd : F
local notation "TPA" => TwoPlaceAdele
theorem twoPlaceAdele_ext {F} {x y : TPA F} : x.fst = y.fst → x.snd = y.snd → x = y :=
  match x, y with | ⟨_, _⟩, ⟨_, _⟩ => fun h1 h2 ↦ congrArg₂ TwoPlaceAdele.mk h1 h2
/-- Componentwise commutative ring structure on `TwoPlaceAdele F`. -/
scoped instance instCommRingTwoPlaceAdele {F} [CommRing F] : CommRing (TPA F) := (Equiv.mk (fun x :
  TPA F ↦ (x.fst, x.snd)) (fun p ↦ ⟨p.1, p.2⟩) (fun _ ↦ rfl) (fun _ ↦ rfl)).commRing
/-- Diagonal `F`-algebra structure on `TwoPlaceAdele F`. -/
scoped instance instAlgebraTwoPlaceAdele {F} [CommRing F] : Algebra F (TPA F) :=
  RingHom.toAlgebra ⟨⟨⟨fun c ↦ ⟨c, c⟩, rfl⟩, fun _ _ ↦ rfl⟩, rfl, fun _ _ ↦ rfl⟩
/-- First-place projection `TwoPlaceAdele F →+* F`. -/
def tF1 {F} [CommRing F] : TPA F →+* F :=
  ⟨⟨⟨TwoPlaceAdele.fst, rfl⟩, fun _ _ ↦ rfl⟩, rfl, fun _ _ ↦ rfl⟩
/-- Second-place projection `TwoPlaceAdele F →+* F`. -/
def tF2 {F} [CommRing F] : TPA F →+* F :=
  ⟨⟨⟨TwoPlaceAdele.snd, rfl⟩, fun _ _ ↦ rfl⟩, rfl, fun _ _ ↦ rfl⟩
/-- Difference homomorphism `TwoPlaceAdele F →+ F` (`x ↦ x.snd - x.fst`). -/
def tFD {F} [CommRing F] : TPA F →+ F :=
  ⟨⟨fun x ↦ x.snd - x.fst, sub_zero 0⟩, fun x y ↦ (sub_add_sub_comm x.snd x.fst y.snd y.fst).symm⟩
/-- Canonical `F`-linear equivalence `(TwoPlaceAdele F ⧸ AlgebraRange F _) ≃ₗ[F] F`. -/
def twoPlaceEquiv (F : Type*) [Field F] : (TPA F ⧸ AlgebraRange F (TPA F)) ≃ₗ[F] F :=
  let d : TPA F →ₗ[F] F := ⟨⟨fun x ↦ x.snd - x.fst,
    fun x y ↦ (sub_add_sub_comm x.2 x.1 y.2 y.1).symm⟩, fun c x ↦ (mul_sub c x.2 x.1).symm⟩
  (Submodule.quotEquivOfEq (AlgebraRange F (TPA F)) (LinearMap.ker d) (Submodule.ext fun x ↦ ⟨fun
    ⟨c, hc⟩ ↦ hc ▸ sub_self c, fun h ↦ ⟨x.1, twoPlaceAdele_ext rfl (sub_eq_zero.mp h).symm⟩⟩)).trans
    (d.quotKerEquivOfSurjective fun y ↦ ⟨⟨0, y⟩, sub_zero y⟩)
local notation "tQE" => twoPlaceEquiv
/-- Relative quotient element `g₁⁻¹ * g₂ ∈ GL_n(F)` of `g ∈ GL_n(TwoPlaceAdele F)`. -/
def tpR {F} [CommRing F] {n} (g : GL (Fin n) (TPA F)) : GL (Fin n) F := (mGL tF1 g)⁻¹ * mGL tF2 g
theorem tpR_def {F} [CommRing F] {n} (g : GL (Fin n) (TPA F)) :
    tpR g = (mGL tF1 g)⁻¹ * mGL tF2 g := rfl
theorem tpR_mul {F} [Field F] {n} (γ : GL (Fin n) F) (g : GL (Fin n) (TPA F)) : tpR (glM F (TPA F) γ
  * g) = tpR g := by
  unfold tpR
  rw [map_mul, map_mul, show mGL tF1 (glM F (TPA F) γ) = γ from gl_ext fun _ _ ↦ rfl, show mGL tF2
    (glM F (TPA F) γ) = γ from gl_ext fun _ _ ↦ rfl]
  group
theorem isAutomorphicInvariant_comp_tpR {F : Type*} [Field F] {n : ℕ} (h : GL (Fin n) F → ℂ) :
    IsAutomorphicInvariant F (TPA F) n (fun g ↦ h (tpR g)) := fun γ g ↦ cAg h (tpR_mul γ g)
theorem tpR_cSh {F} [Field F] {n m} (q : Fin m → TPA F ⧸ AlgebraRange F _) (g : GL (Fin n) (TPA F))
  : tpR (cSh (TPA F) n m (lQV q) * g) = (mGL tF1 g)⁻¹ * cSh F n m (tQE F ∘ q) * mGL tF2 g := by
  rw [tpR, map_mul, map_mul, map_cSh, map_cSh, mul_inv_rev, mul_assoc, ← mul_assoc (cSh F n m _)⁻¹,
    show (cSh F n m (tF1 ∘ lQV q))⁻¹ = cSh F n m (-(tF1 ∘ lQV q)) from inv_eq_of_mul_eq_one_right
    (by rw [← cSh_add, add_neg_cancel, colUnipotentShear_zero]), ← cSh_add, show -(tF1 ∘ lQV q) +
    (tF2 ∘ lQV q) = tQE F ∘ q from funext fun i ↦ by
      have hq : (qL (q i)).snd - (qL (q i)).fst = tQE F (q i) := cAg (tQE F) (tQL (q i))
      change -(qL (q i)).fst + (qL (q i)).snd = tQE F (q i)
      linear_combination hq, ← mul_assoc]
local macro:max "Q2" p:term:max : term => `(QFA (ZMod $p) (TPA (ZMod $p)))
/-- Finite quotient structure on `TwoPlaceAdele (ZMod p) ⧸ AlgebraRange (ZMod p) _`. -/
scoped instance instFintypeTwoPlaceQuotient (p : ℕ) [Fact (Nat.Prime p)] : Fintype (Q2 p) :=
  Fintype.ofEquiv (ZMod p) (twoPlaceEquiv (ZMod p)).toEquiv.symm
private theorem cTPQ (p : ℕ) [Fact (Nat.Prime p)] : Fintype.card (Q2 p) = p := by
  rw [Fintype.card_congr (tQE (ZMod p)).toEquiv, ZMod.card]
private theorem mCnt {α : Type*} (c : ℝ≥0∞) (e : α ≃ α) :
    @Measure.map α α ⊤ ⊤ e (c • @Measure.count α ⊤) = c • @Measure.count α ⊤ :=
  let instMA : MeasurableSpace α := ⊤
  show @Measure.map α α instMA instMA e _ = _ from Measure.ext fun s hs ↦ by
    rw [Measure.map_apply (fun _ _ ↦ mSTop) hs, smul_apply, smul_apply,
      show e ⁻¹' s = e.symm '' s from Set.ext fun x ↦ by simp]
    exact cAg (c • ·) (@Measure.count_injective_image' α α ⊤ ⊤ e.symm e.symm.injective s hs mSTop)
private theorem tPr (p : ℕ) [Fact (Nat.Prime p)] :
    @IsProbabilityMeasure (Q2 p) ⊤ ((p : ℝ≥0∞)⁻¹ • @Measure.count (Q2 p) ⊤) :=
  let instMQ : MeasurableSpace (Q2 p) := ⊤
  show @IsProbabilityMeasure _ instMQ _ from ⟨by rw [smul_apply, (Finset.coe_univ).symm,
    @Measure.count_apply_finset' _ ⊤ Finset.univ mSTop, Finset.card_univ, cTPQ p, smul_eq_mul,
    ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (Fact.out : Nat.Prime p).ne_zero)
    (ENNReal.natCast_ne_top p)]⟩
private theorem tNt (p : ℕ) [Fact (Nat.Prime p)] : ∃ x : TPA (ZMod p), AddChar.compAddMonoidHom
  ZMod.toCircle tFD x ≠ 1 := ⟨⟨0, 1⟩, fun h1 ↦ by
    change ZMod.toCircle ((1 : ZMod p) - 0) = 1 at h1
    rw [sub_zero, ← (ZMod.toCircle (N := p)).map_zero_eq_one] at h1
    exact one_ne_zero (ZMod.injective_toCircle h1)⟩
/-- Two-place adelic Fourier quotient `Q_p` on `TwoPlaceAdele (ZMod p)`. -/
def twoPlaceQuotient (p : ℕ) [Fact (Nat.Prime p)] : AdelicFourierQuotient (ZMod p) (TwoPlaceAdele
  (ZMod p)) := ⟨⊤, (p : ℝ≥0∞)⁻¹ • @Measure.count (Q2 p) ⊤, AddChar.compAddMonoidHom ZMod.toCircle
  tFD⟩
local notation "fQ2" => twoPlaceQuotient
theorem isAdelicFourierQuotient_twoPlace (p : ℕ) [Fact (Nat.Prime p)] : IsFourierQuotient
  (twoPlaceQuotient p) := ⟨tPr p, fun q₀ ↦ mCnt _ (Equiv.addRight q₀), fun a ↦ mCnt _
  (DistribMulAction.toAddEquiv _ a).toEquiv, ⟨fun c ↦ (cAg ZMod.toCircle (sub_self c)).trans (cZero
  _), tNt p⟩⟩
theorem measurableQuotientOps_twoPlace (p : ℕ) [Fact (Nat.Prime p)] :
    MMod (twoPlaceQuotient p) :=
  let mQ : MeasurableSpace (Q2 p) := (twoPlaceQuotient p).measSpace
  have : @DiscreteMeasurableSpace _ mQ := ⟨fun _ ↦ mSTop⟩
  ⟨fun _ _ ↦ MeasurableSet.of_discrete, fun _ _ _ ↦ mSTop, StronglyMeasurable.of_discrete,
    isAdelicFourierQuotient_twoPlace p⟩
/-- Concrete two-place element `(0, 1)` over `ZMod 2`. -/
def adeleElemTwo : TwoPlaceAdele (ZMod 2) := ⟨0, 1⟩
/-- Concrete two-place element `(1, 2)` over `ZMod 3`. -/
def adeleElemThree : TwoPlaceAdele (ZMod 3) := ⟨1, 2⟩
/-- Concrete two-place Fourier quotient at `p = 2`. -/
def adelicQuotTwo : AdelicFourierQuotient (ZMod 2) (TwoPlaceAdele (ZMod 2)) := twoPlaceQuotient 2
/-- Concrete two-place Fourier quotient at `p = 3`. -/
def adelicQuotThree : AdelicFourierQuotient (ZMod 3) (TwoPlaceAdele (ZMod 3)) := twoPlaceQuotient 3
theorem twoPlaceUnits_nondegenerate : tF1 adeleElemTwo ≠ tF2 adeleElemTwo ∧ tFD adeleElemThree = 1 ∧
  adelicQuotTwo.addChar adeleElemTwo ≠ 1 ∧ adelicQuotThree.addChar adeleElemThree ≠ 1 := by
  refine ⟨by decide, by decide, fun h1 ↦ ?_, fun h1 ↦ ?_⟩
  · change ZMod.toCircle ((1 : ZMod 2) - 0) = 1 at h1
    rw [sub_zero, ← (ZMod.toCircle (N := 2)).map_zero_eq_one] at h1
    exact one_ne_zero (ZMod.injective_toCircle h1)
  · change ZMod.toCircle ((2 : ZMod 3) - 1) = 1 at h1
    rw [show (2 : ZMod 3) - 1 = 1 by decide, ← (ZMod.toCircle (N := 3)).map_zero_eq_one] at h1
    exact one_ne_zero (ZMod.injective_toCircle h1)
theorem twoPlaceQuotients_nondegenerate : adelicQuotTwo.haar Set.univ = 1 ∧ adelicQuotThree.haar
  Set.univ = 1 ∧ adelicQuotTwo.measSpace = ⊤ ∧ Fintype.card (Q2 2) ≠ Fintype.card (Q2 3) := by
  refine ⟨(tPr 2).measure_univ, (tPr 3).measure_univ, rfl, ?_⟩
  rw [cTPQ 2, cTPQ 3]
  decide
private theorem iDsc {Ω : Type*} [Finite Ω] [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω] (μ :
  Measure Ω) [IsProbabilityMeasure μ] (f : Ω → ℂ) : Integrable f μ := by
  cases nonempty_fintype Ω
  exact (memLp_top_of_bound StronglyMeasurable.of_discrete.aestronglyMeasurable (∑ z, ‖f z‖)
    (Filter.Eventually.of_forall fun z ↦ Finset.single_le_sum (fun _ _ ↦ norm_nonneg _)
    (Finset.mem_univ z))).integrable le_top
private theorem iTS1 (p : ℕ) [Fact (Nat.Prime p)] (f : Q2 p → ℂ) : ∫ q, f q ∂(fQ2 p).haar = (p :
  ℂ)⁻¹ * ∑ q, f q := by
  let instMQ : MeasurableSpace (Q2 p) := (fQ2 p).measSpace
  have : @DiscreteMeasurableSpace _ instMQ := ⟨fun _ ↦ mSTop⟩
  have : MeasurableSingletonClass (Q2 p) := ⟨fun _ ↦ mSTop⟩
  have : IsProbabilityMeasure (fQ2 p).haar := tPr p
  rw [integral_fintype (iDsc _ f), Finset.mul_sum]
  refine sCongr rfl fun q _ ↦ ?_
  rw [measureReal_def, show (fQ2 p).haar {q} = (p : ℝ≥0∞)⁻¹ by
    change ((p : ℝ≥0∞)⁻¹ • @Measure.count _ ⊤) {q} = _
    simp [smul_apply, @Measure.count_singleton' _ ⊤ _ mSTop],
    ENNReal.toReal_inv, ENNReal.toReal_natCast, Complex.real_smul]
  push_cast
  rfl
theorem iTS (p : ℕ) [Fact (Nat.Prime p)] {ι : Type*} [Fintype ι] [DecidableEq ι] (f : (ι → Q2 p) →
  ℂ) : ∫ q, f q ∂(pH (fQ2 p) ι) = ((p : ℂ)⁻¹ ^ Fintype.card ι) * ∑ q, f q := by
  let instMQ : MeasurableSpace (Q2 p) := (fQ2 p).measSpace
  have : @DiscreteMeasurableSpace _ instMQ := ⟨fun _ ↦ mSTop⟩
  have : MeasurableSingletonClass (Q2 p) := ⟨fun _ ↦ mSTop⟩
  have : @DiscreteMeasurableSpace (ι → _) (pMS (fQ2 p) ι) := show @DiscreteMeasurableSpace (ι → _)
    (@MeasurableSpace.pi ι _ fun _ ↦ (fQ2 p).measSpace) from ⟨fun _ ↦ MeasurableSet.of_discrete⟩
  have : IsProbabilityMeasure (fQ2 p).haar := tPr p
  change (∫ q, f q ∂(@Measure.pi ι _ _ (fun _ ↦ (fQ2 p).measSpace) fun _ ↦ (fQ2 p).haar)) = _
  rw [integral_fintype (iDsc _ f), Finset.mul_sum]
  refine sCongr rfl fun q _ ↦ ?_
  rw [measureReal_def, show (@Measure.pi ι _ _ (fun _ ↦ (fQ2 p).measSpace) fun _ ↦ (fQ2 p).haar) {q}
    = ((p : ℝ≥0∞)⁻¹) ^ Fintype.card ι by
    rw [show ({q} : Set (ι → _)) = Set.univ.pi fun i ↦ {q i} from Set.ext fun _ ↦ by
      simp [funext_iff], Measure.pi_pi]
    change (∏ _ : ι, ((p : ℝ≥0∞)⁻¹ • @Measure.count _ ⊤) _) = _
    simp [smul_apply, @Measure.count_singleton' _ ⊤ _ mSTop],
    ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_natCast, Complex.real_smul]
  push_cast
  rfl
theorem sum_quotientChar_eq_zero (p : ℕ) [Fact (Nat.Prime p)] : (∑ y : Q2 p, (quotientAddChar (fQ2
  p) y : ℂ)) = 0 := by
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : Nat.Prime p).ne_zero
  have h1 := integral_quotientAddChar_eq_zero (fQ2 p) ((measurableQuotientOps_twoPlace p).measTr)
  rw [iTS1 p] at h1
  exact (mul_eq_zero.mp h1).resolve_left (inv_ne_zero hp)
theorem cTP (p : ℕ) [Fact (Nat.Prime p)] {n} {φ : GL (Fin n) (TPA (ZMod p)) → ℂ} (hinv :
  IsAutomorphicInvariant (ZMod p) (TPA (ZMod p)) n φ) (hct : ∀ r : ℕ, 0 < r → r < n → ∀ g, pCT (fQ2
  p) n r φ g = 0) : IsMirabolicCuspidal (fQ2 p) n φ := by
  classical
  let Qp := fQ2 p
  let instMQ : MeasurableSpace (Q2 p) := Qp.measSpace
  have : @DiscreteMeasurableSpace _ instMQ := ⟨fun _ ↦ mSTop⟩
  have hQ : MMod Qp := measurableQuotientOps_twoPlace p
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : Nat.Prime p).ne_zero
  let χ := quotientAddChar Qp
  have hch (x : Q2 p) : ∑ c : ZMod p, conj (χ (c • x) : ℂ) = if x = 0 then (p : ℂ) else 0 :=
    if hx : x = 0 then by simp [hx, Finset.card_univ, ZMod.card]
    else by
      rw [ite_f hx, Fintype.sum_bijective _ ((Fintype.bijective_iff_injective_and_card _).mpr
        ⟨fun c₁ c₂ hc ↦ mul_right_cancel₀ (fun h0 ↦ hx ((tQE (ZMod p)).injective
          (h0.trans (map_zero (tQE (ZMod p))).symm))) (by
            simpa only [map_smul, smul_eq_mul] using cAg (tQE (ZMod p)) hc),
          by rw [ZMod.card, cTPQ p]⟩) _ (fun y ↦ conj (χ y : ℂ)) fun _ ↦ rfl, ← map_sum,
        sum_quotientChar_eq_zero p, map_zero]
  refine ⟨hinv, hct, fun _ ↦ ⟨hQ, fun _ _ _ _ _ _ {ι} _ _ _ _ _ _ _ _ _ _ ↦
      have : IsProbabilityMeasure Qp.haar := tPr p
      show @Integrable _ _ _ _ (@MeasurableSpace.pi ι _ fun _ ↦ Qp.measSpace) _ (@Measure.pi ι _ _
        (fun _ ↦ Qp.measSpace) fun _ ↦ Qp.haar) from @iDsc (ι → Q2 p) _ (@MeasurableSpace.pi ι _ fun
        _ ↦ Qp.measSpace) ⟨fun _ ↦ MeasurableSet.of_discrete⟩ _ _ _⟩, fun r _ g ω _ _ ↦ ?_⟩
  let m := n - (r + 1)
  let F (q : Fin m → Q2 p) : ℂ := cSl Qp n ω r φ (cSh (TPA (ZMod p)) n m (lQV q) * g)
  suffices hs : (∑ ξ : Fin m → ZMod p, ∫ q : Fin m → Q2 p, F q * conj (χ (∑ i : Fin m, ξ i • q i) :
    ℂ) ∂(fH Qp m)) = F 0 from ((by simp [F, lQV_zero] : F 0 = cSl Qp n ω r φ g) ▸ hs) ▸
    hasSum_fintype _
  refine (sCongr rfl fun ξ _ ↦ by change (∫ q, _ ∂(pH Qp (Fin m))) = _
                                  rw [iTS, Fintype.card_fin]).trans ?_
  rw [← Finset.mul_sum, Finset.sum_comm, show (∑ q : Fin m → Q2 p, ∑ ξ : Fin m → ZMod p, F q * conj
    (χ (∑ i : Fin m, ξ i • q i) : ℂ)) = ∑ q : Fin m → Q2 p, F q * ∏ i : Fin m, ∑ c : ZMod p, conj (χ
    (c • q i) : ℂ) from sCongr rfl fun q _ ↦ (by
      rw [← Finset.mul_sum, Fintype.prod_sum]
      exact cAg (F q * ·) (sCongr rfl fun ξ _ ↦ by
          rw [(show ∀ (s : Finset (Fin m)) (f : Fin m → Q2 p), (χ (∑ i ∈ s, f i) : ℂ) =
              ∏ i ∈ s, (χ (f i) : ℂ) from fun s f ↦ Finset.cons_induction (by simp)
              (fun a s ha ih ↦ by rw [Finset.sum_cons ha, Finset.prod_cons ha, cAddM,
                Circle.coe_mul, ih]) s) Finset.univ _, map_prod])),
    sEqS 0 fun q hq0 ↦ (Function.ne_iff.mp hq0).elim fun i hi ↦ by
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hch, ite_f (show q i ≠ 0 from hi)]),
        mul_zero]]
  simp only [Pi.zero_apply, hch, ↓reduceIte, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← mul_assoc, mul_right_comm, ← mul_pow, inv_mul_cancel₀ hp, one_pow, one_mul]
private def vecOneEquiv (p : ℕ) [Fact (Nat.Prime p)] : (Fin (2 - 1) → Q2 p) ≃ ZMod p :=
  Equiv.trans ⟨fun f ↦ f 0, fun x _ ↦ x, fun f ↦ funext fun i ↦ (Fin.ext (by omega) : i = 0) ▸ rfl,
    fun _ ↦ rfl⟩ (tQE (ZMod p)).toEquiv
private theorem qEqVec1 {p : ℕ} [Fact (Nat.Prime p)] (c : ZMod p) :
    tQE (ZMod p) ∘ (vecOneEquiv p).symm c = fun _ ↦ c :=
  funext fun i ↦ (Fin.ext (by omega) : i = 0) ▸ (tQE (ZMod p)).apply_symm_apply c
/-- Sign homomorphism `GL_2(ZMod 2) →* ℤˣ` via action on `Fin 2 → ZMod 2`. -/
def f2S : GL (Fin 2) (ZMod 2) →* ℤˣ := Equiv.Perm.sign.comp ⟨⟨fun γ : GL (Fin 2) (ZMod 2) ↦
  ⟨mAV γ.val, mAV (γ⁻¹).val, fun (v : Fin 2 → ZMod 2) ↦ by rw [← mAV_mul, Units.inv_mul, mAV_one],
    fun (v : Fin 2 → ZMod 2) ↦ by rw [← mAV_mul, Units.mul_inv, mAV_one]⟩,
  Equiv.ext fun v : Fin 2 → ZMod 2 ↦ mAV_one v⟩, fun x y ↦ Equiv.ext (mAV_mul x.val y.val)⟩
private def prodOneEquiv (α : Type*) : (Fin (2 - 1) → α) ≃ ((Fin (2 - 1) × Fin (2 - 1)) → α) :=
  ⟨fun q p ↦ q p.1, fun X i ↦ X (i, 0), fun _ ↦ rfl,
    fun X ↦ funext fun ⟨_, j⟩ ↦ (Fin.ext (by omega) : j = 0) ▸ rfl⟩
private theorem fS1 : f2S (cSh (ZMod 2) 2 1 (fun _ ↦ 1)) = -1 := by decide
/-- Non-abelian rank-2 sign cusp form on `GL_2(TwoPlaceAdele (ZMod 2))`. -/
def signCuspTwo (g : GL (Fin 2) (TwoPlaceAdele (ZMod 2))) : ℂ := ((f2S (tpR g) : ℤ) : ℂ)
theorem signCuspTwo_def (g : GL (Fin 2) (TwoPlaceAdele (ZMod 2))) :
  signCuspTwo g = ((f2S (tpR g) : ℤ) : ℂ) := rfl
local notation "f2CF" => signCuspTwo
private theorem f2Sh (q : Fin (2 - 1) → Q2 2) (g : GL (Fin 2) (TPA (ZMod 2))) : f2CF (cSh (TPA (ZMod
  2)) 2 1 (lQV q) * g) = ((f2S (cSh (ZMod 2) 2 1 (tQE (ZMod 2) ∘ q)) : ℤ) : ℂ) * f2CF g := by
  rw [signCuspTwo, tpR_cSh, map_mul, map_mul, mul_comm (f2S _) (f2S (cSh _ _ _ _)), mul_assoc, ←
    map_mul, ← tpR, uVMul, Int.cast_mul]
  rfl
private theorem sTP2 (f : (Fin (2 - 1) → Q2 2) → ℂ) : ∑ q, f q = f ((vecOneEquiv 2).symm 0) + f
  ((vecOneEquiv 2).symm 1) := by
  rw [← (vecOneEquiv 2).symm.sum_comp, show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide,
    Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1)]
private theorem sF2S : (∑ q : Fin (2 - 1) → Q2 2, ((f2S (cSh (ZMod 2) 2 1 (tQE (ZMod 2) ∘ q)) : ℤ) :
  ℂ)) = 0 := by
  rw [sTP2, qEqVec1 0, qEqVec1 1, show (fun _ : Fin (2 - 1) ↦ (0 : ZMod 2)) = 0 from rfl,
    colUnipotentShear_zero, map_one f2S, fS1]
  simp
theorem isMirabolicCuspidal_glTwoF2SignCuspForm : IsMirabolicCuspidal (fQ2 2) 2 signCuspTwo := cTP 2
  (fun _ _ ↦ by simp [signCuspTwo, tpR_mul]) fun r hr0 hr2 g ↦ (Nat.le_antisymm (Nat.le_of_lt_succ
  hr2) hr0 : r = 1) ▸ by
      rw [pCT, iTS]
      simp_rw [show ∀ X : (Fin (2 - 1) × Fin (2 - 1)) → Q2 2, pSh (TPA (ZMod 2)) 2 1 2 (fun p ↦ qL
        (X p)) = colUnipotentShear (TPA (ZMod 2)) 2 1 (lQV fun i ↦ X (i, 0)) from fun X ↦ pS_cS rfl
        (fun p ↦ qL (X p)), f2Sh, ← Finset.sum_mul]
      let ep := prodOneEquiv (Q2 2)
      rw [← ep.sum_comp, show (∑ q, ((f2S (cSh (ZMod 2) 2 1 (tQE (ZMod 2) ∘ fun i ↦ ep q (i, 0))) :
        ℤ) : ℂ)) = 0 from sF2S, zero_mul, mul_zero]
theorem glTwoF2SignCuspForm_ne_zero : ∃ g, signCuspTwo g ≠ 0 := ⟨1, by simp [signCuspTwo, tpR]⟩
theorem mirabolicWhittakerFun_signCuspTwo_one : mWF adelicQuotTwo 2 signCuspTwo 1 = 1 := by
  let Q₀ := fQ2 2
  change mirabolicPartialWhittaker Q₀ 2 1 f2CF 1 = 1
  rw [mirabolicPartialWhittaker, dite_t (by decide : 0 + 1 < 2), iTS, sTP2]
  have hto1 : tQE (ZMod 2) (toQ (ZMod 2) (TPA (ZMod 2)) ⟨0, 1⟩) = 1 := sub_zero 1
  have hc1 : (qCh Q₀ ((vecOneEquiv 2).symm 1 0) : ℂ) = -1 := by
    rw [show (vecOneEquiv 2).symm 1 0 = toQ (ZMod 2) (TPA (ZMod 2)) ⟨0, 1⟩ from (tQE (ZMod
      2)).injective ((congrFun (qEqVec1 1) 0).trans hto1.symm), qCh_toQ
      (isAdelicFourierQuotient_twoPlace 2).2.2.2, show Q₀.addChar ⟨0, 1⟩ = ZMod.toCircle ((1 : ZMod
      2) - 0) from rfl, sub_zero, ZMod.toCircle_eq_circleExp, ZMod.val_one, Circle.coe_exp]
    push_cast
    rw [show (2 : ℂ) * Real.pi * (1 / 2) * Complex.I = Real.pi * Complex.I by ring,
      Complex.exp_pi_mul_I]
  have hz0 : (vecOneEquiv 2).symm 0 0 = 0 := (tQE (ZMod 2)).injective ((congrFun (qEqVec1 0)
    0).trans (map_zero (tQE (ZMod 2))).symm)
  change ((2 : ℂ)⁻¹ ^ Fintype.card (Fin (2 - 1))) * (f2CF (cSh (TPA (ZMod 2)) 2 1 (lQV ((vecOneEquiv
    2).symm 0)) * 1) * conj (qCh Q₀ ((vecOneEquiv 2).symm 0 0) : ℂ) + f2CF (cSh (TPA (ZMod 2)) 2 1
    (lQV ((vecOneEquiv 2).symm 1)) * 1) * conj (qCh Q₀ ((vecOneEquiv 2).symm 1 0) : ℂ)) = 1
  rw [f2Sh, f2Sh, show f2CF 1 = 1 by simp [signCuspTwo, tpR, map_one f2S], hz0, cZero,
    Circle.coe_one, map_one, hc1, qEqVec1 0, qEqVec1 1,
    show (fun _ : Fin (2 - 1) ↦ (0 : ZMod 2)) = 0 from rfl, colUnipotentShear_zero, map_one f2S,
    fS1, Fintype.card_fin, pow_one]
  norm_num
/-- Non-diagonal unipotent shear element in `GL_2(TwoPlaceAdele (ZMod 2))`. -/
def shearElemTwo : GL (Fin 2) (TwoPlaceAdele (ZMod 2)) := colUnipotentShear (TwoPlaceAdele (ZMod 2))
  2 1 (fun _ ↦ adeleElemTwo)
/-- Second distinct non-abelian rank-2 cusp form on `GL_2(TwoPlaceAdele (ZMod 2))`. -/
def signCuspShift (g : GL (Fin 2) (TwoPlaceAdele (ZMod 2))) : ℂ := signCuspTwo (g * shearElemTwo)
theorem isMirabolicCuspidal_signCuspShift : IsMirabolicCuspidal (fQ2 2) 2 signCuspShift := cTP 2
  (fun γ g ↦ by
    dsimp only [signCuspShift]
    rw [mul_assoc, isMirabolicCuspidal_glTwoF2SignCuspForm.1 γ (g * shearElemTwo)])
    fun r hr0 hr2 g ↦ by
      have h0 := isMirabolicCuspidal_glTwoF2SignCuspForm.2.1 r hr0 hr2 (g * shearElemTwo)
      simpa only [pCT, signCuspShift, mul_assoc] using h0
theorem signCuspShift_nondegenerate :
    f2S 1 = 1 ∧ shearElemTwo ≠ 1 ∧ signCuspShift 1 = -1 ∧ signCuspShift 1 ≠ signCuspTwo 1 := by
  have hsh : signCuspTwo shearElemTwo = -1 := by
    have htp : tpR shearElemTwo = cSh (ZMod 2) 2 1 (fun _ ↦ 1) := gl_ext fun i ↦ Fin.cases (fun j ↦
      Fin.cases (by decide) (fun k ↦ Fin.cases (by decide) (fun l ↦ absurd l.2 (Nat.not_lt_zero _))
      k) j) (fun i' ↦ Fin.cases (fun j ↦ Fin.cases (by decide) (fun k ↦ Fin.cases (by decide) (fun l
      ↦ absurd l.2 (Nat.not_lt_zero _)) k) j) (fun l ↦ absurd l.2 (Nat.not_lt_zero _)) i') i
    simp [signCuspTwo, htp, fS1]
  have hc1 : signCuspTwo 1 = 1 := by simp [signCuspTwo, tpR, map_one f2S]
  refine ⟨map_one f2S, fun h1 ↦ ?_, by simpa [signCuspShift] using hsh, ?_⟩
  · rw [h1, hc1] at hsh
    norm_num at hsh
  · rw [signCuspShift, one_mul, hsh, hc1]
    norm_num
theorem mirabolicWhittakerFun_const_one_eq_zero {F A} [Field F] [CommRing A] [Algebra F A]
    (Q : AFQ F A) (hQ : MTr Q) {n} (hn : 2 ≤ n) (g : GL (Fin n) A) : mWF Q n (fun _ ↦ 1) g = 0 :=
  let instMQ : MeasurableSpace (QFA F A) := Q.measSpace
  have : @IsProbabilityMeasure _ instMQ Q.haar := hQ.1.1
  (show ∀ r : ℕ, 1 ≤ r → r < n → ∀ h : GL (Fin n) A,
      mirabolicPartialWhittaker Q n r (fun _ ↦ 1) h = 0 from
    fun r ↦ Nat.rec (fun hr1 _ _ ↦ absurd hr1 (Nat.not_succ_le_zero 0)) (fun r ih _ hrn h ↦
      match r with
      | 0 => by rw [pW_succ_lt Q hrn]
                simp only [mirabolicPartialWhittaker, one_mul]
                rw [iEv Q hQ.1.1 _ (fun x ↦ conj (qCh Q x : ℂ)), integral_conj,
                  integral_quotientAddChar_eq_zero Q hQ, map_zero]
      | r₀ + 1 => by rw [pW_succ_lt Q hrn]
                     simp [ih (Nat.succ_pos r₀) (Nat.lt_of_succ_lt hrn)]) r)
    (n - 1) (Nat.le_sub_one_of_lt hn) (Nat.sub_lt (lt_of_lt_of_le Nat.zero_lt_two hn) Nat.one_pos) g
theorem degenerateWhittaker_signCuspTwo_eq_zero (g : GL (Fin 2) (TPA (ZMod 2))) : pCT
    adelicQuotTwo 2 1 signCuspTwo g = 0 :=
  isMirabolicCuspidal_glTwoF2SignCuspForm.2.1 1 Nat.one_pos (by decide) g
end NumberTheory.Automorphic.MirabolicFourierUnfolding
