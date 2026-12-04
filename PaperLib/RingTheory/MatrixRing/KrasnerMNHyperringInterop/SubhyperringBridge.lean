module

public import PaperLib.Algebra.Hyperstructure.CosetQuotient
public import PaperLib.Algebra.Hyperstructure.KrasnerMNHyperring.Basic
public import PaperLib.Algebra.Hyperstructure.NAry.Morphism
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Order.GaloisConnection.Defs

import PaperLib.Algebra.Hyperstructure.KrasnerQuotient
import PaperLib.Algebra.Hyperstructure.NAry.FromBinary
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Group.Monoid
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.Group.Subgroup.Map
import Mathlib.Algebra.Group.Units.Basic
import Mathlib.Algebra.Group.Units.Hom
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.Quaternion
import Mathlib.Algebra.Ring.Int.Units
import Mathlib.Algebra.Ring.Pi
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.List.OfFn
import Mathlib.Data.Matrix.Diagonal
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Set.Operations
import Mathlib.GroupTheory.Perm.List
import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Interoperability Bridge: $n$-ary Hyperring Morphisms, Subhyperrings, and Quotients

Bridges `_root_.CommKrasnerMNHyperring` and `NAryHyperstructure.CommKrasnerNAryHyperring`
(`commKrasnerMNHyperringToCommKrasnerNAryHyperring` and
`commKrasnerNAryHyperringToCommKrasnerMNHyperring`), aligns their homomorphisms and equivalences,
proves invertibility preservation (`nAryHyperringHom_preserves_isInvertible`) and subhyperring
Galois connections (`krasnerMNSubhyperring_comapRange_galois`), and constructs Krasner
$(m, n)$-hyperrings from normal unit subgroups of division rings and matrix rings
(`krasnerQuotientDivisionRingUnitGroup`, `krasnerQuotient_divisionRing_unitGroup`) along with
multivalued (`ternaryRingSum_hyperringSilo_witness`), quaternionic, and matrix witnesses.
-/

public section

namespace Algebra.NAryHyperringSiloInterop

open NAryHyperstructure (IsInvertible add2 mul2 HasNAryHyperAdd HasNAryMul
  NAryHyperringHom NAryHyperringEquiv KrasnerNAryHyperring CommKrasnerNAryHyperring)

/-! ### Section 1: Silo Equivalence for Krasner $(m, n)$-Hyperrings and Morphisms -/

section SiloEquivalence

private lemma oneSlot_eq_single {α : Type*} {k : ℕ} (hk : 2 ≤ k) (x e : α) :
    NAry.oneSlot k x e = NAryTuple.single hk x e := by
  ext j; by_cases hj : j.1 = 0
  · rw [show j = ⟨0, by omega⟩ from Fin.ext hj, NAryTuple.single_zero, NAry.oneSlot_apply]; simp
  · rw [NAry.oneSlot_of_ne_zero x e hj, NAryTuple.single_of_ne_zero hk x e hj]

private lemma twoSlot_eq_pair {α : Type*} {k : ℕ} (hk : 2 ≤ k) (x y e : α) :
    NAry.twoSlot k x y e = NAryTuple.pair hk x y e := by
  ext j; by_cases h0 : j.1 = 0
  · rw [show j = ⟨0, by omega⟩ from Fin.ext h0, NAryTuple.pair_zero, NAry.twoSlot_apply]; simp
  · by_cases h1 : j.1 = 1
    · rw [show j = ⟨1, by omega⟩ from Fin.ext h1, NAryTuple.pair_one, NAry.twoSlot_apply]
      simp
    · rw [NAry.twoSlot_of_two_le x y e (by omega), NAryTuple.pair_of_two_le hk x y e (by omega)]

private lemma hyperopAssocSlice_eq_assocEval {α : Type*} {k : ℕ}
    (f : (Fin k → α) → Set α) (v : Fin (2 * k - 1) → α) (i : Fin k) :
    NAry.hyperopAssocSlice i f v = NAryHyperop.assocEval f v i := by
  ext z; rw [NAry.mem_hyperopAssocSlice_iff, NAryHyperop.mem_assocEval_iff]
  simp only [NAryTuple.innerSlice_def, NAryTuple.outerTuple_def]

private lemma opAssocSlice_eq {α : Type*} {k : ℕ}
    (g : (Fin k → α) → α) (v : Fin (2 * k - 1) → α) (i : Fin k) :
    NAry.opAssocSlice i g v = g (NAryTuple.outerTuple v i (g (NAryTuple.innerSlice v i))) := by
  rw [NAry.opAssocSlice_def]; congr 1; ext r; by_cases hlt : r.1 < i.1
  · simp [hlt, NAryTuple.outerTuple_of_lt]
  · by_cases heq : r.1 = i.1
    · cases Fin.ext heq; simp [NAryTuple.outerTuple_self, NAryTuple.innerSlice_def]
    · simp [hlt, heq, NAryTuple.outerTuple_of_gt v i _ (show i.1 < r.1 by omega)]

/-- Converts `_root_.CommKrasnerMNHyperring A m n` into
`NAryHyperstructure.CommKrasnerNAryHyperring A m n` preserving `0`, `1`, `-`, `hadd`, `hmul`. -/
@[instance_reducible] def commKrasnerMNHyperringToCommKrasnerNAryHyperring (A : Type*)
    {m n : ℕ} [CommKrasnerMNHyperring A m n] : CommKrasnerNAryHyperring A m n :=
  let haddInst : HasNAryHyperAdd A m := ⟨NAryHyperAdd.hadd (A := A) (m := m)⟩
  let mulInst : HasNAryMul A n := ⟨CommKrasnerMNHyperring.hmul (A := A) (m := m) (n := n)⟩
  let hm := CanonicalNAryHypergroup.two_le_add A
  let hn := CommKrasnerMNHyperring.two_le_mul A
  let hcanon := @NAryHyperstructure.CanonicalNAryHypergroup.mkOfAxioms A m haddInst _ _ hm
    (NAryHyperop.isTotal_iff.mpr fun v ↦ CanonicalNAryHypergroup.hadd_nonempty v)
    (NAryHyperop.isAssoc_iff.mpr fun v i j ↦ by
      rw [← hyperopAssocSlice_eq_assocEval, ← hyperopAssocSlice_eq_assocEval]
      exact (lt_trichotomy i j).elim (fun h ↦ CanonicalNAryHypergroup.hadd_assoc i j h v)
        (fun h ↦ h.elim (fun he ↦ he ▸ rfl)
          fun h ↦ (CanonicalNAryHypergroup.hadd_assoc j i h v).symm))
    (NAryHyperop.isComm_iff.mpr fun σ v ↦ CanonicalNAryHypergroup.hadd_comm σ v)
    (fun x ↦ by
      change NAryHyperAdd.hadd (NAryTuple.single hm x 0) = {x}
      rw [← oneSlot_eq_single]; exact CanonicalNAryHypergroup.hadd_zero x)
    (fun x ↦ by
      change (0 : A) ∈ NAryHyperAdd.hadd (NAryTuple.pair hm x (-x) 0)
      rw [← twoSlot_eq_pair]; exact CanonicalNAryHypergroup.zero_mem_hadd_neg x)
    (fun {x y} h ↦ by
      change (0 : A) ∈ NAryHyperAdd.hadd (NAryTuple.pair hm x y 0) at h
      rw [← twoSlot_eq_pair] at h; exact CanonicalNAryHypergroup.neg_unique x y h)
    (fun {x v} i hx ↦ CanonicalNAryHypergroup.hadd_rev hx i)
  @CommKrasnerNAryHyperring.mkOfZeroSlot A m n hcanon mulInst _ hn
    (NAryOp.isAssoc_iff.mpr fun v i j ↦ by
      change CommKrasnerMNHyperring.hmul
          (NAryTuple.outerTuple v i (CommKrasnerMNHyperring.hmul (NAryTuple.innerSlice v i))) =
        CommKrasnerMNHyperring.hmul
          (NAryTuple.outerTuple v j (CommKrasnerMNHyperring.hmul (NAryTuple.innerSlice v j)))
      rw [← opAssocSlice_eq CommKrasnerMNHyperring.hmul v i,
        ← opAssocSlice_eq CommKrasnerMNHyperring.hmul v j]
      exact (lt_trichotomy i j).elim (fun h ↦ CommKrasnerMNHyperring.hmul_assoc i j h v)
        (fun h ↦ h.elim (fun he ↦ he ▸ rfl)
          fun h ↦ (CommKrasnerMNHyperring.hmul_assoc j i h v).symm))
    (NAryOp.isComm_iff.mpr fun σ v ↦ CommKrasnerMNHyperring.hmul_comm σ v)
    (fun a x ↦ CommKrasnerMNHyperring.hmul_hadd ⟨0, by omega⟩ a x)
    (fun a ↦ CommKrasnerMNHyperring.hmul_zero _ ⟨⟨0, by omega⟩, Function.update_self _ _ _⟩)
    (fun x ↦ by
      have hupd : Function.update (fun _ : Fin n ↦ (1 : A)) ⟨0, by omega⟩ x =
          NAry.oneSlot n x 1 := by
        ext j; by_cases hj : j.1 = 0
        · rw [show j = ⟨0, by omega⟩ from Fin.ext hj, Function.update_self, NAry.oneSlot_mk_zero]
        · exact (Function.update_of_ne (fun h ↦ hj (congrArg Fin.val h)) _ _).trans
            (NAry.oneSlot_of_ne_zero x 1 hj).symm
      change CommKrasnerMNHyperring.hmul (Function.update (fun _ ↦ 1) ⟨0, by omega⟩ x) = x
      rw [hupd]; exact CommKrasnerMNHyperring.hmul_one x)

/-- Additive zero of `commKrasnerMNHyperringToCommKrasnerNAryHyperring A` equals `0 : A`. -/
@[simp] theorem commKrasnerMNHyperringToCommKrasnerNAryHyperring_zero (A : Type*) {m n : ℕ}
    [CommKrasnerMNHyperring A m n] :
    @Zero.zero A (commKrasnerMNHyperringToCommKrasnerNAryHyperring A).toZero = (0 : A) := by rfl

/-- Multiplicative identity of `commKrasnerMNHyperringToCommKrasnerNAryHyperring A` is `1`. -/
@[simp] theorem commKrasnerMNHyperringToCommKrasnerNAryHyperring_one (A : Type*) {m n : ℕ}
    [CommKrasnerMNHyperring A m n] :
    @One.one A (commKrasnerMNHyperringToCommKrasnerNAryHyperring A).toOne = (1 : A) := by rfl

/-- Negation in `commKrasnerMNHyperringToCommKrasnerNAryHyperring A` equals `- ·`. -/
@[simp] theorem commKrasnerMNHyperringToCommKrasnerNAryHyperring_neg (A : Type*) {m n : ℕ}
    [CommKrasnerMNHyperring A m n] (x : A) :
    @Neg.neg A (commKrasnerMNHyperringToCommKrasnerNAryHyperring A).toNeg x = -x := by rfl

/-- `haddN` in `commKrasnerMNHyperringToCommKrasnerNAryHyperring A` equals `NAryHyperAdd.hadd`. -/
@[simp] theorem commKrasnerMNHyperringToCommKrasnerNAryHyperring_haddN (A : Type*) {m n : ℕ}
    [CommKrasnerMNHyperring A m n] (v : Fin m → A) :
    @HasNAryHyperAdd.haddN A m
      (commKrasnerMNHyperringToCommKrasnerNAryHyperring A).toHasNAryHyperAdd v =
      NAryHyperAdd.hadd v := by rfl

/-- `mulN` in `commKrasnerMNHyperringToCommKrasnerNAryHyperring A` equals `hmul`. -/
@[simp] theorem commKrasnerMNHyperringToCommKrasnerNAryHyperring_mulN (A : Type*) {m n : ℕ}
    [CommKrasnerMNHyperring A m n] (v : Fin n → A) :
    @HasNAryMul.mulN A n (commKrasnerMNHyperringToCommKrasnerNAryHyperring A).toHasNAryMul v =
      CommKrasnerMNHyperring.hmul v := by rfl

/-- Binary slice `add2` of `commKrasnerMNHyperringToCommKrasnerNAryHyperring A` equals `haddTwo`. -/
@[simp] theorem commKrasnerMNHyperringToCommKrasnerNAryHyperring_add2 (A : Type*) {m n : ℕ}
    [CommKrasnerMNHyperring A m n] (x y : A) :
    @add2 A m (commKrasnerMNHyperringToCommKrasnerNAryHyperring A).toCanonicalNAryHypergroup x y =
      CanonicalNAryHypergroup.haddTwo x y := by
  let _ := commKrasnerMNHyperringToCommKrasnerNAryHyperring A
  rw [NAryHyperstructure.add2_def, commKrasnerMNHyperringToCommKrasnerNAryHyperring_haddN,
    CanonicalNAryHypergroup.haddTwo_def, ← twoSlot_eq_pair]

/-- Binary slice `mul2` of `commKrasnerMNHyperringToCommKrasnerNAryHyperring A` equals `mulTwo`. -/
@[simp] theorem commKrasnerMNHyperringToCommKrasnerNAryHyperring_mul2 (A : Type*) {m n : ℕ}
    [CommKrasnerMNHyperring A m n] (x y : A) :
    @mul2 A m n (commKrasnerMNHyperringToCommKrasnerNAryHyperring A) x y =
      CommKrasnerMNHyperring.mulTwo x y := by
  let _ := commKrasnerMNHyperringToCommKrasnerNAryHyperring A
  rw [NAryHyperstructure.mul2_def, commKrasnerMNHyperringToCommKrasnerNAryHyperring_mulN,
    CommKrasnerMNHyperring.mulTwo_def, ← twoSlot_eq_pair]

/-- Converts `NAryHyperstructure.CommKrasnerNAryHyperring R m n` with scalar-zero uniqueness
into `_root_.CommKrasnerMNHyperring R m n`. -/
@[instance_reducible] def commKrasnerNAryHyperringToCommKrasnerMNHyperring (R : Type*)
    {m n : ℕ} [CommKrasnerNAryHyperring R m n]
    (hzero_unique : ∀ e : R, (∀ x : R, HasNAryHyperAdd.haddN (NAry.oneSlot m x e) = {x}) → e = 0) :
    _root_.CommKrasnerMNHyperring R m n :=
  let hm := NAryHyperstructure.CanonicalNAryHypergroup.two_le (H := R) (m := m)
  let hn := KrasnerNAryHyperring.two_le_mul (R := R) (m := m) (n := n)
  { hadd := HasNAryHyperAdd.haddN (H := R) (m := m), two_le_add := hm
    hadd_nonempty := fun v ↦ NAryHyperop.isTotal_iff.mp
      (NAryHyperstructure.CanonicalNAryHypergroup.haddN_nonempty (H := R) (m := m)) v
    hadd_assoc := fun i j _ v ↦ by
      rw [hyperopAssocSlice_eq_assocEval, hyperopAssocSlice_eq_assocEval]
      exact NAryHyperop.isAssoc_iff.mp
        (NAryHyperstructure.CanonicalNAryHypergroup.haddN_assoc (H := R) (m := m)) v i j
    hadd_comm := fun σ v ↦ NAryHyperop.isComm_iff.mp
      (NAryHyperstructure.CanonicalNAryHypergroup.haddN_comm (H := R) (m := m)) σ v
    hadd_zero := fun x ↦ by
      rw [oneSlot_eq_single hm]; exact NAryHyperstructure.CanonicalNAryHypergroup.haddN_zero x
    zero_unique := hzero_unique
    zero_mem_hadd_neg := fun x ↦ by
      rw [twoSlot_eq_pair hm]; exact NAryHyperstructure.CanonicalNAryHypergroup.zero_mem_haddN_neg x
    neg_unique := fun x y h ↦ by
      change (0 : R) ∈ HasNAryHyperAdd.haddN (NAry.twoSlot m x y 0) at h
      rw [twoSlot_eq_pair hm] at h
      exact NAryHyperstructure.CanonicalNAryHypergroup.eq_neg_of_zero_mem_haddN h
    hadd_rev := fun {x v} hx i ↦ NAryHyperstructure.CanonicalNAryHypergroup.reversible i hx
    two_le_mul := hn, hmul := HasNAryMul.mulN (R := R) (n := n)
    hmul_assoc := fun i j _ v ↦ by
      rw [opAssocSlice_eq, opAssocSlice_eq]
      exact NAryOp.isAssoc_iff.mp (KrasnerNAryHyperring.mulN_assoc (R := R) (m := m) (n := n)) v i j
    hmul_comm := fun σ v ↦ NAryOp.isComm_iff.mp
      (CommKrasnerNAryHyperring.mulN_comm (R := R) (m := m) (n := n)) σ v
    hmul_one := fun x ↦ by
      rw [oneSlot_eq_single hn]; exact KrasnerNAryHyperring.mulN_single_one x
    hmul_zero := fun v ⟨i, hi⟩ ↦ by
      rw [← (Function.update_eq_self_iff (f := v) (a := i) (b := 0)).mpr hi.symm]
      exact NAryOp.isZero_iff.mp (KrasnerNAryHyperring.mulN_zero (R := R) (m := m) (n := n)) i v
    hmul_hadd := fun i a x ↦ NAryHyperop.isDistributive_iff.mp
      (KrasnerNAryHyperring.mulN_haddN (R := R) (m := m) (n := n)) i a x }

/-- In arity `m = 2`, scalar-zero uniqueness holds automatically. -/
@[instance_reducible] def commKrasnerNAryHyperringTwoToCommKrasnerMNHyperring (R : Type*)
    {n : ℕ} [CommKrasnerNAryHyperring R 2 n] : _root_.CommKrasnerMNHyperring R 2 n :=
  commKrasnerNAryHyperringToCommKrasnerMNHyperring R fun e he ↦ by
    refine NAryHyperstructure.CanonicalNAryHypergroup.eq_zero_of_haddN_zero (m := 2) fun x ↦ ?_
    rw [← twoSlot_eq_pair le_rfl, show NAry.twoSlot 2 x e 0 = NAry.oneSlot 2 x e by
      ext j; fin_cases j <;> simp [NAry.twoSlot_apply, NAry.oneSlot_apply]]
    exact he x

/-- `hadd` of `commKrasnerNAryHyperringToCommKrasnerMNHyperring` equals `HasNAryHyperAdd.haddN`. -/
@[simp] theorem commKrasnerNAryHyperringToCommKrasnerMNHyperring_hadd (R : Type*) {m n : ℕ}
    [CommKrasnerNAryHyperring R m n]
    (hzero_unique : ∀ e : R, (∀ x : R, HasNAryHyperAdd.haddN (NAry.oneSlot m x e) = {x}) → e = 0)
    (v : Fin m → R) :
    @NAryHyperAdd.hadd R m
      (commKrasnerNAryHyperringToCommKrasnerMNHyperring R hzero_unique).toNAryHyperAdd v =
      HasNAryHyperAdd.haddN v := by rfl

/-- `hmul` of `commKrasnerNAryHyperringToCommKrasnerMNHyperring` equals `HasNAryMul.mulN`. -/
@[simp] theorem commKrasnerNAryHyperringToCommKrasnerMNHyperring_hmul (R : Type*) {m n : ℕ}
    [CommKrasnerNAryHyperring R m n]
    (hzero_unique : ∀ e : R, (∀ x : R, HasNAryHyperAdd.haddN (NAry.oneSlot m x e) = {x}) → e = 0)
    (v : Fin n → R) :
    @CommKrasnerMNHyperring.hmul R m n
      (commKrasnerNAryHyperringToCommKrasnerMNHyperring R hzero_unique) v =
      HasNAryMul.mulN v := by rfl

/-- Binary slice `haddTwo` of `commKrasnerNAryHyperringToCommKrasnerMNHyperring` equals `add2`. -/
@[simp] theorem commKrasnerNAryHyperringToCommKrasnerMNHyperring_haddTwo (R : Type*) {m n : ℕ}
    [CommKrasnerNAryHyperring R m n]
    (hzero_unique : ∀ e : R, (∀ x : R, HasNAryHyperAdd.haddN (NAry.oneSlot m x e) = {x}) → e = 0)
    (x y : R) :
    @CanonicalNAryHypergroup.haddTwo R m
      (commKrasnerNAryHyperringToCommKrasnerMNHyperring R
        hzero_unique).toCanonicalNAryHypergroup x y = add2 (m := m) x y := by
  let _ := commKrasnerNAryHyperringToCommKrasnerMNHyperring R hzero_unique
  rw [CanonicalNAryHypergroup.haddTwo_def, commKrasnerNAryHyperringToCommKrasnerMNHyperring_hadd,
    NAryHyperstructure.add2_def, twoSlot_eq_pair]

/-- Binary slice `mulTwo` of `commKrasnerNAryHyperringToCommKrasnerMNHyperring` equals `mul2`. -/
@[simp] theorem commKrasnerNAryHyperringToCommKrasnerMNHyperring_mulTwo (R : Type*) {m n : ℕ}
    [CommKrasnerNAryHyperring R m n]
    (hzero_unique : ∀ e : R, (∀ x : R, HasNAryHyperAdd.haddN (NAry.oneSlot m x e) = {x}) → e = 0)
    (x y : R) :
    @CommKrasnerMNHyperring.mulTwo R m n
      (commKrasnerNAryHyperringToCommKrasnerMNHyperring R hzero_unique) x y =
      mul2 (m := m) (n := n) x y := by
  let _ := commKrasnerNAryHyperringToCommKrasnerMNHyperring R hzero_unique
  rw [CommKrasnerMNHyperring.mulTwo_def, commKrasnerNAryHyperringToCommKrasnerMNHyperring_hmul,
    NAryHyperstructure.mul2_def, twoSlot_eq_pair]

/-- Every `NAryHyperringEquiv e` satisfies `e 0 = 0` by surjectivity. -/
theorem nAryHyperringEquiv_map_zero (R₁ R₂ : Type*) {m n : ℕ}
    [CommKrasnerNAryHyperring R₁ m n] [CommKrasnerNAryHyperring R₂ m n]
    (e : NAryHyperringEquiv R₁ R₂ m n) : e 0 = 0 := by
  have h := e.toHom.map_zero_of_exists_map_eq_zero
    ⟨e.toEquiv.symm 0, by rw [e.toHom_apply]; exact e.toEquiv.apply_symm_apply 0⟩
  rwa [e.toHom_apply] at h

/-- Equivalence between `MNHyperringHom A₁ A₂` and unital zero-preserving
`NAryHyperringHom A₁ A₂ m n` on `commKrasnerMNHyperringToCommKrasnerNAryHyperring`. -/
def mnHyperringHomEquivUnitalZeroNAryHyperringHom (A₁ A₂ : Type*) {m n : ℕ}
    [CommKrasnerMNHyperring A₁ m n] [CommKrasnerMNHyperring A₂ m n] :
    MNHyperringHom A₁ A₂ ≃
      { k : @NAryHyperringHom A₁ A₂ m n (commKrasnerMNHyperringToCommKrasnerNAryHyperring A₁)
          (commKrasnerMNHyperringToCommKrasnerNAryHyperring A₂) // k 0 = 0 ∧ k 1 = 1 } where
  toFun f := ⟨@NAryHyperringHom.mk A₁ A₂ m n (commKrasnerMNHyperringToCommKrasnerNAryHyperring A₁)
    (commKrasnerMNHyperringToCommKrasnerNAryHyperring A₂) f f.map_hadd f.map_hmul,
    f.map_zero, f.map_one⟩
  invFun k := let _ := commKrasnerMNHyperringToCommKrasnerNAryHyperring A₁
              let _ := commKrasnerMNHyperringToCommKrasnerNAryHyperring A₂
              ⟨k.1, k.2.1, k.2.2, k.1.map_haddN, k.1.map_mulN⟩
  left_inv _ := by ext; rfl
  right_inv _ := Subtype.ext (by
    let _ := commKrasnerMNHyperringToCommKrasnerNAryHyperring A₁
    let _ := commKrasnerMNHyperringToCommKrasnerNAryHyperring A₂
    exact NAryHyperringHom.ext fun _ ↦ rfl)

/-- Evaluation of `mnHyperringHomEquivUnitalZeroNAryHyperringHom`. -/
@[simp, grind =] theorem mnHyperringHomEquivUnitalZeroNAryHyperringHom_apply
    {A₁ A₂ : Type*} {m n : ℕ} [CommKrasnerMNHyperring A₁ m n] [CommKrasnerMNHyperring A₂ m n]
    (f : MNHyperringHom A₁ A₂) (x : A₁) :
    (mnHyperringHomEquivUnitalZeroNAryHyperringHom A₁ A₂ f).1 x = f x := by rfl

/-- Evaluation of `(mnHyperringHomEquivUnitalZeroNAryHyperringHom A₁ A₂).symm`. -/
@[simp, grind =] theorem mnHyperringHomEquivUnitalZeroNAryHyperringHom_symm_apply
    {A₁ A₂ : Type*} {m n : ℕ} [CommKrasnerMNHyperring A₁ m n] [CommKrasnerMNHyperring A₂ m n]
    (k : { k : @NAryHyperringHom A₁ A₂ m n (commKrasnerMNHyperringToCommKrasnerNAryHyperring A₁)
        (commKrasnerMNHyperringToCommKrasnerNAryHyperring A₂) // k 0 = 0 ∧ k 1 = 1 })
    (x : A₁) : (mnHyperringHomEquivUnitalZeroNAryHyperringHom A₁ A₂).symm k x = k.1 x := by rfl

/-- Equivalence between `MNHyperringEquiv A₁ A₂` and unital `NAryHyperringEquiv A₁ A₂ m n`. -/
def mnHyperringEquivEquivUnitalNAryHyperringEquiv (A₁ A₂ : Type*) {m n : ℕ}
    [CommKrasnerMNHyperring A₁ m n] [CommKrasnerMNHyperring A₂ m n] :
    MNHyperringEquiv A₁ A₂ ≃
      { e : @NAryHyperringEquiv A₁ A₂ m n (commKrasnerMNHyperringToCommKrasnerNAryHyperring A₁)
          (commKrasnerMNHyperringToCommKrasnerNAryHyperring A₂) // e 1 = 1 } where
  toFun e := ⟨@NAryHyperringEquiv.mk A₁ A₂ m n
    (commKrasnerMNHyperringToCommKrasnerNAryHyperring A₁)
    (commKrasnerMNHyperringToCommKrasnerNAryHyperring A₂) e.toEquiv e.map_hadd e.map_hmul,
    e.map_one⟩
  invFun e := let _ := commKrasnerMNHyperringToCommKrasnerNAryHyperring A₁
              let _ := commKrasnerMNHyperringToCommKrasnerNAryHyperring A₂
              { toEquiv := e.1.toEquiv, map_zero' := nAryHyperringEquiv_map_zero A₁ A₂ e.1,
                map_one' := e.2, map_hadd' := e.1.map_haddN, map_hmul' := e.1.map_mulN }
  left_inv _ := by ext; rfl
  right_inv _ := Subtype.ext (by
    let _ := commKrasnerMNHyperringToCommKrasnerNAryHyperring A₁
    let _ := commKrasnerMNHyperringToCommKrasnerNAryHyperring A₂
    exact NAryHyperringEquiv.ext fun _ ↦ rfl)

/-- Evaluation of `mnHyperringEquivEquivUnitalNAryHyperringEquiv`. -/
@[simp, grind =] theorem mnHyperringEquivEquivUnitalNAryHyperringEquiv_apply
    {A₁ A₂ : Type*} {m n : ℕ} [CommKrasnerMNHyperring A₁ m n] [CommKrasnerMNHyperring A₂ m n]
    (e : MNHyperringEquiv A₁ A₂) (x : A₁) :
    (mnHyperringEquivEquivUnitalNAryHyperringEquiv A₁ A₂ e).1 x = e x := by rfl

/-- Evaluation of `(mnHyperringEquivEquivUnitalNAryHyperringEquiv A₁ A₂).symm`. -/
@[simp, grind =] theorem mnHyperringEquivEquivUnitalNAryHyperringEquiv_symm_apply
    {A₁ A₂ : Type*} {m n : ℕ} [CommKrasnerMNHyperring A₁ m n] [CommKrasnerMNHyperring A₂ m n]
    (e : { e : @NAryHyperringEquiv A₁ A₂ m n (commKrasnerMNHyperringToCommKrasnerNAryHyperring A₁)
        (commKrasnerMNHyperringToCommKrasnerNAryHyperring A₂) // e 1 = 1 }) (x : A₁) :
    (mnHyperringEquivEquivUnitalNAryHyperringEquiv A₁ A₂).symm e x = e.1 x := by rfl

/-- `mnHyperringHomEquivUnitalZeroNAryHyperringHom` maps `id` to `NAryHyperringHom.id`. -/
theorem mnHyperringHom_equiv_id (A : Type*) {m n : ℕ} [CommKrasnerMNHyperring A m n] :
    (mnHyperringHomEquivUnitalZeroNAryHyperringHom A A (MNHyperringHom.id A)).1 =
      @NAryHyperringHom.id A m n (commKrasnerMNHyperringToCommKrasnerNAryHyperring A) := by
  let _ := commKrasnerMNHyperringToCommKrasnerNAryHyperring A
  exact NAryHyperringHom.ext fun x ↦ by rw [NAryHyperringHom.id_apply]; rfl

/-- `mnHyperringHomEquivUnitalZeroNAryHyperringHom` commutes with composition. -/
theorem mnHyperringHom_equiv_comp {A₁ A₂ A₃ : Type*} {m n : ℕ}
    [CommKrasnerMNHyperring A₁ m n] [CommKrasnerMNHyperring A₂ m n]
    [CommKrasnerMNHyperring A₃ m n] (g : MNHyperringHom A₂ A₃) (f : MNHyperringHom A₁ A₂) :
    (mnHyperringHomEquivUnitalZeroNAryHyperringHom A₁ A₃ (g.comp f)).1 =
      @NAryHyperringHom.comp A₁ A₂ A₃ m n (commKrasnerMNHyperringToCommKrasnerNAryHyperring A₁)
        (commKrasnerMNHyperringToCommKrasnerNAryHyperring A₂)
        (commKrasnerMNHyperringToCommKrasnerNAryHyperring A₃)
        (mnHyperringHomEquivUnitalZeroNAryHyperringHom A₂ A₃ g).1
        (mnHyperringHomEquivUnitalZeroNAryHyperringHom A₁ A₂ f).1 := by
  let _ := commKrasnerMNHyperringToCommKrasnerNAryHyperring A₁
  let _ := commKrasnerMNHyperringToCommKrasnerNAryHyperring A₂
  let _ := commKrasnerMNHyperringToCommKrasnerNAryHyperring A₃
  exact NAryHyperringHom.ext fun x ↦ by rw [NAryHyperringHom.comp_apply]; rfl

/-- Compatibility of `mnHyperringHomEquivUnitalZeroNAryHyperringHom` with `fst`. -/
theorem mnHyperringHom_equiv_fst (A₁ A₂ : Type*) {m n : ℕ}
    [CommKrasnerMNHyperring A₁ m n] [CommKrasnerMNHyperring A₂ m n] (p : A₁ × A₂) :
    (mnHyperringHomEquivUnitalZeroNAryHyperringHom (A₁ × A₂) A₁
      (MNHyperringHom.fst A₁ A₂)).1 p = p.1 := by rfl

/-- Compatibility of `mnHyperringHomEquivUnitalZeroNAryHyperringHom` with `snd`. -/
theorem mnHyperringHom_equiv_snd (A₁ A₂ : Type*) {m n : ℕ}
    [CommKrasnerMNHyperring A₁ m n] [CommKrasnerMNHyperring A₂ m n] (p : A₁ × A₂) :
    (mnHyperringHomEquivUnitalZeroNAryHyperringHom (A₁ × A₂) A₂
      (MNHyperringHom.snd A₁ A₂)).1 p = p.2 := by rfl

/-- Compatibility of `mnHyperringHomEquivUnitalZeroNAryHyperringHom` with `subtype`. -/
theorem mnHyperringHom_equiv_subtype {A : Type*} {m n : ℕ} [CommKrasnerMNHyperring A m n]
    (S : MNSubhyperring A) (x : S) :
    (mnHyperringHomEquivUnitalZeroNAryHyperringHom S A S.subtype).1 x = (x : A) := by rfl

/-- Separation witness: `fun _ ↦ 0` on `DiscreteMN ℤ m n` is a `NAryHyperringHom` not arising
from any unital `MNHyperringHom`. -/
theorem exists_nAryHyperringHom_not_mnHyperringHom {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) :
    ∃ (A : Type) (hA : CommKrasnerMNHyperring A m n)
      (k : @NAryHyperringHom A A m n (@commKrasnerMNHyperringToCommKrasnerNAryHyperring A m n hA)
        (@commKrasnerMNHyperringToCommKrasnerNAryHyperring A m n hA)),
      Nontrivial A ∧ (∀ x : A, k x = 0) ∧
        ¬ ∃ f : @MNHyperringHom A A m n hA hA, ∀ x : A, f x = k x := by
  let A := DiscreteMN ℤ m n
  let hA : CommKrasnerMNHyperring A m n := DiscreteMN.commKrasnerMNHyperring hm hn
  let hNAry := @commKrasnerMNHyperringToCommKrasnerNAryHyperring A m n hA
  let k : @NAryHyperringHom A A m n hNAry hNAry :=
    { toFun := fun _ ↦ (0 : A)
      map_haddN' := fun x ↦ by
        change (fun _ : A ↦ (0 : A)) '' hA.hadd x = hA.hadd (fun _ ↦ (0 : A))
        obtain ⟨y, hy⟩ := hA.hadd_nonempty x
        rw [show (fun _ : A ↦ (0 : A)) '' hA.hadd x = {(0 : A)} from by
            ext z; simp only [Set.mem_image, Set.mem_singleton_iff]
            exact ⟨fun ⟨_, _, hw⟩ ↦ hw.symm, fun hz ↦ ⟨y, hy, hz.symm⟩⟩,
          show (fun _ : Fin m ↦ (0 : A)) = NAry.oneSlot m (0 : A) 0 from by
            ext j; simp [NAry.oneSlot_apply], hA.hadd_zero]
      map_mulN' := fun _ ↦ (hA.hmul_zero (fun _ : Fin n ↦ (0 : A)) ⟨⟨0, by omega⟩, rfl⟩).symm }
  refine ⟨A, hA, k, inferInstance, fun _ ↦ rfl, fun ⟨f, hf⟩ ↦ ?_⟩
  have hval := congrArg DiscreteMN.val ((hf 1).symm.trans f.map_one)
  simp [k, DiscreteMN.val_zero, DiscreteMN.val_one] at hval

end SiloEquivalence

/-! ### Section 2: Invertibility Preservation Across Homomorphisms and Products -/

section Invertibility

/-- Characterization of `IsInvertible` on `commKrasnerMNHyperringToCommKrasnerNAryHyperring`. -/
theorem isInvertible_toCommKrasnerNAryHyperring_iff {A : Type*} {m n : ℕ}
    [CommKrasnerMNHyperring A m n] {x : A} :
    @IsInvertible A m n (commKrasnerMNHyperringToCommKrasnerNAryHyperring A) x ↔
      ∃ y : A, CommKrasnerMNHyperring.mulTwo x y = 1 := by
  let _ := commKrasnerMNHyperringToCommKrasnerNAryHyperring A
  rw [NAryHyperstructure.isInvertible_iff_mul2]
  simp only [commKrasnerMNHyperringToCommKrasnerNAryHyperring_mul2]

/-- Any `NAryHyperringHom k` with invertible `k 1` preserves invertibility. -/
theorem nAryHyperringHom_preserves_isInvertible (R₁ R₂ : Type*) {m n : ℕ}
    [CommKrasnerNAryHyperring R₁ m n] [CommKrasnerNAryHyperring R₂ m n]
    (k : NAryHyperringHom R₁ R₂ m n) (hk1 : IsInvertible (m := m) (n := n) (k 1))
    {x : R₁} (hx : IsInvertible (m := m) (n := n) x) : IsInvertible (m := m) (n := n) (k x) :=
  NAryHyperstructure.isInvertible_iff_mul2.mpr
    ⟨mul2 (m := m) (n := n) (k hx.inv) (mul2 (m := m) (n := n) hk1.inv hk1.inv), by
      rw [← NAryHyperstructure.mul2_assoc, ← NAryHyperstructure.mul2_assoc,
        ← k.map_mul2_of_invertible_one hk1 x hx.inv, hx.mul2_inv, hk1.mul2_inv]⟩

/-- Exact formula `(k x)⁻¹ = k (x⁻¹) ⊙ (k 1)⁻¹ ⊙ (k 1)⁻¹` when `k 1` is invertible. -/
theorem nAryHyperringHom_inv_of_isInvertible_one (R₁ R₂ : Type*) {m n : ℕ}
    [CommKrasnerNAryHyperring R₁ m n] [CommKrasnerNAryHyperring R₂ m n]
    (k : NAryHyperringHom R₁ R₂ m n) (hk1 : IsInvertible (m := m) (n := n) (k 1))
    {x : R₁} (hx : IsInvertible (m := m) (n := n) x) :
    (nAryHyperringHom_preserves_isInvertible R₁ R₂ k hk1 hx).inv =
      mul2 (m := m) (n := n) (k hx.inv) (mul2 (m := m) (n := n) hk1.inv hk1.inv) := by
  symm
  refine (nAryHyperringHom_preserves_isInvertible R₁ R₂ k hk1 hx).eq_inv_of_mul2_eq_one ?_
  rw [← NAryHyperstructure.mul2_assoc, ← NAryHyperstructure.mul2_assoc,
    ← k.map_mul2_of_invertible_one hk1 x hx.inv, hx.mul2_inv, hk1.mul2_inv]

/-- When `k 1 = 1`, the inverse of `k x` simplifies to `k hx.inv`. -/
theorem nAryHyperringHom_inv_of_map_one (R₁ R₂ : Type*) {m n : ℕ}
    [CommKrasnerNAryHyperring R₁ m n] [CommKrasnerNAryHyperring R₂ m n]
    (k : NAryHyperringHom R₁ R₂ m n)
    (hk1 : IsInvertible (m := m) (n := n) (k 1)) (hk1_eq : k 1 = 1)
    {x : R₁} (hx : IsInvertible (m := m) (n := n) x) :
    (nAryHyperringHom_preserves_isInvertible R₁ R₂ k hk1 hx).inv = k hx.inv := by
  rw [nAryHyperringHom_inv_of_isInvertible_one R₁ R₂ k hk1 hx,
    hk1.inv_eq_of_eq (NAryHyperstructure.isInvertible_one (R := R₂) (m := m) (n := n)) hk1_eq,
    NAryHyperstructure.isInvertible_one_inv, NAryHyperstructure.mul2_one,
    NAryHyperstructure.mul2_one]

/-- The inverse of `x` under `NAryHyperringHom.id` equals `hx.inv`. -/
theorem nAryHyperringHom_id_inv (R : Type*) {m n : ℕ} [CommKrasnerNAryHyperring R m n]
    (hk1 : IsInvertible (m := m) (n := n) (NAryHyperringHom.id R m n 1))
    {x : R} (hx : IsInvertible (m := m) (n := n) x) :
    (nAryHyperringHom_preserves_isInvertible R R (NAryHyperringHom.id R m n) hk1 hx).inv =
      hx.inv := by
  simp

/-- Every unital strong homomorphism `f : MNHyperringHom A₁ A₂` preserves invertibility. -/
theorem mnHyperringHom_preserves_isInvertible {A₁ A₂ : Type*} {m n : ℕ}
    [CommKrasnerMNHyperring A₁ m n] [CommKrasnerMNHyperring A₂ m n] (f : MNHyperringHom A₁ A₂)
    {x : A₁} (hx : @IsInvertible A₁ m n (commKrasnerMNHyperringToCommKrasnerNAryHyperring A₁) x) :
    @IsInvertible A₂ m n (commKrasnerMNHyperringToCommKrasnerNAryHyperring A₂) (f x) :=
  @NAryHyperringHom.map_isInvertible_of_map_one A₁ A₂ m n
    (commKrasnerMNHyperringToCommKrasnerNAryHyperring A₁)
    (commKrasnerMNHyperringToCommKrasnerNAryHyperring A₂)
    (mnHyperringHomEquivUnitalZeroNAryHyperringHom A₁ A₂ f).1
    (mnHyperringHomEquivUnitalZeroNAryHyperringHom A₁ A₂ f).2.2 x hx

/-- `MNHyperringHom.fst A₁ A₂` preserves invertibility. -/
theorem mnHyperringHom_fst_preserves_isInvertible {A₁ A₂ : Type*} {m n : ℕ}
    [CommKrasnerMNHyperring A₁ m n] [CommKrasnerMNHyperring A₂ m n] {p : A₁ × A₂}
    (hp : @IsInvertible (A₁ × A₂) m n
      (commKrasnerMNHyperringToCommKrasnerNAryHyperring (A₁ × A₂)) p) :
    @IsInvertible A₁ m n (commKrasnerMNHyperringToCommKrasnerNAryHyperring A₁)
      (MNHyperringHom.fst A₁ A₂ p) :=
  mnHyperringHom_preserves_isInvertible (MNHyperringHom.fst A₁ A₂) hp

/-- `MNHyperringHom.snd A₁ A₂` preserves invertibility. -/
theorem mnHyperringHom_snd_preserves_isInvertible {A₁ A₂ : Type*} {m n : ℕ}
    [CommKrasnerMNHyperring A₁ m n] [CommKrasnerMNHyperring A₂ m n] {p : A₁ × A₂}
    (hp : @IsInvertible (A₁ × A₂) m n
      (commKrasnerMNHyperringToCommKrasnerNAryHyperring (A₁ × A₂)) p) :
    @IsInvertible A₂ m n (commKrasnerMNHyperringToCommKrasnerNAryHyperring A₂)
      (MNHyperringHom.snd A₁ A₂ p) :=
  mnHyperringHom_preserves_isInvertible (MNHyperringHom.snd A₁ A₂) hp

/-- An element `p : A₁ × A₂` of a direct product is invertible iff `p.1` and `p.2` are. -/
theorem isInvertible_prod_iff {A₁ A₂ : Type*} {m n : ℕ}
    [CommKrasnerMNHyperring A₁ m n] [CommKrasnerMNHyperring A₂ m n] (p : A₁ × A₂) :
    @IsInvertible (A₁ × A₂) m n (commKrasnerMNHyperringToCommKrasnerNAryHyperring (A₁ × A₂)) p ↔
      @IsInvertible A₁ m n (commKrasnerMNHyperringToCommKrasnerNAryHyperring A₁) p.1 ∧
        @IsInvertible A₂ m n (commKrasnerMNHyperringToCommKrasnerNAryHyperring A₂) p.2 := by
  refine ⟨fun hp ↦ ⟨mnHyperringHom_fst_preserves_isInvertible hp,
      mnHyperringHom_snd_preserves_isInvertible hp⟩, fun ⟨hp1, hp2⟩ ↦ ?_⟩
  rw [isInvertible_toCommKrasnerNAryHyperring_iff] at hp1 hp2 ⊢
  rcases hp1 with ⟨y₁, hy₁⟩; rcases hp2 with ⟨y₂, hy₂⟩
  exact ⟨(y₁, y₂), Prod.ext (((MNHyperringHom.fst A₁ A₂).map_mulTwo p (y₁, y₂)).trans hy₁)
    (((MNHyperringHom.snd A₁ A₂).map_mulTwo p (y₁, y₂)).trans hy₂)⟩

end Invertibility

/-! ### Section 3: Subhyperring Pullbacks, Ranges, Projections, and Galois Connections -/

section Subhyperrings

/-- Direct image `mnSubhyperringMap f S := (f.comp S.subtype).range` along `f`. -/
def mnSubhyperringMap {A₁ A₂ : Type*} {m n : ℕ}
    [CommKrasnerMNHyperring A₁ m n] [CommKrasnerMNHyperring A₂ m n]
    (f : MNHyperringHom A₁ A₂) (S : MNSubhyperring A₁) : MNSubhyperring A₂ :=
  (f.comp S.subtype).range

/-- Membership characterization for `mnSubhyperringMap f S`. -/
@[simp, grind =] theorem mem_mnSubhyperringMap_iff {A₁ A₂ : Type*} {m n : ℕ}
    [CommKrasnerMNHyperring A₁ m n] [CommKrasnerMNHyperring A₂ m n]
    (f : MNHyperringHom A₁ A₂) (S : MNSubhyperring A₁) (y : A₂) :
    y ∈ mnSubhyperringMap f S ↔ ∃ x ∈ S, f x = y := by
  change y ∈ (f.comp S.subtype).range ↔ _; rw [MNHyperringHom.mem_range]
  exact ⟨fun ⟨x, hx⟩ ↦ ⟨x.1, x.2, hx⟩, fun ⟨x, hx, hfx⟩ ↦ ⟨⟨x, hx⟩, hfx⟩⟩

/-- The direct image of `⊤` along `f` equals `f.range`. -/
@[simp] theorem mnSubhyperringMap_top_eq_range {A₁ A₂ : Type*} {m n : ℕ}
    [CommKrasnerMNHyperring A₁ m n] [CommKrasnerMNHyperring A₂ m n]
    (f : MNHyperringHom A₁ A₂) : mnSubhyperringMap f ⊤ = f.range := by
  ext; simp [MNHyperringHom.mem_range]

/-- The range of `S.subtype` equals `S`. -/
@[simp] theorem mnHyperringHom_subtype_range {A : Type*} {m n : ℕ}
    [CommKrasnerMNHyperring A m n] (S : MNSubhyperring A) : S.subtype.range = S := by
  ext x; exact ⟨fun h ↦ let ⟨y, hy⟩ := (MNHyperringHom.mem_range _ _).mp h; hy ▸ y.2,
    fun hx ↦ (MNHyperringHom.mem_range _ _).mpr ⟨⟨x, hx⟩, rfl⟩⟩

/-- Pushing `⊤ : MNSubhyperring S` forward along `S.subtype` recovers `S`. -/
theorem mnSubhyperringMap_subtype_self {A : Type*} {m n : ℕ} [CommKrasnerMNHyperring A m n]
    (S : MNSubhyperring A) : mnSubhyperringMap S.subtype ⊤ = S := by simp

/-- Pulling `S` back along `S.subtype` yields `⊤ : MNSubhyperring S`. -/
@[simp] theorem mnSubhyperring_comap_subtype_self {A : Type*} {m n : ℕ}
    [CommKrasnerMNHyperring A m n] (S : MNSubhyperring A) : S.comap S.subtype = ⊤ := by
  ext x; simp [MNSubhyperring.mem_comap, x.2]

/-- The range of `MNHyperringHom.fst A₁ A₂` is `⊤`. -/
@[simp] theorem mnHyperringHom_fst_range (A₁ A₂ : Type*) {m n : ℕ} [CommKrasnerMNHyperring A₁ m n]
    [CommKrasnerMNHyperring A₂ m n] : (MNHyperringHom.fst A₁ A₂).range = ⊤ := by
  ext x; exact ⟨fun _ ↦ MNSubhyperring.mem_top x, fun _ ↦ ⟨(x, 0), rfl⟩⟩

/-- The range of `MNHyperringHom.snd A₁ A₂` is `⊤`. -/
@[simp] theorem mnHyperringHom_snd_range (A₁ A₂ : Type*) {m n : ℕ} [CommKrasnerMNHyperring A₁ m n]
    [CommKrasnerMNHyperring A₂ m n] : (MNHyperringHom.snd A₁ A₂).range = ⊤ := by
  ext y; exact ⟨fun _ ↦ MNSubhyperring.mem_top y, fun _ ↦ ⟨(0, y), rfl⟩⟩

/-- Image-preimage Galois connection between `mnSubhyperringMap f` and `MNSubhyperring.comap f`. -/
theorem krasnerMNSubhyperring_comapRange_galois {A₁ A₂ : Type*} {m n : ℕ}
    [CommKrasnerMNHyperring A₁ m n] [CommKrasnerMNHyperring A₂ m n] (f : MNHyperringHom A₁ A₂) :
    GaloisConnection (mnSubhyperringMap f) (fun T : MNSubhyperring A₂ ↦ T.comap f) := fun S T ↦
  ⟨fun hST x hx ↦ hST ((mem_mnSubhyperringMap_iff f S (f x)).mpr ⟨x, hx, rfl⟩), fun hST y hy ↦ by
    rcases (mem_mnSubhyperringMap_iff f S y).mp hy with ⟨x, hx, rfl⟩; exact hST hx⟩

/-- Pullback of `T : MNSubhyperring A₂` along a unital zero-preserving `NAryHyperringHom k`. -/
def mnSubhyperringComapOfNAryHom {A₁ A₂ : Type*} {m n : ℕ}
    [CommKrasnerMNHyperring A₁ m n] [CommKrasnerMNHyperring A₂ m n]
    (k : @NAryHyperringHom A₁ A₂ m n (commKrasnerMNHyperringToCommKrasnerNAryHyperring A₁)
      (commKrasnerMNHyperringToCommKrasnerNAryHyperring A₂))
    (hk0 : k 0 = 0) (hk1 : k 1 = 1) (T : MNSubhyperring A₂) : MNSubhyperring A₁ :=
  T.comap ((mnHyperringHomEquivUnitalZeroNAryHyperringHom A₁ A₂).symm ⟨k, hk0, hk1⟩)

/-- Membership characterization for `mnSubhyperringComapOfNAryHom`. -/
@[simp, grind =] theorem mem_mnSubhyperringComapOfNAryHom_iff {A₁ A₂ : Type*} {m n : ℕ}
    [CommKrasnerMNHyperring A₁ m n] [CommKrasnerMNHyperring A₂ m n]
    (k : @NAryHyperringHom A₁ A₂ m n (commKrasnerMNHyperringToCommKrasnerNAryHyperring A₁)
      (commKrasnerMNHyperringToCommKrasnerNAryHyperring A₂))
    (hk0 : k 0 = 0) (hk1 : k 1 = 1) (T : MNSubhyperring A₂) (x : A₁) :
    x ∈ mnSubhyperringComapOfNAryHom k hk0 hk1 T ↔ k x ∈ T := Iff.rfl

/-- Direct image of `S : MNSubhyperring A₁` along a unital zero-preserving `NAryHyperringHom`. -/
def mnSubhyperringMapOfNAryHom {A₁ A₂ : Type*} {m n : ℕ}
    [CommKrasnerMNHyperring A₁ m n] [CommKrasnerMNHyperring A₂ m n]
    (k : @NAryHyperringHom A₁ A₂ m n (commKrasnerMNHyperringToCommKrasnerNAryHyperring A₁)
      (commKrasnerMNHyperringToCommKrasnerNAryHyperring A₂))
    (hk0 : k 0 = 0) (hk1 : k 1 = 1) (S : MNSubhyperring A₁) : MNSubhyperring A₂ :=
  mnSubhyperringMap ((mnHyperringHomEquivUnitalZeroNAryHyperringHom A₁ A₂).symm ⟨k, hk0, hk1⟩) S

/-- Membership characterization for `mnSubhyperringMapOfNAryHom`. -/
@[simp, grind =] theorem mem_mnSubhyperringMapOfNAryHom_iff {A₁ A₂ : Type*} {m n : ℕ}
    [CommKrasnerMNHyperring A₁ m n] [CommKrasnerMNHyperring A₂ m n]
    (k : @NAryHyperringHom A₁ A₂ m n (commKrasnerMNHyperringToCommKrasnerNAryHyperring A₁)
      (commKrasnerMNHyperringToCommKrasnerNAryHyperring A₂))
    (hk0 : k 0 = 0) (hk1 : k 1 = 1) (S : MNSubhyperring A₁) (y : A₂) :
    y ∈ mnSubhyperringMapOfNAryHom k hk0 hk1 S ↔ ∃ x ∈ S, k x = y :=
  mem_mnSubhyperringMap_iff _ S y

/-- Galois connection between `mnSubhyperringMapOfNAryHom` and `mnSubhyperringComapOfNAryHom`. -/
theorem krasnerMNSubhyperring_nAryHom_galois {A₁ A₂ : Type*} {m n : ℕ}
    [CommKrasnerMNHyperring A₁ m n] [CommKrasnerMNHyperring A₂ m n]
    (k : @NAryHyperringHom A₁ A₂ m n (commKrasnerMNHyperringToCommKrasnerNAryHyperring A₁)
      (commKrasnerMNHyperringToCommKrasnerNAryHyperring A₂))
    (hk0 : k 0 = 0) (hk1 : k 1 = 1) :
    GaloisConnection
      (mnSubhyperringMapOfNAryHom k hk0 hk1) (mnSubhyperringComapOfNAryHom k hk0 hk1) :=
  krasnerMNSubhyperring_comapRange_galois _

/-- Carrier of `(S₁.comap fst) ⊓ (S₂.comap snd)` equals `(S₁ : Set A₁) ×ˢ (S₂ : Set A₂)`. -/
theorem mnSubhyperring_comap_fst_inf_snd {A₁ A₂ : Type*} {m n : ℕ} [CommKrasnerMNHyperring A₁ m n]
    [CommKrasnerMNHyperring A₂ m n] (S₁ : MNSubhyperring A₁) (S₂ : MNSubhyperring A₂) :
    ((S₁.comap (MNHyperringHom.fst A₁ A₂) ⊓
        S₂.comap (MNHyperringHom.snd A₁ A₂) : MNSubhyperring (A₁ × A₂)) : Set (A₁ × A₂)) =
      (S₁ : Set A₁) ×ˢ (S₂ : Set A₂) := by ext; simp [Set.mem_prod]

/-- Membership characterization for `(S₁.comap fst) ⊓ (S₂.comap snd)`. -/
@[grind =] theorem mem_mnSubhyperring_comap_fst_inf_snd_iff {A₁ A₂ : Type*} {m n : ℕ}
    [CommKrasnerMNHyperring A₁ m n] [CommKrasnerMNHyperring A₂ m n]
    (S₁ : MNSubhyperring A₁) (S₂ : MNSubhyperring A₂) (p : A₁ × A₂) :
    p ∈ S₁.comap (MNHyperringHom.fst A₁ A₂) ⊓ S₂.comap (MNHyperringHom.snd A₁ A₂) ↔
      p.1 ∈ S₁ ∧ p.2 ∈ S₂ := Iff.rfl

/-- Pushing `(S₁.comap fst) ⊓ (S₂.comap snd)` forward along `fst` recovers `S₁`. -/
theorem mnSubhyperringMap_fst_comap_inf_snd {A₁ A₂ : Type*} {m n : ℕ}
    [CommKrasnerMNHyperring A₁ m n] [CommKrasnerMNHyperring A₂ m n]
    (S₁ : MNSubhyperring A₁) (S₂ : MNSubhyperring A₂) :
    mnSubhyperringMap (MNHyperringHom.fst A₁ A₂)
      (S₁.comap (MNHyperringHom.fst A₁ A₂) ⊓ S₂.comap (MNHyperringHom.snd A₁ A₂)) = S₁ := by
  refine SetLike.ext fun _ ↦ ?_
  simp only [mem_mnSubhyperringMap_iff, mem_mnSubhyperring_comap_fst_inf_snd_iff]
  exact ⟨fun ⟨_, h, hp⟩ ↦ hp ▸ h.1, fun hx ↦ ⟨(_, 0), ⟨hx, S₂.zero_mem⟩, rfl⟩⟩

end Subhyperrings

/-! ### Section 4: Krasner Quotient $(m, n)$-Hyperrings from Division and Matrix Rings -/

section DivisionAndMatrixQuotients

private lemma haddList_append {H : Type*} [AddCanonicalHypergroup H] (l₁ l₂ : List H) :
    haddList (l₁ ++ l₂) = haddSet (haddList l₁) (haddList l₂) := by
  induction l₁ with
  | nil => rw [List.nil_append, haddList_nil, haddSet_singleton_left]; ext; simp [mem_haddLeft_iff]
  | cons _ _ ih =>
    rw [List.cons_append, Polygroup.haddList_cons, Polygroup.haddList_cons, ih,
      ← haddSet_singleton_left, ← haddSet_singleton_left, AddMartyHypergroup.haddSet_assoc]

private lemma haddList_nonempty {H : Type*} [AddCanonicalHypergroup H] (l : List H) :
    (haddList l).Nonempty := by
  induction l with
  | nil => exact ⟨0, Set.mem_singleton 0⟩
  | cons a _ ih =>
    obtain ⟨y, hy⟩ := ih; obtain ⟨z, hz⟩ := Polygroup.hadd_nonempty a y
    exact ⟨z, by rw [Polygroup.haddList_cons]; exact mem_haddLeft_iff.mpr ⟨y, hy, hz⟩⟩

private lemma haddList_perm {H : Type*} [AddCanonicalHypergroup H] {l₁ l₂ : List H}
    (h : l₁.Perm l₂) : haddList l₁ = haddList l₂ := by
  induction h with
  | nil => rfl
  | cons _ _ ih => rw [Polygroup.haddList_cons, Polygroup.haddList_cons, ih]
  | swap x y _ =>
    simp only [Polygroup.haddList_cons, ← haddSet_singleton_left,
      ← AddMartyHypergroup.haddSet_assoc, AddCanonicalHypergroup.haddSet_comm {y} {x}]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private lemma list_ofFn_comp_perm {α : Type*} {k : ℕ} (σ : Equiv.Perm (Fin k)) (x : Fin k → α) :
    (List.ofFn (x ∘ σ)).Perm (List.ofFn x) := by
  have heq : ∀ f : Fin k → α, List.ofFn f = (List.finRange k).map f := fun f ↦
    List.ext_getElem (by simp) fun _ _ _ ↦ by simp
  rw [heq, heq, ← List.map_map]; exact List.Perm.map x (Equiv.Perm.map_finRange_perm σ)

private lemma haddList_ofFn_comp_perm {H : Type*} [AddCanonicalHypergroup H] {k : ℕ}
    (σ : Equiv.Perm (Fin k)) (x : Fin k → H) :
    haddList (List.ofFn (x ∘ σ)) = haddList (List.ofFn x) := haddList_perm (list_ofFn_comp_perm σ x)

private lemma ofFn_slice_split {α : Type*} {k : ℕ} (x : Fin (2 * k - 1) → α) (i : Fin k) :
    List.ofFn x = List.ofFn (fun t : Fin i.1 ↦ x ⟨t.1, by omega⟩) ++
      List.ofFn (NAryTuple.innerSlice x i) ++
      List.ofFn (fun t : Fin (k - 1 - i.1) ↦ x ⟨i.1 + k + t.1, by omega⟩) := by
  refine List.ext_getElem (by have := Fin.pos i; simp; omega) fun idx _ _ ↦ ?_
  simp only [List.getElem_ofFn, List.getElem_append, List.length_append, List.length_ofFn]
  by_cases h1 : idx < i.1
  · simp [show idx < i.1 + k by omega, h1]
  · by_cases h2 : idx < i.1 + k
    · simp only [h2, ↓reduceDIte, h1, NAryTuple.innerSlice_apply]; congr 1; ext; simp; omega
    · simp only [h2, ↓reduceDIte]; congr 1; ext; simp; omega

private lemma ofFn_subst_split {α : Type*} {k : ℕ} (f : Fin k → α) (i : Fin k) (y : α)
    (g₁ : Fin i.1 → α) (g₂ : Fin (k - 1 - i.1) → α) (heq : f i = y)
    (hlt : ∀ j : Fin k, (h : j.1 < i.1) → f j = g₁ ⟨j.1, h⟩)
    (hgt : ∀ j : Fin k, (h : i.1 < j.1) → f j = g₂ ⟨j.1 - i.1 - 1, by omega⟩) :
    List.ofFn f = List.ofFn g₁ ++ [y] ++ List.ofFn g₂ := by
  refine List.ext_getElem (by simp; omega) fun idx h₁ _ ↦ ?_
  have hk : idx < k := by simpa [List.length_ofFn] using h₁
  simp only [List.getElem_ofFn, List.getElem_append, List.length_append, List.length_ofFn,
    List.length_singleton]
  by_cases h1 : idx < i.1
  · simp only [show idx < i.1 + 1 by omega, ↓reduceDIte, h1]; exact hlt ⟨idx, hk⟩ h1
  · by_cases h2 : idx = i.1
    · simp [show idx < i.1 + 1 by omega, h1, show idx - i.1 = 0 by omega,
        show (⟨idx, hk⟩ : Fin k) = i from Fin.ext h2, heq]
    · simp only [show ¬ idx < i.1 + 1 by omega, ↓reduceDIte]
      rw [hgt ⟨idx, hk⟩ (by dsimp; omega)]; exact congrArg g₂ (Fin.ext (by dsimp; omega))

private lemma ofFn_outerTuple_split {α : Type*} {k : ℕ} (x : Fin (2 * k - 1) → α)
    (i : Fin k) (y : α) : List.ofFn (NAryTuple.outerTuple x i y) =
      List.ofFn (fun t : Fin i.1 ↦ x ⟨t.1, by omega⟩) ++ [y] ++
        List.ofFn (fun t : Fin (k - 1 - i.1) ↦ x ⟨i.1 + k + t.1, by omega⟩) :=
  ofFn_subst_split _ i y _ _ (NAryTuple.outerTuple_self x i y)
    (fun _ h ↦ NAryTuple.outerTuple_of_lt x i y h) fun j h ↦ by
      rw [NAryTuple.outerTuple_of_gt x i y h]; congr 1; exact Fin.ext (by dsimp; omega)

private lemma ofFn_update_split {α : Type*} {k : ℕ} (a : Fin k → α) (i : Fin k) (y : α) :
    List.ofFn (Function.update a i y) = List.ofFn (fun t : Fin i.1 ↦ a ⟨t.1, by omega⟩) ++
      [y] ++ List.ofFn (fun t : Fin (k - 1 - i.1) ↦ a ⟨i.1 + 1 + t.1, by omega⟩) :=
  ofFn_subst_split _ i y _ _ (Function.update_self i y a)
    (fun j h ↦ Function.update_of_ne (Fin.ne_of_val_ne (by omega)) _ _) fun j h ↦ by
      rw [Function.update_of_ne (Fin.ne_of_val_ne (by omega))]; congr 1
      exact Fin.ext (by dsimp; omega)

private lemma haddList_ofFn_assocEval {H : Type*} [AddCanonicalHypergroup H] {m : ℕ}
    (x : Fin (2 * m - 1) → H) (i : Fin m) :
    NAryHyperop.assocEval (fun v : Fin m → H ↦ haddList (List.ofFn v)) x i =
      haddList (List.ofFn x) := by
  ext z; rw [NAryHyperop.mem_assocEval_iff, ofFn_slice_split x i, haddList_append, haddList_append]
  simp only [ofFn_outerTuple_split, haddList_append, haddList_singleton, mem_haddSet_iff,
    Set.mem_singleton_iff]
  exact ⟨fun ⟨w, hw, a, ⟨b, hb, c, hcw, hba⟩, d, hd, hz⟩ ↦
      ⟨a, ⟨b, hb, c, hcw ▸ hw, hba⟩, d, hd, hz⟩,
    fun ⟨a, ⟨b, hb, w, hw, hba⟩, d, hd, hz⟩ ↦ ⟨w, hw, a, ⟨b, hb, w, rfl, hba⟩, d, hd, hz⟩⟩

private lemma haddList_replicate_zero {H : Type*} [AddCanonicalHypergroup H] :
    ∀ k : ℕ, haddList (List.replicate k (0 : H)) = {0}
  | 0 => by simp
  | k + 1 => by simp [List.replicate_succ, Polygroup.haddList_cons, haddList_replicate_zero k]

private lemma list_ofFn_oneSlot {α : Type*} {m : ℕ} (hm : 1 ≤ m) (z x : α) :
    List.ofFn (NAry.oneSlot m z x) = z :: List.replicate (m - 1) x :=
  List.ext_getElem (by simp; omega) fun idx _ _ ↦ by cases idx <;> simp [NAry.oneSlot_apply]

private lemma list_ofFn_pair {α : Type*} {k : ℕ} (hk : 2 ≤ k) (x y e : α) :
    List.ofFn (NAryTuple.pair hk x y e) = x :: y :: List.replicate (k - 2) e :=
  List.ext_getElem (by simp; omega) fun idx _ _ ↦ by match idx with | 0 | 1 | _ + 2 => simp

private lemma haddList_ofFn_single {H : Type*} [AddCanonicalHypergroup H] {m : ℕ}
    (hm : 2 ≤ m) (x : H) : haddList (List.ofFn (NAryTuple.single hm x 0)) = {x} := by
  rw [← oneSlot_eq_single, list_ofFn_oneSlot (by omega), Polygroup.haddList_cons,
    haddList_replicate_zero]; simp

private lemma haddList_ofFn_pair {H : Type*} [AddCanonicalHypergroup H] {m : ℕ}
    (hm : 2 ≤ m) (x y : H) :
    haddList (List.ofFn (NAryTuple.pair hm x y 0)) = HyperAdd.hadd x y := by
  rw [list_ofFn_pair, Polygroup.haddList_cons, Polygroup.haddList_cons, haddList_replicate_zero]
  simp

/-- Constructs a (possibly non-commutative) `NAryHyperstructure.KrasnerNAryHyperring R m n`
from any binary `KrasnerHyperring R` via `haddList (List.ofFn v)` and `(List.ofFn v).prod`. -/
@[instance_reducible] def krasnerNAryHyperringOfKrasnerHyperring (R : Type*) [KrasnerHyperring R]
    {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) : KrasnerNAryHyperring R m n :=
  let haddInst : HasNAryHyperAdd R m := ⟨fun v ↦ haddList (List.ofFn v)⟩
  let mulInst : HasNAryMul R n := ⟨fun v ↦ (List.ofFn v).prod⟩
  let hcanon := @NAryHyperstructure.CanonicalNAryHypergroup.mkOfAxioms R m haddInst _ _ hm
    (NAryHyperop.isTotal_iff.mpr fun _ ↦ haddList_nonempty _)
    (NAryHyperop.isAssoc_iff.mpr fun x i j ↦
      (haddList_ofFn_assocEval x i).trans (haddList_ofFn_assocEval x j).symm)
    (NAryHyperop.isComm_iff.mpr fun σ x ↦ haddList_ofFn_comp_perm σ x)
    (fun x ↦ haddList_ofFn_single hm x)
    (fun x ↦ by
      change (0 : R) ∈ haddList (List.ofFn (NAryTuple.pair hm x (-x) 0))
      rw [haddList_ofFn_pair]; exact Polygroup.zero_mem_hadd_neg x)
    (fun {x y} h ↦ by
      change (0 : R) ∈ haddList (List.ofFn (NAryTuple.pair hm x y 0)) at h
      rw [haddList_ofFn_pair] at h; exact Polygroup.zero_mem_hadd_iff.mp h)
    (fun {x v} i hx ↦ by
      change x ∈ haddList (List.ofFn v) at hx
      change v i ∈ haddList (List.ofFn (Function.update (fun j ↦ -v j) i x))
      let σ : Equiv.Perm (Fin m) := Equiv.swap ⟨0, by omega⟩ i
      rw [← haddList_ofFn_comp_perm σ v] at hx; rw [← haddList_ofFn_comp_perm σ]
      rw [show List.ofFn (v ∘ σ) =
          v i :: List.ofFn (fun k : Fin (m - 1) ↦ v (σ ⟨k.1 + 1, by omega⟩)) from
        List.ext_getElem (by simp; omega) fun idx _ _ ↦ by cases idx <;> simp [σ],
        Polygroup.haddList_cons, mem_haddLeft_iff] at hx
      rcases hx with ⟨s, hs, hxs⟩
      rw [show List.ofFn (Function.update (fun j ↦ -v j) i x ∘ σ) =
          x :: List.ofFn (fun k : Fin (m - 1) ↦ -v (σ ⟨k.1 + 1, by omega⟩)) from
        List.ext_getElem (by simp; omega) fun idx h₁ _ ↦ by
          cases idx with | zero => simp [σ] | succ j =>
            have hne : σ ⟨j + 1, by simpa using h₁⟩ ≠ i := fun h ↦ by
              simpa using congrArg Fin.val (σ.injective (h.trans (Equiv.swap_apply_left _ i).symm))
            simp [hne],
        Polygroup.haddList_cons, mem_haddLeft_iff]
      refine ⟨-s, ?_, (Polygroup.mem_hadd_rev hxs).1⟩
      rw [show List.ofFn (fun k : Fin (m - 1) ↦ -v (σ ⟨k.1 + 1, by omega⟩)) =
        (List.ofFn (fun k : Fin (m - 1) ↦ v (σ ⟨k.1 + 1, by omega⟩))).map (- ·) by
        rw [List.map_ofFn]; rfl, ← AddCanonicalHypergroup.image_neg_haddList]
      exact ⟨s, hs, rfl⟩)
  { toCanonicalNAryHypergroup := hcanon, toHasNAryMul := mulInst, two_le_mul := hn
    mulN_assoc := NAryOp.isAssoc_iff.mpr fun x i j ↦ by
      have hval : ∀ a : Fin n,
          (List.ofFn (NAryTuple.outerTuple x a (List.ofFn (NAryTuple.innerSlice x a)).prod)).prod =
            (List.ofFn x).prod := fun a ↦ by
        rw [ofFn_outerTuple_split, List.prod_append, List.prod_append, List.prod_cons,
          List.prod_nil, mul_one]
        conv_rhs => rw [ofFn_slice_split x a, List.prod_append, List.prod_append]
      exact (hval i).trans (hval j).symm
    mulN_haddN := NAryHyperop.isDistributive_iff.mpr fun i a x ↦ by
      let L₁ := List.ofFn (fun t : Fin i.1 ↦ a ⟨t.1, by omega⟩)
      let L₃ := List.ofFn (fun t : Fin (n - 1 - i.1) ↦ a ⟨i.1 + 1 + t.1, by omega⟩)
      have hprod : ∀ y : R, (List.ofFn (Function.update a i y)).prod = L₁.prod * y * L₃.prod :=
        fun y ↦ by rw [ofFn_update_split a i y]; simp [L₁, L₃, mul_assoc]
      change (fun y ↦ (List.ofFn (Function.update a i y)).prod) '' haddList (List.ofFn x) =
        haddList (List.ofFn fun j ↦ (List.ofFn (Function.update a i (x j))).prod)
      simp_rw [hprod]
      rw [show (fun y : R ↦ L₁.prod * y * L₃.prod) = (· * L₃.prod) ∘ (L₁.prod * ·) from rfl,
        Set.image_comp, NonUnitalKrasnerHyperring.image_mul_left_haddList,
        NonUnitalKrasnerHyperring.image_mul_right_haddList, List.map_map, ← List.ofFn_comp']; rfl
    mulN_zero := NAryOp.isZero_iff.mpr fun i x ↦ by
      change (List.ofFn (Function.update x i 0)).prod = 0; rw [ofFn_update_split x i 0]; simp
    mulN_one := NAryOp.isScalarId_iff.mpr fun i x ↦ by
      change (List.ofFn (Function.update (fun _ ↦ (1 : R)) i x)).prod = x
      rw [ofFn_update_split _ i x]; simp }

/-- Evaluation of `haddN` in `krasnerNAryHyperringOfKrasnerHyperring`. -/
@[simp] theorem krasnerNAryHyperringOfKrasnerHyperring_haddN (R : Type*) [KrasnerHyperring R]
    {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) (v : Fin m → R) :
    @HasNAryHyperAdd.haddN R m
      (krasnerNAryHyperringOfKrasnerHyperring R hm hn).toHasNAryHyperAdd v =
      haddList (List.ofFn v) := by rfl

/-- Evaluation of `mulN` in `krasnerNAryHyperringOfKrasnerHyperring`. -/
@[simp] theorem krasnerNAryHyperringOfKrasnerHyperring_mulN (R : Type*) [KrasnerHyperring R]
    {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) (v : Fin n → R) :
    @HasNAryMul.mulN R n
      (krasnerNAryHyperringOfKrasnerHyperring R hm hn).toHasNAryMul v = (List.ofFn v).prod := by
  rfl

@[instance_reducible] private def commKrasnerNAryHyperringOfCommKrasnerHyperring
    (R : Type*) [CommKrasnerHyperring R] {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) :
    CommKrasnerNAryHyperring R m n :=
  { krasnerNAryHyperringOfKrasnerHyperring R hm hn with
    mulN_comm := NAryOp.isComm_iff.mpr fun σ v ↦ (list_ofFn_comp_perm σ v).prod_eq }

private lemma mulN_pair_one_eq_mul_of_krasnerHyperring {R : Type*} [KrasnerHyperring R]
    {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) (x y : R) :
    @HasNAryMul.mulN R n (krasnerNAryHyperringOfKrasnerHyperring R hm hn).toHasNAryMul
      (NAryTuple.pair hn x y 1) = x * y := by
  rw [krasnerNAryHyperringOfKrasnerHyperring_mulN, list_ofFn_pair]; simp

/-- Every normal `N : Subgroup Dˣ` of a division ring `D` satisfies `IsNormalUnitSubgroup N`. -/
theorem divisionRing_isNormalUnitSubgroup_of_normal (D : Type*) [DivisionRing D]
    (N : Subgroup Dˣ) [N.Normal] : IsNormalUnitSubgroup N := ⟨fun x {u} hu ↦ by
  by_cases hx : x = 0
  · subst hx; exact ⟨⟨u, hu, by simp⟩, ⟨u, hu, by simp⟩⟩
  · let ux : Dˣ := Units.mk0 x hx
    exact ⟨⟨ux⁻¹ * u * ux, Subgroup.Normal.conj_mem' inferInstance u hu ux,
        by simp [ux, mul_assoc, hx]⟩,
      ⟨ux * u * ux⁻¹, Subgroup.Normal.conj_mem u hu ux, by simp [ux, mul_assoc, hx]⟩⟩⟩

/-- Every nonzero element of `D` maps to `1` in `KrasnerQuotient (⊤ : Subgroup Dˣ)`. -/
theorem krasnerQuotient_divisionRing_top_mk_eq_one_of_ne_zero {D : Type*} [DivisionRing D]
    {x : D} (hx : x ≠ 0) : KrasnerQuotient.mk (⊤ : Subgroup Dˣ) x = 1 := by
  rw [← KrasnerQuotient.mk_one (⊤ : Subgroup Dˣ), eq_comm, KrasnerQuotient.mk_eq_mk_iff]
  exact ⟨Units.mk0 x hx, Subgroup.mem_top _, (one_mul x).symm⟩

/-- Every element of `KrasnerQuotient (⊤ : Subgroup Dˣ)` is `0` or `1`. -/
theorem krasnerQuotient_divisionRing_top_eq_zero_or_one {D : Type*} [DivisionRing D]
    (q : KrasnerQuotient (⊤ : Subgroup Dˣ)) : q = 0 ∨ q = 1 :=
  KrasnerQuotient.ind (fun x ↦ (Classical.em (x = 0)).elim
    (fun hx ↦ .inl (hx ▸ KrasnerQuotient.mk_zero _))
    (fun hx ↦ .inr (krasnerQuotient_divisionRing_top_mk_eq_one_of_ne_zero hx))) q

/-- Over a division ring `D`, negation on `KrasnerQuotient (⊤ : Subgroup Dˣ)` is the identity. -/
@[simp, grind =] theorem krasnerQuotient_divisionRing_top_neg_eq_self {D : Type*}
    [DivisionRing D] (q : KrasnerQuotient (⊤ : Subgroup Dˣ)) : -q = q := by
  rcases krasnerQuotient_divisionRing_top_eq_zero_or_one q with rfl | rfl
  · exact Polygroup.neg_zero
  · rw [← KrasnerQuotient.mk_one (⊤ : Subgroup Dˣ), KrasnerQuotient.neg_mk]
    exact krasnerQuotient_divisionRing_top_mk_eq_one_of_ne_zero (neg_ne_zero.mpr one_ne_zero)

/-- Over `D` with `1 + 1 ≠ 0`, `1 + 1 = {0, 1}` in `KrasnerQuotient (⊤ : Subgroup Dˣ)`. -/
theorem krasnerQuotient_divisionRing_top_hadd_one_one {D : Type*} [DivisionRing D]
    (h2 : (1 : D) + 1 ≠ 0) : HyperAdd.hadd (1 : KrasnerQuotient (⊤ : Subgroup Dˣ)) 1 = {0, 1} := by
  refine Set.Subset.antisymm
    (fun q _ ↦ by simpa using krasnerQuotient_divisionRing_top_eq_zero_or_one q) ?_
  rintro q (rfl | rfl)
  · simpa only [krasnerQuotient_divisionRing_top_neg_eq_self] using
      Polygroup.zero_mem_hadd_neg (1 : KrasnerQuotient (⊤ : Subgroup Dˣ))
  · have hmem := KrasnerQuotient.mk_add_mem_hadd (⊤ : Subgroup Dˣ) (1 : D) 1
    rwa [krasnerQuotient_divisionRing_top_mk_eq_one_of_ne_zero h2, KrasnerQuotient.mk_one] at hmem

/-- `KrasnerQuotient (⊤ : Subgroup Dˣ)` forms a two-element `CommKrasnerHyperring`. -/
@[instance_reducible] noncomputable def krasnerQuotientDivisionRingTopCommKrasnerHyperring
    (D : Type*) [DivisionRing D] : CommKrasnerHyperring (KrasnerQuotient (⊤ : Subgroup Dˣ)) :=
  let _ := divisionRing_isNormalUnitSubgroup_of_normal D (⊤ : Subgroup Dˣ)
  { KrasnerQuotient.instKrasnerHyperring (⊤ : Subgroup Dˣ) with
    mul_comm := fun q₁ q₂ ↦ by
      rcases krasnerQuotient_divisionRing_top_eq_zero_or_one q₁ with rfl | rfl <;>
        rcases krasnerQuotient_divisionRing_top_eq_zero_or_one q₂ with rfl | rfl <;> simp }

/-- Over a division ring `D` and normal subgroup `N : Subgroup Dˣ`, `KrasnerQuotient N`
carries a `NAryHyperstructure.KrasnerNAryHyperring` structure for all `2 ≤ m` and `2 ≤ n`. -/
@[instance_reducible] noncomputable def krasnerQuotientDivisionRingUnitGroup (D : Type*)
    [DivisionRing D] (N : Subgroup Dˣ) [N.Normal] {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) :
    KrasnerNAryHyperring (KrasnerQuotient N) m n :=
  let _ := divisionRing_isNormalUnitSubgroup_of_normal D N
  let _ := KrasnerQuotient.instKrasnerHyperring N
  krasnerNAryHyperringOfKrasnerHyperring (KrasnerQuotient N) hm hn

/-- Over any division ring `D` and normal subgroup `N : Subgroup Dˣ`, `N` satisfies
`IsNormalUnitSubgroup N` and `KrasnerQuotient N` carries a `KrasnerNAryHyperring` structure
with `haddList` hyperaddition and list-product multiplication for all `2 ≤ m` and `2 ≤ n`. -/
theorem krasnerQuotient_divisionRing_unitGroup (D : Type*) [DivisionRing D]
    (N : Subgroup Dˣ) [N.Normal] {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) :
    let _ := divisionRing_isNormalUnitSubgroup_of_normal D N
    IsNormalUnitSubgroup N ∧ ∃ hK : KrasnerNAryHyperring (KrasnerQuotient N) m n,
      (∀ v : Fin m → KrasnerQuotient N,
        @HasNAryHyperAdd.haddN _ m hK.toHasNAryHyperAdd v = haddList (List.ofFn v)) ∧
      (∀ v : Fin n → KrasnerQuotient N,
        @HasNAryMul.mulN _ n hK.toHasNAryMul v = (List.ofFn v).prod) := by
  let _ := divisionRing_isNormalUnitSubgroup_of_normal D N
  exact ⟨inferInstance, krasnerQuotientDivisionRingUnitGroup D N hm hn, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- For `N = ⊤` over a division ring `D`, `KrasnerQuotient (⊤ : Subgroup Dˣ)` carries
`NAryHyperstructure.CommKrasnerNAryHyperring` for all `2 ≤ m` and `2 ≤ n`. -/
@[instance_reducible] noncomputable def krasnerQuotientDivisionRingTopCommKrasnerNAryHyperring
    (D : Type*) [DivisionRing D] {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) :
    CommKrasnerNAryHyperring (KrasnerQuotient (⊤ : Subgroup Dˣ)) m n :=
  let _ := krasnerQuotientDivisionRingTopCommKrasnerHyperring D
  NAryHyperstructure.ofCommKrasnerHyperring hm hn

/-- For `N = ⊤` over a division ring `D`, `KrasnerQuotient (⊤ : Subgroup Dˣ)` carries
`_root_.CommKrasnerMNHyperring` in arity `(2, n)` for all `2 ≤ n`. -/
@[instance_reducible] noncomputable def krasnerQuotientDivisionRingTopCommKrasnerMNHyperringTwo
    (D : Type*) [DivisionRing D] {n : ℕ} (hn : 2 ≤ n) :
    _root_.CommKrasnerMNHyperring (KrasnerQuotient (⊤ : Subgroup Dˣ)) 2 n :=
  let _ := krasnerQuotientDivisionRingTopCommKrasnerHyperring D
  CommKrasnerHyperring.toCommKrasnerMNHyperring (KrasnerQuotient (⊤ : Subgroup Dˣ)) hn

private lemma haddList_replicate_one_top_divisionRing {D : Type*} [DivisionRing D]
    (h2 : (1 : D) + 1 ≠ 0) : ∀ k : ℕ, 2 ≤ k →
      haddList (List.replicate k (1 : KrasnerQuotient (⊤ : Subgroup Dˣ))) = {0, 1}
  | 0, hk | 1, hk => by omega
  | 2, _ => by simp [krasnerQuotient_divisionRing_top_hadd_one_one h2]
  | k + 3, _ => by
    rw [List.replicate_succ, Polygroup.haddList_cons,
      haddList_replicate_one_top_divisionRing h2 (k + 2) (by omega)]
    ext q; simp only [mem_haddLeft_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨fun _ ↦ krasnerQuotient_divisionRing_top_eq_zero_or_one q, by
      rintro (rfl | rfl)
      · exact ⟨1, .inr rfl, by rw [krasnerQuotient_divisionRing_top_hadd_one_one h2]; simp⟩
      · exact ⟨0, .inl rfl, by simp⟩⟩

/-- Over a division ring `D` with `1 + 1 ≠ 0`, `KrasnerQuotient (⊤ : Subgroup Dˣ)`
carries `_root_.CommKrasnerMNHyperring` for arbitrary `2 ≤ m` and `2 ≤ n`. -/
@[instance_reducible] noncomputable def krasnerQuotientDivisionRingTopCommKrasnerMNHyperring
    (D : Type*) [DivisionRing D] (h2 : (1 : D) + 1 ≠ 0) {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) :
    _root_.CommKrasnerMNHyperring (KrasnerQuotient (⊤ : Subgroup Dˣ)) m n :=
  let _ := krasnerQuotientDivisionRingTopCommKrasnerHyperring D
  let _ := commKrasnerNAryHyperringOfCommKrasnerHyperring (KrasnerQuotient (⊤ : Subgroup Dˣ)) hm hn
  commKrasnerNAryHyperringToCommKrasnerMNHyperring (KrasnerQuotient (⊤ : Subgroup Dˣ)) fun e he ↦
    (krasnerQuotient_divisionRing_top_eq_zero_or_one e).elim _root_.id fun he1 ↦ by
      have h0 := he 0; subst he1
      change haddList (List.ofFn (NAry.oneSlot m (0 : KrasnerQuotient (⊤ : Subgroup Dˣ)) 1)) =
        {0} at h0
      rw [list_ofFn_oneSlot (by omega), Polygroup.haddList_cons] at h0
      rcases eq_or_lt_of_le hm with rfl | _
      · simp at h0
      · rw [haddList_replicate_one_top_divisionRing h2 (m - 1) (by omega)] at h0
        have hmem : (1 : KrasnerQuotient (⊤ : Subgroup Dˣ)) ∈ haddLeft 0 {0, 1} :=
          mem_haddLeft_iff.mpr ⟨1, .inr rfl, by simp⟩
        rw [h0] at hmem; exact Set.mem_singleton_iff.mp hmem

/-- `hadd` in `krasnerQuotientDivisionRingTopCommKrasnerMNHyperring` evaluates via `haddList`. -/
theorem krasnerQuotientDivisionRingTopCommKrasnerMNHyperring_hadd
    (D : Type*) [DivisionRing D] (h2 : (1 : D) + 1 ≠ 0) {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    (v : Fin m → KrasnerQuotient (⊤ : Subgroup Dˣ)) :
    @NAryHyperAdd.hadd (KrasnerQuotient (⊤ : Subgroup Dˣ)) m
      (krasnerQuotientDivisionRingTopCommKrasnerMNHyperring D h2 hm hn).toNAryHyperAdd v =
      haddList (List.ofFn v) := by rfl

/-- `hmul` in `krasnerQuotientDivisionRingTopCommKrasnerMNHyperring` evaluates via `∏ i, v i`. -/
theorem krasnerQuotientDivisionRingTopCommKrasnerMNHyperring_hmul
    (D : Type*) [DivisionRing D] (h2 : (1 : D) + 1 ≠ 0) {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    (v : Fin n → KrasnerQuotient (⊤ : Subgroup Dˣ)) :
    let _ := krasnerQuotientDivisionRingTopCommKrasnerHyperring D
    @CommKrasnerMNHyperring.hmul (KrasnerQuotient (⊤ : Subgroup Dˣ)) m n
      (krasnerQuotientDivisionRingTopCommKrasnerMNHyperring D h2 hm hn) v =
        ∏ i : Fin n, v i := by
  let _ := krasnerQuotientDivisionRingTopCommKrasnerHyperring D; exact List.prod_ofFn

/-- Scalar matrix unit subgroup inside `(Matrix ι ι R)ˣ` induced by `H : Subgroup Rˣ`. -/
def scalarMatrixUnitSubgroup (ι : Type*) {R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (H : Subgroup Rˣ) : Subgroup (Matrix ι ι R)ˣ :=
  H.map (Units.map (Matrix.scalar ι : R →+* Matrix ι ι R).toMonoidHom)

/-- Membership characterization for `scalarMatrixUnitSubgroup`. -/
@[simp, grind =] theorem mem_scalarMatrixUnitSubgroup_iff (ι : Type*) {R : Type*}
    [Fintype ι] [DecidableEq ι] [CommRing R] (H : Subgroup Rˣ) (U : (Matrix ι ι R)ˣ) :
    U ∈ scalarMatrixUnitSubgroup ι H ↔
      ∃ u ∈ H, Matrix.scalar ι (u : R) = (U : Matrix ι ι R) := by
  simp only [scalarMatrixUnitSubgroup, Subgroup.mem_map, Units.ext_iff, Units.coe_map,
    RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass]

/-- Every `scalarMatrixUnitSubgroup ι H` satisfies `IsNormalUnitSubgroup`. -/
theorem scalarMatrixUnitSubgroup_isNormal (ι : Type*) {R : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] (H : Subgroup Rˣ) : IsNormalUnitSubgroup (scalarMatrixUnitSubgroup ι H) := by
  rw [isNormalUnitSubgroup_iff]; intro M U hU
  rcases (mem_scalarMatrixUnitSubgroup_iff ι H U).mp hU with ⟨u, -, hu⟩
  have hcomm : (U : Matrix ι ι R) * M = M * (U : Matrix ι ι R) := by
    rw [← hu]; exact Matrix.scalar_comm (u : R) (fun r' ↦ mul_comm (u : R) r') M
  exact ⟨⟨U, hU, hcomm⟩, ⟨U, hU, hcomm.symm⟩⟩

/-- `KrasnerQuotient (scalarMatrixUnitSubgroup ι H)` carries `KrasnerNAryHyperring`. -/
@[instance_reducible] noncomputable def krasnerQuotientMatrixRingNAryHyperring (ι : Type*)
    {R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R] (H : Subgroup Rˣ)
    {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) :
    KrasnerNAryHyperring (KrasnerQuotient (scalarMatrixUnitSubgroup ι H)) m n :=
  let _ := scalarMatrixUnitSubgroup_isNormal ι H
  let _ := KrasnerQuotient.instKrasnerHyperring (scalarMatrixUnitSubgroup ι H)
  krasnerNAryHyperringOfKrasnerHyperring (KrasnerQuotient (scalarMatrixUnitSubgroup ι H)) hm hn

/-- Diagonal scalar unit subgroup inside `(ι → R)ˣ` induced by `H : Subgroup Rˣ`. -/
def diagonalScalarUnitSubgroup (ι : Type*) {R : Type*} [CommRing R] (H : Subgroup Rˣ) :
    Subgroup (ι → R)ˣ := H.map (Units.map (Pi.constRingHom ι R).toMonoidHom)

/-- Membership characterization for `diagonalScalarUnitSubgroup`. -/
@[simp, grind =] theorem mem_diagonalScalarUnitSubgroup_iff (ι : Type*) {R : Type*}
    [CommRing R] (H : Subgroup Rˣ) (U : (ι → R)ˣ) :
    U ∈ diagonalScalarUnitSubgroup ι H ↔ ∃ u ∈ H, (fun _ : ι ↦ (u : R)) = (U : ι → R) := by
  simp only [diagonalScalarUnitSubgroup, Subgroup.mem_map, Units.ext_iff, Units.coe_map,
    RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass]; rfl

/-- Every quotient `KrasnerQuotient K` of `ι → R` carries `CommKrasnerNAryHyperring`. -/
@[instance_reducible] noncomputable def diagonalQuotientCommKrasnerNAryHyperring (ι : Type*)
    {R : Type*} [CommRing R] (K : Subgroup (ι → R)ˣ) {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) :
    CommKrasnerNAryHyperring (KrasnerQuotient K) m n :=
  NAryHyperstructure.ofCommKrasnerHyperring hm hn

/-- Every quotient `KrasnerQuotient K` of `ι → R` carries `CommKrasnerMNHyperring` in `(2, n)`. -/
@[instance_reducible] noncomputable def diagonalQuotientCommKrasnerMNHyperringTwo (ι : Type*)
    {R : Type*} [CommRing R] (K : Subgroup (ι → R)ˣ) {n : ℕ} (hn : 2 ≤ n) :
    _root_.CommKrasnerMNHyperring (KrasnerQuotient K) 2 n :=
  CommKrasnerHyperring.toCommKrasnerMNHyperring (KrasnerQuotient K) hn

private lemma nsmul_mem_haddList_replicate {A : Type*} [Ring A] (N : Subgroup Aˣ) (x : A) :
    ∀ k : ℕ, 1 ≤ k →
      KrasnerQuotient.mk N (k • x) ∈ haddList (List.replicate k (KrasnerQuotient.mk N x))
  | 0, hk => by omega
  | 1, _ => by simp
  | k + 2, _ => by
    rw [List.replicate_succ, Polygroup.haddList_cons, mem_haddLeft_iff]
    exact ⟨KrasnerQuotient.mk N ((k + 1) • x), nsmul_mem_haddList_replicate N x (k + 1) (by omega),
      by rw [succ_nsmul' x (k + 1)]; exact KrasnerQuotient.mk_add_mem_hadd N x ((k + 1) • x)⟩

/-- Over an additively torsion-free commutative ring `A`, `KrasnerQuotient N` carries
`_root_.CommKrasnerMNHyperring` for all `2 ≤ m` and `2 ≤ n`. -/
@[instance_reducible] noncomputable def krasnerQuotientCommKrasnerMNHyperringOfTorsionFree
    (A : Type*) [CommRing A] [IsAddTorsionFree A] (N : Subgroup Aˣ) {m n : ℕ} (hm : 2 ≤ m)
    (hn : 2 ≤ n) : _root_.CommKrasnerMNHyperring (KrasnerQuotient N) m n :=
  let _ := commKrasnerNAryHyperringOfCommKrasnerHyperring (KrasnerQuotient N) hm hn
  commKrasnerNAryHyperringToCommKrasnerMNHyperring (KrasnerQuotient N) fun e he ↦ by
    obtain ⟨a, rfl⟩ := KrasnerQuotient.mk_surjective N e
    have h0 := he 0
    change haddList (List.ofFn (NAry.oneSlot m 0 (KrasnerQuotient.mk N a))) = {0} at h0
    rw [list_ofFn_oneSlot (by omega), Polygroup.haddList_cons] at h0
    have hmem : KrasnerQuotient.mk N ((m - 1) • a) ∈ haddLeft (0 : KrasnerQuotient N)
        (haddList (List.replicate (m - 1) (KrasnerQuotient.mk N a))) :=
      mem_haddLeft_iff.mpr ⟨_, nsmul_mem_haddList_replicate N a (m - 1) (by omega), by simp⟩
    rw [h0, Set.mem_singleton_iff, KrasnerQuotient.mk_eq_zero_iff] at hmem
    simp [IsAddTorsionFree.eq_of_nsmul_eq_nsmul_of_addCommute (n := m - 1) (by omega)
      (AddCommute.all a 0) (by simpa using hmem)]

/-- Over an additively torsion-free commutative ring `R`, `KrasnerQuotient K` on `ι → R` carries
`_root_.CommKrasnerMNHyperring` for all `2 ≤ m` and `2 ≤ n`. -/
@[instance_reducible] noncomputable def diagonalQuotientCommKrasnerMNHyperring (ι : Type*)
    {R : Type*} [CommRing R] [IsAddTorsionFree R] (K : Subgroup (ι → R)ˣ) {m n : ℕ} (hm : 2 ≤ m)
    (hn : 2 ≤ n) : _root_.CommKrasnerMNHyperring (KrasnerQuotient K) m n :=
  krasnerQuotientCommKrasnerMNHyperringOfTorsionFree (ι → R) K hm hn

private lemma krasnerHom_map_finset_prod {R S : Type*} [CommRing R] [Ring S]
    (H : Subgroup Rˣ) (N : Subgroup Sˣ) [IsNormalUnitSubgroup N]
    (φ : KrasnerHom (KrasnerQuotient H) (KrasnerQuotient N)) (h1 : φ 1 = 1) :
    ∀ (k : ℕ) (w : Fin k → KrasnerQuotient H), φ (∏ i : Fin k, w i) = (List.ofFn (φ ∘ w)).prod
  | 0, _ => by simp [h1]
  | k + 1, w => by
    rw [Fin.prod_univ_succ, List.ofFn_succ, List.prod_cons, φ.map_mul,
      krasnerHom_map_finset_prod H N φ h1 k (fun i ↦ w i.succ)]; rfl

private noncomputable def krasnerHomOfRingHomSurjUnits {A B : Type*} [Ring A] [Ring B]
    (φ : A →+* B) (H : Subgroup Aˣ) [IsNormalUnitSubgroup H] (N : Subgroup Bˣ)
    [IsNormalUnitSubgroup N] (hmap : ∀ u ∈ H, ∃ U ∈ N, φ (u : A) = (U : B))
    (hback : ∀ U ∈ N, ∃ u ∈ H, φ (u : A) = (U : B)) :
    KrasnerHom (KrasnerQuotient H) (KrasnerQuotient N) :=
  let f : KrasnerQuotient H → KrasnerQuotient N :=
    Quotient.lift (fun a : A ↦ KrasnerQuotient.mk N (φ a)) fun _ _ ⟨u, hu, ha⟩ ↦
      let ⟨U, hU, hφu⟩ := hmap u hu; Quotient.sound ⟨U, hU, by rw [ha, map_mul, hφu]⟩
  { toFun := f, map_zero' := by change KrasnerQuotient.mk N (φ 0) = 0; simp
    image_hadd' := KrasnerQuotient.ind₂ fun a₁ a₂ ↦ by
      have hf : ∀ a, f (KrasnerQuotient.mk H a) = KrasnerQuotient.mk N (φ a) := fun _ ↦ rfl
      change f '' HyperAdd.hadd (KrasnerQuotient.mk H a₁) (KrasnerQuotient.mk H a₂) =
        HyperAdd.hadd (f (KrasnerQuotient.mk H a₁)) (f (KrasnerQuotient.mk H a₂))
      rw [hf, hf]; ext q; refine KrasnerQuotient.ind (fun b ↦ ?_) q
      simp only [Set.mem_image, KrasnerQuotient.mem_hadd_mk_iff]
      refine ⟨fun ⟨q₀, hq₀, hqb⟩ ↦ ?_, fun ⟨U₁, hU₁, U₂, hU₂, hb⟩ ↦ ?_⟩
      · revert hq₀ hqb; refine KrasnerQuotient.ind (fun a ⟨u₁, hu₁, u₂, hu₂, ha_eq⟩ hab ↦ ?_) q₀
        rcases KrasnerQuotient.mk_eq_mk_iff.mp ha_eq.symm with ⟨w, hw, haw⟩
        rw [hf] at hab; rcases KrasnerQuotient.mk_eq_mk_iff.mp hab with ⟨W, hW, hb⟩
        rcases hmap u₁ hu₁ with ⟨U₁, hU₁, hφu₁⟩; rcases hmap u₂ hu₂ with ⟨U₂, hU₂, hφu₂⟩
        rcases hmap w hw with ⟨Uw, hUw, hφw⟩
        exact ⟨U₁ * Uw * W, N.mul_mem (N.mul_mem hU₁ hUw) hW, U₂ * Uw * W, N.mul_mem
          (N.mul_mem hU₂ hUw) hW, by simp [hb, haw, hφu₁, hφu₂, hφw, add_mul, mul_assoc]⟩
      · rcases hback U₁ hU₁ with ⟨u₁, hu₁, hφu₁⟩; rcases hback U₂ hU₂ with ⟨u₂, hu₂, hφu₂⟩
        exact ⟨KrasnerQuotient.mk H (a₁ * u₁ + a₂ * u₂), ⟨u₁, hu₁, u₂, hu₂, rfl⟩,
          by simp [hf, hb, hφu₁, hφu₂]⟩
    map_mul' := KrasnerQuotient.ind₂ fun a₁ a₂ ↦ by
      rw [KrasnerQuotient.mk_mul]; change KrasnerQuotient.mk N (φ _) = _; rw [map_mul]; rfl }

/-- `Matrix.diagonalRingHom ι R` lifts to a strong injective unital `KrasnerHom` from
`KrasnerQuotient (diagonalScalarUnitSubgroup ι H)` to
`KrasnerQuotient (scalarMatrixUnitSubgroup ι H)`. -/
noncomputable def diagonalRingHomKrasnerHom (ι : Type*) {R : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] (H : Subgroup Rˣ) :
    let _ := scalarMatrixUnitSubgroup_isNormal ι H
    KrasnerHom (KrasnerQuotient (diagonalScalarUnitSubgroup ι H))
      (KrasnerQuotient (scalarMatrixUnitSubgroup ι H)) :=
  let _ := scalarMatrixUnitSubgroup_isNormal ι H
  have hdiag : ∀ c : Rˣ,
      Matrix.diagonalRingHom ι R (fun _ ↦ (c : R)) = Matrix.scalar ι (c : R) := fun c ↦ by
    ext i j; by_cases hij : i = j <;> simp [Matrix.diagonalRingHom_apply, Matrix.scalar_apply, hij]
  krasnerHomOfRingHomSurjUnits (Matrix.diagonalRingHom ι R)
    (diagonalScalarUnitSubgroup ι H) (scalarMatrixUnitSubgroup ι H)
    (fun u hu ↦ let ⟨c, hc, hcu⟩ := (mem_diagonalScalarUnitSubgroup_iff ι H u).mp hu
      ⟨Units.map (Matrix.scalar ι : R →+* Matrix ι ι R).toMonoidHom c,
        (mem_scalarMatrixUnitSubgroup_iff ι H _).mpr ⟨c, hc, rfl⟩, by rw [← hcu, hdiag]; rfl⟩)
    (fun U hU ↦ let ⟨c, hc, hcU⟩ := (mem_scalarMatrixUnitSubgroup_iff ι H U).mp hU
      ⟨Units.map (Pi.constRingHom ι R).toMonoidHom c,
        (mem_diagonalScalarUnitSubgroup_iff ι H _).mpr ⟨c, hc, rfl⟩, by rw [← hcU, ← hdiag]; rfl⟩)

/-- Evaluation of `diagonalRingHomKrasnerHom` on a coset class. -/
@[simp, grind =] theorem diagonalRingHomKrasnerHom_mk (ι : Type*) {R : Type*}
    [Fintype ι] [DecidableEq ι] [CommRing R] (H : Subgroup Rˣ) (d : ι → R) :
    diagonalRingHomKrasnerHom ι H (KrasnerQuotient.mk (diagonalScalarUnitSubgroup ι H) d) =
      KrasnerQuotient.mk (scalarMatrixUnitSubgroup ι H) (Matrix.diagonalRingHom ι R d) := by rfl

/-- `diagonalRingHomKrasnerHom` maps `1` to `1`. -/
theorem diagonalRingHomKrasnerHom_map_one (ι : Type*) {R : Type*}
    [Fintype ι] [DecidableEq ι] [CommRing R] (H : Subgroup Rˣ) :
    diagonalRingHomKrasnerHom ι H 1 = 1 := by
  rw [← KrasnerQuotient.mk_one _, diagonalRingHomKrasnerHom_mk, map_one]; rfl

/-- `diagonalRingHomKrasnerHom` is injective. -/
theorem diagonalRingHomKrasnerHom_injective (ι : Type*) {R : Type*}
    [Fintype ι] [DecidableEq ι] [CommRing R] (H : Subgroup Rˣ) :
    Function.Injective (diagonalRingHomKrasnerHom ι H) := by
  refine KrasnerQuotient.ind₂ fun d₁ d₂ h ↦ KrasnerQuotient.mk_eq_mk_iff.mpr ?_
  rw [diagonalRingHomKrasnerHom_mk, diagonalRingHomKrasnerHom_mk,
    KrasnerQuotient.mk_eq_mk_iff] at h
  rcases h with ⟨U, hU, hmat⟩
  rcases (mem_scalarMatrixUnitSubgroup_iff ι H U).mp hU with ⟨c, hc, hcU⟩
  refine ⟨Units.map (Pi.constRingHom ι R).toMonoidHom c,
    (mem_diagonalScalarUnitSubgroup_iff ι H _).mpr ⟨c, hc, rfl⟩, funext fun i ↦ ?_⟩
  have hdiag := congrFun (congrFun hmat i) i; rw [← hcU] at hdiag
  simpa [Matrix.diagonalRingHom_apply, Matrix.scalar_apply] using hdiag

/-- `diagonalRingHomKrasnerHom` strongly preserves `haddList (List.ofFn ·)`. -/
theorem diagonalRingHomKrasnerHom_map_haddN (ι : Type*) {R : Type*}
    [Fintype ι] [DecidableEq ι] [CommRing R] (H : Subgroup Rˣ)
    {m : ℕ} (v : Fin m → KrasnerQuotient (diagonalScalarUnitSubgroup ι H)) :
    (diagonalRingHomKrasnerHom ι H) '' haddList (List.ofFn v) =
      haddList (List.ofFn (diagonalRingHomKrasnerHom ι H ∘ v)) := by
  let _ := scalarMatrixUnitSubgroup_isNormal ι H
  rw [(diagonalRingHomKrasnerHom ι H).image_haddList, ← List.ofFn_comp']; rfl

/-- `diagonalRingHomKrasnerHom` preserves `n`-ary multiplication `(List.ofFn ·).prod`. -/
theorem diagonalRingHomKrasnerHom_map_mulN (ι : Type*) {R : Type*}
    [Fintype ι] [DecidableEq ι] [CommRing R] (H : Subgroup Rˣ)
    {n : ℕ} (v : Fin n → KrasnerQuotient (diagonalScalarUnitSubgroup ι H)) :
    let _ := scalarMatrixUnitSubgroup_isNormal ι H
    diagonalRingHomKrasnerHom ι H (∏ i : Fin n, v i) =
      (List.ofFn (diagonalRingHomKrasnerHom ι H ∘ v)).prod := by
  let _ := scalarMatrixUnitSubgroup_isNormal ι H
  exact krasnerHom_map_finset_prod _ _ _ (diagonalRingHomKrasnerHom_map_one ι H) n v

/-- Discrete Krasner hyperring lift of `Matrix.diagonalRingHom ι R`. -/
def diagonalRingHomDiscreteKrasnerHom (ι : Type*) {R : Type*} [Fintype ι] [DecidableEq ι]
    [Semiring R] : KrasnerHom (DiscreteHyper (ι → R)) (DiscreteHyper (Matrix ι ι R)) :=
  (Matrix.diagonalRingHom ι R).toKrasnerHom

/-- Evaluation of `diagonalRingHomDiscreteKrasnerHom`. -/
@[simp, grind =] theorem diagonalRingHomDiscreteKrasnerHom_apply (ι : Type*) {R : Type*}
    [Fintype ι] [DecidableEq ι] [Semiring R] (x : DiscreteHyper (ι → R)) :
    diagonalRingHomDiscreteKrasnerHom ι x = ⟨Matrix.diagonal x.val⟩ := by rfl

/-- Canonical embedding of `KrasnerQuotient H` into
`KrasnerQuotient (diagonalScalarUnitSubgroup ι H)` as an `MNHyperringHom`. -/
noncomputable def scalarDiagonalMNHyperringHom (ι : Type*) {R : Type*}
    [CommRing R] [IsAddTorsionFree R] (H : Subgroup Rˣ) {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) :
    @MNHyperringHom (KrasnerQuotient H) (KrasnerQuotient (diagonalScalarUnitSubgroup ι H)) m n
      (krasnerQuotientCommKrasnerMNHyperringOfTorsionFree R H hm hn)
      (diagonalQuotientCommKrasnerMNHyperring ι (diagonalScalarUnitSubgroup ι H) hm hn) :=
  let K := diagonalScalarUnitSubgroup ι H
  let φ := krasnerHomOfRingHomSurjUnits (Pi.constRingHom ι R) H K
    (fun u hu ↦ ⟨Units.map (Pi.constRingHom ι R).toMonoidHom u,
      (mem_diagonalScalarUnitSubgroup_iff ι H _).mpr ⟨u, hu, rfl⟩, rfl⟩)
    (fun U hU ↦ (mem_diagonalScalarUnitSubgroup_iff ι H U).mp hU)
  @MNHyperringHom.mk _ _ m n (krasnerQuotientCommKrasnerMNHyperringOfTorsionFree R H hm hn)
    (diagonalQuotientCommKrasnerMNHyperring ι K hm hn) φ φ.map_zero rfl
    (fun v ↦ (φ.image_haddList (List.ofFn v)).trans (by rw [← List.ofFn_comp']; rfl))
    (fun v ↦ by
      change φ (List.ofFn v).prod = (List.ofFn (φ ∘ v)).prod
      rw [List.prod_ofFn]; exact krasnerHom_map_finset_prod H K φ rfl n v)

/-- Evaluation of `scalarDiagonalMNHyperringHom` on a coset class. -/
@[simp, grind =] theorem scalarDiagonalMNHyperringHom_mk (ι : Type*) {R : Type*}
    [CommRing R] [IsAddTorsionFree R] (H : Subgroup Rˣ) {m n : ℕ}
    (hm : 2 ≤ m) (hn : 2 ≤ n) (r : R) :
    scalarDiagonalMNHyperringHom ι H hm hn (KrasnerQuotient.mk H r) =
      KrasnerQuotient.mk (diagonalScalarUnitSubgroup ι H) (fun _ ↦ r) := by rfl

end DivisionAndMatrixQuotients

/-! ### Section 5: Multivalued, Quaternionic, and Matrix Ring Witnesses -/

section Witnesses

/-- Nontrivial genuinely multivalued Krasner `(3, 3)`-hyperring witness carrying agreeing
`NAryHyperstructure.CommKrasnerNAryHyperring R 3 3` and `_root_.CommKrasnerMNHyperring R 3 3`. -/
theorem ternaryRingSum_hyperringSilo_witness :
    ∃ (R : Type) (_ : Nontrivial R) (hNAry : CommKrasnerNAryHyperring R 3 3)
      (hMN : CommKrasnerMNHyperring R 3 3),
      @HasNAryHyperAdd.haddN R 3 hNAry.toHasNAryHyperAdd =
        @NAryHyperAdd.hadd R 3 hMN.toNAryHyperAdd ∧
      @HasNAryMul.mulN R 3 hNAry.toHasNAryMul = @CommKrasnerMNHyperring.hmul R 3 3 hMN ∧
      (@HasNAryHyperAdd.haddN R 3 hNAry.toHasNAryHyperAdd
        (fun _ : Fin 3 ↦ (1 : R))).Nontrivial := by
  let R := KrasnerQuotient (⊤ : Subgroup (Quaternion ℚ)ˣ)
  have h2 : (1 : Quaternion ℚ) + 1 ≠ 0 := by intro h; simpa using congrArg QuaternionAlgebra.re h
  let hMN := krasnerQuotientDivisionRingTopCommKrasnerMNHyperring (Quaternion ℚ) h2
    (m := 3) (n := 3) (by decide) (by decide)
  let hNAry := @commKrasnerMNHyperringToCommKrasnerNAryHyperring R 3 3 hMN
  refine ⟨R, inferInstance, hNAry, hMN, rfl, rfl, ?_⟩
  rw [show @HasNAryHyperAdd.haddN R 3 hNAry.toHasNAryHyperAdd (fun _ ↦ 1) = {0, 1} from by
    rw [commKrasnerMNHyperringToCommKrasnerNAryHyperring_haddN,
      krasnerQuotientDivisionRingTopCommKrasnerMNHyperring_hadd, List.ofFn_const]
    exact haddList_replicate_one_top_divisionRing h2 3 (by decide)]
  exact ⟨0, by simp, 1, by simp, fun h ↦ one_ne_zero (KrasnerQuotient.zero_eq_mk_iff.mp h)⟩

/-- Non-commutative normal-unit-subgroup quotient witness over `Quaternion ℚ` with proper
nontrivial normal center `N = Subgroup.center (Quaternion ℚ)ˣ`. -/
theorem exists_quaternion_krasnerQuotient_noncomm_normal {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) :
    ∃ (D : Type) (hD : DivisionRing D) (N : @Subgroup Dˣ (@Units.instGroup D hD.toMonoid)),
      N.Normal ∧ N ≠ ⊥ ∧ N ≠ ⊤ ∧ @IsNormalUnitSubgroup D hD.toRing N ∧
      ∃ hK : KrasnerNAryHyperring (@KrasnerQuotient D hD.toRing N) m n,
        (∃ a b : @KrasnerQuotient D hD.toRing N,
          @HasNAryMul.mulN _ n hK.toHasNAryMul (NAryTuple.pair hn a b 1) ≠
            @HasNAryMul.mulN _ n hK.toHasNAryMul (NAryTuple.pair hn b a 1)) ∧
        (∃ v : Fin m → @KrasnerQuotient D hD.toRing N,
          (@HasNAryHyperAdd.haddN _ m hK.toHasNAryHyperAdd v).Nontrivial) := by
  let N : Subgroup (Quaternion ℚ)ˣ := Subgroup.center _
  let _ := divisionRing_isNormalUnitSubgroup_of_normal (Quaternion ℚ) N
  let _ := KrasnerQuotient.instKrasnerHyperring N
  let hK := krasnerNAryHyperringOfKrasnerHyperring (KrasnerQuotient N) hm hn
  let qI : Quaternion ℚ := ⟨0, 1, 0, 0⟩; let qJ : Quaternion ℚ := ⟨0, 0, 1, 0⟩
  let uI : (Quaternion ℚ)ˣ := Units.mk0 qI fun h ↦ by simpa [qI] using congrArg (·.imI) h
  let uJ : (Quaternion ℚ)ˣ := Units.mk0 qJ fun h ↦ by simpa [qJ] using congrArg (·.imJ) h
  have hcr : ∀ u ∈ N, (u : Quaternion ℚ).imI = 0 ∧ (u : Quaternion ℚ).imJ = 0 ∧
      (u : Quaternion ℚ).imK = 0 := fun u hu ↦ by
    rw [Subgroup.mem_center_iff] at hu
    have h1 := congrArg QuaternionAlgebra.imJ (congrArg Units.val (hu uI))
    have h2 := congrArg QuaternionAlgebra.imK (congrArg Units.val (hu uI))
    have h3 := congrArg QuaternionAlgebra.imK (congrArg Units.val (hu uJ))
    simp only [Units.val_mul, Units.val_mk0, uI, uJ, qI, qJ, QuaternionAlgebra.imJ_mul,
      QuaternionAlgebra.imK_mul] at h1 h2 h3
    exact ⟨by linarith, by linarith, by linarith⟩
  refine ⟨Quaternion ℚ, inferInstance, N, inferInstance, fun hbot ↦ by
    have hre := congrArg QuaternionAlgebra.re (congrArg Units.val (Subgroup.mem_bot.mp
      (hbot ▸ (Subgroup.mem_center_iff.mpr fun _ ↦ by simp) : (-1 : (Quaternion ℚ)ˣ) ∈ ⊥)))
    norm_num at hre, fun htop ↦ by
    have h := congrArg QuaternionAlgebra.imK (congrArg Units.val
      (Subgroup.mem_center_iff.mp (htop ▸ Subgroup.mem_top uI : uI ∈ N) uJ))
    simp [uI, uJ, qI, qJ] at h; norm_num at h, inferInstance, hK, ?_, ?_⟩
  · refine ⟨KrasnerQuotient.mk N ⟨1, 1, 0, 0⟩, KrasnerQuotient.mk N ⟨1, 0, 1, 0⟩, fun hmul ↦ ?_⟩
    rw [mulN_pair_one_eq_mul_of_krasnerHyperring hm hn, mulN_pair_one_eq_mul_of_krasnerHyperring
      hm hn, KrasnerQuotient.mk_mul, KrasnerQuotient.mk_mul, KrasnerQuotient.mk_eq_mk_iff] at hmul
    rcases hmul with ⟨u, hu, heq⟩; obtain ⟨huI, huJ, huK⟩ := hcr u hu
    have hre := congrArg QuaternionAlgebra.re heq; have himK := congrArg QuaternionAlgebra.imK heq
    simp [huI, huJ, huK] at hre himK; linarith
  · refine ⟨NAryTuple.pair hm (KrasnerQuotient.mk N 1) (KrasnerQuotient.mk N qI) 0,
      KrasnerQuotient.mk N (1 + qI), ?_, KrasnerQuotient.mk N (1 - qI), ?_, fun h ↦ ?_⟩
    · change _ ∈ haddList (List.ofFn _); rw [haddList_ofFn_pair]
      exact KrasnerQuotient.mk_add_mem_hadd N 1 qI
    · change _ ∈ haddList (List.ofFn _); rw [haddList_ofFn_pair, KrasnerQuotient.mem_hadd_mk_iff]
      exact ⟨1, N.one_mem, -1, Subgroup.mem_center_iff.mpr fun _ ↦ by simp,
        by simp [sub_eq_add_neg]⟩
    · rcases KrasnerQuotient.mk_eq_mk_iff.mp h with ⟨u, hu, heq⟩; obtain ⟨huI, _, _⟩ := hcr u hu
      have hre := congrArg QuaternionAlgebra.re heq; have himI := congrArg QuaternionAlgebra.imI heq
      simp [qI, huI] at hre himI; linarith

/-- Witness over `Matrix (Fin 2) (Fin 2) ℤ`: `scalarMatrixUnitSubgroup (Fin 2) (⊤ : Subgroup ℤˣ)`
yields a non-commutative `KrasnerNAryHyperring` quotient while the diagonal subalgebra `(Fin 2 → ℤ)`
quotient embeds into it via `diagonalRingHomKrasnerHom` and yields a proper `MNSubhyperring`
pullback along `MNHyperringHom.fst`. -/
theorem exists_matrixRing_krasnerQuotient_noncomm_and_subhyperring {m n : ℕ}
    (hm : 2 ≤ m) (hn : 2 ≤ n) :
    ∃ (ι : Type) (hF : Fintype ι) (hD : DecidableEq ι) (_ : Nontrivial ι)
      (R : Type) (hR : CommRing R) (H : @Subgroup Rˣ (@Units.instGroup R hR.toMonoid))
      (_ : @IsNormalUnitSubgroup (Matrix ι ι R) _ (@scalarMatrixUnitSubgroup ι R hF hD hR H)),
      @scalarMatrixUnitSubgroup ι R hF hD hR H ≠ ⊥ ∧
      @scalarMatrixUnitSubgroup ι R hF hD hR H ≠ ⊤ ∧
      (∃ hMat : KrasnerNAryHyperring
          (KrasnerQuotient (@scalarMatrixUnitSubgroup ι R hF hD hR H)) m n,
        ∃ a b : KrasnerQuotient (@scalarMatrixUnitSubgroup ι R hF hD hR H),
          @HasNAryMul.mulN _ n hMat.toHasNAryMul (NAryTuple.pair hn a b 1) ≠
            @HasNAryMul.mulN _ n hMat.toHasNAryMul (NAryTuple.pair hn b a 1)) ∧
      ∃ (B : Type) (_ : Nontrivial B) (hB : CommKrasnerMNHyperring B m n)
        (hDiag :
          CommKrasnerMNHyperring (KrasnerQuotient (@diagonalScalarUnitSubgroup ι R hR H)) m n)
        (S : @MNSubhyperring (KrasnerQuotient (@diagonalScalarUnitSubgroup ι R hR H)) m n hDiag),
        S ≠ ⊤ ∧
        @MNSubhyperring.comap (KrasnerQuotient (@diagonalScalarUnitSubgroup ι R hR H) × B) m n
            (@instCommKrasnerMNHyperringProd _ _ m n hDiag hB)
            (KrasnerQuotient (@diagonalScalarUnitSubgroup ι R hR H))
            hDiag (@MNHyperringHom.fst _ _ m n hDiag hB) S ≠ ⊤ ∧
        Function.Injective (@diagonalRingHomKrasnerHom ι R hF hD hR H) := by
  let N := scalarMatrixUnitSubgroup (Fin 2) (⊤ : Subgroup ℤˣ)
  let K := diagonalScalarUnitSubgroup (Fin 2) (⊤ : Subgroup ℤˣ)
  let hN := scalarMatrixUnitSubgroup_isNormal (Fin 2) (⊤ : Subgroup ℤˣ)
  let _ := KrasnerQuotient.instKrasnerHyperring N
  let e01 : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
  let e10 : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then 1 else 0
  let hZ := krasnerQuotientCommKrasnerMNHyperringOfTorsionFree ℤ (⊤ : Subgroup ℤˣ) hm hn
  let hDiag := diagonalQuotientCommKrasnerMNHyperring (Fin 2) K hm hn
  let B := KrasnerQuotient (⊤ : Subgroup ℚˣ); let vec : Fin 2 → ℤ := fun i ↦ if i = 0 then 1 else 0
  let hRat := krasnerQuotientDivisionRingTopCommKrasnerMNHyperring ℚ (by norm_num) hm hn
  let f₀ := scalarDiagonalMNHyperringHom (Fin 2) (⊤ : Subgroup ℤˣ) hm hn
  let S := @MNHyperringHom.range _ _ m n hZ hDiag f₀
  have hS_not_mem : KrasnerQuotient.mk K vec ∉ S := fun hmem ↦ by
    rcases (@MNHyperringHom.mem_range _ _ m n hZ hDiag f₀ _).mp hmem with ⟨q, hq⟩
    obtain ⟨r, rfl⟩ := KrasnerQuotient.mk_surjective (⊤ : Subgroup ℤˣ) q
    rw [scalarDiagonalMNHyperringHom_mk, KrasnerQuotient.mk_eq_mk_iff] at hq
    rcases hq with ⟨U, hU, hvec⟩
    rcases (mem_diagonalScalarUnitSubgroup_iff (Fin 2) (⊤ : Subgroup ℤˣ) U).mp hU with ⟨u, -, hu⟩
    have h0 := congrFun hvec 0; have h1 := congrFun hvec 1
    simp only [Pi.mul_apply, ← congrFun hu 0, ← congrFun hu 1, vec] at h0 h1
    exact absurd (h0.trans h1.symm) (by decide)
  refine ⟨Fin 2, inferInstance, inferInstance, inferInstance, ℤ, inferInstance, ⊤, hN,
    fun hbot ↦ by
      have hmem := Subgroup.mem_bot.mp <| hbot ▸
        (mem_scalarMatrixUnitSubgroup_iff (Fin 2) (⊤ : Subgroup ℤˣ) (-1)).mpr
          ⟨-1, Subgroup.mem_top _, by ext i j; fin_cases i <;> fin_cases j <;> decide⟩
      simpa using congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ ↦ M 0 0) (congrArg Units.val hmem),
    fun htop ↦ by
      let tr : (Matrix (Fin 2) (Fin 2) ℤ)ˣ := ⟨1 + e01, 1 - e01,
        by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, e01],
        by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, e01]⟩
      rcases (mem_scalarMatrixUnitSubgroup_iff (Fin 2) ⊤ tr).mp (htop ▸ Subgroup.mem_top tr) with
        ⟨u, -, hu⟩
      have h01 := congrFun (congrFun hu 0) 1
      rw [Matrix.scalar_apply, Matrix.diagonal_apply] at h01; simp [tr, e01] at h01,
    ⟨krasnerNAryHyperringOfKrasnerHyperring (KrasnerQuotient N) hm hn, KrasnerQuotient.mk N e01,
      KrasnerQuotient.mk N e10, fun hmul ↦ by
      rw [mulN_pair_one_eq_mul_of_krasnerHyperring hm hn, mulN_pair_one_eq_mul_of_krasnerHyperring
        hm hn, KrasnerQuotient.mk_mul, KrasnerQuotient.mk_mul, KrasnerQuotient.mk_eq_mk_iff] at hmul
      rcases hmul with ⟨U, hU, heq⟩
      rcases (mem_scalarMatrixUnitSubgroup_iff (Fin 2) ⊤ U).mp hU with ⟨u, -, hu⟩
      have h00 := congrFun (congrFun heq 0) 0; rw [← hu] at h00
      simp [e01, e10, Matrix.mul_apply] at h00; exact Units.ne_zero u h00.symm⟩,
    B, inferInstance, hRat, hDiag, S,
    fun htop ↦ hS_not_mem (htop ▸ @MNSubhyperring.mem_top _ m n hDiag _),
    fun htop ↦ hS_not_mem <| by
      have hmem := htop ▸ @MNSubhyperring.mem_top _ m n
        (@instCommKrasnerMNHyperringProd _ _ m n hDiag hRat) (KrasnerQuotient.mk K vec, (0 : B))
      rwa [@MNSubhyperring.mem_comap _ m n _ _ hDiag (@MNHyperringHom.fst _ _ m n hDiag hRat) S,
        @MNHyperringHom.fst_apply _ _ m n hDiag hRat] at hmem,
    diagonalRingHomKrasnerHom_injective (Fin 2) (⊤ : Subgroup ℤˣ)⟩

end Witnesses

end Algebra.NAryHyperringSiloInterop

end
