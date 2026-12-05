module

public import PaperLib.Algebra.Lie.LieYamaguti.Basic
public import Mathlib.LinearAlgebra.Multilinear.Basic

/-!
# Pair-Alternating Cochains for Lie–Yamaguti Algebras

This module constructs the pair-alternating multilinear cochain modules `C^m(L, V)` of an
`R`-module `L` with values in an `R`-module `V`, diagonal `1`-cochains `C(L, V)`, paired
`(2n, 2n+1)`-cochains `C^{(2n, 2n+1)}(L, V)`, pair-indexed constructors `ofPairsEven` and
`ofPairsOdd`, low-degree equivalences in degrees `1`, `2`, and `3`, and functorial operations
(`postcomp` and `pullback`).

## Main declarations

- `LieYamagutiCochain`: pair-alternating `R`-multilinear `m`-cochains `C^m(L, V)`, with `R`-module
  structure, skew-symmetry in each consecutive pair `(x_{2i}, x_{2i+1})` (`pair_antisymm`),
  low-degree maps (`ofOne`, `toOne`, `oneEquiv`, `ofTwo`, `toTwo`, `ofThree`, `toThree`), and
  functorial maps (`postcomp`, `pullback`).
- `LieYamagutiCochain.pairTuple`, `LieYamagutiCochain.tuplePairs`,
  `LieYamagutiCochain.pairOddTuple`, `LieYamagutiCochain.ofPairsEven`,
  `LieYamagutiCochain.ofPairsOdd`: pair-indexed presentation of even and odd cochains.
- `LieYamagutiDiagCochain`, `LieYamagutiPairedCochain`: diagonal `1`-cochains `C(L, V)` and paired
  `(2n, 2n+1)`-cochains `C^{(2n, 2n+1)}(L, V)`, with `R`-module structure and functorial
  `postcomp`/`pullback` maps.
-/

public section

namespace PaperLib

universe u v w v₁ v₂ w₁ w₂

/-! ### Pair-alternating multilinear cochains -/

/-- A pair-alternating `m`-cochain on an `R`-module `L` with values in `V`: an `R`-multilinear
map `L^m → V` vanishing whenever `x_{2i} = x_{2i+1}` (0-indexed consecutive pairs). -/
structure LieYamagutiCochain (R : Type u) (L : Type v) (V : Type w) [CommRing R]
    [AddCommGroup L] [Module R L] [AddCommGroup V] [Module R V] (m : ℕ)
    extends (Fin m → L) →ₘₗ[R] V where
  /-- Vanishing when a consecutive pair `(x_{2i}, x_{2i+1})` has equal entries. -/
  map_pair_eq_zero' : ∀ (x : Fin m → L) (i : ℕ) (hi : 2 * i + 1 < m),
    x ⟨2 * i, Nat.lt_of_succ_lt hi⟩ = x ⟨2 * i + 1, hi⟩ → toFun x = 0

namespace LieYamagutiCochain

section Core

variable {R : Type u} {L : Type v} {V : Type w} [CommRing R]
variable [AddCommGroup L] [Module R L] [AddCommGroup V] [Module R V] {m : ℕ}

attribute [coe] LieYamagutiCochain.toMultilinearMap

/-- Coercion from a `LieYamagutiCochain` to its underlying `MultilinearMap`. -/
instance instCoeToMultilinearMap :
    CoeOut (LieYamagutiCochain R L V m) ((Fin m → L) →ₘₗ[R] V) :=
  ⟨LieYamagutiCochain.toMultilinearMap⟩

/-- `FunLike` instance on `LieYamagutiCochain`. -/
instance instFunLike : FunLike (LieYamagutiCochain R L V m) (Fin m → L) V where
  coe f := f.toFun
  coe_injective f g h := by
    rcases f with ⟨⟨_, _, _⟩, _⟩
    rcases g with ⟨⟨_, _, _⟩, _⟩
    congr

theorem toFun_eq_coe (f : LieYamagutiCochain R L V m) : f.toFun = f := rfl

@[simp] theorem toMultilinearMap_apply (f : LieYamagutiCochain R L V m) (x : Fin m → L) :
    f.toMultilinearMap x = f x := rfl

@[simp] theorem mk_apply (f : (Fin m → L) →ₘₗ[R] V) (h) (x : Fin m → L) :
    (⟨f, h⟩ : LieYamagutiCochain R L V m) x = f x := rfl

/-- Two `LieYamagutiCochain`s are equal if they agree on all `m`-tuples. -/
@[ext] theorem ext {f g : LieYamagutiCochain R L V m} (h : ∀ x, f x = g x) : f = g :=
  DFunLike.ext f g h

/-- Vanishing of a pair-alternating cochain on equal paired coordinates. -/
theorem map_pair_eq_zero (f : LieYamagutiCochain R L V m) {x : Fin m → L} {i : ℕ}
    (hi : 2 * i + 1 < m) (heq : x ⟨2 * i, Nat.lt_of_succ_lt hi⟩ = x ⟨2 * i + 1, hi⟩) :
    f x = 0 :=
  f.map_pair_eq_zero' x i hi heq

@[simp] theorem map_update_add (f : LieYamagutiCochain R L V m) (x : Fin m → L) (j : Fin m)
    (a b : L) :
    f (Function.update x j (a + b)) = f (Function.update x j a) + f (Function.update x j b) :=
  f.toMultilinearMap.map_update_add x j a b

@[simp] theorem map_update_smul (f : LieYamagutiCochain R L V m) (x : Fin m → L) (j : Fin m)
    (r : R) (a : L) :
    f (Function.update x j (r • a)) = r • f (Function.update x j a) :=
  f.toMultilinearMap.map_update_smul x j r a

@[simp] theorem map_update_sub (f : LieYamagutiCochain R L V m) (x : Fin m → L) (j : Fin m)
    (a b : L) :
    f (Function.update x j (a - b)) = f (Function.update x j a) - f (Function.update x j b) :=
  f.toMultilinearMap.map_update_sub x j a b

@[simp] theorem map_update_neg (f : LieYamagutiCochain R L V m) (x : Fin m → L) (j : Fin m)
    (a : L) :
    f (Function.update x j (-a)) = -f (Function.update x j a) :=
  f.toMultilinearMap.map_update_neg x j a

theorem map_coord_zero (f : LieYamagutiCochain R L V m) {x : Fin m → L} (j : Fin m)
    (hx : x j = 0) : f x = 0 :=
  f.toMultilinearMap.map_coord_zero j hx

/-- Polarized pair add-swap identity: swapping a consecutive pair `(x_{2i}, x_{2i+1})` negates the
value, so the sum of the two evaluations is zero. -/
theorem pair_add_swap (f : LieYamagutiCochain R L V m) (x : Fin m → L) (i : ℕ)
    (hi : 2 * i + 1 < m) (a b : L) :
    let p : Fin m := ⟨2 * i, Nat.lt_of_succ_lt hi⟩
    let q : Fin m := ⟨2 * i + 1, hi⟩
    f (Function.update (Function.update x p a) q b) +
      f (Function.update (Function.update x p b) q a) = 0 := by
  intro p q
  have hpq : p ≠ q := by simp [p, q, Fin.ext_iff]
  have hzero : f (Function.update (Function.update x p (a + b)) q (a + b)) = 0 :=
    f.map_pair_eq_zero hi (by simp [p, q, hpq])
  rw [f.map_update_add] at hzero
  have hupdate : ∀ u v : L, Function.update (Function.update x p u) q v =
      Function.update (Function.update x q v) p u := fun u v ↦
    Function.update_comm hpq u v x
  have haa : f (Function.update (Function.update x q a) p a) = 0 :=
    f.map_pair_eq_zero hi (by simp [p, q, hpq.symm])
  have hbb : f (Function.update (Function.update x q b) p b) = 0 :=
    f.map_pair_eq_zero hi (by simp [p, q, hpq.symm])
  have hab : Function.update (Function.update x p (a + b)) q a =
      Function.update (Function.update x q a) p (a + b) := hupdate (a + b) a
  have hba : Function.update (Function.update x p (a + b)) q b =
      Function.update (Function.update x q b) p (a + b) := hupdate (a + b) b
  rw [hab, hba, f.map_update_add, f.map_update_add, haa, hbb, zero_add, add_zero] at hzero
  rw [hupdate a b, hupdate b a, add_comm]
  exact hzero

/-- Skew-symmetry of a pair-alternating cochain under swapping coordinates `2i` and `2i + 1`. -/
theorem pair_antisymm (f : LieYamagutiCochain R L V m) (x : Fin m → L) (i : ℕ)
    (hi : 2 * i + 1 < m) (a b : L) :
    let p : Fin m := ⟨2 * i, Nat.lt_of_succ_lt hi⟩
    let q : Fin m := ⟨2 * i + 1, hi⟩
    f (Function.update (Function.update x p b) q a) =
      -f (Function.update (Function.update x p a) q b) :=
  eq_neg_of_add_eq_zero_right (f.pair_add_swap x i hi a b)

/-- Zero `m`-cochain. -/
instance instZero : Zero (LieYamagutiCochain R L V m) :=
  ⟨⟨0, fun _ _ _ _ ↦ rfl⟩⟩

@[simp] theorem zero_apply (x : Fin m → L) : (0 : LieYamagutiCochain R L V m) x = 0 := rfl

/-- `LieYamagutiCochain R L V m` is inhabited by `0`. -/
instance instInhabited : Inhabited (LieYamagutiCochain R L V m) := ⟨0⟩

/-- Addition of `m`-cochains. -/
instance instAdd : Add (LieYamagutiCochain R L V m) :=
  ⟨fun f g ↦ ⟨f.toMultilinearMap + g.toMultilinearMap, fun x i hi heq ↦ by
    change f x + g x = 0
    rw [f.map_pair_eq_zero hi heq, g.map_pair_eq_zero hi heq, add_zero]⟩⟩

@[simp] theorem add_apply (f g : LieYamagutiCochain R L V m) (x : Fin m → L) :
    (f + g) x = f x + g x := rfl

/-- Negation of `m`-cochains. -/
instance instNeg : Neg (LieYamagutiCochain R L V m) :=
  ⟨fun f ↦ ⟨-f.toMultilinearMap, fun x i hi heq ↦ by
    change -f x = 0
    rw [f.map_pair_eq_zero hi heq, neg_zero]⟩⟩

@[simp] theorem neg_apply (f : LieYamagutiCochain R L V m) (x : Fin m → L) :
    (-f) x = -f x := rfl

/-- Subtraction of `m`-cochains. -/
instance instSub : Sub (LieYamagutiCochain R L V m) :=
  ⟨fun f g ↦ ⟨f.toMultilinearMap - g.toMultilinearMap, fun x i hi heq ↦ by
    change f x - g x = 0
    rw [f.map_pair_eq_zero hi heq, g.map_pair_eq_zero hi heq, sub_zero]⟩⟩

@[simp] theorem sub_apply (f g : LieYamagutiCochain R L V m) (x : Fin m → L) :
    (f - g) x = f x - g x := rfl

/-- Scalar multiplication on `m`-cochains. -/
instance instSMul : SMul R (LieYamagutiCochain R L V m) :=
  ⟨fun r f ↦ ⟨r • f.toMultilinearMap, fun x i hi heq ↦ by
    change r • f x = 0
    rw [f.map_pair_eq_zero hi heq, smul_zero]⟩⟩

@[simp] theorem smul_apply (r : R) (f : LieYamagutiCochain R L V m) (x : Fin m → L) :
    (r • f) x = r • f x := rfl

/-- Additive commutative group structure on `LieYamagutiCochain R L V m`. -/
instance instAddCommGroup : AddCommGroup (LieYamagutiCochain R L V m) where
  add_assoc _ _ _ := ext fun _ ↦ add_assoc _ _ _
  zero_add _ := ext fun _ ↦ zero_add _
  add_zero _ := ext fun _ ↦ add_zero _
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel _ := ext fun _ ↦ neg_add_cancel _
  add_comm _ _ := ext fun _ ↦ add_comm _ _
  sub_eq_add_neg _ _ := ext fun _ ↦ sub_eq_add_neg _ _

/-- `R`-module structure on `LieYamagutiCochain R L V m`. -/
instance instModule : Module R (LieYamagutiCochain R L V m) where
  one_smul _ := ext fun _ ↦ one_smul _ _
  mul_smul _ _ _ := ext fun _ ↦ mul_smul _ _ _
  smul_zero _ := ext fun _ ↦ smul_zero _
  smul_add _ _ _ := ext fun _ ↦ smul_add _ _ _
  add_smul _ _ _ := ext fun _ ↦ add_smul _ _ _
  zero_smul _ := ext fun _ ↦ zero_smul _ _

@[simp] theorem sum_apply {ι : Type*} (s : Finset ι) (f : ι → LieYamagutiCochain R L V m)
    (x : Fin m → L) : (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => simp [Finset.sum_cons, ih]

end Core

/-! ### Low-degree cochains (degrees 1, 2, 3) -/

section LowDegree

variable {R : Type u} {L : Type v} {V : Type w} [CommRing R]
variable [AddCommGroup L] [Module R L] [AddCommGroup V] [Module R V]

/-- Constructs a `1`-cochain from an `R`-linear map `L →ₗ[R] V`. -/
@[expose] def ofOne : (L →ₗ[R] V) →ₗ[R] LieYamagutiCochain R L V 1 where
  toFun f :=
    { toFun := fun x ↦ f (x 0)
      map_update_add' := fun {inst} x i a b ↦ by
        rw [Subsingleton.elim inst (instDecidableEqFin 1)]
        fin_cases i; simp
      map_update_smul' := fun {inst} x i r a ↦ by
        rw [Subsingleton.elim inst (instDecidableEqFin 1)]
        fin_cases i; simp
      map_pair_eq_zero' := fun _ i hi _ ↦ by omega }
  map_add' _ _ := ext fun _ ↦ rfl
  map_smul' _ _ := ext fun _ ↦ rfl

@[simp] theorem ofOne_apply (f : L →ₗ[R] V) (x : Fin 1 → L) : ofOne f x = f (x 0) := rfl

/-- Evaluates a `1`-cochain as an `R`-linear map `L →ₗ[R] V`. -/
@[expose] def toOne : LieYamagutiCochain R L V 1 →ₗ[R] (L →ₗ[R] V) where
  toFun f :=
    { toFun := fun a ↦ f (fun _ ↦ a)
      map_add' := fun a b ↦ by
        have h1 : (fun _ : Fin 1 ↦ a + b) = Function.update (fun _ ↦ a) 0 (a + b) := by
          ext i; fin_cases i; rfl
        have h2 : (fun _ : Fin 1 ↦ a) = Function.update (fun _ ↦ a) 0 a := by
          ext i; fin_cases i; rfl
        have h3 : (fun _ : Fin 1 ↦ b) = Function.update (fun _ ↦ a) 0 b := by
          ext i; fin_cases i; rfl
        rw [h1, f.map_update_add, ← h2, ← h3]
      map_smul' := fun r a ↦ by
        have h1 : (fun _ : Fin 1 ↦ r • a) = Function.update (fun _ ↦ a) 0 (r • a) := by
          ext i; fin_cases i; rfl
        have h2 : (fun _ : Fin 1 ↦ a) = Function.update (fun _ ↦ a) 0 a := by
          ext i; fin_cases i; rfl
        rw [h1, f.map_update_smul, ← h2, RingHom.id_apply] }
  map_add' _ _ := LinearMap.ext fun _ ↦ rfl
  map_smul' _ _ := LinearMap.ext fun _ ↦ rfl

@[simp] theorem toOne_apply (f : LieYamagutiCochain R L V 1) (a : L) :
    toOne f a = f (fun _ ↦ a) := rfl

@[simp] theorem toOne_ofOne (f : L →ₗ[R] V) : toOne (ofOne f) = f :=
  LinearMap.ext fun _ ↦ rfl

@[simp] theorem ofOne_toOne (f : LieYamagutiCochain R L V 1) : ofOne (toOne f) = f :=
  ext fun x ↦ congrArg f (funext fun i ↦ by fin_cases i; rfl)

/-- Canonical `R`-linear equivalence `C¹(L, V) ≃ₗ[R] (L →ₗ[R] V)`. -/
@[expose] def oneEquiv : LieYamagutiCochain R L V 1 ≃ₗ[R] (L →ₗ[R] V) where
  toLinearMap := toOne
  invFun := ofOne
  left_inv := ofOne_toOne
  right_inv := toOne_ofOne

@[simp] theorem oneEquiv_apply (f : LieYamagutiCochain R L V 1) (a : L) :
    oneEquiv f a = f (fun _ ↦ a) := rfl

@[simp] theorem oneEquiv_symm_apply (f : L →ₗ[R] V) (x : Fin 1 → L) :
    oneEquiv.symm f x = f (x 0) := rfl

/-- Constructs a `2`-cochain from an alternating `R`-bilinear map `f : L →ₗ[R] L →ₗ[R] V`
satisfying `∀ x, f x x = 0`. -/
@[expose] def ofTwo (f : L →ₗ[R] L →ₗ[R] V) (hf : ∀ x : L, f x x = 0) :
    LieYamagutiCochain R L V 2 where
  toFun x := f (x 0) (x 1)
  map_update_add' {inst} x i a b := by
    rw [Subsingleton.elim inst (instDecidableEqFin 2)]
    fin_cases i <;> simp
  map_update_smul' {inst} x i r a := by
    rw [Subsingleton.elim inst (instDecidableEqFin 2)]
    fin_cases i <;> simp
  map_pair_eq_zero' x i hi heq := by
    have hi0 : i = 0 := by omega
    subst hi0
    exact (congrArg (f (x 0)) heq).symm.trans (hf (x 0))

@[simp] theorem ofTwo_apply (f : L →ₗ[R] L →ₗ[R] V) (hf : ∀ x : L, f x x = 0) (x : Fin 2 → L) :
    ofTwo f hf x = f (x 0) (x 1) := rfl

/-- Evaluates a `2`-cochain as an `R`-bilinear map `L →ₗ[R] L →ₗ[R] V`. -/
@[expose] def toTwo : LieYamagutiCochain R L V 2 →ₗ[R] (L →ₗ[R] L →ₗ[R] V) where
  toFun f := LinearMap.mk₂ R (fun a b ↦ f (fun i ↦ if i.val = 0 then a else b))
    (fun a₁ a₂ b ↦ by
      have h : ∀ u, Function.update (fun i : Fin 2 ↦ if i.val = 0 then a₁ else b) 0 u =
          fun i ↦ if i.val = 0 then u else b := fun u ↦ by ext i; fin_cases i <;> rfl
      rw [← h (a₁ + a₂), f.map_update_add, h a₁, h a₂])
    (fun r a b ↦ by
      have h : ∀ u, Function.update (fun i : Fin 2 ↦ if i.val = 0 then a else b) 0 u =
          fun i ↦ if i.val = 0 then u else b := fun u ↦ by ext i; fin_cases i <;> rfl
      rw [← h (r • a), f.map_update_smul, h a])
    (fun a b₁ b₂ ↦ by
      have h : ∀ v, Function.update (fun i : Fin 2 ↦ if i.val = 0 then a else b₁) 1 v =
          fun i ↦ if i.val = 0 then a else v := fun v ↦ by ext i; fin_cases i <;> rfl
      rw [← h (b₁ + b₂), f.map_update_add, h b₁, h b₂])
    (fun r a b ↦ by
      have h : ∀ v, Function.update (fun i : Fin 2 ↦ if i.val = 0 then a else b) 1 v =
          fun i ↦ if i.val = 0 then a else v := fun v ↦ by ext i; fin_cases i <;> rfl
      rw [← h (r • b), f.map_update_smul, h b])
  map_add' _ _ := LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ rfl
  map_smul' _ _ := LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ rfl

theorem toTwo_apply (f : LieYamagutiCochain R L V 2) (a b : L) :
    toTwo f a b = f (fun i ↦ if i.val = 0 then a else b) := rfl

@[simp] theorem toTwo_self (f : LieYamagutiCochain R L V 2) (a : L) : toTwo f a a = 0 :=
  f.map_pair_eq_zero (i := 0) (by omega) rfl

@[simp] theorem toTwo_ofTwo (f : L →ₗ[R] L →ₗ[R] V) (hf : ∀ x : L, f x x = 0) :
    toTwo (ofTwo f hf) = f :=
  LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ rfl

@[simp] theorem ofTwo_toTwo (f : LieYamagutiCochain R L V 2) :
    ofTwo (toTwo f) f.toTwo_self = f :=
  ext fun x ↦ congrArg f (funext fun i ↦ by fin_cases i <;> rfl)

theorem toTwo_injective : Function.Injective (toTwo (R := R) (L := L) (V := V)) :=
  fun f g h ↦ by rw [← f.ofTwo_toTwo, ← g.ofTwo_toTwo]; simp [h]

/-- Constructs a `3`-cochain from an `R`-trilinear map `g : L →ₗ[R] L →ₗ[R] L →ₗ[R] V`
satisfying `∀ x z, g x x z = 0`. -/
@[expose] def ofThree (g : L →ₗ[R] L →ₗ[R] L →ₗ[R] V) (hg : ∀ x z : L, g x x z = 0) :
    LieYamagutiCochain R L V 3 where
  toFun x := g (x 0) (x 1) (x 2)
  map_update_add' {inst} x i a b := by
    have hdec : inst = instDecidableEqFin 3 := Subsingleton.elim _ _
    rw [hdec]
    rcases i with ⟨_ | _ | _ | k, hk⟩ <;> simp [Fin.ext_iff]; omega
  map_update_smul' {inst} x i r a := by
    have hdec : inst = instDecidableEqFin 3 := Subsingleton.elim _ _
    rw [hdec]
    rcases i with ⟨_ | _ | _ | k, hk⟩ <;> simp [Fin.ext_iff]; omega
  map_pair_eq_zero' x i hi heq := by
    have hi0 : i = 0 := by omega
    subst hi0
    exact (congrArg (fun t ↦ g (x 0) t (x 2)) heq).symm.trans (hg (x 0) (x 2))

@[simp] theorem ofThree_apply (g : L →ₗ[R] L →ₗ[R] L →ₗ[R] V) (hg : ∀ x z : L, g x x z = 0)
    (x : Fin 3 → L) : ofThree g hg x = g (x 0) (x 1) (x 2) := rfl

/-- Evaluates a `3`-cochain as an `R`-trilinear map `L →ₗ[R] L →ₗ[R] L →ₗ[R] V`. -/
@[expose] def toThree : LieYamagutiCochain R L V 3 →ₗ[R] (L →ₗ[R] L →ₗ[R] L →ₗ[R] V) where
  toFun g :=
    { toFun := fun a ↦
        LinearMap.mk₂ R (fun b c ↦ g (fun i ↦ if i.val = 0 then a else if i.val = 1 then b else c))
          (fun b₁ b₂ c ↦ by
            have h : ∀ u, Function.update
                (fun i : Fin 3 ↦ if i.val = 0 then a else if i.val = 1 then b₁ else c) 1 u =
                fun i ↦ if i.val = 0 then a else if i.val = 1 then u else c :=
              fun u ↦ by ext i; fin_cases i <;> rfl
            rw [← h (b₁ + b₂), g.map_update_add, h b₁, h b₂])
          (fun r b c ↦ by
            have h : ∀ u, Function.update
                (fun i : Fin 3 ↦ if i.val = 0 then a else if i.val = 1 then b else c) 1 u =
                fun i ↦ if i.val = 0 then a else if i.val = 1 then u else c :=
              fun u ↦ by ext i; fin_cases i <;> rfl
            rw [← h (r • b), g.map_update_smul, h b])
          (fun b c₁ c₂ ↦ by
            have h : ∀ v, Function.update
                (fun i : Fin 3 ↦ if i.val = 0 then a else if i.val = 1 then b else c₁) 2 v =
                fun i ↦ if i.val = 0 then a else if i.val = 1 then b else v :=
              fun v ↦ by ext i; fin_cases i <;> rfl
            rw [← h (c₁ + c₂), g.map_update_add, h c₁, h c₂])
          (fun r b c ↦ by
            have h : ∀ v, Function.update
                (fun i : Fin 3 ↦ if i.val = 0 then a else if i.val = 1 then b else c) 2 v =
                fun i ↦ if i.val = 0 then a else if i.val = 1 then b else v :=
              fun v ↦ by ext i; fin_cases i <;> rfl
            rw [← h (r • c), g.map_update_smul, h c])
      map_add' := fun a₁ a₂ ↦ LinearMap.ext fun b ↦ LinearMap.ext fun c ↦ by
        simp only [LinearMap.add_apply, LinearMap.mk₂_apply]
        have h : ∀ u, Function.update
            (fun i : Fin 3 ↦ if i.val = 0 then a₁ else if i.val = 1 then b else c) 0 u =
            fun i ↦ if i.val = 0 then u else if i.val = 1 then b else c :=
          fun u ↦ by ext i; fin_cases i <;> rfl
        rw [← h (a₁ + a₂), g.map_update_add, h a₁, h a₂]
      map_smul' := fun r a ↦ LinearMap.ext fun b ↦ LinearMap.ext fun c ↦ by
        simp only [LinearMap.smul_apply, RingHom.id_apply, LinearMap.mk₂_apply]
        have h : ∀ u, Function.update
            (fun i : Fin 3 ↦ if i.val = 0 then a else if i.val = 1 then b else c) 0 u =
            fun i ↦ if i.val = 0 then u else if i.val = 1 then b else c :=
          fun u ↦ by ext i; fin_cases i <;> rfl
        rw [← h (r • a), g.map_update_smul, h a] }
  map_add' _ _ := LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ rfl
  map_smul' _ _ := LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ rfl

theorem toThree_apply (g : LieYamagutiCochain R L V 3) (a b c : L) :
    toThree g a b c = g (fun i ↦ if i.val = 0 then a else if i.val = 1 then b else c) := rfl

@[simp] theorem toThree_self (g : LieYamagutiCochain R L V 3) (a c : L) : toThree g a a c = 0 :=
  g.map_pair_eq_zero (i := 0) (by omega) rfl

@[simp] theorem toThree_ofThree (g : L →ₗ[R] L →ₗ[R] L →ₗ[R] V) (hg : ∀ x z : L, g x x z = 0) :
    toThree (ofThree g hg) = g :=
  LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ rfl

@[simp] theorem ofThree_toThree (g : LieYamagutiCochain R L V 3) :
    ofThree (toThree g) g.toThree_self = g :=
  ext fun x ↦ congrArg g (funext fun i ↦ by fin_cases i <;> rfl)

theorem toThree_injective : Function.Injective (toThree (R := R) (L := L) (V := V)) :=
  fun f g h ↦ by rw [← f.ofThree_toThree, ← g.ofThree_toThree]; simp [h]

end LowDegree

/-! ### Pair-indexed representation of even and odd cochains -/

section PairIndexing

variable {L : Type v}

/-- Flattens a sequence of `n` pairs `X : Fin n → L × L` into a `2n`-tuple `Fin (2 * n) → L`. -/
def pairTuple {n : ℕ} (X : Fin n → L × L) : Fin (2 * n) → L :=
  fun j ↦ if j.val % 2 = 0 then (X ⟨j.val / 2, by omega⟩).1 else (X ⟨j.val / 2, by omega⟩).2

/-- Groups a `2n`-tuple `x : Fin (2 * n) → L` into `n` consecutive pairs `Fin n → L × L`. -/
def tuplePairs {n : ℕ} (x : Fin (2 * n) → L) : Fin n → L × L :=
  fun k ↦ (x ⟨2 * k.val, by omega⟩, x ⟨2 * k.val + 1, by omega⟩)

/-- Flattens `n` pairs `X` and a trailing element `z` into a `(2n + 1)`-tuple. -/
def pairOddTuple {n : ℕ} (X : Fin n → L × L) (z : L) : Fin (2 * n + 1) → L :=
  Fin.snoc (pairTuple X) z

@[simp] theorem pairTuple_even {n : ℕ} (X : Fin n → L × L) (k : Fin n) :
    pairTuple X ⟨2 * k.val, by omega⟩ = (X k).1 := by
  have hkdiv : (2 * k.val) / 2 = k.val := by omega
  simp [pairTuple, hkdiv]

@[simp] theorem pairTuple_odd {n : ℕ} (X : Fin n → L × L) (k : Fin n) :
    pairTuple X ⟨2 * k.val + 1, by omega⟩ = (X k).2 := by
  have hkdiv : (2 * k.val + 1) / 2 = k.val := by omega
  simp [pairTuple, hkdiv]

@[simp] theorem tuplePairs_pairTuple {n : ℕ} (X : Fin n → L × L) :
    tuplePairs (pairTuple X) = X := by
  ext k <;> simp [tuplePairs]

@[simp] theorem pairTuple_tuplePairs {n : ℕ} (x : Fin (2 * n) → L) :
    pairTuple (tuplePairs x) = x := by
  funext j
  rcases Nat.mod_two_eq_zero_or_one j.val with hj | hj
  · have hmul : 2 * (j.val / 2) = j.val := by omega
    simp only [pairTuple, tuplePairs, hj, ↓reduceIte]
    congr 1; exact Fin.ext hmul
  · have hmul : 2 * (j.val / 2) + 1 = j.val := by omega
    have hne : j.val % 2 ≠ 0 := by omega
    simp only [pairTuple, tuplePairs, hne, ↓reduceIte]
    congr 1; exact Fin.ext hmul

@[simp] theorem pairOddTuple_castSucc {n : ℕ} (X : Fin n → L × L) (z : L) (j : Fin (2 * n)) :
    pairOddTuple X z j.castSucc = pairTuple X j := by
  simp [pairOddTuple]

@[simp] theorem pairOddTuple_last {n : ℕ} (X : Fin n → L × L) (z : L) :
    pairOddTuple X z (Fin.last (2 * n)) = z := by
  simp [pairOddTuple]

@[simp] theorem pairOddTuple_even {n : ℕ} (X : Fin n → L × L) (z : L) (k : Fin n) :
    pairOddTuple X z ⟨2 * k.val, by omega⟩ = (X k).1 := by
  have h : (⟨2 * k.val, by omega⟩ : Fin (2 * n + 1)) =
      (⟨2 * k.val, by omega⟩ : Fin (2 * n)).castSucc := rfl
  rw [h, pairOddTuple_castSucc, pairTuple_even]

@[simp] theorem pairOddTuple_odd {n : ℕ} (X : Fin n → L × L) (z : L) (k : Fin n) :
    pairOddTuple X z ⟨2 * k.val + 1, by omega⟩ = (X k).2 := by
  have h : (⟨2 * k.val + 1, by omega⟩ : Fin (2 * n + 1)) =
      (⟨2 * k.val + 1, by omega⟩ : Fin (2 * n)).castSucc := rfl
  rw [h, pairOddTuple_castSucc, pairTuple_odd]

@[simp] theorem pairOddTuple_init_last {n : ℕ} (x : Fin (2 * n + 1) → L) :
    pairOddTuple (tuplePairs (Fin.init x)) (x (Fin.last (2 * n))) = x := by
  simp [pairOddTuple]

theorem pairTuple_comp {L' : Type*} (f : L → L') {n : ℕ} (X : Fin n → L × L) :
    f ∘ pairTuple X = pairTuple (fun k ↦ (f (X k).1, f (X k).2)) := by
  funext j
  simp only [Function.comp_apply, pairTuple]
  split_ifs <;> rfl

theorem pairOddTuple_comp {L' : Type*} (f : L → L') {n : ℕ} (X : Fin n → L × L) (z : L) :
    f ∘ pairOddTuple X z = pairOddTuple (fun k ↦ (f (X k).1, f (X k).2)) (f z) := by
  funext j
  refine Fin.lastCases ?_ ?_ j
  · simp
  · intro i
    rw [Function.comp_apply, pairOddTuple_castSucc, pairOddTuple_castSucc]
    exact congrFun (pairTuple_comp f X) i

theorem pairTuple_update_left {n : ℕ} (X : Fin n → L × L) (k : Fin n) (a : L) :
    pairTuple (Function.update X k (a, (X k).2)) =
      Function.update (pairTuple X) ⟨2 * k.val, by omega⟩ a := by
  funext j
  by_cases hj : j = ⟨2 * k.val, by omega⟩
  · subst hj; simp
  · have hne : j.val ≠ 2 * k.val := fun h ↦ hj (Fin.ext h)
    simp only [pairTuple, Function.update_apply]
    split_ifs with h0 hk1 hk2 <;> simp_all [Fin.ext_iff]; omega

theorem pairTuple_update_right {n : ℕ} (X : Fin n → L × L) (k : Fin n) (b : L) :
    pairTuple (Function.update X k ((X k).1, b)) =
      Function.update (pairTuple X) ⟨2 * k.val + 1, by omega⟩ b := by
  funext j
  by_cases hj : j = ⟨2 * k.val + 1, by omega⟩
  · subst hj; simp
  · have hne : j.val ≠ 2 * k.val + 1 := fun h ↦ hj (Fin.ext h)
    simp only [pairTuple, Function.update_apply]
    split_ifs with h0 hk1 hk2 <;> simp_all [Fin.ext_iff]; omega

theorem pairOddTuple_update_left {n : ℕ} (X : Fin n → L × L) (z : L) (k : Fin n) (a : L) :
    pairOddTuple (Function.update X k (a, (X k).2)) z =
      Function.update (pairOddTuple X z) ⟨2 * k.val, by omega⟩ a := by
  rw [pairOddTuple, pairOddTuple, pairTuple_update_left]
  funext j
  refine Fin.lastCases ?_ ?_ j
  · have hne : (Fin.last (2 * n) : Fin (2 * n + 1)) ≠ ⟨2 * k.val, by omega⟩ := by
      intro h; have hv := congrArg Fin.val h; simp at hv; omega
    simp [hne]
  · intro i
    have hne : i.castSucc ≠ (⟨2 * k.val, by omega⟩ : Fin (2 * n + 1)) ↔
        i ≠ ⟨2 * k.val, by omega⟩ := by simp [Fin.ext_iff]
    simp only [Fin.snoc_castSucc, Function.update_apply]
    split_ifs with h1 h2 h2 <;> simp_all

theorem pairOddTuple_update_right {n : ℕ} (X : Fin n → L × L) (z : L) (k : Fin n) (b : L) :
    pairOddTuple (Function.update X k ((X k).1, b)) z =
      Function.update (pairOddTuple X z) ⟨2 * k.val + 1, by omega⟩ b := by
  rw [pairOddTuple, pairOddTuple, pairTuple_update_right]
  funext j
  refine Fin.lastCases ?_ ?_ j
  · have hne : (Fin.last (2 * n) : Fin (2 * n + 1)) ≠ ⟨2 * k.val + 1, by omega⟩ := by
      intro h; have hv := congrArg Fin.val h; simp at hv; omega
    simp [hne]
  · intro i
    have hne : i.castSucc ≠ (⟨2 * k.val + 1, by omega⟩ : Fin (2 * n + 1)) ↔
        i ≠ ⟨2 * k.val + 1, by omega⟩ := by simp [Fin.ext_iff]
    simp only [Fin.snoc_castSucc, Function.update_apply]
    split_ifs with h1 h2 h2 <;> simp_all

theorem pairOddTuple_update_last {n : ℕ} (X : Fin n → L × L) (z z' : L) :
    pairOddTuple X z' = Function.update (pairOddTuple X z) (Fin.last (2 * n)) z' := by
  funext j
  refine Fin.lastCases (by simp) (fun i ↦ by simp [Fin.castSucc_ne_last i]) j

private lemma update_pair_fst {n : ℕ} (X : Fin n → L × L) (k : Fin n) (a b : L) :
    Function.update X k (a, b) =
      Function.update (Function.update X k ((X k).1, b)) k
        (a, (Function.update X k ((X k).1, b) k).2) := by
  funext i; by_cases hi : i = k <;> simp [hi]

private lemma update_pair_snd {n : ℕ} (X : Fin n → L × L) (k : Fin n) (a b : L) :
    Function.update X k (a, b) =
      Function.update (Function.update X k (a, (X k).2)) k
        ((Function.update X k (a, (X k).2) k).1, b) := by
  funext i; by_cases hi : i = k <;> simp [hi]

private lemma init_update_last {m : ℕ} (x : Fin (m + 1) → L) (u : L) :
    Fin.init (Function.update x (Fin.last m) u) = Fin.init x := by
  funext k; exact Function.update_of_ne (Fin.castSucc_ne_last k) u x

private lemma init_update_castSucc {m : ℕ} (x : Fin (m + 1) → L) (i : Fin m) (u : L) :
    Fin.init (Function.update x i.castSucc u) = Function.update (Fin.init x) i u := by
  funext k; by_cases hk : k = i <;> simp [Fin.init_def, hk]

private lemma tuplePairs_update_even {n : ℕ} (x : Fin (2 * n) → L) (j : Fin (2 * n))
    (hj : j.val % 2 = 0) (u : L) :
    let k : Fin n := ⟨j.val / 2, by omega⟩
    tuplePairs (Function.update x j u) =
      Function.update (tuplePairs x) k (u, (tuplePairs x k).2) := by
  intro k
  have hkval : j.val = 2 * k.val := by dsimp [k]; omega
  funext i
  by_cases hi : i = k
  · subst hi
    ext
    · simp only [tuplePairs, Function.update_apply]
      split_ifs with h0
      · rfl
      · exfalso; apply h0; exact Fin.ext hkval.symm
    · simp only [tuplePairs, Function.update_apply]
      split_ifs with h0
      · exfalso; have hv := congrArg Fin.val h0; dsimp at hv; omega
      · rfl
  · have hine : i.val ≠ k.val := Fin.val_ne_of_ne hi
    have h1 : (⟨2 * i.val, by omega⟩ : Fin (2 * n)) ≠ j := by
      intro h; apply hine; have hv := congrArg Fin.val h; dsimp at hv; omega
    have h2 : (⟨2 * i.val + 1, by omega⟩ : Fin (2 * n)) ≠ j := by
      intro h; apply hine; have hv := congrArg Fin.val h; dsimp at hv; omega
    simp [tuplePairs, hi, h1, h2]

private lemma tuplePairs_update_odd {n : ℕ} (x : Fin (2 * n) → L) (j : Fin (2 * n))
    (hj : j.val % 2 = 1) (u : L) :
    let k : Fin n := ⟨j.val / 2, by omega⟩
    tuplePairs (Function.update x j u) =
      Function.update (tuplePairs x) k ((tuplePairs x k).1, u) := by
  intro k
  have hkval : j.val = 2 * k.val + 1 := by dsimp [k]; omega
  funext i
  by_cases hi : i = k
  · subst hi
    ext
    · simp only [tuplePairs, Function.update_apply]
      split_ifs with h0
      · exfalso; have hv := congrArg Fin.val h0; dsimp at hv; omega
      · rfl
    · simp only [tuplePairs, Function.update_apply]
      split_ifs with h0
      · rfl
      · exfalso; apply h0; exact Fin.ext hkval.symm
  · have hine : i.val ≠ k.val := Fin.val_ne_of_ne hi
    have h1 : (⟨2 * i.val, by omega⟩ : Fin (2 * n)) ≠ j := by
      intro h; apply hine; have hv := congrArg Fin.val h; dsimp at hv; omega
    have h2 : (⟨2 * i.val + 1, by omega⟩ : Fin (2 * n)) ≠ j := by
      intro h; apply hine; have hv := congrArg Fin.val h; dsimp at hv; omega
    simp [tuplePairs, hi, h1, h2]

end PairIndexing

section PairHelpers

variable {R : Type u} {L : Type v} {V : Type w} [CommRing R]
variable [AddCommGroup L] [Module R L] [AddCommGroup V] [Module R V]

theorem map_pairTuple_update_add_left {n : ℕ} (f : LieYamagutiCochain R L V (2 * n))
    (X : Fin n → L × L) (k : Fin n) (a₁ a₂ b : L) :
    f (pairTuple (Function.update X k (a₁ + a₂, b))) =
      f (pairTuple (Function.update X k (a₁, b))) +
      f (pairTuple (Function.update X k (a₂, b))) := by
  rw [update_pair_fst X k (a₁ + a₂) b, update_pair_fst X k a₁ b, update_pair_fst X k a₂ b,
    pairTuple_update_left, pairTuple_update_left, pairTuple_update_left, f.map_update_add]

theorem map_pairTuple_update_smul_left {n : ℕ} (f : LieYamagutiCochain R L V (2 * n))
    (X : Fin n → L × L) (k : Fin n) (r : R) (a b : L) :
    f (pairTuple (Function.update X k (r • a, b))) =
      r • f (pairTuple (Function.update X k (a, b))) := by
  rw [update_pair_fst X k (r • a) b, update_pair_fst X k a b,
    pairTuple_update_left, pairTuple_update_left, f.map_update_smul]

theorem map_pairTuple_update_add_right {n : ℕ} (f : LieYamagutiCochain R L V (2 * n))
    (X : Fin n → L × L) (k : Fin n) (a b₁ b₂ : L) :
    f (pairTuple (Function.update X k (a, b₁ + b₂))) =
      f (pairTuple (Function.update X k (a, b₁))) +
      f (pairTuple (Function.update X k (a, b₂))) := by
  rw [update_pair_snd X k a (b₁ + b₂), update_pair_snd X k a b₁, update_pair_snd X k a b₂,
    pairTuple_update_right, pairTuple_update_right, pairTuple_update_right, f.map_update_add]

theorem map_pairTuple_update_smul_right {n : ℕ} (f : LieYamagutiCochain R L V (2 * n))
    (X : Fin n → L × L) (k : Fin n) (r : R) (a b : L) :
    f (pairTuple (Function.update X k (a, r • b))) =
      r • f (pairTuple (Function.update X k (a, b))) := by
  rw [update_pair_snd X k a (r • b), update_pair_snd X k a b,
    pairTuple_update_right, pairTuple_update_right, f.map_update_smul]

theorem map_pairTuple_update_sub_left {n : ℕ} (f : LieYamagutiCochain R L V (2 * n))
    (X : Fin n → L × L) (k : Fin n) (a₁ a₂ b : L) :
    f (pairTuple (Function.update X k (a₁ - a₂, b))) =
      f (pairTuple (Function.update X k (a₁, b))) -
      f (pairTuple (Function.update X k (a₂, b))) := by
  rw [update_pair_fst X k (a₁ - a₂) b, update_pair_fst X k a₁ b, update_pair_fst X k a₂ b,
    pairTuple_update_left, pairTuple_update_left, pairTuple_update_left, f.map_update_sub]

theorem map_pairTuple_update_sub_right {n : ℕ} (f : LieYamagutiCochain R L V (2 * n))
    (X : Fin n → L × L) (k : Fin n) (a b₁ b₂ : L) :
    f (pairTuple (Function.update X k (a, b₁ - b₂))) =
      f (pairTuple (Function.update X k (a, b₁))) -
      f (pairTuple (Function.update X k (a, b₂))) := by
  rw [update_pair_snd X k a (b₁ - b₂), update_pair_snd X k a b₁, update_pair_snd X k a b₂,
    pairTuple_update_right, pairTuple_update_right, pairTuple_update_right, f.map_update_sub]

theorem map_pairTuple_pair_zero {n : ℕ} (f : LieYamagutiCochain R L V (2 * n))
    (X : Fin n → L × L) (k : Fin n) (a : L) :
    f (pairTuple (Function.update X k (a, a))) = 0 :=
  f.map_pair_eq_zero (i := k.val) (by omega) (by simp)

theorem map_pairTuple_pair_antisymm {n : ℕ} (f : LieYamagutiCochain R L V (2 * n))
    (X : Fin n → L × L) (k : Fin n) (a b : L) :
    f (pairTuple (Function.update X k (b, a))) =
      -f (pairTuple (Function.update X k (a, b))) := by
  apply eq_neg_of_add_eq_zero_right
  have h := f.map_pairTuple_pair_zero X k (a + b)
  rw [f.map_pairTuple_update_add_left, f.map_pairTuple_update_add_right,
    f.map_pairTuple_update_add_right, f.map_pairTuple_pair_zero,
    f.map_pairTuple_pair_zero, zero_add, add_zero] at h
  exact h

theorem map_pairOddTuple_update_add_left {n : ℕ} (g : LieYamagutiCochain R L V (2 * n + 1))
    (X : Fin n → L × L) (z : L) (k : Fin n) (a₁ a₂ b : L) :
    g (pairOddTuple (Function.update X k (a₁ + a₂, b)) z) =
      g (pairOddTuple (Function.update X k (a₁, b)) z) +
      g (pairOddTuple (Function.update X k (a₂, b)) z) := by
  rw [update_pair_fst X k (a₁ + a₂) b, update_pair_fst X k a₁ b, update_pair_fst X k a₂ b,
    pairOddTuple_update_left, pairOddTuple_update_left, pairOddTuple_update_left, g.map_update_add]

theorem map_pairOddTuple_update_smul_left {n : ℕ} (g : LieYamagutiCochain R L V (2 * n + 1))
    (X : Fin n → L × L) (z : L) (k : Fin n) (r : R) (a b : L) :
    g (pairOddTuple (Function.update X k (r • a, b)) z) =
      r • g (pairOddTuple (Function.update X k (a, b)) z) := by
  rw [update_pair_fst X k (r • a) b, update_pair_fst X k a b,
    pairOddTuple_update_left, pairOddTuple_update_left, g.map_update_smul]

theorem map_pairOddTuple_update_add_right {n : ℕ} (g : LieYamagutiCochain R L V (2 * n + 1))
    (X : Fin n → L × L) (z : L) (k : Fin n) (a b₁ b₂ : L) :
    g (pairOddTuple (Function.update X k (a, b₁ + b₂)) z) =
      g (pairOddTuple (Function.update X k (a, b₁)) z) +
      g (pairOddTuple (Function.update X k (a, b₂)) z) := by
  rw [update_pair_snd X k a (b₁ + b₂), update_pair_snd X k a b₁, update_pair_snd X k a b₂,
    pairOddTuple_update_right, pairOddTuple_update_right, pairOddTuple_update_right,
    g.map_update_add]

theorem map_pairOddTuple_update_smul_right {n : ℕ} (g : LieYamagutiCochain R L V (2 * n + 1))
    (X : Fin n → L × L) (z : L) (k : Fin n) (r : R) (a b : L) :
    g (pairOddTuple (Function.update X k (a, r • b)) z) =
      r • g (pairOddTuple (Function.update X k (a, b)) z) := by
  rw [update_pair_snd X k a (r • b), update_pair_snd X k a b,
    pairOddTuple_update_right, pairOddTuple_update_right, g.map_update_smul]

theorem map_pairOddTuple_update_sub_left {n : ℕ} (g : LieYamagutiCochain R L V (2 * n + 1))
    (X : Fin n → L × L) (z : L) (k : Fin n) (a₁ a₂ b : L) :
    g (pairOddTuple (Function.update X k (a₁ - a₂, b)) z) =
      g (pairOddTuple (Function.update X k (a₁, b)) z) -
      g (pairOddTuple (Function.update X k (a₂, b)) z) := by
  rw [update_pair_fst X k (a₁ - a₂) b, update_pair_fst X k a₁ b, update_pair_fst X k a₂ b,
    pairOddTuple_update_left, pairOddTuple_update_left, pairOddTuple_update_left, g.map_update_sub]

theorem map_pairOddTuple_update_sub_right {n : ℕ} (g : LieYamagutiCochain R L V (2 * n + 1))
    (X : Fin n → L × L) (z : L) (k : Fin n) (a b₁ b₂ : L) :
    g (pairOddTuple (Function.update X k (a, b₁ - b₂)) z) =
      g (pairOddTuple (Function.update X k (a, b₁)) z) -
      g (pairOddTuple (Function.update X k (a, b₂)) z) := by
  rw [update_pair_snd X k a (b₁ - b₂), update_pair_snd X k a b₁, update_pair_snd X k a b₂,
    pairOddTuple_update_right, pairOddTuple_update_right, pairOddTuple_update_right,
    g.map_update_sub]

theorem map_pairOddTuple_update_add_last {n : ℕ} (g : LieYamagutiCochain R L V (2 * n + 1))
    (X : Fin n → L × L) (z₁ z₂ : L) :
    g (pairOddTuple X (z₁ + z₂)) = g (pairOddTuple X z₁) + g (pairOddTuple X z₂) := by
  rw [pairOddTuple_update_last X z₁ (z₁ + z₂), pairOddTuple_update_last X z₁ z₂,
    g.map_update_add, ← pairOddTuple_update_last]

theorem map_pairOddTuple_update_smul_last {n : ℕ} (g : LieYamagutiCochain R L V (2 * n + 1))
    (X : Fin n → L × L) (r : R) (z : L) :
    g (pairOddTuple X (r • z)) = r • g (pairOddTuple X z) := by
  rw [pairOddTuple_update_last X z (r • z), g.map_update_smul, ← pairOddTuple_update_last]

theorem map_pairOddTuple_update_sub_last {n : ℕ} (g : LieYamagutiCochain R L V (2 * n + 1))
    (X : Fin n → L × L) (z₁ z₂ : L) :
    g (pairOddTuple X (z₁ - z₂)) = g (pairOddTuple X z₁) - g (pairOddTuple X z₂) := by
  rw [pairOddTuple_update_last X z₁ (z₁ - z₂), pairOddTuple_update_last X z₁ z₂,
    g.map_update_sub, ← pairOddTuple_update_last]

theorem map_pairOddTuple_pair_zero {n : ℕ} (g : LieYamagutiCochain R L V (2 * n + 1))
    (X : Fin n → L × L) (z : L) (k : Fin n) (a : L) :
    g (pairOddTuple (Function.update X k (a, a)) z) = 0 :=
  g.map_pair_eq_zero (i := k.val) (by omega) (by simp)

theorem map_pairOddTuple_pair_antisymm {n : ℕ} (g : LieYamagutiCochain R L V (2 * n + 1))
    (X : Fin n → L × L) (z : L) (k : Fin n) (a b : L) :
    g (pairOddTuple (Function.update X k (b, a)) z) =
      -g (pairOddTuple (Function.update X k (a, b)) z) := by
  apply eq_neg_of_add_eq_zero_right
  have h := g.map_pairOddTuple_pair_zero X z k (a + b)
  rw [g.map_pairOddTuple_update_add_left, g.map_pairOddTuple_update_add_right,
    g.map_pairOddTuple_update_add_right, g.map_pairOddTuple_pair_zero,
    g.map_pairOddTuple_pair_zero, zero_add, add_zero] at h
  exact h

/-- Packages a pair-bilinear, pair-alternating function `(Fin n → L × L) → V` into a
`2n`-cochain `LieYamagutiCochain R L V (2 * n)`. -/
@[expose] def ofPairsEven {n : ℕ} (F : (Fin n → L × L) → V)
    (hadd₁ : ∀ X k a₁ a₂ b,
      F (Function.update X k (a₁ + a₂, b)) = F (Function.update X k (a₁, b)) +
        F (Function.update X k (a₂, b)))
    (hsmul₁ : ∀ X k (r : R) a b,
      F (Function.update X k (r • a, b)) = r • F (Function.update X k (a, b)))
    (hadd₂ : ∀ X k a b₁ b₂,
      F (Function.update X k (a, b₁ + b₂)) = F (Function.update X k (a, b₁)) +
        F (Function.update X k (a, b₂)))
    (hsmul₂ : ∀ X k (r : R) a b,
      F (Function.update X k (a, r • b)) = r • F (Function.update X k (a, b)))
    (hpair : ∀ X k a, F (Function.update X k (a, a)) = 0) :
    LieYamagutiCochain R L V (2 * n) where
  toFun x := F (tuplePairs x)
  map_update_add' {inst} x j u v := by
    have hdec : inst = instDecidableEqFin (2 * n) := Subsingleton.elim _ _
    rw [hdec]
    rcases Nat.mod_two_eq_zero_or_one j.val with hj | hj
    · rw [tuplePairs_update_even x j hj (u + v), tuplePairs_update_even x j hj u,
        tuplePairs_update_even x j hj v]
      exact hadd₁ _ _ _ _ _
    · rw [tuplePairs_update_odd x j hj (u + v), tuplePairs_update_odd x j hj u,
        tuplePairs_update_odd x j hj v]
      exact hadd₂ _ _ _ _ _
  map_update_smul' {inst} x j r u := by
    have hdec : inst = instDecidableEqFin (2 * n) := Subsingleton.elim _ _
    rw [hdec]
    rcases Nat.mod_two_eq_zero_or_one j.val with hj | hj
    · rw [tuplePairs_update_even x j hj (r • u), tuplePairs_update_even x j hj u]
      exact hsmul₁ _ _ _ _ _
    · rw [tuplePairs_update_odd x j hj (r • u), tuplePairs_update_odd x j hj u]
      exact hsmul₂ _ _ _ _ _
  map_pair_eq_zero' x i hi heq := by
    have hup : tuplePairs x =
        Function.update (tuplePairs x) ⟨i, by omega⟩
          (x ⟨2 * i, Nat.lt_of_succ_lt hi⟩, x ⟨2 * i, Nat.lt_of_succ_lt hi⟩) := by
      funext k
      by_cases hk : k = ⟨i, by omega⟩
      · subst hk; simp [tuplePairs, heq]
      · simp [hk]
    rw [hup]
    exact hpair _ _ _

@[simp] theorem ofPairsEven_apply {n : ℕ} (F : (Fin n → L × L) → V)
    (h1 : ∀ X k a₁ a₂ b,
      F (Function.update X k (a₁ + a₂, b)) = F (Function.update X k (a₁, b)) +
        F (Function.update X k (a₂, b)))
    (h2 : ∀ X k (r : R) a b,
      F (Function.update X k (r • a, b)) = r • F (Function.update X k (a, b)))
    (h3 : ∀ X k a b₁ b₂,
      F (Function.update X k (a, b₁ + b₂)) = F (Function.update X k (a, b₁)) +
        F (Function.update X k (a, b₂)))
    (h4 : ∀ X k (r : R) a b,
      F (Function.update X k (a, r • b)) = r • F (Function.update X k (a, b)))
    (h5 : ∀ X k a, F (Function.update X k (a, a)) = 0)
    (x : Fin (2 * n) → L) :
    ofPairsEven F h1 h2 h3 h4 h5 x = F (tuplePairs x) := rfl

theorem ofPairsEven_pairTuple {n : ℕ} (F : (Fin n → L × L) → V)
    (h1 : ∀ X k a₁ a₂ b,
      F (Function.update X k (a₁ + a₂, b)) = F (Function.update X k (a₁, b)) +
        F (Function.update X k (a₂, b)))
    (h2 : ∀ X k (r : R) a b,
      F (Function.update X k (r • a, b)) = r • F (Function.update X k (a, b)))
    (h3 : ∀ X k a b₁ b₂,
      F (Function.update X k (a, b₁ + b₂)) = F (Function.update X k (a, b₁)) +
        F (Function.update X k (a, b₂)))
    (h4 : ∀ X k (r : R) a b,
      F (Function.update X k (a, r • b)) = r • F (Function.update X k (a, b)))
    (h5 : ∀ X k a, F (Function.update X k (a, a)) = 0)
    (X : Fin n → L × L) :
    ofPairsEven F h1 h2 h3 h4 h5 (pairTuple X) = F X := by
  simp

/-- Packages a pair-bilinear, pair-alternating, trailing-linear function
`(Fin n → L × L) → L → V` into a `(2n + 1)`-cochain `LieYamagutiCochain R L V (2 * n + 1)`. -/
@[expose] def ofPairsOdd {n : ℕ} (G : (Fin n → L × L) → L → V)
    (hadd₁ : ∀ X z k a₁ a₂ b,
      G (Function.update X k (a₁ + a₂, b)) z = G (Function.update X k (a₁, b)) z +
        G (Function.update X k (a₂, b)) z)
    (hsmul₁ : ∀ X z k (r : R) a b,
      G (Function.update X k (r • a, b)) z = r • G (Function.update X k (a, b)) z)
    (hadd₂ : ∀ X z k a b₁ b₂,
      G (Function.update X k (a, b₁ + b₂)) z = G (Function.update X k (a, b₁)) z +
        G (Function.update X k (a, b₂)) z)
    (hsmul₂ : ∀ X z k (r : R) a b,
      G (Function.update X k (a, r • b)) z = r • G (Function.update X k (a, b)) z)
    (haddz : ∀ X z₁ z₂, G X (z₁ + z₂) = G X z₁ + G X z₂)
    (hsmulz : ∀ X (r : R) z, G X (r • z) = r • G X z)
    (hpair : ∀ X z k a, G (Function.update X k (a, a)) z = 0) :
    LieYamagutiCochain R L V (2 * n + 1) where
  toFun x := G (tuplePairs (Fin.init x)) (x (Fin.last (2 * n)))
  map_update_add' {inst} x j u v := by
    have hdec : inst = instDecidableEqFin (2 * n + 1) := Subsingleton.elim _ _
    rw [hdec]
    refine Fin.lastCases ?_ ?_ j
    · simp only [init_update_last, Function.update_self]
      exact haddz _ _ _
    · intro i
      have hne : Fin.last (2 * n) ≠ i.castSucc := (Fin.castSucc_ne_last i).symm
      simp only [init_update_castSucc, Function.update_apply, hne, ↓reduceIte]
      rcases Nat.mod_two_eq_zero_or_one i.val with hi | hi
      · rw [tuplePairs_update_even _ i hi (u + v), tuplePairs_update_even _ i hi u,
          tuplePairs_update_even _ i hi v]
        exact hadd₁ _ _ _ _ _ _
      · rw [tuplePairs_update_odd _ i hi (u + v), tuplePairs_update_odd _ i hi u,
          tuplePairs_update_odd _ i hi v]
        exact hadd₂ _ _ _ _ _ _
  map_update_smul' {inst} x j r u := by
    have hdec : inst = instDecidableEqFin (2 * n + 1) := Subsingleton.elim _ _
    rw [hdec]
    refine Fin.lastCases ?_ ?_ j
    · simp only [init_update_last, Function.update_self]
      exact hsmulz _ _ _
    · intro i
      have hne : Fin.last (2 * n) ≠ i.castSucc := (Fin.castSucc_ne_last i).symm
      simp only [init_update_castSucc, Function.update_apply, hne, ↓reduceIte]
      rcases Nat.mod_two_eq_zero_or_one i.val with hi | hi
      · rw [tuplePairs_update_even _ i hi (r • u), tuplePairs_update_even _ i hi u]
        exact hsmul₁ _ _ _ _ _ _
      · rw [tuplePairs_update_odd _ i hi (r • u), tuplePairs_update_odd _ i hi u]
        exact hsmul₂ _ _ _ _ _ _
  map_pair_eq_zero' x i hi heq := by
    have hup : tuplePairs (Fin.init x) =
        Function.update (tuplePairs (Fin.init x)) ⟨i, by omega⟩
          (x ⟨2 * i, Nat.lt_of_succ_lt hi⟩, x ⟨2 * i, Nat.lt_of_succ_lt hi⟩) := by
      funext k
      by_cases hk : k = ⟨i, by omega⟩
      · subst hk; simp [tuplePairs, Fin.init_def, heq]
      · simp [hk]
    rw [hup]
    exact hpair _ _ _ _

@[simp] theorem ofPairsOdd_apply {n : ℕ} (G : (Fin n → L × L) → L → V)
    (h1 : ∀ X z k a₁ a₂ b,
      G (Function.update X k (a₁ + a₂, b)) z = G (Function.update X k (a₁, b)) z +
        G (Function.update X k (a₂, b)) z)
    (h2 : ∀ X z k (r : R) a b,
      G (Function.update X k (r • a, b)) z = r • G (Function.update X k (a, b)) z)
    (h3 : ∀ X z k a b₁ b₂,
      G (Function.update X k (a, b₁ + b₂)) z = G (Function.update X k (a, b₁)) z +
        G (Function.update X k (a, b₂)) z)
    (h4 : ∀ X z k (r : R) a b,
      G (Function.update X k (a, r • b)) z = r • G (Function.update X k (a, b)) z)
    (h5 : ∀ X z₁ z₂, G X (z₁ + z₂) = G X z₁ + G X z₂)
    (h6 : ∀ X (r : R) z, G X (r • z) = r • G X z)
    (h7 : ∀ X z k a, G (Function.update X k (a, a)) z = 0)
    (x : Fin (2 * n + 1) → L) :
    ofPairsOdd G h1 h2 h3 h4 h5 h6 h7 x =
      G (tuplePairs (Fin.init x)) (x (Fin.last (2 * n))) := rfl

theorem ofPairsOdd_pairOddTuple {n : ℕ} (G : (Fin n → L × L) → L → V)
    (h1 : ∀ X z k a₁ a₂ b,
      G (Function.update X k (a₁ + a₂, b)) z = G (Function.update X k (a₁, b)) z +
        G (Function.update X k (a₂, b)) z)
    (h2 : ∀ X z k (r : R) a b,
      G (Function.update X k (r • a, b)) z = r • G (Function.update X k (a, b)) z)
    (h3 : ∀ X z k a b₁ b₂,
      G (Function.update X k (a, b₁ + b₂)) z = G (Function.update X k (a, b₁)) z +
        G (Function.update X k (a, b₂)) z)
    (h4 : ∀ X z k (r : R) a b,
      G (Function.update X k (a, r • b)) z = r • G (Function.update X k (a, b)) z)
    (h5 : ∀ X z₁ z₂, G X (z₁ + z₂) = G X z₁ + G X z₂)
    (h6 : ∀ X (r : R) z, G X (r • z) = r • G X z)
    (h7 : ∀ X z k a, G (Function.update X k (a, a)) z = 0)
    (X : Fin n → L × L) (z : L) :
    ofPairsOdd G h1 h2 h3 h4 h5 h6 h7 (pairOddTuple X z) = G X z := by
  simp [pairOddTuple]

end PairHelpers

/-! ### Functorial postcomposition and pullback of cochains -/

section Functoriality

variable {R : Type u} {L : Type v} {L₁ : Type v₁} {L₂ : Type v₂} {L₃ : Type*}
variable {V : Type w} {W : Type w₁} {W' : Type w₂} [CommRing R]
variable [AddCommGroup L] [Module R L]
variable [AddCommGroup L₁] [Module R L₁]
variable [AddCommGroup L₂] [Module R L₂]
variable [AddCommGroup L₃] [Module R L₃]
variable [AddCommGroup V] [Module R V]
variable [AddCommGroup W] [Module R W]
variable [AddCommGroup W'] [Module R W']

/-- Postcomposition of an `m`-cochain with an `R`-linear map `ψ : V →ₗ[R] W`. -/
@[expose] def postcomp {m : ℕ} (ψ : V →ₗ[R] W) :
    LieYamagutiCochain R L V m →ₗ[R] LieYamagutiCochain R L W m where
  toFun f :=
    { toFun := fun x ↦ ψ (f x)
      map_update_add' := fun {inst} x i a b ↦ by
        have hdec : inst = instDecidableEqFin m := Subsingleton.elim _ _
        rw [hdec]
        simp only [map_update_add, map_add]
      map_update_smul' := fun {inst} x i r a ↦ by
        have hdec : inst = instDecidableEqFin m := Subsingleton.elim _ _
        rw [hdec]
        simp only [map_update_smul, map_smul, RingHom.id_apply]
      map_pair_eq_zero' := fun x i hi heq ↦ by rw [f.map_pair_eq_zero hi heq, map_zero] }
  map_add' _ _ := ext fun _ ↦ map_add ψ _ _
  map_smul' _ _ := ext fun _ ↦ map_smul ψ _ _

@[simp] theorem postcomp_apply {m : ℕ} (ψ : V →ₗ[R] W) (f : LieYamagutiCochain R L V m)
    (x : Fin m → L) : postcomp ψ f x = ψ (f x) := rfl

@[simp] theorem postcomp_id {m : ℕ} (f : LieYamagutiCochain R L V m) :
    postcomp (LinearMap.id : V →ₗ[R] V) f = f := rfl

theorem postcomp_comp {m : ℕ} (ψ₂ : W →ₗ[R] W') (ψ₁ : V →ₗ[R] W)
    (f : LieYamagutiCochain R L V m) :
    postcomp (ψ₂.comp ψ₁) f = postcomp ψ₂ (postcomp ψ₁ f) := rfl

/-- Pullback of an `m`-cochain along an `R`-linear map `φ : L₁ →ₗ[R] L₂`. -/
@[expose] def pullback {m : ℕ} (φ : L₁ →ₗ[R] L₂) :
    LieYamagutiCochain R L₂ V m →ₗ[R] LieYamagutiCochain R L₁ V m where
  toFun f :=
    { toFun := fun x ↦ f (φ ∘ x)
      map_update_add' := fun {inst} x i a b ↦ by
        have hdec : inst = instDecidableEqFin m := Subsingleton.elim _ _
        rw [hdec]
        simp only [Function.comp_update, map_add, f.map_update_add]
      map_update_smul' := fun {inst} x i r a ↦ by
        have hdec : inst = instDecidableEqFin m := Subsingleton.elim _ _
        rw [hdec]
        simp only [Function.comp_update, map_smul, f.map_update_smul, RingHom.id_apply]
      map_pair_eq_zero' := fun x i hi heq ↦
        f.map_pair_eq_zero hi (congrArg φ heq) }
  map_add' _ _ := ext fun _ ↦ rfl
  map_smul' _ _ := ext fun _ ↦ rfl

@[simp] theorem pullback_apply {m : ℕ} (φ : L₁ →ₗ[R] L₂) (f : LieYamagutiCochain R L₂ V m)
    (x : Fin m → L₁) : pullback φ f x = f (φ ∘ x) := rfl

@[simp] theorem pullback_id {m : ℕ} (f : LieYamagutiCochain R L V m) :
    pullback (LinearMap.id : L →ₗ[R] L) f = f := rfl

theorem pullback_comp {m : ℕ} (φ₂ : L₂ →ₗ[R] L₃) (φ₁ : L₁ →ₗ[R] L₂)
    (f : LieYamagutiCochain R L₃ V m) :
    pullback (φ₂.comp φ₁) f = pullback φ₁ (pullback φ₂ f) := rfl

theorem postcomp_pullback {m : ℕ} (ψ : V →ₗ[R] W) (φ : L₁ →ₗ[R] L₂)
    (f : LieYamagutiCochain R L₂ V m) :
    postcomp ψ (pullback φ f) = pullback φ (postcomp ψ f) := rfl

@[simp] theorem toOne_postcomp (ψ : V →ₗ[R] W) (f : LieYamagutiCochain R L V 1) :
    toOne (postcomp ψ f) = ψ.comp (toOne f) := rfl

@[simp] theorem toOne_pullback (φ : L₁ →ₗ[R] L₂) (f : LieYamagutiCochain R L₂ V 1) :
    toOne (pullback φ f) = (toOne f).comp φ := rfl

theorem pullback_pairTuple {n : ℕ} (φ : L₁ →ₗ[R] L₂)
    (f : LieYamagutiCochain R L₂ V (2 * n)) (X : Fin n → L₁ × L₁) :
    pullback φ f (pairTuple X) = f (pairTuple (fun k ↦ (φ (X k).1, φ (X k).2))) := by
  rw [pullback_apply, pairTuple_comp]

theorem pullback_pairOddTuple {n : ℕ} (φ : L₁ →ₗ[R] L₂)
    (g : LieYamagutiCochain R L₂ V (2 * n + 1)) (X : Fin n → L₁ × L₁) (z : L₁) :
    pullback φ g (pairOddTuple X z) =
      g (pairOddTuple (fun k ↦ (φ (X k).1, φ (X k).2)) (φ z)) := by
  rw [pullback_apply, pairOddTuple_comp]

end Functoriality

end LieYamagutiCochain

/-! ### Diagonal 1-cochains and paired cochain modules -/

section CochainGroups

variable (R : Type u) (L : Type v) (V : Type w) [CommRing R]
variable [AddCommGroup L] [Module R L] [AddCommGroup V] [Module R V]

/-- Diagonal `1`-cochains `C(L, V) = {(f, f) ∈ C¹(L, V) × C¹(L, V)}`. -/
@[ext]
structure LieYamagutiDiagCochain where
  /-- The underlying `1`-cochain (both components of the diagonal pair `(f, f)`). -/
  toCochain : LieYamagutiCochain R L V 1

/-- Paired `(2n, 2n+1)`-cochains `C^{(2n, 2n+1)}(L, V) = C^{2n}(L, V) × C^{2n+1}(L, V)`. -/
abbrev LieYamagutiPairedCochain (n : ℕ) : Type _ :=
  LieYamagutiCochain R L V (2 * n) × LieYamagutiCochain R L V (2 * n + 1)

namespace LieYamagutiDiagCochain

variable {R L V}

instance instZero : Zero (LieYamagutiDiagCochain R L V) := ⟨⟨0⟩⟩

instance instInhabited : Inhabited (LieYamagutiDiagCochain R L V) := ⟨0⟩

instance instAdd : Add (LieYamagutiDiagCochain R L V) := ⟨fun f g ↦ ⟨f.toCochain + g.toCochain⟩⟩

instance instNeg : Neg (LieYamagutiDiagCochain R L V) := ⟨fun f ↦ ⟨-f.toCochain⟩⟩

instance instSub : Sub (LieYamagutiDiagCochain R L V) := ⟨fun f g ↦ ⟨f.toCochain - g.toCochain⟩⟩

instance instSMul : SMul R (LieYamagutiDiagCochain R L V) := ⟨fun r f ↦ ⟨r • f.toCochain⟩⟩

@[simp] theorem toCochain_zero : (0 : LieYamagutiDiagCochain R L V).toCochain = 0 := rfl

@[simp] theorem toCochain_add (f g : LieYamagutiDiagCochain R L V) :
    (f + g).toCochain = f.toCochain + g.toCochain := rfl

@[simp] theorem toCochain_neg (f : LieYamagutiDiagCochain R L V) :
    (-f).toCochain = -f.toCochain := rfl

@[simp] theorem toCochain_sub (f g : LieYamagutiDiagCochain R L V) :
    (f - g).toCochain = f.toCochain - g.toCochain := rfl

@[simp] theorem toCochain_smul (r : R) (f : LieYamagutiDiagCochain R L V) :
    (r • f).toCochain = r • f.toCochain := rfl

instance instAddCommGroup : AddCommGroup (LieYamagutiDiagCochain R L V) where
  add_assoc _ _ _ := LieYamagutiDiagCochain.ext (add_assoc _ _ _)
  zero_add _ := LieYamagutiDiagCochain.ext (zero_add _)
  add_zero _ := LieYamagutiDiagCochain.ext (add_zero _)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel _ := LieYamagutiDiagCochain.ext (neg_add_cancel _)
  add_comm _ _ := LieYamagutiDiagCochain.ext (add_comm _ _)
  sub_eq_add_neg _ _ := LieYamagutiDiagCochain.ext (sub_eq_add_neg _ _)

instance instModule : Module R (LieYamagutiDiagCochain R L V) where
  one_smul _ := LieYamagutiDiagCochain.ext (one_smul _ _)
  mul_smul _ _ _ := LieYamagutiDiagCochain.ext (mul_smul _ _ _)
  smul_zero _ := LieYamagutiDiagCochain.ext (smul_zero _)
  smul_add _ _ _ := LieYamagutiDiagCochain.ext (smul_add _ _ _)
  add_smul _ _ _ := LieYamagutiDiagCochain.ext (add_smul _ _ _)
  zero_smul _ := LieYamagutiDiagCochain.ext (zero_smul _ _)

/-- Canonical `R`-linear equivalence `C(L, V) ≃ₗ[R] (L →ₗ[R] V)`. -/
@[expose] def diagEquiv : LieYamagutiDiagCochain R L V ≃ₗ[R] (L →ₗ[R] V) where
  toFun f := LieYamagutiCochain.toOne f.toCochain
  invFun f := ⟨LieYamagutiCochain.ofOne f⟩
  left_inv f := LieYamagutiDiagCochain.ext (LieYamagutiCochain.ofOne_toOne f.toCochain)
  right_inv f := LieYamagutiCochain.toOne_ofOne f
  map_add' _ _ := LinearMap.ext fun _ ↦ rfl
  map_smul' _ _ := LinearMap.ext fun _ ↦ rfl

@[simp] theorem diagEquiv_apply (f : LieYamagutiDiagCochain R L V) :
    diagEquiv f = LieYamagutiCochain.toOne f.toCochain := rfl

@[simp] theorem diagEquiv_symm_apply (f : L →ₗ[R] V) :
    (diagEquiv.symm f).toCochain = LieYamagutiCochain.ofOne f := rfl

/-- Postcomposition of a diagonal `1`-cochain by `ψ : V →ₗ[R] W`. -/
@[expose] def postcomp {W : Type w₁} [AddCommGroup W] [Module R W] (ψ : V →ₗ[R] W) :
    LieYamagutiDiagCochain R L V →ₗ[R] LieYamagutiDiagCochain R L W where
  toFun f := ⟨LieYamagutiCochain.postcomp ψ f.toCochain⟩
  map_add' _ _ := LieYamagutiDiagCochain.ext (map_add _ _ _)
  map_smul' _ _ := LieYamagutiDiagCochain.ext (map_smul _ _ _)

@[simp] theorem postcomp_toCochain {W : Type w₁} [AddCommGroup W] [Module R W]
    (ψ : V →ₗ[R] W) (f : LieYamagutiDiagCochain R L V) :
    (postcomp ψ f).toCochain = LieYamagutiCochain.postcomp ψ f.toCochain := rfl

/-- Pullback of a diagonal `1`-cochain along `φ : L₁ →ₗ[R] L₂`. -/
@[expose] def pullback {L₁ : Type v₁} {L₂ : Type v₂} [AddCommGroup L₁] [Module R L₁]
    [AddCommGroup L₂] [Module R L₂] (φ : L₁ →ₗ[R] L₂) :
    LieYamagutiDiagCochain R L₂ V →ₗ[R] LieYamagutiDiagCochain R L₁ V where
  toFun f := ⟨LieYamagutiCochain.pullback φ f.toCochain⟩
  map_add' _ _ := LieYamagutiDiagCochain.ext (map_add _ _ _)
  map_smul' _ _ := LieYamagutiDiagCochain.ext (map_smul _ _ _)

@[simp] theorem pullback_toCochain {L₁ : Type v₁} {L₂ : Type v₂} [AddCommGroup L₁] [Module R L₁]
    [AddCommGroup L₂] [Module R L₂] (φ : L₁ →ₗ[R] L₂) (f : LieYamagutiDiagCochain R L₂ V) :
    (pullback φ f).toCochain = LieYamagutiCochain.pullback φ f.toCochain := rfl

end LieYamagutiDiagCochain

namespace LieYamagutiCochain

variable {R L V}

/-- Postcomposition of a paired `(2n, 2n+1)`-cochain by `ψ : V →ₗ[R] W`. -/
@[expose] def pairedPostcomp {W : Type w₁} [AddCommGroup W] [Module R W] {n : ℕ} (ψ : V →ₗ[R] W) :
    LieYamagutiPairedCochain R L V n →ₗ[R] LieYamagutiPairedCochain R L W n :=
  LinearMap.prodMap (postcomp ψ) (postcomp ψ)

@[simp] theorem pairedPostcomp_fst {W : Type w₁} [AddCommGroup W] [Module R W] {n : ℕ}
    (ψ : V →ₗ[R] W) (fg : LieYamagutiPairedCochain R L V n) :
    (pairedPostcomp ψ fg).1 = postcomp ψ fg.1 := rfl

@[simp] theorem pairedPostcomp_snd {W : Type w₁} [AddCommGroup W] [Module R W] {n : ℕ}
    (ψ : V →ₗ[R] W) (fg : LieYamagutiPairedCochain R L V n) :
    (pairedPostcomp ψ fg).2 = postcomp ψ fg.2 := rfl

/-- Pullback of a paired `(2n, 2n+1)`-cochain along `φ : L₁ →ₗ[R] L₂`. -/
@[expose] def pairedPullback {L₁ : Type v₁} {L₂ : Type v₂} [AddCommGroup L₁] [Module R L₁]
    [AddCommGroup L₂] [Module R L₂] {n : ℕ} (φ : L₁ →ₗ[R] L₂) :
    LieYamagutiPairedCochain R L₂ V n →ₗ[R] LieYamagutiPairedCochain R L₁ V n :=
  LinearMap.prodMap (pullback φ) (pullback φ)

@[simp] theorem pairedPullback_fst {L₁ : Type v₁} {L₂ : Type v₂} [AddCommGroup L₁] [Module R L₁]
    [AddCommGroup L₂] [Module R L₂] {n : ℕ} (φ : L₁ →ₗ[R] L₂)
    (fg : LieYamagutiPairedCochain R L₂ V n) :
    (pairedPullback φ fg).1 = pullback φ fg.1 := rfl

@[simp] theorem pairedPullback_snd {L₁ : Type v₁} {L₂ : Type v₂} [AddCommGroup L₁] [Module R L₁]
    [AddCommGroup L₂] [Module R L₂] {n : ℕ} (φ : L₁ →ₗ[R] L₂)
    (fg : LieYamagutiPairedCochain R L₂ V n) :
    (pairedPullback φ fg).2 = pullback φ fg.2 := rfl

end LieYamagutiCochain

end CochainGroups

end PaperLib
