module

public import TauCeti.RingTheory.CyclicCohomology.Matrix

import TauCeti.Data.Fin.Basic

/-!
# Corner Pullback and Loday's Matrix Prism Contracting Homotopy

For an associative `R`-algebra `A`, an `R`-module `M`, and a finite index type `ι`, this module
constructs the single-corner nonunital algebra embedding `matrixCornerNonUnitalAlgHom`
(`a ↦ E_{r,r}(a)`), the induced cochain pullback `matrixCornerCochainPullback`, and Loday's matrix
prism contracting homotopy `matrixPrismHomotopy` between `id` and `(- # Tr) ∘ E_{r,r}^*` on matrix
Hochschild cochains when `A` is unital.

## Main declarations

* `TauCeti.matrixCornerNonUnitalAlgHom`, `TauCeti.matrixCornerCochainPullback`.
* `TauCeti.matrixCornerCochainPullback_matrixCochainExtension`,
  `TauCeti.hochschildCoboundary_matrixCornerCochainPullback`.
* `TauCeti.matrixPrismTuple`, `TauCeti.matrixPrismStep`, `TauCeti.matrixPrismHomotopy`.
* `TauCeti.matrixPrismHomotopy_hochschildCoboundary_zero`,
  `TauCeti.hochschildCoboundary_matrixPrismHomotopy_add`.
-/

public section

open scoped BigOperators

namespace TauCeti

/-! ### Corner embedding and cochain pullback -/

/-- The corner nonunital algebra homomorphism `ι_r : A →ₙₐ[R] Matrix ι ι A` (`a ↦ E_{r,r}(a)`). -/
def matrixCornerNonUnitalAlgHom (R A ι : Type*) [Semiring R] [NonUnitalNonAssocSemiring A]
    [Module R A] [Fintype ι] [DecidableEq ι] (r : ι) : A →ₙₐ[R] Matrix ι ι A :=
  { Matrix.singleLinearMap R r r with
    map_zero' := Matrix.single_zero r r
    map_mul' a b := (Matrix.single_mul_single_same a r r r b).symm }

/-- Evaluating `matrixCornerNonUnitalAlgHom R A ι r` at `a` yields `Matrix.single r r a`. -/
@[simp, grind =] theorem matrixCornerNonUnitalAlgHom_apply (R A ι : Type*) [Semiring R]
    [NonUnitalNonAssocSemiring A] [Module R A] [Fintype ι] [DecidableEq ι] (r : ι) (a : A) :
    matrixCornerNonUnitalAlgHom R A ι r a = Matrix.single r r a := (rfl)

section CornerPullback
variable {R A M ι : Type*} [Semiring R] [AddCommMonoid A] [Module R A] [AddCommMonoid M]
  [Module R M] [SMulCommClass R R M] [DecidableEq ι]

/-- Pullback `ι_r^* : C^n(Matrix ι ι A; M) →ₗ[R] C^n(A; M)` along `a ↦ Matrix.single r r a`. -/
def matrixCornerCochainPullback (r : ι) (n : ℕ) :
    MultilinearMap (RingHom.id R) (fun _ : Fin (n + 1) ↦ Matrix ι ι A) M →ₗ[R]
      MultilinearMap (RingHom.id R) (fun _ : Fin (n + 1) ↦ A) M :=
  { toFun Ψ := Ψ.compLinearMap fun _ ↦ Matrix.singleLinearMap R r r
    map_add' _ _ := rfl, map_smul' _ _ := rfl }

/-- Explicit `compLinearMap` formula for `matrixCornerCochainPullback`. -/
theorem matrixCornerCochainPullback_def (r : ι) (n : ℕ)
    (Ψ : MultilinearMap (RingHom.id R) (fun _ : Fin (n + 1) ↦ Matrix ι ι A) M) :
    matrixCornerCochainPullback r n Ψ =
      Ψ.compLinearMap fun _ ↦ Matrix.singleLinearMap R r r := (rfl)

/-- Pointwise evaluation of `matrixCornerCochainPullback r n Ψ` on a tuple `a`. -/
@[simp, grind =] theorem matrixCornerCochainPullback_apply (r : ι) (n : ℕ)
    (Ψ : MultilinearMap (RingHom.id R) (fun _ : Fin (n + 1) ↦ Matrix ι ι A) M) (a : Fin (n + 1) →
      A) :
    matrixCornerCochainPullback r n Ψ a = Ψ fun j ↦ Matrix.single r r (a j) := (rfl)

/-- Pulling back `φ # Tr` along any diagonal corner `r` recovers `φ`. -/
@[simp] theorem matrixCornerCochainPullback_matrixCochainExtension [Fintype ι] (r : ι) (n : ℕ)
    (φ : MultilinearMap (RingHom.id R) (fun _ : Fin (n + 1) ↦ A) M) :
    matrixCornerCochainPullback r n (matrixCochainExtension ι n φ) = φ := by ext a; simp
end CornerPullback

section CornerPullbackAlgebra
variable {R A M ι : Type*} [Semiring R] [NonUnitalNonAssocSemiring A] [Module R A]
  [AddCommGroup M] [Module R M] [SMulCommClass R R M] [DecidableEq ι]

/-- Corner pullback preserves cyclic cochains. -/
theorem matrixCornerCochainPullback_mem_cyclicCochains (r : ι) {n : ℕ}
    {Ψ : MultilinearMap (RingHom.id R) (fun _ : Fin (n + 1) ↦ Matrix ι ι A) M}
    (hΨ : Ψ ∈ cyclicCochains R (Matrix ι ι A) M n) :
    matrixCornerCochainPullback r n Ψ ∈ cyclicCochains R A M n :=
  compLinearMap_mem_cyclicCochains (Matrix.singleLinearMap R r r) hΨ

/-- On cyclic cochains, pullback along `matrixCornerNonUnitalAlgHom` agrees with
`matrixCornerCochainPullback` on the underlying multilinear cochain. -/
theorem coe_cyclicCochainsMap_matrixCornerNonUnitalAlgHom [Fintype ι] (r : ι) (n : ℕ)
    (Ψ : cyclicCochains R (Matrix ι ι A) M n) :
    (cyclicCochainsMap M (matrixCornerNonUnitalAlgHom R A ι r : A →ₗ[R] Matrix ι ι A) n Ψ :
        MultilinearMap (RingHom.id R) (fun _ : Fin (n + 1) ↦ A) M) =
      matrixCornerCochainPullback r n Ψ.1 := by ext a; simp

/-- Corner pullback commutes with the Hochschild coboundary. -/
theorem hochschildCoboundary_matrixCornerCochainPullback [IsScalarTower R A A]
    [SMulCommClass R A A] [Fintype ι] (r : ι) (n : ℕ)
    (Ψ : MultilinearMap (RingHom.id R) (fun _ : Fin (n + 1) ↦ Matrix ι ι A) M) :
    hochschildCoboundary R A M n (matrixCornerCochainPullback r n Ψ) =
      matrixCornerCochainPullback r (n + 1) (hochschildCoboundary R (Matrix ι ι A) M n Ψ) :=
  hochschildCoboundary_compLinearMap (matrixCornerNonUnitalAlgHom R A ι r) Ψ
end CornerPullbackAlgebra

/-! ### Loday's matrix prism contracting homotopy -/

section PrismTuple
variable {A ι : Type*} [Zero A] [One A] [DecidableEq ι]

/-- Loday's matrix prism tuple `T_{r,i}(X; q, p) ∈ (Matrix ι ι A)^{n+2}`: slot `0` is
`E_{q,r}((X 0)_{q, p 0})`, slots `1 ≤ k ≤ i` are `E_{r,r}((X k)_{p (k-1), p k})`, slot `i + 1` is
`E_{r, p i}(1)`, and slots `k > i + 1` are `X (k - 1)`. -/
def matrixPrismTuple (r : ι) {n : ℕ} (i : Fin (n + 1)) (X : Fin (n + 1) → Matrix ι ι A)
    (q : ι) (p : Fin (i + 1) → ι) : Fin (n + 2) → Matrix ι ι A :=
  Fin.cons (Matrix.single q r (X 0 q (p 0))) fun k : Fin (n + 1) ↦
    if hk : k < i then Matrix.single r r
      (X ⟨(k : ℕ) + 1, by omega⟩ (p ⟨(k : ℕ), by omega⟩) (p ⟨(k : ℕ) + 1, by omega⟩))
    else if k = i then Matrix.single r (p (Fin.last i)) 1 else X k

/-- Explicit defining formula for `matrixPrismTuple`. -/
theorem matrixPrismTuple_def (r : ι) {n : ℕ} (i : Fin (n + 1)) (X : Fin (n + 1) → Matrix ι ι A)
    (q : ι) (p : Fin (i + 1) → ι) : matrixPrismTuple r i X q p =
      Fin.cons (Matrix.single q r (X 0 q (p 0))) fun k : Fin (n + 1) ↦
        if hk : k < i then Matrix.single r r
          (X ⟨(k : ℕ) + 1, by omega⟩ (p ⟨(k : ℕ), by omega⟩) (p ⟨(k : ℕ) + 1, by omega⟩))
        else if k = i then Matrix.single r (p (Fin.last i)) 1 else X k := (rfl)

/-- Slot `0` of `matrixPrismTuple r i X q p` is `Matrix.single q r (X 0 q (p 0))`. -/
@[simp, grind =] theorem matrixPrismTuple_zero (r : ι) {n : ℕ} (i : Fin (n + 1))
    (X : Fin (n + 1) → Matrix ι ι A) (q : ι) (p : Fin (i + 1) → ι) :
    matrixPrismTuple r i X q p 0 = Matrix.single q r (X 0 q (p 0)) := (rfl)

/-- For `k < i`, slot `k.succ` of `matrixPrismTuple r i X q p` places
`(X (k + 1))_{p k, p (k + 1)}` at the `(r, r)` entry. -/
@[simp] theorem matrixPrismTuple_succ_of_lt (r : ι) {n : ℕ} (i : Fin (n + 1))
    (X : Fin (n + 1) → Matrix ι ι A) (q : ι) (p : Fin (i + 1) → ι) {k : Fin (n + 1)} (hk : k < i) :
    matrixPrismTuple r i X q p k.succ = Matrix.single r r
      (X ⟨(k : ℕ) + 1, by omega⟩ (p ⟨(k : ℕ), by omega⟩) (p ⟨(k : ℕ) + 1, by omega⟩)) := by
  simp [matrixPrismTuple, hk]

/-- Slot `i.succ` of `matrixPrismTuple r i X q p` is `Matrix.single r (p (Fin.last i)) 1`. -/
@[simp] theorem matrixPrismTuple_succ_self (r : ι) {n : ℕ} (i : Fin (n + 1))
    (X : Fin (n + 1) → Matrix ι ι A) (q : ι) (p : Fin (i + 1) → ι) :
    matrixPrismTuple r i X q p i.succ = Matrix.single r (p (Fin.last i)) 1 := by
  simp [matrixPrismTuple]

/-- For `i < k`, slot `k.succ` of `matrixPrismTuple r i X q p` is `X k`. -/
@[simp] theorem matrixPrismTuple_succ_of_gt (r : ι) {n : ℕ} (i : Fin (n + 1))
    (X : Fin (n + 1) → Matrix ι ι A) (q : ι) (p : Fin (i + 1) → ι) {k : Fin (n + 1)} (hk : i < k) :
    matrixPrismTuple r i X q p k.succ = X k := by
  simp [matrixPrismTuple, not_lt_of_gt hk, ne_of_gt hk]
end PrismTuple

section PrismStep
variable {R A M ι : Type*} [Semiring R] [AddCommMonoid A] [One A] [Module R A]
  [AddCommMonoid M] [Module R M] [SMulCommClass R R M] [Fintype ι] [DecidableEq ι]

private def matrixPrismSlotMap (r : ι) {n : ℕ} (i : Fin (n + 1)) (q : ι) (p : Fin (i + 1) → ι)
    (u : Fin (n + 1)) : Matrix ι ι A →ₗ[R] Matrix ι ι A :=
  if u = 0 then Matrix.singleLinearMap R q r ∘ₗ Matrix.entryLinearMap R A q (p 0)
  else if hu : u ≤ i then Matrix.singleLinearMap R r r ∘ₗ
    Matrix.entryLinearMap R A (p ⟨(u : ℕ) - 1, by omega⟩) (p ⟨(u : ℕ), by omega⟩)
  else LinearMap.id

private def insertNthMultilinear {n : ℕ} (j : Fin (n + 2)) (v : Matrix ι ι A)
    (Ψ : MultilinearMap (RingHom.id R) (fun _ : Fin (n + 2) ↦ Matrix ι ι A) M) :
    MultilinearMap (RingHom.id R) (fun _ : Fin (n + 1) ↦ Matrix ι ι A) M :=
  MultilinearMap.mk' (fun X ↦ Ψ (j.insertNth (α := fun _ ↦ Matrix ι ι A) v X))
    (fun X u Y Z ↦ by
      have h (W) := Fin.insertNth_update (α := fun _ ↦ Matrix ι ι A) j v u W X
      rw [h, h, h, Ψ.map_update_add])
    (fun X u c Y ↦ by
      have h (W) := Fin.insertNth_update (α := fun _ ↦ Matrix ι ι A) j v u W X
      rw [h, h, Ψ.map_update_smul])

/-- The `i`-th prism step operator `h_{r,i} : C^{n+1}(Matrix ι ι A; M) →ₗ[R] C^n`. -/
noncomputable def matrixPrismStep (r : ι) (n : ℕ) (i : Fin (n + 1)) :
    MultilinearMap (RingHom.id R) (fun _ : Fin (n + 2) ↦ Matrix ι ι A) M →ₗ[R]
      MultilinearMap (RingHom.id R) (fun _ : Fin (n + 1) ↦ Matrix ι ι A) M :=
  { toFun Ψ := ∑ q : ι, ∑ p : Fin (i + 1) → ι,
      (insertNthMultilinear i.succ (Matrix.single r (p (Fin.last i)) 1) Ψ).compLinearMap
        (matrixPrismSlotMap (R := R) r i q p)
    map_add' _ _ := by ext X; simp [insertNthMultilinear, Finset.sum_add_distrib]
    map_smul' _ _ := by ext X; simp [insertNthMultilinear, Finset.smul_sum] }

/-- Pointwise evaluation of `matrixPrismStep r n i Ψ` as a double sum over `matrixPrismTuple`. -/
@[simp, grind =] theorem matrixPrismStep_apply (r : ι) (n : ℕ) (i : Fin (n + 1))
    (Ψ : MultilinearMap (RingHom.id R) (fun _ : Fin (n + 2) ↦ Matrix ι ι A) M)
    (X : Fin (n + 1) → Matrix ι ι A) :
    matrixPrismStep r n i Ψ X = ∑ q : ι, ∑ p : Fin (i + 1) → ι, Ψ (matrixPrismTuple r i X q p) := by
  simp only [matrixPrismStep, LinearMap.coe_mk, AddHom.coe_mk, sum_apply,
    MultilinearMap.compLinearMap_apply, insertNthMultilinear, MultilinearMap.mk'_apply]
  refine Finset.sum_congr rfl fun q _ ↦
    Finset.sum_congr rfl fun p _ ↦ congrArg Ψ (funext fun k ↦ ?_)
  cases k using Fin.cases with
  | zero =>
    rw [(Fin.succAbove_ne_zero_zero (Fin.succ_ne_zero i)).symm, Fin.insertNth_apply_succAbove]
    simp [matrixPrismSlotMap]
  | succ k =>
    rcases lt_trichotomy k i with hlt | rfl | hgt
    · rw [matrixPrismTuple_succ_of_lt r i X q p hlt]
      have hlt_nat : (k : ℕ) < (i : ℕ) := hlt; let k1 : Fin (n + 1) := ⟨(k : ℕ) + 1, by omega⟩
      have hne : k1 ≠ 0 := Fin.ne_of_val_ne (by simp [k1])
      have hle : k1 ≤ i := Nat.succ_le_of_lt hlt_nat
      rw [show k.succ = i.succ.succAbove k1 by
        ext; simp only [k1, Fin.val_succAbove, Fin.val_succ]; split_ifs <;> omega,
        Fin.insertNth_apply_succAbove]; simp [matrixPrismSlotMap, hne, hle, k1]
    · simp
    · rw [matrixPrismTuple_succ_of_gt r i X q p hgt]; have hgt_nat : (i : ℕ) < (k : ℕ) := hgt
      have hne : k ≠ 0 := fun h ↦ by subst h; simp at hgt_nat
      rw [show k.succ = i.succ.succAbove k by
        ext; simp only [Fin.val_succAbove, Fin.val_succ]; split_ifs <;> omega,
        Fin.insertNth_apply_succAbove]; simp [matrixPrismSlotMap, hne, not_le_of_gt hgt]
end PrismStep

section PrismHomotopy
variable {R A M ι : Type*} [Semiring R] [AddCommMonoid A] [One A] [Module R A]
  [AddCommGroup M] [Module R M] [SMulCommClass R R M] [Fintype ι] [DecidableEq ι]

/-- Loday's total matrix prism contracting homotopy `h_r = ∑ i, (-1)^i • h_{r,i}`. -/
noncomputable def matrixPrismHomotopy (r : ι) (n : ℕ) :
    MultilinearMap (RingHom.id R) (fun _ : Fin (n + 2) ↦ Matrix ι ι A) M →ₗ[R]
      MultilinearMap (RingHom.id R) (fun _ : Fin (n + 1) ↦ Matrix ι ι A) M :=
  ∑ i : Fin (n + 1), (-1 : ℤ) ^ (i : ℕ) • matrixPrismStep r n i

/-- Explicit alternating-sum formula for `matrixPrismHomotopy`. -/
theorem matrixPrismHomotopy_def (r : ι) (n : ℕ) :
    matrixPrismHomotopy (R := R) (A := A) (M := M) r n =
      ∑ i : Fin (n + 1), (-1 : ℤ) ^ (i : ℕ) • matrixPrismStep r n i := (rfl)

/-- Pointwise evaluation of `matrixPrismHomotopy r n Ψ` as an alternating sum of
`matrixPrismStep` terms. -/
@[simp, grind =] theorem matrixPrismHomotopy_apply (r : ι) (n : ℕ)
    (Ψ : MultilinearMap (RingHom.id R) (fun _ : Fin (n + 2) ↦ Matrix ι ι A) M)
    (X : Fin (n + 1) → Matrix ι ι A) : matrixPrismHomotopy r n Ψ X =
      ∑ i : Fin (n + 1), (-1 : ℤ) ^ (i : ℕ) • matrixPrismStep r n i Ψ X := by
  simp [matrixPrismHomotopy]
end PrismHomotopy

section PrismIdentity
variable {R A M ι : Type*} [Semiring R] [NonAssocSemiring A] [Module R A] [IsScalarTower R A A]
  [SMulCommClass R A A] [AddCommGroup M] [Module R M] [SMulCommClass R R M]
  [Fintype ι] [DecidableEq ι]

private def prismGen (q₀ r : ι) {n : ℕ} (i : ℕ) (hi : i ≤ n) (X : Fin (n + 1) → Matrix ι ι A)
    (q : ι) (p : Fin (i + 1) → ι) : Fin (n + 2) → Matrix ι ι A :=
  matrixPrismTuple r ⟨i, Nat.lt_succ_of_le hi⟩ (Function.update X 0
    (Matrix.of fun a b ↦ if a = q₀ then X 0 q b else 0)) q₀ p

omit [Semiring R] [Module R A] [IsScalarTower R A A] [SMulCommClass R A A] [AddCommGroup M]
  [Module R M] [SMulCommClass R R M] [Fintype ι] in
private lemma prismGen_eq (r : ι) {n : ℕ} (i : ℕ) (hi : i ≤ n) (X : Fin (n + 1) → Matrix ι ι A)
    (q : ι) (p : Fin (i + 1) → ι) :
    prismGen q r i hi X q p = matrixPrismTuple r ⟨i, Nat.lt_succ_of_le hi⟩ X q p := by
  funext x; cases x using Fin.cases with
  | zero => simp [prismGen, matrixPrismTuple]
  | succ k =>
    simp only [prismGen, matrixPrismTuple, Fin.cons_succ]
    split_ifs with hk1 hk2
    · rw [Function.update_of_ne (Fin.ne_of_val_ne (Nat.succ_ne_zero k))]
    · rfl
    · have hpos : (0 : Fin (n + 1)) < k :=
        Nat.zero_lt_of_lt (lt_of_le_of_ne (not_lt.1 hk1) fun h ↦ hk2 (Fin.ext h.symm))
      rw [Function.update_of_ne (ne_of_gt hpos)]

omit [Semiring R] [Module R A] [IsScalarTower R A A] [SMulCommClass R A A] [AddCommGroup M]
  [Module R M] [SMulCommClass R R M] [Fintype ι] in
private lemma prismGen_zero (q₀ r : ι) {n : ℕ} (X : Fin (n + 1) → Matrix ι ι A)
    (q : ι) (p : Fin 1 → ι) : prismGen q₀ r 0 (Nat.zero_le n) X q p =
      Fin.cons (Matrix.single q₀ r (X 0 q (p 0)))
        (Fin.cons (Matrix.single r (p 0) 1) (Fin.tail X)) := by
  funext x; cases x using Fin.cases with
  | zero => simp [prismGen, matrixPrismTuple]
  | succ m => cases m using Fin.cases with
    | zero => simp [prismGen, matrixPrismTuple]
    | succ k => simp [prismGen, matrixPrismTuple, Fin.tail, Fin.succ_ne_zero]

omit [Semiring R] [Module R A] [IsScalarTower R A A] [SMulCommClass R A A] [AddCommGroup M]
  [Module R M] [SMulCommClass R R M] [Fintype ι] in
private lemma prismGen_succ_cons (q₀ r : ι) {n i : ℕ} (hi : i + 1 ≤ n + 1)
    (X : Fin (n + 2) → Matrix ι ι A) (q p₀ : ι) (p' : Fin (i + 1) → ι) :
    prismGen q₀ r (i + 1) hi X q (Fin.cons p₀ p') =
      Fin.cons (Matrix.single q₀ r (X 0 q p₀))
        (prismGen r r i (Nat.le_of_succ_le_succ hi) (Fin.tail X) p₀ p') := by
  funext x; cases x using Fin.cases with
  | zero => simp [prismGen]
  | succ m => cases m using Fin.cases with
    | zero => simp [prismGen, matrixPrismTuple, Fin.tail]
    | succ k =>
      simp only [Fin.cons_succ, prismGen, matrixPrismTuple, Fin.tail, Fin.lt_def, Fin.ext_iff,
        Fin.val_succ, add_lt_add_iff_right, add_left_inj]
      split_ifs with hk1 hk2
      · rw [Function.update_of_ne (Fin.ne_of_val_ne (by simp : (k : ℕ) + 2 ≠ 0)),
          Function.update_of_ne (Fin.ne_of_val_ne (by simp : (k : ℕ) + 1 ≠ 0))]; rfl
      · rfl
      · have hk0 : (k : ℕ) ≠ 0 := fun h ↦ hk2 (by omega)
        rw [Function.update_of_ne (Fin.succ_ne_zero _),
          Function.update_of_ne (Fin.ne_of_val_ne hk0)]; rfl

omit [IsScalarTower R A A] [SMulCommClass R A A] [SMulCommClass R R M] in
private def consMultilinear {n : ℕ} (v : Matrix ι ι A)
    (Ψ : MultilinearMap (RingHom.id R) (fun _ : Fin (n + 2) ↦ Matrix ι ι A) M) :
    MultilinearMap (RingHom.id R) (fun _ : Fin (n + 1) ↦ Matrix ι ι A) M :=
  MultilinearMap.mk' (fun Y ↦ Ψ (Fin.cons v Y))
    (fun Y k U V ↦ by simp [Fin.cons_update, Ψ.map_update_add])
    (fun Y k c U ↦ by simp [Fin.cons_update, Ψ.map_update_smul])

private lemma single_one_mul_eq_sum (r p₀ : ι) (Y : Matrix ι ι A) :
    Matrix.single r p₀ (1 : A) * Y = ∑ s : ι, Matrix.single r s (Y p₀ s) := by
  ext a b; rw [Matrix.sum_apply]; by_cases hra : r = a
  · subst hra; rw [Matrix.single_mul_apply_same, one_mul, Finset.sum_eq_single b] <;>
      simp +contextual
  · rw [Matrix.single_mul_apply_of_ne _ _ _ _ _ (Ne.symm hra), Finset.sum_eq_zero]
    intro s _; simp [hra]

private lemma mul_single_eq_sum (Y : Matrix ι ι A) (q r : ι) (x : A) :
    Y * Matrix.single q r x = ∑ s : ι, Matrix.single s r (Y s q * x) := by
  ext a b; rw [Matrix.sum_apply]; by_cases hbr : b = r
  · subst hbr; rw [Matrix.mul_single_apply_same, Finset.sum_eq_single a] <;> simp +contextual
  · rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ hbr, Finset.sum_eq_zero]
    intro s _; simp [Ne.symm hbr]

omit [Semiring R] [Module R A] [IsScalarTower R A A] [SMulCommClass R A A] [AddCommGroup M]
  [Module R M] [SMulCommClass R R M] [DecidableEq ι] in
private lemma face_zero_cons {n : ℕ} (x y : Matrix ι ι A) (Z : Fin n → Matrix ι ι A) :
    hochschildFace 0 (Fin.cons x (Fin.cons y Z)) = Fin.cons (x * y) Z := by
  funext k; rw [← Fin.castSucc_zero, hochschildFace_castSucc]
  cases k using Fin.cases with
  | zero => rw [Fin.contractNth_apply_of_eq _ _ _ _ rfl]; rfl
  | succ k => rw [Fin.contractNth_apply_of_gt _ _ _ _ (Fin.succ_pos k)]; rfl

omit [IsScalarTower R A A] [SMulCommClass R A A] [SMulCommClass R R M] in
private lemma sum_single_update_zero {m : ℕ}
    (Ψ : MultilinearMap (RingHom.id R) (fun _ : Fin (m + 1) ↦ Matrix ι ι A) M)
    (X : Fin (m + 1) → Matrix ι ι A) :
    (∑ q : ι, ∑ p : Fin 1 → ι,
      Ψ (Function.update X 0 (Matrix.single q (p 0) (X 0 q (p 0))))) = Ψ X := by
  conv_rhs => rw [show X = Function.update X 0 (∑ q, ∑ p₀, Matrix.single q p₀ (X 0 q p₀)) by
    rw [← Matrix.matrix_eq_sum_single (X 0), Function.update_eq_self]]
  rw [Ψ.map_update_sum]; refine Finset.sum_congr rfl fun q _ ↦ ?_; rw [Ψ.map_update_sum]
  exact (Equiv.funUnique (Fin 1) ι).sum_comp fun p₀ ↦
    Ψ (Function.update X 0 (Matrix.single q p₀ (X 0 q p₀)))

/-- **Degree-zero prism homotopy identity:** `h_r (b_0 Ψ) = Ψ - (ι_r^* Ψ) # Tr`. -/
theorem matrixPrismHomotopy_hochschildCoboundary_zero (r : ι)
    (Ψ : MultilinearMap (RingHom.id R) (fun _ : Fin 1 ↦ Matrix ι ι A) M) :
    matrixPrismHomotopy r 0 (hochschildCoboundary R (Matrix ι ι A) M 0 Ψ) =
      Ψ - matrixCochainExtension ι 0 (matrixCornerCochainPullback r 0 Ψ) := by
  ext X; rw [matrixPrismHomotopy_apply, Fin.sum_univ_one]
  simp only [Fin.val_zero, pow_zero, one_smul, matrixPrismStep_apply,
    hochschildCoboundary_zero_apply, Finset.sum_sub_distrib, sub_apply]
  let i0 : Fin 1 := 0; let e0 : (Fin ((i0 : ℕ) + 1) → ι) ≃ ι := Equiv.funUnique (Fin 1) ι
  congr 1
  · rw [← sum_single_update_zero Ψ X]
    refine Finset.sum_congr rfl fun q _ ↦
      Finset.sum_congr rfl fun p _ ↦ congrArg Ψ (funext fun k ↦ ?_)
    fin_cases k
    change matrixPrismTuple r i0 X q p 0 * matrixPrismTuple r i0 X q p i0.succ = _
    simp only [matrixPrismTuple_zero, matrixPrismTuple_succ_self, Matrix.single_mul_single_same,
      mul_one]; rfl
  · rw [matrixCochainExtension_apply]; simp only [matrixCornerCochainPullback_apply]
    change ∑ q : ι, ∑ p : Fin ((i0 : ℕ) + 1) → ι,
        Ψ (fun _ ↦ matrixPrismTuple r i0 X q p i0.succ * matrixPrismTuple r i0 X q p 0) = _
    rw [← (Equiv.funUnique (Fin 1) ι).symm.sum_comp]; refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [Finset.sum_eq_single (e0.symm q)]
    · simp only [matrixPrismTuple_succ_self, matrixPrismTuple_zero]
      change Ψ (fun _ ↦ Matrix.single r q 1 * Matrix.single q r (X 0 q q)) = _
      rw [Matrix.single_mul_single_same, one_mul]
      exact congrArg Ψ (funext fun j ↦ by fin_cases j; rfl)
    · intro p _ hp
      rw [matrixPrismTuple_succ_self, matrixPrismTuple_zero, Matrix.single_mul_single_of_ne 1 r _ q
        (fun h ↦ hp (funext fun j ↦ by fin_cases j; exact h))]
      exact Ψ.map_coord_zero 0 rfl
    · intro h; exact (h (Finset.mem_univ _)).elim

private lemma matrixPrismStep_zero_coface_zero (r : ι) (n : ℕ)
    (Ψ : MultilinearMap (RingHom.id R) (fun _ : Fin (n + 2) ↦ Matrix ι ι A) M)
    (X : Fin (n + 2) → Matrix ι ι A) :
    matrixPrismStep r (n + 1) 0 (hochschildCoface R (Matrix ι ι A) M 0 Ψ) X = Ψ X := by
  rw [matrixPrismStep_apply, ← sum_single_update_zero Ψ X]; simp only [hochschildCoface_apply]
  change ∑ q : ι, ∑ p : Fin 1 → ι,
      Ψ (hochschildFace 0 (matrixPrismTuple r 0 X q p)) = _
  refine Finset.sum_congr rfl fun q _ ↦
    Finset.sum_congr rfl fun p _ ↦ congrArg Ψ (funext fun k ↦ ?_)
  rw [show matrixPrismTuple r 0 X q p = prismGen q r 0 (Nat.zero_le (n + 1)) X q p from
      (prismGen_eq r 0 (Nat.zero_le (n + 1)) X q p).symm,
    prismGen_zero, ← Fin.cons_self_tail (Fin.tail X), face_zero_cons,
    Matrix.single_mul_single_same, mul_one]
  cases k using Fin.cases with
  | zero => simp
  | succ k => cases k using Fin.cases <;> simp [Fin.tail]

private lemma matrixPrismStep_last_coface_last (r : ι) (n : ℕ)
    (Ψ : MultilinearMap (RingHom.id R) (fun _ : Fin (n + 2) ↦ Matrix ι ι A) M)
    (X : Fin (n + 2) → Matrix ι ι A) :
    matrixPrismStep r (n + 1) (Fin.last (n + 1))
        (hochschildCoface R (Matrix ι ι A) M (Fin.last (n + 2)) Ψ) X =
      matrixCochainExtension ι (n + 1) (matrixCornerCochainPullback r (n + 1) Ψ) X := by
  rw [matrixPrismStep_apply, matrixCochainExtension_apply]
  simp only [hochschildCoface_apply, matrixCornerCochainPullback_apply]
  rw [← (Fin.consEquiv (fun _ : Fin (n + 2) ↦ ι)).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  change ∑ p : Fin (n + 2) → ι,
    Ψ (hochschildFace (Fin.last (n + 2)) (matrixPrismTuple r (Fin.last (n + 1)) X q p)) = _
  rw [← (Fin.snocEquiv (fun _ : Fin (n + 2) ↦ ι)).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun p' _ ↦ ?_; rw [Finset.sum_eq_single q]
  · congr 1; funext k; rw [hochschildFace_last]
    cases k using Fin.cases with
    | zero =>
      simp only [Fin.cons_zero, Fin.consEquiv_apply, Fin.snocEquiv_apply, matrixPrismTuple_zero]
      rw [show Fin.last (n + 2) = (Fin.last (n + 1)).succ from (Fin.succ_last (n + 1)).symm,
        matrixPrismTuple_succ_self]
      change Matrix.single r (@Fin.snoc _ (fun _ ↦ ι) p' q (Fin.last (n + 1))) 1 *
        Matrix.single q r (X 0 q (@Fin.snoc _ (fun _ ↦ ι) p' q 0)) = _
      rw [Fin.snoc_last (α := fun _ ↦ ι) q p', show @Fin.snoc _ (fun _ ↦ ι) p' q 0 = p' 0 by simp,
        show finRotate (n + 2) 0 = (0 : Fin (n + 1)).succ from Fin.finRotate_castSucc 0,
        Fin.cons_succ, Matrix.single_mul_single_same, one_mul]
    | succ k =>
      simp only [Fin.cons_succ, Fin.consEquiv_apply, Fin.snocEquiv_apply]
      rw [matrixPrismTuple_succ_of_lt r (Fin.last (n + 1)) X q _ (Fin.castSucc_lt_last k)]; congr 2
      · exact Fin.snoc_castSucc (α := fun _ ↦ ι) q p' k
      · rcases eq_or_ne k (Fin.last n) with rfl | hkne
        · rw [Fin.succ_last, finRotate_last, Fin.cons_zero]
          exact Fin.snoc_last (α := fun _ ↦ ι) q p'
        · obtain ⟨m, rfl⟩ := Fin.exists_castSucc_eq.2 hkne
          rw [show m.castSucc.succ = m.succ.castSucc from rfl, Fin.finRotate_castSucc,
            Fin.cons_succ]
          exact Fin.snoc_castSucc (α := fun _ ↦ ι) q p' m.succ
  · intro s _ hsq; apply Ψ.map_coord_zero 0; simp only [Fin.snocEquiv_apply]
    rw [hochschildFace_last, Fin.cons_zero, matrixPrismTuple_zero,
      show Fin.last (n + 2) = (Fin.last (n + 1)).succ from (Fin.succ_last (n + 1)).symm,
      matrixPrismTuple_succ_self]
    change Matrix.single r (@Fin.snoc _ (fun _ ↦ ι) p' s (Fin.last (n + 1))) 1 * _ = 0
    rw [Fin.snoc_last (α := fun _ ↦ ι) s p']; exact Matrix.single_mul_single_of_ne 1 r s q hsq _
  · intro h; exact (h (Finset.mem_univ _)).elim

omit [IsScalarTower R A A] [SMulCommClass R A A] [SMulCommClass R R M] in
private lemma prismGen_diag (r : ι) :
    ∀ {n i : ℕ} (hi : i ≤ n) (q₀ q : ι)
      (Ψ : MultilinearMap (RingHom.id R) (fun _ : Fin (n + 2) ↦ Matrix ι ι A) M)
      (X : Fin (n + 2) → Matrix ι ι A),
      (∑ p : Fin ((i + 1) + 1) → ι,
        Ψ (hochschildFace ⟨i + 1, by omega⟩ (prismGen q₀ r (i + 1) (Nat.succ_le_succ hi) X q p))) =
      (∑ p : Fin (i + 1) → ι,
        Ψ (hochschildFace ⟨i + 1, by omega⟩ (prismGen q₀ r i (Nat.le_succ_of_le hi) X q p)))
  | n, 0, _, q₀, q, Ψ, X => by
    have hj : (⟨1, by omega⟩ : Fin (n + 3)) = (0 : Fin (n + 1)).succ.castSucc := rfl
    rw [← (Fin.consEquiv (fun _ : Fin 2 ↦ ι)).sum_comp, Fintype.sum_prod_type,
      ← (Equiv.funUnique (Fin 1) ι).symm.sum_comp]
    refine Finset.sum_congr rfl fun p₀ _ ↦ ?_
    rw [← (Equiv.funUnique (Fin 1) ι).symm.sum_comp]
    have hL (s : ι) : hochschildFace ⟨1, by omega⟩
        (prismGen q₀ r 1 (Nat.succ_le_succ (Nat.zero_le n)) X q
          (Fin.cons p₀ ((Equiv.funUnique (Fin 1) ι).symm s))) =
        Fin.cons (Matrix.single q₀ r (X 0 q p₀))
          (Fin.cons (Matrix.single r s (X 1 p₀ s)) (Fin.tail (Fin.tail X))) := by
      rw [hj, prismGen_succ_cons, prismGen_zero, hochschildFace_succ_castSucc_cons,
        Fin.castSucc_zero, face_zero_cons]; simp [Fin.tail]
    have hR : hochschildFace ⟨1, by omega⟩
        (prismGen q₀ r 0 (Nat.zero_le (n + 1)) X q ((Equiv.funUnique (Fin 1) ι).symm p₀)) =
        Fin.cons (Matrix.single q₀ r (X 0 q p₀))
          (Fin.cons (∑ s : ι, Matrix.single r s (X 1 p₀ s)) (Fin.tail (Fin.tail X))) := by
      rw [hj, prismGen_zero, hochschildFace_succ_castSucc_cons, Fin.castSucc_zero,
        ← Fin.cons_self_tail (Fin.tail X), face_zero_cons]; simp [single_one_mul_eq_sum, Fin.tail]
    simp only [Fin.consEquiv_apply]; simp_rw [hL]; rw [hR]
    let Z : Fin (n + 2) → Matrix ι ι A :=
      Fin.cons (Matrix.single q₀ r (X 0 q p₀)) (Fin.cons 0 (Fin.tail (Fin.tail X)))
    have hupd (Y : Matrix ι ι A) :
        Fin.cons (Matrix.single q₀ r (X 0 q p₀)) (Fin.cons Y (Fin.tail (Fin.tail X))) =
          Function.update Z 1 Y := by
      funext k; cases k using Fin.cases with
      | zero => simp [Z]
      | succ k => cases k using Fin.cases with
        | zero => rfl
        | succ k =>
          rw [Function.update_of_ne (Fin.ne_of_val_ne (by simp : (k : ℕ) + 2 ≠ 1))]; rfl
    rw [hupd (∑ s, _), Ψ.map_update_sum]
    exact Finset.sum_congr rfl fun s _ ↦ congrArg Ψ (hupd _)
  | n + 1, i + 1, hi, q₀, q, Ψ, X => by
    have hj : (⟨i + 2, by omega⟩ : Fin (n + 4)) =
        (⟨i + 1, by omega⟩ : Fin (n + 2)).succ.castSucc := rfl
    rw [← (Fin.consEquiv (fun _ : Fin (i + 3) ↦ ι)).sum_comp, Fintype.sum_prod_type,
      ← (Fin.consEquiv (fun _ : Fin (i + 2) ↦ ι)).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun p₀ _ ↦ ?_
    simp only [Fin.consEquiv_apply, prismGen_succ_cons, hj, hochschildFace_succ_castSucc_cons]
    exact prismGen_diag r (Nat.le_of_succ_le_succ hi) r p₀
      (consMultilinear (Matrix.single q₀ r (X 0 q p₀)) Ψ) (Fin.tail X)

omit [Semiring R] [Module R A] [IsScalarTower R A A] [SMulCommClass R A A] [AddCommGroup M]
  [Module R M] [SMulCommClass R R M] in
private lemma prismGen_lt :
    ∀ {n i m : ℕ} (him : i < m) (hm : m ≤ n) (q₀ r q : ι)
      (X : Fin (n + 2) → Matrix ι ι A) (p : Fin (i + 1) → ι),
      hochschildFace ⟨m + 1, by omega⟩ (prismGen q₀ r i (by omega) X q p) =
        prismGen q₀ r i (by omega) (hochschildFace ⟨m, by omega⟩ X) q p
  | _, _, 0, him, _, _, _, _, _, _ => by omega
  | 0, _, _ + 1, _, hm, _, _, _, _, _ => by omega
  | n + 1, 0, m + 1, _, hm, q₀, r, q, X, p => by
    have hm1 : (⟨m + 2, by omega⟩ : Fin (n + 4)) =
        (⟨m + 1, by omega⟩ : Fin (n + 2)).succ.castSucc := rfl
    have hm1' : (⟨m + 1, by omega⟩ : Fin (n + 2)).castSucc =
        (⟨m, by omega⟩ : Fin (n + 1)).succ.castSucc := rfl
    have hm0 : (⟨m + 1, by omega⟩ : Fin (n + 3)) =
        (⟨m, by omega⟩ : Fin (n + 1)).succ.castSucc := rfl
    rw [prismGen_zero, prismGen_zero, hm1, hochschildFace_succ_castSucc_cons,
      hm1', hochschildFace_succ_castSucc_cons, hm0, ← Fin.cons_self_tail X,
      hochschildFace_succ_castSucc_cons]; simp
  | n + 1, i + 1, m + 1, him, hm, q₀, r, q, X, p => by
    have hm1 : (⟨m + 2, by omega⟩ : Fin (n + 4)) =
        (⟨m + 1, by omega⟩ : Fin (n + 2)).succ.castSucc := rfl
    have hm1' : (⟨m + 1, by omega⟩ : Fin (n + 2)).castSucc = ⟨m + 1, by omega⟩ := rfl
    have hm0 : (⟨m + 1, by omega⟩ : Fin (n + 3)) =
        (⟨m, by omega⟩ : Fin (n + 1)).succ.castSucc := rfl
    rw [← Fin.cons_self_tail p, prismGen_succ_cons, hm1, hochschildFace_succ_castSucc_cons,
      hm1', prismGen_lt (Nat.lt_of_succ_lt_succ him) (Nat.le_of_succ_le_succ hm) r r (p 0)
        (Fin.tail X) (Fin.tail p), hm0]
    have h0 : hochschildFace (⟨m, by omega⟩ : Fin (n + 1)).succ.castSucc X 0 = X 0 := by
      rw [hochschildFace_castSucc,
        Fin.contractNth_apply_of_lt _ _ _ _ (Nat.zero_lt_succ m)]; rfl
    have ht : Fin.tail (hochschildFace (⟨m, by omega⟩ : Fin (n + 1)).succ.castSucc X) =
        hochschildFace ⟨m, by omega⟩ (Fin.tail X) := by
      rw [← Fin.cons_self_tail X, hochschildFace_succ_castSucc_cons, Fin.tail_cons, Fin.tail_cons]
      rfl
    rw [← h0, ← ht, ← prismGen_succ_cons, Fin.cons_self_tail]

private lemma matrixPrismStep_castSucc_coface_last (r : ι) (n : ℕ) (u : Fin (n + 1))
    (Ψ : MultilinearMap (RingHom.id R) (fun _ : Fin (n + 2) ↦ Matrix ι ι A) M)
    (X : Fin (n + 2) → Matrix ι ι A) :
    matrixPrismStep r (n + 1) u.castSucc
        (hochschildCoface R (Matrix ι ι A) M (Fin.last (n + 2)) Ψ) X =
      matrixPrismStep r n u Ψ (hochschildFace (Fin.last (n + 1)) X) := by
  simp only [matrixPrismStep_apply, hochschildCoface_apply]
  change ∑ q : ι, ∑ p : Fin ((u : ℕ) + 1) → ι,
      Ψ (hochschildFace (Fin.last (n + 2)) (matrixPrismTuple r u.castSucc X q p)) = _
  have hlhs (q : ι) (p : Fin ((u : ℕ) + 1) → ι) :
      Ψ (hochschildFace (Fin.last (n + 2)) (matrixPrismTuple r u.castSucc X q p)) =
        ∑ s : ι, Ψ (Function.update
          (matrixPrismTuple r u (hochschildFace (Fin.last (n + 1)) X) s p) 0
          (Matrix.single s r (X (Fin.last (n + 1)) s q * X 0 q (p 0)))) := by
    rw [show hochschildFace (Fin.last (n + 2)) (matrixPrismTuple r u.castSucc X q p) =
        Function.update (matrixPrismTuple r u (hochschildFace (Fin.last (n + 1)) X) q p) 0
          (∑ s : ι, Matrix.single s r (X (Fin.last (n + 1)) s q * X 0 q (p 0))) by
      funext k; rw [hochschildFace_last]
      cases k using Fin.cases with
      | zero =>
        simp only [Fin.cons_zero, Function.update_self, matrixPrismTuple_zero]
        rw [show Fin.last (n + 2) = (Fin.last (n + 1)).succ from (Fin.succ_last (n + 1)).symm,
          matrixPrismTuple_succ_of_gt r u.castSucc X q p (Fin.castSucc_lt_last u),
          mul_single_eq_sum]
      | succ k =>
        rw [Fin.cons_succ, Function.update_of_ne (Fin.succ_ne_zero k)]
        rcases lt_trichotomy k u with hku | rfl | hku
        · rw [matrixPrismTuple_succ_of_lt r u.castSucc X q p (Fin.castSucc_lt_castSucc_iff.2 hku),
            matrixPrismTuple_succ_of_lt r u _ q p hku, hochschildFace_last]; rfl
        · rw [show k.castSucc.succ = k.castSucc.succ from rfl,
            matrixPrismTuple_succ_self, matrixPrismTuple_succ_self]; rfl
        · rw [matrixPrismTuple_succ_of_gt r u.castSucc X q p (Fin.castSucc_lt_castSucc_iff.2 hku),
            matrixPrismTuple_succ_of_gt r u _ q p hku, hochschildFace_last]
          obtain ⟨m, rfl⟩ := Fin.eq_succ_of_ne_zero (Fin.ne_zero_of_lt hku); simp, Ψ.map_update_sum]
    refine Finset.sum_congr rfl fun s _ ↦ congrArg Ψ (funext fun k ↦ ?_)
    cases k using Fin.cases with
    | zero => simp
    | succ k =>
      simp only [Function.update_of_ne (Fin.succ_ne_zero k)]
      rcases lt_trichotomy k u with hku | rfl | hku <;> simp [*]
  simp_rw [hlhs]; rw [Finset.sum_comm]; conv_lhs => arg 2; ext p; rw [Finset.sum_comm]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_
  rw [← Ψ.map_update_sum]; congr 1
  rw [Function.update_eq_self_iff, matrixPrismTuple_zero, hochschildFace_last,
    Fin.cons_zero, Matrix.mul_apply]
  exact (map_sum (Matrix.singleAddMonoidHom (α := A) s r) _ _).symm

omit [IsScalarTower R A A] [SMulCommClass R A A] [SMulCommClass R R M] in
private lemma prismGen_le (r : ι) :
    ∀ {n i j : ℕ} (hji : j ≤ i) (hi : i ≤ n) (q₀ q : ι)
      (Ψ : MultilinearMap (RingHom.id R) (fun _ : Fin (n + 2) ↦ Matrix ι ι A) M)
      (X : Fin (n + 2) → Matrix ι ι A),
      (∑ p : Fin ((i + 1) + 1) → ι,
        Ψ (hochschildFace ⟨j, by omega⟩ (prismGen q₀ r (i + 1) (Nat.succ_le_succ hi) X q p))) =
      (∑ p : Fin (i + 1) → ι,
        Ψ (prismGen q₀ r i hi (hochschildFace ⟨j, by omega⟩ X) q p))
  | n, i, 0, _, hi, q₀, q, Ψ, X => by
    rw [← (Fin.consEquiv (fun _ : Fin (i + 2) ↦ ι)).sum_comp, Fintype.sum_prod_type,
      Finset.sum_comm]; refine Finset.sum_congr rfl fun p' _ ↦ ?_
    have hf (s : ι) : hochschildFace 0
        (prismGen q₀ r (i + 1) (Nat.succ_le_succ hi) X q (Fin.cons s p')) =
        Function.update (prismGen q₀ r i hi (hochschildFace 0 X) q p') 0
          (Matrix.single q₀ r (X 0 q s * X 1 s (p' 0))) := by
      rw [prismGen_succ_cons,
        ← Fin.cons_self_tail (prismGen r r i hi (Fin.tail X) s p'), face_zero_cons]
      have h0 : prismGen r r i hi (Fin.tail X) s p' 0 = Matrix.single r r (X 1 s (p' 0)) := by
        simp [prismGen, matrixPrismTuple, Fin.tail]
      have htail : Fin.tail (prismGen r r i hi (Fin.tail X) s p') =
          Fin.tail (prismGen q₀ r i hi (hochschildFace 0 X) q p') := by
        funext k; simp only [Fin.tail, prismGen, matrixPrismTuple, Fin.cons_succ]
        split_ifs with hk1 hk2
        · rw [Function.update_of_ne (Fin.ne_of_val_ne (Nat.succ_ne_zero k)),
            Function.update_of_ne (Fin.ne_of_val_ne (Nat.succ_ne_zero k)),
            ← Fin.castSucc_zero, hochschildFace_castSucc,
            Fin.contractNth_apply_of_gt _ _ _ _ (Nat.zero_lt_succ k)]; rfl
        · rfl
        · have hpos : (0 : Fin (n + 1)) < k :=
            Nat.zero_lt_of_lt (lt_of_le_of_ne (not_lt.1 hk1) fun h ↦ hk2 (Fin.ext h.symm))
          rw [Function.update_of_ne (ne_of_gt hpos), Function.update_of_ne (ne_of_gt hpos),
            ← Fin.castSucc_zero, hochschildFace_castSucc,
            Fin.contractNth_apply_of_gt _ _ _ _ hpos]; rfl
      rw [h0, Matrix.single_mul_single_same, htail]
      funext k; cases k using Fin.cases with | zero => rfl | succ k => simp [Fin.tail]
    simp only [Fin.consEquiv_apply, show (⟨0, by omega⟩ : Fin (n + 3)) = 0 from rfl,
      show (⟨0, by omega⟩ : Fin (n + 2)) = 0 from rfl, hf, ← Ψ.map_update_sum]
    congr 1; rw [Function.update_eq_self_iff]
    simp only [prismGen, matrixPrismTuple, Fin.cons_zero, Function.update_self, Matrix.of_apply,
      ↓reduceIte]
    have hc : hochschildFace 0 X 0 = X 0 * X 1 := by
      rw [← Fin.castSucc_zero, hochschildFace_castSucc]
      exact Fin.contractNth_apply_of_eq 0 (· * ·) X 0 rfl
    rw [hc, Matrix.mul_apply]
    exact (map_sum (Matrix.singleAddMonoidHom (α := A) q₀ r) _ _).symm
  | 0, _, _ + 1, hji, hi, _, _, _, _ => by omega
  | _ + 1, 0, _ + 1, hji, _, _, _, _, _ => by omega
  | n + 1, i + 1, j + 1, hji, hi, q₀, q, Ψ, X => by
    have hj1 : (⟨j + 1, by omega⟩ : Fin (n + 4)) =
        (⟨j, by omega⟩ : Fin (n + 2)).succ.castSucc := rfl
    have hj0 : (⟨j + 1, by omega⟩ : Fin (n + 3)) =
        (⟨j, by omega⟩ : Fin (n + 1)).succ.castSucc := rfl
    rw [← (Fin.consEquiv (fun _ : Fin (i + 3) ↦ ι)).sum_comp, Fintype.sum_prod_type,
      ← (Fin.consEquiv (fun _ : Fin (i + 2) ↦ ι)).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun p₀ _ ↦ ?_
    simp only [Fin.consEquiv_apply, prismGen_succ_cons, hj1, hochschildFace_succ_castSucc_cons, hj0]
    have h0 : hochschildFace (⟨j, by omega⟩ : Fin (n + 1)).succ.castSucc X 0 = X 0 := by
      rw [hochschildFace_castSucc,
        Fin.contractNth_apply_of_lt _ _ _ _ (Nat.zero_lt_succ j)]; rfl
    have htail : Fin.tail (hochschildFace (⟨j, by omega⟩ : Fin (n + 1)).succ.castSucc X) =
        hochschildFace ⟨j, by omega⟩ (Fin.tail X) := by
      rw [← Fin.cons_self_tail X, hochschildFace_succ_castSucc_cons, Fin.tail_cons, Fin.tail_cons]
      rfl
    rw [h0, htail]
    exact prismGen_le r (Nat.le_of_succ_le_succ hji) (Nat.le_of_succ_le_succ hi) r p₀
      (consMultilinear (Matrix.single q₀ r (X 0 q p₀)) Ψ) (Fin.tail X)

private lemma prism_double_sum_cancel {G_M : Type*} [AddCommGroup G_M] (n : ℕ)
    (G : Fin (n + 2) → Fin (n + 2) → G_M) (H : Fin (n + 1) → Fin (n + 1) → G_M)
    (hdiag : ∀ u : Fin (n + 1), G u.castSucc u.succ = -G u.succ u.succ)
    (hle : ∀ {j u : Fin (n + 1)}, j ≤ u → G u.succ j.castSucc = -H j u)
    (hlt : ∀ {u m : Fin (n + 1)}, u < m → G u.castSucc m.succ = -H m u) :
    (∑ i : Fin (n + 2), ∑ j : Fin (n + 2), G i j) =
      G 0 0 - ∑ j : Fin (n + 1), ∑ u : Fin (n + 1), H j u := by
  induction n with
  | zero =>
    rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_one, Fin.sum_univ_one]
    have hd := hdiag 0; have hl := hle (le_rfl : (0 : Fin 1) ≤ 0)
    simp only [Fin.castSucc_zero, Fin.succ_zero_eq_one] at hd hl; rw [hd, hl]; abel
  | succ n ih =>
    have ih' := ih (fun i j ↦ G i.castSucc j.castSucc) (fun j u ↦ H j.castSucc u.castSucc)
      (fun u ↦ hdiag u.castSucc)
      (fun {j u} hju ↦ hle (Fin.castSucc_le_castSucc_iff.2 hju))
      (fun {u m} hum ↦ hlt (Fin.castSucc_lt_castSucc_iff.2 hum))
    rw [Fin.castSucc_zero] at ih'
    rw [Fin.sum_univ_castSucc]; simp_rw [Fin.sum_univ_castSucc (n := n + 2)]
    simp only [Finset.sum_add_distrib, ih']
    have hrow : (∑ j : Fin (n + 2), G (Fin.last (n + 2)) j.castSucc) =
        -∑ j : Fin (n + 2), H j (Fin.last (n + 1)) := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun j _ ↦ hle (Fin.le_last j)
    have hcol : (∑ i : Fin (n + 2), G i.castSucc (Fin.last (n + 2))) =
        -G (Fin.last (n + 2)) (Fin.last (n + 2)) -
          ∑ u : Fin (n + 1), H (Fin.last (n + 1)) u.castSucc := by
      rw [Fin.sum_univ_castSucc, ← Fin.succ_last (n + 1), hdiag (Fin.last (n + 1)),
        Fin.succ_last, sub_eq_add_neg, add_comm, ← Finset.sum_neg_distrib]
      congr 1; refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [← Fin.succ_last (n + 1)]; exact hlt (Fin.castSucc_lt_last u)
    have hH : (∑ j : Fin (n + 2), ∑ u : Fin (n + 2), H j u) =
        (∑ j : Fin (n + 1), ∑ u : Fin (n + 1), H j.castSucc u.castSucc) +
        (∑ u : Fin (n + 1), H (Fin.last (n + 1)) u.castSucc) +
        (∑ j : Fin (n + 2), H j (Fin.last (n + 1))) := by
      rw [Fin.sum_univ_castSucc (f := fun j : Fin (n + 2) ↦ H j (Fin.last (n + 1)))]
      nth_rw 1 [Fin.sum_univ_castSucc]; simp_rw [Fin.sum_univ_castSucc (n := n + 1)]
      simp only [Finset.sum_add_distrib]; abel
    rw [hrow, hcol, hH]; abel

/-- **Positive-degree prism homotopy identity:**
`b_n (h_r Ψ) + h_r (b_{n+1} Ψ) = Ψ - (ι_r^* Ψ) # Tr`. -/
theorem hochschildCoboundary_matrixPrismHomotopy_add (r : ι) (n : ℕ)
    (Ψ : MultilinearMap (RingHom.id R) (fun _ : Fin (n + 2) ↦ Matrix ι ι A) M) :
    hochschildCoboundary R (Matrix ι ι A) M n (matrixPrismHomotopy r n Ψ) +
      matrixPrismHomotopy r (n + 1) (hochschildCoboundary R (Matrix ι ι A) M (n + 1) Ψ) =
      Ψ - matrixCochainExtension ι (n + 1) (matrixCornerCochainPullback r (n + 1) Ψ) := by
  ext X; simp only [add_apply, sub_apply]
  have hb_eq : hochschildCoboundary R (Matrix ι ι A) M (n + 1) Ψ =
      ∑ j : Fin (n + 3), (-1 : ℤ) ^ (j : ℕ) • hochschildCoface R (Matrix ι ι A) M j Ψ := by
    ext Y; simp
  have h1 : hochschildCoboundary R (Matrix ι ι A) M n (matrixPrismHomotopy r n Ψ) X =
      (∑ j : Fin (n + 1), ∑ u : Fin (n + 1),
        (-1 : ℤ) ^ ((j : ℕ) + (u : ℕ)) • matrixPrismStep r n u Ψ (hochschildFace j.castSucc X)) +
      ∑ u : Fin (n + 1), (-1 : ℤ) ^ (n + 1 + (u : ℕ)) •
        matrixPrismStep r n u Ψ (hochschildFace (Fin.last (n + 1)) X) := by
    rw [hochschildCoboundary_apply, Fin.sum_univ_castSucc]
    simp only [matrixPrismHomotopy_apply, Finset.smul_sum, smul_smul, ← pow_add,
      Fin.val_castSucc, Fin.val_last]
  have h2 : matrixPrismHomotopy r (n + 1) (hochschildCoboundary R (Matrix ι ι A) M (n + 1) Ψ) X =
      (∑ i : Fin (n + 2), ∑ j : Fin (n + 2), (-1 : ℤ) ^ ((i : ℕ) + (j : ℕ)) •
          matrixPrismStep r (n + 1) i (hochschildCoface R (Matrix ι ι A) M j.castSucc Ψ) X) +
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ ((i : ℕ) + (n + 2)) •
        matrixPrismStep r (n + 1) i
          (hochschildCoface R (Matrix ι ι A) M (Fin.last (n + 2)) Ψ) X := by
    rw [hb_eq, matrixPrismHomotopy_apply]
    simp only [map_sum, map_zsmul, sum_apply, smul_apply, Finset.smul_sum, smul_smul, ← pow_add]
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Fin.sum_univ_castSucc, Fin.val_last]; simp only [Fin.val_castSucc]
  have h2_last :
      (∑ i : Fin (n + 2), (-1 : ℤ) ^ ((i : ℕ) + (n + 2)) •
        matrixPrismStep r (n + 1) i
          (hochschildCoface R (Matrix ι ι A) M (Fin.last (n + 2)) Ψ) X) =
      -(∑ u : Fin (n + 1), (-1 : ℤ) ^ (n + 1 + (u : ℕ)) •
        matrixPrismStep r n u Ψ (hochschildFace (Fin.last (n + 1)) X)) -
      matrixCochainExtension ι (n + 1) (matrixCornerCochainPullback r (n + 1) Ψ) X := by
    rw [Fin.sum_univ_castSucc, Fin.val_last, matrixPrismStep_last_coface_last,
      (Odd.neg_one_pow ⟨n + 1, by omega⟩ : (-1 : ℤ) ^ ((n + 1) + (n + 2)) = -1),
      neg_one_smul, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1; refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Fin.val_castSucc, matrixPrismStep_castSucc_coface_last, ← neg_smul]; congr 1
    rw [show (u : ℕ) + (n + 2) = (n + 1 + (u : ℕ)) + 1 by omega, pow_succ, mul_neg_one]
  have h2_int := prism_double_sum_cancel n
    (fun i j ↦ (-1 : ℤ) ^ ((i : ℕ) + (j : ℕ)) •
      matrixPrismStep r (n + 1) i (hochschildCoface R (Matrix ι ι A) M j.castSucc Ψ) X)
    (fun j u ↦ (-1 : ℤ) ^ ((j : ℕ) + (u : ℕ)) •
      matrixPrismStep r n u Ψ (hochschildFace j.castSucc X))
    (fun u ↦ by
      have hdiag : matrixPrismStep r (n + 1) u.succ
          (hochschildCoface R (Matrix ι ι A) M u.succ.castSucc Ψ) X =
          matrixPrismStep r (n + 1) u.castSucc
            (hochschildCoface R (Matrix ι ι A) M u.succ.castSucc Ψ) X := by
        simp only [matrixPrismStep_apply, hochschildCoface_apply]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        have hd := prismGen_diag r (Nat.le_of_lt_succ u.2) q q Ψ X
        simp only [prismGen_eq] at hd
        exact hd
      simp only [Fin.val_castSucc, Fin.val_succ, ← hdiag,
        (Odd.neg_one_pow ⟨u, by omega⟩ : (-1 : ℤ) ^ ((u : ℕ) + ((u : ℕ) + 1)) = -1),
        (Even.neg_one_pow ⟨u + 1, by omega⟩ : (-1 : ℤ) ^ (((u : ℕ) + 1) + ((u : ℕ) + 1)) = 1),
        neg_one_smul, one_smul])
    (fun {j u} hju ↦ by
      have hle : matrixPrismStep r (n + 1) u.succ
          (hochschildCoface R (Matrix ι ι A) M j.castSucc.castSucc Ψ) X =
          matrixPrismStep r n u Ψ (hochschildFace j.castSucc X) := by
        simp only [matrixPrismStep_apply, hochschildCoface_apply]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        have hl := prismGen_le r hju (Nat.le_of_lt_succ u.2) q q Ψ X
        simp only [prismGen_eq] at hl
        exact hl
      simp only [Fin.val_succ, Fin.val_castSucc, hle, ← neg_smul]; congr 1
      rw [show (u : ℕ) + 1 + (j : ℕ) = ((j : ℕ) + (u : ℕ)) + 1 by omega, pow_succ, mul_neg_one])
    (fun {u m} hum ↦ by
      have hlt : matrixPrismStep r (n + 1) u.castSucc
          (hochschildCoface R (Matrix ι ι A) M m.succ.castSucc Ψ) X =
          matrixPrismStep r n u Ψ (hochschildFace m.castSucc X) := by
        simp only [matrixPrismStep_apply, hochschildCoface_apply]
        refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun p _ ↦ congrArg Ψ ?_
        have hl := prismGen_lt hum (Nat.le_of_lt_succ m.2) q r q X p
        simp only [prismGen_eq] at hl
        exact hl
      simp only [Fin.val_castSucc, Fin.val_succ, hlt, ← neg_smul]; congr 1
      rw [show (u : ℕ) + ((m : ℕ) + 1) = ((m : ℕ) + (u : ℕ)) + 1 by omega, pow_succ, mul_neg_one])
  simp only [Fin.val_zero, Fin.castSucc_zero, add_zero, pow_zero, one_smul,
    matrixPrismStep_zero_coface_zero] at h2_int
  rw [h1, h2, h2_int, h2_last]; abel
end PrismIdentity

end TauCeti
