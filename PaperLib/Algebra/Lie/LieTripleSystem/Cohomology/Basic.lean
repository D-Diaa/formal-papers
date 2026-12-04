module

public import PaperLib.Algebra.Lie.LieTripleSystem.Basic
public import Mathlib.LinearAlgebra.Multilinear.Basic

/-!
# Yamaguti Cochains, Interior Contraction, and Lie-Triple Derivative

Foundational definitions for Yamaguti cohomology of a Lie triple system `(L, b)` over a commutative
ring `R` with coefficients in `(V, θ)`:

1. **Yamaguti `(2n + 1)`-cochains**: `PaperLib.LinearMap.IsYamagutiCochain` and
   `PaperLib.LinearMap.YamagutiCochain R L V n`, with `R`-module structure, right-tail
   alternation/cyclic/skew-symmetry lemmas, and degree-`0` linear equivalence
   `PaperLib.LinearMap.yamagutiCochainZeroEquiv : YamagutiCochain R L V 0 ≃ₗ[R] (L →ₗ[R] V)`.
2. **Contraction and Lie-triple derivative**: `PaperLib.LinearMap.yamagutiContract` (`ι_{a,c}`),
   `PaperLib.LinearMap.yamagutiContract_injective`, and `PaperLib.LinearMap.yamagutiLieDeriv`
   (`L_{a,c}`).

## Main definitions

- `PaperLib.LinearMap.tripleAppend`
- `PaperLib.LinearMap.IsYamagutiCochain`, `PaperLib.LinearMap.YamagutiCochain`,
  `PaperLib.LinearMap.yamagutiCochainZeroEquiv`
- `PaperLib.LinearMap.yamagutiRawContract`, `PaperLib.LinearMap.yamagutiContract`
- `PaperLib.LinearMap.yamagutiRawLieDeriv`, `PaperLib.LinearMap.yamagutiLieDeriv`

## Main results

- `PaperLib.LinearMap.YamagutiCochain.map_triple_eq_zero`,
  `PaperLib.LinearMap.YamagutiCochain.map_triple_cyclic`,
  `PaperLib.LinearMap.YamagutiCochain.map_triple_swap`
- `PaperLib.LinearMap.yamagutiRawContract_mem`, `PaperLib.LinearMap.yamagutiContract_injective`
- `PaperLib.LinearMap.yamagutiRawLieDeriv_mem`

## References

- W. G. Lister, *A Structure Theory of Lie Triple Systems*, Trans. Amer. Math. Soc. 72 (1952),
  217–242. DOI: 10.1090/s0002-9947-1952-0045702-9.
- K. Yamaguti, *On the Cohomology Space of Lie Triple System*, Kumamoto J. Sci. Ser. A 5 (1960),
  44–52.
- B. Harris, *Cohomology of Lie Triple Systems and Lie Algebras With Involution*,
  Trans. Amer. Math. Soc. 98 (1961), 148–162. DOI: 10.1090/s0002-9947-1961-0120313-0.
- C. A. Weibel, *An Introduction to Homological Algebra*, Cambridge Studies in Advanced
  Mathematics 38, Cambridge University Press, 1994. DOI: 10.1017/cbo9781139644136.
- S. Helgason, *Differential Geometry, Lie Groups, and Symmetric Spaces*, Graduate Studies in
  Mathematics 34, American Mathematical Society, 2001. DOI: 10.1090/gsm/034.
-/

public section

namespace PaperLib

namespace LinearMap

open _root_.LinearMap (IsLieTripleSystem isLieTripleSystem_iff)

/-! ### Part 1: Tuple Helpers and Index Equivalences -/

section TupleHelpers

/-- Append three trailing elements `(u, v, w)` to a `2m`-tuple, forming a `(2(m + 1) + 1)`-tuple. -/
@[expose] def tripleAppend {L : Type*} {m : ℕ} (p : Fin (2 * m) → L) (u v w : L) :
    Fin (2 * (m + 1) + 1) → L :=
  fun i ↦
    if h : i.1 < 2 * m then p ⟨i.1, h⟩
    else if i.1 = 2 * m then u
    else if i.1 = 2 * m + 1 then v
    else w

theorem tripleAppend_apply {L : Type*} {m : ℕ} (p : Fin (2 * m) → L) (u v w : L)
    (i : Fin (2 * (m + 1) + 1)) :
    tripleAppend p u v w i =
      if h : i.1 < 2 * m then p ⟨i.1, h⟩
      else if i.1 = 2 * m then u
      else if i.1 = 2 * m + 1 then v
      else w :=
  rfl

@[simp, grind =]
theorem tripleAppend_castAdd {L : Type*} {m : ℕ} (p : Fin (2 * m) → L) (u v w : L)
    (q : Fin (2 * m)) :
    tripleAppend p u v w ⟨q.1, by omega⟩ = p q := by
  simp [tripleAppend]

@[simp, grind =]
theorem tripleAppend_zero {L : Type*} {m : ℕ} (p : Fin (2 * m) → L) (u v w : L) :
    tripleAppend p u v w ⟨2 * m, by omega⟩ = u := by
  simp [tripleAppend]

@[simp, grind =]
theorem tripleAppend_one {L : Type*} {m : ℕ} (p : Fin (2 * m) → L) (u v w : L) :
    tripleAppend p u v w ⟨2 * m + 1, by omega⟩ = v := by
  simp [tripleAppend]

@[simp, grind =]
theorem tripleAppend_two {L : Type*} {m : ℕ} (p : Fin (2 * m) → L) (u v w : L) :
    tripleAppend p u v w ⟨2 * m + 2, by omega⟩ = w := by
  simp [tripleAppend]

theorem update_tripleAppend_castAdd {L : Type*} {m : ℕ} (p : Fin (2 * m) → L) (u v w : L)
    (q : Fin (2 * m)) (z : L) :
    Function.update (tripleAppend p u v w) ⟨q.1, by omega⟩ z =
      tripleAppend (Function.update p q z) u v w := by
  ext i
  by_cases h1 : i.1 < 2 * m
  · by_cases hq : i.1 = q.1
    · have hi : i = ⟨q.1, by omega⟩ := Fin.ext hq
      rw [hi, Function.update_self, tripleAppend_castAdd, Function.update_self]
    · have hne : i ≠ ⟨q.1, by omega⟩ := fun h ↦ hq (congrArg Fin.val h)
      have hq' : (⟨i.1, h1⟩ : Fin (2 * m)) ≠ q := fun h ↦ hq (congrArg Fin.val h)
      rw [Function.update_of_ne hne]
      simp only [tripleAppend, h1, ↓reduceDIte, Function.update_of_ne hq']
  · have hne : i ≠ ⟨q.1, by omega⟩ := fun h ↦ h1 (by rw [h]; exact q.isLt)
    rw [Function.update_of_ne hne]
    simp only [tripleAppend, h1, ↓reduceDIte]

theorem update_tripleAppend_zero {L : Type*} {m : ℕ} (p : Fin (2 * m) → L) (u v w z : L) :
    Function.update (tripleAppend p u v w) ⟨2 * m, by omega⟩ z =
      tripleAppend p z v w := by
  ext i
  by_cases h1 : i.1 = 2 * m
  · have hi : i = ⟨2 * m, by omega⟩ := Fin.ext h1
    rw [hi, Function.update_self, tripleAppend_zero]
  · have hne : i ≠ ⟨2 * m, by omega⟩ := fun h ↦ h1 (congrArg Fin.val h)
    rw [Function.update_of_ne hne]
    simp only [tripleAppend]
    split_ifs <;> rfl

theorem update_tripleAppend_one {L : Type*} {m : ℕ} (p : Fin (2 * m) → L) (u v w z : L) :
    Function.update (tripleAppend p u v w) ⟨2 * m + 1, by omega⟩ z =
      tripleAppend p u z w := by
  ext i
  by_cases h1 : i.1 = 2 * m + 1
  · have hi : i = ⟨2 * m + 1, by omega⟩ := Fin.ext h1
    rw [hi, Function.update_self, tripleAppend_one]
  · have hne : i ≠ ⟨2 * m + 1, by omega⟩ := fun h ↦ h1 (congrArg Fin.val h)
    rw [Function.update_of_ne hne]
    simp only [tripleAppend]
    split_ifs <;> rfl

theorem update_tripleAppend_two {L : Type*} {m : ℕ} (p : Fin (2 * m) → L) (u v w z : L) :
    Function.update (tripleAppend p u v w) ⟨2 * m + 2, by omega⟩ z =
      tripleAppend p u v z := by
  ext i
  by_cases h1 : i.1 = 2 * m + 2
  · have hi : i = ⟨2 * m + 2, by omega⟩ := Fin.ext h1
    rw [hi, Function.update_self, tripleAppend_two]
  · have hne : i ≠ ⟨2 * m + 2, by omega⟩ := fun h ↦ h1 (congrArg Fin.val h)
    rw [Function.update_of_ne hne]
    simp only [tripleAppend]
    split_ifs <;> first | rfl | omega

theorem cons_tripleAppend {L : Type*} {m : ℕ} (a c : L) (p : Fin (2 * m) → L) (u v w : L) :
    Fin.cons a (Fin.cons c (tripleAppend p u v w)) =
      tripleAppend (Fin.cons a (Fin.cons c p)) u v w := by
  ext i
  refine Fin.cases rfl (fun j ↦ Fin.cases rfl (fun k ↦ ?_) j) i
  simp only [Fin.cons_succ, tripleAppend, Fin.val_succ]
  split_ifs <;> first | rfl | omega

end TupleHelpers

/-! ### Part 2: Yamaguti Cochains, Contraction, and Lie-Triple Derivative -/

section YamagutiCochainDef

variable {R L V : Type*} [CommRing R] [AddCommGroup L] [Module R L]
variable [AddCommGroup V] [Module R V]

/-- Predicate characterizing Yamaguti `(2n + 1)`-cochains among `(2n + 1)`-multilinear maps:
trivial for `n = 0`, and requiring right-tail alternation and cyclic symmetry for `n = m + 1`. -/
@[expose] def IsYamagutiCochain :
    ∀ {n : ℕ}, MultilinearMap (RingHom.id R) (fun _ : Fin (2 * n + 1) ↦ L) V → Prop
  | 0, _ => True
  | _ + 1, f =>
    (∀ (p : Fin _ → L) (x y : L), f (tripleAppend p x x y) = 0) ∧
    (∀ (p : Fin _ → L) (x y z : L),
      f (tripleAppend p x y z) + f (tripleAppend p y z x) + f (tripleAppend p z x y) = 0)

@[simp, grind =]
theorem isYamagutiCochain_zero (f : MultilinearMap (RingHom.id R) (fun _ : Fin (2 * 0 + 1) ↦ L) V) :
    IsYamagutiCochain f ↔ True := Iff.rfl

theorem isYamagutiCochain_finOne (f : MultilinearMap (RingHom.id R) (fun _ : Fin 1 ↦ L) V) :
    IsYamagutiCochain (n := 0) f ↔ True := Iff.rfl

@[simp, grind =]
theorem isYamagutiCochain_succ {m : ℕ}
    (f : MultilinearMap (RingHom.id R) (fun _ : Fin (2 * (m + 1) + 1) ↦ L) V) :
    IsYamagutiCochain f ↔
      (∀ (p : Fin (2 * m) → L) (x y : L), f (tripleAppend p x x y) = 0) ∧
      (∀ (p : Fin (2 * m) → L) (x y z : L),
        f (tripleAppend p x y z) + f (tripleAppend p y z x) + f (tripleAppend p z x y) = 0) :=
  Iff.rfl

theorem isYamagutiCochain_zero_mem (n : ℕ) :
    IsYamagutiCochain (0 : MultilinearMap (RingHom.id R) (fun _ : Fin (2 * n + 1) ↦ L) V) := by
  cases n with
  | zero => trivial
  | succ m => exact ⟨fun _ _ _ ↦ rfl, fun _ _ _ _ ↦ by simp⟩

theorem isYamagutiCochain_add_mem {n : ℕ}
    {f g : MultilinearMap (RingHom.id R) (fun _ : Fin (2 * n + 1) ↦ L) V}
    (hf : IsYamagutiCochain f) (hg : IsYamagutiCochain g) :
    IsYamagutiCochain (f + g) := by
  cases n with
  | zero => trivial
  | succ m =>
    refine ⟨fun p x y ↦ by simp [hf.1 p x y, hg.1 p x y], fun p x y z ↦ ?_⟩
    simp only [add_apply]
    have hrearr :
        (f (tripleAppend p x y z) + g (tripleAppend p x y z)) +
            (f (tripleAppend p y z x) + g (tripleAppend p y z x)) +
            (f (tripleAppend p z x y) + g (tripleAppend p z x y)) =
          (f (tripleAppend p x y z) + f (tripleAppend p y z x) + f (tripleAppend p z x y)) +
            (g (tripleAppend p x y z) + g (tripleAppend p y z x) + g (tripleAppend p z x y)) := by
      abel
    rw [hrearr, hf.2 p x y z, hg.2 p x y z, add_zero]

theorem isYamagutiCochain_smul_mem {n : ℕ} (r : R)
    {f : MultilinearMap (RingHom.id R) (fun _ : Fin (2 * n + 1) ↦ L) V}
    (hf : IsYamagutiCochain f) :
    IsYamagutiCochain (r • f) := by
  cases n with
  | zero => trivial
  | succ m =>
    refine ⟨fun p x y ↦ by simp [hf.1 p x y], fun p x y z ↦ ?_⟩
    simp only [smul_apply, ← smul_add, hf.2 p x y z, smul_zero]

end YamagutiCochainDef

/-- The space `C^{2n+1}(L, V)` of Yamaguti `(2n + 1)`-cochains on `L` with values in `V`. -/
structure YamagutiCochain (R L V : Type*) [CommRing R] [AddCommGroup L] [Module R L]
    [AddCommGroup V] [Module R V] (n : ℕ) extends
    MultilinearMap (RingHom.id R) (fun _ : Fin (2 * n + 1) ↦ L) V where
  /-- Right-tail alternation and cyclic conditions for `n ≥ 1`. -/
  isYamaguti' : IsYamagutiCochain toMultilinearMap

section YamagutiCochainDef

variable {R L V : Type*} [CommRing R] [AddCommGroup L] [Module R L]
variable [AddCommGroup V] [Module R V]

namespace YamagutiCochain

variable {n : ℕ}

instance : FunLike (YamagutiCochain R L V n) (Fin (2 * n + 1) → L) V where
  coe f := f.toMultilinearMap
  coe_injective f g h := by
    cases f
    cases g
    congr 1
    exact DFunLike.coe_injective h

@[ext]
theorem ext {f g : YamagutiCochain R L V n} (h : ∀ x, f x = g x) : f = g :=
  DFunLike.ext f g h

@[simp, grind =]
theorem coe_toMultilinearMap (f : YamagutiCochain R L V n) :
    ⇑f.toMultilinearMap = f := rfl

instance : Zero (YamagutiCochain R L V n) :=
  ⟨⟨0, isYamagutiCochain_zero_mem n⟩⟩

instance : Add (YamagutiCochain R L V n) :=
  ⟨fun f g ↦ ⟨f.toMultilinearMap + g.toMultilinearMap,
    isYamagutiCochain_add_mem f.isYamaguti' g.isYamaguti'⟩⟩

instance : Neg (YamagutiCochain R L V n) :=
  ⟨fun f ↦ ⟨-f.toMultilinearMap, by
    simpa only [neg_one_smul] using isYamagutiCochain_smul_mem (-1 : R) f.isYamaguti'⟩⟩

instance : Sub (YamagutiCochain R L V n) :=
  ⟨fun f g ↦ ⟨f.toMultilinearMap - g.toMultilinearMap, by
    rw [sub_eq_add_neg]
    exact isYamagutiCochain_add_mem f.isYamaguti' (by
      simpa only [neg_one_smul] using isYamagutiCochain_smul_mem (-1 : R) g.isYamaguti')⟩⟩

instance : SMul ℕ (YamagutiCochain R L V n) :=
  ⟨fun m f ↦ ⟨m • f.toMultilinearMap, by
    simpa only [← Nat.cast_smul_eq_nsmul R] using
      isYamagutiCochain_smul_mem (m : R) f.isYamaguti'⟩⟩

instance : SMul ℤ (YamagutiCochain R L V n) :=
  ⟨fun k f ↦ ⟨k • f.toMultilinearMap, by
    simpa only [← Int.cast_smul_eq_zsmul R] using
      isYamagutiCochain_smul_mem (k : R) f.isYamaguti'⟩⟩

instance : SMul R (YamagutiCochain R L V n) :=
  ⟨fun r f ↦ ⟨r • f.toMultilinearMap, isYamagutiCochain_smul_mem r f.isYamaguti'⟩⟩

theorem toMultilinearMap_injective :
    Function.Injective (YamagutiCochain.toMultilinearMap (R := R) (L := L) (V := V) (n := n)) :=
  fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by cases h; rfl

instance : AddCommGroup (YamagutiCochain R L V n) :=
  (toMultilinearMap_injective (R := R) (L := L) (V := V) (n := n)).addCommGroup
    YamagutiCochain.toMultilinearMap
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance : Module R (YamagutiCochain R L V n) :=
  (toMultilinearMap_injective (R := R) (L := L) (V := V) (n := n)).module R
    { toFun := YamagutiCochain.toMultilinearMap
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
    (fun _ _ ↦ rfl)

@[simp] theorem zero_apply (x : Fin (2 * n + 1) → L) :
    (0 : YamagutiCochain R L V n) x = 0 := rfl

@[simp] theorem add_apply (f g : YamagutiCochain R L V n) (x : Fin (2 * n + 1) → L) :
    (f + g) x = f x + g x := rfl

@[simp] theorem neg_apply (f : YamagutiCochain R L V n) (x : Fin (2 * n + 1) → L) :
    (-f) x = -f x := rfl

@[simp] theorem sub_apply (f g : YamagutiCochain R L V n) (x : Fin (2 * n + 1) → L) :
    (f - g) x = f x - g x := rfl

@[simp] theorem smul_apply (r : R) (f : YamagutiCochain R L V n) (x : Fin (2 * n + 1) → L) :
    (r • f) x = r • f x := rfl

@[simp] theorem zsmul_apply (k : ℤ) (f : YamagutiCochain R L V n) (x : Fin (2 * n + 1) → L) :
    (k • f) x = k • f x := rfl

/-- Right-tail alternation for `YamagutiCochain R L V (m + 1)`. -/
theorem map_triple_eq_zero {m : ℕ} (f : YamagutiCochain R L V (m + 1))
    (p : Fin (2 * m) → L) (x y : L) :
    f (tripleAppend p x x y) = 0 :=
  f.isYamaguti'.1 p x y

/-- Right-tail cyclic identity for `YamagutiCochain R L V (m + 1)`. -/
theorem map_triple_cyclic {m : ℕ} (f : YamagutiCochain R L V (m + 1))
    (p : Fin (2 * m) → L) (x y z : L) :
    f (tripleAppend p x y z) + f (tripleAppend p y z x) + f (tripleAppend p z x y) = 0 :=
  f.isYamaguti'.2 p x y z

/-- Skew-symmetry of the first two slots of the trailing triple in
`YamagutiCochain R L V (m + 1)`. -/
theorem map_triple_swap {m : ℕ} (f : YamagutiCochain R L V (m + 1))
    (p : Fin (2 * m) → L) (x y z : L) :
    f (tripleAppend p y x z) = -f (tripleAppend p x y z) := by
  have hsum := f.map_triple_eq_zero p (x + y) z
  have h1 :
      f (tripleAppend p (x + y) (x + y) z) =
        f (tripleAppend p x (x + y) z) + f (tripleAppend p y (x + y) z) := by
    simp only [← coe_toMultilinearMap]
    rw [← update_tripleAppend_zero p x (x + y) z (x + y),
      f.toMultilinearMap.map_update_add, update_tripleAppend_zero, update_tripleAppend_zero]
  have h2 :
      f (tripleAppend p x (x + y) z) =
        f (tripleAppend p x x z) + f (tripleAppend p x y z) := by
    simp only [← coe_toMultilinearMap]
    rw [← update_tripleAppend_one p x x z (x + y),
      f.toMultilinearMap.map_update_add, update_tripleAppend_one, update_tripleAppend_one]
  have h3 :
      f (tripleAppend p y (x + y) z) =
        f (tripleAppend p y x z) + f (tripleAppend p y y z) := by
    simp only [← coe_toMultilinearMap]
    rw [← update_tripleAppend_one p y x z (x + y),
      f.toMultilinearMap.map_update_add, update_tripleAppend_one, update_tripleAppend_one]
  rw [h1, h2, h3, f.map_triple_eq_zero p x z, f.map_triple_eq_zero p y z, zero_add,
    add_zero] at hsum
  exact eq_neg_of_add_eq_zero_right hsum

end YamagutiCochain

/-- Canonical `R`-linear equivalence between degree-`0` Yamaguti cochains `YamagutiCochain R L V 0`
and `R`-linear maps `L →ₗ[R] V`. -/
def yamagutiCochainZeroEquiv : YamagutiCochain R L V 0 ≃ₗ[R] (L →ₗ[R] V) where
  toFun f :=
    { toFun := fun x ↦ f ![x]
      map_add' := fun x y ↦ by
        have h : (![x + y] : Fin 1 → L) = Function.update ![x] 0 (x + y) := by
          ext i; fin_cases i; rfl
        have hx : Function.update (![x] : Fin 1 → L) 0 x = ![x] := by
          ext i; fin_cases i; rfl
        have hy : Function.update (![x] : Fin 1 → L) 0 y = ![y] := by
          ext i; fin_cases i; rfl
        rw [← YamagutiCochain.coe_toMultilinearMap, h, f.toMultilinearMap.map_update_add,
          hx, hy]
      map_smul' := fun r x ↦ by
        have h : (![r • x] : Fin 1 → L) = Function.update ![x] 0 (r • x) := by
          ext i; fin_cases i; rfl
        have hx : Function.update (![x] : Fin 1 → L) 0 x = ![x] := by
          ext i; fin_cases i; rfl
        rw [← YamagutiCochain.coe_toMultilinearMap, h, f.toMultilinearMap.map_update_smul, hx] }
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun φ :=
    { toFun := fun v ↦ φ (v 0)
      map_update_add' := fun v i x y ↦ by fin_cases i; simp [Function.update]
      map_update_smul' := fun v i r x ↦ by fin_cases i; simp [Function.update]
      isYamaguti' := trivial }
  left_inv f := by
    ext v
    have hv : (![v 0] : Fin 1 → L) = v := by ext i; fin_cases i; rfl
    change f ![v 0] = f v
    rw [hv]
  right_inv φ := by ext x; rfl

@[simp, grind =]
theorem yamagutiCochainZeroEquiv_apply (f : YamagutiCochain R L V 0) (x : L) :
    yamagutiCochainZeroEquiv f x = f ![x] := by rfl

@[simp, grind =]
theorem yamagutiCochainZeroEquiv_symm_apply (φ : L →ₗ[R] V) (v : Fin 1 → L) :
    (yamagutiCochainZeroEquiv.symm φ : YamagutiCochain R L V 0) v = φ (v 0) := by rfl

private theorem update_cons_succ' {α : Type*} {n : ℕ} (a : α) (f : Fin n → α)
    (i : Fin n) (v : α) :
    Function.update (Fin.cons a f : Fin (n + 1) → α) i.succ v =
      Fin.cons a (Function.update f i v) := by
  ext j
  refine Fin.cases ?_ (fun k ↦ ?_) j
  · rw [Function.update_of_ne (Fin.succ_ne_zero i).symm]; rfl
  · by_cases hk : k = i
    · subst hk; simp
    · simp [Function.update_of_ne, hk]

/-- Raw contraction prepending `(a, c)` on multilinear maps. -/
def yamagutiRawContract (a c : L) (k : ℕ) :
    MultilinearMap (RingHom.id R) (fun _ : Fin (k + 2) ↦ L) V →ₗ[R]
      MultilinearMap (RingHom.id R) (fun _ : Fin k ↦ L) V where
  toFun f :=
    { toFun := fun y ↦ f (Fin.cons a (Fin.cons c y))
      map_update_add' := @fun inst y i u v ↦ by
        have hinst : inst = instDecidableEqFin k := Subsingleton.elim _ _
        subst hinst
        rw [← update_cons_succ', ← update_cons_succ', f.map_update_add]
        simp only [update_cons_succ']
      map_update_smul' := @fun inst y i r u ↦ by
        have hinst : inst = instDecidableEqFin k := Subsingleton.elim _ _
        subst hinst
        rw [← update_cons_succ', ← update_cons_succ', f.map_update_smul]
        simp only [update_cons_succ'] }
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem yamagutiRawContract_apply (a c : L) (k : ℕ)
    (f : MultilinearMap (RingHom.id R) (fun _ : Fin (k + 2) ↦ L) V) (y : Fin k → L) :
    yamagutiRawContract a c k f y = f (Fin.cons a (Fin.cons c y)) := by rfl

theorem yamagutiRawContract_mem {a c : L} {n : ℕ}
    {f : MultilinearMap (RingHom.id R) (fun _ : Fin (2 * (n + 1) + 1) ↦ L) V}
    (hf : IsYamagutiCochain f) :
    IsYamagutiCochain (yamagutiRawContract a c (2 * n + 1) f) := by
  cases n with
  | zero => trivial
  | succ m =>
    rw [isYamagutiCochain_succ] at hf ⊢
    refine ⟨fun p x y ↦ ?_, fun p x y z ↦ ?_⟩
    · simp only [yamagutiRawContract_apply, cons_tripleAppend]
      exact hf.1 (Fin.cons a (Fin.cons c p)) x y
    · simp only [yamagutiRawContract_apply, cons_tripleAppend]
      exact hf.2 (Fin.cons a (Fin.cons c p)) x y z

/-- Interior contraction `ι_{a, c} : C^{2n+3}(L, V) →ₗ[R] C^{2n+1}(L, V)` prepending `(a, c)`. -/
def yamagutiContract (a c : L) {n : ℕ} :
    YamagutiCochain R L V (n + 1) →ₗ[R] YamagutiCochain R L V n where
  toFun f := ⟨yamagutiRawContract a c (2 * n + 1) f.toMultilinearMap,
    yamagutiRawContract_mem f.isYamaguti'⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp, grind =]
theorem yamagutiContract_apply (a c : L) {n : ℕ} (f : YamagutiCochain R L V (n + 1))
    (y : Fin (2 * n + 1) → L) :
    yamagutiContract a c f y = f (Fin.cons a (Fin.cons c y)) := by rfl

/-- Contraction is jointly injective in `(a, c)`: if `ι_{a, c} f = 0` for all `a, c`, then
`f = 0`. -/
theorem yamagutiContract_injective {n : ℕ} {f : YamagutiCochain R L V (n + 1)}
    (hf : ∀ a c : L, yamagutiContract a c f = 0) : f = 0 := by
  ext x
  have hx : Fin.cons (x 0) (Fin.cons (x 1) (fun k : Fin (2 * n + 1) ↦ x k.succ.succ)) = x := by
    ext i
    exact Fin.cases rfl (fun j ↦ Fin.cases rfl (fun _ ↦ rfl) j) i
  have h0 := DFunLike.congr_fun (hf (x 0) (x 1)) (fun k : Fin (2 * n + 1) ↦ x k.succ.succ)
  rw [yamagutiContract_apply, YamagutiCochain.zero_apply, hx] at h0
  rw [YamagutiCochain.zero_apply]
  exact h0

/-- Raw Lie-triple derivative `L_{a, c}` on multilinear maps. -/
def yamagutiRawLieDeriv (b : L →ₗ[R] L →ₗ[R] L →ₗ[R] L)
    (θ : L →ₗ[R] L →ₗ[R] Module.End R V) (a c : L) (k : ℕ) :
    MultilinearMap (RingHom.id R) (fun _ : Fin k ↦ L) V →ₗ[R]
      MultilinearMap (RingHom.id R) (fun _ : Fin k ↦ L) V where
  toFun f :=
    { toFun := fun y ↦
        tripleStructureOp θ a c (f y) - ∑ r : Fin k, f (Function.update y r (b a c (y r)))
      map_update_add' := @fun inst y i u v ↦ by
        have hinst : inst = instDecidableEqFin k := Subsingleton.elim _ _
        subst hinst
        simp only [f.map_update_add, map_add]
        have hsum :
            (∑ r : Fin k, f (Function.update (Function.update y i (u + v)) r
              (b a c (Function.update y i (u + v) r)))) =
            (∑ r : Fin k, f (Function.update (Function.update y i u) r
              (b a c (Function.update y i u r)))) +
            (∑ r : Fin k, f (Function.update (Function.update y i v) r
              (b a c (Function.update y i v r)))) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          by_cases hr : r = i
          · subst hr
            simp only [Function.update_idem, Function.update_self, map_add]
            exact f.map_update_add y r (b a c u) (b a c v)
          · simp only [Function.update_of_ne hr]
            rw [Function.update_comm (Ne.symm hr) (f := y),
              Function.update_comm (Ne.symm hr) (f := y),
              Function.update_comm (Ne.symm hr) (f := y)]
            exact f.map_update_add (Function.update y r (b a c (y r))) i u v
        rw [hsum]
        abel
      map_update_smul' := @fun inst y i s u ↦ by
        have hinst : inst = instDecidableEqFin k := Subsingleton.elim _ _
        subst hinst
        simp only [f.map_update_smul, map_smul, smul_sub, Finset.smul_sum]
        congr 1
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        by_cases hr : r = i
        · subst hr
          simp only [Function.update_idem, Function.update_self, map_smul]
          exact f.map_update_smul y r s (b a c u)
        · simp only [Function.update_of_ne hr]
          rw [Function.update_comm (Ne.symm hr) (f := y),
            Function.update_comm (Ne.symm hr) (f := y)]
          exact f.map_update_smul (Function.update y r (b a c (y r))) i s u }
  map_add' f g := by
    ext y
    simp only [MultilinearMap.coe_mk, add_apply, map_add, Finset.sum_add_distrib]
    abel
  map_smul' s f := by
    ext y
    simp only [MultilinearMap.coe_mk, RingHom.id_apply, smul_apply, map_smul,
      Finset.smul_sum, smul_sub]

@[simp]
theorem yamagutiRawLieDeriv_apply (b : L →ₗ[R] L →ₗ[R] L →ₗ[R] L)
    (θ : L →ₗ[R] L →ₗ[R] Module.End R V) (a c : L) (k : ℕ)
    (f : MultilinearMap (RingHom.id R) (fun _ : Fin k ↦ L) V) (y : Fin k → L) :
    yamagutiRawLieDeriv b θ a c k f y =
      tripleStructureOp θ a c (f y) - ∑ r : Fin k, f (Function.update y r (b a c (y r))) := by rfl

theorem yamagutiRawLieDeriv_mem (b : L →ₗ[R] L →ₗ[R] L →ₗ[R] L)
    (θ : L →ₗ[R] L →ₗ[R] Module.End R V) (a c : L) {n : ℕ}
    {f : MultilinearMap (RingHom.id R) (fun _ : Fin (2 * n + 1) ↦ L) V}
    (hf : IsYamagutiCochain f) :
    IsYamagutiCochain (yamagutiRawLieDeriv b θ a c (2 * n + 1) f) := by
  cases n with
  | zero => trivial
  | succ m =>
    rw [isYamagutiCochain_succ] at hf ⊢
    let fc : YamagutiCochain R L V (m + 1) := ⟨f, hf⟩
    have hsplit : ∀ (p : Fin (2 * m) → L) (u v w : L),
        (∑ r : Fin (2 * (m + 1) + 1),
          f (Function.update (tripleAppend p u v w) r (b a c (tripleAppend p u v w r)))) =
        (∑ q : Fin (2 * m), f (tripleAppend (Function.update p q (b a c (p q))) u v w)) +
          f (tripleAppend p (b a c u) v w) + f (tripleAppend p u (b a c v) w) +
          f (tripleAppend p u v (b a c w)) := by
      intro p u v w
      rw [← Fintype.sum_equiv (finCongr (by omega : 2 * m + 3 = 2 * (m + 1) + 1))
        (fun r : Fin (2 * m + 3) ↦
          f (Function.update (tripleAppend p u v w) ⟨r.1, by omega⟩
            (b a c (tripleAppend p u v w ⟨r.1, by omega⟩))))
        (fun r : Fin (2 * (m + 1) + 1) ↦
          f (Function.update (tripleAppend p u v w) r (b a c (tripleAppend p u v w r))))
        (fun _ ↦ rfl)]
      rw [Fin.sum_univ_add (a := 2 * m) (b := 3)]
      have hpref : (∑ q : Fin (2 * m),
          f (Function.update (tripleAppend p u v w) ⟨(Fin.castAdd 3 q).1, by omega⟩
            (b a c (tripleAppend p u v w ⟨(Fin.castAdd 3 q).1, by omega⟩)))) =
          ∑ q : Fin (2 * m), f (tripleAppend (Function.update p q (b a c (p q))) u v w) := by
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        have hqeq : (⟨(Fin.castAdd 3 q).1, by omega⟩ : Fin (2 * (m + 1) + 1)) =
            ⟨q.1, by omega⟩ := rfl
        rw [hqeq, tripleAppend_castAdd, update_tripleAppend_castAdd]
      rw [hpref, Fin.sum_univ_three]
      have h0eq : (⟨(Fin.natAdd (2 * m) (0 : Fin 3)).1, by omega⟩ : Fin (2 * (m + 1) + 1)) =
          ⟨2 * m, by omega⟩ := rfl
      have h1eq : (⟨(Fin.natAdd (2 * m) (1 : Fin 3)).1, by omega⟩ : Fin (2 * (m + 1) + 1)) =
          ⟨2 * m + 1, by omega⟩ := rfl
      have h2eq : (⟨(Fin.natAdd (2 * m) (2 : Fin 3)).1, by omega⟩ : Fin (2 * (m + 1) + 1)) =
          ⟨2 * m + 2, by omega⟩ := rfl
      rw [h0eq, h1eq, h2eq, tripleAppend_zero, update_tripleAppend_zero,
        tripleAppend_one, update_tripleAppend_one, tripleAppend_two, update_tripleAppend_two]
      abel
    refine ⟨fun p x y ↦ ?_, fun p x y z ↦ ?_⟩
    · simp only [yamagutiRawLieDeriv_apply, hf.1 p x y, map_zero, zero_sub, neg_eq_zero]
      have hpref0 :
          (∑ q : Fin (2 * m), f (tripleAppend (Function.update p q (b a c (p q))) x x y)) = 0 :=
        Finset.sum_eq_zero fun q _ ↦ hf.1 (Function.update p q (b a c (p q))) x y
      rw [hsplit p x x y, hpref0, zero_add, hf.1 p x (b a c y), add_zero]
      have hswap := fc.map_triple_swap p (b a c x) x y
      change f (tripleAppend p x (b a c x) y) = -f (tripleAppend p (b a c x) x y) at hswap
      rw [hswap, add_neg_cancel]
    · simp only [yamagutiRawLieDeriv_apply]
      have hcyc : f (tripleAppend p x y z) + f (tripleAppend p y z x) +
          f (tripleAppend p z x y) = 0 := hf.2 p x y z
      have hd : tripleStructureOp θ a c (f (tripleAppend p x y z)) +
          tripleStructureOp θ a c (f (tripleAppend p y z x)) +
          tripleStructureOp θ a c (f (tripleAppend p z x y)) = 0 := by
        rw [← map_add, ← map_add, hcyc, map_zero]
      rw [hsplit p x y z, hsplit p y z x, hsplit p z x y]
      have hpref0 :
          (∑ q : Fin (2 * m), f (tripleAppend (Function.update p q (b a c (p q))) x y z)) +
            (∑ q : Fin (2 * m), f (tripleAppend (Function.update p q (b a c (p q))) y z x)) +
            (∑ q : Fin (2 * m), f (tripleAppend (Function.update p q (b a c (p q))) z x y)) =
            0 := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_eq_zero fun q _ ↦ hf.2 (Function.update p q (b a c (p q))) x y z
      have hx : f (tripleAppend p (b a c x) y z) + f (tripleAppend p y z (b a c x)) +
          f (tripleAppend p z (b a c x) y) = 0 := hf.2 p (b a c x) y z
      have hy : f (tripleAppend p x (b a c y) z) + f (tripleAppend p (b a c y) z x) +
          f (tripleAppend p z x (b a c y)) = 0 := hf.2 p x (b a c y) z
      have hz : f (tripleAppend p x y (b a c z)) + f (tripleAppend p y (b a c z) x) +
          f (tripleAppend p (b a c z) x y) = 0 := hf.2 p x y (b a c z)
      have hrearr :
          (tripleStructureOp θ a c (f (tripleAppend p x y z)) -
              ((∑ q : Fin (2 * m), f (tripleAppend (Function.update p q (b a c (p q))) x y z)) +
                f (tripleAppend p (b a c x) y z) + f (tripleAppend p x (b a c y) z) +
                f (tripleAppend p x y (b a c z)))) +
            (tripleStructureOp θ a c (f (tripleAppend p y z x)) -
              ((∑ q : Fin (2 * m), f (tripleAppend (Function.update p q (b a c (p q))) y z x)) +
                f (tripleAppend p (b a c y) z x) + f (tripleAppend p y (b a c z) x) +
                f (tripleAppend p y z (b a c x)))) +
            (tripleStructureOp θ a c (f (tripleAppend p z x y)) -
              ((∑ q : Fin (2 * m), f (tripleAppend (Function.update p q (b a c (p q))) z x y)) +
                f (tripleAppend p (b a c z) x y) + f (tripleAppend p z (b a c x) y) +
                f (tripleAppend p z x (b a c y)))) =
            (tripleStructureOp θ a c (f (tripleAppend p x y z)) +
              tripleStructureOp θ a c (f (tripleAppend p y z x)) +
              tripleStructureOp θ a c (f (tripleAppend p z x y))) -
            ((∑ q : Fin (2 * m), f (tripleAppend (Function.update p q (b a c (p q))) x y z)) +
              (∑ q : Fin (2 * m), f (tripleAppend (Function.update p q (b a c (p q))) y z x)) +
              (∑ q : Fin (2 * m), f (tripleAppend (Function.update p q (b a c (p q))) z x y))) -
            (f (tripleAppend p (b a c x) y z) + f (tripleAppend p y z (b a c x)) +
              f (tripleAppend p z (b a c x) y)) -
            (f (tripleAppend p x (b a c y) z) + f (tripleAppend p (b a c y) z x) +
              f (tripleAppend p z x (b a c y))) -
            (f (tripleAppend p x y (b a c z)) + f (tripleAppend p y (b a c z) x) +
              f (tripleAppend p (b a c z) x y)) := by
        abel
      rw [hrearr, hd, hpref0, hx, hy, hz, sub_zero, sub_zero, sub_zero, sub_zero]

/-- Lie-triple derivative `L_{a, c} : C^{2n+1}(L, V) →ₗ[R] C^{2n+1}(L, V)`. -/
def yamagutiLieDeriv (b : L →ₗ[R] L →ₗ[R] L →ₗ[R] L)
    (θ : L →ₗ[R] L →ₗ[R] Module.End R V) (a c : L) (n : ℕ) :
    YamagutiCochain R L V n →ₗ[R] YamagutiCochain R L V n where
  toFun f := ⟨yamagutiRawLieDeriv b θ a c (2 * n + 1) f.toMultilinearMap,
    yamagutiRawLieDeriv_mem b θ a c f.isYamaguti'⟩
  map_add' f g := YamagutiCochain.toMultilinearMap_injective
    ((yamagutiRawLieDeriv b θ a c (2 * n + 1)).map_add f.toMultilinearMap g.toMultilinearMap)
  map_smul' r f := YamagutiCochain.toMultilinearMap_injective
    ((yamagutiRawLieDeriv b θ a c (2 * n + 1)).map_smul r f.toMultilinearMap)

@[simp, grind =]
theorem yamagutiLieDeriv_apply (b : L →ₗ[R] L →ₗ[R] L →ₗ[R] L)
    (θ : L →ₗ[R] L →ₗ[R] Module.End R V) (a c : L) (n : ℕ)
    (f : YamagutiCochain R L V n) (y : Fin (2 * n + 1) → L) :
    yamagutiLieDeriv b θ a c n f y =
      tripleStructureOp θ a c (f y) -
        ∑ r : Fin (2 * n + 1), f (Function.update y r (b a c (y r))) := by rfl

end YamagutiCochainDef

end LinearMap

end PaperLib
