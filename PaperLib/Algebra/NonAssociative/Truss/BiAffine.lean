module

public import PaperLib.Algebra.NonAssociative.Truss.AffineSpace

import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Bi-Affine and Tri-Affine Maps, Multilinearization, and Vector Decomposition

Vector-free bi-affine (`PaperLib.AbelianHeap.IsBiAffineMap`) and tri-affine
(`PaperLib.AbelianHeap.IsTriAffineMap`) maps between absolute `F`-affine spaces, affgebra
multiplications (`PaperLib.AbelianHeap.IsAffgebraMul`), structural closure operations (constants,
argument swap, composition with affine maps, and pointwise heap combinations), bilinear and
trilinear tangent linearizations (`PaperLib.AbelianHeap.linearizeBi`,
`PaperLib.AbelianHeap.linearizeTri`) with basepoint-change naturality, the canonical
`B x y + l x + m y + c` decomposition of bi-affine maps between `F`-modules
(`PaperLib.AbelianHeap.isBiAffineMap_iff_exists_bilin_linear_add`), and concrete `ℚ` witnesses.

## Main declarations

- `PaperLib.AbelianHeap.IsBiAffineMap`, `PaperLib.AbelianHeap.isBiAffineMap_def`,
  `PaperLib.AbelianHeap.isBiAffineMap_iff`, `PaperLib.AbelianHeap.isBiAffineMap_const`,
  `PaperLib.AbelianHeap.IsBiAffineMap.swap`, `PaperLib.AbelianHeap.IsAffineMap.comp_biAffineMap`,
  `PaperLib.AbelianHeap.IsBiAffineMap.comp`, `PaperLib.AbelianHeap.IsBiAffineMap.comp_left`,
  `PaperLib.AbelianHeap.IsBiAffineMap.comp_right`, `PaperLib.AbelianHeap.IsBiAffineMap.heapOp`.
- `PaperLib.AbelianHeap.IsTriAffineMap`, `PaperLib.AbelianHeap.isTriAffineMap_def`,
  `PaperLib.AbelianHeap.isTriAffineMap_iff`, `PaperLib.AbelianHeap.IsTriAffineMap.fst`,
  `PaperLib.AbelianHeap.IsTriAffineMap.snd`, `PaperLib.AbelianHeap.IsTriAffineMap.thd`,
  `PaperLib.AbelianHeap.IsTriAffineMap.biAffine_fst_snd`, `PaperLib.AbelianHeap.IsAffgebraMul`,
  `PaperLib.AbelianHeap.isAffgebraMul_def`, `PaperLib.AbelianHeap.isAffgebraMul_iff`.
- `PaperLib.AbelianHeap.linearizeBi`, `PaperLib.AbelianHeap.ofRetract_linearizeBi_apply`,
  `PaperLib.AbelianHeap.linearizeBi_apply`,
  `PaperLib.AbelianHeap.linearizeBi_eq_sub_linearizeMap`,
  `PaperLib.AbelianHeap.linearizeBi_eq_sub_linearizeMap_left`,
  `PaperLib.AbelianHeap.linearizeBi_retractLinearEquiv`.
- `PaperLib.AbelianHeap.linearizeTri`, `PaperLib.AbelianHeap.linearizeTri_apply`,
  `PaperLib.AbelianHeap.linearizeTri_eq_alternating_sum`,
  `PaperLib.AbelianHeap.linearizeTri_retractLinearEquiv`.
- `PaperLib.AbelianHeap.isBiAffineMap_iff_exists_bilin_linear_add`,
  `PaperLib.AbelianHeap.bilin_linear_add_unique`,
  `PaperLib.AbelianHeap.existsUnique_bilin_linear_add_of_isBiAffineMap`.
- `PaperLib.AbelianHeap.isBiAffineMap_rat_bilin_affine`,
  `PaperLib.AbelianHeap.not_isBiAffineMap_rat_sq_add`.
-/

public section

namespace PaperLib

namespace AbelianHeap

open AffineHeap

section BiAndTriAffine

variable (F : Type*) {a b c d a' b' : Type*} [Ring F]
  [AbelianHeap a] [AffineHeap F a]
  [AbelianHeap b] [AffineHeap F b]
  [AbelianHeap c] [AffineHeap F c]
  [AbelianHeap d] [AffineHeap F d]
  [AbelianHeap a'] [AffineHeap F a']
  [AbelianHeap b'] [AffineHeap F b']

/-- A binary map `φ : a → b → c` between `F`-affine spaces is **bi-affine**
(`AbelianHeap.IsBiAffineMap`) if it is an affine morphism in each argument separately. -/
@[expose]
def IsBiAffineMap (φ : a → b → c) : Prop :=
  (∀ x : a, IsAffineMap F (φ x)) ∧ ∀ y : b, IsAffineMap F (fun x ↦ φ x y)

/-- Definitional unfolding of `AbelianHeap.IsBiAffineMap`. -/
theorem isBiAffineMap_def (φ : a → b → c) :
    IsBiAffineMap F φ =
      ((∀ x : a, IsAffineMap F (φ x)) ∧ ∀ y : b, IsAffineMap F (fun x ↦ φ x y)) := rfl

/-- Characterization of `AbelianHeap.IsBiAffineMap`. -/
@[grind =]
theorem isBiAffineMap_iff {φ : a → b → c} :
    IsBiAffineMap F φ ↔
      (∀ x : a, IsAffineMap F (φ x)) ∧ ∀ y : b, IsAffineMap F (fun x ↦ φ x y) := Iff.rfl

/-- Any constant binary map into an `F`-affine space is bi-affine. -/
theorem isBiAffineMap_const (z₀ : c) : IsBiAffineMap F (fun (_ : a) (_ : b) ↦ z₀) :=
  ⟨fun _ ↦ isAffineMap_const F z₀, fun _ ↦ isAffineMap_const F z₀⟩

variable {F}

/-- Right-argument affinity of a bi-affine map for fixed first argument `x`. -/
theorem IsBiAffineMap.right {φ : a → b → c} (hφ : IsBiAffineMap F φ) (x : a) :
    IsAffineMap F (φ x) := hφ.1 x

/-- Left-argument affinity of a bi-affine map for fixed second argument `y`. -/
theorem IsBiAffineMap.left {φ : a → b → c} (hφ : IsBiAffineMap F φ) (y : b) :
    IsAffineMap F (fun x ↦ φ x y) := hφ.2 y

/-- Extending an affine morphism `f : a → c` trivially along a second argument yields a
bi-affine map. -/
theorem IsAffineMap.isBiAffineMap_fst {f : a → c} (hf : IsAffineMap F f) :
    IsBiAffineMap F (fun x (_ : b) ↦ f x) :=
  ⟨fun x ↦ isAffineMap_const F (f x), fun _ ↦ hf⟩

/-- Extending an affine morphism `g : b → c` trivially along a first argument yields a
bi-affine map. -/
theorem IsAffineMap.isBiAffineMap_snd {g : b → c} (hg : IsAffineMap F g) :
    IsBiAffineMap F (fun (_ : a) y ↦ g y) :=
  ⟨fun _ ↦ hg, fun y ↦ isAffineMap_const F (g y)⟩

/-- Swapping arguments preserves `AbelianHeap.IsBiAffineMap`. -/
theorem IsBiAffineMap.swap {φ : a → b → c} (hφ : IsBiAffineMap F φ) :
    IsBiAffineMap F (Function.swap φ) :=
  ⟨hφ.2, hφ.1⟩

/-- Post-composing a bi-affine map with an affine morphism yields a bi-affine map. -/
theorem IsAffineMap.comp_biAffineMap {g : c → d} {φ : a → b → c}
    (hg : IsAffineMap F g) (hφ : IsBiAffineMap F φ) :
    IsBiAffineMap F (fun x y ↦ g (φ x y)) :=
  ⟨fun x ↦ hg.comp (hφ.1 x), fun y ↦ hg.comp (hφ.2 y)⟩

/-- Pre-composing a bi-affine map in both arguments with affine morphisms yields a bi-affine
map. -/
theorem IsBiAffineMap.comp {φ : a → b → c} {f₁ : a' → a} {f₂ : b' → b}
    (hφ : IsBiAffineMap F φ) (hf₁ : IsAffineMap F f₁) (hf₂ : IsAffineMap F f₂) :
    IsBiAffineMap F (fun x y ↦ φ (f₁ x) (f₂ y)) :=
  ⟨fun x ↦ (hφ.1 (f₁ x)).comp hf₂, fun y ↦ (hφ.2 (f₂ y)).comp hf₁⟩

/-- Pre-composing a bi-affine map in the left argument with an affine morphism yields a
bi-affine map. -/
theorem IsBiAffineMap.comp_left {φ : a → b → c} {f : a' → a}
    (hφ : IsBiAffineMap F φ) (hf : IsAffineMap F f) :
    IsBiAffineMap F (fun x y ↦ φ (f x) y) :=
  hφ.comp hf (isAffineMap_id F)

/-- Pre-composing a bi-affine map in the right argument with an affine morphism yields a
bi-affine map. -/
theorem IsBiAffineMap.comp_right {φ : a → b → c} {g : b' → b}
    (hφ : IsBiAffineMap F φ) (hg : IsAffineMap F g) :
    IsBiAffineMap F (fun x y ↦ φ x (g y)) :=
  hφ.comp (isAffineMap_id F) hg

/-- Pointwise ternary heap combination of three bi-affine maps is bi-affine. -/
theorem IsBiAffineMap.heapOp {φ₁ φ₂ φ₃ : a → b → c}
    (h₁ : IsBiAffineMap F φ₁) (h₂ : IsBiAffineMap F φ₂) (h₃ : IsBiAffineMap F φ₃) :
    IsBiAffineMap F (fun x y ↦ AbelianHeap.heapOp (φ₁ x y) (φ₂ x y) (φ₃ x y)) :=
  ⟨fun x ↦ (h₁.1 x).heapOp (h₂.1 x) (h₃.1 x), fun y ↦ (h₁.2 y).heapOp (h₂.2 y) (h₃.2 y)⟩

variable (F)

/-- A ternary map `P : a → b → c → d` between `F`-affine spaces is **tri-affine**
(`AbelianHeap.IsTriAffineMap`) if it is an affine morphism in each of its three arguments
separately. -/
@[expose]
def IsTriAffineMap (P : a → b → c → d) : Prop :=
  (∀ (y : b) (z : c), IsAffineMap F (fun x ↦ P x y z)) ∧
    (∀ (x : a) (z : c), IsAffineMap F (fun y ↦ P x y z)) ∧
    ∀ (x : a) (y : b), IsAffineMap F (fun z ↦ P x y z)

/-- Definitional unfolding of `AbelianHeap.IsTriAffineMap`. -/
theorem isTriAffineMap_def (P : a → b → c → d) :
    IsTriAffineMap F P =
      ((∀ (y : b) (z : c), IsAffineMap F (fun x ↦ P x y z)) ∧
        (∀ (x : a) (z : c), IsAffineMap F (fun y ↦ P x y z)) ∧
        ∀ (x : a) (y : b), IsAffineMap F (fun z ↦ P x y z)) := rfl

/-- Characterization of `AbelianHeap.IsTriAffineMap`. -/
@[grind =]
theorem isTriAffineMap_iff {P : a → b → c → d} :
    IsTriAffineMap F P ↔
      (∀ (y : b) (z : c), IsAffineMap F (fun x ↦ P x y z)) ∧
        (∀ (x : a) (z : c), IsAffineMap F (fun y ↦ P x y z)) ∧
        ∀ (x : a) (y : b), IsAffineMap F (fun z ↦ P x y z) := Iff.rfl

variable {F} in
/-- First-argument affinity of a tri-affine map. -/
theorem IsTriAffineMap.fst {P : a → b → c → d} (hP : IsTriAffineMap F P) (y : b) (z : c) :
    IsAffineMap F (fun x ↦ P x y z) := hP.1 y z

variable {F} in
/-- Second-argument affinity of a tri-affine map. -/
theorem IsTriAffineMap.snd {P : a → b → c → d} (hP : IsTriAffineMap F P) (x : a) (z : c) :
    IsAffineMap F (fun y ↦ P x y z) := hP.2.1 x z

variable {F} in
/-- Third-argument affinity of a tri-affine map. -/
theorem IsTriAffineMap.thd {P : a → b → c → d} (hP : IsTriAffineMap F P) (x : a) (y : b) :
    IsAffineMap F (fun z ↦ P x y z) := hP.2.2 x y

variable {F} in
/-- Fixing the third argument of a tri-affine map yields a bi-affine map. -/
theorem IsTriAffineMap.biAffine_fst_snd {P : a → b → c → d} (hP : IsTriAffineMap F P) (z : c) :
    IsBiAffineMap F (fun x y ↦ P x y z) :=
  ⟨fun x ↦ hP.snd x z, fun y ↦ hP.fst y z⟩

/-- An **affgebra multiplication** on an `F`-affine space `a` is a bi-affine binary product
`np : a → a → a`. -/
@[expose]
def IsAffgebraMul (np : a → a → a) : Prop := IsBiAffineMap F np

/-- Definitional unfolding of `AbelianHeap.IsAffgebraMul`. -/
theorem isAffgebraMul_def (np : a → a → a) :
    IsAffgebraMul F np = IsBiAffineMap F np := rfl

/-- Characterization of `AbelianHeap.IsAffgebraMul`. -/
@[simp, grind =]
theorem isAffgebraMul_iff {np : a → a → a} :
    IsAffgebraMul F np ↔ IsBiAffineMap F np := Iff.rfl

variable {F}

/-- The opposite binary operation of an affgebra multiplication is an affgebra multiplication. -/
theorem IsAffgebraMul.swap {np : a → a → a} (hnp : IsAffgebraMul F np) :
    IsAffgebraMul F (Function.swap np) :=
  IsBiAffineMap.swap hnp

end BiAndTriAffine

section LinearizeBiAndTri

private lemma linearizeBi_raw_eq_sub_right (F : Type*) {a b : Type*} [Ring F]
    [AbelianHeap a] [AffineHeap F a] [AbelianHeap b] [AffineHeap F b]
    (o : a) (u : b) {φ : a → a → b} (hφ : IsBiAffineMap F φ) (x y : Retract o) :
    toRetract u (heapOp (heapOp (φ (ofRetract o x) (ofRetract o y))
      (φ (ofRetract o x) o) (φ o o)) (φ o (ofRetract o y)) u) =
      linearizeMap F o u (φ (ofRetract o x)) (hφ.1 _) y -
        linearizeMap F o u (φ o) (hφ.1 o) y := by
  apply Retract.ext (e := u)
  rw [ofRetract_toRetract, ofRetract_sub, ofRetract_linearizeMap_apply,
    ofRetract_linearizeMap_apply]
  apply (toRetract u).injective
  simp only [toRetract_heapOp]
  abel

private lemma linearizeBi_raw_eq_sub_left (F : Type*) {a b : Type*} [Ring F]
    [AbelianHeap a] [AffineHeap F a] [AbelianHeap b] [AffineHeap F b]
    (o : a) (u : b) {φ : a → a → b} (hφ : IsBiAffineMap F φ) (x y : Retract o) :
    toRetract u (heapOp (heapOp (φ (ofRetract o x) (ofRetract o y))
      (φ (ofRetract o x) o) (φ o o)) (φ o (ofRetract o y)) u) =
      linearizeMap F o u (fun z ↦ φ z (ofRetract o y)) (hφ.2 _) x -
        linearizeMap F o u (fun z ↦ φ z o) (hφ.2 o) x := by
  apply Retract.ext (e := u)
  rw [ofRetract_toRetract, ofRetract_sub, ofRetract_linearizeMap_apply,
    ofRetract_linearizeMap_apply]
  apply (toRetract u).injective
  simp only [toRetract_heapOp]
  abel

variable (F : Type*) {a b : Type*} [CommRing F]
  [AbelianHeap a] [AffineHeap F a] [AbelianHeap b] [AffineHeap F b]

/-- Linearization of a bi-affine map `φ : a → a → b` at `(o, u)` into an `F`-bilinear map
`T_{o,u} φ : Retract o →ₗ[F] Retract o →ₗ[F] Retract u` defined by
`T_{o,u} φ(x, y) = φ(x, y) -_u φ(x, o) +_u φ(o, o) -_u φ(o, y)`. -/
@[expose]
def linearizeBi (o : a) (u : b) (φ : a → a → b) (hφ : IsBiAffineMap F φ) :
    Retract o →ₗ[F] Retract o →ₗ[F] Retract u where
  toFun x :=
    { toFun := fun y ↦
        toRetract u (heapOp (heapOp (φ (ofRetract o x) (ofRetract o y))
          (φ (ofRetract o x) o) (φ o o)) (φ o (ofRetract o y)) u)
      map_add' := fun y₁ y₂ ↦ by
        simp only [linearizeBi_raw_eq_sub_right F o u hφ, map_add]
        abel
      map_smul' := fun α y ↦ by
        simp only [linearizeBi_raw_eq_sub_right F o u hφ, map_smul, RingHom.id_apply, smul_sub] }
  map_add' x₁ x₂ := by
    ext y
    change toRetract u (heapOp (heapOp (φ (ofRetract o (x₁ + x₂)) (ofRetract o y))
        (φ (ofRetract o (x₁ + x₂)) o) (φ o o)) (φ o (ofRetract o y)) u) =
      toRetract u (heapOp (heapOp (φ (ofRetract o x₁) (ofRetract o y))
        (φ (ofRetract o x₁) o) (φ o o)) (φ o (ofRetract o y)) u) +
      toRetract u (heapOp (heapOp (φ (ofRetract o x₂) (ofRetract o y))
        (φ (ofRetract o x₂) o) (φ o o)) (φ o (ofRetract o y)) u)
    simp only [linearizeBi_raw_eq_sub_left F o u hφ, map_add]
    abel
  map_smul' α x := by
    ext y
    change toRetract u (heapOp (heapOp (φ (ofRetract o (α • x)) (ofRetract o y))
        (φ (ofRetract o (α • x)) o) (φ o o)) (φ o (ofRetract o y)) u) =
      α • toRetract u (heapOp (heapOp (φ (ofRetract o x) (ofRetract o y))
        (φ (ofRetract o x) o) (φ o o)) (φ o (ofRetract o y)) u)
    simp only [linearizeBi_raw_eq_sub_left F o u hφ, map_smul, smul_sub]

/-- Pointwise unwrapping of `AbelianHeap.linearizeBi`. -/
@[simp, grind =]
theorem ofRetract_linearizeBi_apply (o : a) (u : b) {φ : a → a → b} (hφ : IsBiAffineMap F φ)
    (x y : Retract o) :
    ofRetract u (linearizeBi F o u φ hφ x y) =
      heapOp (heapOp (φ (ofRetract o x) (ofRetract o y))
        (φ (ofRetract o x) o) (φ o o)) (φ o (ofRetract o y)) u := rfl

/-- Evaluation of `AbelianHeap.linearizeBi` inside `Retract u`. -/
theorem linearizeBi_apply (o : a) (u : b) {φ : a → a → b} (hφ : IsBiAffineMap F φ)
    (x y : Retract o) :
    linearizeBi F o u φ hφ x y =
      toRetract u (φ (ofRetract o x) (ofRetract o y)) -
        toRetract u (φ (ofRetract o x) o) +
        toRetract u (φ o o) -
        toRetract u (φ o (ofRetract o y)) := by
  apply Retract.ext (e := u)
  rw [ofRetract_linearizeBi_apply, ofRetract_sub, ofRetract_add, ofRetract_sub,
    ofRetract_toRetract, ofRetract_toRetract, ofRetract_toRetract, ofRetract_toRetract]
  apply (toRetract u).injective
  simp only [toRetract_heapOp]
  abel

/-- Right-slice decomposition of `AbelianHeap.linearizeBi` as the difference of unary
linearizations of `φ x` and `φ o`. -/
theorem linearizeBi_eq_sub_linearizeMap (o : a) (u : b) {φ : a → a → b}
    (hφ : IsBiAffineMap F φ) (x y : Retract o) :
    linearizeBi F o u φ hφ x y =
      linearizeMap F o u (φ (ofRetract o x)) (hφ.1 _) y -
        linearizeMap F o u (φ o) (hφ.1 o) y :=
  linearizeBi_raw_eq_sub_right F o u hφ x y

/-- Left-slice decomposition of `AbelianHeap.linearizeBi` as the difference of unary
linearizations of `φ · y` and `φ · o`. -/
theorem linearizeBi_eq_sub_linearizeMap_left (o : a) (u : b) {φ : a → a → b}
    (hφ : IsBiAffineMap F φ) (x y : Retract o) :
    linearizeBi F o u φ hφ x y =
      linearizeMap F o u (fun z ↦ φ z (ofRetract o y)) (hφ.2 _) x -
        linearizeMap F o u (fun z ↦ φ z o) (hφ.2 o) x :=
  linearizeBi_raw_eq_sub_left F o u hφ x y

/-- Basepoint-change naturality of `AbelianHeap.linearizeBi`:
`τ_u^v (T_{o,u} φ(x, y)) = T_{e,v} φ(τ_o^e x, τ_o^e y)`. -/
theorem linearizeBi_retractLinearEquiv (o e : a) (u v : b) {φ : a → a → b}
    (hφ : IsBiAffineMap F φ) (x y : Retract o) :
    retractLinearEquiv (F := F) u v (linearizeBi F o u φ hφ x y) =
      linearizeBi F e v φ hφ (retractLinearEquiv (F := F) o e x)
        (retractLinearEquiv (F := F) o e y) := by
  apply Retract.ext (e := v)
  rw [retractLinearEquiv_apply, ofRetract_retractAddEquiv_apply, ofRetract_linearizeBi_apply,
    ofRetract_linearizeBi_apply, retractLinearEquiv_apply, retractLinearEquiv_apply,
    ofRetract_retractAddEquiv_apply, ofRetract_retractAddEquiv_apply]
  have hxy := (hφ.2 (heapOp (ofRetract o y) o e)).map_heapOp (ofRetract o x) o e
  have hx := (hφ.1 (ofRetract o x)).map_heapOp (ofRetract o y) o e
  have ho := (hφ.1 o).map_heapOp (ofRetract o y) o e
  have he := (hφ.1 e).map_heapOp (ofRetract o y) o e
  have hxe := (hφ.2 e).map_heapOp (ofRetract o x) o e
  apply (toRetract v).injective
  simp only [toRetract_heapOp, hxy, hx, ho, he, hxe]
  abel

private lemma linearizeTri_slice_eq (o : a) {P : a → a → a → a} (hP : IsTriAffineMap F P)
    (x y z : Retract o) :
    linearizeBi F o o (fun u v ↦ P u v (ofRetract o z))
      (hP.biAffine_fst_snd (ofRetract o z)) x y -
      linearizeBi F o o (fun u v ↦ P u v o) (hP.biAffine_fst_snd o) x y =
      (toRetract o (P (ofRetract o x) (ofRetract o y) (ofRetract o z)) -
        toRetract o (P (ofRetract o x) o (ofRetract o z)) +
        toRetract o (P o o (ofRetract o z)) -
        toRetract o (P o (ofRetract o y) (ofRetract o z))) -
        (toRetract o (P (ofRetract o x) (ofRetract o y) o) -
          toRetract o (P (ofRetract o x) o o) +
          toRetract o (P o o o) -
          toRetract o (P o (ofRetract o y) o)) := by
  rw [linearizeBi_apply, linearizeBi_apply]

/-- Linearization of a tri-affine map `P : a → a → a → a` at a basepoint `o : a` into an
`F`-trilinear map `T_o P : Retract o →ₗ[F] Retract o →ₗ[F] Retract o →ₗ[F] Retract o` via
`T_o P(x, y, z) = T_{o,o}(P - - z)(x, y) -_o T_{o,o}(P - - o)(x, y)`. -/
@[expose]
def linearizeTri (o : a) (P : a → a → a → a) (hP : IsTriAffineMap F P) :
    Retract o →ₗ[F] Retract o →ₗ[F] Retract o →ₗ[F] Retract o where
  toFun x :=
    { toFun := fun y ↦
        { toFun := fun z ↦
            linearizeBi F o o (fun u v ↦ P u v (ofRetract o z))
              (hP.biAffine_fst_snd (ofRetract o z)) x y -
              linearizeBi F o o (fun u v ↦ P u v o) (hP.biAffine_fst_snd o) x y
          map_add' := fun z₁ z₂ ↦ by
            simp only [linearizeBi_apply]
            have ha1 := (hP.thd (ofRetract o x) (ofRetract o y)).map_heapOp
            have ha2 := (hP.thd (ofRetract o x) o).map_heapOp
            have ha3 := (hP.thd o (ofRetract o y)).map_heapOp
            have ha4 := (hP.thd o o).map_heapOp
            rw [ofRetract_add o, ha1, ha2, ha3, ha4]
            simp only [toRetract_heapOp]
            abel
          map_smul' := fun α z ↦ by
            simp only [linearizeBi_apply]
            have hb1 := (hP.thd (ofRetract o x) (ofRetract o y)).map_triScale
            have hb2 := (hP.thd (ofRetract o x) o).map_triScale
            have hb3 := (hP.thd o (ofRetract o y)).map_triScale
            have hb4 := (hP.thd o o).map_triScale
            rw [Retract.ofRetract_smul, hb1, hb2, hb3, hb4, RingHom.id_apply]
            have hconv : ∀ p q : a,
                toRetract o (triScale α p q) =
                  toRetract o p + α • (toRetract o q - toRetract o p) := fun p q ↦ by
              rw [triScale_eq_ofRetract o α p q, toRetract_ofRetract, sub_smul, one_smul, smul_sub]
              abel
            rw [hconv, hconv, hconv, hconv]
            simp only [smul_add, smul_sub]
            abel }
      map_add' := fun y₁ y₂ ↦ LinearMap.ext fun z ↦ by
        simp only [LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk, map_add]
        abel
      map_smul' := fun α y ↦ LinearMap.ext fun z ↦ by
        simp only [RingHom.id_apply, LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk,
          map_smul, smul_sub] }
  map_add' x₁ x₂ := LinearMap.ext fun y ↦ LinearMap.ext fun z ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add]
    abel
  map_smul' α x := LinearMap.ext fun y ↦ LinearMap.ext fun z ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply, LinearMap.smul_apply, map_smul,
      smul_sub]

/-- Evaluation of `AbelianHeap.linearizeTri` as the difference of `z`- and `o`-slice
bi-linearizations. -/
@[simp, grind =]
theorem linearizeTri_apply (o : a) (P : a → a → a → a) (hP : IsTriAffineMap F P)
    (x y z : Retract o) :
    linearizeTri F o P hP x y z =
      linearizeBi F o o (fun u v ↦ P u v (ofRetract o z))
        (hP.biAffine_fst_snd (ofRetract o z)) x y -
        linearizeBi F o o (fun u v ↦ P u v o) (hP.biAffine_fst_snd o) x y := rfl

/-- Eight-term alternating-sum evaluation of `AbelianHeap.linearizeTri` inside `Retract o`. -/
theorem linearizeTri_eq_alternating_sum (o : a) {P : a → a → a → a} (hP : IsTriAffineMap F P)
    (x y z : Retract o) :
    linearizeTri F o P hP x y z =
      (toRetract o (P (ofRetract o x) (ofRetract o y) (ofRetract o z)) -
        toRetract o (P (ofRetract o x) o (ofRetract o z)) +
        toRetract o (P o o (ofRetract o z)) -
        toRetract o (P o (ofRetract o y) (ofRetract o z))) -
        (toRetract o (P (ofRetract o x) (ofRetract o y) o) -
          toRetract o (P (ofRetract o x) o o) +
          toRetract o (P o o o) -
          toRetract o (P o (ofRetract o y) o)) :=
  linearizeTri_slice_eq F o hP x y z

/-- Basepoint-change naturality of `AbelianHeap.linearizeTri`:
`τ_o^e (T_o P(x, y, z)) = T_e P(τ_o^e x, τ_o^e y, τ_o^e z)`. -/
theorem linearizeTri_retractLinearEquiv (o e : a) {P : a → a → a → a}
    (hP : IsTriAffineMap F P) (x y z : Retract o) :
    retractLinearEquiv (F := F) o e (linearizeTri F o P hP x y z) =
      linearizeTri F e P hP (retractLinearEquiv (F := F) o e x)
        (retractLinearEquiv (F := F) o e y) (retractLinearEquiv (F := F) o e z) := by
  rw [linearizeTri_apply, map_sub,
    linearizeBi_retractLinearEquiv F o e o e (hP.biAffine_fst_snd (ofRetract o z)),
    linearizeBi_retractLinearEquiv F o e o e (hP.biAffine_fst_snd o),
    linearizeTri_apply, linearizeBi_apply, linearizeBi_apply, linearizeBi_apply,
    linearizeBi_apply]
  set x' := ofRetract e (retractLinearEquiv (F := F) o e x)
  set y' := ofRetract e (retractLinearEquiv (F := F) o e y)
  have hz : ofRetract e (retractLinearEquiv (F := F) o e z) = heapOp (ofRetract o z) o e := rfl
  rw [hz]
  have h1 := (hP.thd x' y').map_heapOp (ofRetract o z) o e
  have h2 := (hP.thd x' e).map_heapOp (ofRetract o z) o e
  have h3 := (hP.thd e e).map_heapOp (ofRetract o z) o e
  have h4 := (hP.thd e y').map_heapOp (ofRetract o z) o e
  simp only [h1, h2, h3, h4, toRetract_heapOp]
  abel

end LinearizeBiAndTri

section VectorBiAffineDecomp

variable {F V W : Type*} [CommRing F]
  [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]

/-- Uniqueness of the bilinear, left-linear, right-linear, and constant components in a
bi-affine decomposition `B x y + l x + m y + c` on `F`-modules. -/
theorem bilin_linear_add_unique
    {B₁ B₂ : V →ₗ[F] V →ₗ[F] W} {l₁ l₂ m₁ m₂ : V →ₗ[F] W} {c₁ c₂ : W}
    (h : ∀ x y : V, B₁ x y + l₁ x + m₁ y + c₁ = B₂ x y + l₂ x + m₂ y + c₂) :
    B₁ = B₂ ∧ l₁ = l₂ ∧ m₁ = m₂ ∧ c₁ = c₂ := by
  have hc : c₁ = c₂ := by
    have h00 := h 0 0
    simp only [map_zero, zero_add] at h00
    exact h00
  subst hc
  have hl : l₁ = l₂ := by
    ext x
    have hx0 := h x 0
    simp only [map_zero, zero_add, add_zero] at hx0
    exact add_right_cancel hx0
  subst hl
  have hm : m₁ = m₂ := by
    ext y
    have h0y := h 0 y
    simp only [map_zero, LinearMap.zero_apply, zero_add] at h0y
    exact add_right_cancel h0y
  subst hm
  refine ⟨?_, rfl, rfl, rfl⟩
  ext x y
  have hxy := h x y
  exact add_right_cancel (add_right_cancel (add_right_cancel hxy))

section WithAffine

variable [AbelianHeap V] [AffineHeap F V] [AbelianHeap W] [AffineHeap F W]

private def affineLinearPart
    (hV : ∀ x y z : V, heapOp x y z = x - y + z)
    (hW : ∀ x y z : W, heapOp x y z = x - y + z)
    (sV : ∀ (α : F) (x y : V), triScale α x y = (1 - α) • x + α • y)
    (sW : ∀ (α : F) (x y : W), triScale α x y = (1 - α) • x + α • y)
    (f : V → W) (hf : IsAffineMap F f) : V →ₗ[F] W where
  toFun x := f x - f 0
  map_add' x y := by
    have hm := hf.map_heapOp x 0 y
    rw [hV, hW, sub_zero] at hm
    rw [hm]; abel
  map_smul' α x := by
    have hs := hf.map_triScale α 0 x
    rw [sV, sW, smul_zero, zero_add, sub_smul, one_smul] at hs
    rw [RingHom.id_apply, hs]
    simp only [smul_sub]
    abel

/-- Characterization of `AbelianHeap.IsBiAffineMap` between `F`-modules over a commutative ring
`F` whose heap and scaling operations match `x - y + z` and `(1 - α) • x + α • y`: a binary map
`φ : V → V → W` is bi-affine if and only if `φ x y = B x y + l x + m y + c` for an `F`-bilinear
map `B : V →ₗ[F] V →ₗ[F] W`, `F`-linear maps `l, m : V →ₗ[F] W`, and a constant `c : W`. -/
theorem isBiAffineMap_iff_exists_bilin_linear_add
    (hV : ∀ x y z : V, heapOp x y z = x - y + z)
    (hW : ∀ x y z : W, heapOp x y z = x - y + z)
    (sV : ∀ (α : F) (x y : V), triScale α x y = (1 - α) • x + α • y)
    (sW : ∀ (α : F) (x y : W), triScale α x y = (1 - α) • x + α • y)
    (φ : V → V → W) :
    IsBiAffineMap F φ ↔
      ∃ (B : V →ₗ[F] V →ₗ[F] W) (l m : V →ₗ[F] W) (c : W),
        ∀ x y : V, φ x y = B x y + l x + m y + c := by
  constructor
  · intro hφ
    let l := affineLinearPart hV hW sV sW (fun x ↦ φ x 0) (hφ.2 0)
    let m := affineLinearPart hV hW sV sW (φ 0) (hφ.1 0)
    let rowLin : V → (V →ₗ[F] W) := fun x ↦
      affineLinearPart hV hW sV sW (φ x) (hφ.1 x) - m
    let colLin : V → (V →ₗ[F] W) := fun y ↦
      affineLinearPart hV hW sV sW (fun x ↦ φ x y) (hφ.2 y) - l
    have hrow_eq_col : ∀ x y : V, rowLin x y = colLin y x := fun x y ↦ by
      change (φ x y - φ x 0) - (φ 0 y - φ 0 0) = (φ x y - φ 0 y) - (φ x 0 - φ 0 0)
      abel
    refine ⟨{
      toFun := rowLin
      map_add' := fun x₁ x₂ ↦ by
        ext y
        simp only [LinearMap.add_apply, hrow_eq_col, map_add]
      map_smul' := fun α x ↦ by
        ext y
        simp only [LinearMap.smul_apply, RingHom.id_apply, hrow_eq_col, map_smul] },
      l, m, φ 0 0, fun x y ↦ ?_⟩
    change φ x y = ((φ x y - φ x 0) - (φ 0 y - φ 0 0)) + (φ x 0 - φ 0 0) +
      (φ 0 y - φ 0 0) + φ 0 0
    abel
  · rintro ⟨B, l, m, c, hB⟩
    refine ⟨fun x ↦ ?_, fun y ↦ ?_⟩
    · rw [isAffineMap_iff_exists_linearMap_add hV hW sV sW]
      refine ⟨B x + m, l x + c, fun y ↦ ?_⟩
      rw [hB x y, LinearMap.add_apply]
      abel
    · rw [isAffineMap_iff_exists_linearMap_add hV hW sV sW]
      refine ⟨B.flip y + l, m y + c, fun x ↦ ?_⟩
      rw [hB x y, LinearMap.add_apply, LinearMap.flip_apply]
      abel

/-- Existence and uniqueness of the `(B, l, m, c)` decomposition for any bi-affine map
`φ : V → V → W` between `F`-modules over a commutative ring `F`. -/
theorem existsUnique_bilin_linear_add_of_isBiAffineMap
    (hV : ∀ x y z : V, heapOp x y z = x - y + z)
    (hW : ∀ x y z : W, heapOp x y z = x - y + z)
    (sV : ∀ (α : F) (x y : V), triScale α x y = (1 - α) • x + α • y)
    (sW : ∀ (α : F) (x y : W), triScale α x y = (1 - α) • x + α • y)
    {φ : V → V → W} (hφ : IsBiAffineMap F φ) :
    ∃! p : (V →ₗ[F] V →ₗ[F] W) × (V →ₗ[F] W) × (V →ₗ[F] W) × W,
      ∀ x y : V, φ x y = p.1 x y + p.2.1 x + p.2.2.1 y + p.2.2.2 := by
  obtain ⟨B, l, m, c, hB⟩ :=
    (isBiAffineMap_iff_exists_bilin_linear_add hV hW sV sW φ).mp hφ
  refine ⟨⟨B, l, m, c⟩, hB, ?_⟩
  rintro ⟨B', l', m', c'⟩ hB'
  obtain ⟨rfl, rfl, rfl, rfl⟩ :=
    bilin_linear_add_unique (fun x y ↦ (hB' x y).symm.trans (hB x y))
  rfl

end WithAffine

end VectorBiAffineDecomp

/-- Concrete positive witness: `(x, y) ↦ x * y + 2 * x - y + 3` on `ℚ` is bi-affine for
`Algebra.instAffineHeap ℚ ℚ`. -/
theorem isBiAffineMap_rat_bilin_affine :
    IsBiAffineMap ℚ (fun x y : ℚ ↦ x * y + 2 * x - y + 3) := by
  rw [isBiAffineMap_iff_exists_bilin_linear_add (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
    (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)]
  refine ⟨LinearMap.mul ℚ ℚ, 2 • LinearMap.id, -LinearMap.id, 3, fun x y ↦ ?_⟩
  simp only [LinearMap.mul_apply', LinearMap.smul_apply, LinearMap.id_coe, id_eq,
    LinearMap.neg_apply]
  ring

/-- Concrete negative witness: `(x, y) ↦ x * x + y` on `ℚ` is not bi-affine. -/
theorem not_isBiAffineMap_rat_sq_add :
    ¬ IsBiAffineMap ℚ (fun x y : ℚ ↦ x * x + y) := fun h ↦ by
  have hm := (h.2 0).map_heapOp 1 0 1
  simp only [Ring.heapOp_apply] at hm
  norm_num at hm

end AbelianHeap

end PaperLib
