module

public import Mathlib.Data.Set.Lattice.Image
public import Mathlib.Data.ZMod.Defs

import Mathlib.Tactic.Ring

/-!
# Median Algebras: Equational Theory, Morphisms, Convexity, and Helly's Theorem

Foundational theory of median algebras in the equational sense of Sholander and
Bandelt--Hedlíková inside `namespace PaperLib`:

1. **Axioms and equational calculus**: `PaperLib.MedianAlgebra` (symmetry, majority
   `median_self_left`, five-variable distributivity `median_distrib`), derived
   majority/rotation/absorption laws, and `median_distrib_right` / `median_distrib_three`.
2. **Morphisms and equivalences**: `PaperLib.MedianHom` (`FunLike`) and `PaperLib.MedianEquiv`
   (`EquivLike`).
3. **Canonical instances and subalgebras**: `Bool`, `ZMod 2`, `PaperLib.boolMedianEquivZMod2`,
   `Pi`, `Prod`, the non-instance `PaperLib.DistribLattice.toMedianAlgebra`, and
   `PaperLib.IsMedianSubalgebra`.
4. **Intervals, convexity, and Helly's theorem**: `PaperLib.MedianAlgebra.interval`,
   `PaperLib.MedianAlgebra.IsConvex`, three-interval intersection uniqueness, and Helly's
   finite-intersection theorem (`sInter_finset_nonempty_of_pairwise_nonempty_inter` and
   `iInter_nonempty_of_pairwise_nonempty_inter`).
5. **Nontrivial positive and negative witnesses**: Subcube and diagonal witnesses on `Fin 2 → Bool`
   separating `IsMedianSubalgebra` from `IsConvex`, non-median XOR on `Bool`, and the
   singleton-empty boundary witness for Helly's theorem.

## Main declarations

- `PaperLib.MedianAlgebra`, `PaperLib.MedianAlgebra.median`, `PaperLib.MedianAlgebra.ext`,
  `PaperLib.MedianAlgebra.median_self_right`, `PaperLib.MedianAlgebra.median_self_mid`,
  `PaperLib.MedianAlgebra.median_rotate`, `PaperLib.MedianAlgebra.median_comm_outer`,
  `PaperLib.MedianAlgebra.median_distrib_right`, `PaperLib.MedianAlgebra.median_distrib_three`
- `PaperLib.MedianHom`, `PaperLib.MedianEquiv`
- `PaperLib.Bool.instMedianAlgebra`, `PaperLib.ZMod.instMedianAlgebraTwo`,
  `PaperLib.boolMedianEquivZMod2`, `PaperLib.Pi.instMedianAlgebra`,
  `PaperLib.Pi.projMedianHom`, `PaperLib.Pi.medianHomPi`, `PaperLib.Prod.instMedianAlgebra`,
  `PaperLib.Prod.fstMedianHom`, `PaperLib.Prod.sndMedianHom`,
  `PaperLib.DistribLattice.toMedianAlgebra`
- `PaperLib.IsMedianSubalgebra`, `PaperLib.Subtype.instMedianAlgebra`,
  `PaperLib.IsMedianSubalgebra.subtypeHom`, `PaperLib.IsMedianSubalgebra.univ`,
  `PaperLib.IsMedianSubalgebra.inter`, `PaperLib.IsMedianSubalgebra.preimage`,
  `PaperLib.IsMedianSubalgebra.image`, `PaperLib.IsMedianSubalgebra.range`
- `PaperLib.MedianAlgebra.interval`, `PaperLib.MedianAlgebra.interval_subset_of_mem`,
  `PaperLib.MedianAlgebra.mem_interval_iff_inter_eq`, `PaperLib.MedianAlgebra.IsConvex`,
  `PaperLib.MedianAlgebra.isConvex_interval`, `PaperLib.MedianAlgebra.IsConvex.isMedianSubalgebra`,
  `PaperLib.MedianAlgebra.sInter_finset_nonempty_of_pairwise_nonempty_inter`,
  `PaperLib.MedianAlgebra.iInter_nonempty_of_pairwise_nonempty_inter`
-/

public section

namespace PaperLib

/-! ### Median algebras and equational calculus -/

section MedianAlgebraClass

/-- A **median algebra** is a carrier `M` equipped with a ternary majority/median operation
`median` that is totally symmetric, satisfies the majority law `median x x y = x`, and satisfies
five-variable distributivity `median (median x y z) u v = median x (median y u v) (median z u v)`.
-/
class MedianAlgebra (M : Type*) where
  /-- The ternary median operation on `M`. -/
  median : M → M → M → M
  /-- Right commutativity: `median x y z = median x z y`. -/
  median_comm_right (x y z : M) : median x y z = median x z y
  /-- Left commutativity: `median x y z = median y x z`. -/
  median_comm_left (x y z : M) : median x y z = median y x z
  /-- Left majority law: `median x x y = x`. -/
  median_self_left (x y : M) : median x x y = x
  /-- Five-variable distributivity:
  `median (median x y z) u v = median x (median y u v) (median z u v)`. -/
  median_distrib (x y z u v : M) :
    median (median x y z) u v = median x (median y u v) (median z u v)

export MedianAlgebra (median)

namespace MedianAlgebra

attribute [simp, grind =] median_self_left

/-- Two median algebra structures on `M` coincide whenever their `median` operations agree. -/
@[ext]
theorem ext {M : Type*} {I₁ I₂ : MedianAlgebra M}
    (h : ∀ x y z : M, @median M I₁ x y z = @median M I₂ x y z) : I₁ = I₂ := by
  cases I₁ with | mk m₁ _ _ _ _ =>
  cases I₂ with | mk m₂ _ _ _ _ =>
  have hm : m₁ = m₂ := funext fun x ↦ funext fun y ↦ funext fun z ↦ h x y z
  subst hm
  rfl

section EquationalCalculus

variable {M : Type*} [MedianAlgebra M]

/-- Right majority law: `median x y y = y`. -/
@[simp, grind =] theorem median_self_right (x y : M) : median x y y = y :=
  (median_comm_left x y y).trans ((median_comm_right y x y).trans (median_self_left y x))

/-- Outer majority law: `median x y x = x`. -/
@[simp, grind =] theorem median_self_mid (x y : M) : median x y x = x :=
  (median_comm_right x y x).trans (median_self_left x y)

/-- Cyclic rotation of arguments: `median x y z = median y z x`. -/
theorem median_rotate (x y z : M) : median x y z = median y z x :=
  (median_comm_left x y z).trans (median_comm_right y x z)

/-- Outer transposition of arguments: `median x y z = median z y x`. -/
theorem median_comm_outer (x y z : M) : median x y z = median z y x :=
  (median_comm_right x y z).trans ((median_comm_left x z y).trans (median_comm_right z x y))

/-- Right-argument five-variable distributivity:
`median u v (median x y z) = median (median u v x) (median u v y) z`. -/
theorem median_distrib_right (u v x y z : M) :
    median u v (median x y z) = median (median u v x) (median u v y) z := by
  calc median u v (median x y z)
      = median (median x y z) u v := (median_rotate (median x y z) u v).symm
    _ = median (median z x y) u v := by rw [median_rotate x y z, median_rotate y z x]
    _ = median z (median x u v) (median y u v) := median_distrib z x y u v
    _ = median (median x u v) (median y u v) z := median_rotate z _ _
    _ = median (median u v x) (median u v y) z := by rw [median_rotate x u v, median_rotate y u v]

@[simp, grind =] theorem median_absorb_right (u v x : M) :
    median u v (median u v x) = median u v x := by
  rw [median_distrib_right, median_self_mid, median_self_right]

@[simp, grind =] theorem median_absorb_left (x u v : M) :
    median (median x u v) u v = median x u v := by
  rw [median_distrib, median_self_left, median_self_mid]

/-- Full three-argument distributivity:
`median u v (median x y z) = median (median u v x) (median u v y) (median u v z)`. -/
theorem median_distrib_three (u v x y z : M) :
    median u v (median x y z) = median (median u v x) (median u v y) (median u v z) := by
  calc median u v (median x y z)
      = median u v (median u v (median x y z)) := (median_absorb_right u v (median x y z)).symm
    _ = median u v (median (median u v x) (median u v y) z) := by
      rw [median_distrib_right u v x y z]
    _ = median u v (median z (median u v x) (median u v y)) := by
      rw [median_rotate (median u v x) (median u v y) z, median_rotate (median u v y) z _]
    _ = median (median u v z) (median u v (median u v x)) (median u v y) :=
      median_distrib_right u v z (median u v x) (median u v y)
    _ = median (median u v z) (median u v x) (median u v y) := by rw [median_absorb_right]
    _ = median (median u v x) (median u v y) (median u v z) := median_rotate _ _ _

end EquationalCalculus
end MedianAlgebra
end MedianAlgebraClass

/-! ### Morphisms and equivalences of median algebras -/

section MorphismsAndEquivalences

/-- A homomorphism of median algebras `M → N`, preserving the ternary `median` operation. -/
structure MedianHom (M N : Type*) [MedianAlgebra M] [MedianAlgebra N] where
  /-- The underlying function of a median algebra homomorphism. -/
  toFun : M → N
  /-- A median algebra homomorphism preserves the ternary `median` operation. -/
  map_median' : ∀ x y z : M, toFun (median x y z) = median (toFun x) (toFun y) (toFun z)

namespace MedianHom

section Basic

variable {M N P Q : Type*} [MedianAlgebra M] [MedianAlgebra N] [MedianAlgebra P] [MedianAlgebra Q]

/-- `FunLike` instance for `MedianHom`. -/
instance instFunLike : FunLike (MedianHom M N) M N where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; congr

/-- Two median algebra homomorphisms are equal if they agree pointwise. -/
@[ext] theorem ext {f g : MedianHom M N} (h : ∀ x : M, f x = g x) : f = g := DFunLike.ext f g h

@[simp] lemma coe_mk (f : M → N)
    (hf : ∀ x y z : M, f (median x y z) = median (f x) (f y) (f z)) : ⇑(mk f hf) = f := rfl

@[simp] lemma toFun_eq_coe (f : MedianHom M N) : f.toFun = f := rfl

/-- Every median algebra homomorphism preserves `median`. -/
@[simp, grind =] theorem map_median (f : MedianHom M N) (x y z : M) :
    f (median x y z) = median (f x) (f y) (f z) := f.map_median' x y z

variable (M) in
/-- The identity homomorphism on a median algebra `M`. -/
@[expose] protected def id : MedianHom M M := ⟨_root_.id, fun _ _ _ ↦ rfl⟩

lemma id_def : ⇑(MedianHom.id M) = _root_.id := rfl

@[simp, grind =] lemma id_apply (x : M) : MedianHom.id M x = x := rfl

/-- Composition of median algebra homomorphisms. -/
@[expose] def comp (g : MedianHom N P) (f : MedianHom M N) : MedianHom M P :=
  ⟨g ∘ f, fun x y z ↦ by simp⟩

lemma comp_def (g : MedianHom N P) (f : MedianHom M N) : ⇑(g.comp f) = g ∘ f := rfl

@[simp, grind =] lemma comp_apply (g : MedianHom N P) (f : MedianHom M N) (x : M) :
    (g.comp f) x = g (f x) := rfl

@[simp] lemma comp_id (f : MedianHom M N) : f.comp (MedianHom.id M) = f := ext fun _ ↦ rfl

@[simp] lemma id_comp (f : MedianHom M N) : (MedianHom.id N).comp f = f := ext fun _ ↦ rfl

lemma comp_assoc (h : MedianHom P Q) (g : MedianHom N P) (f : MedianHom M N) :
    (h.comp g).comp f = h.comp (g.comp f) := rfl

end Basic

end MedianHom

/-- A bundled isomorphism of median algebras `M ≃ N` preserving the ternary `median` operation. -/
structure MedianEquiv (M N : Type*) [MedianAlgebra M] [MedianAlgebra N] extends M ≃ N where
  /-- A median algebra isomorphism preserves the ternary `median` operation. -/
  map_median' : ∀ x y z : M, toFun (median x y z) = median (toFun x) (toFun y) (toFun z)

namespace MedianEquiv

variable {M N P Q : Type*} [MedianAlgebra M] [MedianAlgebra N] [MedianAlgebra P] [MedianAlgebra Q]

/-- `EquivLike` instance for `MedianEquiv`. -/
instance instEquivLike : EquivLike (MedianEquiv M N) M N where
  coe e := e.toFun
  inv e := e.invFun
  left_inv e := e.left_inv
  right_inv e := e.right_inv
  coe_injective' e₁ e₂ h₁ _ := by cases e₁; cases e₂; congr; exact Equiv.coe_fn_injective h₁

/-- Two median algebra equivalences are equal if they agree pointwise. -/
@[ext] theorem ext {e₁ e₂ : MedianEquiv M N} (h : ∀ x : M, e₁ x = e₂ x) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

@[simp] lemma coe_toEquiv (e : MedianEquiv M N) : ⇑e.toEquiv = e := rfl

@[simp] lemma toFun_eq_coe (e : MedianEquiv M N) : e.toFun = e := rfl

@[simp] lemma coe_mk (e : M ≃ N)
    (he : ∀ x y z : M, e (median x y z) = median (e x) (e y) (e z)) : ⇑(mk e he) = e := rfl

/-- Every median algebra equivalence preserves `median`. -/
@[simp, grind =] theorem map_median (e : MedianEquiv M N) (x y z : M) :
    e (median x y z) = median (e x) (e y) (e z) := e.map_median' x y z

/-- Underlying `MedianHom` of a `MedianEquiv`. -/
@[expose] def toMedianHom (e : MedianEquiv M N) : MedianHom M N := ⟨e, e.map_median'⟩

@[simp] lemma coe_toMedianHom (e : MedianEquiv M N) : ⇑e.toMedianHom = e := rfl

/-- Bijectivity of a median algebra equivalence. -/
protected theorem bijective (e : MedianEquiv M N) : Function.Bijective e := EquivLike.bijective e

/-- Injectivity of a median algebra equivalence. -/
protected theorem injective (e : MedianEquiv M N) : Function.Injective e := EquivLike.injective e

/-- Surjectivity of a median algebra equivalence. -/
protected theorem surjective (e : MedianEquiv M N) : Function.Surjective e :=
  EquivLike.surjective e

variable (M) in
/-- Identity median algebra equivalence on `M`. -/
@[expose, refl] def refl : MedianEquiv M M :=
  { Equiv.refl M with map_median' := fun _ _ _ ↦ rfl }

/-- `MedianEquiv M M` is inhabited by `MedianEquiv.refl M`. -/
instance instInhabited : Inhabited (MedianEquiv M M) := ⟨refl M⟩

@[simp, grind =] lemma refl_apply (x : M) : refl M x = x := rfl

@[simp] lemma toMedianHom_refl : (refl M).toMedianHom = MedianHom.id M := rfl

/-- Inverse of a median algebra equivalence. -/
@[expose, symm] def symm (e : MedianEquiv M N) : MedianEquiv N M where
  toEquiv := e.toEquiv.symm
  map_median' x y z := e.injective <| by
    have hr (w : N) : e (e.toEquiv.symm w) = w := e.right_inv w
    change e (e.toEquiv.symm (median x y z)) =
      e (median (e.toEquiv.symm x) (e.toEquiv.symm y) (e.toEquiv.symm z))
    rw [e.map_median, hr, hr, hr, hr]

@[simp] lemma invFun_eq_symm (e : MedianEquiv M N) : e.invFun = e.symm := rfl

@[simp] lemma coe_symm_mk (e : M ≃ N)
    (he : ∀ x y z : M, e (median x y z) = median (e x) (e y) (e z)) :
    ⇑(mk e he).symm = e.symm := rfl

@[simp] lemma coe_toEquiv_symm (e : MedianEquiv M N) : ⇑e.toEquiv.symm = e.symm := rfl

@[simp, grind =] lemma symm_symm (e : MedianEquiv M N) : e.symm.symm = e := rfl

@[simp, grind =] lemma symm_apply_apply (e : MedianEquiv M N) (x : M) : e.symm (e x) = x :=
  e.toEquiv.symm_apply_apply x

@[simp, grind =] lemma apply_symm_apply (e : MedianEquiv M N) (y : N) : e (e.symm y) = y :=
  e.toEquiv.apply_symm_apply y

@[simp] lemma refl_symm : (refl M).symm = refl M := rfl

theorem symm_apply_eq (e : MedianEquiv M N) {y : N} {x : M} : e.symm y = x ↔ y = e x :=
  e.toEquiv.symm_apply_eq

theorem eq_symm_apply (e : MedianEquiv M N) {y : N} {x : M} : x = e.symm y ↔ e x = y :=
  e.toEquiv.eq_symm_apply

/-- Composition of median algebra equivalences in diagram order. -/
@[expose, trans] def trans (e₁ : MedianEquiv M N) (e₂ : MedianEquiv N P) : MedianEquiv M P where
  toEquiv := e₁.toEquiv.trans e₂.toEquiv
  map_median' x y z := by simp

@[simp, grind =] lemma trans_apply (e₁ : MedianEquiv M N) (e₂ : MedianEquiv N P) (x : M) :
    (e₁.trans e₂) x = e₂ (e₁ x) := rfl

@[simp] lemma toMedianHom_trans (e₁ : MedianEquiv M N) (e₂ : MedianEquiv N P) :
    (e₁.trans e₂).toMedianHom = e₂.toMedianHom.comp e₁.toMedianHom := rfl

@[simp] lemma symm_trans_apply (e₁ : MedianEquiv M N) (e₂ : MedianEquiv N P) (z : P) :
    (e₁.trans e₂).symm z = e₁.symm (e₂.symm z) := rfl

@[simp, grind =] lemma trans_refl (e : MedianEquiv M N) : e.trans (refl N) = e := ext fun _ ↦ rfl

@[simp, grind =] lemma refl_trans (e : MedianEquiv M N) : (refl M).trans e = e := ext fun _ ↦ rfl

lemma trans_assoc (e₁ : MedianEquiv M N) (e₂ : MedianEquiv N P) (e₃ : MedianEquiv P Q) :
    (e₁.trans e₂).trans e₃ = e₁.trans (e₂.trans e₃) := rfl

@[simp, grind =] lemma symm_trans_self (e : MedianEquiv M N) : e.symm.trans e = refl N := by
  ext y; simp

@[simp, grind =] lemma self_trans_symm (e : MedianEquiv M N) : e.trans e.symm = refl M := by
  ext x; simp

/-- Upgrades any bijective `MedianHom` to a `MedianEquiv`. -/
@[expose] noncomputable def ofBijective (f : MedianHom M N) (hf : Function.Bijective f) :
    MedianEquiv M N :=
  { Equiv.ofBijective f hf with map_median' := f.map_median }

@[simp, grind =] lemma ofBijective_apply (f : MedianHom M N) (hf : Function.Bijective f)
    (x : M) : ofBijective f hf x = f x := rfl

@[simp] lemma toMedianHom_ofBijective (f : MedianHom M N) (hf : Function.Bijective f) :
    (ofBijective f hf).toMedianHom = f := MedianHom.ext fun _ ↦ rfl

end MedianEquiv

end MorphismsAndEquivalences

/-! ### Canonical instances and subalgebras -/

section BoolAndZModTwo

namespace Bool

/-- Canonical two-element median algebra structure on `Bool` given by the majority gate
`(a && b) || (b && c) || (c && a)`. -/
instance instMedianAlgebra : MedianAlgebra Bool where
  median a b c := (a && b) || (b && c) || (c && a)
  median_comm_right a b c := by cases a <;> cases b <;> cases c <;> rfl
  median_comm_left a b c := by cases a <;> cases b <;> cases c <;> rfl
  median_self_left a b := by cases a <;> cases b <;> rfl
  median_distrib a b c u v := by cases a <;> cases b <;> cases c <;> cases u <;> cases v <;> rfl

lemma median_eq_or_and (a b c : Bool) :
    MedianAlgebra.median a b c = ((a && b) || (b && c) || (c && a)) := rfl

@[simp, grind =] lemma median_false_true (c : Bool) : median false true c = c := by cases c <;> rfl

@[simp, grind =] lemma median_true_false (c : Bool) : median true false c = c := by cases c <;> rfl

@[simp, grind =] lemma median_right_false_true (a : Bool) : median a false true = a := by
  cases a <;> rfl

@[simp, grind =] lemma median_right_true_false (a : Bool) : median a true false = a := by
  cases a <;> rfl

@[simp, grind =] lemma median_false_mid_true (b : Bool) : median false b true = b := by
  cases b <;> rfl

@[simp, grind =] lemma median_true_mid_false (b : Bool) : median true b false = b := by
  cases b <;> rfl

@[simp, grind =] lemma median_eq_true_iff (a b c : Bool) :
    median a b c = true ↔ (a = true ∧ b = true) ∨ (b = true ∧ c = true) ∨ (c = true ∧ a = true) :=
  by cases a <;> cases b <;> cases c <;> decide

@[simp, grind =] lemma median_eq_false_iff (a b c : Bool) :
    median a b c = false ↔
      (a = false ∧ b = false) ∨ (b = false ∧ c = false) ∨ (c = false ∧ a = false) := by
  cases a <;> cases b <;> cases c <;> decide

end Bool

namespace ZMod

/-- Canonical median algebra structure on `ZMod 2` given by the majority polynomial
`a * b + b * c + c * a`. -/
instance instMedianAlgebraTwo : MedianAlgebra (ZMod 2) where
  median a b c := a * b + b * c + c * a
  median_comm_right a b c := by ring
  median_comm_left a b c := by ring
  median_self_left := fun a b ↦ (by decide : ∀ x y : ZMod 2, x * x + x * y + y * x = x) a b
  median_distrib := fun a b c u v ↦
    (by decide : ∀ x y z s t : ZMod 2,
      (x * y + y * z + z * x) * s + s * t + t * (x * y + y * z + z * x) =
        x * (y * s + s * t + t * y) + (y * s + s * t + t * y) * (z * s + s * t + t * z) +
          (z * s + s * t + t * z) * x) a b c u v

lemma median_two_def (a b c : ZMod 2) :
    MedianAlgebra.median a b c = a * b + b * c + c * a := rfl

end ZMod

/-- Canonical median algebra isomorphism `Bool ≃ ZMod 2` sending `false ↦ 0` and `true ↦ 1`. -/
@[expose] def boolMedianEquivZMod2 : MedianEquiv Bool (ZMod 2) where
  toFun b := if b then 1 else 0
  invFun x := decide (x = 1)
  left_inv b := by cases b <;> decide
  right_inv := fun x ↦
    (by decide : ∀ y : ZMod 2, (if decide (y = 1) then (1 : ZMod 2) else 0) = y) x
  map_median' a b c := by cases a <;> cases b <;> cases c <;> decide

lemma boolMedianEquivZMod2_def :
    (boolMedianEquivZMod2 : Bool → ZMod 2) = fun b ↦ if b then 1 else 0 := rfl

@[simp, grind =] lemma boolMedianEquivZMod2_apply (b : Bool) :
    boolMedianEquivZMod2 b = if b then 1 else 0 := rfl

lemma boolMedianEquivZMod2_false : boolMedianEquivZMod2 false = 0 := rfl

lemma boolMedianEquivZMod2_true : boolMedianEquivZMod2 true = 1 := rfl

lemma boolMedianEquivZMod2_symm_apply (x : ZMod 2) :
    boolMedianEquivZMod2.symm x = decide (x = 1) := rfl

@[simp, grind =] lemma boolMedianEquivZMod2_symm_zero :
    boolMedianEquivZMod2.symm 0 = false := by decide

@[simp, grind =] lemma boolMedianEquivZMod2_symm_one :
    boolMedianEquivZMod2.symm 1 = true := by decide

end BoolAndZModTwo

section ProductAlgebras

namespace Pi

variable {ι : Type*} {M : ι → Type*} [∀ i, MedianAlgebra (M i)]

/-- Coordinatewise median algebra structure on an indexed product `∀ i, M i`. -/
instance instMedianAlgebra : MedianAlgebra (∀ i, M i) where
  median f g h i := median (f i) (g i) (h i)
  median_comm_right _ _ _ := funext fun _ ↦ MedianAlgebra.median_comm_right _ _ _
  median_comm_left _ _ _ := funext fun _ ↦ MedianAlgebra.median_comm_left _ _ _
  median_self_left _ _ := funext fun _ ↦ MedianAlgebra.median_self_left _ _
  median_distrib _ _ _ _ _ := funext fun _ ↦ MedianAlgebra.median_distrib _ _ _ _ _

@[simp, grind =] lemma median_apply (f g h : ∀ i, M i) (i : ι) :
    median f g h i = median (f i) (g i) (h i) := rfl

/-- Coordinate projection `MedianHom (∀ i, M i) (M i)`. -/
@[expose] def projMedianHom (i : ι) : MedianHom (∀ i, M i) (M i) :=
  ⟨fun f ↦ f i, fun _ _ _ ↦ rfl⟩

lemma projMedianHom_def (i : ι) : ⇑(projMedianHom (M := M) i) = Function.eval i := rfl

@[simp, grind =] lemma projMedianHom_apply (i : ι) (f : ∀ i, M i) : projMedianHom i f = f i := rfl

/-- Universal pairing homomorphism into an indexed product of median algebras. -/
@[expose] def medianHomPi {N : Type*} [MedianAlgebra N] (f : ∀ i, MedianHom N (M i)) :
    MedianHom N (∀ i, M i) :=
  ⟨fun x i ↦ f i x, fun x y z ↦ funext fun i ↦ (f i).map_median x y z⟩

lemma medianHomPi_def {N : Type*} [MedianAlgebra N] (f : ∀ i, MedianHom N (M i)) :
    ⇑(medianHomPi f) = fun x i ↦ f i x := rfl

@[simp, grind =] lemma medianHomPi_apply {N : Type*} [MedianAlgebra N]
    (f : ∀ i, MedianHom N (M i)) (x : N) (i : ι) : medianHomPi f x i = f i x := rfl

@[simp] lemma projMedianHom_comp_medianHomPi {N : Type*} [MedianAlgebra N]
    (f : ∀ i, MedianHom N (M i)) (i : ι) : (projMedianHom i).comp (medianHomPi f) = f i :=
  MedianHom.ext fun _ ↦ rfl

end Pi

namespace Prod

variable {M N : Type*} [MedianAlgebra M] [MedianAlgebra N]

/-- Coordinatewise median algebra structure on a binary product `M × N`. -/
instance instMedianAlgebra : MedianAlgebra (M × N) where
  median x y z := (median x.1 y.1 z.1, median x.2 y.2 z.2)
  median_comm_right x y z :=
    Prod.ext (MedianAlgebra.median_comm_right x.1 y.1 z.1)
      (MedianAlgebra.median_comm_right x.2 y.2 z.2)
  median_comm_left x y z :=
    Prod.ext (MedianAlgebra.median_comm_left x.1 y.1 z.1)
      (MedianAlgebra.median_comm_left x.2 y.2 z.2)
  median_self_left x y :=
    Prod.ext (MedianAlgebra.median_self_left x.1 y.1) (MedianAlgebra.median_self_left x.2 y.2)
  median_distrib x y z u v :=
    Prod.ext (MedianAlgebra.median_distrib x.1 y.1 z.1 u.1 v.1)
      (MedianAlgebra.median_distrib x.2 y.2 z.2 u.2 v.2)

@[simp, grind =] lemma median_apply (x y z : M × N) :
    median x y z = (median x.1 y.1 z.1, median x.2 y.2 z.2) := rfl

/-- First coordinate projection `MedianHom (M × N) M`. -/
@[expose] def fstMedianHom : MedianHom (M × N) M := ⟨Prod.fst, fun _ _ _ ↦ rfl⟩

lemma fstMedianHom_def : ⇑(fstMedianHom (M := M) (N := N)) = Prod.fst := rfl

@[simp, grind =] lemma fstMedianHom_apply (p : M × N) : fstMedianHom p = p.1 := rfl

/-- Second coordinate projection `MedianHom (M × N) N`. -/
@[expose] def sndMedianHom : MedianHom (M × N) N := ⟨Prod.snd, fun _ _ _ ↦ rfl⟩

lemma sndMedianHom_def : ⇑(sndMedianHom (M := M) (N := N)) = Prod.snd := rfl

@[simp, grind =] lemma sndMedianHom_apply (p : M × N) : sndMedianHom p = p.2 := rfl

end Prod

end ProductAlgebras

section DistribLatticeBridge

namespace DistribLattice

variable {α : Type*} [DistribLattice α]

/-- Every `DistribLattice` carries a canonical `MedianAlgebra` structure with
`median x y z = (x ⊓ y) ⊔ (y ⊓ z) ⊔ (z ⊓ x)`. Registered as an `@[instance_reducible] def` rather
than a global `instance` to avoid typeclass diamonds with `Bool` and `Pi`. -/
@[expose, instance_reducible]
def toMedianAlgebra : MedianAlgebra α where
  median x y z := (x ⊓ y) ⊔ (y ⊓ z) ⊔ (z ⊓ x)
  median_comm_right x y z := by
    rw [inf_comm x z, inf_comm y z, inf_comm z x, sup_comm ((x ⊓ y) ⊔ (z ⊓ y)) (x ⊓ z),
      sup_left_comm (x ⊓ z) (x ⊓ y) (z ⊓ y), inf_comm x y]
    exact sup_comm _ _
  median_comm_left x y z := by
    rw [inf_comm x y, inf_comm y z, inf_comm z x, sup_assoc (y ⊓ x),
      sup_comm (z ⊓ y) (x ⊓ z), ← sup_assoc (y ⊓ x)]
  median_self_left x y := by
    rw [inf_idem, inf_comm y x, sup_assoc x (x ⊓ y) (x ⊓ y), sup_idem, sup_inf_self]
  median_distrib x y z u v := by
    let m (a b c : α) := (a ⊓ b) ⊔ (b ⊓ c) ⊔ (c ⊓ a)
    change m (m x y z) u v = m x (m y u v) (m z u v)
    have h₁₂ (a b c : α) : a ⊓ b ≤ m a b c := le_sup_left.trans le_sup_left
    have h₂₃ (a b c : α) : b ⊓ c ≤ m a b c := le_sup_right.trans le_sup_left
    have h₃₁ (a b c : α) : c ⊓ a ≤ m a b c := le_sup_right
    have hm_swap (a b c : α) : m a b c = m a c b := by
      dsimp only [m]
      rw [inf_comm a c, inf_comm b c, inf_comm c a, sup_comm ((a ⊓ b) ⊔ (c ⊓ b)) (a ⊓ c),
        sup_left_comm (a ⊓ c) (a ⊓ b) (c ⊓ b), inf_comm a b]
      exact sup_comm _ _
    have huvR : u ⊓ v ≤ m x (m y u v) (m z u v) :=
      (le_inf (h₂₃ y u v) (h₂₃ z u v)).trans (h₂₃ x (m y u v) (m z u v))
    have huvL : u ⊓ v ≤ m (m x y z) u v := h₂₃ (m x y z) u v
    have hL_side (a b : α) : m x y z ⊓ a ≤ m x (m y a b) (m z a b) := by
      dsimp only [m]; rw [inf_sup_right, inf_sup_right]; refine sup_le (sup_le ?_ ?_) ?_
      · exact (le_inf (inf_le_left.trans inf_le_left) ((le_inf (inf_le_left.trans inf_le_right)
          inf_le_right).trans (h₁₂ y a b))).trans (h₁₂ x (m y a b) (m z a b))
      · exact (le_inf ((le_inf (inf_le_left.trans inf_le_left) inf_le_right).trans (h₁₂ y a b))
          ((le_inf (inf_le_left.trans inf_le_right) inf_le_right).trans
            (h₁₂ z a b))).trans (h₂₃ x (m y a b) (m z a b))
      · exact (le_inf ((le_inf (inf_le_left.trans inf_le_left) inf_le_right).trans (h₁₂ z a b))
          (inf_le_left.trans inf_le_right)).trans (h₃₁ x (m y a b) (m z a b))
    have hR_end (q : α) (hxq : x ⊓ q ≤ m x y z) : x ⊓ m q u v ≤ m (m x y z) u v := by
      dsimp only [m]; rw [inf_sup_left, inf_sup_left]; refine sup_le (sup_le ?_ ?_) ?_
      · exact (le_inf ((le_inf inf_le_left (inf_le_right.trans inf_le_left)).trans hxq)
          (inf_le_right.trans inf_le_right)).trans (h₁₂ (m x y z) u v)
      · exact inf_le_right.trans huvL
      · exact (le_inf (inf_le_right.trans inf_le_left) ((le_inf inf_le_left
          (inf_le_right.trans inf_le_right)).trans hxq)).trans (h₃₁ (m x y z) u v)
    apply le_antisymm
    · refine sup_le (sup_le (hL_side u v) huvR) ?_
      rw [inf_comm v, hm_swap y u v, hm_swap z u v]; exact hL_side v u
    · refine sup_le (sup_le (hR_end y (h₁₂ x y z)) ?_) ?_
      · dsimp only [m]; rw [inf_sup_right, inf_sup_right]; refine sup_le (sup_le ?_ ?_) ?_
        · rw [inf_sup_left, inf_sup_left]; refine sup_le (sup_le ?_ (inf_le_right.trans huvL)) ?_
          · exact (le_inf ((le_inf (inf_le_left.trans inf_le_left)
              (inf_le_right.trans inf_le_left)).trans (h₂₃ x y z))
              (inf_le_left.trans inf_le_right)).trans (h₁₂ (m x y z) u v)
          · exact (le_inf ((le_inf (inf_le_left.trans inf_le_left)
              (inf_le_right.trans inf_le_right)).trans (h₂₃ x y z))
              (inf_le_left.trans inf_le_right)).trans (h₁₂ (m x y z) u v)
        · exact inf_le_left.trans huvL
        · rw [inf_sup_left, inf_sup_left]; refine sup_le (sup_le ?_ (inf_le_right.trans huvL)) ?_
          · exact (le_inf ((le_inf (inf_le_left.trans inf_le_right)
              (inf_le_right.trans inf_le_left)).trans (h₂₃ x y z))
              (inf_le_right.trans inf_le_right)).trans (h₁₂ (m x y z) u v)
          · exact (le_inf (inf_le_left.trans inf_le_left) ((le_inf (inf_le_left.trans inf_le_right)
              (inf_le_right.trans inf_le_right)).trans (h₂₃ x y z))).trans (h₃₁ (m x y z) u v)
      · rw [inf_comm]; exact hR_end z (inf_comm x z ▸ h₃₁ x y z)

/-- Definitional formula for `median` in `DistribLattice.toMedianAlgebra` (untagged from
`@[simp]` so it does not fire on `Bool.instMedianAlgebra` goals). -/
@[grind =] lemma toMedianAlgebra_median (x y z : α) :
    @median α toMedianAlgebra x y z = (x ⊓ y) ⊔ (y ⊓ z) ⊔ (z ⊓ x) := rfl

end DistribLattice

/-- On `Bool`, the canonical `Bool.instMedianAlgebra` agrees pointwise with
`DistribLattice.toMedianAlgebra`. -/
lemma Bool.median_eq_distribLattice (a b c : Bool) :
    median a b c = @median Bool DistribLattice.toMedianAlgebra a b c := by
  cases a <;> cases b <;> cases c <;> rfl

end DistribLatticeBridge

section Subalgebras

/-- A subset `S : Set M` of a median algebra `M` is a **median subalgebra** if it is closed under
the ternary `median` operation. -/
class IsMedianSubalgebra {M : Type*} [MedianAlgebra M] (S : Set M) : Prop where
  /-- Closure of `S` under `median`. -/
  median_mem : ∀ ⦃x y z : M⦄, x ∈ S → y ∈ S → z ∈ S → median x y z ∈ S

section IsMedianSubalgebraAPI

variable {M N : Type*} [MedianAlgebra M] [MedianAlgebra N]

lemma isMedianSubalgebra_def (S : Set M) :
    IsMedianSubalgebra S = (∀ ⦃x y z : M⦄, x ∈ S → y ∈ S → z ∈ S → median x y z ∈ S) :=
  propext ⟨fun h ↦ h.median_mem, fun h ↦ ⟨h⟩⟩

@[grind =] lemma isMedianSubalgebra_iff (S : Set M) :
    IsMedianSubalgebra S ↔ ∀ ⦃x y z : M⦄, x ∈ S → y ∈ S → z ∈ S → median x y z ∈ S :=
  ⟨fun h ↦ h.median_mem, fun h ↦ ⟨h⟩⟩

/-- Any median subalgebra `S` inherits a canonical `MedianAlgebra` structure on the subtype `S`.
-/
instance Subtype.instMedianAlgebra (S : Set M) [IsMedianSubalgebra S] :
    MedianAlgebra S where
  median x y z := ⟨median x.1 y.1 z.1, IsMedianSubalgebra.median_mem x.2 y.2 z.2⟩
  median_comm_right x y z := Subtype.ext (MedianAlgebra.median_comm_right x.1 y.1 z.1)
  median_comm_left x y z := Subtype.ext (MedianAlgebra.median_comm_left x.1 y.1 z.1)
  median_self_left x y := Subtype.ext (MedianAlgebra.median_self_left x.1 y.1)
  median_distrib x y z u v := Subtype.ext (MedianAlgebra.median_distrib x.1 y.1 z.1 u.1 v.1)

@[simp, norm_cast] lemma Subtype.coe_median {S : Set M} [IsMedianSubalgebra S] (x y z : S) :
    ((median x y z : S) : M) = median (x : M) (y : M) (z : M) := rfl

namespace IsMedianSubalgebra
/-- Canonical subtype inclusion `MedianHom S M` of a median subalgebra `S`. -/
@[expose] def subtypeHom (S : Set M) [IsMedianSubalgebra S] : MedianHom S M :=
  ⟨Subtype.val, fun _ _ _ ↦ rfl⟩

lemma subtypeHom_def (S : Set M) [IsMedianSubalgebra S] : ⇑(subtypeHom S) = Subtype.val := rfl

@[simp, grind =] lemma subtypeHom_apply (S : Set M) [IsMedianSubalgebra S] (x : S) :
    subtypeHom S x = x := rfl

/-- The whole carrier `Set.univ` is a median subalgebra. -/
instance univ : IsMedianSubalgebra (Set.univ : Set M) := ⟨fun _ _ _ _ _ _ ↦ trivial⟩

/-- The empty set `∅` is a median subalgebra. -/
theorem empty : IsMedianSubalgebra (∅ : Set M) := ⟨fun _ _ _ hx _ _ ↦ hx.elim⟩

/-- Every singleton `{x}` is a median subalgebra. -/
theorem singleton (x : M) : IsMedianSubalgebra ({x} : Set M) where
  median_mem _ _ _ hx hy hz := by
    rw [Set.mem_singleton_iff] at hx hy hz ⊢; rw [hx, hy, hz, MedianAlgebra.median_self_left]

/-- The intersection of two median subalgebras is a median subalgebra. -/
theorem inter {S T : Set M} (hS : IsMedianSubalgebra S) (hT : IsMedianSubalgebra T) :
    IsMedianSubalgebra (S ∩ T) where
  median_mem _ _ _ hx hy hz := ⟨hS.median_mem hx.1 hy.1 hz.1, hT.median_mem hx.2 hy.2 hz.2⟩

/-- An arbitrary intersection of median subalgebras is a median subalgebra. -/
theorem sInter {𝔖 : Set (Set M)} (h𝔖 : ∀ S ∈ 𝔖, IsMedianSubalgebra S) :
    IsMedianSubalgebra (⋂₀ 𝔖) where
  median_mem _ _ _ hx hy hz S hS := (h𝔖 S hS).median_mem (hx S hS) (hy S hS) (hz S hS)

/-- An indexed intersection of median subalgebras is a median subalgebra. -/
theorem iInter {ι : Type*} {S : ι → Set M} (hS : ∀ i, IsMedianSubalgebra (S i)) :
    IsMedianSubalgebra (⋂ i, S i) where
  median_mem _ _ _ hx hy hz :=
    Set.mem_iInter.mpr fun i ↦ (hS i).median_mem (Set.mem_iInter.mp hx i)
      (Set.mem_iInter.mp hy i) (Set.mem_iInter.mp hz i)

/-- The preimage of a median subalgebra under a `MedianHom` is a median subalgebra. -/
theorem preimage {T : Set N} (hT : IsMedianSubalgebra T) (f : MedianHom M N) :
    IsMedianSubalgebra (f ⁻¹' T) where
  median_mem x y z hx hy hz := by
    rw [Set.mem_preimage, f.map_median]; exact hT.median_mem hx hy hz

/-- The image of a median subalgebra under a `MedianHom` is a median subalgebra. -/
theorem image {S : Set M} (hS : IsMedianSubalgebra S) (f : MedianHom M N) :
    IsMedianSubalgebra (f '' S) where
  median_mem := by
    rintro _ _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ ⟨z, hz, rfl⟩
    exact ⟨median x y z, hS.median_mem hx hy hz, f.map_median x y z⟩

/-- The range `Set.range f` of any `MedianHom` is a median subalgebra. -/
theorem range (f : MedianHom M N) : IsMedianSubalgebra (Set.range f) := by
  rw [← Set.image_univ]; exact univ.image f
end IsMedianSubalgebra
end IsMedianSubalgebraAPI
end Subalgebras

/-! ### Intervals, convexity, and Helly's theorem -/

section IntervalsAndConvexity

namespace MedianAlgebra
variable {M : Type*} [MedianAlgebra M]

/-- The **median interval** between `x` and `y` in a median algebra `M`, consisting of all points
`u` satisfying `median x y u = u`. -/
@[expose] def interval (x y : M) : Set M := {u : M | median x y u = u}

lemma interval_def (x y : M) : interval x y = {u : M | median x y u = u} := rfl

@[simp, grind =] lemma mem_interval_iff {x y u : M} : u ∈ interval x y ↔ median x y u = u := Iff.rfl

lemma left_mem_interval (x y : M) : x ∈ interval x y := median_self_mid x y

lemma right_mem_interval (x y : M) : y ∈ interval x y := median_self_right x y

lemma interval_comm (x y : M) : interval x y = interval y x := by
  ext u; simp only [mem_interval_iff, median_comm_left x y u]

lemma interval_self (x : M) : interval x x = {x} := by
  ext u; simp only [mem_interval_iff, median_self_left, Set.mem_singleton_iff, eq_comm]

lemma median_mem_interval (x y z : M) : median x y z ∈ interval x y := median_absorb_right x y z
end MedianAlgebra

namespace MedianHom
/-- Every median algebra homomorphism maps `interval x y` into `interval (f x) (f y)`. -/
theorem mapsTo_interval {M N : Type*} [MedianAlgebra M] [MedianAlgebra N]
    (f : MedianHom M N) (x y : M) :
    Set.MapsTo f (MedianAlgebra.interval x y) (MedianAlgebra.interval (f x) (f y)) := by
  intro u hu; rw [MedianAlgebra.mem_interval_iff] at hu ⊢; rw [← f.map_median, hu]

/-- The image of `interval x y` under a `MedianHom` is contained in `interval (f x) (f y)`. -/
theorem image_interval_subset {M N : Type*} [MedianAlgebra M] [MedianAlgebra N]
    (f : MedianHom M N) (x y : M) :
    f '' MedianAlgebra.interval x y ⊆ MedianAlgebra.interval (f x) (f y) :=
  (f.mapsTo_interval x y).image_subset
end MedianHom

namespace MedianAlgebra
variable {M : Type*} [MedianAlgebra M]

/-- If `y ∈ interval x z`, then `interval x y ⊆ interval x z`. -/
theorem interval_subset_of_mem {x y z : M} (hy : y ∈ interval x z) :
    interval x y ⊆ interval x z := by
  intro u hu
  rw [mem_interval_iff] at hy hu ⊢
  calc median x z u
      = median x z (median x y u) := by rw [hu]
    _ = median (median x z x) (median x z y) u := median_distrib_right x z x y u
    _ = median x y u := by rw [median_self_mid, hy]
    _ = u := hu

/-- Characterization of interval membership via interval intersection:
`y ∈ interval x z ↔ interval x y ∩ interval y z = {y}`. -/
theorem mem_interval_iff_inter_eq {x y z : M} :
    y ∈ interval x z ↔ interval x y ∩ interval y z = {y} := by
  constructor
  · intro hy
    ext u
    simp only [Set.mem_inter_iff, mem_interval_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨hxy, hyz⟩ ↦ ?_, ?_⟩
    · calc u = median x y u := hxy.symm
        _ = median x y (median y z u) := by rw [hyz]
        _ = median (median x y y) (median x y z) u := median_distrib_right x y y z u
        _ = median y (median x z y) u := by rw [median_self_right, median_comm_right x y z]
        _ = median y y u := by rw [hy]
        _ = y := median_self_left y u
    · rintro rfl
      exact ⟨median_self_right x u, median_self_mid u z⟩
  · intro hinter
    have hm : median x z y ∈ interval x y ∩ interval y z := by
      refine ⟨?_, ?_⟩
      · rw [mem_interval_iff, median_comm_right x z y]; exact median_mem_interval x y z
      · rw [mem_interval_iff, median_comm_outer x z y]; exact median_mem_interval y z x
    rw [hinter, Set.mem_singleton_iff] at hm
    exact hm

/-- The triple intersection `interval x y ∩ interval y z ∩ interval z x` is the singleton
`{median x y z}`. -/
theorem interval_inter_interval_inter_interval (x y z : M) :
    interval x y ∩ interval y z ∩ interval z x = {median x y z} := by
  ext u
  refine ⟨fun ⟨⟨hxy, hyz⟩, hzx⟩ ↦ ?_, fun hu ↦ ?_⟩
  · rw [Set.mem_singleton_iff]
    rw [mem_interval_iff] at hxy hyz hzx
    have haxis (a b c : M) (hab : median a b u = u) (hac : median a c u = u) :
        median u (median a b c) a = u := by
      calc median u (median a b c) a
          = median a u (median a b c) := (median_rotate a u (median a b c)).symm
        _ = median (median a u a) (median a u b) (median a u c) := median_distrib_three a u a b c
        _ = median a u u := by
          rw [median_self_mid, median_comm_right a u b, hab, median_comm_right a u c, hac]
        _ = u := median_self_right a u
    have hx := haxis x y z hxy (by rw [median_comm_left]; exact hzx)
    have hy : median u (median x y z) y = u := by
      rw [median_comm_left x y z]
      exact haxis y x z (by rw [median_comm_left]; exact hxy) hyz
    have hz : median u (median x y z) z = u := by
      rw [median_rotate x y z, median_rotate y z x]
      exact haxis z x y hzx (by rw [median_comm_left]; exact hyz)
    calc u = median u u u := (median_self_left u u).symm
      _ = median (median u (median x y z) x) (median u (median x y z) y)
            (median u (median x y z) z) := by rw [hx, hy, hz]
      _ = median u (median x y z) (median x y z) :=
        (median_distrib_three u (median x y z) x y z).symm
      _ = median x y z := median_self_right u (median x y z)
  · rw [Set.mem_singleton_iff] at hu; subst hu
    refine ⟨⟨median_mem_interval x y z, ?_⟩, ?_⟩
    · rw [mem_interval_iff, median_rotate x y z]; exact median_mem_interval y z x
    · rw [mem_interval_iff, median_rotate x y z, median_rotate y z x]
      exact median_mem_interval z x y

/-- A subset `C : Set M` of a median algebra `M` is **convex** if it contains `interval x y`
whenever `x, y ∈ C`. -/
@[expose] def IsConvex (C : Set M) : Prop := ∀ ⦃x⦄, x ∈ C → ∀ ⦃y⦄, y ∈ C → interval x y ⊆ C

lemma isConvex_def (C : Set M) :
    IsConvex C = (∀ ⦃x⦄, x ∈ C → ∀ ⦃y⦄, y ∈ C → interval x y ⊆ C) := rfl

@[grind =] lemma isConvex_iff {C : Set M} :
    IsConvex C ↔ ∀ ⦃x⦄, x ∈ C → ∀ ⦃y⦄, y ∈ C → interval x y ⊆ C := Iff.rfl

/-- The empty set is convex. -/
theorem isConvex_empty : IsConvex (∅ : Set M) := fun _ hx ↦ hx.elim

/-- Every singleton `{x}` is convex. -/
theorem isConvex_singleton (x : M) : IsConvex ({x} : Set M) := by
  intro a ha b hb; rw [Set.mem_singleton_iff] at ha hb; subst ha hb; rw [interval_self]

/-- The universal set `Set.univ` is convex. -/
theorem isConvex_univ : IsConvex (Set.univ : Set M) := fun _ _ _ _ _ _ ↦ trivial

/-- The intersection of two convex sets is convex. -/
theorem IsConvex.inter {C D : Set M} (hC : IsConvex C) (hD : IsConvex D) : IsConvex (C ∩ D) :=
  fun _ hx _ hy _ hu ↦ ⟨hC hx.1 hy.1 hu, hD hx.2 hy.2 hu⟩

/-- An arbitrary intersection of convex sets is convex. -/
theorem IsConvex.sInter {ℭ : Set (Set M)} (hℭ : ∀ C ∈ ℭ, IsConvex C) : IsConvex (⋂₀ ℭ) :=
  fun _ hx _ hy _ hu C hC ↦ hℭ C hC (hx C hC) (hy C hC) hu

/-- An indexed intersection of convex sets is convex. -/
theorem IsConvex.iInter {ι : Type*} {C : ι → Set M} (hC : ∀ i, IsConvex (C i)) :
    IsConvex (⋂ i, C i) :=
  fun _ hx _ hy _ hu ↦
    Set.mem_iInter.mpr fun i ↦ hC i (Set.mem_iInter.mp hx i) (Set.mem_iInter.mp hy i) hu

/-- The preimage of a convex set under a `MedianHom` is convex. -/
theorem IsConvex.preimage {N : Type*} [MedianAlgebra N] {D : Set N}
    (hD : IsConvex D) (f : MedianHom M N) : IsConvex (f ⁻¹' D) :=
  fun _ hx _ hy _ hu ↦ hD hx hy (f.mapsTo_interval _ _ hu)

/-- The image of a convex set under a surjective `MedianHom` is convex. -/
theorem IsConvex.image_of_surjective {N : Type*} [MedianAlgebra N] {C : Set M}
    (hC : IsConvex C) {f : MedianHom M N} (hf : Function.Surjective f) : IsConvex (f '' C) := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ v hv
  obtain ⟨z, rfl⟩ := hf v; rw [mem_interval_iff] at hv
  refine ⟨median x y z, hC hx hy (median_mem_interval x y z), ?_⟩
  rw [f.map_median, hv]
end MedianAlgebra

namespace MedianEquiv
/-- Every median algebra equivalence preserves convexity of sets under direct image. -/
theorem image_isConvex {M N : Type*} [MedianAlgebra M] [MedianAlgebra N]
    (e : MedianEquiv M N) {C : Set M} (hC : MedianAlgebra.IsConvex C) :
    MedianAlgebra.IsConvex (e '' C) :=
  hC.image_of_surjective (f := e.toMedianHom) e.surjective
end MedianEquiv

namespace MedianAlgebra
variable {M : Type*} [MedianAlgebra M]

/-- Every median interval `interval x y` is convex. -/
theorem isConvex_interval (x y : M) : IsConvex (interval x y) := by
  intro a ha b hb u hu
  rw [mem_interval_iff] at ha hb hu ⊢
  calc median x y u
      = median x y (median a b u) := by rw [hu]
    _ = median (median x y a) (median x y b) u := median_distrib_right x y a b u
    _ = median a b u := by rw [ha, hb]
    _ = u := hu

/-- Every convex subset of a median algebra is a median subalgebra. -/
theorem IsConvex.isMedianSubalgebra {C : Set M} (hC : IsConvex C) : IsMedianSubalgebra C where
  median_mem _ _ _ hx hy _ := hC hx hy (median_mem_interval _ _ _)

/-- Three-set Helly lemma in a median algebra: if three convex sets intersect pairwise, then
their triple intersection is nonempty (witnessed by the median of three pairwise intersection
points). -/
theorem inter_three_nonempty_of_pairwise_nonempty_inter {C₁ C₂ C₃ : Set M}
    (h₁ : IsConvex C₁) (h₂ : IsConvex C₂) (h₃ : IsConvex C₃)
    (h₁₂ : (C₁ ∩ C₂).Nonempty) (h₂₃ : (C₂ ∩ C₃).Nonempty) (h₃₁ : (C₃ ∩ C₁).Nonempty) :
    (C₁ ∩ C₂ ∩ C₃).Nonempty := by
  obtain ⟨x₁, hx₁₂, hx₁₃⟩ := h₂₃
  obtain ⟨x₂, hx₂₃, hx₂₁⟩ := h₃₁
  obtain ⟨x₃, hx₃₁, hx₃₂⟩ := h₁₂
  refine ⟨median x₁ x₂ x₃, ⟨⟨?_, ?_⟩, ?_⟩⟩
  · rw [median_rotate]; exact h₁ hx₂₁ hx₃₁ (median_mem_interval x₂ x₃ x₁)
  · rw [median_comm_right]; exact h₂ hx₁₂ hx₃₂ (median_mem_interval x₁ x₃ x₂)
  · exact h₃ hx₁₃ hx₂₃ (median_mem_interval x₁ x₂ x₃)

/-- **Helly's theorem** (Finset version) for median algebras: every nonempty finite family of
convex sets indexed by `s : Finset ι` such that `C i ∩ C j` is nonempty for all `i, j ∈ s`
(including `i = j`, ensuring each `C i` is nonempty in the singleton case) has nonempty total
intersection `⋂ i ∈ s, C i`. -/
theorem sInter_finset_nonempty_of_pairwise_nonempty_inter {ι : Type*} {s : Finset ι}
    (hs : s.Nonempty) {C : ι → Set M} (hconv : ∀ i ∈ s, IsConvex (C i))
    (hpw : ∀ i ∈ s, ∀ j ∈ s, (C i ∩ C j).Nonempty) :
    (⋂ i ∈ s, C i).Nonempty := by
  classical
  generalize hn : s.card = n
  induction n generalizing s C with
  | zero => exact absurd (Finset.card_eq_zero.mp hn) (Finset.Nonempty.ne_empty hs)
  | succ k ih =>
    rcases eq_or_ne k 0 with rfl | hk0
    · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hn
      obtain ⟨x, hx⟩ := hpw a (Finset.mem_singleton_self a) a (Finset.mem_singleton_self a)
      exact ⟨x, Set.mem_biInter fun i hi ↦ (Finset.mem_singleton.mp hi) ▸ hx.1⟩
    · obtain ⟨b, hb⟩ := hs
      have hsb_card : (s.erase b).card = k := by
        rw [Finset.card_erase_of_mem hb, hn, Nat.add_sub_cancel]
      have hsb_ne : (s.erase b).Nonempty :=
        Finset.card_pos.mp (hsb_card ▸ Nat.pos_of_ne_zero hk0)
      obtain ⟨a, ha_erase⟩ := hsb_ne
      have ha : a ∈ s := Finset.mem_of_mem_erase ha_erase
      let C' : ι → Set M := fun i ↦ if i = a then C a ∩ C b else C i
      have hconv' : ∀ i ∈ s.erase b, IsConvex (C' i) := fun i hi ↦ by
        by_cases hia : i = a
        · simp only [C', hia, ↓reduceIte]; exact (hconv a ha).inter (hconv b hb)
        · simp only [C', hia, ↓reduceIte]; exact hconv i (Finset.mem_of_mem_erase hi)
      have hpw' : ∀ i ∈ s.erase b, ∀ j ∈ s.erase b, (C' i ∩ C' j).Nonempty := fun i hi j hj ↦ by
        have hi_s : i ∈ s := Finset.mem_of_mem_erase hi
        have hj_s : j ∈ s := Finset.mem_of_mem_erase hj
        by_cases hia : i = a <;> by_cases hja : j = a
        · simp only [C', hia, hja, ↓reduceIte, Set.inter_self]; exact hpw a ha b hb
        · simp only [C', hia, hja, ↓reduceIte]
          exact inter_three_nonempty_of_pairwise_nonempty_inter (hconv a ha) (hconv b hb)
            (hconv j hj_s) (hpw a ha b hb) (hpw b hb j hj_s) (hpw j hj_s a ha)
        · simp only [C', hia, hja, ↓reduceIte]
          obtain ⟨x, ⟨hx₁, hx₂⟩, hx₃⟩ := inter_three_nonempty_of_pairwise_nonempty_inter
            (hconv a ha) (hconv b hb) (hconv i hi_s)
            (hpw a ha b hb) (hpw b hb i hi_s) (hpw i hi_s a ha)
          exact ⟨x, hx₃, hx₁, hx₂⟩
        · simp only [C', hia, hja, ↓reduceIte]; exact hpw i hi_s j hj_s
      obtain ⟨x, hx⟩ := ih (s := s.erase b) (C := C') ⟨a, ha_erase⟩ hconv' hpw' hsb_card
      have hx_ab : x ∈ C a ∩ C b := by
        simpa only [C', ↓reduceIte] using Set.mem_iInter₂.mp hx a ha_erase
      refine ⟨x, Set.mem_biInter fun i hi ↦ ?_⟩
      by_cases hib : i = b
      · exact hib ▸ hx_ab.2
      · by_cases hia : i = a
        · exact hia ▸ hx_ab.1
        · simpa only [C', hia, ↓reduceIte] using
            Set.mem_iInter₂.mp hx i (Finset.mem_erase.mpr ⟨hib, hi⟩)

/-- **Helly's theorem** (Finset version with strict pairwise condition `i ≠ j`): when `2 ≤ s.card`,
the strict condition `i ≠ j → (C i ∩ C j).Nonempty` guarantees nonemptiness of each `C i` and
hence of `⋂ i ∈ s, C i`. -/
theorem sInter_finset_nonempty_of_two_le_card {ι : Type*} {s : Finset ι} (hcard : 2 ≤ s.card)
    {C : ι → Set M} (hconv : ∀ i ∈ s, IsConvex (C i))
    (hpw : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → (C i ∩ C j).Nonempty) :
    (⋂ i ∈ s, C i).Nonempty := by
  refine sInter_finset_nonempty_of_pairwise_nonempty_inter
    (Finset.card_pos.mp (by omega)) hconv fun i hi j hj ↦ ?_
  by_cases hij : i = j
  · subst hij
    classical
    obtain ⟨k, hk⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hi]; omega :
      0 < (s.erase i).card)
    obtain ⟨x, hx, _⟩ := hpw i hi k (Finset.mem_of_mem_erase hk) (Finset.ne_of_mem_erase hk).symm
    exact ⟨x, hx, hx⟩
  · exact hpw i hi j hj hij

/-- **Helly's theorem** for finite nonempty indexed families of pairwise intersecting convex sets
in a median algebra. -/
theorem iInter_nonempty_of_pairwise_nonempty_inter {ι : Type*} [Finite ι] [Nonempty ι]
    {C : ι → Set M} (hconv : ∀ i, IsConvex (C i)) (hpw : ∀ i j, (C i ∩ C j).Nonempty) :
    (⋂ i, C i).Nonempty := by
  classical
  cases nonempty_fintype ι
  obtain ⟨x, hx⟩ := sInter_finset_nonempty_of_pairwise_nonempty_inter Finset.univ_nonempty
    (fun i _ ↦ hconv i) (fun i _ j _ ↦ hpw i j)
  exact ⟨x, Set.mem_iInter.mpr fun i ↦ Set.mem_iInter₂.mp hx i (Finset.mem_univ i)⟩

end MedianAlgebra

namespace DistribLattice

/-- In the median algebra induced by a `DistribLattice`, `MedianAlgebra.interval x y` coincides
with the order interval `Set.Icc (x ⊓ y) (x ⊔ y)`. -/
theorem interval_eq_Icc {α : Type*} [DistribLattice α] (x y : α) :
    @MedianAlgebra.interval α toMedianAlgebra x y = Set.Icc (x ⊓ y) (x ⊔ y) := by
  ext u
  rw [@MedianAlgebra.mem_interval_iff α toMedianAlgebra, toMedianAlgebra_median, Set.mem_Icc]
  constructor
  · intro h; rw [← h]
    exact ⟨le_sup_left.trans le_sup_left, sup_le (sup_le (inf_le_left.trans le_sup_left)
      (inf_le_left.trans le_sup_right)) (inf_le_right.trans le_sup_left)⟩
  · rintro ⟨hinf, hsup⟩
    rw [sup_assoc, inf_comm y u, ← inf_sup_left, sup_comm y x, inf_eq_left.mpr hsup,
      sup_eq_right.mpr hinf]

end DistribLattice

/-! ### Nontrivial positive and negative witnesses -/

section Witnesses

private lemma isConvex_eval_false_finTwo (k : Fin 2) :
    MedianAlgebra.IsConvex {f : Fin 2 → Bool | f k = false} := by
  intro f hf g hg u hu
  rw [MedianAlgebra.mem_interval_iff] at hu
  have hk : median (f k) (g k) (u k) = u k := congrFun hu k
  rw [Set.mem_ofPred_eq] at hf hg ⊢
  rw [hf, hg, MedianAlgebra.median_self_left] at hk
  exact hk.symm

/-- Positive nontrivial witness: `{f : Fin 2 → Bool | f 0 = false}` is a convex proper subset of
the nontrivial median algebra `Fin 2 → Bool`. -/
theorem isConvex_subcube_finTwoBool : MedianAlgebra.IsConvex {f : Fin 2 → Bool | f 0 = false} :=
  isConvex_eval_false_finTwo 0

/-- Positive nontrivial witness: the diagonal `{f : Fin 2 → Bool | f 0 = f 1}` is a median
subalgebra of `Fin 2 → Bool`. -/
theorem isMedianSubalgebra_diag_finTwoBool :
    IsMedianSubalgebra {f : Fin 2 → Bool | f 0 = f 1} := by
  refine ⟨fun f g h hf hg hh ↦ ?_⟩
  rw [Set.mem_ofPred_eq] at hf hg hh ⊢; simp only [Pi.median_apply, hf, hg, hh]

/-- Positive nontrivial witness of Helly's theorem on `Fin 2 → Bool`: three pairwise intersecting
proper convex subcubes have nonempty common intersection. -/
theorem helly_witness_finTwoBool :
    (⋂ i : Fin 3,
      ({f : Fin 2 → Bool | f (Fin.ofNat 2 i.val) = false} : Set (Fin 2 → Bool))).Nonempty :=
  MedianAlgebra.iInter_nonempty_of_pairwise_nonempty_inter
    (fun i ↦ isConvex_eval_false_finTwo (Fin.ofNat 2 i.val))
    (fun _ _ ↦ ⟨fun _ ↦ false, rfl, rfl⟩)

private lemma step_finTwo_mem_interval :
    (fun i : Fin 2 ↦ decide (i = 0)) ∈
      MedianAlgebra.interval (fun _ : Fin 2 ↦ false) (fun _ : Fin 2 ↦ true) := by
  rw [MedianAlgebra.mem_interval_iff]; ext i
  match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl

/-- Negative witness: `{fun _ : Fin 2 ↦ false, fun _ : Fin 2 ↦ true}` is not convex in
`Fin 2 → Bool`. -/
theorem not_isConvex_pair_finTwoBool :
    ¬ MedianAlgebra.IsConvex
      ({fun _ : Fin 2 ↦ false, fun _ : Fin 2 ↦ true} : Set (Fin 2 → Bool)) := by
  intro hconv
  have hin := hconv (Set.mem_insert (fun _ : Fin 2 ↦ false) {fun _ : Fin 2 ↦ true})
    (Set.mem_insert_of_mem (fun _ : Fin 2 ↦ false) (Set.mem_singleton (fun _ : Fin 2 ↦ true)))
    step_finTwo_mem_interval
  rcases hin with h0 | h1
  · exact absurd (congrFun h0 0) (by decide)
  · exact absurd (congrFun h1 1) (by decide)

/-- Negative separation witness: `{f : Fin 2 → Bool | f 0 = f 1}` is a median subalgebra of
`Fin 2 → Bool` that is not convex. -/
theorem not_isConvex_diag_finTwoBool : ¬ MedianAlgebra.IsConvex {f : Fin 2 → Bool | f 0 = f 1} := by
  intro hconv
  have hin := hconv (show (fun _ : Fin 2 ↦ false) ∈ {f : Fin 2 → Bool | f 0 = f 1} from rfl)
    (show (fun _ : Fin 2 ↦ true) ∈ {f : Fin 2 → Bool | f 0 = f 1} from rfl)
    step_finTwo_mem_interval
  exact absurd hin (by decide)

/-- Negative operation witness: ternary XOR `fun a b c ↦ xor (xor a b) c` on `Bool` fails
`median_self_left`. -/
theorem not_exists_medianAlgebra_xor_bool :
    ¬ ∃ I : MedianAlgebra Bool, I.median = fun a b c ↦ Bool.xor (Bool.xor a b) c := by
  rintro ⟨I, hI⟩
  have hself := @MedianAlgebra.median_self_left Bool I true false
  rw [hI] at hself; exact absurd hself (by decide)

/-- Negative boundary witness for the Finset Helly statement when `i = j` is omitted. -/
theorem not_sInter_finset_nonempty_of_singleton_empty :
    ∃ (s : Finset Unit) (C : Unit → Set Bool),
      s.Nonempty ∧ (∀ i ∈ s, MedianAlgebra.IsConvex (C i)) ∧
      (∀ i ∈ s, ∀ j ∈ s, i ≠ j → (C i ∩ C j).Nonempty) ∧ ¬ (⋂ i ∈ s, C i).Nonempty := by
  refine ⟨{()}, fun _ ↦ ∅, ⟨(), Finset.mem_singleton_self ()⟩,
    fun _ _ ↦ MedianAlgebra.isConvex_empty, fun i hi j hj hij ↦ ?_, ?_⟩
  · exact absurd ((Finset.mem_singleton.mp hi).trans (Finset.mem_singleton.mp hj).symm) hij
  · rintro ⟨x, hx⟩
    exact Set.notMem_empty x (Set.mem_iInter₂.mp hx () (Finset.mem_singleton_self ()))
end Witnesses
end IntervalsAndConvexity
end PaperLib
end
