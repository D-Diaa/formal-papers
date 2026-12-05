module

public import Mathlib.Algebra.Group.Hom.End
public import Mathlib.Algebra.Ring.Equiv
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Data.ZMod.Defs
public import Mathlib.GroupTheory.QuotientGroup.Defs

import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Data.Int.Interval
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Quasi-Homomorphisms and Quasi-Endomorphisms of Abelian Groups

This module develops the foundational theory of almost-homomorphisms, almost-zero maps,
quasi-homomorphisms, and quasi-endomorphism rings of additive commutative groups:

1. **Almost-homomorphisms (`PaperLib.AlmostHom`)**:
   Maps `f : A → B` between additive commutative groups whose coboundary defect set
   `f.defectSet := Set.range fun p : A × A ↦ f (p.1 + p.2) - f p.1 - f p.2` is finite, equipped
   with `FunLike`, `@[ext]`, pointwise `AddCommGroup` operations, identity `PaperLib.AlmostHom.id`,
   composition `PaperLib.AlmostHom.comp`, `PaperLib.AddMonoidHom.toAlmostHom`, and
   `PaperLib.AlmostHom.finite_image_sub_comp`.
2. **Almost-zero maps (`PaperLib.AlmostZero`) and quasi-homomorphisms (`PaperLib.QuasiHom`)**:
   The additive subgroup `PaperLib.AlmostZero A B ≤ PaperLib.AlmostHom A B` of finite-image
   almost-homomorphisms, closed under left and right composition
   (`PaperLib.AlmostZero.comp_left`, `PaperLib.AlmostZero.comp_right`), and the quotient
   `PaperLib.QuasiHom A B := PaperLib.AlmostHom A B ⧸ PaperLib.AlmostZero A B` with bilinear
   composition `PaperLib.QuasiHom.comp`, identity `PaperLib.QuasiHom.id`,
   `PaperLib.AddMonoidHom.toQuasiHom`, and triviality when either domain or codomain is finite.
3. **Quasi-endomorphism rings (`PaperLib.QuasiEnd`)**:
   The ring `PaperLib.QuasiEnd A := PaperLib.QuasiHom A A` with multiplication
   `PaperLib.QuasiHom.comp` and unit `PaperLib.QuasiHom.id A`, `PaperLib.AddMonoid.End.toQuasiEnd`,
   `PaperLib.AddEquiv.quasiEndRingEquiv`, and `PaperLib.QuasiEnd.subsingleton_iff_finite`.
4. **Integers and non-vacuity witnesses**:
   Bounded-defect and bounded-image equivalences on `ℤ`, together with
   `PaperLib.QuasiEnd.nontrivial_int`, `PaperLib.QuasiEnd.subsingleton_zmod_two`, and
   `PaperLib.AlmostHom.not_exists_sq_int`.

## Main definitions

- `PaperLib.AlmostHom`, `PaperLib.AlmostHom.defectSet`, `PaperLib.AlmostHom.id`,
  `PaperLib.AlmostHom.comp`, `PaperLib.AddMonoidHom.toAlmostHom`,
  `PaperLib.AlmostHom.ofNearEndomorphism`
- `PaperLib.AlmostZero`, `PaperLib.QuasiHom`, `PaperLib.QuasiHom.mk`, `PaperLib.QuasiHom.id`,
  `PaperLib.QuasiHom.comp`, `PaperLib.AddMonoidHom.toQuasiHom`
- `PaperLib.QuasiEnd`, `PaperLib.AddMonoid.End.toQuasiEnd`, `PaperLib.AddEquiv.quasiEndRingEquiv`

## Main results

- `PaperLib.AlmostHom.neg_map_zero_mem_defectSet`, `PaperLib.AlmostHom.map_succ_nsmul_sub_mem`,
  `PaperLib.AlmostHom.defectSet_comp_subset`, `PaperLib.AlmostHom.finite_image_sub_comp`
- `PaperLib.AlmostZero.mem_iff`, `PaperLib.AlmostZero.comp_left`,
  `PaperLib.AlmostZero.comp_right`, `PaperLib.QuasiHom.subsingleton_of_finite_dom`,
  `PaperLib.QuasiHom.subsingleton_of_finite_cod`
- `PaperLib.QuasiEnd.zsmul_id_mul`, `PaperLib.QuasiEnd.mul_zsmul_id`,
  `PaperLib.QuasiEnd.subsingleton_of_finite`, `PaperLib.QuasiEnd.finite_of_subsingleton`,
  `PaperLib.QuasiEnd.subsingleton_iff_finite`
- `PaperLib.AlmostHom.isNearEndomorphism_iff`, `PaperLib.AlmostHom.isNearEndomorphism_le_iff`,
  `PaperLib.AlmostZero.int_iff_bounded`, `PaperLib.AlmostZero.int_iff_bounded_le`,
  `PaperLib.AlmostZero.mem_int_iff_bounded`, `PaperLib.AlmostZero.mem_int_iff_bounded_le`,
  `PaperLib.QuasiEnd.nontrivial_int`, `PaperLib.QuasiEnd.subsingleton_zmod_two`,
  `PaperLib.AlmostHom.not_exists_sq_int`

-:
  - `\label{def:gt-quasihom-basic-def}`: `PaperLib.AlmostHom`, `PaperLib.AlmostHom.defectSet`,
    `PaperLib.AlmostHom.instAddCommGroup`, `PaperLib.AlmostHom.id`, `PaperLib.AlmostHom.comp`,
    `PaperLib.AddMonoidHom.toAlmostHom`, `PaperLib.AlmostZero`, `PaperLib.AlmostZero.mem_iff`,
    `PaperLib.AlmostZero.comp_left`, `PaperLib.AlmostZero.comp_right`, `PaperLib.QuasiHom`,
    `PaperLib.QuasiHom.quotient_def`, `PaperLib.QuasiHom.mk`, `PaperLib.QuasiHom.id`,
    `PaperLib.QuasiHom.comp`, `PaperLib.AddMonoidHom.toQuasiHom`
  - `\label{prop:gt-quasihom-basic-ring-and-finite}`:
    `PaperLib.AlmostHom.neg_map_zero_mem_defectSet`, `PaperLib.AlmostHom.map_succ_nsmul_sub_mem`,
    `PaperLib.AlmostHom.defectSet_comp_subset`, `PaperLib.QuasiEnd`, `PaperLib.QuasiEnd.instRing`,
    `PaperLib.QuasiEnd.zsmul_id_mul`, `PaperLib.QuasiEnd.mul_zsmul_id`,
    `PaperLib.AddMonoid.End.toQuasiEnd`, `PaperLib.AddEquiv.quasiEndRingEquiv`,
    `PaperLib.QuasiHom.subsingleton_of_finite_dom`, `PaperLib.QuasiHom.subsingleton_of_finite_cod`,
    `PaperLib.QuasiEnd.subsingleton_of_finite`, `PaperLib.QuasiEnd.finite_of_subsingleton`,
    `PaperLib.QuasiEnd.subsingleton_iff_finite`, `PaperLib.QuasiEnd.nontrivial_int`,
    `PaperLib.QuasiEnd.subsingleton_zmod_two`
  - `\label{prop:gt-quasihom-basic-int-bound}`: `PaperLib.AlmostHom.isNearEndomorphism_iff`,
    `PaperLib.AlmostHom.isNearEndomorphism_le_iff`, `PaperLib.AlmostZero.int_iff_bounded`,
    `PaperLib.AlmostZero.int_iff_bounded_le`, `PaperLib.AlmostHom.exists_abs_defect_lt`,
    `PaperLib.AlmostHom.exists_abs_defect_le`
  - `\label{ex:gt-quasihom-basic-nonexample}`: `PaperLib.AlmostHom.not_exists_sq_int`,
    `PaperLib.QuasiEnd.nontrivial_int`, `PaperLib.QuasiEnd.subsingleton_zmod_two`

## References

- L. Fuchs, *Infinite Abelian Groups*, Academic Press, New York, 1970.
- D. M. Arnold, *Finite Rank Torsion Free Abelian Groups and Rings*, Springer-Verlag, Berlin,
  1982, `doi:10.1007/bfb0094245`.
- S. Lang, *Algebra*, 3rd ed., Springer-Verlag, New York, 2002,
  `doi:10.1007/978-1-4613-0041-0`.
-/

public section

namespace PaperLib

open Function

/-- An almost-homomorphism `f : A → B` between additive commutative groups is a map whose
coboundary defect set `{f (a + b) - f a - f b | a, b : A}` is finite. -/
structure AlmostHom (A B : Type*) [AddCommGroup A] [AddCommGroup B] where
  /-- The underlying map `A → B`. -/
  toFun : A → B
  /-- Finiteness of the coboundary defect set `{f (a + b) - f a - f b | a, b : A}`. -/
  finite_defect' : (Set.range fun p : A × A ↦ toFun (p.1 + p.2) - toFun p.1 - toFun p.2).Finite

namespace AlmostHom

section Basic

variable {A B C D : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [AddCommGroup D]

@[macro_inline]
instance instFunLike : FunLike (AlmostHom A B) A B where
  coe := AlmostHom.toFun
  coe_injective f g h := by cases f; cases g; congr

/-- Extensionality for almost-homomorphisms. -/
@[ext]
theorem ext ⦃f g : AlmostHom A B⦄ (h : ∀ x : A, f x = g x) : f = g := DFunLike.ext f g h

@[simp] theorem toFun_eq_coe (f : AlmostHom A B) : f.toFun = f := rfl

@[simp] theorem coe_mk (f : A → B) (hf) : ⇑(mk f hf : AlmostHom A B) = f := rfl

@[simp] theorem mk_coe (f : AlmostHom A B) (hf) : mk f hf = f := ext fun _ ↦ rfl

/-- Injectivity of the coercion from `AlmostHom A B` to `A → B`. -/
theorem coe_injective : Function.Injective (DFunLike.coe : AlmostHom A B → A → B) :=
  DFunLike.coe_injective

/-- The coboundary defect set `{f (a + b) - f a - f b | a, b : A}` of `f : AlmostHom A B`. -/
@[expose]
def defectSet (f : AlmostHom A B) : Set B :=
  Set.range fun p : A × A ↦ f (p.1 + p.2) - f p.1 - f p.2

/-- Definitional unfolding of `AlmostHom.defectSet`. -/
theorem defectSet_def (f : AlmostHom A B) :
    f.defectSet = Set.range fun p : A × A ↦ f (p.1 + p.2) - f p.1 - f p.2 := rfl

@[grind =]
theorem mem_defectSet_iff {f : AlmostHom A B} {b : B} :
    b ∈ f.defectSet ↔ ∃ x y : A, f (x + y) - f x - f y = b := by simp [defectSet_def]

/-- Every coboundary defect `f (x + y) - f x - f y` lies in `f.defectSet`. -/
theorem sub_sub_mem_defectSet (f : AlmostHom A B) (x y : A) :
    f (x + y) - f x - f y ∈ f.defectSet := ⟨(x, y), rfl⟩

/-- `-f 0` belongs to `f.defectSet` (since `f (0 + 0) - f 0 - f 0 = -f 0`). -/
theorem neg_map_zero_mem_defectSet (f : AlmostHom A B) : -f 0 ∈ f.defectSet := by
  simpa using f.sub_sub_mem_defectSet 0 0

/-- For every `n : ℕ` and `x : A`, `f ((n + 1) • x) - (n + 1) • f x` is a sum of `n` elements
from `f.defectSet`. -/
theorem map_succ_nsmul_sub_mem (f : AlmostHom A B) (n : ℕ) (x : A) :
    ∃ ds : List B, ds.length = n ∧ (∀ d ∈ ds, d ∈ f.defectSet) ∧
      f ((n + 1) • x) - (n + 1) • f x = ds.sum := by
  induction n with
  | zero => exact ⟨[], rfl, (fun _ h ↦ False.elim (by cases h)),
      by simp only [zero_add, one_nsmul, sub_self, List.sum_nil]⟩
  | succ k ih =>
    obtain ⟨ds, hlen, hmem, hsum⟩ := ih
    let d : B := f ((k + 1) • x + x) - f ((k + 1) • x) - f x
    refine ⟨d :: ds, by simp [hlen], fun b hb ↦ ?_, ?_⟩
    · rcases List.mem_cons.mp hb with rfl | hds
      · exact f.sub_sub_mem_defectSet ((k + 1) • x) x
      · exact hmem b hds
    · rw [List.sum_cons, ← hsum, succ_nsmul x (k + 1), succ_nsmul (f x) (k + 1)]
      dsimp only [d]; abel

/-- The coboundary defect set `f.defectSet` is finite. -/
theorem finite_defect (f : AlmostHom A B) : f.defectSet.Finite := f.finite_defect'

end Basic

section AddCommGroup

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]

/-- The zero almost-homomorphism. -/
instance instZero : Zero (AlmostHom A B) where
  zero :=
    { toFun := 0
      finite_defect' :=
        (Set.finite_singleton (0 : B)).subset <| by rintro _ ⟨_, rfl⟩; simp }

@[simp] theorem zero_apply (x : A) : (0 : AlmostHom A B) x = 0 := rfl

/-- Inhabited instance via `0`. -/
instance instInhabited : Inhabited (AlmostHom A B) := ⟨0⟩

/-- Pointwise addition of almost-homomorphisms. -/
instance instAdd : Add (AlmostHom A B) where
  add f g :=
    { toFun := f + g
      finite_defect' := by
        refine (f.finite_defect.biUnion fun a _ ↦ g.finite_defect.image (a + ·)).subset ?_
        rintro _ ⟨⟨x, y⟩, rfl⟩
        refine Set.mem_biUnion (f.sub_sub_mem_defectSet x y)
          ⟨_, g.sub_sub_mem_defectSet x y, ?_⟩
        simp only [Pi.add_apply]; abel }

@[norm_cast] theorem coe_add (f g : AlmostHom A B) : ⇑(f + g) = ⇑f + ⇑g := rfl

@[simp] theorem add_apply (f g : AlmostHom A B) (x : A) : (f + g) x = f x + g x := rfl

/-- Pointwise negation of almost-homomorphisms. -/
instance instNeg : Neg (AlmostHom A B) where
  neg f :=
    { toFun := -f
      finite_defect' := by
        refine (f.finite_defect.image (-·)).subset ?_
        rintro _ ⟨⟨x, y⟩, rfl⟩
        exact ⟨_, f.sub_sub_mem_defectSet x y, by simp only [Pi.neg_apply]; abel⟩ }

@[norm_cast] theorem coe_neg (f : AlmostHom A B) : ⇑(-f) = -⇑f := rfl

@[simp] theorem neg_apply (f : AlmostHom A B) (x : A) : (-f) x = -f x := rfl

/-- Pointwise subtraction of almost-homomorphisms. -/
instance instSub : Sub (AlmostHom A B) where
  sub f g :=
    { toFun := f - g
      finite_defect' := by
        refine (f.finite_defect.biUnion fun a _ ↦ g.finite_defect.image (a - ·)).subset ?_
        rintro _ ⟨⟨x, y⟩, rfl⟩
        refine Set.mem_biUnion (f.sub_sub_mem_defectSet x y)
          ⟨_, g.sub_sub_mem_defectSet x y, ?_⟩
        simp only [Pi.sub_apply]; abel }

@[norm_cast] theorem coe_sub (f g : AlmostHom A B) : ⇑(f - g) = ⇑f - ⇑g := rfl

@[simp] theorem sub_apply (f g : AlmostHom A B) (x : A) : (f - g) x = f x - g x := rfl

/-- Pointwise natural scalar multiplication of almost-homomorphisms. -/
instance instNSMul : SMul ℕ (AlmostHom A B) where
  smul n f :=
    { toFun := n • ⇑f
      finite_defect' := by
        refine (f.finite_defect.image (n • ·)).subset ?_
        rintro _ ⟨⟨x, y⟩, rfl⟩
        exact ⟨_, f.sub_sub_mem_defectSet x y, by simp only [Pi.smul_apply, nsmul_sub]⟩ }

@[simp] theorem nsmul_apply (n : ℕ) (f : AlmostHom A B) (x : A) : (n • f) x = n • f x := rfl

/-- Pointwise integer scalar multiplication of almost-homomorphisms. -/
instance instZSMul : SMul ℤ (AlmostHom A B) where
  smul z f :=
    { toFun := z • ⇑f
      finite_defect' := by
        refine (f.finite_defect.image (z • ·)).subset ?_
        rintro _ ⟨⟨x, y⟩, rfl⟩
        exact ⟨_, f.sub_sub_mem_defectSet x y, by simp only [Pi.smul_apply, zsmul_sub]⟩ }

@[simp] theorem zsmul_apply (z : ℤ) (f : AlmostHom A B) (x : A) : (z • f) x = z • f x := rfl

/-- Additive commutative group structure on `AlmostHom A B` under pointwise operations. -/
instance instAddCommGroup : AddCommGroup (AlmostHom A B) :=
  fast_instance%
    coe_injective.addCommGroup DFunLike.coe rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

end AddCommGroup

section Comp

variable {A B C D : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [AddCommGroup D]

/-- Post-composing two maps `f₁, f₂ : ι → B` whose pointwise difference has finite range with
an almost-homomorphism `g : AlmostHom B C` yields maps whose pointwise difference
`g (f₁ x) - g (f₂ x)` also has finite range. -/
theorem finite_image_sub_comp {ι : Type*} (g : AlmostHom B C) {f₁ f₂ : ι → B}
    (hf : (Set.range fun x ↦ f₁ x - f₂ x).Finite) :
    (Set.range fun x ↦ g (f₁ x) - g (f₂ x)).Finite := by
  refine (g.finite_defect.biUnion fun u _ ↦ hf.image (u + g ·)).subset ?_
  rintro _ ⟨x, rfl⟩
  have hid : f₁ x = f₂ x + (f₁ x - f₂ x) := (add_sub_cancel (f₂ x) (f₁ x)).symm
  refine Set.mem_biUnion (g.sub_sub_mem_defectSet (f₂ x) (f₁ x - f₂ x))
    ⟨f₁ x - f₂ x, ⟨x, rfl⟩, ?_⟩
  dsimp only; rw [← hid]; abel

end Comp

/-- The identity almost-homomorphism on `A`. -/
@[expose]
def id (A : Type*) [AddCommGroup A] : AlmostHom A A where
  toFun := _root_.id
  finite_defect' :=
    (Set.finite_singleton (0 : A)).subset <| by rintro _ ⟨⟨x, y⟩, rfl⟩; simp

theorem coe_id {A : Type*} [AddCommGroup A] : ⇑(AlmostHom.id A) = _root_.id := rfl

@[simp] theorem id_apply {A : Type*} [AddCommGroup A] (x : A) : AlmostHom.id A x = x := rfl

section Comp

variable {A B C D : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [AddCommGroup D]

/-- Composition of almost-homomorphisms. -/
@[expose]
def comp (g : AlmostHom B C) (f : AlmostHom A B) : AlmostHom A C where
  toFun := g ∘ f
  finite_defect' := by
    refine (g.finite_defect.biUnion fun u _ ↦ g.finite_defect.biUnion fun v _ ↦
      f.finite_defect.image (fun w ↦ u + v + g w)).subset ?_
    rintro _ ⟨⟨x, y⟩, rfl⟩
    let d := f (x + y) - f x - f y
    have hfab : f (x + y) = f x + f y + d := by dsimp [d]; abel
    refine Set.mem_biUnion (g.sub_sub_mem_defectSet (f x + f y) d) <|
      Set.mem_biUnion (g.sub_sub_mem_defectSet (f x) (f y))
        ⟨d, f.sub_sub_mem_defectSet x y, ?_⟩
    dsimp only; rw [← hfab]; abel

/-- The defect set of `g.comp f` lies in `{u + v + g w | u ∈ g.defectSet, v ∈ g.defectSet,
w ∈ f.defectSet}`. -/
theorem defectSet_comp_subset (g : AlmostHom B C) (f : AlmostHom A B) :
    (g.comp f).defectSet ⊆
      {c : C | ∃ u ∈ g.defectSet, ∃ v ∈ g.defectSet, ∃ w ∈ f.defectSet, c = u + v + g w} := by
  rintro _ ⟨⟨x, y⟩, rfl⟩
  let d := f (x + y) - f x - f y
  have hfab : f (x + y) = f x + f y + d := by dsimp [d]; abel
  refine ⟨_, g.sub_sub_mem_defectSet (f x + f y) d, _, g.sub_sub_mem_defectSet (f x) (f y),
    d, f.sub_sub_mem_defectSet x y, ?_⟩
  change g (f (x + y)) - g (f x) - g (f y) = _; rw [hfab]; abel

theorem coe_comp (g : AlmostHom B C) (f : AlmostHom A B) : ⇑(g.comp f) = g ∘ f := rfl

@[simp] theorem comp_apply (g : AlmostHom B C) (f : AlmostHom A B) (x : A) :
    g.comp f x = g (f x) := rfl

@[simp] theorem id_comp (f : AlmostHom A B) : (AlmostHom.id B).comp f = f := ext fun _ ↦ rfl

@[simp] theorem comp_id (f : AlmostHom A B) : f.comp (AlmostHom.id A) = f := ext fun _ ↦ rfl

/-- Associativity of `AlmostHom.comp`. -/
theorem comp_assoc (h : AlmostHom C D) (g : AlmostHom B C) (f : AlmostHom A B) :
    (h.comp g).comp f = h.comp (g.comp f) := ext fun _ ↦ rfl

@[simp] theorem zero_comp (f : AlmostHom A B) : (0 : AlmostHom B C).comp f = 0 := ext fun _ ↦ rfl

/-- Right composition distributes over addition in `AlmostHom`. -/
theorem add_comp (g₁ g₂ : AlmostHom B C) (f : AlmostHom A B) :
    (g₁ + g₂).comp f = g₁.comp f + g₂.comp f := ext fun _ ↦ rfl

/-- Right composition commutes with negation in `AlmostHom`. -/
theorem neg_comp (g : AlmostHom B C) (f : AlmostHom A B) : (-g).comp f = -(g.comp f) :=
  ext fun _ ↦ rfl

/-- Right composition distributes over subtraction in `AlmostHom`. -/
theorem sub_comp (g₁ g₂ : AlmostHom B C) (f : AlmostHom A B) :
    (g₁ - g₂).comp f = g₁.comp f - g₂.comp f := ext fun _ ↦ rfl

end Comp

end AlmostHom

namespace AddMonoidHom

section AlmostHom

variable {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]

/-- Embedding `(A →+ B)` into `AlmostHom A B`, bundled as an additive homomorphism. -/
@[expose]
def toAlmostHom : (A →+ B) →+ AlmostHom A B where
  toFun f :=
    { toFun := f
      finite_defect' :=
        (Set.finite_singleton (0 : B)).subset <| by rintro _ ⟨⟨x, y⟩, rfl⟩; simp }
  map_zero' := AlmostHom.ext fun _ ↦ rfl
  map_add' _ _ := AlmostHom.ext fun _ ↦ rfl

theorem coe_toAlmostHom (f : A →+ B) : ⇑(toAlmostHom f) = f := rfl

@[simp] theorem toAlmostHom_apply (f : A →+ B) (x : A) : toAlmostHom f x = f x := rfl

@[simp] theorem toAlmostHom_id : toAlmostHom (_root_.AddMonoidHom.id A) = AlmostHom.id A := rfl

@[simp] theorem toAlmostHom_comp (g : B →+ C) (f : A →+ B) :
    toAlmostHom (g.comp f) = (toAlmostHom g).comp (toAlmostHom f) := rfl

/-- `AddMonoidHom.toAlmostHom` is injective. -/
theorem toAlmostHom_injective :
    Function.Injective (toAlmostHom : (A →+ B) →+ AlmostHom A B) :=
  fun _ _ h ↦ _root_.AddMonoidHom.ext fun x ↦ DFunLike.congr_fun h x

@[simp]
theorem defectSet_toAlmostHom (f : A →+ B) : (toAlmostHom f).defectSet = {0} := by
  ext b
  simp only [AlmostHom.mem_defectSet_iff, toAlmostHom_apply, map_add, add_sub_cancel_left,
    sub_self, Set.mem_singleton_iff]
  exact ⟨fun ⟨_, _, h⟩ ↦ h.symm, fun h ↦ ⟨0, 0, h.symm⟩⟩

end AlmostHom

end AddMonoidHom

/-- The additive subgroup `Az(A, B)` of `AlmostHom A B` consisting of almost-zero maps, i.e.,
almost-homomorphisms with finite image. -/
@[expose]
def AlmostZero (A B : Type*) [AddCommGroup A] [AddCommGroup B] : AddSubgroup (AlmostHom A B) where
  carrier := {f : AlmostHom A B | (Set.range f).Finite}
  zero_mem' := (Set.finite_singleton (0 : B)).subset <| by rintro _ ⟨_, rfl⟩; simp
  add_mem' {f g} hf hg := by
    refine (hf.biUnion fun a _ ↦ hg.image (a + ·)).subset ?_
    rintro _ ⟨x, rfl⟩
    exact Set.mem_biUnion ⟨x, rfl⟩ ⟨g x, ⟨x, rfl⟩, rfl⟩
  neg_mem' {f} hf := by
    refine (hf.image (-·)).subset ?_
    rintro _ ⟨x, rfl⟩
    exact ⟨f x, ⟨x, rfl⟩, rfl⟩

namespace AlmostZero

variable {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]

/-- Characterization of membership in `AlmostZero A B`: `f` has finite range. -/
@[simp, grind =]
theorem mem_iff {f : AlmostHom A B} : f ∈ AlmostZero A B ↔ (Set.range f).Finite := Iff.rfl

/-- Left composition with any `g : AlmostHom B C` preserves `AlmostZero`. -/
theorem comp_left (g : AlmostHom B C) {f : AlmostHom A B} (hf : f ∈ AlmostZero A B) :
    g.comp f ∈ AlmostZero A C := by
  rw [mem_iff] at hf ⊢
  refine (hf.image g).subset ?_
  rintro _ ⟨x, rfl⟩
  exact ⟨f x, ⟨x, rfl⟩, rfl⟩

/-- Right composition of `g ∈ AlmostZero B C` with any `f : AlmostHom A B` stays in
`AlmostZero`. -/
theorem comp_right {g : AlmostHom B C} (hg : g ∈ AlmostZero B C) (f : AlmostHom A B) :
    g.comp f ∈ AlmostZero A C := by
  rw [mem_iff] at hg ⊢
  exact hg.subset (by rintro _ ⟨x, rfl⟩; exact ⟨f x, rfl⟩)

/-- Left composition with `g : AlmostHom B C` preserves congruence modulo `AlmostZero`. -/
theorem comp_sub_comp_mem (g : AlmostHom B C) {f₁ f₂ : AlmostHom A B}
    (hf : f₁ - f₂ ∈ AlmostZero A B) : g.comp f₁ - g.comp f₂ ∈ AlmostZero A C :=
  g.finite_image_sub_comp hf

/-- Left composition of zero with `g : AlmostHom B C` is almost-zero. -/
theorem comp_zero_mem (g : AlmostHom B C) : g.comp (0 : AlmostHom A B) ∈ AlmostZero A C := by
  rw [mem_iff]
  exact (Set.finite_singleton (g 0)).subset <| by rintro _ ⟨_, rfl⟩; simp

/-- Left composition with `g : AlmostHom B C` is additive modulo `AlmostZero`. -/
theorem comp_add_sub_mem (g : AlmostHom B C) (f₁ f₂ : AlmostHom A B) :
    g.comp (f₁ + f₂) - (g.comp f₁ + g.comp f₂) ∈ AlmostZero A C := by
  rw [mem_iff]
  refine g.finite_defect.subset ?_
  rintro _ ⟨x, rfl⟩
  simpa only [AlmostHom.sub_apply, AlmostHom.add_apply, AlmostHom.comp_apply, sub_sub] using
    g.sub_sub_mem_defectSet (f₁ x) (f₂ x)

/-- When the domain `A` is finite, every almost-homomorphism `A → B` is almost-zero. -/
theorem eq_top_of_finite_dom [Finite A] : AlmostZero A B = ⊤ :=
  eq_top_iff.mpr fun f _ ↦ Set.finite_range f

/-- When the codomain `B` is finite, every almost-homomorphism `A → B` is almost-zero. -/
theorem eq_top_of_finite_cod [Finite B] : AlmostZero A B = ⊤ :=
  eq_top_iff.mpr fun _ _ ↦ Set.toFinite _

end AlmostZero

/-- The additive commutative group `QHom(A, B) := AlmostHom A B ⧸ AlmostZero A B` of
quasi-homomorphisms from `A` to `B`. -/
@[expose]
def QuasiHom (A B : Type*) [AddCommGroup A] [AddCommGroup B] : Type _ :=
  AlmostHom A B ⧸ AlmostZero A B

namespace QuasiHom

/-- Definitional unfolding of `QuasiHom`. -/
theorem quotient_def (A B : Type*) [AddCommGroup A] [AddCommGroup B] :
    QuasiHom A B = (AlmostHom A B ⧸ AlmostZero A B) := rfl

section Basic

variable {A B C D : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [AddCommGroup D]

/-- Additive commutative group structure on `QuasiHom A B`. -/
instance instAddCommGroup : AddCommGroup (QuasiHom A B) :=
  inferInstanceAs <| AddCommGroup (AlmostHom A B ⧸ AlmostZero A B)

/-- Inhabited instance via `0`. -/
instance instInhabited : Inhabited (QuasiHom A B) := ⟨0⟩

/-- The canonical quotient homomorphism `AlmostHom A B →+ QuasiHom A B`. -/
@[expose]
def mk : AlmostHom A B →+ QuasiHom A B := QuotientAddGroup.mk' (AlmostZero A B)

/-- `QuasiHom.mk` is surjective. -/
theorem mk_surjective : Function.Surjective (mk : AlmostHom A B →+ QuasiHom A B) :=
  QuotientAddGroup.mk'_surjective (AlmostZero A B)

/-- Induction principle for `QuasiHom` along `QuasiHom.mk`. -/
@[elab_as_elim]
theorem induction_on {P : QuasiHom A B → Prop} (q : QuasiHom A B)
    (h : ∀ f : AlmostHom A B, P (mk f)) : P q := QuotientAddGroup.induction_on q h

@[simp] theorem mk_eq_zero_iff {f : AlmostHom A B} : mk f = 0 ↔ f ∈ AlmostZero A B :=
  QuotientAddGroup.eq_zero_iff f

/-- Two almost-homomorphisms represent the same quasi-homomorphism iff their difference is
almost-zero. -/
theorem mk_eq_iff {f g : AlmostHom A B} : mk f = mk g ↔ f - g ∈ AlmostZero A B := by
  rw [← sub_eq_zero, ← map_sub, mk_eq_zero_iff]

/-- Two additive homomorphisms out of `QuasiHom A B` are equal if they agree after
precomposition with `QuasiHom.mk`. -/
@[ext 1100]
theorem hom_ext {M : Type*} [AddMonoid M] ⦃φ ψ : QuasiHom A B →+ M⦄
    (h : φ.comp mk = ψ.comp mk) : φ = ψ := QuotientAddGroup.addMonoidHom_ext (AlmostZero A B) h

end Basic

/-- The identity quasi-homomorphism on `A`. -/
@[expose]
def id (A : Type*) [AddCommGroup A] : QuasiHom A A := mk (AlmostHom.id A)

/-- Definitional unfolding of `QuasiHom.id`. -/
theorem id_def (A : Type*) [AddCommGroup A] : QuasiHom.id A = mk (AlmostHom.id A) := rfl

section Comp

variable {A B C D : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [AddCommGroup D]

/-- Bilinear composition of quasi-homomorphisms `QuasiHom B C →+ QuasiHom A B →+ QuasiHom A C`. -/
@[expose]
def comp : QuasiHom B C →+ QuasiHom A B →+ QuasiHom A C :=
  QuotientAddGroup.lift (AlmostZero B C)
    { toFun := fun g ↦
        QuotientAddGroup.lift (AlmostZero A B)
          { toFun := fun f ↦ mk (g.comp f)
            map_zero' := mk_eq_zero_iff.mpr (AlmostZero.comp_zero_mem g)
            map_add' := fun f₁ f₂ ↦ by
              rw [← sub_eq_zero, ← map_add, ← map_sub, mk_eq_zero_iff]
              exact AlmostZero.comp_add_sub_mem g f₁ f₂ }
          fun _ hf ↦ mk_eq_zero_iff.mpr (AlmostZero.comp_left g hf)
      map_zero' := hom_ext <| AddMonoidHom.ext fun f ↦ by
        change mk ((0 : AlmostHom B C).comp f) = 0; simp
      map_add' := fun g₁ g₂ ↦ hom_ext <| AddMonoidHom.ext fun f ↦ by
        change mk ((g₁ + g₂).comp f) = mk (g₁.comp f) + mk (g₂.comp f)
        simp [AlmostHom.add_comp] }
    fun g hg ↦ hom_ext <| AddMonoidHom.ext fun f ↦ by
      change mk (g.comp f) = 0
      exact mk_eq_zero_iff.mpr (AlmostZero.comp_right hg f)

@[simp]
theorem comp_mk (g : AlmostHom B C) (f : AlmostHom A B) : comp (mk g) (mk f) = mk (g.comp f) := rfl

/-- Right distributivity of `QuasiHom.comp` over addition in the right argument. -/
theorem comp_add (g : QuasiHom B C) (f₁ f₂ : QuasiHom A B) :
    comp g (f₁ + f₂) = comp g f₁ + comp g f₂ := map_add (comp g) f₁ f₂

/-- Left distributivity of `QuasiHom.comp` over addition in the left argument. -/
theorem add_comp (g₁ g₂ : QuasiHom B C) (f : QuasiHom A B) :
    comp (g₁ + g₂) f = comp g₁ f + comp g₂ f := by rw [map_add, AddMonoidHom.add_apply]

@[simp] theorem comp_zero (g : QuasiHom B C) : comp (A := A) g 0 = 0 :=
  map_zero (comp (A := A) g)

/-- Composing zero on the left with any quasi-homomorphism yields zero. -/
theorem zero_comp (f : QuasiHom A B) : comp (0 : QuasiHom B C) f = 0 := by
  rw [map_zero, AddMonoidHom.zero_apply]

/-- Composition with negation on the right pulls out negation. -/
theorem comp_neg (g : QuasiHom B C) (f : QuasiHom A B) : comp g (-f) = -comp g f :=
  map_neg (comp g) f

/-- Composition with negation on the left pulls out negation. -/
theorem neg_comp (g : QuasiHom B C) (f : QuasiHom A B) : comp (-g) f = -comp g f := by
  rw [map_neg, AddMonoidHom.neg_apply]

/-- Composition distributes over subtraction in the right argument. -/
theorem comp_sub (g : QuasiHom B C) (f₁ f₂ : QuasiHom A B) :
    comp g (f₁ - f₂) = comp g f₁ - comp g f₂ := map_sub (comp g) f₁ f₂

/-- Composition distributes over subtraction in the left argument. -/
theorem sub_comp (g₁ g₂ : QuasiHom B C) (f : QuasiHom A B) :
    comp (g₁ - g₂) f = comp g₁ f - comp g₂ f := by rw [map_sub, AddMonoidHom.sub_apply]

/-- Associativity of `QuasiHom.comp`. -/
theorem comp_assoc (h : QuasiHom C D) (g : QuasiHom B C) (f : QuasiHom A B) :
    comp (comp h g) f = comp h (comp g f) := by
  induction h using induction_on with | _ h
  induction g using induction_on with | _ g
  induction f using induction_on with | _ f
  simp only [comp_mk, AlmostHom.comp_assoc]

@[simp]
theorem id_comp (f : QuasiHom A B) : comp (id B) f = f := by
  induction f using induction_on with | _ f
  simp only [id_def, comp_mk, AlmostHom.id_comp]

@[simp]
theorem comp_id (f : QuasiHom A B) : comp f (id A) = f := by
  induction f using induction_on with | _ f
  simp only [id_def, comp_mk, AlmostHom.comp_id]

/-- `QuasiHom A B` is subsingleton whenever the domain `A` is finite. -/
theorem subsingleton_of_finite_dom [Finite A] : Subsingleton (QuasiHom A B) :=
  (QuotientAddGroup.subsingleton_iff (N := AlmostZero A B)).mpr AlmostZero.eq_top_of_finite_dom

/-- `QuasiHom A B` is subsingleton whenever the codomain `B` is finite. -/
theorem subsingleton_of_finite_cod [Finite B] : Subsingleton (QuasiHom A B) :=
  (QuotientAddGroup.subsingleton_iff (N := AlmostZero A B)).mpr AlmostZero.eq_top_of_finite_cod

end Comp

end QuasiHom

namespace AddMonoidHom

variable {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]

/-- The canonical additive homomorphism `(A →+ B) →+ QuasiHom A B`. -/
@[expose]
def toQuasiHom : (A →+ B) →+ QuasiHom A B := QuasiHom.mk.comp AddMonoidHom.toAlmostHom

/-- Definitional unfolding of `AddMonoidHom.toQuasiHom`. -/
theorem toQuasiHom_def :
    (AddMonoidHom.toQuasiHom : (A →+ B) →+ QuasiHom A B) =
      QuasiHom.mk.comp AddMonoidHom.toAlmostHom := rfl

/-- Applying `AddMonoidHom.toQuasiHom` sends `f` to `QuasiHom.mk (toAlmostHom f)`. -/
theorem toQuasiHom_apply (f : A →+ B) : toQuasiHom f = QuasiHom.mk (toAlmostHom f) := rfl

@[simp] theorem toQuasiHom_id : toQuasiHom (_root_.AddMonoidHom.id A) = QuasiHom.id A := rfl

@[simp] theorem toQuasiHom_comp (g : B →+ C) (f : A →+ B) :
    toQuasiHom (g.comp f) = QuasiHom.comp (toQuasiHom g) (toQuasiHom f) := rfl

end AddMonoidHom

/-- The quasi-endomorphism ring `\mathrm{QEnd}(A) = \mathrm{QHom}(A, A)` of an additive
commutative group `A`. -/
abbrev QuasiEnd (A : Type*) [AddCommGroup A] := QuasiHom A A

namespace QuasiEnd

section Ring

variable {A : Type*} [AddCommGroup A]

/-- Ring structure on `QuasiEnd A` with addition from `QuasiHom A A`, multiplication given by
`QuasiHom.comp`, and unit `QuasiHom.id A`. -/
instance instRing : Ring (QuasiEnd A) :=
  fast_instance%
    { QuasiHom.instAddCommGroup with
      one := QuasiHom.id A
      mul := fun g f ↦ QuasiHom.comp g f
      one_mul := QuasiHom.id_comp
      mul_one := QuasiHom.comp_id
      mul_assoc := QuasiHom.comp_assoc
      zero_mul := QuasiHom.zero_comp
      mul_zero := QuasiHom.comp_zero
      left_distrib := QuasiHom.comp_add
      right_distrib := QuasiHom.add_comp
      natCast := fun n ↦ n • QuasiHom.id A
      natCast_zero := AddMonoid.nsmul_zero _
      natCast_succ := fun n ↦ AddMonoid.nsmul_succ n (QuasiHom.id A)
      intCast := fun z ↦ z • QuasiHom.id A
      intCast_ofNat := natCast_zsmul _
      intCast_negSucc := negSucc_zsmul _ }

/-- Definitional characterization of `1 : QuasiEnd A` as `QuasiHom.id A`. -/
theorem one_def : (1 : QuasiEnd A) = QuasiHom.id A := rfl

/-- Definitional characterization of multiplication in `QuasiEnd A` as `QuasiHom.comp`. -/
theorem mul_def (g f : QuasiEnd A) : g * f = QuasiHom.comp g f := rfl

@[simp] theorem mk_mul (g f : AlmostHom A A) :
    (QuasiHom.mk g : QuasiEnd A) * QuasiHom.mk f = QuasiHom.mk (g.comp f) := rfl

/-- `QuasiEnd A` is subsingleton whenever `A` is finite. -/
theorem subsingleton_of_finite [Finite A] : Subsingleton (QuasiEnd A) :=
  QuasiHom.subsingleton_of_finite_dom

/-- `A` is finite whenever `QuasiEnd A` is subsingleton. -/
theorem finite_of_subsingleton (h : Subsingleton (QuasiEnd A)) : Finite A := by
  have hid : QuasiHom.mk (AlmostHom.id A) = 0 := h.elim _ _
  rw [QuasiHom.mk_eq_zero_iff, AlmostZero.mem_iff, AlmostHom.coe_id, Set.range_id] at hid
  exact Set.finite_univ_iff.mp hid

/-- `QuasiEnd A` is trivial (`Subsingleton`) if and only if `A` is finite. -/
theorem subsingleton_iff_finite : Subsingleton (QuasiEnd A) ↔ Finite A :=
  ⟨finite_of_subsingleton, fun _ ↦ subsingleton_of_finite⟩

/-- Left multiplication by `[x ↦ z • x]` equals `z • f` in `QuasiEnd A`. -/
theorem zsmul_id_mul (z : ℤ) (f : QuasiEnd A) :
    AddMonoidHom.toQuasiHom (z • _root_.AddMonoidHom.id A) * f = z • f := by
  change QuasiHom.comp (AddMonoidHom.toQuasiHom (z • _root_.AddMonoidHom.id A)) f = z • f
  rw [map_zsmul, AddMonoidHom.toQuasiHom_id, map_zsmul, _root_.AddMonoidHom.zsmul_apply,
    QuasiHom.id_comp]

/-- Right multiplication by `[x ↦ z • x]` equals `z • f` in `QuasiEnd A`. -/
theorem mul_zsmul_id (f : QuasiEnd A) (z : ℤ) :
    f * AddMonoidHom.toQuasiHom (z • _root_.AddMonoidHom.id A) = z • f := by
  change QuasiHom.comp f (AddMonoidHom.toQuasiHom (z • _root_.AddMonoidHom.id A)) = z • f
  rw [map_zsmul, AddMonoidHom.toQuasiHom_id, map_zsmul, QuasiHom.comp_id]

end Ring

end QuasiEnd

namespace AddMonoid.End

variable {A : Type*} [AddCommGroup A]

/-- Canonical ring homomorphism `AddMonoid.End A →+* QuasiEnd A` sending each endomorphism to
its quasi-endomorphism class. -/
@[expose]
def toQuasiEnd : _root_.AddMonoid.End A →+* QuasiEnd A where
  toFun f := AddMonoidHom.toQuasiHom f
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Definitional unfolding of `AddMonoid.End.toQuasiEnd`. -/
theorem toQuasiEnd_def (f : _root_.AddMonoid.End A) :
    toQuasiEnd f = AddMonoidHom.toQuasiHom f := rfl

end AddMonoid.End

namespace AddEquiv

variable {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]

/-- Conjugation by an additive group isomorphism `e : A ≃+ B` induces a ring isomorphism
`QuasiEnd A ≃+* QuasiEnd B` sending `f` to `e ∘ f ∘ e⁻¹`. -/
@[expose]
def quasiEndRingEquiv (e : A ≃+ B) : QuasiEnd A ≃+* QuasiEnd B where
  toFun f := QuasiHom.comp (AddMonoidHom.toQuasiHom e.toAddMonoidHom)
    (QuasiHom.comp f (AddMonoidHom.toQuasiHom e.symm.toAddMonoidHom))
  invFun g := QuasiHom.comp (AddMonoidHom.toQuasiHom e.symm.toAddMonoidHom)
    (QuasiHom.comp g (AddMonoidHom.toQuasiHom e.toAddMonoidHom))
  left_inv f := by
    induction f using QuasiHom.induction_on with | _ f
    simp only [AddMonoidHom.toQuasiHom_apply, QuasiHom.comp_mk]
    congr 1; ext x; simp
  right_inv g := by
    induction g using QuasiHom.induction_on with | _ g
    simp only [AddMonoidHom.toQuasiHom_apply, QuasiHom.comp_mk]
    congr 1; ext x; simp
  map_mul' g f := by
    induction g using QuasiHom.induction_on with | _ g
    induction f using QuasiHom.induction_on with | _ f
    simp only [QuasiEnd.mul_def, AddMonoidHom.toQuasiHom_apply, QuasiHom.comp_mk]
    congr 1; ext x; simp
  map_add' f₁ f₂ := by simp only [QuasiHom.add_comp, QuasiHom.comp_add]

/-- Definitional unfolding of `AddEquiv.quasiEndRingEquiv`. -/
theorem quasiEndRingEquiv_def (e : A ≃+ B) (f : QuasiEnd A) :
    quasiEndRingEquiv e f = QuasiHom.comp (AddMonoidHom.toQuasiHom e.toAddMonoidHom)
      (QuasiHom.comp f (AddMonoidHom.toQuasiHom e.symm.toAddMonoidHom)) := rfl

@[simp]
theorem quasiEndRingEquiv_apply (e : A ≃+ B) (f : QuasiEnd A) :
    quasiEndRingEquiv e f = QuasiHom.comp (AddMonoidHom.toQuasiHom e.toAddMonoidHom)
      (QuasiHom.comp f (AddMonoidHom.toQuasiHom e.symm.toAddMonoidHom)) := rfl

@[simp] theorem quasiEndRingEquiv_symm (e : A ≃+ B) :
    (quasiEndRingEquiv e).symm = quasiEndRingEquiv e.symm := rfl

/-- Inverse evaluation of `AddEquiv.quasiEndRingEquiv`. -/
theorem quasiEndRingEquiv_symm_apply (e : A ≃+ B) (g : QuasiEnd B) :
    (quasiEndRingEquiv e).symm g = QuasiHom.comp (AddMonoidHom.toQuasiHom e.symm.toAddMonoidHom)
      (QuasiHom.comp g (AddMonoidHom.toQuasiHom e.toAddMonoidHom)) := rfl

@[simp] theorem quasiEndRingEquiv_refl :
    quasiEndRingEquiv (_root_.AddEquiv.refl A) = RingEquiv.refl (QuasiEnd A) := by
  ext f; induction f using QuasiHom.induction_on with | _ f
  simp only [quasiEndRingEquiv_apply, AddMonoidHom.toQuasiHom_apply, QuasiHom.comp_mk,
    RingEquiv.refl_apply]
  congr 1

@[simp] theorem quasiEndRingEquiv_trans (e₁ : A ≃+ B) (e₂ : B ≃+ C) :
    quasiEndRingEquiv (e₁.trans e₂) =
      (quasiEndRingEquiv e₁).trans (quasiEndRingEquiv e₂) := by
  ext f; induction f using QuasiHom.induction_on with | _ f
  simp only [RingEquiv.trans_apply, quasiEndRingEquiv_apply, AddMonoidHom.toQuasiHom_apply,
    QuasiHom.comp_mk]
  congr 1

end AddEquiv

section IntCharacterization

private lemma int_finite_range_iff_exists_abs_le {ι : Type*} (g : ι → ℤ) :
    (Set.range g).Finite ↔ ∃ B : ℤ, ∀ i : ι, |g i| ≤ B := by
  rw [Set.finite_iff_bddBelow_bddAbove]
  refine ⟨fun ⟨⟨m, hm⟩, ⟨M, hM⟩⟩ ↦ ⟨max (-m) M, fun i ↦ abs_le.mpr ?_⟩, fun ⟨B, hB⟩ ↦ ?_⟩
  · have hmi : m ≤ g i := hm ⟨i, rfl⟩
    have hMi : g i ≤ M := hM ⟨i, rfl⟩
    omega
  · exact ⟨⟨-B, by rintro _ ⟨i, rfl⟩; exact (abs_le.mp (hB i)).1⟩,
      ⟨B, by rintro _ ⟨i, rfl⟩; exact (abs_le.mp (hB i)).2⟩⟩

private lemma exists_abs_lt_iff_exists_abs_le {ι : Type*} (g : ι → ℤ) :
    (∃ B : ℤ, ∀ i : ι, |g i| < B) ↔ (∃ B : ℤ, ∀ i : ι, |g i| ≤ B) :=
  ⟨fun ⟨B, hB⟩ ↦ ⟨B, fun i ↦ (hB i).le⟩,
    fun ⟨B, hB⟩ ↦ ⟨B + 1, fun i ↦ Int.lt_add_one_of_le (hB i)⟩⟩

/-- On `ℤ`, a map `f : ℤ → ℤ` has uniformly bounded coboundary defect (is a near-endomorphism)
if and only if its coboundary defect set is finite. -/
theorem AlmostHom.isNearEndomorphism_iff (f : ℤ → ℤ) :
    (∃ C : ℤ, ∀ a b : ℤ, |f (a + b) - f a - f b| < C) ↔
      (Set.range fun p : ℤ × ℤ ↦ f (p.1 + p.2) - f p.1 - f p.2).Finite := by
  rw [int_finite_range_iff_exists_abs_le, ← exists_abs_lt_iff_exists_abs_le]
  exact ⟨fun ⟨C, hC⟩ ↦ ⟨C, fun p ↦ hC p.1 p.2⟩, fun ⟨C, hC⟩ ↦ ⟨C, fun a b ↦ hC (a, b)⟩⟩

/-- Non-strict bound (`≤`) version of `AlmostHom.isNearEndomorphism_iff`. -/
theorem AlmostHom.isNearEndomorphism_le_iff (f : ℤ → ℤ) :
    (∃ C : ℤ, ∀ a b : ℤ, |f (a + b) - f a - f b| ≤ C) ↔
      (Set.range fun p : ℤ × ℤ ↦ f (p.1 + p.2) - f p.1 - f p.2).Finite := by
  rw [int_finite_range_iff_exists_abs_le]
  exact ⟨fun ⟨C, hC⟩ ↦ ⟨C, fun p ↦ hC p.1 p.2⟩, fun ⟨C, hC⟩ ↦ ⟨C, fun a b ↦ hC (a, b)⟩⟩

/-- A map `f : ℤ → ℤ` has finite image if and only if `|f x|` is uniformly strictly bounded. -/
theorem AlmostZero.int_iff_bounded (f : ℤ → ℤ) :
    (Set.range f).Finite ↔ ∃ B : ℤ, ∀ x : ℤ, |f x| < B :=
  (int_finite_range_iff_exists_abs_le f).trans (exists_abs_lt_iff_exists_abs_le f).symm

/-- Non-strict bound (`≤`) version of `AlmostZero.int_iff_bounded`. -/
theorem AlmostZero.int_iff_bounded_le (f : ℤ → ℤ) :
    (Set.range f).Finite ↔ ∃ B : ℤ, ∀ x : ℤ, |f x| ≤ B :=
  int_finite_range_iff_exists_abs_le f

/-- Bundling a near-endomorphism `f : ℤ → ℤ` with strict uniform defect bound into
`AlmostHom ℤ ℤ`. -/
@[expose]
def AlmostHom.ofNearEndomorphism (f : ℤ → ℤ)
    (hf : ∃ C : ℤ, ∀ a b : ℤ, |f (a + b) - f a - f b| < C) : AlmostHom ℤ ℤ where
  toFun := f
  finite_defect' := (AlmostHom.isNearEndomorphism_iff f).mp hf

@[simp]
theorem AlmostHom.coe_ofNearEndomorphism (f : ℤ → ℤ)
    (hf : ∃ C : ℤ, ∀ a b : ℤ, |f (a + b) - f a - f b| < C) :
    ⇑(AlmostHom.ofNearEndomorphism f hf) = f := rfl

/-- Every `f : AlmostHom ℤ ℤ` admits a strict uniform coboundary defect bound. -/
theorem AlmostHom.exists_abs_defect_lt (f : AlmostHom ℤ ℤ) :
    ∃ C : ℤ, ∀ a b : ℤ, |f (a + b) - f a - f b| < C :=
  (AlmostHom.isNearEndomorphism_iff f).mpr f.finite_defect'

/-- Every `f : AlmostHom ℤ ℤ` admits a non-strict uniform coboundary defect bound. -/
theorem AlmostHom.exists_abs_defect_le (f : AlmostHom ℤ ℤ) :
    ∃ C : ℤ, ∀ a b : ℤ, |f (a + b) - f a - f b| ≤ C :=
  (AlmostHom.isNearEndomorphism_le_iff f).mpr f.finite_defect'

/-- Membership in `AlmostZero ℤ ℤ` is equivalent to uniform strict boundedness on `ℤ`. -/
theorem AlmostZero.mem_int_iff_bounded (f : AlmostHom ℤ ℤ) :
    f ∈ AlmostZero ℤ ℤ ↔ ∃ B : ℤ, ∀ x : ℤ, |f x| < B :=
  AlmostZero.mem_iff.trans (AlmostZero.int_iff_bounded f)

/-- Membership in `AlmostZero ℤ ℤ` is equivalent to uniform non-strict boundedness on `ℤ`. -/
theorem AlmostZero.mem_int_iff_bounded_le (f : AlmostHom ℤ ℤ) :
    f ∈ AlmostZero ℤ ℤ ↔ ∃ B : ℤ, ∀ x : ℤ, |f x| ≤ B :=
  AlmostZero.mem_iff.trans (AlmostZero.int_iff_bounded_le f)

end IntCharacterization

section Witnesses

/-- Non-vacuity witness: the quasi-endomorphism ring `QuasiEnd ℤ` is nontrivial (`1 ≠ 0`). -/
theorem QuasiEnd.nontrivial_int : Nontrivial (QuasiEnd ℤ) := by
  refine nontrivial_of_ne (1 : QuasiEnd ℤ) 0 fun h ↦ ?_
  change QuasiHom.mk (AlmostHom.id ℤ) = 0 at h
  rw [QuasiHom.mk_eq_zero_iff, AlmostZero.mem_int_iff_bounded] at h
  obtain ⟨B, hB⟩ := h
  have hmax := hB (max B 0)
  simp only [AlmostHom.id_apply] at hmax
  rw [abs_of_nonneg (le_max_right B 0)] at hmax
  omega

/-- Finite-group sharpness witness: `QuasiEnd (ZMod 2)` is subsingleton. -/
theorem QuasiEnd.subsingleton_zmod_two : Subsingleton (QuasiEnd (ZMod 2)) :=
  QuasiEnd.subsingleton_of_finite

/-- Sharpness counterexample: `fun x : ℤ ↦ x * x` is not an `AlmostHom`. -/
theorem AlmostHom.not_exists_sq_int : ¬ ∃ f : AlmostHom ℤ ℤ, ⇑f = fun x : ℤ ↦ x * x := by
  rintro ⟨f, hf⟩
  obtain ⟨C, hC⟩ := f.exists_abs_defect_lt
  have h1 := hC (max C 1) 1
  rw [hf] at h1
  have heq : (max C 1 + 1) * (max C 1 + 1) - max C 1 * max C 1 - 1 * 1 = 2 * max C 1 := by ring
  rw [heq, abs_of_nonneg (by omega)] at h1
  omega

end Witnesses

end PaperLib

