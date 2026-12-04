module

public import PaperLib.Algebra.Quandle.HomQuandle
public import PaperLib.Combinatorics.Quiver.Noetherian.Decomposition
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sets

import Mathlib.Data.Fintype.Prod

/-!
# Finite Shelf Homomorphisms, Dihedral Affine Endomorphisms, and Quandle Coloring Quivers

Building on `PaperLib.Algebra.Quandle.HomQuandle` and
`PaperLib.Combinatorics.Quiver.Noetherian.Decomposition`, this module establishes finiteness and
decidable equality on shelf homomorphism spaces `S₁ →◃ S₂`, proves the complete affine
classification of endomorphisms and automorphisms of the dihedral quandle `Quandle.Dihedral n` for
every `n : ℕ` (including `n = 0` and `n = 1`), and develops Cho--Nelson quandle coloring quivers
`Quandle.ColoringQuiver Q X S` and `Quandle.FullColoringQuiver Q X`, their quiver isomorphism
invariance, and the structure of constant colorings.

## Main declarations
- `ShelfHom.equivSubtype`, `ShelfHom.instFinite`, `ShelfHom.instFintype`,
  `ShelfHom.instDecidableEq`: finiteness and decidable equality for `S₁ →◃ S₂`.
- `Quandle.Dihedral.affineHom`, `Quandle.Dihedral.affineHom_comp`,
  `Quandle.Dihedral.affineHom_ext_iff`, `Quandle.Dihedral.eq_affineHom`,
  `Quandle.Dihedral.affineHomEquiv`, `Quandle.Dihedral.affineAut`,
  `Quandle.Dihedral.affineAutEquiv`, `Quandle.Dihedral.card_endomorphism`: complete affine
  classification `ZMod n × ZMod n ≃ (Dihedral n →◃ Dihedral n)` and
  `(ZMod n)ˣ × ZMod n ≃ (Dihedral n ≃◃ Dihedral n)` for all `n : ℕ`, with cardinality `n ^ 2`
  when `[NeZero n]`.
- `Quandle.ColoringQuiver`, `Quandle.ColoringQuiver.equivHom`,
  `Quandle.instQuiverColoringQuiver`, `Quandle.ColoringQuiver.homEquiv`,
  `Quandle.FullColoringQuiver`, `Quandle.FullColoringQuiver.homEquiv`,
  `Quandle.ColoringQuiver.congrLeft`, `Quandle.FullColoringQuiver.congr`: Cho--Nelson quandle
  coloring quivers, vertex/arrow equivalences and finiteness instances, and quiver isomorphism
  invariance.
- `Quandle.IsConstantHom`, `Quandle.IsConstantHom.comp_left`,
  `Quandle.ColoringQuiver.isEmpty_hom_of_isConstantHom_of_not_isConstantHom`,
  `Quandle.FullColoringQuiver.dihedralConstHomEquiv`,
  `Quandle.FullColoringQuiver.card_dihedralConstHom`: constant colorings, absence of outgoing
  arrows into non-constant colorings, and the `ZMod n`-parametrization of arrows between constant
  dihedral colorings.
-/

@[expose] public section

open scoped Quandles

universe u₁ u₂ v₁ v₂

/-! ### Part 1: Finite Shelf Homomorphism Spaces -/

namespace ShelfHom

section Finite

variable {S₁ S₂ : Type*} [Shelf S₁] [Shelf S₂]

variable (S₁ S₂) in
/-- Canonical equivalence between `S₁ →◃ S₂` and the subtype of `◃`-preserving functions
`S₁ → S₂`. -/
def equivSubtype :
    (S₁ →◃ S₂) ≃ {f : S₁ → S₂ // ∀ x y : S₁, f (x ◃ y) = f x ◃ f y} where
  toFun φ := ⟨φ, fun _ _ ↦ φ.map_act⟩
  invFun f := ⟨f.1, fun {x y} ↦ f.2 x y⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Underlying function of `ShelfHom.equivSubtype S₁ S₂ φ`. -/
@[simp, grind =]
theorem coe_equivSubtype_apply (φ : S₁ →◃ S₂) :
    (equivSubtype S₁ S₂ φ : S₁ → S₂) = φ := rfl

/-- Evaluation of `(ShelfHom.equivSubtype S₁ S₂).symm f` at `x : S₁`. -/
@[simp, grind =]
theorem equivSubtype_symm_apply (f : {f : S₁ → S₂ // ∀ x y : S₁, f (x ◃ y) = f x ◃ f y})
    (x : S₁) : (equivSubtype S₁ S₂).symm f x = f.1 x := rfl

/-- `S₁ →◃ S₂` is finite whenever `S₁` and `S₂` are finite. -/
theorem instFinite [Finite S₁] [Finite S₂] : Finite (S₁ →◃ S₂) :=
  Finite.of_injective DFunLike.coe DFunLike.coe_injective

/-- `S₁ →◃ S₂` has decidable equality whenever `S₁` is a `Fintype` and `S₂` has decidable
equality. -/
@[instance_reducible]
def instDecidableEq [Fintype S₁] [DecidableEq S₂] : DecidableEq (S₁ →◃ S₂) :=
  DFunLike.coe_injective.decidableEq

/-- `S₁ →◃ S₂` carries a canonical `Fintype` structure whenever `S₁` and `S₂` are `Fintype`s and
`S₂` has decidable equality. -/
@[instance_reducible]
noncomputable def instFintype [Fintype S₁] [Fintype S₂] [DecidableEq S₂] :
    Fintype (S₁ →◃ S₂) :=
  @Fintype.ofEquiv _ _
    (@Subtype.fintype (S₁ → S₂) (fun f ↦ ∀ x y : S₁, f (x ◃ y) = f x ◃ f y)
      (fun _ ↦ @Fintype.decidableForallFintype S₁ _ (fun _ ↦ Fintype.decidableForallFintype) _)
      (@Pi.instFintype S₁ (fun _ ↦ S₂) (Classical.typeDecidableEq S₁) _ _))
    (equivSubtype S₁ S₂).symm

scoped[Quandles] attribute [instance]
  ShelfHom.instFinite ShelfHom.instDecidableEq ShelfHom.instFintype

end Finite

end ShelfHom

/-! ### Part 2: Complete Classification of Dihedral Endomorphisms and Automorphisms -/

namespace Quandle.Dihedral

section AffineEndomorphisms

/-- Affine quandle endomorphism `x ↦ ofZMod (a * toZMod x + b)` of `Quandle.Dihedral n` for any
`n : ℕ` and any slope-intercept pair `(a, b) : ZMod n × ZMod n`. -/
def affineHom {n : ℕ} (a b : ZMod n) : Dihedral n →◃ Dihedral n where
  toFun x := ofZMod (a * toZMod x + b)
  map_act' {x y} := by
    apply ext
    simp only [toZMod_ofZMod, toZMod_act]
    ring

/-- Definitional unfolding of `Quandle.Dihedral.affineHom`. -/
theorem affineHom_def {n : ℕ} (a b : ZMod n) (x : Dihedral n) :
    affineHom a b x = ofZMod (a * toZMod x + b) := rfl

/-- `ZMod n` coordinate of `affineHom a b x`. -/
@[simp, grind =]
theorem toZMod_affineHom_apply {n : ℕ} (a b : ZMod n) (x : Dihedral n) :
    toZMod (affineHom a b x) = a * toZMod x + b :=
  toZMod_ofZMod (a * toZMod x + b)

/-- Evaluation of `affineHom a b` on `ofZMod x`. -/
@[simp, grind =]
theorem affineHom_ofZMod {n : ℕ} (a b x : ZMod n) :
    affineHom a b (ofZMod x) = ofZMod (a * x + b) := by
  rw [affineHom_def, toZMod_ofZMod]

/-- `affineHom 1 0` is the identity endomorphism of `Dihedral n`. -/
@[simp, grind =]
theorem affineHom_one_zero {n : ℕ} :
    affineHom (1 : ZMod n) 0 = ShelfHom.id (Dihedral n) :=
  DFunLike.ext _ _ fun x ↦ Dihedral.ext <| by
    simp only [toZMod_affineHom_apply, one_mul, add_zero, ShelfHom.id_apply]

/-- `affineHom 0 b` is the constant endomorphism at `ofZMod b`. -/
@[simp, grind =]
theorem affineHom_zero {n : ℕ} (b : ZMod n) :
    affineHom (0 : ZMod n) b = Quandle.constHom (Dihedral n) (Dihedral n) (ofZMod b) :=
  DFunLike.ext _ _ fun x ↦ Dihedral.ext <| by
    simp only [toZMod_affineHom_apply, zero_mul, zero_add, Quandle.constHom_apply, toZMod_ofZMod]

/-- Composition law for affine dihedral endomorphisms `affineHom`. -/
@[simp, grind =]
theorem affineHom_comp {n : ℕ} (a₁ b₁ a₂ b₂ : ZMod n) :
    (affineHom a₁ b₁).comp (affineHom a₂ b₂) = affineHom (a₁ * a₂) (a₁ * b₂ + b₁) :=
  DFunLike.ext _ _ fun x ↦ Dihedral.ext <| by
    simp only [ShelfHom.comp_apply, toZMod_affineHom_apply]
    ring

/-- Two affine dihedral endomorphisms coincide iff their slopes and intercepts coincide. -/
@[simp, grind =]
theorem affineHom_ext_iff {n : ℕ} {a₁ b₁ a₂ b₂ : ZMod n} :
    affineHom a₁ b₁ = affineHom a₂ b₂ ↔ a₁ = a₂ ∧ b₁ = b₂ := by
  refine ⟨fun h ↦ ?_, fun ⟨ha, hb⟩ ↦ ha ▸ hb ▸ rfl⟩
  have hb : b₁ = b₂ := by
    simpa only [toZMod_affineHom_apply, toZMod_ofZMod, mul_zero, zero_add] using
      congrArg toZMod (DFunLike.congr_fun h (ofZMod 0))
  have ha : a₁ = a₂ := by
    have h1 : a₁ + b₂ = a₂ + b₂ := by
      simpa only [toZMod_affineHom_apply, toZMod_ofZMod, mul_one, hb] using
        congrArg toZMod (DFunLike.congr_fun h (ofZMod 1))
    exact add_right_cancel h1
  exact ⟨ha, hb⟩

/-- Every quandle endomorphism `φ : Dihedral n →◃ Dihedral n` (for arbitrary `n : ℕ`, including
`n = 0` and `n = 1`) is affine of the form `x ↦ a * x + b` with
`a = toZMod (φ (ofZMod 1)) - toZMod (φ (ofZMod 0))` and `b = toZMod (φ (ofZMod 0))`. -/
theorem eq_affineHom {n : ℕ} (φ : Dihedral n →◃ Dihedral n) :
    φ = affineHom (toZMod (φ (ofZMod 1)) - toZMod (φ (ofZMod 0))) (toZMod (φ (ofZMod 0))) := by
  let b : ZMod n := toZMod (φ (ofZMod 0))
  let a : ZMod n := toZMod (φ (ofZMod 1)) - b
  let g : ZMod n → ZMod n := fun z ↦ toZMod (φ (ofZMod z)) - b
  have hg0 : g 0 = 0 := sub_self b
  have hg1 : g 1 = a := rfl
  have hg_refl : ∀ u v : ZMod n, g (2 * u - v) = 2 * g u - g v := fun u v ↦ by
    have hact : φ (ofZMod (2 * u - v)) = φ (ofZMod u) ◃ φ (ofZMod v) := by
      rw [← ofZMod_act, φ.map_act]
    dsimp only [g]
    rw [hact, toZMod_act]
    ring
  have hg_neg : ∀ z : ZMod n, g (-z) = -g z := fun z ↦ by
    have h := hg_refl 0 z
    rw [hg0] at h
    simpa only [mul_zero, zero_sub] using h
  have hg_nat_pair : ∀ k : ℕ,
      g (k : ZMod n) = (k : ZMod n) * a ∧
        g ((k + 1 : ℕ) : ZMod n) = ((k + 1 : ℕ) : ZMod n) * a := by
    intro k
    induction k with
    | zero =>
      simp only [Nat.cast_zero, zero_add, Nat.cast_one, hg0, hg1, zero_mul, one_mul, and_self]
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      have hstep : ((k + 1 + 1 : ℕ) : ZMod n) =
          2 * ((k + 1 : ℕ) : ZMod n) - (k : ZMod n) := by
        push_cast
        ring
      rw [hstep, hg_refl, ih.2, ih.1]
      push_cast
      ring
  have hg_int : ∀ m : ℤ, g (m : ZMod n) = (m : ZMod n) * a := by
    intro m
    rcases m with k | k
    · simpa only [Int.ofNat_eq_natCast, Int.cast_natCast] using (hg_nat_pair k).1
    · have hcast : (Int.negSucc k : ZMod n) = -((k + 1 : ℕ) : ZMod n) := by push_cast; rfl
      rw [hcast, hg_neg, (hg_nat_pair k).2]
      ring
  have hg_all : ∀ z : ZMod n, g z = a * z := fun z ↦ by
    obtain ⟨m, rfl⟩ := ZMod.intCast_surjective z
    rw [hg_int m, mul_comm]
  refine DFunLike.ext _ _ fun x ↦ Dihedral.ext ?_
  have hx := hg_all (toZMod x)
  dsimp only [g] at hx
  rw [ofZMod_toZMod] at hx
  rw [toZMod_affineHom_apply]
  exact sub_eq_iff_eq_add.mp hx

/-- Complete classification equivalence `ZMod n × ZMod n ≃ (Dihedral n →◃ Dihedral n)` for every
`n : ℕ` (including `n = 0` and `n = 1`), sending `(a, b)` to `affineHom a b`. -/
def affineHomEquiv (n : ℕ) : ZMod n × ZMod n ≃ (Dihedral n →◃ Dihedral n) where
  toFun p := affineHom p.1 p.2
  invFun φ := (toZMod (φ (ofZMod 1)) - toZMod (φ (ofZMod 0)), toZMod (φ (ofZMod 0)))
  left_inv := fun ⟨a, b⟩ ↦ by
    ext <;> simp
  right_inv φ := (eq_affineHom φ).symm

/-- Forward evaluation of `affineHomEquiv n` as `affineHom`. -/
@[simp, grind =]
theorem affineHomEquiv_apply {n : ℕ} (p : ZMod n × ZMod n) :
    affineHomEquiv n p = affineHom p.1 p.2 := rfl

/-- Inverse evaluation of `affineHomEquiv n` extracting slope and intercept. -/
@[simp, grind =]
theorem affineHomEquiv_symm_apply {n : ℕ} (φ : Dihedral n →◃ Dihedral n) :
    (affineHomEquiv n).symm φ =
      (toZMod (φ (ofZMod 1)) - toZMod (φ (ofZMod 0)), toZMod (φ (ofZMod 0))) := rfl

/-- Affine quandle automorphism `x ↦ ofZMod (↑u * toZMod x + b)` of `Quandle.Dihedral n` for any
unit `u : (ZMod n)ˣ` and translation `b : ZMod n`. -/
def affineAut {n : ℕ} (u : (ZMod n)ˣ) (b : ZMod n) : Dihedral n ≃◃ Dihedral n where
  toFun := affineHom (u : ZMod n) b
  invFun := affineHom (↑u⁻¹ : ZMod n) (-(↑u⁻¹ * b))
  left_inv x := by
    have hcomp : (affineHom (↑u⁻¹ : ZMod n) (-(↑u⁻¹ * b))).comp (affineHom (u : ZMod n) b) =
        ShelfHom.id (Dihedral n) := by
      rw [affineHom_comp, Units.inv_mul, add_neg_cancel, affineHom_one_zero]
    exact DFunLike.congr_fun hcomp x
  right_inv x := by
    have hcomp : (affineHom (u : ZMod n) b).comp (affineHom (↑u⁻¹ : ZMod n) (-(↑u⁻¹ * b))) =
        ShelfHom.id (Dihedral n) := by
      have hb : (u : ZMod n) * -(↑u⁻¹ * b) + b = 0 := by
        calc (u : ZMod n) * -(↑u⁻¹ * b) + b
            = -(((u : ZMod n) * ↑u⁻¹) * b) + b := by ring
          _ = -(1 * b) + b := by rw [Units.mul_inv]
          _ = 0 := by ring
      rw [affineHom_comp, Units.mul_inv, hb, affineHom_one_zero]
    exact DFunLike.congr_fun hcomp x
  map_act' := (affineHom (u : ZMod n) b).map_act

/-- Definitional unfolding of `Quandle.Dihedral.affineAut` to `affineHom`. -/
theorem affineAut_def {n : ℕ} (u : (ZMod n)ˣ) (b : ZMod n) (x : Dihedral n) :
    affineAut u b x = affineHom (u : ZMod n) b x := rfl

/-- `ZMod n` coordinate of `affineAut u b x`. -/
@[simp, grind =]
theorem toZMod_affineAut_apply {n : ℕ} (u : (ZMod n)ˣ) (b : ZMod n) (x : Dihedral n) :
    toZMod (affineAut u b x) = (u : ZMod n) * toZMod x + b :=
  toZMod_affineHom_apply (u : ZMod n) b x

/-- Evaluation of `affineAut u b` on `ofZMod x`. -/
@[simp, grind =]
theorem affineAut_ofZMod {n : ℕ} (u : (ZMod n)ˣ) (b x : ZMod n) :
    affineAut u b (ofZMod x) = ofZMod ((u : ZMod n) * x + b) :=
  affineHom_ofZMod (u : ZMod n) b x

/-- Underlying `ShelfHom` of `affineAut u b`. -/
@[simp]
theorem toShelfHom_affineAut {n : ℕ} (u : (ZMod n)ˣ) (b : ZMod n) :
    (affineAut u b).toShelfHom = affineHom (u : ZMod n) b := rfl

/-- `affineAut 1 0` is the identity automorphism `ShelfEquiv.refl (Dihedral n)`. -/
@[simp, grind =]
theorem affineAut_one_zero {n : ℕ} :
    affineAut (1 : (ZMod n)ˣ) 0 = ShelfEquiv.refl (Dihedral n) :=
  ShelfEquiv.ext fun x ↦ DFunLike.congr_fun affineHom_one_zero x

/-- Inverse of an affine dihedral automorphism `affineAut u b`. -/
@[simp, grind =]
theorem affineAut_symm {n : ℕ} (u : (ZMod n)ˣ) (b : ZMod n) :
    (affineAut u b).symm = affineAut u⁻¹ (-(↑u⁻¹ * b)) :=
  ShelfEquiv.ext fun _ ↦ rfl

/-- Two affine dihedral automorphisms coincide iff their unit slopes and intercepts coincide. -/
@[simp, grind =]
theorem affineAut_ext_iff {n : ℕ} {u₁ u₂ : (ZMod n)ˣ} {b₁ b₂ : ZMod n} :
    affineAut u₁ b₁ = affineAut u₂ b₂ ↔ u₁ = u₂ ∧ b₁ = b₂ := by
  refine ⟨fun h ↦ ?_, fun ⟨hu, hb⟩ ↦ hu ▸ hb ▸ rfl⟩
  have hhom : affineHom (u₁ : ZMod n) b₁ = affineHom (u₂ : ZMod n) b₂ :=
    DFunLike.ext _ _ fun x ↦ DFunLike.congr_fun h x
  obtain ⟨hu, hb⟩ := affineHom_ext_iff.mp hhom
  exact ⟨Units.ext hu, hb⟩

/-- Complete classification equivalence `(ZMod n)ˣ × ZMod n ≃ (Dihedral n ≃◃ Dihedral n)` for every
`n : ℕ` (including `n = 0` and `n = 1`), sending `(u, b)` to `affineAut u b`. -/
def affineAutEquiv (n : ℕ) : (ZMod n)ˣ × ZMod n ≃ (Dihedral n ≃◃ Dihedral n) where
  toFun p := affineAut p.1 p.2
  invFun e :=
    let ab := (affineHomEquiv n).symm e.toShelfHom
    let a' := ((affineHomEquiv n).symm e.symm.toShelfHom).1
    have hmul : ab.1 * a' = 1 := by
      have hcomp : (affineHom ab.1 ab.2).comp
          (affineHom a' ((affineHomEquiv n).symm e.symm.toShelfHom).2) = affineHom 1 0 := by
        rw [show affineHom ab.1 ab.2 = e.toShelfHom from
            (affineHomEquiv n).apply_symm_apply e.toShelfHom,
          show affineHom a' ((affineHomEquiv n).symm e.symm.toShelfHom).2 = e.symm.toShelfHom from
            (affineHomEquiv n).apply_symm_apply e.symm.toShelfHom,
          affineHom_one_zero]
        exact DFunLike.ext _ _ fun x ↦ e.apply_symm_apply x
      rw [affineHom_comp, affineHom_ext_iff] at hcomp
      exact hcomp.1
    (⟨ab.1, a', hmul, mul_comm ab.1 a' ▸ hmul⟩, ab.2)
  left_inv := fun ⟨u, b⟩ ↦ by
    refine Prod.ext (Units.ext ?_) ?_
    · change ((affineHomEquiv n).symm (affineHomEquiv n (u.val, b))).1 = u.val
      exact congrArg Prod.fst ((affineHomEquiv n).symm_apply_apply (u.val, b))
    · change ((affineHomEquiv n).symm (affineHomEquiv n (u.val, b))).2 = b
      exact congrArg Prod.snd ((affineHomEquiv n).symm_apply_apply (u.val, b))
  right_inv e :=
    ShelfEquiv.ext fun x ↦ DFunLike.congr_fun ((affineHomEquiv n).apply_symm_apply e.toShelfHom) x

/-- Forward evaluation of `affineAutEquiv n` as `affineAut`. -/
@[simp, grind =]
theorem affineAutEquiv_apply {n : ℕ} (p : (ZMod n)ˣ × ZMod n) :
    affineAutEquiv n p = affineAut p.1 p.2 := rfl

/-- Underlying unit-slope value extracted by `(affineAutEquiv n).symm`. -/
@[simp, grind =]
theorem fst_val_affineAutEquiv_symm {n : ℕ} (e : Dihedral n ≃◃ Dihedral n) :
    (((affineAutEquiv n).symm e).1 : ZMod n) =
      toZMod (e (ofZMod 1)) - toZMod (e (ofZMod 0)) := rfl

/-- Intercept extracted by `(affineAutEquiv n).symm`. -/
@[simp, grind =]
theorem snd_affineAutEquiv_symm {n : ℕ} (e : Dihedral n ≃◃ Dihedral n) :
    ((affineAutEquiv n).symm e).2 = toZMod (e (ofZMod 0)) := rfl

/-- For every nonzero `n : ℕ`, the dihedral quandle `Dihedral n` has exactly `n ^ 2` quandle
endomorphisms. -/
theorem card_endomorphism (n : ℕ) [NeZero n] :
    Fintype.card (Dihedral n →◃ Dihedral n) = n ^ 2 := by
  rw [← Fintype.card_congr (affineHomEquiv n), Fintype.card_prod, ZMod.card, sq]

end AffineEndomorphisms

end Quandle.Dihedral

/-! ### Part 3: Cho--Nelson Quandle Coloring Quivers -/

namespace Quandle

/-- The Cho--Nelson quandle coloring quiver `𝒬_X^S(Q)` of a source quandle `Q` by a target quandle
`X` relative to a set `S : Set (X →◃ X)` of target endomorphisms. Its vertices are quandle
homomorphisms `Q →◃ X`. -/
@[ext]
structure ColoringQuiver (Q : Type u₁) (X : Type u₂) [Quandle Q] [Quandle X]
    (S : Set (X →◃ X)) : Type (max u₁ u₂) where
  /-- Wraps a quandle homomorphism `Q →◃ X` as a vertex of `ColoringQuiver Q X S`. -/
  ofHom ::
  /-- Underlying quandle homomorphism `Q →◃ X` of a vertex. -/
  hom : Q →◃ X

/-- Directed quiver structure on `Quandle.ColoringQuiver Q X S`: an arrow from `f` to `g` is a
quandle endomorphism `φ : X →◃ X` belonging to `S` such that `φ.comp f.hom = g.hom`. -/
instance instQuiverColoringQuiver {Q : Type u₁} {X : Type u₂} [Quandle Q] [Quandle X]
    (S : Set (X →◃ X)) : Quiver (ColoringQuiver Q X S) where
  Hom f g := {φ : X →◃ X // φ ∈ S ∧ φ.comp f.hom = g.hom}

/-- The full Cho--Nelson quandle coloring quiver `𝒬_X(Q) = ColoringQuiver Q X Set.univ`, whose
arrows from `f` to `g` are all quandle endomorphisms `φ : X →◃ X` with `φ.comp f.hom = g.hom`. -/
abbrev FullColoringQuiver (Q : Type u₁) (X : Type u₂) [Quandle Q] [Quandle X] :=
  ColoringQuiver Q X Set.univ

namespace ColoringQuiver

section BasicAPI

variable {Q : Type u₁} {X : Type u₂} [Quandle Q] [Quandle X] {S : Set (X →◃ X)}

/-- Underlying homomorphism of `ColoringQuiver.ofHom f`. -/
@[simp]
theorem hom_ofHom (f : Q →◃ X) : (ofHom f : ColoringQuiver Q X S).hom = f := rfl

/-- Eta identity `ofHom v.hom = v` for vertices of `ColoringQuiver Q X S`. -/
@[simp]
theorem ofHom_hom (v : ColoringQuiver Q X S) : (ofHom v.hom : ColoringQuiver Q X S) = v := rfl

variable (Q X S) in
/-- Canonical bijection between vertices of `ColoringQuiver Q X S` and `Q →◃ X`. -/
def equivHom : ColoringQuiver Q X S ≃ (Q →◃ X) where
  toFun := hom
  invFun := ofHom
  left_inv _ := rfl
  right_inv _ := rfl

/-- Forward evaluation of `ColoringQuiver.equivHom`. -/
@[simp, grind =]
theorem equivHom_apply (v : ColoringQuiver Q X S) : equivHom Q X S v = v.hom := rfl

/-- Inverse evaluation of `ColoringQuiver.equivHom`. -/
@[simp, grind =]
theorem equivHom_symm_apply (f : Q →◃ X) : (equivHom Q X S).symm f = ofHom f := rfl

/-- `ColoringQuiver Q X S` is nonempty whenever `X` is nonempty (via constant colorings). -/
instance instNonempty [h : Nonempty X] : Nonempty (ColoringQuiver Q X S) :=
  h.map fun x ↦ ofHom (constHom Q X x)

/-- `ColoringQuiver Q X S` is inhabited whenever `X` is inhabited. -/
instance instInhabited [Inhabited X] : Inhabited (ColoringQuiver Q X S) :=
  ⟨ofHom (constHom Q X default)⟩

/-- `ColoringQuiver Q X S` has nontrivial vertex set whenever `Q` is nonempty and `X` is
nontrivial. -/
instance instNontrivial [Nonempty Q] [Nontrivial X] : Nontrivial (ColoringQuiver Q X S) :=
  ((equivHom Q X S).symm.injective.comp (constHom_injective Q X)).nontrivial

/-- `ColoringQuiver Q X S` is finite whenever `Q →◃ X` is finite. -/
instance instFinite [Finite (Q →◃ X)] : Finite (ColoringQuiver Q X S) :=
  Finite.of_equiv (Q →◃ X) (equivHom Q X S).symm

/-- `ColoringQuiver Q X S` carries a canonical `Fintype` structure whenever `Q →◃ X` does. -/
instance instFintype [Fintype (Q →◃ X)] : Fintype (ColoringQuiver Q X S) :=
  Fintype.ofEquiv (Q →◃ X) (equivHom Q X S).symm

/-- `ColoringQuiver Q X S` has decidable vertex equality whenever `Q →◃ X` does. -/
instance instDecidableEq [DecidableEq (Q →◃ X)] : DecidableEq (ColoringQuiver Q X S) :=
  (equivHom Q X S).decidableEq

/-- The vertex cardinality of `ColoringQuiver Q X S` equals `Fintype.card (Q →◃ X)`. -/
@[simp, grind =]
theorem card_vertex [Fintype (Q →◃ X)] :
    Fintype.card (ColoringQuiver Q X S) = Fintype.card (Q →◃ X) :=
  Fintype.card_congr (equivHom Q X S)

/-- Canonical equivalence identifying arrows `f ⟶ g` in `ColoringQuiver Q X S` with target
endomorphisms `φ : X →◃ X` in `S` satisfying `φ.comp f.hom = g.hom`. -/
def homEquiv (f g : ColoringQuiver Q X S) :
    (f ⟶ g) ≃ {φ : X →◃ X // φ ∈ S ∧ φ.comp f.hom = g.hom} :=
  Equiv.refl _

/-- Constructs an arrow `f ⟶ g` in `ColoringQuiver Q X S` from `φ ∈ S` with
`φ.comp f.hom = g.hom`. -/
def homOf {f g : ColoringQuiver Q X S} (φ : X →◃ X) (hS : φ ∈ S)
    (hcomp : φ.comp f.hom = g.hom) : f ⟶ g :=
  ⟨φ, hS, hcomp⟩

/-- Extracts the underlying target endomorphism `X →◃ X` of an arrow `e : f ⟶ g`. -/
def arrowEndo {f g : ColoringQuiver Q X S} (e : f ⟶ g) : X →◃ X :=
  (homEquiv f g e).1

/-- Membership `arrowEndo e ∈ S` for an arrow `e : f ⟶ g` in `ColoringQuiver Q X S`. -/
theorem arrowEndo_mem {f g : ColoringQuiver Q X S} (e : f ⟶ g) : arrowEndo e ∈ S :=
  (homEquiv f g e).2.1

/-- Commutation law `(arrowEndo e).comp f.hom = g.hom` for an arrow `e : f ⟶ g`. -/
@[simp, grind =]
theorem arrowEndo_comp {f g : ColoringQuiver Q X S} (e : f ⟶ g) :
    (arrowEndo e).comp f.hom = g.hom :=
  (homEquiv f g e).2.2

/-- Underlying endomorphism of `ColoringQuiver.homOf φ hS hcomp`. -/
@[simp, grind =]
theorem arrowEndo_homOf {f g : ColoringQuiver Q X S} (φ : X →◃ X) (hS : φ ∈ S)
    (hcomp : φ.comp f.hom = g.hom) : arrowEndo (homOf φ hS hcomp) = φ := rfl

/-- Underlying endomorphism of `ColoringQuiver.homEquiv f g e`. -/
@[simp, grind =]
theorem coe_homEquiv_apply {f g : ColoringQuiver Q X S} (e : f ⟶ g) :
    ((homEquiv f g e : {φ : X →◃ X // φ ∈ S ∧ φ.comp f.hom = g.hom}) : X →◃ X) = arrowEndo e := rfl

/-- Inverse evaluation of `ColoringQuiver.homEquiv f g` as `ColoringQuiver.homOf`. -/
@[simp, grind =]
theorem homEquiv_symm_apply {f g : ColoringQuiver Q X S}
    (φ : {φ : X →◃ X // φ ∈ S ∧ φ.comp f.hom = g.hom}) :
    (homEquiv f g).symm φ = homOf φ.1 φ.2.1 φ.2.2 := rfl

/-- Two arrows `f ⟶ g` in `ColoringQuiver Q X S` are equal iff their underlying target
endomorphisms coincide. -/
@[ext]
theorem hom_ext {f g : ColoringQuiver Q X S} {e₁ e₂ : f ⟶ g}
    (h : arrowEndo e₁ = arrowEndo e₂) : e₁ = e₂ :=
  Subtype.ext h

/-- Each hom-type `f ⟶ g` in `ColoringQuiver Q X S` is finite whenever `X →◃ X` is finite. -/
instance instFiniteHom [Finite (X →◃ X)] (f g : ColoringQuiver Q X S) : Finite (f ⟶ g) :=
  Finite.of_equiv _ (homEquiv f g).symm

/-- Each hom-type `f ⟶ g` in `ColoringQuiver Q X S` has decidable equality whenever `X →◃ X`
does. -/
instance instDecidableEqHom [DecidableEq (X →◃ X)] (f g : ColoringQuiver Q X S) :
    DecidableEq (f ⟶ g) :=
  (homEquiv f g).decidableEq

/-- Each hom-type `f ⟶ g` in `ColoringQuiver Q X S` carries a canonical `Fintype` structure when
`X →◃ X` is a `Fintype`, membership in `S` is decidable, and `Q →◃ X` has decidable equality. -/
instance instFintypeHom [Fintype (X →◃ X)] [DecidablePred (· ∈ S)] [DecidableEq (Q →◃ X)]
    (f g : ColoringQuiver Q X S) : Fintype (f ⟶ g) :=
  Fintype.ofEquiv _ (homEquiv f g).symm

end BasicAPI

section Congruence

/-- Quiver isomorphism invariance of `ColoringQuiver Q X S` in the source quandle `Q`: any quandle
isomorphism `eQ : Q₁ ≃◃ Q₂` induces a quiver isomorphism
`Quiver.Equiv (ColoringQuiver Q₁ X S) (ColoringQuiver Q₂ X S)`. -/
def congrLeft {Q₁ : Type u₁} {Q₂ : Type v₁} {X : Type u₂} [Quandle Q₁] [Quandle Q₂] [Quandle X]
    (eQ : Q₁ ≃◃ Q₂) (S : Set (X →◃ X)) :
    Quiver.Equiv (ColoringQuiver Q₁ X S) (ColoringQuiver Q₂ X S) where
  objEquiv :=
    { toFun := fun f ↦ ofHom (f.hom.comp eQ.symm.toShelfHom)
      invFun := fun g ↦ ofHom (g.hom.comp eQ.toShelfHom)
      left_inv := fun f ↦ by ext x; simp
      right_inv := fun g ↦ by ext y; simp }
  homEquiv {f g} :=
    { toFun := fun e ↦
        ⟨e.1, e.2.1, by
          change e.1.comp (f.hom.comp eQ.symm.toShelfHom) = g.hom.comp eQ.symm.toShelfHom
          rw [← ShelfHom.comp_assoc, e.2.2]⟩
      invFun := fun e' ↦
        ⟨e'.1, e'.2.1, DFunLike.ext _ _ fun x ↦ by
          have hx : e'.1 ((f.hom.comp eQ.symm.toShelfHom) (eQ x)) =
              (g.hom.comp eQ.symm.toShelfHom) (eQ x) :=
            DFunLike.congr_fun e'.2.2 (eQ x)
          simpa only [ShelfHom.comp_apply, ShelfEquiv.coe_toShelfHom,
            ShelfEquiv.symm_apply_apply] using hx⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- Vertex action of `ColoringQuiver.congrLeft eQ S`. -/
@[simp, grind =]
theorem congrLeft_objEquiv_hom {Q₁ : Type u₁} {Q₂ : Type v₁} {X : Type u₂}
    [Quandle Q₁] [Quandle Q₂] [Quandle X] (eQ : Q₁ ≃◃ Q₂) (S : Set (X →◃ X))
    (f : ColoringQuiver Q₁ X S) :
    ((congrLeft eQ S).objEquiv f).hom = f.hom.comp eQ.symm.toShelfHom := rfl

/-- `ColoringQuiver.congrLeft eQ S` preserves the underlying target endomorphism of each arrow. -/
@[simp, grind =]
theorem arrowEndo_congrLeft_homEquiv {Q₁ : Type u₁} {Q₂ : Type v₁} {X : Type u₂}
    [Quandle Q₁] [Quandle Q₂] [Quandle X] (eQ : Q₁ ≃◃ Q₂) (S : Set (X →◃ X))
    {f g : ColoringQuiver Q₁ X S} (e : f ⟶ g) :
    arrowEndo ((congrLeft eQ S).homEquiv e) = arrowEndo e := rfl

end Congruence

end ColoringQuiver

namespace FullColoringQuiver

/-- Canonical equivalence identifying arrows `f ⟶ g` in `FullColoringQuiver Q X` with all quandle
endomorphisms `φ : X →◃ X` satisfying `φ.comp f.hom = g.hom`. -/
def homEquiv {Q : Type u₁} {X : Type u₂} [Quandle Q] [Quandle X]
    (f g : FullColoringQuiver Q X) :
    (f ⟶ g) ≃ {φ : X →◃ X // φ.comp f.hom = g.hom} where
  toFun e := ⟨e.1, e.2.2⟩
  invFun φ := ⟨φ.1, Set.mem_univ φ.1, φ.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Underlying endomorphism of `FullColoringQuiver.homEquiv f g e`. -/
@[simp, grind =]
theorem coe_homEquiv_apply {Q : Type u₁} {X : Type u₂} [Quandle Q] [Quandle X]
    {f g : FullColoringQuiver Q X} (e : f ⟶ g) :
    ((homEquiv f g e : {φ : X →◃ X // φ.comp f.hom = g.hom}) : X →◃ X) =
      ColoringQuiver.arrowEndo e := rfl

/-- Inverse evaluation of `FullColoringQuiver.homEquiv f g` as `ColoringQuiver.homOf`. -/
@[simp, grind =]
theorem homEquiv_symm_apply {Q : Type u₁} {X : Type u₂} [Quandle Q] [Quandle X]
    {f g : FullColoringQuiver Q X} (φ : {φ : X →◃ X // φ.comp f.hom = g.hom}) :
    (homEquiv f g).symm φ = ColoringQuiver.homOf φ.1 (Set.mem_univ φ.1) φ.2 := rfl

/-- Simultaneous quiver isomorphism invariance of `FullColoringQuiver Q X` under quandle
isomorphisms `eQ : Q₁ ≃◃ Q₂` and `eX : X₁ ≃◃ X₂`. -/
def congr {Q₁ : Type u₁} {Q₂ : Type v₁} {X₁ : Type u₂} {X₂ : Type v₂}
    [Quandle Q₁] [Quandle Q₂] [Quandle X₁] [Quandle X₂]
    (eQ : Q₁ ≃◃ Q₂) (eX : X₁ ≃◃ X₂) :
    Quiver.Equiv (FullColoringQuiver Q₁ X₁) (FullColoringQuiver Q₂ X₂) where
  objEquiv :=
    { toFun := fun f ↦ ColoringQuiver.ofHom (eX.toShelfHom.comp (f.hom.comp eQ.symm.toShelfHom))
      invFun := fun g ↦ ColoringQuiver.ofHom (eX.symm.toShelfHom.comp (g.hom.comp eQ.toShelfHom))
      left_inv := fun f ↦ by ext x; simp
      right_inv := fun g ↦ by ext y; simp }
  homEquiv {f g} :=
    { toFun := fun e ↦
        ⟨eX.toShelfHom.comp (e.1.comp eX.symm.toShelfHom), Set.mem_univ _,
          DFunLike.ext _ _ fun y ↦ by
            change eX (e.1 (eX.symm (eX (f.hom (eQ.symm y))))) = eX (g.hom (eQ.symm y))
            rw [ShelfEquiv.symm_apply_apply]
            exact congrArg eX (DFunLike.congr_fun e.2.2 (eQ.symm y))⟩
      invFun := fun e' ↦
        ⟨eX.symm.toShelfHom.comp (e'.1.comp eX.toShelfHom), Set.mem_univ _,
          DFunLike.ext _ _ fun x ↦ by
            have hx : e'.1 (eX (f.hom (eQ.symm (eQ x)))) = eX (g.hom (eQ.symm (eQ x))) :=
              DFunLike.congr_fun e'.2.2 (eQ x)
            rw [ShelfEquiv.symm_apply_apply] at hx
            change eX.symm (e'.1 (eX (f.hom x))) = g.hom x
            rw [hx, ShelfEquiv.symm_apply_apply]⟩
      left_inv := fun e ↦ Subtype.ext <| DFunLike.ext _ _ fun x ↦ by simp
      right_inv := fun e' ↦ Subtype.ext <| DFunLike.ext _ _ fun y ↦ by simp }

/-- Vertex action of `FullColoringQuiver.congr eQ eX`. -/
@[simp, grind =]
theorem congr_objEquiv_hom {Q₁ : Type u₁} {Q₂ : Type v₁} {X₁ : Type u₂} {X₂ : Type v₂}
    [Quandle Q₁] [Quandle Q₂] [Quandle X₁] [Quandle X₂]
    (eQ : Q₁ ≃◃ Q₂) (eX : X₁ ≃◃ X₂) (f : FullColoringQuiver Q₁ X₁) :
    ((congr eQ eX).objEquiv f).hom = eX.toShelfHom.comp (f.hom.comp eQ.symm.toShelfHom) := rfl

end FullColoringQuiver

/-! ### Constant Colorings and Dihedral Constant-Coloring Arrows -/

section ConstantColorings

/-- A shelf homomorphism `f : S →◃ Q` into a quandle `Q` is constant (trivial coloring) if it
equals `Quandle.constHom S Q x` for some `x : Q`. -/
def IsConstantHom {S Q : Type*} [Shelf S] [Quandle Q] (f : S →◃ Q) : Prop :=
  ∃ x : Q, f = constHom S Q x

/-- Definitional unfolding of `Quandle.IsConstantHom`. -/
theorem isConstantHom_def {S Q : Type*} [Shelf S] [Quandle Q] (f : S →◃ Q) :
    IsConstantHom f = (∃ x : Q, f = constHom S Q x) := rfl

/-- Characterization of `Quandle.IsConstantHom f` as `∃ x, f = constHom S Q x`. -/
@[grind =]
theorem isConstantHom_iff {S Q : Type*} [Shelf S] [Quandle Q] {f : S →◃ Q} :
    IsConstantHom f ↔ ∃ x : Q, f = constHom S Q x := Iff.rfl

/-- Every `Quandle.constHom S Q x` satisfies `Quandle.IsConstantHom`. -/
@[simp]
theorem isConstantHom_constHom {S Q : Type*} [Shelf S] [Quandle Q] (x : Q) :
    IsConstantHom (constHom S Q x) :=
  ⟨x, rfl⟩

/-- Postcomposing a constant shelf homomorphism `f : S →◃ Q₁` with any `φ : Q₁ →◃ Q₂` yields a
constant shelf homomorphism. -/
theorem IsConstantHom.comp_left {S Q₁ Q₂ : Type*} [Shelf S] [Quandle Q₁] [Quandle Q₂]
    {f : S →◃ Q₁} (hf : IsConstantHom f) (φ : Q₁ →◃ Q₂) :
    IsConstantHom (φ.comp f) := by
  obtain ⟨x, rfl⟩ := hf
  exact ⟨φ x, DFunLike.ext _ _ fun _ ↦ rfl⟩

/-- No arrow in `ColoringQuiver Q X S` can go from a constant coloring `f` to a non-constant
coloring `g`. -/
theorem ColoringQuiver.isEmpty_hom_of_isConstantHom_of_not_isConstantHom
    {Q : Type u₁} {X : Type u₂} [Quandle Q] [Quandle X] {S : Set (X →◃ X)}
    {f g : ColoringQuiver Q X S} (hf : IsConstantHom f.hom) (hg : ¬ IsConstantHom g.hom) :
    IsEmpty (f ⟶ g) :=
  ⟨fun e ↦ hg (e.2.2 ▸ hf.comp_left e.1)⟩

namespace FullColoringQuiver

/-- For any nonempty quandle `Q`, any `n : ℕ` (including `n = 0` and `n = 1`), and any pair of
colors `x y : Dihedral n`, arrows in `FullColoringQuiver Q (Dihedral n)` from the constant coloring
at `x` to the constant coloring at `y` correspond bijectively to slopes `a : ZMod n` via
`a ↦ Dihedral.affineHom a (Dihedral.toZMod y - a * Dihedral.toZMod x)`. -/
def dihedralConstHomEquiv (Q : Type u₁) [Quandle Q] [Nonempty Q] {n : ℕ}
    (x y : Dihedral n) :
    (ColoringQuiver.ofHom (constHom Q (Dihedral n) x) ⟶
      (ColoringQuiver.ofHom (constHom Q (Dihedral n) y) : FullColoringQuiver Q (Dihedral n))) ≃
      ZMod n where
  toFun e := ((Dihedral.affineHomEquiv n).symm e.1).1
  invFun a :=
    ⟨Dihedral.affineHom a (Dihedral.toZMod y - a * Dihedral.toZMod x), Set.mem_univ _,
      DFunLike.ext _ _ fun _ ↦ Dihedral.ext <| by
        simp only [ShelfHom.comp_apply, constHom_apply, Dihedral.toZMod_affineHom_apply]
        ring⟩
  left_inv e := by
    obtain ⟨q₀⟩ := ‹Nonempty Q›
    let ab := (Dihedral.affineHomEquiv n).symm e.1
    have hφ : Dihedral.affineHom ab.1 ab.2 = e.1 :=
      (Dihedral.affineHomEquiv n).apply_symm_apply e.1
    have heval : Dihedral.toZMod (Dihedral.affineHom ab.1 ab.2 x) = Dihedral.toZMod y := by
      rw [hφ]
      simpa only [ColoringQuiver.hom_ofHom, ShelfHom.comp_apply, constHom_apply] using
        congrArg Dihedral.toZMod (DFunLike.congr_fun e.2.2 q₀)
    rw [Dihedral.toZMod_affineHom_apply] at heval
    have hb : Dihedral.toZMod y - ab.1 * Dihedral.toZMod x = ab.2 := by
      rw [← heval]
      ring
    refine Subtype.ext ?_
    change Dihedral.affineHom ab.1 (Dihedral.toZMod y - ab.1 * Dihedral.toZMod x) = e.1
    rw [hb, hφ]
  right_inv a :=
    congrArg Prod.fst
      ((Dihedral.affineHomEquiv n).symm_apply_apply
        (a, Dihedral.toZMod y - a * Dihedral.toZMod x))

/-- Forward evaluation of `dihedralConstHomEquiv Q x y` extracting the affine slope. -/
@[simp, grind =]
theorem dihedralConstHomEquiv_apply {Q : Type u₁} [Quandle Q] [Nonempty Q] {n : ℕ}
    (x y : Dihedral n)
    (e : ColoringQuiver.ofHom (constHom Q (Dihedral n) x) ⟶
      (ColoringQuiver.ofHom (constHom Q (Dihedral n) y) : FullColoringQuiver Q (Dihedral n))) :
    dihedralConstHomEquiv Q x y e =
      Dihedral.toZMod (ColoringQuiver.arrowEndo e (Dihedral.ofZMod 1)) -
        Dihedral.toZMod (ColoringQuiver.arrowEndo e (Dihedral.ofZMod 0)) := rfl

/-- Underlying dihedral endomorphism of `(dihedralConstHomEquiv Q x y).symm a`. -/
@[simp, grind =]
theorem arrowEndo_dihedralConstHomEquiv_symm {Q : Type u₁} [Quandle Q] [Nonempty Q] {n : ℕ}
    (x y : Dihedral n) (a : ZMod n) :
    ColoringQuiver.arrowEndo ((dihedralConstHomEquiv Q x y).symm a) =
      Dihedral.affineHom a (Dihedral.toZMod y - a * Dihedral.toZMod x) := rfl

/-- Between any two constant colorings of a finite nonempty quandle `Q` by `Dihedral n` (`n ≠ 0`),
there are exactly `n` arrows in `FullColoringQuiver Q (Dihedral n)`. -/
@[simp]
theorem card_dihedralConstHom (Q : Type u₁) [Quandle Q] [Fintype Q] [Nonempty Q]
    (n : ℕ) [NeZero n] (x y : Dihedral n) :
    Fintype.card
      (ColoringQuiver.ofHom (constHom Q (Dihedral n) x) ⟶
        (ColoringQuiver.ofHom (constHom Q (Dihedral n) y) : FullColoringQuiver Q (Dihedral n))) =
      n := by
  rw [Fintype.card_congr (dihedralConstHomEquiv Q x y), ZMod.card]

/-- Concrete witness on `FullColoringQuiver (Dihedral 3) (Dihedral 3)`: the full coloring quiver of
`R₃` by `R₃` is a nontrivial finite quiver with `9` vertices. -/
theorem card_vertex_dihedral_three :
    Fintype.card (FullColoringQuiver (Dihedral 3) (Dihedral 3)) = 9 := by
  rw [ColoringQuiver.card_vertex, Dihedral.card_endomorphism]
  decide

end FullColoringQuiver

end ConstantColorings

end Quandle

end
