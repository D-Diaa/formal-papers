module

public import PaperLib.AlgebraicGeometry.MotivicIntegrationLogarithmic.LogMonoid.Basic

import Mathlib.Algebra.BigOperators.Pi

/-!
# Characteristic Sharpening Quotient and Tropical Weight Duality

This module constructs the characteristic sharpening quotient `P̅ = P ⧸ Pˣ`
(`AddCommMonoid.unitCon`, `AddCommMonoid.CharacteristicMonoid`, `AddCommMonoid.toCharacteristic`)
for any additive commutative monoid `P`, proves its functoriality
(`AddCommMonoid.CharacteristicMonoid.map`), its adjoint universal property into sharp monoids
(`AddCommMonoid.CharacteristicMonoid.liftEquiv`), its canonical isomorphism on sharp monoids
(`AddCommMonoid.CharacteristicMonoid.ofSharpEquiv`), and inheritance of `IsCancelAdd`,
`AddMonoid.FG`, `IsFine`, `IsSaturated`, and `IsFS` under sharpening. It also proves that
`toCharacteristic P` is a local homomorphism (`AddMonoidHom.isLocalHom_toCharacteristic`) and
establishes coordinate-weight duality on `Fin r → ℕ` (`AddMonoidHom.finNatWeightEquiv`) together
with the interior tropical cone characterization
(`AddMonoidHom.isLocalHom_finNatWeightEquiv_symm_iff`).

## Main declarations

- `AddCommMonoid.unitCon`, `AddCommMonoid.CharacteristicMonoid`, `AddCommMonoid.toCharacteristic`,
  `AddCommMonoid.toCharacteristic_eq_iff`, `AddCommMonoid.toCharacteristic_eq_zero_iff`:
  sharpening congruence and quotient `P ⧸ Pˣ`.
- `AddCommMonoid.CharacteristicMonoid.map`, `AddCommMonoid.CharacteristicMonoid.liftEquiv`,
  `AddCommMonoid.CharacteristicMonoid.ofSharpEquiv`,
  `AddCommMonoid.isSharp_iff_bijective_toCharacteristic`: functoriality, universal property into
  sharp monoids, and sharpness characterization.
- `AddCommMonoid.instIsSharpCharacteristicMonoid`,
  `AddCommMonoid.instSubsingletonCharacteristicMonoidOfAddCommGroup`,
  `AddCommMonoid.nontrivial_characteristicMonoid_nat`,
  `AddCommMonoid.instIsCancelAddCharacteristicMonoid`,
  `AddCommMonoid.instFGCharacteristicMonoid`, `AddCommMonoid.instIsFineCharacteristicMonoid`,
  `AddCommMonoid.instIsSaturatedCharacteristicMonoid`,
  `AddCommMonoid.instIsFSCharacteristicMonoid`: structural inheritance under sharpening.
- `AddMonoidHom.isLocalHom_toCharacteristic`, `AddMonoidHom.finNatWeightEquiv`,
  `AddMonoidHom.isLocalHom_finNatWeightEquiv_symm_iff`,
  `AddMonoidHom.isLocalHom_iff_finNatWeightEquiv_pos`: locality of sharpening and coordinate-weight
  duality on `Fin r → ℕ`.
-/

@[expose] public section

namespace AddCommMonoid

section CharacteristicMonoid

/-- The additive congruence relation on an additive commutative monoid `P` identifying `x` and `y`
when `x + u = y` for some additive unit `u : AddUnits P`. -/
def unitCon (P : Type*) [AddCommMonoid P] : AddCon P where
  r x y := ∃ u : AddUnits P, x + (u : P) = y
  iseqv := {
    refl x := ⟨0, add_zero x⟩
    symm := by
      rintro x y ⟨u, rfl⟩
      exact ⟨-u, by rw [add_assoc, AddUnits.add_neg, add_zero]⟩
    trans := by
      rintro x y z ⟨u, rfl⟩ ⟨v, rfl⟩
      exact ⟨u + v, by rw [add_assoc, AddUnits.val_add]⟩
  }
  add' := by
    rintro w x y z ⟨u, rfl⟩ ⟨v, rfl⟩
    refine ⟨u + v, ?_⟩
    rw [AddUnits.val_add]
    ac_rfl

/-- Unfolding characterization of `AddCommMonoid.unitCon`: two elements are related iff they differ
by an additive unit. -/
@[grind =]
theorem unitCon_rel {P : Type*} [AddCommMonoid P] {x y : P} :
    unitCon P x y ↔ ∃ u : AddUnits P, x + (u : P) = y := Iff.rfl

/-- The *characteristic monoid* (or *sharpening*) `P̅ = P ⧸ Pˣ` of an additive commutative monoid
`P`, defined as the quotient `(unitCon P).Quotient` modulo additive units. -/
def CharacteristicMonoid (P : Type*) [AddCommMonoid P] : Type _ := (unitCon P).Quotient

/-- Additive commutative monoid structure on `CharacteristicMonoid P` inherited from the quotient by
`unitCon P`. -/
instance instAddCommMonoidCharacteristicMonoid (P : Type*) [AddCommMonoid P] :
    AddCommMonoid (CharacteristicMonoid P) :=
  inferInstanceAs (AddCommMonoid (unitCon P).Quotient)

/-- The canonical sharpening quotient homomorphism `P →+ CharacteristicMonoid P`. -/
def toCharacteristic (P : Type*) [AddCommMonoid P] : P →+ CharacteristicMonoid P := (unitCon P).mk'

/-- Definitional unfolding of `AddCommMonoid.toCharacteristic`. -/
theorem toCharacteristic_def (P : Type*) [AddCommMonoid P] :
    toCharacteristic P = (unitCon P).mk' := rfl

variable {P Q R : Type*} [AddCommMonoid P] [AddCommMonoid Q] [AddCommMonoid R]

/-- The sharpening map `toCharacteristic P : P →+ CharacteristicMonoid P` is surjective. -/
theorem toCharacteristic_surjective : Function.Surjective (toCharacteristic P) :=
  AddCon.mk'_surjective

/-- Two elements of `P` have equal images in `CharacteristicMonoid P` if and only if they differ by
an additive unit of `P`. -/
theorem toCharacteristic_eq_iff {x y : P} :
    toCharacteristic P x = toCharacteristic P y ↔ ∃ u : AddUnits P, x + (u : P) = y :=
  (unitCon P).eq

/-- An element `x : P` maps to `0` in `CharacteristicMonoid P` if and only if `x` is an additive
unit of `P`. -/
@[simp, grind =]
theorem toCharacteristic_eq_zero_iff {x : P} :
    toCharacteristic P x = 0 ↔ IsAddUnit x := by
  rw [← map_zero (toCharacteristic P), toCharacteristic_eq_iff]
  refine ⟨fun ⟨u, hu⟩ ↦ .of_add_eq_zero (u : P) hu, fun ⟨u, hu⟩ ↦ ⟨-u, ?_⟩⟩
  rw [← hu, AddUnits.add_neg]

/-- Every additive unit `u : AddUnits P` maps to `0` in `CharacteristicMonoid P`. -/
@[simp]
theorem toCharacteristic_addUnit (u : AddUnits P) : toCharacteristic P (u : P) = 0 :=
  toCharacteristic_eq_zero_iff.mpr u.isAddUnit

/-- The characteristic monoid `CharacteristicMonoid P` is always sharp. -/
instance instIsSharpCharacteristicMonoid : AddMonoid.IsSharp (CharacteristicMonoid P) where
  eq_zero_of_isAddUnit {a} ha := by
    obtain ⟨x, rfl⟩ := toCharacteristic_surjective a
    obtain ⟨b, hb⟩ := ha.exists_neg
    obtain ⟨y, rfl⟩ := toCharacteristic_surjective b
    rw [← map_add, toCharacteristic_eq_zero_iff] at hb
    exact toCharacteristic_eq_zero_iff.mpr (isAddUnit_of_add_isAddUnit_left hb)

namespace CharacteristicMonoid

/-- Two additive homomorphisms out of `CharacteristicMonoid P` are equal iff their precompositions
with `toCharacteristic P` agree. -/
@[ext]
theorem hom_ext {M : Type*} [AddZeroClass M]
    {f g : CharacteristicMonoid P →+ M}
    (h : f.comp (toCharacteristic P) = g.comp (toCharacteristic P)) : f = g :=
  AddCon.hom_ext h

/-- Functoriality of the characteristic monoid: an additive monoid homomorphism `f : P →+ Q`
descends to `CharacteristicMonoid.map f : CharacteristicMonoid P →+ CharacteristicMonoid Q`. -/
def map (f : P →+ Q) : CharacteristicMonoid P →+ CharacteristicMonoid Q :=
  (unitCon P).lift ((toCharacteristic Q).comp f) fun x y ⟨u, hu⟩ ↦ by
    change toCharacteristic Q (f x) = toCharacteristic Q (f y)
    rw [← hu, map_add, map_add, toCharacteristic_eq_zero_iff.mpr (u.isAddUnit.map f), add_zero]

/-- `CharacteristicMonoid.map f` commutes with `toCharacteristic` on elements of `P`. -/
@[simp, grind =]
theorem map_toCharacteristic (f : P →+ Q) (x : P) :
    map f (toCharacteristic P x) = toCharacteristic Q (f x) := rfl

/-- `CharacteristicMonoid.map` in homomorphism composition form with `toCharacteristic`. -/
@[simp]
theorem map_comp_toCharacteristic (f : P →+ Q) :
    (map f).comp (toCharacteristic P) = (toCharacteristic Q).comp f :=
  AddMonoidHom.ext (map_toCharacteristic f)

/-- `CharacteristicMonoid.map` preserves identity homomorphisms. -/
@[simp]
theorem map_id : map (AddMonoidHom.id P) = AddMonoidHom.id (CharacteristicMonoid P) := by ext; rfl

/-- `CharacteristicMonoid.map` preserves composition of additive monoid homomorphisms. -/
@[simp]
theorem map_comp (g : Q →+ R) (f : P →+ Q) : map (g.comp f) = (map g).comp (map f) := by ext; rfl

/-- **Universal property of sharpening into sharp monoids**: when `Q` is a sharp additive
commutative monoid, precomposition with `toCharacteristic P : P →+ CharacteristicMonoid P` gives an
additive equivalence `(CharacteristicMonoid P →+ Q) ≃+ (P →+ Q)`. -/
def liftEquiv [AddMonoid.IsSharp Q] :
    (CharacteristicMonoid P →+ Q) ≃+ (P →+ Q) where
  toFun g := g.comp (toCharacteristic P)
  invFun f := (unitCon P).lift f fun x y ⟨u, hu⟩ ↦ by
    change f x = f y
    rw [← hu, map_add, AddMonoid.IsSharp.eq_zero_of_isAddUnit (u.isAddUnit.map f), add_zero]
  left_inv _ := by ext; rfl
  right_inv _ := by ext; rfl
  map_add' _ _ := by ext; rfl

/-- Applying `CharacteristicMonoid.liftEquiv` precomposes with `toCharacteristic P`. -/
@[simp]
theorem liftEquiv_apply [AddMonoid.IsSharp Q] (g : CharacteristicMonoid P →+ Q) :
    liftEquiv g = g.comp (toCharacteristic P) := rfl

/-- Pointwise evaluation of `CharacteristicMonoid.liftEquiv.symm` on `toCharacteristic P x`. -/
@[simp, grind =]
theorem liftEquiv_symm_apply_toCharacteristic [AddMonoid.IsSharp Q] (f : P →+ Q) (x : P) :
    (liftEquiv.symm f) (toCharacteristic P x) = f x := rfl

/-- Composing `CharacteristicMonoid.liftEquiv.symm f` with `toCharacteristic P` recovers `f`. -/
@[simp]
theorem liftEquiv_symm_comp_toCharacteristic [AddMonoid.IsSharp Q] (f : P →+ Q) :
    (liftEquiv.symm f).comp (toCharacteristic P) = f :=
  AddMonoidHom.ext (liftEquiv_symm_apply_toCharacteristic f)

/-- When `P` is already sharp, `toCharacteristic P` upgrades to an explicit additive isomorphism
`P ≃+ CharacteristicMonoid P` with inverse induced by `AddMonoidHom.id P`. -/
def ofSharpEquiv [AddMonoid.IsSharp P] : P ≃+ CharacteristicMonoid P where
  toFun := toCharacteristic P
  invFun := liftEquiv.symm (AddMonoidHom.id P)
  left_inv x := rfl
  right_inv q := by
    obtain ⟨x, rfl⟩ := toCharacteristic_surjective q
    rfl
  map_add' := map_add (toCharacteristic P)

/-- Forward evaluation of `CharacteristicMonoid.ofSharpEquiv` is `toCharacteristic P`. -/
@[simp]
theorem ofSharpEquiv_apply [AddMonoid.IsSharp P] (x : P) :
    ofSharpEquiv x = toCharacteristic P x := rfl

/-- Inverse evaluation of `CharacteristicMonoid.ofSharpEquiv` on `toCharacteristic P x` is `x`. -/
@[simp]
theorem ofSharpEquiv_symm_toCharacteristic [AddMonoid.IsSharp P] (x : P) :
    ofSharpEquiv.symm (toCharacteristic P x) = x := rfl

end CharacteristicMonoid

/-- An additive commutative monoid `P` is sharp if and only if the sharpening quotient map
`toCharacteristic P : P →+ CharacteristicMonoid P` is bijective. -/
theorem isSharp_iff_bijective_toCharacteristic :
    AddMonoid.IsSharp P ↔ Function.Bijective (toCharacteristic P) := by
  refine ⟨fun _ ↦ CharacteristicMonoid.ofSharpEquiv.bijective, fun hbij ↦ ⟨fun ha ↦ ?_⟩⟩
  apply hbij.1
  rw [map_zero, toCharacteristic_eq_zero_iff]
  exact ha

/-- The characteristic monoid of any additive commutative group `G` is a subsingleton. -/
instance instSubsingletonCharacteristicMonoidOfAddCommGroup {G : Type*} [AddCommGroup G] :
    Subsingleton (CharacteristicMonoid G) := by
  refine Subsingleton.intro fun a b ↦ ?_
  obtain ⟨x, rfl⟩ := toCharacteristic_surjective a
  obtain ⟨y, rfl⟩ := toCharacteristic_surjective b
  have hx : toCharacteristic G x = 0 :=
    toCharacteristic_eq_zero_iff.mpr ⟨⟨x, -x, add_neg_cancel x, neg_add_cancel x⟩, rfl⟩
  have hy : toCharacteristic G y = 0 :=
    toCharacteristic_eq_zero_iff.mpr ⟨⟨y, -y, add_neg_cancel y, neg_add_cancel y⟩, rfl⟩
  exact hx.trans hy.symm

/-- Positive nontriviality witness: the characteristic monoid of `ℕ` is nontrivial, complementing
`instSubsingletonCharacteristicMonoidOfAddCommGroup`. -/
theorem nontrivial_characteristicMonoid_nat : Nontrivial (CharacteristicMonoid ℕ) :=
  (CharacteristicMonoid.ofSharpEquiv (P := ℕ)).injective.nontrivial

/-- **Inheritance of integrality under sharpening**: if `P` is integral
(`IsCancelAdd P`), then `CharacteristicMonoid P` is also integral. -/
instance instIsCancelAddCharacteristicMonoid [IsCancelAdd P] :
    IsCancelAdd (CharacteristicMonoid P) := by
  have hleft : ∀ a b c : CharacteristicMonoid P, a + b = a + c → b = c := by
    intro a b c h
    obtain ⟨x, rfl⟩ := toCharacteristic_surjective a
    obtain ⟨y, rfl⟩ := toCharacteristic_surjective b
    obtain ⟨z, rfl⟩ := toCharacteristic_surjective c
    change toCharacteristic P x + toCharacteristic P y =
      toCharacteristic P x + toCharacteristic P z at h
    rw [← map_add, ← map_add, toCharacteristic_eq_iff] at h
    obtain ⟨u, hu⟩ := h
    rw [add_assoc] at hu
    exact toCharacteristic_eq_iff.mpr ⟨u, add_left_cancel hu⟩
  exact { add_left_cancel := hleft
          add_right_cancel := fun a b c h ↦
            hleft a b c (by
              change b + a = c + a at h
              rw [add_comm a b, add_comm a c]
              exact h) }

/-- **Inheritance of finite generation under sharpening**: if `P` is finitely generated, then
`CharacteristicMonoid P` is finitely generated. -/
instance instFGCharacteristicMonoid [AddMonoid.FG P] :
    AddMonoid.FG (CharacteristicMonoid P) :=
  AddMonoid.fg_of_surjective (toCharacteristic P) toCharacteristic_surjective

/-- **Inheritance of fine structure under sharpening**: if `P` is fine, then
`CharacteristicMonoid P` is fine. -/
instance instIsFineCharacteristicMonoid [IsFine P] : IsFine (CharacteristicMonoid P) where

/-- **Inheritance of saturation under sharpening**: if `P` is saturated, then
`CharacteristicMonoid P` is saturated. -/
instance instIsSaturatedCharacteristicMonoid [AddCommMonoid.IsSaturated P] :
    AddCommMonoid.IsSaturated (CharacteristicMonoid P) :=
  isSaturated_iff_nsmul_add.mpr fun a b n hn ⟨c, hc⟩ ↦ by
    obtain ⟨x, rfl⟩ := toCharacteristic_surjective a
    obtain ⟨y, rfl⟩ := toCharacteristic_surjective b
    obtain ⟨z, rfl⟩ := toCharacteristic_surjective c
    rw [← map_nsmul, ← map_nsmul, ← map_add, toCharacteristic_eq_iff] at hc
    obtain ⟨u, hu⟩ := hc
    have hnx : n • x = n • y + (z + (-u : AddUnits P)) := by
      calc
        n • x = n • x + ((u : P) + (-u : AddUnits P)) := by rw [AddUnits.add_neg, add_zero]
        _ = (n • x + (u : P)) + (-u : AddUnits P) := by rw [add_assoc]
        _ = (n • y + z) + (-u : AddUnits P) := by rw [hu]
        _ = n • y + (z + (-u : AddUnits P)) := by rw [add_assoc]
    obtain ⟨d, hd⟩ := exists_add_of_nsmul_eq_nsmul_add hn hnx
    exact ⟨toCharacteristic P d, by rw [← map_add, hd]⟩

/-- **Inheritance of `fs` structure under sharpening**: if `P` is `fs`, then
`CharacteristicMonoid P` is `fs`. -/
instance instIsFSCharacteristicMonoid [IsFS P] : IsFS (CharacteristicMonoid P) where

end CharacteristicMonoid

end AddCommMonoid

namespace AddMonoidHom

section LocalHomExamples

/-- For any additive commutative monoid `P`, the sharpening quotient map
`toCharacteristic P : P →+ CharacteristicMonoid P` is a local homomorphism. -/
theorem isLocalHom_toCharacteristic (P : Type*) [AddCommMonoid P] :
    (AddCommMonoid.toCharacteristic P).IsLocalHom :=
  isLocalHom_iff_eq_zero.mpr fun _ ↦ AddCommMonoid.toCharacteristic_eq_zero_iff

end LocalHomExamples

section TropicalWeights

/-- **Standard coordinate-weight duality on `Fin r → ℕ`**: additive monoid homomorphisms
`(Fin r → ℕ) →+ ℕ` correspond isomorphically to tropical weight vectors `k : Fin r → ℕ` via
evaluation `w ↦ fun i ↦ w (Pi.single i 1)` and pairing `k ↦ fun m ↦ ∑ i, m i * k i`. -/
def finNatWeightEquiv (r : ℕ) : ((Fin r → ℕ) →+ ℕ) ≃+ (Fin r → ℕ) where
  toFun w i := w (Pi.single i 1)
  invFun k := {
    toFun m := ∑ i : Fin r, m i * k i
    map_zero' := by simp
    map_add' m₁ m₂ := by
      simp_rw [Pi.add_apply, Nat.add_mul, Finset.sum_add_distrib]
  }
  left_inv w := by
    refine AddMonoidHom.functions_ext ℕ _ w fun i x ↦ ?_
    have hx : Pi.single (M := fun _ : Fin r ↦ ℕ) i x = x • Pi.single i 1 := by
      ext j
      by_cases hij : j = i
      · subst hij; simp
      · simp [hij]
    change ∑ j : Fin r, (Pi.single (M := fun _ : Fin r ↦ ℕ) i x) j * w (Pi.single j 1) =
      w (Pi.single i x)
    rw [Finset.sum_eq_single i
      (fun j _ hji ↦ by rw [Pi.single_eq_of_ne hji, Nat.zero_mul])
      (fun hi ↦ absurd (Finset.mem_univ i) hi)]
    rw [Pi.single_eq_same, hx, map_nsmul, smul_eq_mul]
  right_inv k := by
    ext i
    change ∑ j : Fin r, (Pi.single (M := fun _ : Fin r ↦ ℕ) i 1) j * k j = k i
    rw [Finset.sum_eq_single i
      (fun j _ hji ↦ by rw [Pi.single_eq_of_ne hji, Nat.zero_mul])
      (fun hi ↦ absurd (Finset.mem_univ i) hi),
      Pi.single_eq_same, Nat.one_mul]
  map_add' _ _ := rfl

/-- Evaluating `finNatWeightEquiv r` at coordinate `i` evaluates the functional on the `i`-th
standard generator `Pi.single i 1`. -/
@[simp, grind =]
theorem finNatWeightEquiv_apply (r : ℕ) (w : (Fin r → ℕ) →+ ℕ) (i : Fin r) :
    finNatWeightEquiv r w i = w (Pi.single i 1) := rfl

/-- Evaluating `(finNatWeightEquiv r).symm k` on `m : Fin r → ℕ` computes the tropical dot product
`∑ i : Fin r, m i * k i`. -/
@[simp, grind =]
theorem finNatWeightEquiv_symm_apply (r : ℕ) (k m : Fin r → ℕ) :
    (finNatWeightEquiv r).symm k m = ∑ i : Fin r, m i * k i := rfl

/-- **Interior tropical cone characterization**: the weight functional
`(finNatWeightEquiv r).symm k` on `Fin r → ℕ` is a local monoid homomorphism if and only if every
coordinate `k i` is strictly positive (`∀ i : Fin r, 0 < k i`). -/
@[grind =]
theorem isLocalHom_finNatWeightEquiv_symm_iff {r : ℕ} {k : Fin r → ℕ} :
    ((finNatWeightEquiv r).symm k).IsLocalHom ↔ ∀ i : Fin r, 0 < k i := by
  rw [isLocalHom_iff_eq_zero]
  refine ⟨fun h i ↦ Nat.pos_of_ne_zero fun hki ↦ ?_, fun hk m ↦ ?_⟩
  · have hsingle : (finNatWeightEquiv r).symm k (Pi.single i 1) = 0 := by
      rw [finNatWeightEquiv_symm_apply, Finset.sum_eq_single i
        (fun j _ hji ↦ by rw [Pi.single_eq_of_ne hji, Nat.zero_mul])
        (fun hi ↦ absurd (Finset.mem_univ i) hi),
        Pi.single_eq_same, Nat.one_mul, hki]
    have hzero : Pi.single (M := fun _ : Fin r ↦ ℕ) i 1 = 0 :=
      AddMonoid.IsSharp.eq_zero_of_isAddUnit ((h (Pi.single i 1)).mp hsingle)
    have h10 : (1 : ℕ) = 0 := by simpa using congrFun hzero i
    omega
  · refine ⟨fun hsum ↦ ?_, fun hm ↦ ?_⟩
    · have hm0 : m = 0 := by
        ext i
        rw [finNatWeightEquiv_symm_apply, Finset.sum_eq_zero_iff] at hsum
        rcases Nat.mul_eq_zero.mp (hsum i (Finset.mem_univ i)) with hmi | hki
        · exact hmi
        · exact absurd hki (hk i).ne'
      exact hm0 ▸ isAddUnit_zero
    · rw [AddMonoid.IsSharp.eq_zero_of_isAddUnit hm, map_zero]

/-- Dual form of `isLocalHom_finNatWeightEquiv_symm_iff`: `w : (Fin r → ℕ) →+ ℕ` is local if and
only if `0 < finNatWeightEquiv r w i` for every `i : Fin r`. -/
theorem isLocalHom_iff_finNatWeightEquiv_pos {r : ℕ} {w : (Fin r → ℕ) →+ ℕ} :
    w.IsLocalHom ↔ ∀ i : Fin r, 0 < finNatWeightEquiv r w i := by
  conv_lhs => rw [← (finNatWeightEquiv r).symm_apply_apply w]
  exact isLocalHom_finNatWeightEquiv_symm_iff

end TropicalWeights

end AddMonoidHom
